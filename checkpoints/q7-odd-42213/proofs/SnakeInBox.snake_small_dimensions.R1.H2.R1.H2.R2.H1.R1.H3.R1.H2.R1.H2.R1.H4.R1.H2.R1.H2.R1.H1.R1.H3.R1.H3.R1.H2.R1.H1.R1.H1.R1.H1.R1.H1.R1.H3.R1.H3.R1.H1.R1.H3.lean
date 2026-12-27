import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2580333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (lf 57727112241189) (lf 8560226109437932765320) (lf 139104127393965)) (node (node (lf 7379454317793297612932) (lf 136349911810076) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 106114751783081) (lf 14698602707) (lf 1711436586065690716)) (node (node (lf 117110136283269) (lf 2064508) (lf 117110136283269) (lf 117110136283269)) (lf 12819325107) (lf 14698569883) (lf 3293453)) (node (lf 10551960982613844508686) (lf 105565935583406) (lf 53332555735073) (lf 3522881))) (node (node (node (lf 10000343173) (lf 3342715) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034107016) (lf 7315628109) (lf 811091)) (node (node (lf 7674566190327676371080) (lf 116560312827956) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550824083) (lf 1540278906820018198) (lf 69826438225983)) (node (lf 5838659591) (lf 35738221912093) (lf 51132995575837) (lf 3277083)) (node (lf 35736342732817) (lf 9445602264933327044768) (lf 15906414757) (lf 3195211))) (node (node (node (lf 4764917767) (lf 105562780467216) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 5302181903) (lf 16712130791)) (node (node (lf 7748434236364146507923) (lf 139650862661696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 828761849185206420) (lf 14430052505) (lf 141304359002361)) (node (lf 10268893321) (lf 106115557138605) (lf 121510330736797) (lf 3424553)) (node (lf 1351717) (lf 56630151028807) (lf 131407277777095) (lf 3473751))) (node (node (node (lf 40133852274697) (lf 117657945423896) (lf 40133852274697) (lf 40133852274697)) (lf 11879702671) (lf 53331750363153) (lf 8389615707)) (node (node (lf 46732801187861) (lf 123159664394326) (lf 46732801187861) (lf 46732801187861)) (lf 136902151184553) (lf 1117015867253129368) (lf 3195139)) (node (lf 51131384602653) (lf 69823350956091) (lf 6376087639) (lf 3359031)) (node (lf 56628003282983) (lf 1035941177416278150) (lf 16712016103) (lf 3228003)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 10920940888539839889416) (lf 181425459019852) (lf 69826438291503)) (node (node (lf 112710479126669) (lf 105564391079976) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 51132995510293) (lf 141304224768237)) (node (node (lf 1677910035) (lf 139654889193596) (lf 1677910035) (lf 1677910035)) (lf 16845856923) (lf 53332555817045) (lf 3522835)) (node (lf 2214830097) (lf 35738356260897) (lf 1585320401457250336) (lf 3260741))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (lf 1532077) (lf 14832738501) (lf 2056439)) (node (node (lf 7674638256168252833928) (lf 1474612) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674136125460) (lf 14967038103) (lf 1720444884026638398)) (node (lf 118207768879239) (lf 68723570810925) (lf 105181121517887267174711324) (lf 3490079)) (node (lf 53328528744465) (lf 46734143692805) (lf 129757540286628) (lf 3342667))) (node (node (node (lf 13355786375) (lf 123154966773776) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 14027448519) (lf 16577781975)) (node (node (lf 46730922074131) (lf 126457259802696) (lf 46730922074131) (lf 46730922074131)) (lf 170428463464486) (lf 15101239449) (lf 141304358969537)) (node (lf 6789122479188201341064) (lf 139101174472877) (lf 9298167940976811278492) (lf 3195179)) (node (lf 1315079681447600132) (lf 56630687948871) (lf 9076870068535266394310) (lf 3178845))) (node (node (node (lf 79791760533807327459983364) (lf 136349643374616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452263) (lf 123709085573265) (lf 8255135803)) (node (node (lf 83418980840616371454885892) (lf 138552827412566) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1116998273120764056) (lf 6241869907) (lf 3293443)) (node (lf 8117288054694580748428) (lf 4362592303) (lf 8523604055) (lf 3522871)) (node (lf 6912598055) (lf 44535120453641) (lf 136904835915945) (lf 3457383)))) (node (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (lf 101716705222823) (lf 14631420108) (lf 140203773452463)) (node (node (lf 96216999387271) (lf 123156577386536) (lf 96216999387271) (lf 96216999387271)) (lf 1466419) (lf 1531274456545656852) (lf 141304224653501)) (node (lf 5838675991) (lf 35738222026781) (lf 51133398294557) (lf 3326229)) (node (lf 4362346521) (lf 1441187618913386528) (lf 15101304993) (lf 3227975))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288703013) (lf 15906480269) (lf 2056419)) (node (node (lf 5570207763) (lf 109964048269376) (lf 5570207763) (lf 5570207763)) (lf 101716973740197) (lf 15101255893) (lf 141304358756543)) (node (lf 18143619768341) (lf 95509714830349899919622172) (lf 121510733455517) (lf 3227941)) (node (lf 106113677893785) (lf 13758963909) (lf 57731273252903) (lf 3375445))) (node (node (node (lf 13745036271623) (lf 138548129792016) (lf 13745036271623) (lf 13745036271623)) (lf 4228259887) (lf 16040714439) (lf 3080313)) (node (node (lf 15944596496389) (lf 139651399532616) (lf 15944596496389) (lf 15944596496389)) (lf 1396149972701069334) (lf 16711950537) (lf 141304224555201)) (node (lf 102814874558611) (lf 139100905971869) (lf 6510338139) (lf 3326251)) (node (lf 12148088997) (lf 12027736550504854511622) (lf 9076870068535266164902) (lf 3375457))) (node (node (node (lf 110512261111943) (lf 98966515908636) (lf 110512261111943) (lf 110512261111943)) (lf 35737416622121) (lf 5839167571) (lf 16980598971)) (node (node (lf 117110136283283) (lf 136354475212896) (lf 117110136283283) (lf 117110136283283)) (lf 4094124083) (lf 8255168603) (lf 3416479)) (node (lf 4228128795) (lf 8523341883) (lf 123710025162959) (lf 3277117)) (node (lf 127005338443943) (lf 12101532526851584983048) (lf 15638012073) (lf 3178861)))) (node (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123428) (lf 7315529805) (lf 139654017433774)) (node (node (lf 44531361898505) (lf 138549740404776) (lf 44531361898505) (lf 44531361898505)) (lf 483379) (lf 1761367) (lf 1139548160517701820)) (node (lf 188435) (lf 68723570860061) (lf 68725987057741) (lf 3473689)) (node (lf 6510092321) (lf 7121298999747529801888) (lf 23757373539) (lf 3424585))) (node (node (node (lf 2617319431) (lf 83572547584016) (lf 2617319431) (lf 2617319431)) (lf 7315234853) (lf 7449747535) (lf 1859763)) (node (node (lf 12013707411) (lf 126456722931776) (lf 12013707411) (lf 12013707411)) (lf 101716973625493) (lf 15101255881) (lf 9445881521099733975230)) (node (lf 1261025489527685140) (lf 139101174472891) (lf 139103322218701) (lf 3211559)) (node (lf 106113677861009) (lf 14295801989) (lf 13208364209916567371846) (lf 3539285))) (node (node (node (lf 22541666164741) (lf 98966247473176) (lf 22541666164741) (lf 22541666164741)) (lf 7449600047) (lf 53331750412361) (lf 17249018041)) (node (node (lf 46730922074117) (lf 1736788) (lf 46730922074117) (lf 46730922074117)) (lf 101716973658265) (lf 1117015867253227720) (lf 1157564758855778496)) (node (lf 51129237069845) (lf 9298023808194401632412) (lf 69825498701903) (lf 3391797)) (node (lf 12148056197) (lf 127008023109831) (lf 66527500754985) (lf 3514795))) (node (node (node (lf 92919001391241) (lf 117658213859356) (lf 92919001391241) (lf 92919001391241)) (lf 26941055115281) (lf 5839151123) (lf 1144052860663316666)) (node (node (lf 99516071190661) (lf 136354877866086) (lf 99516071190661) (lf 99516071190661)) (lf 94905178124558541550665754) (lf 14832853203) (lf 3547567)) (node (lf 6375858203) (lf 1040447) (lf 140202699579599) (lf 3375425)) (node (lf 126455515504774) (lf 14027399367) (lf 200118431744044) (lf 3211631))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (lf 26940786663433) (lf 647245) (lf 138554371571884)) (node (node (lf 9887797121271134814221) (lf 138548935098396) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 106114751783057) (lf 14430134419) (lf 1711436586065690684)) (node (node (lf 7822122132367603810436) (lf 2080894) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819325083) (lf 16846119067) (lf 3522833)) (node (lf 10551960982613844475918) (lf 139650796044462) (lf 1585320401457348688) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (lf 483373) (lf 14027432133) (lf 811059)) (node (node (lf 7674638247921714299016) (lf 117659824472116) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 102266662445202) (lf 1540282755446259734) (lf 1720444884832075870)) (node (lf 712727) (lf 68723839311917) (lf 68725718556701) (lf 3326235)) (node (lf 53328528777233) (lf 9445602263833815416992) (lf 129757943185604) (lf 3244363))) (node (node (node (lf 4765048839) (lf 109960827043856) (lf 4765048839) (lf 4765048839)) (lf 12684992677) (lf 7449862223) (lf 16712130775)) (node (node (lf 1220629) (lf 116561655005256) (lf 1220629) (lf 1220629)) (lf 846776247694688404) (lf 16711868569) (lf 141304359002337)) (node (lf 10805780629) (lf 106115557138589) (lf 139103053717661) (lf 3457321)) (node (lf 29140078370853) (lf 56630687899719) (lf 128108608413863) (lf 3490135))) (node (node (node (lf 40134926016521) (lf 123155503644696) (lf 40134926016521) (lf 40134926016521)) (lf 16040468655) (lf 12396576851988690042896) (lf 8389615675)) (node (node (lf 46732801122309) (lf 126458199326806) (lf 46732801122309) (lf 46732801122309)) (lf 136902151184537) (lf 1117015867118911640) (lf 3227907)) (node (lf 85837127663781805736280076) (lf 4362592303) (lf 8523604059) (lf 3408183)) (node (lf 2751782919) (lf 1646665) (lf 15638257865) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (lf 10920940892388331929608) (lf 1695949) (lf 1648378493358686254)) (node (node (lf 918828891648401540) (lf 109962437656616) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751733905) (lf 1531274456545771588) (lf 141304224768189)) (node (lf 47830433718291) (lf 9224227824150620029082) (lf 68725987057755) (lf 3178773)) (node (lf 4362346525) (lf 1441187619047702576) (lf 1585320401323032608) (lf 3293509))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 15906480325) (lf 2023651)) (node (node (lf 1543675923) (lf 136351522422836) (lf 1543675923) (lf 1543675923)) (lf 1387137825643986964) (lf 16577650887) (lf 14093884496544365527102)) (node (lf 83573018345606) (lf 68723570810909) (lf 139103322218715) (lf 3522847)) (node (lf 53330676293657) (lf 46734412128261) (lf 129757942939812) (lf 3359055))) (node (node (node (lf 11208351879) (lf 126453501706256) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 14966989007) (lf 2039929)) (node (node (lf 29139004465171) (lf 1638472) (lf 29139004465171) (lf 29139004465171)) (lf 170428463464470) (lf 16711852233) (lf 141304358772929)) (node (lf 1946378259) (lf 139101174472861) (lf 1826911) (lf 3244331)) (node (lf 99517413531813) (lf 56630687883271) (lf 9076870068535266394278) (lf 3277149))) (node (node (node (lf 79791760605864921497911300) (lf 138548666662936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819226767) (lf 123709085556937) (lf 13946306041455445753914)) (node (node (lf 86321931657363) (lf 139652339056726) (lf 86321931657363) (lf 86321931657363)) (lf 1116994424494424216) (lf 8255152219) (lf 3326211)) (node (lf 8117414157133615939732) (lf 69823350956079) (lf 8523604047) (lf 3391803)) (node (lf 6912532487) (lf 57729796874309) (lf 128108608430249) (lf 3506535)))) (node (node (node (node (lf 1409359877) (lf 3473785) (lf 1409359877) (lf 1409359877)) (lf 101716168335497) (lf 1679437) (lf 131407143362735)) (node (node (lf 113809185431687) (lf 126455112319016) (lf 113809185431687) (lf 113809185431687)) (lf 434227) (lf 117112149942421) (lf 1153060609606910172)) (node (lf 1677910023) (lf 68723839311931) (lf 53332555767885) (lf 3375385)) (node (lf 6509830169) (lf 141300197744817) (lf 17248821409) (lf 3293511))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 1695823) (lf 2056403)) (node (node (lf 1812127763) (lf 116561118134336) (lf 1812127763) (lf 1812127763)) (lf 103915996995749) (lf 14430150857) (lf 140204578824383)) (node (lf 13745439023113) (lf 95509714816837451367415836) (lf 139103053766813) (lf 3309861)) (node (lf 123705863938201) (lf 14295834821) (lf 61029808365607) (lf 3391829))) (node (node (node (lf 22541666164743) (lf 139647641436176) (lf 22541666164743) (lf 22541666164743)) (lf 7449485359) (lf 13893165199) (lf 25233924200)) (node (node (lf 29139004497941) (lf 117661971955796) (lf 29139004497941) (lf 29139004497941)) (lf 106115288703145) (lf 15101141145) (lf 141303956119745)) (node (lf 102265051635858) (lf 139100905906333) (lf 53332690001999) (lf 3178801)) (node (lf 11342749829) (lf 127007486189767) (lf 9076870067985174806694) (lf 3408225))) (node (node (node (lf 84122371432581) (lf 105563585773596) (lf 84122371432581) (lf 84122371432581)) (lf 26941189333009) (lf 6107603027) (lf 17114816731)) (node (node (lf 86321931657349) (lf 138553498501216) (lf 86321931657349) (lf 86321931657349)) (lf 8254890043) (lf 6376087579) (lf 3449251)) (node (lf 4228128791) (lf 8523341883) (lf 140202833862871) (lf 3309885)) (node (lf 127004935774343) (lf 12101532530700077023240) (lf 136904835670185) (lf 3244397)))) (node (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (lf 8560081976655523119240) (lf 6241755205) (lf 1007715)) (node (node (lf 26940249612297) (lf 139649252048936) (lf 26940249612297) (lf 26940249612297)) (lf 417811) (lf 52232641372183) (lf 1153060608667254972)) (node (lf 5838659603) (lf 35738221977645) (lf 53332555702301) (lf 3490073)) (node (lf 18143888220177) (lf 9445602264933595545776) (lf 1892579) (lf 3457353))) (node (node (node (lf 4764803079) (lf 85771570872336) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 5436465167) (lf 1728691)) (node (node (lf 10403111059) (lf 1572928) (lf 10403111059) (lf 10403111059)) (lf 103915996881045) (lf 16711950551) (lf 9445881521099197104318)) (node (lf 1261021641035644936) (lf 103916399665309) (lf 123709890863261) (lf 3227943)) (node (lf 123705863905425) (lf 954875284611965060) (lf 13208364209916567371814) (lf 3359063))) (node (node (node (lf 40133852209157) (lf 105563317338136) (lf 40133852209157) (lf 40133852209157)) (lf 7449468943) (lf 53331750412305) (lf 1153058410315186360)) (node (node (lf 46732801155093) (lf 136353669906516) (lf 46732801155093) (lf 46732801155093)) (lf 136901614280873) (lf 1008923978503880856) (lf 1157563659344150720)) (node (lf 51131384569883) (lf 1564735) (lf 6510338127) (lf 3424565)) (node (lf 810742502202318980) (lf 127007486173319) (lf 57731273269289) (lf 3539297))) (node (node (node (lf 110512261177481) (lf 123155772080156) (lf 110512261177481) (lf 110512261177481)) (lf 35737416572945) (lf 14430150867) (lf 2072701)) (node (node (lf 117110136316053) (lf 138553901154406) (lf 117110136316053) (lf 117110136316053)) (lf 12819341499) (lf 14832853147) (lf 3383707)) (node (lf 6375858199) (lf 8523341871) (lf 1008928926708973774) (lf 3408193)) (node (lf 1384489) (lf 13490512009) (lf 16980484301) (lf 3244399))))) (node (node (node (node (node (lf 155655) (lf 3391859) (lf 155655) (lf 155655)) (lf 10920688686960707141640) (lf 745549) (lf 1957999)) (node (node (lf 86321394720901) (lf 139648446742556) (lf 86321394720901) (lf 86321394720901)) (lf 106114751766697) (lf 981902380739747986) (lf 1711436586065559612)) (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (lf 16845889723) (lf 9224371956933029675162) (lf 3358995)) (node (lf 1318945) (lf 1581121) (lf 12986944728738600452128) (lf 3178821))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (lf 163831125229612) (lf 15906513101) (lf 679987)) (node (node (lf 7674638256168252850316) (lf 123157382692916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 14430134471) (lf 1720444884832075838)) (node (lf 5838659591) (lf 68723839311901) (lf 105180088500219139439820828) (lf 3522845)) (node (lf 53330676293661) (lf 1613893) (lf 129757943185572) (lf 3260747))) (node (node (node (lf 9597689991) (lf 116557896908816) (lf 9597689991) (lf 9597689991)) (lf 11611185293) (lf 7449731087) (lf 17114783975)) (node (node (lf 15944596496403) (lf 117661166649416) (lf 15944596496403) (lf 15944596496403)) (lf 846777897163456660) (lf 15101239497) (lf 141304359002305)) (node (lf 10268876937) (lf 139101174472885) (lf 139103053652125) (lf 3522857)) (node (lf 29139809902597) (lf 47833655336967) (lf 127008828350631) (lf 3539287))) (node (node (node (lf 40134926082057) (lf 126454038577176) (lf 40134926082057) (lf 40134926082057)) (lf 12819226791) (lf 12396644407632502292496) (lf 8523833435)) (node (node (lf 83417800140907063963435012) (lf 1753174) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 136901614182553) (lf 1794139) (lf 3252619)) (node (lf 121506840682637) (lf 532543) (lf 69825364418639) (lf 3424567)) (node (lf 6912548903) (lf 44535120453701) (lf 15638257833) (lf 3342691)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (lf 10920940892388331913224) (lf 1794253) (lf 1648386740299874350)) (node (node (lf 918828892453707908) (lf 116559507521576) (lf 918828892453707908) (lf 918828892453707908)) (lf 864788446912544936) (lf 1531274456545771540) (lf 139105067180253)) (node (lf 1677910023) (lf 1548349) (lf 53332555816989) (lf 3227925)) (node (lf 6509830173) (lf 1441187619047702560) (lf 15101321437) (lf 3342661))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (lf 12483674284) (lf 13758931085) (lf 2023635)) (node (node (lf 1812111379) (lf 138550545711156) (lf 1812111379) (lf 1812111379)) (lf 1387141674136010772) (lf 14430036119) (lf 141304358985967)) (node (lf 117657878806662) (lf 68723570745373) (lf 123709890977949) (lf 3178789)) (node (lf 53330676293649) (lf 1459208065542299652) (lf 1892455) (lf 3178833))) (node (node (node (lf 13356032135) (lf 1179664) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 16040730831) (lf 25233924200)) (node (node (lf 46731190509587) (lf 136352864600136) (lf 46731190509587) (lf 46731190509587)) (lf 170427658059798) (lf 14295834777) (lf 141304224751841)) (node (lf 3959660571) (lf 103915996946589) (lf 53332690034775) (lf 3260715)) (node (lf 11611218085) (lf 12027664488512367419398) (lf 8781695141208057757862) (lf 3342685))) (node (node (node (lf 84122371432583) (lf 139648178307096) (lf 84122371432583) (lf 84122371432583)) (lf 16040583343) (lf 1008921229322191048) (lf 17114833147)) (node (node (lf 99516071190675) (lf 126458870415456) (lf 99516071190675) (lf 99516071190675)) (lf 1116998273120665752) (lf 6241869851) (lf 3350935)) (node (lf 8117414155484147122316) (lf 8523358271) (lf 123710025195735) (lf 3178813)) (node (lf 10847144907794660253702) (lf 12101532530700077023300) (lf 16712016073) (lf 3539303)))) (node (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (lf 97318121808009) (lf 5436448837) (lf 140203773255855)) (node (node (lf 113811198713999) (lf 1376296) (lf 113811198713999) (lf 113811198713999)) (lf 3959857203) (lf 14295802005) (lf 1153060609606910140)) (node (lf 47830433718279) (lf 33539064504349) (lf 68725987057749) (lf 3408153)) (node (lf 4362346513) (lf 141300197728441) (lf 9445746397716005126304) (lf 3342663))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (lf 7315267629) (lf 5436465223) (lf 2056371)) (node (node (lf 5570224147) (lf 117660629778496) (lf 5570224147) (lf 5570224147)) (lf 99517816152213) (lf 16711868629) (lf 9445881521099734106334)) (node (lf 18143619751945) (lf 106115557187765) (lf 123709890928845) (lf 3326245)) (node (lf 106113677893777) (lf 13490495621) (lf 56631493189671) (lf 3424597))) (node (node (node (lf 40133852209159) (lf 85772107743256) (lf 40133852209159) (lf 40133852209159)) (lf 4228243495) (lf 16040845519) (lf 25233924200)) (node (node (lf 46731190542357) (lf 123159530176596) (lf 46731190542357) (lf 46731190542357)) (lf 106115288703129) (lf 16711950489) (lf 1157564759124410592)) (node (lf 119859250946194) (lf 7084401006900703232156) (lf 69825498701911) (lf 3211569)) (node (lf 99517413499013) (lf 127008023060679) (lf 1908841) (lf 3440993))) (node (node (node (lf 92919001325701) (lf 109961632350236) (lf 92919001325701) (lf 92919001325701)) (lf 35737416622097) (lf 5704933395) (lf 17114816699)) (node (node (lf 99516339658901) (lf 139653010145376) (lf 99516339658901) (lf 99516339658901)) (lf 4228341787) (lf 104576584825608357357961242) (lf 3482023)) (node (lf 6375612439) (lf 516143) (lf 140202833862863) (lf 3326269)) (node (lf 127005338427527) (lf 12101532530700077006856) (lf 1117020816129196200) (lf 3309933)))) (node (node (node (node (lf 4630814725) (lf 3277179) (lf 4630814725) (lf 4630814725)) (lf 8560118005452542083208) (lf 7315497029) (lf 1007699)) (node (node (lf 82209907429036952849072140) (lf 105565196386356) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12550840499) (lf 1540282755446358086) (lf 2089087)) (node (lf 5838659603) (lf 35738221977629) (lf 68725987057693) (lf 3522841)) (node (lf 35736342732825) (lf 9445602264933595545760) (lf 15906709701) (lf 3490121))) (node (node (node (lf 1543626759) (lf 92368640737296) (lf 1543626759) (lf 1543626759)) (lf 11879686309) (lf 6375989319) (lf 1126035161941164210)) (node (node (lf 12013756563) (lf 136352327729216) (lf 12013756563) (lf 12013756563)) (lf 846777897163571364) (lf 15101255833) (lf 9445881518900173848766)) (node (lf 1261025489527685128) (lf 139100906021045) (lf 139103322218653) (lf 3309863)) (node (lf 123708011454617) (lf 1630279) (lf 13208337187768711561254) (lf 3408215))) (node (node (node (lf 40134925950981) (lf 109961363914776) (lf 40134925950981) (lf 40134925950981)) (lf 11879702695) (lf 53331750395977) (lf 2056315)) (node (node (lf 29139004465157) (lf 138552693194836) (lf 29139004465157) (lf 29139004465157)) (lf 136901614280857) (lf 1117015867253227672) (lf 3162371)) (node (lf 33537319477269) (lf 4362592315) (lf 8523620447) (lf 3506485)) (node (lf 1368103) (lf 127008023044231) (lf 66527500509225) (lf 3162467))) (node (node (node (lf 110512261243017) (lf 126454307012636) (lf 110512261243017) (lf 110512261243017)) (lf 11215841098488869093392) (lf 14698586323) (lf 68727732019261)) (node (node (lf 99516339626117) (lf 139653412798566) (lf 99516339626117) (lf 99516339626117)) (lf 12685107355) (lf 14967070931) (lf 3178761)) (node (lf 6375858191) (lf 140200686117051) (lf 1843297) (lf 3440961)) (node (lf 26940786663461) (lf 14027399365) (lf 16980484269) (lf 3285391))))) (node (node (node (node (node (lf 141838207991812) (lf 3506547) (lf 141838207991812) (lf 141838207991812)) (lf 10920940892388331929636) (lf 745551) (lf 69826438291535)) (node (node (lf 95118293082253) (lf 98967321215016) (lf 95118293082253) (lf 95118293082253)) (lf 97318390276241) (lf 1744981) (lf 1711436585126035516)) (node (node (lf 1677910035) (lf 139654620758136) (lf 1677910035) (lf 1677910035)) (lf 12550824091) (lf 1810525) (lf 3490067)) (node (lf 2214830105) (lf 35738356260913) (lf 1585320401457348640) (lf 3227973))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 14027432077) (lf 1666398938913718322)) (node (node (lf 7674638256168252850312) (lf 126455917625396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1387141674136125476) (lf 14967038151) (lf 1720444884831944766)) (node (lf 118207768879251) (lf 33538661785629) (lf 105181121531399715726917660) (lf 3359007)) (node (lf 35736342700049) (lf 46734412161093) (lf 127558517031076) (lf 3293515))) (node (node (node (lf 11208302727) (lf 117657408552976) (lf 11208302727) (lf 11208302727)) (lf 15906218149) (lf 100949364644900102929432590) (lf 17114783959)) (node (node (lf 29138736029715) (lf 123158724870216) (lf 29138736029715) (lf 29138736029715)) (lf 4228177943) (lf 16711950549) (lf 141304358969569)) (node (lf 10805780617) (lf 106115557073053) (lf 8265136760400524181660) (lf 3162411)) (node (lf 1315075283132653572) (lf 56629748359175) (lf 131407143297191) (lf 3391835))) (node (node (node (lf 79790579942186610048679940) (lf 1245208) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11745419407) (lf 123709085573321) (lf 8523833403)) (node (node (lf 83418980732527781374738436) (lf 136353804124246) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 864792845361676440) (lf 6376104027) (lf 3260675)) (node (lf 6936696433977169445004) (lf 8523358271) (lf 6376054863) (lf 3506487)) (node (lf 56627600613383) (lf 40136939708425) (lf 136904835915977) (lf 3359079)))) (node (node (node (node (lf 9798992004) (lf 3424633) (lf 9798992004) (lf 9798992004)) (lf 101716168335525) (lf 1794255) (lf 140203773452495)) (node (node (lf 1171471) (lf 117659019165736) (lf 1171471) (lf 1171471)) (lf 864788446912544912) (lf 1531270608053633044) (lf 141304224653533)) (node (lf 204823) (lf 35738222026805) (lf 68725718605909) (lf 3277077)) (node (lf 2214797329) (lf 1441187619047604256) (lf 17248821469) (lf 3211591))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 15906611405) (lf 2023603)) (node (node (lf 3422724115) (lf 139650057355316) (lf 3422724115) (lf 3422724115)) (lf 103916265447603) (lf 9076798001593970114710) (lf 141304358953199)) (node (lf 1253401) (lf 95507501207548606221221916) (lf 139103053766869) (lf 3195173)) (node (lf 88521223381137) (lf 1459212463857246212) (lf 57731273482279) (lf 3244369))) (node (node (node (lf 1122313) (lf 136349106503696) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 14966972615) (lf 25233924200)) (node (node (lf 46732801122323) (lf 138551887888456) (lf 46732801122323) (lf 46732801122323)) (lf 170428463366166) (lf 16711852185) (lf 141304224751809)) (node (lf 10404369013426366930962) (lf 139100905971885) (lf 69825498701915) (lf 3309867)) (node (lf 99517145063557) (lf 12027736546106405347334) (lf 9076843046387410583718) (lf 3318163))) (node (node (node (lf 92919001325703) (lf 92369446043676) (lf 92919001325703) (lf 92919001325703)) (lf 1450033) (lf 1728595) (lf 16980599003)) (node (node (lf 99516339626131) (lf 1835104) (lf 99516339626131) (lf 99516339626131)) (lf 4228358203) (lf 6376087635) (lf 3375365)) (node (lf 8117414157133615890572) (lf 516155) (lf 140202833862875) (lf 3244349)) (node (lf 96218610196615) (lf 12101424440460528091144) (lf 16712016041) (lf 3228009)))) (node (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (lf 6789194545579406164104) (lf 6241787981) (lf 131407076245678)) (node (node (lf 1187857) (lf 136350717116456) (lf 1187857) (lf 1187857)) (lf 3557187603) (lf 990909030104334484) (lf 1153060609606779068)) (node (lf 5838675991) (lf 68723570860085) (lf 53332555767837) (lf 3424537)) (node (lf 6509830161) (lf 141300197728433) (lf 1859683) (lf 3408201))) (node (node (node (lf 1543577607) (lf 3539327) (lf 1543577607) (lf 1543577607)) (lf 4094009381) (lf 6376005711) (lf 1859795)) (node (node (lf 82814444134824463330082835) (lf 123158187999296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103916265447589) (lf 14430150809) (lf 9445881521099734106302)) (node (lf 10330320810210796666888) (lf 106115557187741) (lf 139103322218709) (lf 3162407)) (node (lf 123708011454621) (lf 14295867589) (lf 61029808136231) (lf 3490133))) (node (node (node (lf 40134925950983) (lf 92369177608216) (lf 40134925950983) (lf 40134925950983)) (lf 7449468967) (lf 1712209) (lf 25233924200)) (node (node (lf 29138736029701) (lf 126458065109076) (lf 29138736029701) (lf 29138736029701)) (lf 136902151184565) (lf 16711753881) (lf 1157564759124213952)) (node (lf 1286173) (lf 9298023808194401697964) (lf 6510338135) (lf 3375413)) (node (lf 12148121765) (lf 127007083520135) (lf 66527500755017) (lf 3490145))) (node (node (node (lf 110512261111941) (lf 116558702215196) (lf 110512261111941) (lf 110512261111941)) (lf 35737416605737) (lf 6107619411) (lf 16846119099)) (node (node (lf 117108525703317) (lf 1884262) (lf 117108525703317) (lf 117108525703317)) (lf 8254906427) (lf 14967087323) (lf 3514795)) (node (lf 6375858209) (lf 8523341871) (lf 140202699612375) (lf 3350935)) (node (lf 95668787273862) (lf 13490512069) (lf 1941613) (lf 3342701)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3309947) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8560118009301034123400) (lf 5167947789) (lf 1007667)) (node (node (lf 6493974569610265067656) (lf 109963242962996) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12148170899) (lf 1540282755446358038) (lf 69827243532351)) (node (lf 188423) (lf 68723839311925) (lf 68725718556749) (lf 3244315)) (node (lf 53328528777241) (lf 9445602264933595480224) (lf 15906709669) (lf 3162443))) (node (node (node (lf 2617434119) (lf 98965710602256) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 7449731143) (lf 17114800375)) (node (node (lf 14161240211) (lf 138551351017536) (lf 14161240211) (lf 14161240211)) (lf 846777897163571348) (lf 16711868617) (lf 9408965512754617893054)) (node (lf 1261025489527668744) (lf 139100906021021) (lf 139103053717709) (lf 3408169)) (node (lf 123708011454609) (lf 47834058006599) (lf 13208364209916567142438) (lf 3424599))) (node (node (node (lf 22541666230281) (lf 116558433779736) (lf 22541666230281) (lf 22541666230281)) (lf 12819243183) (lf 53331750395921) (lf 8523849851)) (node (node (lf 46731190509573) (lf 139652204838996) (lf 46731190509573) (lf 46731190509573)) (lf 106115288604825) (lf 1117010369560772760) (lf 3187075)) (node (lf 51129505521685) (lf 4362592315) (lf 69825364451415) (lf 3522869)) (node (lf 3154452519) (lf 963883583378350214) (lf 13282196222757367775272) (lf 3195235))) (node (node (node (lf 7379454313395251101828) (lf 1277980) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11215908654132681342992) (lf 14295916691) (lf 68727731888189)) (node (node (lf 117110136348821) (lf 2031736) (lf 117110136348821) (lf 117110136348821)) (lf 16845873339) (lf 14967070875) (lf 3211529)) (node (lf 10551960982613844508694) (lf 140200686117039) (lf 53332690051105) (lf 3506497)) (node (lf 22542605918217) (lf 13490495625) (lf 15906480301) (lf 3342703))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x242e0c583650719 0x1272486c3c30939 0x1f52487c3c90aa6 0x161c38b89119022) (w 0x3f40e782c49227 0x245e32f86a6922b 0x11c424f491986f2 0x90c12281669237)) (q (w 0x1a0430e848a923b 0xdf41bf822c923f 0x248630e86a686fb 0x1c4c37d87bb0945) (w 0x155c492c13d1247 0x24a62ab84a2924f 0x24ae14980db0551 0x24b61a182d5057d))) (q (q (w 0xb32497c8310f75 0x1d9c498c5bd0c46 0x1f0c37a86f70fd2 0x176c0f284a30f82) (w 0x20c43b046f58786 0xb2c49ac7131267 0x36c49bc2930272 0x24ee2ae89189273)) (q (w 0x1f4c49ec8271049 0xddc0ef82c8927f 0x1cb43a581c7044a 0x1b7437186df0dca) (w 0x18e42e54941800e 0x45c09c49438c5e 0x124c0e882c2928b 0xbf40aa44938c76)))) (q (q (q (w 0x1c4a4a3c16902de 0x252e24f8949925e 0x2536353861f0595 0x1bcc37b88330ece) (w 0x127a4a7c7bf0f86 0xa4c16549518c4a 0x1a4a4aac12312a7 0x11c424649578cda)) (q (w 0x256e418882e92b3 0x257623881230941 0x48c2b4894f093d 0x34c154495f88e2) (w 0x258e312831d12c3 0x2222494c1111251 0x255a4b2c8bd05ca 0x22b445789678d82))) (q (q (w 0x1b3445b49699156 0x1b4c45f496b8d9e 0x22224b6c96b11e6 0x22ca4b7c2d905aa) (w 0x231a4b8c8b10996 0x23324b9c4d709aa 0x25ce4b988f109a6 0x21744bac4d110c5)) (q (w 0x202a4bbc97310d2 0x19444bcc82f1062 0x19b4362869692f7 0x1eec41887b092fb) (w 0x2606413877a92ff 0x22fa4c1c2e312c9 0x23024c2c6c90d82 0x261e4c289090d9e))))) (q (q (q (q (w 0x225a4c4c81b0f41 0x25964b2898305be 0x25f24c1c66d0d2d 0x20c43e8498b868a) (w 0x16244c7c82f131b 0x1bec40186269323 0x231c26088e09007 0x12f426988c49327)) (q (w 0x1b1445e49939326 0x26564c38905120e 0x265e3f488010f81 0x1eca4ccc9330ead) (w 0x26763e9899b904e 0x267e44485ef1179 0x268644485f11161 0x12744c6c98d0f75))) (q (q (w 0x26961ea85ce9347 0x1dfc4d3c7d90fad 0x26ae4c087589353 0x26b637887590555) (w 0x215c42d82e110d1 0x20443da496592ca 0x26c630e86a2935f 0x134c45b49b3893a)) (q (w 0x19b434a49b59162 0x26e61b386a6936f 0x260a4ddc8310ef1 0x24cc3bc49bd8d86) (w 0x27061c782c9137f 0x13b627984ed0b09 0x21da279c1cb0459 0xafa4e1c87101f6)))) (q (q (q (w 0xa1411649c58c5e 0x27261be88de938f 0x272e43a84d310f5 0x221a4e6c2930555) (w 0x273e4b7889d05be 0x23624e8c1d10579 0x20524e9c8a901f6 0x1f5e3eb86510dee)) (q (w 0x10243a787cf0f4d 0xa7c15f49d5844a 0x3a4ecc0f113af 0x11144d949db81e2) (w 0xd1434b44418882 0x141c1868696888b 0x89437687509367 0x1d64413880c8ea3))) (q (q (w 0x27344efc65113bb 0x278e490849c93c3 0x72c4f2c37d0735 0xd4434b49e7868a) (w 0x27ae338822c93d3 0x270c07a80f71141 0x14c42a084109387 0x150611e822c8a63)) (q (w 0x1d724f6c8270eb1 0x27c63db89ef8fb2 0x20ba4f9c48f0556 0x1f643db49f59376) (w 0x18fc360865a93ef 0x27ee16d865a93f3 0x27f645281bd1139 0x27fe0d981b1116d)))))) (q (q (q (q (q (w 0x1df4500c811101d 0x2032502c64f1407 0x19442478a079336 0x20c43f34a0988e2) (w 0x282e33286a68fcf 0x1042506c66f0a09 0x18942474a0f8a66 0x1d3e3a782249423)) (q (w 0x27a2509c5371379 0x281c3264a158a7a 0x2866490849e942f 0x286e0d8834b0745) (w 0x7dc50ec22b0545 0xb3a50fc2e105ae 0x26fc1c64a2186ce 0x289640888289447))) (q (q (w 0x10424edc10113b5 0x17dc2d24a27876e 0x168a515c1c11453 0x28b62368423084a) (w 0xe62517c3670591 0x237a518c26504ba 0xb22519c8b30d92 0x209251ac3671446)) (q (w 0x180a4c0c38d1302 0xecc2d34a378856 0x28ee33b863c9473 0xaa251ec6f91059) (w 0x8ac33c4a3f8c4a 0x290e0cc85869483 0x182c20489890ff1 0x278a522c36b1313)))) (q (q (q (w 0x1bcc37b88330f86 0x155416487650ece 0x20443df49e386ce 0x1274523c8330f7f) (w 0x278c30f86251372 0xdb41c749e38aaa 0x1e62525c1991493 0x28f434147999022)) (q (w 0x19b435a4a3d8ed2 0x20cc4088764949b 0x293e35382c90ecb 0x24ea528c1230599) (w 0x20e2529c6fb105e 0x2024371406380c6 0x295e003874b14ab 0xeba52cc3a50b45))) (q (q (w 0x10243cf86df0f0a 0x169c123860294b7 0x91c1104a5d8b46 0xb1252fc6030482) (w 0x16942d38691092a 0xd3c1164a6183a2 0x2996283849694c7 0x245a531c33d14c5)) (q (w 0x29543d14a6786da 0x82252ac409000e 0x24fc3424a69803a 0xb02535c58b127f) (w 0x1d841664a6d89e6 0xa4c1534a6f8df6 0x29ce2aa849c94e3 0x1e5a53ac5f70b45))))) (q (q (q (q (w 0x270253bc7b3104e 0xa7411649c186ce 0x29ee2fd85a294f3 0x18f253ec5fb0b49) (w 0xb2253fc2a10ce2 0x75c15e4a818526 0xcfc1a9822c9507 0x2a162a28a0e86a7)) (q (w 0x1624543c98f0d4d 0x2a261b681990aba 0xb12375c6ed0dd5 0x90451b46ed861a) (w 0x7442d282210b4e 0x294c4114a8b85b6 0x7da546c5f70d02 0x6641c74a8f809a))) (q (q (w 0x2a4e52c848a9523 0x2a5637887d30b0d 0x1d9c54bc7d90f85 0x1b7c3c283ac9533) (w 0x2a76204879f1537 0x275a54fc2b105cd 0x2a8600789d781de 0x197c3404aa3922a)) (q (w 0x2a9e1b38a80954b 0x1232554c66f0c79 0x8b2555c51701c2 0x19bc33884110c02) (w 0x2a141a9869b0d2e 0x2abe53a8680955b 0x1a12558c5fb0821 0xde45274ab38cbe)))) (q (q (q (w 0xe3255ac65f0aba 0x161a4d4c5871352 0x6ac23889a39346 0xb6c170889d1146) (w 0x14541de865b094e 0x18942454ab78a96 0x170c3208ab69573 0x2aee026826503ee)) (q (w 0x1bec3b0835b1501 0xfec1104abd8f62 0x22d41be82e1050a 0x24ac155831f0382) (w 0xb243b086fb0eae 0x2af4246862508e2 0xd6c227851507be 0x7dc55d84a701b6))) (q (q (w 0x170c02681dd04ca 0x1d640d48a949577 0x189423882ab108e 0x1a0254ac0db0a2a) (w 0x12343da86f31052 0x9740518a95157b 0x17dc21881f704ce 0x169c2d181c1041e)) (q (w 0xe7a54ac0db0a2a 0x161c3428185061a 0x1eec37d87d11046 0xb5c4518471093a) (w 0x29c4204abf8a2a 0x1f442c381850352 0x11c424e87bb0df6 0x1272420c515116a))))))) (q (q (q (q (q (q (w 0x20945574ac188e2 0x6ac2c387d30de2 0x99c12e8abf1082 0xfe454a8ab703ee) (w 0x129c26d83fb07ee 0x197433984110cb6 0x152c2278abb0d6e 0x1342be8641077a)) (q (w 0x219c2e285c70b86 0x1a1254ac515090e 0x22a40d5831f1302 0xe324c0c5151176) (w 0x2abe15489ab9356 0x7dc16d82e11301 0x19741ad82650cb6 0x190454a86b50d7a))) (q (q (w 0x219c2e385c3009a 0x24fe49f85869303 0x64c494898d0b0d 0x7dc1708380952b) (w 0x1ad435e867504ca 0x196c26583df089e 0x1af255bc04d11a6 0x129c35a4abb894e)) (q (w 0xb841c08305157f 0x196c55d826503ee 0x1a0a55bc04d156e 0x1bc44128a299452) (w 0x2b0e18f838d0ef6 0x20fc43880870145 0x4f41c68061064a 0x1d8437d87130ef2)))) (q (q (q (w 0x2b0c44f8117059e 0x2b1654c84a29587 0x1adc22786730af5 0x13f42bd4ac78d7a) (w 0xc0435a863d089e 0x7dc1708381060a 0x126432d8ac704ca 0x1342be8641156e)) (q (w 0xc162e285c70b86 0x7da27ec4cb11b1 0xc12108c25d0422 0x19d411643059302) (w 0x1bec3dd89289303 0x2b1e54c82cc956f 0x2b2608b82930946 0x240c4548acb8aaa))) (q (q (w 0x2b360ee83bd05ae 0x2b3e1de89e31175 0x4444934ad183ba 0xe42569c193124f) (w 0x1944934ad584de 0x23945668ad0924f 0x1e763ec879c95af 0x132c0d5892711a1)) (q (w 0x2b5c44d88df1182 0x249e47283bd159a 0x2272566cacf1205 0x2b3e2aa89e31592) (w 0x22bc56bc5571591 0x249c16d82e1159e 0x249e0ee83bd11ca 0x2ad238ec6f90e39))))) (q (q (q (q (w 0x12d446c4acf8526 0xc14433892715b3 0x2b6e082813c924f 0x170c56ec6410cb5) (w 0x3544384927924e 0x26be4d7882895bf 0x17dc1d286810922 0x197c570c5a50b4e)) (q (w 0x170c06d85150b8a 0x1a1430e848c95c7 0x1bcc37b88290f6e 0x24ac572c75b0eba) (w 0x145457188c1063e 0xb844fd88a901b6 0x170c320865b041e 0x1b94371800695c7))) (q (q (w 0x1b960e08ae08dc7 0x2b9415482ad0c3e 0x1232573c515063e 0x20a431286f30f6a) (w 0x2ba657286850552 0x1a0424885f714b1 0x1bcc37b88290f6e 0x1b94155875b0eba)) (q (w 0x18f2575c0db0526 0x136c00584a5143e 0x196c1fb842b0776 0xaac0e085a50b4e) (w 0x12343db86f70eba 0x13430e861f0cba 0x2b9c4608aeb090e 0x17142e1857d0c82)))) (q (q (q (w 0x219c06d83050a2a 0x7042d54ae7924e 0x1b941554aeb8bee 0x1a0441486f30eb6) (w 0x197c28a8a750eb7 0x12344bf8a7294eb 0xe9453a4aed88e2 0x1d7437b87b70922)) (q (w 0x170c14986e50556 0x2b9c28a865f0b8a 0x1b96493886701b6 0xe6a3dbc26503ed) (w 0x123253ac26504ba 0xe7a573c2ab0c4a 0x4fa577c26504ba 0x140c06049139226))) (q (q (w 0x76431e800f0cf2 0xae611582b10572 0x18f433c840d14b9 0x76c005802f143e) (w 0x89c11582b905ce 0x140e32d867b03ee 0x197c34085f70b4a 0x17dc1d2891e95e3)) (q (w 0x7dc15c85a50b4e 0x1ecc4128af1115e 0x169a579c5150cf6 0x89c57ac5a5146e) (w 0x19ec02681f70a06 0x2bde2ae85868a07 0x136c25284ad0a05 0x2b8c1f1857d090e)))))) (q (q (q (q (q (w 0x1714182892710ce 0x2a52281c6410b86 0x227c1ea88a30aaa 0x210257cc515077a) (w 0x4f2420c8b50aaa 0x1c4c4298afb80be 0x1eec21886fb0146 0x11c408b84a10c06)) (q (w 0x89c133825d0356 0x7dc46088eb0b46 0xf541fb83fb07f2 0x226c45788d105ae) (w 0x196c2e2804d077a 0x2bda57ec5c30c82 0x6ac41286f10fa6 0x168c2fb88410d02))) (q (q (w 0x136c1fb83fb07f2 0x1454243857d077a 0x2ae416443f98cbe 0x1bcc3b183a50f6a) (w 0xd9c41486f10b4e 0x22c45788af30572 0xfe41ea84ad094a 0xb5c0fb826704ba)) (q (w 0x140c32d8afd15f2 0x249c28a8ae30dca 0x1340ee8641060a 0x19ec43385c50b86) (w 0xc162408a3a8573 0x2ba21fcc02f03b5 0x161a1fdc0db063e 0x12b6379854b0faa)))) (q (q (q (w 0x1b82281c7510ffd 0x182c00387f91036 0x1a9408985590dcb 0x1a023dac2cf1372) (w 0x1fc42fc4829883a 0x2106204879f0dbe 0x24462c589110e81 0x1da23a2c6f90e89)) (q (w 0xa7c00747698df2 0x2ae615f89151477 0x2732571c1f10459 0x2a342d14af181b6) (w 0x1d7a579c5150cbe 0x1ee457886f98df2 0x36c57084910382 0xe9428a865f1152))) (q (q (w 0x295c112475f95e6 0x17142e1875e94af 0x76451d475f90ce 0xeea579c2c5057e) (w 0x2bf60128af98856 0x74454585a50b4e 0x19e411581f695ff 0x120c14f840d0c7a)) (q (w 0x1694017800f0776 0x2a32580c04d0b46 0x2c02546c65f0a2a 0x1d7c54685a503a2) (w 0x17142e186410d3a 0x1d7e33d83d5090e 0x9ec23089110409 0x232c0d58065109a))))) (q (q (q (q (w 0x28c45d88951223 0x8b4546c26704ba 0x18f458086750d92 0x120c14f8423085a) (w 0x75c00783bb0102 0x169401781c103a2 0x2c0602681dd0b46 0x8b421884251519)) (q (w 0x77436486750c06 0x120c14f863d1206 0x75c0ec800f0102 0x2a3633d804d0382) (w 0x10ac0fb82270c05 0x2c0457f8a8d0b4e 0xaa2546c67b009a 0x2bfe30f8ae595ca))) (q (q (w 0x2c061fd831f01b6 0x22a4581c5151176 0x2c1e3648902960b 0x19043af8a8d160a) (w 0x121c43385c50b86 0x1d7e15c851507aa 0xb223a5c74b0449 0x18743404a8d8c46)) (q (w 0x1ec44118b05891a 0x1e8e3d184089613 0x8b2551c3431545 0xcec1164b0b866a) (w 0xb6c55c8b0d869a 0xafc0e78a3a9573 0x2c344394b0f858a 0x18d417f8a6c9623)))) (q (q (q (w 0x122c30e868485ff 0x29b637887b3104a 0x2c4e48186c11201 0xb0a55fc66d157d) (w 0x2c561a889e90c6a 0x8b458bc5ff0b49 0x19cc33a820f0822 0x129c13286b503ee)) (q (w 0x2c66026865b1576 0x170c32089091626 0x2c6e1ec85c50b8e 0x3c116848314fd) (w 0x1c5258ec1d3039a 0xeea58fc759104e 0x2afc4814b21805e 0x171c3208b1b1626))) (q (q (w 0xadc12181da9637 0xbc1dd84290d36 0x83c54f4b238b46 0x83c2438b22953f) (w 0x76c0058a1e9647 0x19bc31e82b1153e 0x2c8c12385fb0822 0x129432d820f009a)) (q (w 0xf542e285c30c82 0x28441554a1f87b2 0x1c5437887590f66 0x19445480db027e) (w 0x10b404080a28eb3 0x287a54fc02f0846 0x35443a4b238cb2 0x2060118080964b)))))))) (q (q (q (q (q (q (q (w 0x1a240fb8a1d0c79 0x2c01785a303b2 0x91c52c4a1d8c82 0x1d660e081db0eb2) (w 0x2a7c43f85171221 0x1044133825d01de 0x19bc0fb85a3057e 0xa7c31e86890d16)) (q (w 0x6ac50e800f0eb2 0x77446588bb112a 0xf5443385c5009a 0x287c36781c107b2) (w 0x170c3208b23094a 0x2bc44cc8a808d13 0x190458e475986ce 0x28760f885c5009a))) (q (q (w 0x1d6645d87591151 0xaaa344ca1d0d11 0xde449c4a1d81b6 0x7743ac4a1f821e) (w 0x1b7c39681c68eb3 0x5452cc0070dba 0x42437d8713027e 0x24e418d87610226)) (q (w 0xd9c1498a35145e 0x22ec0d580db03f6 0x1d7c58d875903ba 0x196a3acc8a910ce) (w 0x2c763678a9f85c2 0xe34148830d0579 0x1bcc3b0877d145e 0xd9c38987170df6)))) (q (q (q (w 0x2c3c1a8887e8de7 0x18f2591c0c301aa 0xa1c1168671053a 0x13c0308221109a) (w 0x6ac3798b23027e 0xb6c46588bb094a 0x171402681dd0eb2 0x219c3af8b1b07aa)) (q (w 0x170c58e81f10d12 0x1a2c31e42878c82 0x20043cd4759857a 0x2b7e06d8ade8f37) (w 0x104205ec0bd0545 0x187c4dc4b2394fa 0x2ca60c98a1e964f 0xe3a595c2910585))) (q (q (w 0x12045914b2d8efa 0x194030883c9647 0x2cbe2fe85a4907b 0x2cc62d383a5091d) (w 0x232a599c10f059d 0x24d409f4b3587aa 0x28d259bc0db1502 0x4fc14880c30dda)) (q (w 0x2cdc45486f30eb2 0x22540d5836700ca 0x190432d86cf1176 0x2a1458a46ed83ba) (w 0x1bce06180d510fe 0xa6c24783a90f69 0x1ecc517861f0c4a 0x1bec3788761105e))))) (q (q (q (q (w 0x1bcc09f87130e2a 0xb9c45d81ab06ce 0x22a2379c89500ca 0x1bce37982d71652) (w 0x1d660d5819f10e5 0x7742d686590de5 0x1340fb824d07b2 0x1a241438b350dda)) (q (w 0x1714433875f1636 0x187c35342878b86 0xb3c49a813c8ddb 0x1a2459182868de7) (w 0xa1e1ec85c50b86 0x122a344c99b0e29 0x1b7400347b58a26 0xde459946df8dbe))) (q (q (w 0x1d7c1438900905f 0x1bc43d9848c850f 0x1ece28b848c8ebf 0xd0c5518a3103ed) (w 0x6ac0cf88bf1106 0xd9c5894a31830a 0xafc4418343117e 0x28c409c80c301aa)) (q (w 0x22fa518c6410cb6 0xa4451882d706ca 0x1c4c3b382cf059a 0x1eec3e186fb0dee) (w 0x7741de81170942 0x219c23885c3009a 0x1d5a518c28711d2 0x2bc42508aa3925e)))) (q (q (q (w 0x1d0a58ac471022e 0x2c6e38c87439002 0x1b760038a9b0db9 0x128254dc3bd1629) (w 0x11c408b89451292 0x123c55b87b0962b 0x170c1de85a7074a 0x70406d84710b8a)) (q (w 0x23a451888ad1536 0x24a2518c867050e 0x145c2c34a9b877a 0x2cd656384a09647) (w 0x2a5259bc1170526 0x1a2409c4a958aae 0x123259dc48d1673 0xef454a4b3d8d12))) (q (q (w 0xb3259fc515152b 0x2cfc4724b41821e 0x28c643382871462 0x1afa55ccab903ed) (w 0x8144758741095a 0x17c0d4827b1382 0x1b2455a88ea895b 0x28c42384ad116a)) (q (w 0xa7c0e0800f004e 0xafc16282910c6a 0x974132826703ba 0x1d061d2848a895b) (w 0x4f255ac1130279 0x1b3c45d4b3f8326 0x1c5a5a2ca311687 0x20463be87179022)))))) (q (q (q (q (q (w 0x1d9c5a3c365059d 0x4445a4c7c30dee 0x2d140ee83bd1252 0x11c42504b4590ce) (w 0xa1c5a288e49697 0x2d3633686b6968b 0x29ca5a7c10f10cd 0x7745104b5188e2)) (q (w 0x2d4e1ad82ce9443 0x77432088eb169a 0x1eec5a78a211696 0x2d142e383bd0ec2) (w 0x2392510c2871462 0x145c43c49e393c6 0x9942a58aad0b0e 0x2d2e4758b4d149a))) (q (q (w 0x11c408b8b490941 0x1f440d583d31696 0x15f424384db13c6 0x2d1451086fb0b8e) (w 0x219c1438a310c82 0x2302510c3bd03ba 0xd6c5a688af05ae 0x1f0c37b8767059e)) (q (w 0x11c408b8b370942 0x2c743db8b4c8def 0x77437b88b511d6 0xde44a746f78cb6) (w 0x1ede08b8b510aaa 0x287a5a4c19f143d 0x21e41a58aef030a 0x7dc3db88a31692)))) (q (q (q (w 0x22ec32d8b1d05ae 0x28c45a28a210dee 0x13432083bd050e 0xa1e43385c70b86) (w 0x234c37bc4cb07bd 0x28861ec88e48f6f 0x1345108ad90f6d 0x9945a68acd050e)) (q (w 0x1ede32085c703ba 0x7da518cb1f0555 0x1eea566c04d0f6e 0x155448149bb9376) (w 0x113c5648a4d163b 0xef427e88a907be 0x2adc3e84b458932 0xb6c5a24ab78b12))) (q (q (w 0x171c02681dd159a 0x190432d828710ce 0xc7443b4acd8b86 0x2ab40d58293146a) (w 0x2afc45988a111be 0xb6c47283d9096a 0xa1c43385c703ba 0x1edc2e186410cb6)) (q (w 0x1ede3db8a8f159a 0xb32556cb4511c9 0x12d45564abf8526 0x196c3db82d711b2) (w 0x170c02681dd0c82 0x1ede14388670b8e 0xe32556c28711b1 0xef44f14acd86da))))) (q (q (q (q (w 0x2d162ab88ea93c7 0xf7a5a4c67b1625 0x2b444724b4b896a 0x1b3c2658b4b07b2) (w 0x1edc5568b49009a 0x125c012800e8f6f 0xb04110863b053e 0x276c58781cb047e)) (q (w 0x73c23f800e95a3 0x29e44ed82c10c7a 0x103c55c854915a2 0x12d426583df0816) (w 0x7c416d8b0f05fe 0x276c2e285c30c82 0x76400742ff809a 0x2b4631e847f1573))) (q (q (w 0xb32587c7d10b0d 0x22525a5c4a10c4a 0x2d562be87b705fe 0x190433c86590d79) (w 0x113c20787b70b8e 0x169a5abc04d07be 0x2d6e0078b598772 0xadc5ab863d08fe)) (q (w 0x17142e18641055e 0x13426582650456 0x11fe14f8b5a855f 0x2b425abc9db0582) (w 0x17141578b570566 0xace320804d0b86 0x1d863b087bb1695 0x1c4c09e80651195)))) (q (q (q (w 0x6ac08b87610df6 0x19e436488bb11ca 0xef4157865b0566 0x219c2e181dd0c82) (w 0x103c1158b550f6e 0x12d402684cb07be 0x19644938900855f 0x3a159c7b7050e)) (q (w 0xa7c24b8927805e 0xacc15f82c50c76 0xace157804d13b6 0x28a23fc2b108fd) (w 0x22ec48880a702ca 0x11fc16181c10102 0xacc283854915e6 0x219c2e285c303ba))) (q (q (w 0x15f43db82ff13b6 0xabc12e826716aa 0xf7c224840f0816 0x59602684cb096a) (w 0x125c2838a950959 0x204480800f005e 0xafc162863b053e 0x11240b282d714ea)) (q (w 0x132c15784b507be 0x276c43385c70c82 0x15f43db82ff009a 0x204409e408196aa) (w 0x2040fb41658722 0x1edc026857d05fe 0x2c3a040c28711b2 0x1a02133c19f0a3a))))))) (q (q (q (q (q (q (w 0x4fa143c6f1104a 0x288c54042af81ae 0xbfe25a8aac8567 0x1a0a23fcacb11d1) (w 0x11fa256c2a71456 0x219c3db82ff159e 0x1bda17fc3bd03ba 0x155c2c4447f809a)) (q (w 0x11fe25a847e8a93 0x12b2159c31f0565 0x1d8437d87571046 0x239418f8293022e) (w 0xacc1ad86bf0cba 0x170c0ee8641077a 0x219c0d585c50b8e 0x11fc36b844f07b2))) (q (q (w 0x11fe55687b70afa 0xaa2256c10f168d 0xb32378c71b13de 0x11fc58946fb820a) (w 0xbfc58388bb05fe 0x128c4c6858885ff 0x20417f88a888ff 0x20461d28a5c85ff)) (q (w 0x22b447481dd15ad 0xef41ec82ff0572 0x20604087b710ce 0x2ab404084b50ded) (w 0x145c5764081809a 0xfe42d142b981c2 0x1bde2fd8a7d05ff 0x2c0ed83bb0b4d)))) (q (q (q (w 0x1044337863d0546 0x109c23647b78dee 0x1042236c0a7013e 0x1bde37b87b70902) (w 0x278a3dbc4c30101 0x257a412c7b703ba 0x22d4459891186f2 0x2d0c32d82e3099e)) (q (w 0x2042e18641104a 0xd9454048258f6e 0x2c4c526890293c7 0x1edc1ef844f104a) (w 0x135c2e3804d0c82 0x48c59a48258102 0x2096412890093df 0x28ae19580e115c9))) (q (q (w 0x182a4d5c9ab054d 0x10e412c85038a06 0x2a5626b83de94eb 0xc2618483070c79) (w 0xe4217ec2fd06ad 0x2a64250435784f6 0x1eec56042d185a2 0x204424547bb9062)) (q (w 0x1eec28a867b0f62 0x102c1de855708e2 0x1eee02684d707be 0x2882408c3411615) (w 0x135c1ef85c50f76 0x1343db80810b86 0x20426788d9104a 0x1ede1dd8a5c8103))))) (q (q (q (q (w 0x1eee0fb82e50cb5 0x2a52412cb210b49 0x288655d86bd089e 0x1eea54ac4d511e9) (w 0x13454a8a2104ca 0x288626888ee8f77 0x2aec35e844f07be 0x99602681f704ca)) (q (w 0x1d8441888231451 0x229445b8117063e 0x2cda3b0c86311c2 0xfec41f482388e2) (w 0x16540538507108a 0x28a65618185034e 0x216418f8a3d1501 0x6142ca4a299452))) (q (q (w 0x228c1fd82b30a0e 0xace514886111a6 0x22d445988231139 0x17dc15943fb90b6) (w 0x1af41ad83fb0b4a 0xf7c227844908a6 0xef43b084c709a2 0x2cdc23888dc8567)) (q (w 0x23cc45688e9098e 0x19b44c082b310d6 0x1341de81dd0cba 0xfee4cc82a88567) (w 0x113c229c4d107bd 0x84c10782b30d6a 0x9944fd81f105c2 0x170c2e280810422)))) (q (q (q (w 0x113e02685c70c82 0x218c4708ac91149 0xacc35a854b089e 0x13410883bd03ba) (w 0x84c17081f113f6 0x171c0408265041e 0x83e32085c30b8a 0x190410783d91631)) (q (w 0x196c2e385c50b86 0x1eec48185c30c82 0x19042e185c70102 0x84621585a4841f) (w 0x180c52e83f90b49 0x9960c8813c8427 0x23ba159c31f0721 0x20410789030d8e))) (q (q (w 0xfe62918a2a841f 0xb42227c5691371 0x1bca2e1c3790246 0xf4c26d45c5821e) (w 0x186c355476187b2 0x15a425147bb8b72 0x18842dc48238786 0xa0c40848a38942)) (q (w 0x25624ccc3a1073a 0x167c15e4a298a46 0x17f41be4a2b8d2a 0x19b41a28695073a) (w 0xe8c144837c947b 0x8f415e4a95873a 0x2a6612086950c6a 0x173a556c5230919)))))) (q (q (q (q (q (w 0x2aee32085e10b36 0xfd2561c6110459 0x8f41624ac994ee 0x25fc2464acb8746) (w 0x17c4214acf9236 0x178432d4ad180ca 0xcdc1a3822c95af 0x4de59e813695cb)) (q (w 0xe8a56bc64115ad 0x114430c4af3836e 0x181c30489d4960f 0x2c3e31085bc9617) (w 0xf0c4ac897f0941 0x15a448c497f88e2 0x1f643f585bc9233 0x128416887c30c46))) (q (q (w 0x1f0e40087e885a3 0xafa3f4c0f50589 0x1b4c56b47eb8c6a 0x7741de85ce9003) (w 0x203e512880e9633 0x2c863268a258d0a 0x2c3c2504b378cbe 0x2cf6497880a961f)) (q (w 0x19325a1c64d0946 0x2cf424f497992f2 0x246a5aac4710c9a 0x25e448b4b57948e) (w 0x8401182c496b7 0x1934503848c8043 0x17742ec88c896bb 0x2d862fb85a896bf)))) (q (q (q (w 0x2d8e47283c31195 0x24622a0c25f0a81 0x2d5e091856916ae 0x15025b2c0490b9d) (w 0xe8c15f82c5053a 0x2da650b8aac96cf 0xaf25b5cb3d0c99 0x19142e74b6d8c72)) (q (w 0x2dc61d283f496df 0x1ada5b9c6390581 0x1bac0034b7584c6 0xc341ad839c8dd7) (w 0x2de61e182d096ef 0x1aa21acc22b06b1 0x202c32649f593ea 0x2df613d884c96f7))) (q (q (w 0x5ba3c0c7830f01 0x291c24f4b7f804e 0x197c2b4844f1703 0x3400481029707) (w 0xd2419c822c970b 0x2e260708aac970f 0x1caa567c471159d 0x197c352472b8f06)) (q (w 0x1944501838e9717 0xb2c1ad86b8971b 0x232a5c7c61f0cba 0x2d9c1ce4b918bba) (w 0x18a435e4b67868a 0x2ab448046bb8d76 0xc1c05e46bd90fe 0xc1e07a892c817b))))) (q (q (q (q (w 0x2d1a411c1111045 0xd3c54c492d8246 0x11062b28440869f 0x1a374c6e9000d) (w 0x1b9c00346e18dc2 0x7e377801e800f 0x2da373c705016d 0x1c2405b46ef8e0e)) (q (w 0x1c163a38224816f 0x892383c7490449 0x1dac17c42258e9a 0x1c263cf840885f3) (w 0x10223a3c7a10811 0x1e9c20447498f4a 0x10263d484088e9b 0x13d2223c7ab088d))) (q (q (w 0x1f842cc44f58f8e 0x1e7e3f285988ed7 0x16623d0c7df0b31 0x1f742cc47a58fc6) (w 0x1e9e40286268b33 0x19aa313c8070c4d 0x208433547a9903a 0x19ae40f866a8f57)) (q (w 0x1b9a393c8310e4d 0x20c422346e79062 0xbe641382f8888f 0x1e9a27ac82709e9) (w 0x1f6438d47a7904e 0x1ca63ec87288e37 0x1c92377c7d90ddd 0x1e0c38147258f06)))) (q (q (q (w 0x2de3c180b68e07 0x1c1239bc8190e6d 0x206438447059032 0x166640c85988e13) (w 0x1b82397c81b0e5d 0x206c38346e19036 0x1d1e40d87468e0f 0x1c323c1c81b0f41)) (q (w 0x2024398470d9012 0x1cee404873a8e63 0x1e423c3c8090f0d 0x20243f747919012) (w 0x1dae404876a8f43 0x1a3c4c7fd0f11 0x1ff411240078ffa 0x1d263fe8748844b))) (q (q (w 0x1e2a380c7cf0e01 0x1f3c3c9478b8f9e 0x1ba63e786e88f27 0x1cd23a6c7cf0e99) (w 0x1ddc39147358eee 0x1c463bb87108e47 0x279a3bac7770ee9 0x17bc545477785a6)) (q (w 0x1f3e3628a3c8f8f 0x295a3ecca050721 0xaa40e28297052a 0x48c1654295855a) (w 0x1da416547dd86ca 0x24643f0c8370fbf 0x1f8e091829306f2 0x1f962b785750821))))))))) (q (q (q (q (q (q (q (q (w 0x25523f7c2490d2d 0x277415447fd86f2 0x201e14988058c9e 0x20260e8829f0581) (w 0x20663278a030719 0xf0c453481b86da 0x9b41c0481d913e 0x207e3368a4d0d72)) (q (w 0x11e4410c3c50dc5 0x1d32413c49f0946 0x1f72418c5670ac2 0x279e45489198526) (w 0x2552502ca051215 0xfee1b2829307f6 0x194251ec94f1235 0xc944858a039406))) (q (q (w 0x2a2e1bf83a09217 0x27a54cc2910595 0x295204fc25f04d6 0x1242135c47508e6) (w 0x2e4e09f8b478d12 0xaa25cac51701aa 0x28464f6899b1422 0x1a6c34b824113d5)) (q (w 0x2ba657f8ae893d7 0x2bfe0f081e714ad 0x8b25cbc66d0d71 0x1b8a5ccc2890506) (w 0xd6c1cc4b9b8212 0x282e2a78a0a973b 0x161a5cfc0d1027d 0xb40814ba18aa2)))) (q (q (q (w 0xde4087894c8207 0x2e9614c8a569747 0x153c505898f0b0d 0xa6c1654ba78a12) (w 0x204a5d5c1091753 0x122a32bc6570e86 0x153c2c348138a12 0x2e5a5d7c509175b)) (q (w 0x742484bb18c8e 0x2ed62848ba09767 0x3245dbc1070271 0x2eee2bb84109773) (w 0x12345dec6250595 0x1c54389899b1266 0x1a5a5dfc10f0272 0x8943b84bc18ce2))) (q (q (w 0x1c3e003870e844b 0x2323b8c50d1759 0x7942de4bad885a 0xde42ae86a89787) (w 0x2f1e2178696978b 0xb325e4c0c50dd1 0x1b145cb4bcb83c6 0xdce1b986a6979b)) (q (w 0x2e6a55ac0531569 0x19409e4b9b8226 0x29960618a64979f 0x4f25e8c10f0595) (w 0x256c4a64bd38406 0x2f563ed87d10ed2 0xcba5ebc5150b15 0x1a12197c7050eda))))) (q (q (q (q (w 0xc6618c876d8cc6 0x1a925ecc6470d7d 0x1aa25edc25104a6 0x26da5eec25104a6) (w 0xbb41624bdf8d8a 0x9fc382875297c3 0x1d4e38487ac84ff 0xdc41644be388c6)) (q (w 0x188c2de4be58532 0x94412782ce97cf 0x2fae12882c897d3 0x1db25f6c2330d0d) (w 0x1c3c0744bef8626 0x1c3e02085bc81d3 0x2fc602c80d9027d 0x2fce1a283431105))) (q (q (w 0x205a387c03f0e1d 0x194c09e8bf58e3a 0x2fe61ad82c897ef 0x14a25fdc4590f45) (w 0x1b8c3e580c9018a 0x1a5a5fec7a30e92 0xd145ffc2c30c6a 0xd8433386a69803)) (q (w 0x301636288ba9807 0x1952603c9011206 0x11ec24b4c0997ea 0x303603283f29817) (w 0x15642c484390d45 0x30461b0838c981f 0xe32609c0ab01d1 0x82260ac31306be)))) (q (q (q (w 0x8d45f64c178032 0x30660ff82cc97db 0xfd460dc79d1029 0x307e3fd860a983b) (w 0x1a92610c369071d 0x10bc4db4c238cce 0x105420c891e984b 0x309e1918a56923f)) (q (w 0x1d3a608c3131821 0xe32614c27104ee 0x11ec2574c2b8f02 0x79e0f385bc985b) (w 0x122a601cc0313a9 0x1df41c64c2f88e6 0x256c3544c318e2e 0x27d64fa838e9867))) (q (q (w 0x24cc4ad8b270595 0x30d64ad86a6964f 0x1a8a61bc1e50411 0x24d44174c398c0a) (w 0xe6a61dc10f027a 0x1d9449d4c3d86b6 0x2ee45f886e2987f 0x197c49f4c41956a)) (q (w 0x1da43f64c438aba 0x15642a7874c8fdb 0x15642a787a2988b 0x204e23988128a9f) (w 0x30cc3e84c478e9a 0x17161b285c49867 0x4f2624c6c1136d 0x161a58dc20b1636)))))) (q (q (q (q (q (w 0x14742c34c4b8a2a 0x313e31a82c0989b 0x314608283bd095d 0xb2a629c3430589) (w 0x2c9a62ac7791266 0x9a40fb4b2786ce 0x2cb20fbc5cf0b92 0xc343434b2d8e2e)) (q (w 0x26764ce848c98af 0x9b430b4c598b0e 0x2ec65d88a4d18b7 0x1a8a5e3cbc71891) (w 0x1a8a624c587131e 0x15fc3404c5d8cbe 0x15741b689f498bf 0x318627c863c93eb))) (q (q (w 0x3082631c79507a1 0x354556427584ea 0x319e1f4813c98cb 0x31a608783650595) (w 0x17e41d6878b0fe9 0x123411d801b18d7 0x43c1b2818298db 0x31c6027821a98df)) (q (w 0x31ce1b181e90591 0x2e6c63ac1eb0599 0x31de3a7874b0dd2 0x162263cc7d70b0d) (w 0x20343284c7b8ab6 0x2c8263fc99b18fb 0x28043264b218c3a 0x320e2c38c818faa)))) (q (q (q (w 0x83e2e4820f0b95 0x1a0a642c63f0d3a 0x11441f04c87863e 0x269c40a43e18b82) (w 0x6a423085888b83 0x322e0d28b229913 0x2b2a646c47116b9 0x2b2e365837d0682)) (q (w 0x1932647c6d116cd 0x152c24e4c918bae 0x17dc2d54c93925e 0x2d960238b64992b) (w 0x127a64bc61d093d 0x24fa4c6c587131a 0x1b145a64c998c3a 0x3276091891a9937))) (q (q (w 0x24fe49f861d1319 0x169a64fcb730b4d 0x48c5674ca18c56 0x32962d084969947) (w 0xafc31a863b0d32 0x32a62cf8694994f 0x2062e480810b95 0x127a2a4c1990a91)) (q (w 0xfac2de4cab925e 0x1f4434285830c36 0x24bc49e8a6d0f86 0x11c448687bd0f82) (w 0x168a1f5c3c30a2a 0x17dc656c5e10b36 0x29b43438caf874a 0xef455d4cb1927a))))) (q (q (q (q (w 0x32d6077800e9967 0x2a243e8861d1955 0x150c4be4a898b12 0x2a1c2c34cab8696) (w 0x17842cd8080950f 0x4543754cb78c82 0x10244138cb98216 0x11042234cbb8f46)) (q (w 0x6d45cc83a28883 0x32f64cb85bc888f 0x2a0a65fc63f172d 0x262c44c4a838682) (w 0x330e36486b89983 0x228e49787e71145 0xe4265ac0fd1969 0x1a92662c32317da))) (q (q (w 0x2e92663c65f12f6 0xb3c1658bab03d2 0x139c277848c974b 0x332608b84a089df) (w 0x122a59ecb3d0ca1 0xc0c2a04ccb98fe 0x202a666c3a3073a 0xb2c3288ccf9266)) (q (w 0x334e2cd863c99a3 0x2e5266ac2930551 0x2d1c09c4b95833e 0x335e38e8138968f) (w 0xb1415f829f124d 0x33660698138924f 0x125a66dc1ab0271 0x249e07f8343124e)))) (q (q (q (w 0x124266ec5ef0439 0x253a66fc0d50a2e 0x322a670c55506ce 0x1b3c2224ce38aaa) (w 0x339e4f882a899cb 0x33a62ab818d1319 0x202c3284ceb8246 0x202c497895c99db)) (q (w 0x2cf42504cef8ca2 0x183c1e985c899e3 0x33ce2cd83d38c8a 0x33d616c81d10589) (w 0x1aea60dcc1b07e1 0x3841544cf78aea 0x33ee40a865099f3 0x19241ea859b03ed))) (q (q (w 0x33fe1a5869a99fb 0xb12680c34b0d2d 0xb4c1624ccd999a 0x150c34c4d0383a2) (w 0x19b41a486949a0b 0x43c1ad82ca9a0f 0x341e2fe8d069a13 0x2ab2685c731038d)) (q (w 0x19b450a4d0d98fe 0x1f7e3ef87c49a1f 0x194440b876918d1 0x17ec34c4d118526) (w 0x34563b487dc9a27 0xafa68bc6cd1429 0x17ec34d4d1985ba 0xafa68ec5391a37))))))) (q (q (q (q (q (q (w 0xa4c5e84d1f85ae 0x348e3b489549a43 0xe3265fc6c1197d 0xa4c3d34c5598aa) (w 0x349e1bc8d209a4b 0xd945484d298ed2 0x34ae18f892a9523 0x5fc394c7290ecd)) (q (w 0x34b60878c6906ca 0xb02697c5ff03b5 0x18409e4d3183a2 0x1ad462d86b89a67) (w 0xaa269ac63f18b7 0x294c4054d378186 0x334269cc65114a7 0x17743294cd18c3e))) (q (q (w 0x34f616a8b669a77 0x33ea69fc3451a05 0x350609e8cfb8e36 0xd946a1c1910719) (w 0x335a6a3c30d1a8b 0x335e3298817021e 0x180a501ca030721 0x166c2d34d498496)) (q (w 0x15b62b68a0c9a97 0x4e26a6c6d10889 0x339c2474d4f821e 0x354e1b3838a9aa3) (w 0x35562b786730a09 0x112e225844d0d75 0xa4c6abc3670595 0x356e12486029ab3)))) (q (q (q (w 0xb126aec64119a5 0x29f41dd8691005a 0x74425a85a70b4a 0x26443544d5f85b6) (w 0x3586344813a9323 0x25826b1c2d70cb5 0x155c2c34d658526 0x6c407a816a9acf)) (q (w 0x35ae0cc838c9ad3 0x35b629b86c312ad 0x35be0e880ed0581 0x169a6b8c24503b5) (w 0x45c4b24d73892a 0x35de06d89449aeb 0x295a6bcc9510599 0x31cc166835d0156))) (q (q (w 0x98c30c4d7b8592 0x74414e82bc9afb 0x271e14089c69aff 0x1722678c47119e1) (w 0x139c2044d818c8a 0xddc4ea4d838842 0x27a444e4d8586e2 0x361e06a80db10e6)) (q (w 0x1baa6c4c35110e5 0x29b26c5c0cf01c6 0x12042b64d8d8a2a 0x11ac208456d8a56) (w 0x175c47b446b88ce 0x45c4a882ca9b1f 0x8b26c8c92f1266 0x1a5c349824905f6))))) (q (q (q (q (w 0x36560c38cd89b27 0x127a6cbc7690f71 0x36662388111167a 0x1cc40928bcb038d) (w 0x366e3a7874b0dd2 0xca415382390d0d 0x12826cec93d13da 0x1da449782cd0086)) (q (w 0x367e09288171016 0x28626d0c435079d 0x36961b38da38aaa 0x369e3b38a971235) (w 0x24826d4c9550246 0xdb459e849f12f6 0x302409c497b8ad2 0x30c661881389b57))) (q (q (w 0x2b4e03283c315a5 0x16f26d6c3a50b55 0x155c5aa4daf8786 0x19445fa813e9b63) (w 0x36ce67d813897eb 0x127a4bdc11112f5 0x1e443fd4db58a96 0x36e60c981389b6f)) (q (w 0x4fa4d8c9b1093d 0x24cc5bd4dbb80be 0x36fe31d82c09b7b 0x37063298ccf0599) (w 0x2742563cac7093d 0x155c48d49d1868a 0x37160eb8b2e9b87 0xfb26e3c0fb1a05)))) (q (q (q (w 0x18cc2574dc9883a 0x37363b48b409b97 0x33226e7c0c315c1 0x1b1c32d4dd18f7a) (w 0x15543514dd38c7e 0x1b246b14dd58cbe 0x376628a89589baf 0x193a6edc5f90d05)) (q (w 0x11842c54ddd902e 0x378608284ae9bbf 0x37363278dcd102d 0x378e16983351afd) (w 0x172c6f2c45107bd 0x37a603781489bcf 0x359a6f5c3b3092d 0x1f426c4ded8326))) (q (q (w 0x14f434b4def8292 0x37ce31984969be3 0x14a26fac9df054d 0x1dec6a24529882e) (w 0x37e628a8ae89bef 0x1ae26decdbd1501 0x10c46a44dfb8cba 0x341e3628d069a93)) (q (w 0x2026ebc63f1bad 0x18fc66140818c82 0x35a61a18d689987 0x31ba6b7c2d91add) (w 0x19b45e34c6f8322 0x9d60ca8274978f 0x2ec23bbc6c50eed 0x6644fa4bb18c8e)))))) (q (q (q (q (q (w 0x34b60c88d2c93eb 0x2a226afc5ef1abd 0x18ac2e84a898aaa 0xa7c6b745cd8b9a) (w 0x2f1e3608bc68ba3 0x3a48fc51f123d 0x144c2044d6f80e2 0x3445e44dfd8a12)) (q (w 0x2ffc3198ca481a3 0x150c5e4c6970d36 0x2172652c0ff06a2 0x200a031cad100c6) (w 0x1b0c5264dff8f3e 0x380e08b8ace9c03 0x27a2702c53d10e5 0x1a6a703c66f0a66))) (q (q (w 0x24bc6bc4e098856 0x25246644d799266 0x194705c3c30276 0x11e408584a09c1b) (w 0x246a708c3c31c1f 0x25fa4a4c1391292 0x26bc5564e13822e 0x26be30f86250d0a)) (q (w 0x385617782f10591 0x94c1288a8d0b75 0x385e1e185b8951b 0x2d7270cc1170275) (w 0x42c24f4e1b8c42 0x19342e0858a9c3b 0x387e1e184a08b83 0x38863238481095d)))) (q (q (q (w 0x1b74204850f0915 0xa6c1664e238dd6 0x20a42454e25823a 0x20a649e899b0a3e) (w 0x122c342801b184d 0x309e49e899b091a 0x389e36f870b01c9 0xefc560843707e5)) (q (w 0x38ae11881c89c53 0x1702716c27908c9 0x9a410b4e2f88c2 0x16a46a480309c63) (w 0xb145b983450772 0xb5407d8075039e 0xee62ae8b448063 0x18f25a2c6110b99))) (q (q (w 0x1932356c6af0d5a 0xde450c46af983a 0x2d6a60ec1230ad2 0x74410b4e3386f2) (w 0x38de2e8800e9c6b 0xb5471a4e3980de 0x38d40f78e369c6b 0x271c40880311c72)) (q (w 0x20ea018cdc7066a 0x174a6e3c18d032e 0x232a561c6451586 0x1b045264e3588c2) (w 0x4740928e269c6f 0x15cc2574e39822e 0x28943284e3b8c8e 0x38f61918684944b))))) (q (q (q (q (w 0x38fe0888561093d 0xf3a720ccd10d49 0x364721c6eb0f2a 0x2ee409e81390076) (w 0x3641d5848e9c8b 0xf3c3c787470dc2 0x5dc1678bab0086 0x266c4978cc91c8a)) (q (w 0x202c2b087690e3a 0x194c5aa8817101a 0x1a4a1d5c11108e2 0x4441324e458bfa) (w 0x162420b858684cb 0x392622c89d49c8f 0x23da6a1c36d1a85 0x133c46c4e4b8c0e))) (q (q (w 0x6645574e4d90ce 0x393e1b6855d0dda 0x3946374873d03d9 0x394e29487490f95) (w 0x5fc0c0803d0dd5 0x56606e81590196 0x53c0bf803d0301 0x56429480cf1b16)) (q (w 0x102438487230f92 0x161c2c48e470872 0x1dfc4d387790e4e 0x1a9c3338e4f071a) (w 0x1aa40cc89171416 0x2aba01ec55d06da 0x362c204415981b6 0x30ae61588368a53)))) (q (q (q (w 0xf60cc836d007a 0x38da727c6df0df9 0x190447e4e558c7e 0x45c4a44e578c7e) (w 0x30a272dc0d51cb3 0x39761c6839106ba 0x28ea626c1a51899 0x2bca51dc2bd0042)) (q (w 0x13dc2084af395ca 0xb3431185ba9cbf 0x205c40587690fce 0xdf2730c65303ca) (w 0xd6c4aa4e639a0e 0x38262148e089ccb 0x8625b0c63916c1 0x287a011c21f0046))) (q (q (w 0x21d446888c3030e 0x92c124816e9ccf 0x1c243e485248497 0xaa400c8a588a4b) (w 0x9041cf4e69854e 0x362c3cf4e6b8492 0x3962736c3c3078a 0x8ac1aa4e6f8322)) (q (w 0xf742e74e71844e 0x39d632481f31ce7 0x1e8a73bc0ab1c4d 0x33e273cc5530a9a) (w 0xe9c52a4cf9863a 0x39f628a8a429cf7 0x39fe14981170595 0x203437c899b15cd)))))))) (q (q (q (q (q (q (q (w 0x7742e54ae7902e 0x3a0e02483de9d03 0xf3a742c0c31399 0x1e8a743c7a30f22) (w 0x48c5aa4e898ed6 0x3a3609182d09d17 0x1da4747c1e51501 0x2cce0f28b329d23)) (q (w 0x68c749c5170b81 0x3a5e0c7813c9d2b 0x83274cc1e50415 0x36c09d46578cae) (w 0x3a7638e813a9d37 0x365274fc6231c2d 0x3a8e3ae8ea18e36 0x3076497895b1839))) (q (q (w 0x3a9e3288ea59016 0x35e2754c3bd0b99 0x45c2514eab822e 0x36b60e08dac9d5b) (w 0x3322757c06516e1 0x1692758c2cd0c4a 0x47424f42ff85fe 0x3ad63228c9a9d67)) (q (w 0x3ade2aa8ce10945 0xb2275cc43714a9 0x202c3b4895b0dda 0x2ef46644ebb902e) (w 0x24bc40b8769022e 0x12ec2294ebd9016 0x3afe1b189d488a7 0x39ba760c29f0579)))) (q (q (q (w 0xc6c3a84ec381b6 0x14545804ec5861e 0x3b26371854e9d8f 0x1da40f28be7145d) (w 0x2f9e40587e7102e 0x1a23cac6eb0f29 0x4945874e4f9c9e 0x6ac1c74b0f8796)) (q (w 0x198428786809d97 0x3b3e03282649d9b 0x832768c1230de9 0x288c73f4ed380ca) (w 0x3b5632f86829447 0x33844a887e10d51 0x3b5e2aa811706ce 0x293a76cc92f1c3d))) (q (q (w 0x338475b89510b6e 0x45c1b38ed70aaa 0x3b5e06d8a10949f 0x31da3f0c9510fc1) (w 0x3ab276dc0d7018e 0xa641644edd8aaa 0x2f965f2827e9dbf 0x3b862ac86070d45)) (q (w 0x3b8e375878d075d 0x1192772c7050fe1 0x106c2c544658ea6 0x308a3a9c45d07ea) (w 0xa941754ee786c2 0x3bae03283f49dd3 0x3bb63a581e30dc5 0x3bbe33084e70d01))))) (q (q (q (q (w 0x3bc633183170d05 0x2752779c3a51411 0x144c2c54ef58a26 0xec01c8eb09def) (w 0x10c3754eb1822e 0x3bee38387389df3 0x7b254cc35b1531 0x11c44144efb9df6)) (q (w 0x3bfe39c81ec9dfb 0x33fa6d7c1dd1b5d 0xb3a67fc6d10a7a 0x1da448c4f0183ba) (w 0x3c163298f03902e 0x1952783c1e514a1 0x186c2dd4f099d4a 0x3c3621c89d49e17))) (q (q (w 0x1f72787c1e31c4d 0x3c462ab812312a2 0x202c3b48f13925e 0x3c5e32a8f15902e) (w 0x35aa6d8c1231b61 0x35ae32a88170f02 0xe2c54081fd054d 0x3c663c087690df2)) (q (w 0x2aaa78dc63b095d 0x1be44cd8cf90c4a 0x3c7e07186e29e3b 0x3c8602981150275) (w 0xec791c0430415 0x1e546d04f25879e 0x368609286ea8f2b 0x1282793c6c3172d)))) (q (q (q (w 0x3ca665c86eb0796 0x21f447d8d0f11f9 0x13ac4014f2b91da 0x3cbe21f8c5c9e5b) (w 0x1d263a487cb0a4d 0x3c8a203c4070a4d 0x32e437584a100a6 0x3cc63308a249e47)) (q (w 0xd8c5d24f338a1e 0x36261a28d88974b 0x14b6296853b0821 0x128429dc0430411) (w 0x149a79ac11500a6 0x19743514f378f92 0x1fc43318dda9e73 0x1fc6287870913aa))) (q (q (w 0x3cda5aac11116a9 0x2a726edc7090fe2 0x4ec21e806500b2 0x13bc20d81110942) (w 0x1c74238848d091e 0x24bc406899b102e 0x3cde5aa86531016 0x3c8c3758e2b1e69)) (q (w 0xd9c35247358e6a 0x19ae33588029e47 0x79474c8e2b0411 0x3cd63748e430e66) (w 0xdd4311860d0b75 0xeac0f28b33059a 0x1cd43ff87e70ed2 0x24bc15288170e8a)))))) (q (q (q (q (q (w 0xeae23886531016 0x3bac37184170f45 0x1e7424483ab078a 0x128406480d9102a) (w 0x194c405892f1c7e 0x38ac10545bb88e2 0xe9c20447ff8412 0x16ec24583ab1667)) (q (w 0x20344cd85691c7e 0x32439a84a1087a 0x1d14405892f01b2 0x11c41528653102e) (w 0xeae5aa8f370222 0x16ee00b83e70db9 0x10f400b83e71539 0x246c27784a10276))) (q (q (w 0x11c4246848f0836 0x205c38e81110e6b 0x202c497880d1336 0x2252775c65316ab) (w 0x89419843ab8756 0x22a279bc233044b 0x3bac1d58f3b81b6 0x137c23384108757)) (q (w 0x1a5c2ca85fb0cde 0x1b4429e8cff0696 0x6ac2e04467836e 0x21ac3618d0e9dd7) (w 0x2164431886d10aa 0x102408e86ea9a1f 0x3cfe2b784109e7b 0x143c4ea83131bb5)))) (q (q (q (w 0x79453486dc9bb7 0x2952534c5bb0786 0xe8a7a0c3a9077e 0x2dba7a1c3450da2) (w 0x200a5b7c5e30b36 0x2dbc47b4f4585e6 0x148452a4b6f9196 0x305a7a3c0df0a22)) (q (w 0x641064c178026 0x11941fa4f498026 0x9cc3a54f4b877e 0xb540de8f4284e7) (w 0x70c18d82ac9e9b 0xdce33383729e9f 0x393a7a8c1c51399 0x70c4a0409d813a))) (q (q (w 0xbbc35349418526 0xefc1d64f538cce 0x1f243e587090f12 0x3a223c4c41b0a4e) (w 0x16623e5c3bf0786 0xeb454e87850792 0x1e2433f88030f96 0x1d3433545998836)) (q (w 0x1e8a335c3bf0f96 0x9ca3c2c51f0a1e 0x381445b427384f2 0xd7c1b4874a84f3) (w 0x101e20184069c0b 0x3cb204ec09d0415 0x123c20d8f410f4a 0xf0c2388293091a))))) (q (q (q (q (w 0x2a040ff83f49d13 0x123c20d86dc9eab 0xbcc3d54f57891a 0x2e1c4be4f5989d6) (w 0x38c7a84f5b90d6 0x105c17b8f549ea3 0x122427585270f56 0x82a17bc0e10f9a)) (q (w 0x366c0ef8a8104a2 0xf9c1d384090cd2 0x11c40e182f70916 0x83217bc3bf0526) (w 0xcc4245823307ce 0xbdc15382f31eb2 0x836070829308e2 0x1e143308b330915))) (q (q (w 0xa4c7368803041a 0x8361df876f08e2 0x385416482f502c5 0x393c04d82730532) (w 0x107c7218f3503ca 0x1b8c24486dd0806 0x19ac7a282a88137 0x11c43e58f41052e)) (q (w 0xbce16a82c482c7 0x58a17ac6c311dd 0xf147a04163878a 0x4846c542f7874e) (w 0xe9c17b84090942 0x159c2b080cf08e2 0x128401d853a89d7 0x9c6b8453b8242)))) (q (q (q (w 0x19ae09084a08cd3 0x22da3b7c6d111e9 0x23023e5c6c50d86 0x1b7a3b7c7cb0ede) (w 0x1e243e484a1023a 0x1bba3c4c41b0a4e 0x16fc3d246ef823a 0x10240ef88030886)) (q (w 0x25046cd87a91d12 0x1c3748f570dd6 0x205418a815b0dde 0x202c7a887e70ed2) (w 0xa4c15484ef1b3e 0x11c4246848f0836 0x27340e1880d1336 0x1ea632988170df2))) (q (q (w 0x1b8c0b1811d0941 0x154c2aa8e79153a 0x13bc20d87a90f12 0x20344cd848d091e) (w 0x205c37c8f51125e 0x194c1498d9f1016 0x794721416388e2 0x13ac25082cd0f13)) (q (w 0xa4c23881230ace 0x1f2649787a9819e 0x1284166820d0f11 0xa4c49784710246) (w 0x83606786e31b16 0xb2c0f2869f1bfd 0x15a41064789859a 0x3c143e4848b080e))))))) (q (q (q (q (q (q (w 0x20344cd87450ed2 0x38440588150f3a 0x3a2c0b18d8b0f9a 0x367c40b86f91ea2) (w 0x155c23886530526 0x139c29341639d16 0x16fc0ff83f2841b 0x1f9c3c6879f075a)) (q (w 0x149e40a879d1016 0x1f261e2805707e1 0x1f2e28f82710fe1 0x1fc61c581770fb1) (w 0x1bac29347cb8f96 0x3cf408e84370886 0x19fc2cc88030942 0x13bc15485150a3e))) (q (q (w 0x24bc246848f139a 0x3d44406899b1712 0x367c40588170df2 0x149e23886530526) (w 0x1e122ccc1e50b7d 0x149c06786e30ace 0x3d4423882931b3e 0x2cce32988170df2)) (q (w 0x149c59987a90915 0x58c49787691d16 0x1be47a8880d1336 0xa4c6cf880b102e) (w 0x1bba0b1c4710ca6 0xf1433545278296 0x1ea63c587328cd7 0xfc1f987ff075a)))) (q (q (q (w 0x10f421b84a1006e 0xfc2504b338002 0x1ccc1e280570ffe 0x4599874d153a) (w 0x12841e58f248003 0x14ec3e481211c56 0x1e3c06680df1e8e 0x1d343a387490e66)) (q (w 0x29523e4c48908e2 0x2cce2b085670002 0x3a1a6b8c0cd1e8d 0x12840f2829b1e82) (w 0x48c2b3892d0fba 0xa6c2934dff88e2 0x37fa293c79d1666 0x205c3b4892d03c6))) (q (q (w 0x106c277880b125e 0x266c238848d091e 0xf3a6ffc653101a 0x1e3c00183a914d2) (w 0x43a487470a4e 0x1d1409185670942 0x1e74405892f102e 0x123c20d84ef102a)) (q (w 0x20344cd8471091a 0x184470045278ca6 0x4745d44e2b8c8a 0x6c17b8e429753) (w 0x2dbc00983f49c9f 0x35c420b89031c4e 0x794727848b0f92 0x24b45d481dd03c6))))) (q (q (q (q (w 0x205c3a2876906ca 0x20543ce880d1336 0x24bc09184a1077a 0x35c623886531016) (w 0x21c444f80cd05ed 0x1a5c1a580cd89a6 0x39b429e80cc9cdb 0x14841a58870819b)) (q (w 0x122c28387c90d2e 0x22bc44e866d019a 0x1dbc23888a510b2 0x23040de8d3c819b) (w 0x1f263b7886d11ea 0xb540de8acb0739 0x219c1a288ef1597 0x3343e4876f1176))) (q (q (w 0x1e7423881230942 0x266c405892f102a 0x194c40b8745101a 0x15a42b385611ae2) (w 0x33648085270186 0x78c69ec03b0ffd 0x78c69e84a09ae3 0x1cbe39786e1024a)) (q (w 0xf3a69ec5fd03b5 0x58c0664e6d83ca 0x22ba744c3ab1d16 0x8c413f47c98f92) (w 0xa643988be904e6 0x367c29d8d711e4a 0x1cbc3c78e4f05ee 0x205c3a2876908e2)))) (q (q (q (w 0x9ce00d880b125e 0x3a2229dc2991005 0x162a397c1fb0cf6 0x305c0724d718346) (w 0x155c3974e4f9c4a 0x98c408472f9d16 0xb540de8acb0742 0x19144328e898d96)) (q (w 0x23bc36586bb171e 0x22ec4548f359206 0x2bc5d4880306b6 0x152c4188b330f4a) (w 0x205c3a287690186 0x15a400d88150f3a 0xeac74581631b62 0x202c497812303f6))) (q (q (w 0x297279ec4710ca6 0x22e4458859b0bc6 0x3cd43c188029e83 0x2ea41e7835b0f1e) (w 0x152c1398005015e 0x159c2b488170ed2 0x104c1d38f410ac2 0x12840618e8b1e7a)) (q (w 0x194c405892f0246 0x1cbc6d883a508e2 0x22a40fd83ab02c6 0xd6c79a427382c6) (w 0x30c0578ba91006 0x14ee331853a8f1f 0x4c7a48e2d07e9 0x22a43c788ba9c5b)))))) (q (q (q (q (q (w 0x14ec3a78e2d01ca 0x393c0f181df1d0e 0x1c24386876b0f5a 0x148c28f87851062) (w 0x15a42b380cd0942 0x152c1d581630246 0x205c3a287691b62 0x20543ce880b125e)) (q (w 0x266c139848b09ce 0x3a2c2388653101a 0x6f443d427383f6 0x26c04e453b8362) (w 0x105420f817702fa 0x2ccc1678e1f0942 0x1c9474584710246 0x389c40a879d0e06))) (q (q (w 0x58c1d58745182e 0x24bc3f38b0f03f6 0x1da40f28e251016 0x148c2458653102e) (w 0x38945878c171c4e 0xeac0b1847103ca 0x1d143b4827303f6 0x24bc406899b102e)) (q (w 0x334329880b0fce 0xeac0b18e8b1b62 0x5e45d4409b83f6 0x3a1a04ec29b0dde) (w 0x11c400082f714d2 0x205c3a281631d16 0x20543ce880b125e 0x159c250809d0ca6)))) (q (q (q (w 0x205c3b488150246 0x13bc247880b125e 0x266c246851f1d16 0x26c2388653101a) (w 0x42ab85268003 0x604d81631d16 0x26e3e582770fe1 0x200c10385b50f49)) (q (w 0xc8c33f8c290392 0x1d34398809b0626 0x2bc250843d0f0a 0x58c2388e271cee) (w 0x205c3a287810756 0x202c497880d127a 0x3a2c27380010ca6 0x376a04dc51f03f6))) (q (q (w 0x3d2413882770ace 0x3364858000813b 0xd944968ba91e1d 0x58c238848b0036) (w 0x266c40b87690756 0x7ec0008653101a 0x78c4964163819a 0x194c40b87690136)) (q (w 0x2740b180cd0002 0x3a2c06681630a3e 0x203449e88170e8a 0x26e6d880010ca6) (w 0x37fa04ec3630e9d 0x60008e8b0136 0x6000872f1201 0x104204dc36f13a9))))) (q (q (q (q (w 0x58e29580cd8a72 0x5f600083ab10ad 0x2da0e4c6cb11dd 0x36c5ae40b78296) (w 0x367a0a5c89d10b6 0xeae6c582738526 0xe8c20fc34106f9 0xdf41ce45278742)) (q (w 0xa0414288110e07 0x2d8434345278a4e 0x744384c30d0582 0x1c96169870d9a06) (w 0x21ac68180d517e5 0x122c1d287248e5f 0x1934406899b127a 0x1cbc061817d08e2))) (q (q (w 0x1c96646817d0186 0xe741d1828506f9 0x1e3e79d88668e5f 0x2252392cc8d0e4a) (w 0x155c0e447a58002 0x18bc31a837d0d72 0x74468182c10682 0x1eb606182df0a96)) (q (w 0x266c49784eb0915 0x134c406880b1196 0x22a42ab88ef0ca6 0x367473447cb88e2) (w 0x27f4070853a8fe3 0x1e943d687ca8a77 0x13ac45747ad8e4a 0x23d426988d10e1a)))) (q (q (q (w 0x24bc24583a50aae 0x2034405899b127a 0x30c3d689090c9a 0x1c943d282df08e2) (w 0x1c2416244eb991a 0x179470f88b88e13 0xb0a386c8891342 0x16ac31c85f718ae)) (q (w 0xe9438687258b4e 0x266c49e892f0916 0x45c329880d1016 0x74442d88bf0186) (w 0x11c40a580011112 0x1c223d6cc8d09d6 0x2552384c96f03a2 0x39a418b874b06ea))) (q (q (w 0xa4c1398d9d0dc6 0x6c384889d019e 0x266c49e848b074a 0x205c40687690df2) (w 0x222423880c30c9a 0x1eb427588bf0002 0x119c56f44eb991a 0x34fc06d8487114a)) (q (w 0x155c5ae80c310ce 0x152c32584710932 0x271a233c17d09d6 0xb1415f8777053a) (w 0xce44e34709868a 0xdf44e383a08eef 0x1cbc1a483390f5b 0x25be0de87cb8d8a)))))))))) (q (q (q (q (w 0x21bc1a5853d12f9 0x30c744888701c2 0xdf44cd86bb091a 0x22443298d07101a) (w 0x2686362800108e2 0x378c68389c713c9 0x279616f86c5068a 0x2d7416f853b0f95)) (q (w 0x11c42ab89a113ca 0x14ee23384eb0a96 0xe740b58303138d 0x22141a5853d1436) (w 0x4bc06187c901c2 0x23d40de876f05be 0x3d0c6f189c68607 0x2c741818b5c8f93))) (q (q (w 0x11c4233853b1136 0x1372181c4eb0002 0x192c24c84870afa 0x21cc06a8b5c88cf) (w 0x119c3b788b7142a 0x19b4238885b0296 0x52e27583031182 0x119e317829d103d)) (q (w 0x22242a584dd9a62 0x22e229dc0c30002 0x48c322880b1db2 0x260c19f881f0c9e) (w 0x3844398279136a 0x11c429d889d04f3 0x52c4608c8d0a96 0xc0c2ab84eb0ede)))) (q (q (w 0x266c13c848c867f 0xcfc4e78653101a 0x23040a585570ede 0x423884eb0606) (w 0x11c41d5414b8a96 0xc0e662874e84f3 0x9cc06782930fe1 0x2fbc181433f863e)) (w 0x607 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(3,220453289377796),(15,124521868339641412000743429),(16,846777897163235461),(17,8560118009301034123397),(24,959372835650085017),(30,572010483352567861),(49,900803498021822473),(64,9187550532977523703905),(77,3320765255824324280364),(78,1819489987813916716),(79,7047444454062500708488),(91,130869245464507622292094995),(94,12081062043),(102,1139534415615705294),(104,1823973793681547270),(116,25389360799403214108672004),(129,7822306782151550607506),(155,227806659927586938473215590408),(165,311997463743309831686675144768),(172,210469454010749894714980565017),(177,139103322218702),(178,19647258394216945212899336),(190,6198790622437203173461),(228,141304358510688),(243,108202698242201285109817351),(251,74357498236005667501834374),(262,105181121531400815439872028),(263,75264709141079201391853694),(264,1044959372122824868),(265,76170886942897517291208872),(274,37479061866046405432672284),(293,8744747577974843482260),(306,1261055728781828104),(307,15200680120022714261529),(309,3136320334185749331972),(313,1697904893777846279),(314,175926222905361),(316,15091134557188392394773),(319,2361444477154332344336),(323,1878069772278399068),(330,762589200042650530363560067078),(343,10330415389651463372805),(345,11806479192865219412000),(348,38386973832974677473402909),(360,257522661221316976362240917526),(377,7121289988698641997972),(378,141304359002208),(379,27204041057644087159070738),(380,126035017979635242799349786),(382,9298023808193998979227),(383,8707908162161353261224),(385,1000370411501929859599521136672),(386,9076816018191838306482),(387,869294245831483545),(388,1108009767241474203),(396,1711436584052023325),(407,19345063877848428137775132),(415,4650218570880765066940082095757167911405682709),(423,9445872477612233072813),(425,139100905914525),(427,11806208974137992675345),(428,9298023808193663434908),(441,210015244501051),(446,140200686117036),(476,139652338819167),(489,9408884439714182586569),(496,1076488417469587590),(501,2535556245424471096730552237522982),(508,562996686222671901),(509,391848905736101908),(515,12839492374438441771036),(516,224306412503116),(527,1148524020670898357),(544,68629144009654251201440942259461283910),(546,9445872513898734166197),(547,77378373745327715944472721),(549,1153061706366836926),(551,1720444884831887425),(553,1121520016099434630),(562,3542180230654153293840),(563,77380661434346623454322867),(565,123709689569481),(566,554659404659050867546205044872),(575,29319919505397767626555414),(585,7859263343236157448361),(598,170428664692761),(622,5192928284427612482257012896637076),(630,12986944727088527310875),(631,1531276106215890964),(633,837769048171552933),(634,126035018123768025208995866),(638,16711753812),(641,4095636594410358423596),(658,29017651170518961356374044),(659,77380661164109754352869536),(660,27203967239144242988359686),(662,123709890871453),(664,121510330744989),(672,105015844151461),(676,1585320400987488321),(679,1783495277937418316),(694,1139534415481462938),(716,13208364209916567142441),(733,2804224892711754342406),(736,4464580493531446640672),(737,4685864852974482112550),(738,292754868647698440),(742,1071984270166769830),(744,99517144965267),(787,1927607717301207090),(811,4464580466589988847624),(820,98967322140813),(821,1540278906820042759),(836,2793753),(854,9482775003198496850098),(855,4464580484184322637832),(861,1153061708313116862),(862,12544920962996204355604),(878,2804229396311381688324),(879,213856219611140),(880,216055242866692),(881,218254266122244),(882,33551454981403057256972292),(883,124824616366432827151122451),(884,222652312633348),(885,224851335888900),(886,1720444882952634419),(887,129660504256460463429287955),(888,1265544484197122068),(889,2287567419519688425480),(890,3800452665382795550742),(891,2821379144015370265563599475942421530701824168),(892,3547445),(893,170434436153382),(896,3318029),(897,77380661164111953577476256),(898,213858904293420),(899,216057927548972),(900,77078355922229802220986516),(902,846821413884134242736748691478),(903,13208337187768711176199),(904,3350805),(907,3449113),(909,3514649),(910,3547417),(913,3350811),(914,940904554786365576012052275292),(915,3383583),(916,2547999),(917,3547423),(919,77380661164111953577451680),(920,3252517),(922,846853755896435892686703214612),(923,3186983),(925,3252519),(928,1531332181376016466),(929,3481897),(930,3547433),(931,216060075294796),(932,37480242601799905253621788),(933,217707194990636),(934,222657145061452),(935,222105241501740),(936,224854020571180),(937,871608923411475771952847912968),(940,864776896871931929),(941,38552196011854871635480629561312821268),(943,1878051627853299732),(944,8523404684932469547160),(946,3137847),(948,3547447),(949,26643054691),(950,1711436584052031547),(951,1157564200911634496),(952,12987079838376621506589),(954,3350845),(955,1139516821281841321),(960,3547457),(961,26374619235),(962,1783494178157273166),(963,3252549),(964,8377645419076633676410063665045526),(965,3318085),(967,98966247743509),(968,3252551),(969,3318087),(970,30830597097011191943839748),(972,3449161),(973,3481929),(974,3514697),(975,27381252195),(976,3252585),(977,217709342736460),(978,756671264831758421),(979,1878068121400131634),(980,2662693),(981,15053110685878018850874),(982,633902376256396116507430822048),(985,12544222866021097381908),(986,12544222866021097775172),(987,76170886942901916948562052),(989,7748766872050519959116362566647870),(991,3449175),(993,3481959),(995,9298280533713791295624),(996,76472859994754359898742944),(997,9408978994412817555616),(999,9408978994412817653920),(1003,2891897),(1004,4464580475937112850464),(1006,170430141308978),(1007,188570405322774),(1008,14131746243216962732054),(1009,69827377684533),(1010,140202833862860),(1011,3383655),(1012,6936804533563037032601),(1013,1130506872912519316),(1014,2941239),(1015,9445872513899875238061),(1022,170432825843765),(1023,732948758678933967724783665156),(1024,1121523315909337272),(1025,1860053722890649650),(1026,4464580473187864035348),(1027,544992733543440404),(1028,828761848581095571),(1031,3121529),(1032,106115557138606),(1033,1531277205727518788),(1036,4464580475937247166496),(1037,4686017987456105152544),(1038,8486403092793753395252),(1039,77380661434359819607212218),(1040,14647106647829904506884),(1041,12618144960200697258009),(1042,71335183664443400249737413),(1043,119998505593084561550655492),(1044,15385147574503101579341),(1047,170432825442329),(1048,222657480679500),(1054,756683907134595081),(1056,490941842641748012),(1105,124825649627337670324174870),(1157,68727597441053),(1158,12618036868861838114889),(1159,12618036870511105556559),(1160,8523538517),(1161,29319919527889374464344072),(1162,6936804533563372576901),(1163,1720444885033271358),(1164,170430141308981),(1165,1540282755446382614),(1166,6383316631413488566420),(1167,14021056788617746849869),(1168,1720444882952806462),(1169,1265563178176659478),(1170,28412966809682178847457288),(1171,544758000333963606812479692934),(1172,1540284404713701401),(1173,1387155418501259289),(1174,170430141308966),(1175,3383639),(1176,108210298305266001851498518),(1177,3383607),(1178,2547993),(1179,2287634973514098982932),(1180,3136225744846726570006),(1181,210015244755041),(1182,3416445),(1183,309514329740872988338164072470),(1184,6287861431433376241965335417241604),(1185,1071984270166614182),(1186,1261055726567235604),(1187,66498963579883003948712076),(1188,28412966877236173258014740),(1189,1265563178176757782),(1190,14094708658023879393302),(1191,1544804497485185046),(1192,1540282755446104086),(1193,170428463489046),(1194,170430141284405),(1195,1153061709319864540),(1196,1531274456680013844),(1197,3383679),(1198,188022327517254),(1199,69824827531326),(1200,11363464594523139842073),(1201,11363568183911840456729),(1202,833231906056503320),(1203,1148557009912430812),(1204,71334740735372763992096820),(1205,1157564209166024768),(1206,1157562001754161216),(1207,77078356066349938300493977),(1208,1121501865969254464),(1209,84120693375048),(1210,1121506818335178776),(1211,65977140707352),(1212,25703686248),(1213,572023678968537113),(1214,1148557007965921468),(1215,31133234447846165530722324),(1216,140204578291884),(1217,1153061709319733436),(1218,1157565308677881920),(1219,1157562001888608320),(1220,4095636601008770613294),(1221,1148557007965921461),(1222,29319919527919614859411478),(1223,3137889),(1224,38387453493361538668937248),(1225,84119082680392),(1226,1157494381789249600),(1227,2941271),(1228,77378373754333815486283921),(1229,3416405),(1230,1589821251701587988),(1231,1049444274347180072),(1233,29319919527919614859722784),(1234,74357498236005668642955430),(1235,3514721),(1236,29319919527907518889558048),(1237,19647332235247982129479712),(1238,1878030185027371028),(1239,37782326446705681365180436),(1240,115465033918161135642271766),(1241,1153060609605738557),(1243,1153061709319864508),(1244,1720444884831944769),(1245,2810177),(1246,1148557008301686972),(1247,2629943),(1248,4685765756189017423904),(1249,689132662241525788),(1250,1112492474403037332),(1251,106115355779241),(1252,7822288786995836600404),(1253,702645660952363036),(1254,169328347742228),(1256,9334921797192333541545),(1257,84122639433780),(1258,3320765255823988736044),(1259,846777897163399315),(1260,959370087072440467),(1261,117110136283270),(1262,3088693),(1263,2531449),(1264,66524010545172),(1265,170428664815654),(1266,9408978994412616229017),(1267,170436382613569),(1268,9445872513898734067869),(1269,9445872497403912134830),(1270,3416373),(1271,391858252256002086),(1272,2793781),(1273,25692699239112873404039188),(1274,572017632325673008),(1275,3514709),(1276,1148557009912398008),(1277,9445854497302006636713),(1279,725165861937872960),(1280,3449209),(1281,544971293066657824),(1282,544992733879042077),(1283,3088725),(1284,544983389372448788),(1285,1720444883154198590),(1286,9335052421375286984858),(1287,1139532215585702045),(1288,15384967400829514850324),(1289,1148557008301629628),(1290,9445872513899069612189),(1291,22885113960),(1292,115465033918152339079282710),(1293,77380587377133459179020441),(1294,11363577184513824161817),(1295,572003885477265433),(1296,16711753824),(1297,26296534932603932594405401),(1298,563017031751532604),(1299,119861063303365),(1300,12544348967910376710164),(1301,633901773896626804978047426738),(1302,8560307186876347433160),(1303,1396185707835703334),(1304,1265540635704983572),(1305,9482747966750613733440),(1306,4685765761686709780512),(1307,138554371514540),(1308,1044959372659728548),(1309,6936804533563036868742),(1310,4685896380921659506710),(1311,1387154318989631508),(1312,1144052860663316655),(1313,1585320401457348673),(1314,314470321433522053673241813055),(1315,3137879),(1316,1441221704109391904),(1317,1441221706257014832),(1318,9445881522749001547998),(1319,38387896242242555199627289),(1320,170430141186086),(1321,207266465685601),(1322,3320765255821304053764),(1323,2140029502323630850052),(1324,1623493642813708484612),(1325,3320792278522472734724),(1326,1135034664614461636),(1327,76171071437359852419358856),(1328,636377653311083267420805570729),(1329,139100905971886),(1330,959382182504931349),(1331,1720444885033271361),(1332,49183545469682612104754799271573864454),(1333,37783433305410893599178784),(1334,15385147558010427047996),(1335,227052506890262),(1336,169328817643556),(1337,12618144956902162448454),(1338,4095636596059961507884),(1339,2793801),(1340,99517816225964),(1341,1139538264241840324),(1342,1139538264241840292),(1343,9335160511064274591891),(1344,170428463489062),(1345,869295895300423853),(1346,139103053660317),(1347,38387896215219308503482400),(1348,38386973832971928358617110),(1349,77380661164109754017374368),(1350,108210298305266000442286118),(1351,109413085282471),(1352,175928370536496),(1353,102767402575405635296993362),(1354,77380661164111953577377937),(1355,3514711),(1356,170437121564694),(1357,1540340480477945881),(1358,3320765255824928448516),(1359,9445854497302006735017),(1360,6936804533562567082116),(1361,2810165),(1362,1711437685778645084),(1363,1396185707835727910),(1364,9335160511064878760114),(1365,12544222866021097578525),(1366,12544348966810663755796),(1367,19647332235247982129446932),(1368,139104127500494),(1369,1711437685778513980),(1370,1261030437799796743),(1371,29319919505397767626555417),(1372,99516876472454),(1373,136904701427878),(1374,37783433354950489835978772),(1375,170427859386390),(1376,1540282755446382662),(1377,77077544414117043620905126),(1378,1400671166997774358),(1379,3468379744108309430294),(1380,12581147876616525348872),(1381,633902377437019264621860823188),(1382,1441221704109490208),(1383,3468402264857574031380),(1384,900799093062967305),(1385,3800466176181677662233),(1386,1441249191900184608),(1387,140754200355000),(1388,16711868500),(1389,1261090910939324424),(1390,1153058409375654072),(1391,810733700538114069),(1392,574472488588319747308102787092),(1393,1040433780048076967),(1394,106115557081245),(1395,13909259409475521249300),(1396,4612100396326377136148),(1397,127556503052325),(1398,38386973855493776128655380),(1399,9445602263833211363488),(1400,1387155418031357977),(1401,77379554359465331444269213),(1402,1135034664614199460),(1403,1585336894333091872),(1404,1067469673342738564),(1405,10330361346455935041553),(1406,1067469673342738569),(1407,31131979875570177766735876),(1408,4612100396326712680473),(1409,7084112727589907767321),(1410,114860497212369227316109332),(1411,139654017376430),(1412,15200680126069894455316),(1413,38387490413869084560539692),(1414,103915996954781),(1416,7084401004151520624668),(1417,141303955308668),(1418,3210116313278843133972),(1419,1044959372122628260),(1420,9076843046387409543207),(1421,257506036793998641153001570312),(1422,139644487065687),(1423,2531609),(1424,4612231011163079073852),(1425,12986944728738130296861),(1426,7379400237759766667285),(1427,1860056471401144342),(1428,572010484694687769),(1429,846776246755033139),(1430,1265547233580154912),(1431,1139538264241578148),(1432,102767254974397362526109716),(1434,3210102802481169088534),(1435,4686036011203080978492),(1436,1535745066797285396),(1437,27808430166941764950343700),(1438,2809977),(1439,1261061223655587848),(1440,170427658059801),(1441,4464580491881843572758),(1442,9408884439712303276198),(1443,27808430103891370167156756),(1444,141304224751742),(1445,12618969110135271899158),(1446,9445881522749001547966),(1447,1245207),(1448,12618144956902162473030),(1449,170437120409622),(1450,1697904893978943508),(1451,69827377684565),(1452,1044959372659425413),(1453,4686036011203080994878),(1455,1035937873579024425),(1457,117661166788679),(1458,9076843046387410083975),(1459,77380587377133459514589332),(1460,37783396443444095414935572),(1461,23019331688),(1462,1022420481855627428),(1463,1148526767771533384),(1464,12101951378660031799304),(1465,1022418282630906004),(1466,77380661420849018577494191),(1467,9445602261633180622909),(1468,257522661221316978011508359190),(1469,27649843304),(1470,79169199677481),(1471,66497856797758229383905413),(1472,1724930340168548374),(1473,4686035992509906690070),(1474,954848893111279751),(1475,139101174472878),(1476,12544348966810663952413),(1477,1720444885033402430),(1478,544971293200875552),(1479,93701196901652660139024406),(1480,109959283810345),(1481,27808430103891370167140360),(1482,3579051193653321211912),(1483,9445881522749001416894),(1484,106115355779217),(1485,218254736023556),(1486,7121289990348714803263),(1487,10330320812410021150725),(1488,1585320401323122720),(1489,1720545490481430553),(1490,6287802012426889380613058881175556),(1491,4685909893919564873760),(1492,170430141284371),(1493,170428463259667),(1494,887303695062114436),(1495,12987079838376621940768),(1496,77380661434351023514378446),(1497,12544200348019940556805),(1498,1585320401255964704),(1499,1261025489527668755),(1500,1261054627055607827),(1501,1148540514956067020),(1502,170429872848918),(1503,3394583749617892139028),(1504,1153060607593251003),(1505,13208337187768711561257),(1506,210015244632161),(1507,1148557009912176828),(1508,77380587498746592842129556),(1509,1396143375027191815),(1510,9408979023552426025150),(1511,10330505466592283009046),(1512,170428463464473),(1513,84626615338612293112111126),(1514,1589840493758890006),(1515,12987070831176964505632),(1516,9408965508355497582782),(1517,1720444884831576111),(1518,1720444882952527919),(1519,1148557009039663292),(1520,614076294861681134167680811156),(1521,3320778767723590647824),(1522,767561210113112478022038241296),(1523,113945944440104512735682601),(1524,170427591024662),(1525,1396143375564267558),(1526,1711436584051941421),(1527,1711436584052072507),(1528,10330559509787811454981),(1529,869298644079050780),(1530,544953148775759880),(1531,4464580457792821968904),(1532,170437120507942),(1533,14610258205025279508553),(1534,2515249074903823188992562502352900),(1535,77380587498732848476881044),(1536,77380587498735597255950484),(1537,7748194933777994114737284432904236),(1538,141304359002176),(1539,141295700901952),(1540,18858582120),(1541,990910129817288852),(1542,99135754491495030974652441),(1543,115465402853049207104331808),(1544,11806488233050628382752),(1545,25389360799404313821626372),(1546,1441220604597854240),(1547,10920940888539839766533),(1548,11437206528223762104329),(1549,13909313446075121041416),(1550,27717001303),(1551,1783486482179801134),(1552,1441187618108071968),(1553,1720444884026376251),(1554,9445881522747323556028),(1555,567611759686241274672854494478475385257990),(1556,1819489987478298665),(1557,1724914395572043808),(1558,9076798001594171441302),(1559,1531274456948449348),(1560,19647332235236435579551764),(1561,1589840494832894014),(1562,1860056473280430142),(1563,10920940922624901677064),(1564,1720506457818873950),(1565,571978045544669192),(1566,9445602263833815416895),(1567,170982581968993),(1568,14647975849153043628057),(1569,4686035998008135876640),(1570,1824027674583752780),(1571,122416283458847224768331844),(1572,38387896273767753061204000),(1573,12987070831177568526368),(1574,12987070831177568362525),(1575,1130504673687797908),(1576,9076798001593969074199),(1577,7121271974300132548756),(1578,2398355985747843219478),(1580,29319919527918515347783700),(1581,77380661420849021262217422),(1582,1720444885033402462),(1583,114852565098906733662429217),(1584,9224480046622755741874),(1585,15053002578593220976646),(1586,12544348966810663755801),(1587,84627796074365790785314838),(1588,170428664791065),(1589,4021732521227411881988),(1590,6896289163978562324007950806982717),(1591,1288081174836748302),(1592,8560081976655523119113),(1593,1396172513696170031),(1594,1396172512689307655),(1595,6287802010311379885769544899379204),(1596,544988887534764064),(1597,1585320400517718048),(1598,3407993),(1599,2793593),(1600,23690420328),(1601,4464580493531580956704),(1602,9408961004756541432034),(1603,14020088513050138124341),(1604,12986944728737324933137),(1605,12986944728738130567197),(1606,4464580490782332067860),(1607,76472859994754359898669204),(1608,206716307038281),(1609,1860109247489654854),(1610,127556503502957),(1611,1540298698834763798),(1612,37782510954696409440813088),(1613,9408979023553499766974),(1614,188022797295701),(1615,8560172056895414370452),(1616,135805256892580),(1617,423388948346871828),(1618,1153060607123431581),(1619,626464158657640977000998150292),(1620,9445872513899606540453),(1621,1148557007496159389),(1622,136905037242564),(1623,136904700698693),(1624,126039704213774038393856060),(1625,136904701165639),(1626,99516339626118),(1627,136905171460193),(1628,1842020078028251140),(1629,6936816844380297962602180143947780),(1630,12654934865557425012774),(1631,1148557009912316094),(1632,77077138437119287250354216),(1633,9408965514402811355326),(1634,114859759342597481028755488),(1635,572025880273862718),(1636,1540278906820018201),(1637,544986138151632964),(1638,633883637721715640168799756436),(1639,3088695),(1640,67628085788694),(1641,1126035162276708530),(1642,169328817643540),(1643,544992731664162836),(1644,10330415389651731947542),(1645,10330613566177009647636),(1646,9187307303958666838152),(1647,12544222866020157857817),(1648,12655038445049581412374),(1649,106390158035979087915786269),(1650,9335178538107838931125),(1651,1535760461839351828),(1652,3579082729299630071830),(1653,436899747228958749),(1654,3375225),(1655,66526292648006),(1656,544983389372465174),(1657,1148545463832142025),(1658,846776247090618516),(1659,9445881514501254799550),(1660,11363577191111095369757),(1661,2302073),(1662,8560329699926144778374),(1663,1139540463197888669),(1664,9445872513898734166173),(1665,869298094323605652),(1666,9335178530960543547549),(1667,140204712665261),(1668,170437120507929),(1669,1787953244006555652),(1670,4612231000717047078932),(1671,45943830283361617287807000),(1672,66524815990809),(1673,1139548159443837116),(1674,238050106417202),(1675,9335178538108174377117),(1676,9187325324955051303060),(1677,1153060607593390268),(1678,1153060607928934588),(1679,9187347846801680384148),(1680,170428463489049),(1681,238050106392629),(1682,1878068121400131637),(1683,170432825565209),(1684,238052790673433),(1685,11363757346092111798297),(1686,423374102456385561),(1687,8744680027829260558468),(1689,10330505461644010897425),(1690,77380661420850670529659086),(1691,1387190602873348146),(1692,69827377963105),(1693,206716306792489),(1694,9335119953376042066052),(1696,544953148775776264),(1697,1441221704109490201),(1698,175926223011865),(1699,175934544551961),(1700,16913375373),(1701,127558852575396),(1702,9335178524913699397813),(1703,153933775577108),(1704,25692699239116721896177684),(1705,1441221704109490224),(1706,9408852908469007302810),(1707,1396185707835703318),(1708,1396185707835727894),(1709,138554371571901),(1710,1126036811544150194),(1711,636377653938272567027515695273),(1712,1535741218305245192),(1713,9445854497302006735029),(1714,1387141674135953433),(1715,1585320401323089952),(1716,8117436686676624883865),(1717,4464580493529634553916),(1718,1148557009039925461),(1719,905316443633033348),(1720,12986944727638283100177),(1721,1044959372659425429),(1722,6825835787060869660695),(1723,10330568541177731350553),(1724,1860038328989302806),(1725,6287802012427000061084647896956932),(1726,139654017433777),(1727,846779546632364201),(1728,9408911461862038323398),(1729,1837528577726980174),(1730,4685878361574743728172),(1731,5192923331760687188994212902412309),(1732,1139514621720789020),(1733,1842018980395655174),(1734,15385147560759206117436),(1735,126451958227017),(1736,1860038328989499417),(1737,9445872513898734149806),(1738,1261037034668236822),(1739,2793783),(1740,544987237797503001),(1741,6287762396230122753600748932710404),(1742,15385147558008279416877),(1743,1697904893777821703),(1744,1842020077893992452),(1745,115465033918153988346724374),(1746,115465033918153988346748950),(1747,1400671166997897238),(1748,423386199433396277),(1749,4464580457792821968916),(1750,129757941899301),(1751,108205022536460922799185993),(1753,544953148775776276),(1754,1540353673946349590),(1755,3006791),(1756,1261061223655587860),(1757,10330361346455935025169),(1758,544992733677658150),(1759,950360688592978068),(1760,544992732872228886),(1761,1540284404713824278),(1762,1139538264241643693),(1763,85771571437601),(1764,99135939067026007887781958),(1765,9261373532570748764310),(1766,544992732872228889),(1767,574472488588427835350440443989),(1768,1873545279245434905),(1769,1148554809748234424),(1770,14093884498193632993367),(1771,1148554809747972277),(1772,12544348973408069525524),(1774,28992020584),(1775,12986944727637813362705),(1776,9076798001593970114583),(1777,106115422920873),(1778,1076477972109123718),(1779,4990047236500344315685013342699654),(1780,55616823422429918951276679),(1781,990909030104375444),(1782,1585320401323089945),(1783,41210611658986026705938331489403060372),(1784,9445872513899069669533),(1785,1130524467044843668),(1786,544968543817842724),(1787,228702781145113),(1788,4612122914324513988628),(1789,9445881518899099844731),(1790,1837521980522930254),(1792,9408979023553500029150),(1793,3468402264857574055956),(1794,217707664891948),(1795,1153060607526084765),(1796,1153060606586691772),(1797,255041945254959759420305866760),(1798,255041945254959768216600231956),(1799,1540278906014343187),(1800,12618036865012607426579),(1801,31133234447846165530746900),(1802,170428396429350),(1803,108202919607636519910301769),(1804,1261055726097432584),(1805,4464580494630958309396),(1806,12617996332616565071891),(1807,12618036865013211799574),(1808,9408839397120100843670),(1809,56494725332533973593065928753254809604),(1810,170430141087763),(1811,15717068780756244143063044),(1812,846850122625723134857041223688),(1813,9408979015306290380975),(1815,36573843403009610410622993),(1816,72240106916522971331068040),(1817,572025880273813598),(1818,109957673000977),(1819,9408979025203304448222),(1820,3209967671400791711748),(1821,9408852905719624155286),(1822,14020088513049064382509),(1823,1540281106178916377),(1824,14093884495994609451030),(1825,30830486416546749686530052),(1826,1153060609606779053),(1827,1585320401457225760),(1828,240187571441019956135555612716),(1829,126452360929359),(1830,16710795288),(1832,30829305680793252013326340),(1833,307037240588872628475169177628),(1834,1148557009912447198),(1835,136905774579814),(1836,3468379745756368805908),(1837,3468379745756368838681),(1838,14906410399176231034912),(1839,122610379243724),(1840,4464607518978239438870),(1841,140204712665279),(1842,170437120811061),(1843,76774611865821897657065497),(1844,762589200042668544762002423814),(1845,9445800424966601416864),(1846,98530332314965985013850118),(1847,3468379745758583398420),(1848,864795044384989340),(1849,74357498236005668642668679),(1850,8560329705974398263431),(1852,1783478785128718412),(1853,222854899623056136557652131844),(1854,12987070831177568526401),(1855,1396163717401845785),(1856,9076870068535266394151),(1857,963883583378350217),(1858,169334790332452),(1859,30830929165428868883472390),(1861,544992735825420373),(1862,31435871731117794966093862),(1863,1396172513494868009),(1864,1950115267661439017),(1865,36573843403005762589687837),(1866,36573843403005762589663249),(1867,1261021641035620360),(1868,10920940922625371480072),(1869,10330559516384411435016),(1870,1950072384023330824),(1871,108202919607636519171989555),(1872,1932073379146440726),(1873,1391641423861981206),(1874,25301082199),(1875,8523817047),(1876,1071984270166507591),(1877,1860038328989302809),(1878,1540282755446259737),(1879,99139185693982980500168729),(1880,12618969110132251762695),(1881,1540282755446358035),(1882,9408979019154983493822),(1883,4685909891719535009814),(1884,28715308994614063085436932),(1885,1697926884815781926),(1886,1697904892972613657),(1887,27203708975713965157335084),(1888,846777897163456659),(1889,3468379745758583627801),(1890,1842007985816510510),(1891,4612122914324849532953),(1892,38386973868998523199995908),(1893,11806353092076257017881),(1894,1711436585126027349),(1895,10330568534581466963993),(1896,463922444504735785),(1897,89464347903039054343864345),(1898,1711437685778645052),(1899,15384967400829514850329),(1901,6287802010311490584249486452924437),(1902,12618144956902162350105),(1903,170428463538214),(1904,14093884496543895789647),(1905,3099395315889243996164),(1906,200664764760108),(1907,1720444884026400827),(1908,1116994423688986677),(1909,36573843403009610880655385),(1910,17531121683047830522052612),(1911,1711436585126060123),(1912,1711436585125765173),(1913,887275652884635668),(1914,240188478467466595579633975340),(1915,12986944723789992796192),(1916,1842011282874712068),(1917,30829748429675369062522886),(1918,15385147574503235821645),(1919,14462706746241732370438),(1920,170435509993494),(1921,207263780839477),(1922,544992735355478069),(1923,1396172515172565033),(1924,69827109388375),(1925,13208422760010325221414),(1926,33551012273072582468943916),(1928,1540401503373287489),(1929,1860157076916592705),(1930,207264452108353),(1931,544992736026746945),(1932,130868618329269356206637097),(1933,9076798001593164652694),(1934,130881604994736979389620253),(1935,14647097629632178044934),(1936,10330568516986596392967),(1937,1720444884832075841),(1938,6612798422729536300421297610293289),(1939,9408979023552627589310),(1940,1012738319093439253095324467204),(1941,633894820027031418338370387996),(1942,15237452008780970213426),(1943,14093884498192559104071),(1944,563016480049553468),(1945,563016479982395452),(1947,37479061866046405634015260),(1948,1720513054888542302),(1951,1148541615004565708),(1953,76472859994754359898800288),(1956,10920940892388331790341),(1957,446467747311550645424867774109879929798664),(1958,9335065917328211706009),(1959,11363487112520941248532),(1961,1720444882952626235),(1963,841824919413315696059228405764),(1965,77077138437115437885915160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2580333,get4 s2580333 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2580333 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc0c3ec82510719 0xeae18f86868607 0x13ae375803b0941 0x6ac0648cb9027a) (w 0x17c464f453b88e2 0x268646787f183a2 0x10224dac61f054d 0x1c74775853b082a)) (q (w 0x6c405892f102e 0x1934406899b0916 0x99229dcc8d08e2 0x11c4064811109d6) (w 0x394485886a89d7 0x1c4427583651752 0x38a41d644eb8812 0x1bf418181a100ce))) (q (q (w 0x1bac36f86e90f1a 0xc0e71c8125064a 0xf9c6138ba51c85 0x2fbc4cd848b1d62) (w 0x11c4250893d1c7a 0x4f475885ba939f 0x45c40b871d0ed2 0x1934405892f1992)) (q (w 0x1c445d480e493fb 0x1c4620483651216 0x10c3828363059d 0x3960728e270e16) (w 0xd8c2da87510f3d 0x2bc5d48e250f4e 0x38e425080e5015f 0x13c47998e3d064a)))) (q (q (q (w 0x1282388c5670e22 0x48c4968ba91df2 0x1584485c40906ca 0x1da40a58b0f8ace) (w 0x6c405892f102e 0x1934406899b0916 0x1f72599cc8d08e2 0x26845aecefd0c3e)) (q (w 0x122c1d383a50186 0x22624d0c4711336 0x459989a116ba 0x203440b87690296) (w 0xc0a4d0cc8d0c9a 0x10f42508cc90156 0x205c3c0814b0002 0x1e74405892f127a))) (q (q (w 0x266c245801b102a 0x3234238864d101a 0x1b8c3f985f88607 0x4f41c482cf0086) (w 0x2bc07289cf939e 0x38f41928e390942 0x242c2788eef1e66 0x1c743b482a50606)) (q (w 0x6c405892f102e 0x3234238899b0916 0x1934406893d17de 0x38f44e740af8296) (w 0x242c2788eef1e66 0x13c6097871081cb 0x1c4616186390b4d 0x1da40a58b5d015d))))) (q (q (q (q (w 0x2be326880d102e 0x17c4235807b0801 0x11ae2f28d4a8803 0x100446783c311f6) (w 0x27f40d3885103a2 0xa940a584eb09ca 0xe9440b871d0ed2 0x20344cd848b0036)) (q (w 0x3234064855711e6 0x21ac664843d077a 0x2684000889905b2 0x1934405892f015e) (w 0x351c161440188e2 0x7442f885a70c72 0x21ac20083a7119e 0x2684057889905b2))) (q (q (w 0x1e044cd848b074a 0x323440b880d0186 0x52c00084710c9a 0x205c37c833e815f) (w 0x11c4406899b091a 0x332408b80e4867f 0x6c42c83030192 0x11c44cd848d0916)) (q (w 0xcfc278814b127a 0x205c38e87690002 0x122c00d880b125e 0x2fbc238899b091a) (w 0x2bc326880d127a 0x205c3b48b5d0296 0x3960a5864d101a 0xa9c73482310715)))) (q (q (q (w 0xcfe2da81ec8607 0x1006187831b0e9d 0x1da407289191159 0x52c057864d102e) (w 0x218c06d88a4815f 0x13ae4da868481cb 0x184430780cd1b25 0x19b43228e01172e)) (q (w 0x153429d40cd8d86 0x17c438844f18aa6 0x21ec46381d106a2 0x1b0c50a887e8a77) (w 0x123406182f70a76 0x20344cd848b074a 0x2bc33684710ca6 0x24bc2788cc90ac2))) (q (q (w 0x123406480d51016 0x52c329880d1336 0x387c46844f188e2 0xd8c2f8873d03da) (w 0xb2c16685a70dd2 0xb0c14886391b3e 0x221408b81d106a2 0x202c49788170ed2)) (q (w 0x35406483a509e2 0x123424580c30036 0x219c329880d1336 0x2bc0a5800108e2) (w 0xd4467a40af82fa 0x13c61868a0482fb 0x13745b986910b51 0x14ee16c81d119ea)))))) (q (q (q (q (q (w 0x74416082910fb9 0x205c3b487a505b2 0x266c24680c30ca6 0x52c2388653101a) (w 0x38442c40af815e 0x22a2388cadf10aa 0x181435d40af815e 0x1da448c80ae915b)) (q (w 0x2be0a58653102e 0x52e2388b6b1991 0x2ee406c8eb10dd5 0x242e0918945027a) (w 0x10c37180d90e69 0x242c0bb8ba9059e 0x1da438e899b125e 0x194c40b880d1016))) (q (q (w 0x219c0a5c1230296 0x147c2b384090f46 0x242e48080af09ce 0x45c4d0c1871b55) (w 0xd941868818939f 0xbd46c386970322 0x194c406899b091e 0x11c468787490836)) (q (w 0x19b433d855709ce 0x159c05785071316 0x216c27889bc85eb 0x1e8c204814b10c6) (w 0x262c2b382f50a42 0x2bc27385071216 0x1b2c666414b8aae 0xbd607a8d690686)))) (q (q (q (w 0x1d3a278ccc11111 0x20c440c82750646 0x194c40b87810a3e 0x155c4774195832a) (w 0x20c6189881884eb 0x21cc41d8365032a 0x6140de81b30376 0x1c345a241bb8a46)) (q (w 0xcec1a68b1115c6 0x12841de80f519ea 0x1c360e8846a8677 0x24bc70f833b1171) (w 0x4238864d1016 0xb6417a84d31162 0x3d2a19dc5070a46 0x139c1d48a090026))) (q (q (w 0x20543ce80af0a3e 0x232c485ccf10ca6 0x1f745878299032a 0x205c4058769125e) (w 0x134c19d83650ca6 0x155c3d2812308e2 0x52c13a851f0376 0x1b2c293433b815e)) (q (w 0x65448589ca93fb 0x24bc3ee8b0f0532 0x194c40b880b0ed2 0xcec4fe887306ca) (w 0x48c3d282d90376 0x2bc23885230a3e 0x65613a814b0aae 0x21ba0ddc25f0895))))) (q (q (q (q (w 0x26f44f4830d140a 0x2264278866d0d86 0xcee05785070002 0x137636182d909b9) (w 0x6ee20881bb042d 0x6f445f814309b9 0x27541908a0489e3 0x123c17b8e8703d2)) (q (w 0x1284021829901be 0x24b43ee8ba9161e 0x202c3b4899b125e 0xd943298817101a) (w 0x21fc29084f105ef 0x139c2a584710366 0xcec0918567015e 0xbd40be88be89e3))) (q (q (w 0x21ca0bec2d901ea 0x5f60be88831316 0xfd41dd853b119d 0x30c009801109a6) (w 0x123c25080431c4e 0x24bc3ce892d1752 0x202c40a87691336 0xd943298817101a)) (q (w 0x105c20d817d070a 0x11c424387490826 0x46091812f0a0e 0x3c6aa81ef0375) (w 0xaec0a2862d02a6 0x137440f80ed01f2 0x1654212833d14c6 0x19b43618693137a)))) (q (q (q (w 0xbdc16c89fd117e 0x13c400881570a42 0x9d40ca81230676 0x152c238814b0ace) (w 0x155c05784e70a0e 0xd1c3d640119152 0x52e365872f066e 0x2752028c0510279)) (q (w 0xca404d415386be 0x9e44aa880706ea 0x102432688170ed2 0x2bc27380110a3e) (w 0x159c3a4417d8ace 0x11c4247841b09ce 0x656329880d1336 0x6540ddc1111b29))) (q (q (w 0x39432988170e3a 0xa94057855710c6 0x1f2a0cac17d0022 0x1f7445b89ff05be) (w 0x1da414988f310f6 0x159c3d14275902e 0x740ad86ef0dc6 0x14844e682a9091e)) (q (w 0x1be44cd827501c2 0xa4c40b880d102a 0x155c448864f04e6 0x4238817d032a) (w 0x65600880af09ce 0x1eac39c833f1005 0x38c06782790dc2 0xdd41b7841b091e))))))) (q (q (q (q (q (q (w 0x25543a482cd0942 0x40be85670246 0x6542be80af09ce 0x1da4149847104e6) (w 0x24bc406899b102e 0x5f6008864f1016 0x56c19386ef14b1 0x2734154848f003a)) (q (w 0x1be44cd817d01c2 0xa4c40b880d102a 0x11c4008864f04e6 0x3a2c48180af0002) (w 0x2d3422a857a8003 0x747ab4011972e 0x56e5318696815f 0x13d20beccb510a9))) (q (q (w 0xa5c05b41958cc2 0x123c05782aa816f 0x173c0f88352815f 0x14f42f2859b137a) (w 0x145c44242738c8a 0x7b612a81ec84eb 0x102213cce251752 0x2ebc7238cb9086a)) (q (w 0x155409880d90b12 0xd143f584448263 0x17c44e3822085eb 0x85a17bc1d11bc6) (w 0x39ea19bc1ef00de 0x364375433b8752 0x2c34161433f8192 0x7cc2f2821c86bf)))) (q (q (q (w 0x13c60e88d4a89bb 0x1e12000cf090001 0x122c06780e30dc6 0x1bc00744f5891e) (w 0x14ee11b81c68a43 0x105c1f646ef8552 0x205c3b487fc8e73 0x24b23d2c64f0f0b)) (q (w 0x379c2e747ab8086 0x265c70f47ad8bd2 0x1ff62f78dd28fd7 0x200e44280d510d9) (w 0x269c48d81310939 0xcba098c471152e 0x1a0417782590476 0x145448b8c5d0d0a))) (q (q (w 0x106c3a448998cbe 0x338c28b899c8e93 0xcec247490b88e2 0x26762388b82932f) (w 0x37c24c1c6c11305 0x266c4cb49cb8d9a 0x186c2cb8ae0932f 0x266c3e98dec93fb)) (q (w 0x2b724ffc515091a 0x7345974a158bd2 0x299c0ae889894b3 0x2a5c49e88350d0a) (w 0x2b3c48d898d0f7a 0x197c23885550a2a 0x123c344894482bb 0x319c2c5489988e2))))) (q (q (q (q (w 0x2c3e08b81ab1992 0x370a588c1ad1bbd 0x32f46644b338246 0x155c0cc898c968b) (w 0x2ab25b0c12316bb 0x246a59cc19d1672 0x26325b5c55519c2 0x2a5c39a4b838326)) (q (w 0x1d9c4cd871b174b 0x447f4c278ec6 0x1e0e3c18efe98af 0xaf42d4829f0205) (w 0x17dc18682c516da 0x40e2438abd0d0a 0x1fa255ec2910579 0x17f411647e986a2))) (q (q (w 0x2db4597822c98cf 0x88412e8a631afe 0x1f42f88b2f843a 0xd9c6184c8d83a2) (w 0x6d41cc4c31833a 0x32f603a8520993f 0x2dcc1a685ef15e9 0x315c0e880f5058a)) (q (w 0x16941248a3695eb 0x33d45b98a378b4e 0x1692660c1d10bde 0x165c2de4ce395f2) (w 0x23b40ee87c70786 0x1ec426e821d0fce 0x21ec0078aad00de 0x2ab62f78471118e)))) (q (q (q (w 0x137410e8daf11f9 0x28267ac00f00de 0x16ac1dd8bad0846 0x8fc343828f0bee) (w 0x3c0f7804b061a 0x1f1c110821d16da 0x3b46eb81450286 0x234211fc5ef01f2)) (q (w 0x20ac4fe823f19ea 0x12343d889f70fce 0x17bc5ab8aad0a2a 0x30c07680f909aa) (w 0x2bd423884871982 0xb1211fc1d118ae 0x1f1a147c0f5161a 0x1ec43f385bd0b2e))) (q (q (w 0x13544798517091a 0x3c26e88fb0786 0x220c66080c301f2 0x8740ee825d051e) (w 0x7442e88cbd0442 0x11c411f88cf0bde 0x8fe62b84d718ae 0xb1419e8345103d)) (q (w 0x1692211c2c10c5e 0x13761628b730d22 0x32f44fec1d1165d 0x17bc57ac5d1155b) (w 0x390a11fc23f18ae 0x3a743e24b2f8086 0x1f1c57e85a4975b 0x7442f7859b09e2)))))) (q (q (q (q (q (w 0x2dcc51b82c489e3 0x2be251bc1d10bde 0xb62d385a5005a 0x77410e804f0275) (w 0x1f0438e87c30b7a 0xf0c08b8cc90f8a 0x744238886711ee 0xb42cb88cb0186)) (q (w 0x13c40e885ef146e 0xb416044f1890e 0x13c22cbc62b0c5e 0x165c4fd84db0d9a) (w 0x126424385ef03a2 0xb42278c23f18ae 0x1a92315c3cb03d6 0x1b044fd4a378c3e))) (q (q (w 0xa742794af98c7e 0x13ce58682bf058a 0x23f257ec5151675 0x196a65ec8b90d92) (w 0x33063678ce50c52 0x33962d283b11ab5 0x2dcc67ac3ff0f8d 0x2af2698c1d10fe2)) (q (w 0x7740f782cd161a 0x3f40078071043a 0x309c59c887b01de 0x30c23888f3022e) (w 0x214603d885081fb 0x6ac08b8afd1201 0x17cc238886701fa 0x34c406184d103a2)))) (q (q (q (w 0x20ac077810281fb 0x21b44fb800f0cbe 0x375c246807100ee 0x218c42d851505ee) (w 0x13440e885f310d6 0x4da081cd310186 0x3bc43d85230336 0x1dc03d800f1092)) (q (w 0x45c17b804f00e2 0x30c23888f3116e 0x24544eb8d6e9057 0x22fc5f9888305ee) (w 0x214248ac5150a2e 0x22fc4c682f70352 0x45c238815d0aaa 0x4dc0d4885282bb))) (q (q (w 0x230417b804f00f6 0x4dc6eb88ba826f 0x20ac48a811702ba 0x34c406180fd0206) (w 0x17cc11f847109a2 0x26a207ecc5709e2 0x68443185550a2e 0xd140be885b06ce)) (q (w 0x28ec41c8809061a 0x40e0e8886d001e 0xd1443d8c31116d 0xaf406180ef061a) (w 0x3c08b829f1012 0x3a09bc1d111ea 0x3bc442415d9012 0x5f608b8b6b001e))))) (q (q (q (q (w 0x5f40d0c51719d5 0x2a84439417d88e2 0x141c28b8cc11b12 0x20e61a28ec09057) (w 0x6a46c48aa11075 0x20e40074851833e 0x21444c685551182 0x5740be882b022e)) (q (w 0x1ec2688103026e 0x27f457c807100ee 0x13c42f981d101fa 0x22a411f8c5708e2) (w 0x5f62ab8b8281fb 0x8fe24780151ac1 0x23fa278c1171339 0x4f2415c00105b6))) (q (q (w 0xe943924839965a 0x20ac07e47258916 0x20ae01c8e5081fb 0x364a07ec0fd1151) (w 0x20d43dd485184da 0x12743e08a970f86 0x24561e485650c0e 0x17bc0e8859713f5)) (q (w 0x26a627b8546931b 0x28ee6818b6d0059 0x2632550c4d511dd 0x2af6268898d85b6) (w 0xb2a596c5f309b5 0x1f043b487c31d3e 0xd6c3028e1f0f8a 0x2ce631f8cbf1c6e)))) (q (q (q (w 0x266c54b866b09e9 0x28f43b187670aca 0x2e0e14983670596 0xefc5338a471581) (w 0x11c45c14a478aca 0x2e0e0c881389583 0x17325f9c0550275 0x309c73f4c318c0a)) (q (w 0x387c3b54d03822e 0x157c3d38a970f46 0x1d8c3b383a70aca 0x11c41658ac1147a) (w 0x1dae1b3865f0526 0x2a5c3bc866b0605 0x1d8c3b3893313da 0xfec3ee8365019e))) (q (q (w 0xc0a51ec29308e2 0xcea560c7810df2 0x20b427a8ab30a1e 0x4745238ac10f72) (w 0x11c41b3876b024a 0x1cd227ac293063e 0x1d74497871b13ee 0x1dae49587358eae)) (q (w 0x28424cec1231339 0x45c3b54a47803a 0x21b4698c0db0ed7 0x3f418f899d09aa) (w 0x257a4cecc570d8e 0x2674484895f86ce 0x2cba4cecc570d8e 0x128448d82cd087a)))))))) (q (q (q (q (q (q (q (w 0x14545b04b2f88e2 0x11c448288f11a7f 0x290a482c99d0002 0x2c7c09c4a438aae) (w 0x242e070890a9a8f 0x33e26a5c35d1d7d 0x28f446349f193e2 0x3f418f81fb09ae)) (q (w 0xaa408b8734947b 0xa4c51e80e510c6 0xc7c482899d054a 0x9740fc490581fa) (w 0x28f62428d5c84bb 0x2d826aac1dd0599 0x34fc4824d6188e2 0x155c737490588e2))) (q (q (w 0x345668a87c49aff 0x155c6c3c3651b51 0xcec6fe848a9b2b 0xc3c6398a0b0ea2) (w 0x1da44cd88350636 0x1f143de8a971582 0x2d4448a811d024a 0x7ec23883671d6e)) (q (w 0x2b061e180fd0526 0x24144ce8d9511e5 0x3614352490581fa 0x2d465ab88c0933b) (w 0x36be28f850f13a9 0x1cb40e3801d047d 0x3b942fc423f8e0a 0x241648288ba8e0b)))) (q (q (q (w 0x24143648b571205 0x27fa482c90118ae 0x38124ffc0db08e2 0xc344954d0b9a16) (w 0x1ee40bb8d229b63 0x11c42468acf1676 0xfea691c11101b6 0x45c59d4dc3863e)) (q (w 0x1c4c49989189bb7 0x4440c881391bbf 0x219c26a8c569bcf 0x345668a895c9be3) (w 0x39fc1668255047d 0x309c18b832915e2 0xa4c08b8d310e6a 0x37c406d81fb08e2))) (q (q (w 0xd9449c423f81fa 0x106c1064dff8322 0x2cec44c8e590f9a 0x39fc1b183890ea2) (w 0xc7418d830f184e 0x8fc45f81171a62 0x11c42be8df101b6 0x13d447a420d81fa)) (q (w 0x135c32d88c70c7e 0x7ec43185ef05ca 0x13d62f7865a847f 0x8fa6f8c2e50c7e) (w 0x315c48284711a7e 0x3f418f8d3101fa 0x18fc5a8423f841a 0x44b2899f0cb6))))) (q (q (q (q (w 0x8fc62b890503f6 0x8fc45b85151a46 0x242211fc20d01fa 0x196c47d863f1582) (w 0x135c46785ef142a 0x315c482886b05ca 0x8fc45f820d11e6 0xc3c1b18ef49583)) (q (w 0x2cec21e854d0636 0x2c5472c8d311272 0x2b0406d81ab022e 0x83411f88f3117e) (w 0x52a106c0fd08e2 0x2b94397414b836e 0x6c457283a2847f 0x8fe0d8823e8e5f))) (q (q (w 0xe8239dc73b1cf1 0x8fe11f837f0502 0x240a3d6c6410f59 0x2b062f7865b0c7e) (w 0x315c10682e1120a 0x30f473f420d96ae 0x45c6988c27061a 0x834480490581b6)) (q (w 0x8fe0d8823e841b 0x2d461e583c914a9 0x300a618c3bd1861 0x60c354843b04b6) (w 0x1f1454b872b106a 0x2a245ae891b082e 0x6645d3855508e2 0x266c057443b86da)))) (q (q (q (w 0x369c3ee40af93da 0x71a544c1230aae 0x2d7615482ab0636 0x2cd23efc7df1235) (w 0x10ea601c1eb0796 0x60221dc03d0636 0x1c9e0a787790e4e 0x345204ec35d0139)) (q (w 0xd4c4de4c3d8786 0xc340b74d3f8a7a 0x389e14089ea9b4f 0x328a714ca1b0696) (w 0x15a47374e2d8aae 0x39de21e87489c9f 0x67467c8b1f1aed 0xc6c4954d778526))) (q (q (w 0xd741b189ed0ea2 0x24e459d87151bfa 0x39ee0d58cdb0aa6 0x2cea112c2370449) (w 0x882744c517033e 0x199419d4e8b80f6 0x25b44af88f48ccb 0x315c36086cd0cf6)) (q (w 0x1b0458e496d841a 0x3a761068c5712da 0x3a7e3b48d591175 0x315c367891b0f8a) (w 0x3a7607e8e9d041a 0x3a7275bc75f0ec5 0x2a244c34e9d8246 0x19ec07e82931d3a)))))) (q (q (q (q (q (w 0x25b64b68c57041a 0x23b274ec1ab1cb1 0x3afe1728a1509aa 0x4e4247819d0e91) (w 0x1f143de871d1336 0x159c2388e1f12fe 0x3b0606d81110ac2 0x1a5a5c1c1111705)) (q (w 0x185469a4ed986a6 0x13544364ee59c6e 0x34fc3884eeb91ea 0x152c6c34d3f81ca) (w 0xa940728d3f1c56 0x38ac2958d929ddf 0x3363368b97019a 0x1a5c77ac30d07f5))) (q (q (w 0x3bbc43180cd0b1a 0x3bac3368ebf10ca 0xa4c61e4eef9cae 0x3bbc61e89769df3) (w 0xaa277fc2930002 0x2a2477f49b39366 0x257c4b68c57041a 0x226277fc0fd0526)) (q (w 0xe2431885a7074a 0x2bc473f86970382 0x1cd4613830d0bde 0x221406d853d1a62) (w 0x39ea44cc1171aee 0x45c76180db08e2 0x39ec44c88f49cf7 0x13bc73b8cc89133)))) (q (q (q (w 0x266c54b848f091a 0xd6c73f87630ece 0x39ec44c863f172e 0x36c7618d770a96) (w 0x3f4238895f1dfe 0x25b462b820d0cf6 0x1e9c332848a841b 0x24546c585b31bfa)) (q (w 0x170c1bc81eb0f76 0x1ef44cd85550526 0x2a5c41a87c10f86 0x33c1e1847114e6) (w 0x141c71488ba8b67 0x155409185b3159e 0x192c0fd896501fa 0x3f415c887f12da))) (q (q (w 0x25944b68ac10786 0x285447b864b03f6 0x25b432581fb12ca 0x135c46545b390ce) (w 0x48c5c08bc48f77 0x1eec433495f8aaa 0x25da2d9c5b31703 0x2dc4cb4e778c96)) (q (w 0x24543e287bd0a22 0xde44ae897f0c56 0x215438880b78246 0xf0c07e82a508e2) (w 0x14464b68a1510ca 0x272c1d18671138d 0x21b2315c34b036e 0x218c31585110ffa))))) (q (q (q (q (w 0x192c0fd896510b6 0x14464b685b31cee 0x135443d80e1016d 0x2de1e180fd08e2) (w 0x14423fec4d5116d 0x2de2d98e77016e 0x2dc3fe862b11dd 0x16cc32581fb12ca)) (q (w 0x25b475f851112da 0x3baa05bc5110b66 0x16cc28880b71be2 0x70466e40b792da) (w 0x4ec57881dd009e 0x1da438e86f9059a 0x36c238849f0f8a 0x27e2288c1170526))) (q (q (w 0x21d444285b38be6 0xee459689f88be7 0x126424385110afa 0x2c2c79c462b825e) (w 0x2bc418682370d2e 0x2a5c37c88351256 0x141c28485130f8a 0x1f7c567849f06e2)) (q (w 0xa4c06d84710aaa 0x1a5c37c8db08ffb 0x2b3c24f85070f8a 0x3ada48ac0db08e2) (w 0xd6c49c8e7f0afe 0x18fc48a854b0d72 0x24e606d84710cda 0x17a441a8c390101)))) (q (q (q (w 0x22e454b86310cba 0x15543fe849f122a 0xb846ba89391182 0x7ec32584710c56) (w 0x2dc2b485108c57 0x16cc47a47fd81fa 0x164442845b389b6 0x18fc3e586b9149a)) (q (w 0x214626888d10cda 0x141c482830d1c4d 0x25b44288e131a62 0x2302428c0fd01b6) (w 0x134442888b11672 0x126424387fd0b66 0x45c315812f08e2 0x25b405b85110a96))) (q (q (w 0x26f447e45b381fa 0xc3469185690a0e 0x14442d988ed1a62 0x285407e80b70c56) (w 0x704598451192da 0x1a5c578899b0c62 0x141c4cf87350f7a 0x36c2388e131c3e)) (q (w 0x13444588d31061a 0x22dc32581fb1aea 0xb8405b896d0c56 0xeea2d9c0fd0a22) (w 0x11ac53e87ad0012 0x2bc416681c103ba 0x1cd4613859b0f5b 0x13442d988b90bd2))))))) (q (q (q (q (q (q (w 0x22dc06d8499090e 0x35d44b680b70c56 0xb84149864b03f6 0x215a05bc0fd0a22) (w 0x1232288c88b09ae 0x1d7453489f70a26 0xa4c23882a91aa2 0x18ae0e289408b67)) (q (w 0x14440f28123158d 0x144614984710aaa 0x25da3fec1251805 0x144605b864b0a22) (w 0x27aa428c9b312fd 0x24161d1839d04be 0xf0c44a81e50b85 0xa4c05b84710a22))) (q (q (w 0x24e656b88ec8a23 0x24e426a8ad710c9 0x25761a589ca9283 0x48c4bfc3790fbd) (w 0x144414989410aaa 0x184c57785ca8a23 0x19c4208822d1283 0x272c2fe85fb0cde)) (q (w 0x219a4cbc1b719fe 0x22ec288899f85c6 0x341c1be80108a23 0x14cc33689cb0c7e) (w 0x1c4424c834b12fa 0x152c6d449b3854a 0x19b435b8a4d06b6 0x2bbe73186b894d3)))) (q (q (q (w 0x2154596c34b12f9 0x2cc62468aab0a0e 0x166c53e8e5f12f9 0x2e5c0e0830d0c1e) (w 0x399415582a90d6e 0x2cc43dc87690df2 0x192c23885e712ee 0xa4c42e863f0cda)) (q (w 0x366c12686169673 0xbbc0e181c508aa 0xaac15486b7172e 0x1be47328e8f1c4a) (w 0x794149866d0ed2 0x2cc44bb4c0390ca 0x11c459c8c030f72 0x136a598c63f0c96))) (q (q (w 0x2ce63088f5b0b1a 0x300c1e187c50939 0x2e5c2a58b3910ca 0x121c5348d0706fa) (w 0x18fc33d84710932 0x21b44d98b3107c6 0x26ce28880b710ae 0xd2c534c1b10e05)) (q (w 0x234443a8b319a0e 0x234259cc2e309ae 0x2e5a601c63f09ae 0x29a42a3837d09ee) (w 0x13545e3897d1a0e 0xd2c43f4a6985c6 0x384243890314d2 0xa4c0f289ee9873))))) (q (q (q (q (w 0x18fc72b889b0786 0x38459c8c3913df 0x232261cc0b708e2 0x135c171865b0bc2) (w 0x103c27b8d3499bb 0x2f1c4be8d358a8e 0x46c2d94d518cda 0x152c24e8acf0796)) (q (w 0xc341a4837d172e 0x24bc66e85ad1aa2 0x145c3dc87b10e8a 0x25cc44588d11556) (w 0x11c424384d509ae 0x300c59c81570c96 0x24bc2ab890c8797 0x141c24685b38f62))) (q (q (w 0x6c41ce825f13d6 0x243250dc4711436 0x2aac3d8892f0772 0x126450d8acf910a) (w 0xd2c5674a1b88e2 0x23d42f088fd1436 0x196c1e584710932 0x23da50dc2e309aa)) (q (w 0x2b3e171865b0bc2 0x12743e087c30b31 0x1adc5cb86050a96 0xd24336847106fa) (w 0x2ce62438a690786 0x2aac5cb8c930f61 0x2ce4448886f06fa 0xf0c53483490696)))) (q (q (q (w 0x121c26a8a1b159e 0x2dc61c83cb08e2 0x26cc61c83cb13de 0xf2e28880b708e2) (w 0x19b435b8455172d 0xf2e1e588ba8a23 0x136a4d9c6351951 0xb5c5b382f50b22)) (q (w 0x26cc68c42f590b2 0x196c45489b3858a 0xd1445449ef85c6 0x22a24f7c9ef1437) (w 0x27bc1718a69938a 0x126424382f51436 0xa7451542f587c6 0x27be1a7822d0ce2))) (q (q (w 0xe741d1825f1152 0xb8c0a18a1b0cb6 0x28ae675887c84bf 0x7941684acf9272) (w 0x2b3c1e188950246 0x13540a1839d06b6 0x1a5c28388a901ea 0x190431482e308e2)) (q (w 0xbd44338a1b04be 0x97e1e580b71702 0x1a5c4d980f51a69 0x178433682dd178e) (w 0x97e12f88ba85a3 0x261a17acde503ed 0x97e33d825f1222 0x25221e5c1a915f5)))))) (q (q (q (q (q (w 0x36ea4c3c1110326 0x17b426d41a98352 0x2bee06d8d02959f 0x2bc438e81ff0275) (w 0x246c39a8ac70f8a 0x36c23881170526 0x2eb65d6891a9673 0x300e1de81dd1575)) (q (w 0x1d4409d87890e25 0xb3457881c303fe 0x309c39a837106ee 0x11c408b829315f6) (w 0x1e0c313478981b6 0x197454b803906ee 0x246c5d68ac70fbe 0x45c06d8471122a))) (q (q (w 0x1e2459c46278526 0x1e2629584108f07 0x1f7e08885691759 0x358c56f834b132d) (w 0x265e36785e10b36 0x1f7e44f80650fbd 0x265c3ef85e11ac5 0xa0c4f747df8d9e)) (q (w 0x265e1a281bf1e86 0x4442b481871291 0x25fe2b4897e9293 0x261a4a4c0d51291) (w 0x27be06d89878aae 0xd1468f4ac784be 0x2eb631a866d115e 0x30e61a5834515bd)))) (q (q (q (w 0xdf429985110821 0xb12649c8af15be 0x324c16b8d630b3e 0x1a5c34a842f0bfa) (w 0x30e40618bad0d9e 0x1b3c5678d628d2b 0x2e5c2888e5e959f 0x25f45d6cd0706fa)) (q (w 0x1b3c56788af178e 0x67c2ab8e589873 0x30e41a5834510e2 0x4bc24c84870d2a) (w 0x2b1c2be891104be 0x347c0618986958f 0x18fc4f788af068a 0x244412f8ac70c5e))) (q (q (w 0x5dc1de8b14958f 0x7740f288fd1576 0x309c2a582cd172e 0xa4c57d835b1672) (w 0x36c48886cf022e 0x382c47e4afb84be 0x13442f08ad11196 0x22bc16b8d63132e)) (q (w 0x396a4cbc6cf11ea 0x21c45cb81870a96 0x1b3c452895d06fa 0x16443e74ad18cda) (w 0xb5c4c58acf0f9f 0x1a544cb8d0715a2 0x11c424c8487022e 0x2b1c488825f025e))))) (q (q (q (q (w 0x309c166469595f6 0x2b3e08b89978526 0x3542688e0d11a1 0x23d44ae8117110a) (w 0x1a54314863f1cae 0x2b1c488825f08e2 0x141c6d889bc8d2b 0x266c4f68471091a)) (q (w 0x3540c381390e2a 0x19b4088895d10de 0x1f3c4c54afb9122 0x224457d888705ae) (w 0x244456386951136 0x2de45d825f016e 0x21ca12fc0db159d 0x18ac15546959292))) (q (q (w 0x189e3c186268f9f 0x196c17189ef10cd 0x22a405b85d50d9e 0x2dc2ea86cf1ac6) (w 0x257e302895e9293 0x1f7a4a4c9491175 0x229444388a709a2 0x1f7c2b486268fbf)) (q (w 0xb8c1708d6310ce 0x17544a4896b0cb6 0x176c4b24627816e 0x134444f47df92ee) (w 0x1e0e2ed8783114a 0x1ef432e85af1a49 0x1cd470f8851059a 0xa4c08b888b184e)))) (q (q (q (w 0x224444384d101b6 0x11c431387df0f06 0x196c1708d630c96 0x2dc2ea894912d6) (w 0x226c57d88868c4f 0x1cd41008af08f07 0x97e06d811704be 0xb8c43386270f06)) (q (w 0x25ac32d8d6305c2 0x1e0e05b89490baa 0x1e0c4578d0715a1 0x196c1718d6310ce) (w 0x2dc2ea894912d6 0x97c45446278c4e 0x309c39a87ac8f07 0x36c2cd8499090e))) (q (q (w 0x189c45d47ad8526 0x1f7e32088f68c4f 0x19924a4c5db1701 0x122c2198d25019e) (w 0x10440f585af15da 0x151429985c30a0e 0x1ef443f899b1c52 0x240c53982930572)) (q (w 0x26343dd83c31152 0x252444a886709ae 0x11c424387df133e 0x1b3c313863f016e) (w 0x170e55088668573 0x244472b42b98572 0x1e0e16b87828ccb 0x16c42d78d251ba1))))))))) (q (q (q (q (q (q (q (q (w 0x309c73f82cd0d3e 0x45c06d8293122a 0xb843c1889b110e 0x18fc314847105ae) (w 0x23ba2d7c6650d9e 0x240c70184d10aaa 0xafc28380c31196 0x18bc45483451982)) (q (w 0x17542ed825f0c7e 0x2c5212fc5af0cca 0xd6c2d8839d030a 0xaa473f82cd061a) (w 0x45c1498c270e6a 0x1b3c2d7866501b6 0x199605b86270572 0x18bc44a89d11151))) (q (q (w 0xae42d7825f0cca 0x2de45d8627016e 0x25fa12fc42f1cbd 0x33aa15cc2930246) (w 0x7d42e745af88e2 0x315a313c22d07ae 0x34f42d34665816e 0x7642d3469f8b46)) (q (w 0x2dc47f4783876a 0x245655889b68fbf 0x2eb24a4cb911115 0x19144be89b7085e) (w 0x184475a49659206 0x240c4b5ce63170e 0xd6c6d4496592ca 0x240c4b788ee92ff)))) (q (q (q (w 0x18442e5496f85be 0x25964b288f6933f 0x8620d0c1a110e1 0x74452c89c715c6) (w 0x25924e8c59b1bc6 0xb4c4e849659222 0x2b1e15c890293df 0x189c0074acf8d8a)) (q (w 0xc1c4eb862f053a 0x1043ca462785aa 0x246c2c180ab01be 0x24bc4d3848d14e6) (w 0x203440588151336 0x194428b855508e2 0x1b44477862710fe 0x1e0c6e286c51206))) (q (q (w 0x22a42ea859b1292 0x1a4417f4041959e 0x166c0208349068a 0x19942ea886711ee) (w 0x11aa020c9650fbe 0x216206fc3b503a6 0x2594362886d0572 0x19942ea804113de)) (q (w 0x1a3c4cd8a9288d7 0x246c0b587bd0a0e 0x3ac6f781050176 0x189e2388499090e) (w 0xf5c0f9895f0b99 0x11c40d88627001e 0x22942aa859b05be 0x22940d080df0da2))))) (q (q (q (q (w 0x2dc23882b9113e 0x327205bc6d10baa 0x2cf406fc4990772 0x2dc3b786c50343) (w 0x1f7c23582df13a2 0x19942ea804112ca 0x219c03e88ca816f 0xe54571821f07af)) (q (w 0x2dc1a483970672 0x19942ea804111ee 0xae4603404192ca 0xb7c4e888a90cf6) (w 0x17746c7889510ce 0x17543ef89650082 0x98c30b40418cca 0xd260c68586816f))) (q (q (w 0xe5664682b91151 0x328a235c2df1196 0x21fc454851701c2 0x25bc11f8c8d0aae) (w 0xb7c23588cb1206 0xe5211fc867112a 0x232c44a886705be 0x42ec823f180e)) (q (w 0x8fe020867b0fbe 0x1f7c1cac5d70001 0x3ba2020c041047e 0x17ec4db423f83f6) (w 0xa5e14b8f5688d7 0x2e5a2e6c5691b31 0x23dc48186451cc6 0x17646cc854b0b9a)))) (q (q (q (w 0x389c1cf46278002 0x2bc429d892a8ccb 0x1e0e5aa86508a77 0x22a4691850712f9) (w 0x1043ef85cd1206 0x6140618dda9293 0x262c3e587090a0e 0x11c444a82d31206)) (q (w 0x1f7c31385cd1292 0x2c7c15645cd8082 0x2b7c3b588a88c4f 0x173418683450696) (w 0x4c44c345cd8082 0x194447788150aaa 0x173436887df0082 0x173436289028083))) (q (q (w 0x74451d40418082 0x2b8c4cf413185a6 0x29ea2e6c645045a 0x10445d47098762) (w 0x1dae1738adc8083 0x27d4525825b0e4d 0x1c614874f0e42 0xc3c5d381210dd2)) (q (w 0xf40cc843b0636 0x38c485855506da 0x134447a4007819e 0x272c43e425b91a2) (w 0x67443d472191da 0xbfc11e85a48e4f 0x1f2e18e83fa847b 0x2c2a3efc1dd1861)))))) (q (q (q (q (q (w 0x252635386a306c2 0x186c3338b0b1c2d 0x1f0c41a8f4f1292 0x2a5c28985090df2) (w 0x142657687c50f82 0x10230dc53d1379 0x197422747c19b2a 0x185e30b8b4c8f87)) (q (w 0x2a405082610519 0x98622d85888143 0x219a146c6e90801 0x134426b88ef130e) (w 0x19c463344019196 0x1b046ca88f488b7 0x17ec2a28692906b 0x36c3e089769293))) (q (q (w 0x393c02044018802 0x2f1c72f869692bf 0x14e029813c92cb 0x219a200c4011151) (w 0x25be02084d51cde 0x364a4c3c4d50f1d 0x32fc715860f02c6 0x261c4b7854b1c6e)) (q (w 0x1f0448188ef0cda 0x27c44ac496f8c82 0x261e6c985070526 0xd4c34b845b0d35) (w 0x267e77a89ca88b7 0x272e336804111de 0x21f230bc5110c2d 0x141c6c94987930e)))) (q (q (q (w 0x127474887c493df 0x185c1ad89870786 0x18fc336804108e2 0x24343e5887c893b) (w 0x141c4ac87b1125e 0x11c424e8e71137a 0x12764778041070a 0x391417dc2fb06a9)) (q (w 0x261a3e5c66d137a 0x25643dc87691d1e 0xd6c13687cb0a0e 0x12742a58e37197e) (w 0x1041c289cb11de 0x3cfa24ec63f0cda 0x25fc31f8cbf0a22 0x3b923e5c66d1292))) (q (q (w 0x19b469f87cb0a96 0x23bc26a88ef0c7e 0x3be443e47cb893a 0x240c24e80e10f96) (w 0x12763e0804112de 0x27ba3e5c66d133d 0x152c59d8cbf1c56 0x11c40ce8ec30222)) (q (w 0x22443e5886f0cda 0x135442b47cb8082 0x1f2e44887cb12df 0x135442b8ec11d85) (w 0x224c44880410cf6 0x127444d87c10f96 0x1f2c06d896e8f97 0xae43e0849d1122))))) (q (q (q (q (w 0x1f061dd869e893b 0x17843b547cb8012 0x25be1498cf88ed7 0x1740e283a9003d) (w 0x256c38086e90106 0x9c4354874f0a26 0xc6c1878c5904f6 0x27d41b681210236)) (q (w 0x181401e81990876 0x11c44858555196e 0x243200fc04111de 0x23dc2ed83c30a12) (w 0x15540208471003e 0x104477800711de 0x1e24e8b490d9a 0x225200fc36d0d51))) (q (q (w 0x36443894007800e 0x20e29e845a80bb 0x1e20080071151 0x70c153411b91fe) (w 0x100627f81548243 0x2fe05f85010909 0x388202bc0570415 0x11dc71f443b8aee)) (q (w 0x13fe2ec8e98893b 0x149a17bc2d305ed 0xb4c3e4450185a6 0x149e16c8c8c8a13) (w 0x2b2a380c523135d 0x1b1459847c98d96 0x25fe0878dfe9217 0x2a324c3c5e513a1)))) (q (q (q (w 0x34c4e7499f83d2 0x160028278935f 0x388a13cc2df1c51 0xd444eb426b84d6) (w 0xb142a18ca69397 0x16ea4e7c35101fe 0xb4c4c345bb8076 0x5f6088817c930f)) (q (w 0x10424e8c5071675 0x2f1c34b829d18c2 0x19b43208a63045a 0x321430786110d82) (w 0x27464e88d9293df 0x27ba4f8c0651c31 0x240c2f0859b1b8a 0x26f45e3878893df))) (q (q (w 0x27bc003478994c6 0xd4407a89c493df 0x27d66bf8040938b 0x39545cb826d13a1) (w 0x23b474e81ab0a96 0x19b431f804108e2 0x2d4a4e8c1170d82 0x152c3898b971266)) (q (w 0x10474e8cdb1477 0x7944778a4b822e 0x27464e8863f0d82 0x396253dc4d11191) (w 0x21d40ce89451476 0x345c53d81e509a2 0x18fc020811713a2 0x21524e8c6c10cda))))))) (q (q (q (q (q (q (w 0x28ee283851713d2 0x25d4360866d1c5a 0x22424bac9d110ba 0x222c42b89f509a2) (w 0x1c4f7890312ea 0x145c4f4887492eb 0x25cc26b8b610a0e 0x19b4020847112ea)) (q (w 0x25ce00389030d82 0xf0c2ed83651d19 0x10423888f703ca 0x67468b886e92eb) (w 0x1044fa8b151122 0x145c5b049d18cda 0x2244168835110de 0x215c16e84d513f2))) (q (q (w 0x25d444983c313a2 0x27bc48186c112e6 0x1c0208471090e 0x176c47b42d19222) (w 0x25ce3668ad69127 0x1044bac97f1149 0x226644c88ae93a3 0xef42e781dd1496)) (q (w 0x27440d58b150b36 0xb442f486410082 0x22bc73d88f493a3 0x1044e889ef8d82) (w 0x21646ca886293a3 0xb9402089d113eb 0x16c407e49d185a2 0x22bc453863f1496)))) (q (q (q (w 0x1040d58b151cf6 0x1044f7804112ea 0xb944e889f501fb 0x8324bac2d10082) (w 0x226402049d18baa 0x13444bf889e9133 0x25d42be8e770082 0x134454488f492eb)) (q (w 0x27e445788d10526 0x10416889d112ea 0x27a24bac8a90572 0x3a2459d85f30a0e) (w 0x19ec58989fb0c52 0xb6c46884d111ea 0x11c408b81ab15f2 0x2be446884d111ea))) (q (q (w 0xb4402089d112ea 0x17cc293886c8be7 0x1044e88af911a2 0x4da2f9c2d112ea) (w 0x13444fe807100ee 0x2dac16d89d115f2 0x263209bc1170082 0x2dac09b88c70d9a)) (q (w 0x4de0208487022e 0x1f403880770205 0x274457c89fd00f6 0x1ee020857d05b6) (w 0x274403d8af510b9 0x4dc4bb82db0082 0x1ee16889750be6 0x1264243857d09b5))))) (q (q (q (q (w 0x1eb407e4103825e 0x17bc0818117114a 0xc34428872081fb 0x34c46bb87ad0e6a) (w 0x10408b83e30526 0x226433688a90bde 0xf8c08180fd0d9a 0x15f461e8eee81fb)) (q (w 0x2164360829309b6 0x126424382e510da 0x27e4481410387c6 0x3f40208103026f) (w 0xb442f782d100f6 0x17ce36684da81fb 0x1044548d9511dd 0x1cd63968b5c8e43))) (q (q (w 0x1c843d6c4d510cd 0x17ca07ec0fd12be 0x7444c684dd028a 0x3f426ec2db13fa) (w 0xb4403d83e30bde 0x210a03dc499090e 0x10a434940fd88d2 0x17ce6db860a85a3)) (q (w 0x16f2305c1e31c85 0x1ec47f47218fda 0x1fb60ce813880f7 0xaaa428ca6f0e25) (w 0x6ac42a4899838a 0x45c5b5495f834a 0x2d143118b3492eb 0x244443649ef822e)))) (q (q (q (w 0x17c0d3883893eb 0x20e64888902834f 0x23da525c4150db9 0x141c5b04a6f83ca) (w 0x104336847113d2 0x35443f49e98d82 0x28ec675885494f7 0x1ec23889e914f6)) (q (w 0x20e4360811b0cda 0x1b0431f881e93d3 0x48c37a88f69477 0xcf451d854b1196) (w 0x196c26b89b30bc2 0x1ec06189e905ba 0x18fc08d8041070a 0x46e44a88390d82))) (q (q (w 0x48c4a889bb071d 0x2a242ab819906ca 0x46e08d88fe8deb 0x166c2f0860f1909) (w 0x46e08d88ee9367 0x21ba4ddcb2510b9 0x83a4f4c85701aa 0x83e48884110c26)) (q (w 0x224c0f283c313dd 0x165212dc25b1e56 0x244412d4a7b88d2 0x15f4238867b041e) (w 0x18a43188e0702ae 0x226a107c6cd1a2e 0x20c4fa820f1222 0x2ffc34d85fb0b3e)))))) (q (q (q (q (q (w 0x83e366853d06a2 0x96e0f285db16f1 0x30c10789111005 0x1354003811b00f6) (w 0x18443c4420f8236 0x166c2f089b3190a 0x3cac06a88648f13 0xd94091825b0f12)) (q (w 0x11c433d89e91376 0x345c34e80410afa 0x135436684d10cda 0x46c03d8007041e) (w 0x264276400791fe 0x1c7c37e814f00d6 0x5fc01c86e30dbe 0x1cac132892d18de))) (q (q (w 0x1f1438987d10ed2 0x2a2424f8d910532 0x55c0fd847106ca 0x155c02081990e22) (w 0x44406480d901ca 0x216204cc07b000e 0x3942ab80411b0e 0xf8c04c411b80f6)) (q (w 0x121c24c84db0236 0x207c2fd87e48133 0x19ec45789690c7e 0x20c488822b0d9a) (w 0x1b34020838501b6 0x1ec38880990a7a 0x21b408189f88237 0x8342ea84d110ba)))) (q (q (q (w 0x46c04c80070082 0x26608d88590572 0x1044e889f911a1 0x20d41728ac08207) (w 0xae402080070132 0x26604c84d51152 0x20244fe83b51add 0x1ec06182db0fe2)) (q (w 0x1c04c804113a2 0x231c4ba810280f7 0x26416d807b10ba 0x137203dc041000e) (w 0x1264243807b07c6 0x1c2f780070132 0x274429384dc80f7 0x26400384870932))) (q (q (w 0x21f203dc07b0082 0x2af2081c86501aa 0x264243807b0d9a 0x2252003c8ff000e) (w 0x2e4444a407b8bb2 0x173c0ee892c8133 0x33c440b83bd0ed2 0x48c00085d50ca2)) (q (w 0x23dc2cd89030c8a 0x1c000804100f6 0xec525411b9222 0x3324587813d0b16) (w 0x1c7406481ab022e 0x269c405892f102e 0x1234245801b102a 0x11c4328880d1336))))) (q (q (q (q (w 0x298c5e0822c82ff 0x83e3188696841b 0x2e0a12dcf150ca1 0x99632888170e3a) (w 0x279a26ecf030ca1 0x13b632888170ed2 0x1c32318c0070082 0x46c31880071de6)) (q (w 0x2d5429388668dfb 0x1944318811b1196 0x1c00086fd1b1e 0x1da478888ee8e23) (w 0x1944405892f102e 0x37f238fc0070082 0x5fc06480d91e52 0x23bc47b8867121e))) (q (q (w 0xa446ab417f88e2 0xd4413982c31206 0x354664887f077a 0x7442388867022e) (w 0x46c31880c30082 0x205c3b4880b125e 0x1c38f86fd0ca2 0x174416c8aac8083)) (q (w 0x1c00085d50082 0xb32020c6310236 0x21fc2d883511656 0x219c08b80d51992) (w 0x1da40e8847111ee 0x1944405892f102e 0x46c31887110186 0x9ce00380410002)))) (q (q (q (w 0x363c13985271195 0x46c00380010082 0x303c52240078c62 0x20dc72389210d46) (w 0xfa42c440418fb6 0x10630e80408237 0x233446184c7118d 0x42c4a5813884e7)) (q (w 0x248c09c410b88f2 0x236c26888d48c63 0x1c4626388ee8dfb 0x224238fc8ff11b2) (w 0x1e2644b888d098e 0x10423f8c4c51199 0x1bf2401c52f0a7e 0x25ac4be46fd8996))) (q (q (w 0x1a7c0158b7e903f 0x150c2f183b31472 0xa0c4f5402b8b36 0x13144784835873e) (w 0x2446604813e90cb 0x255a491c0650bba 0x36ca3f7c66d0fde 0x714374494b8222)) (q (w 0x166c2f18a3892d3 0x325a4e8c1c112eb 0x241a4f3c44f0ad2 0x11dc02049e99b46) (w 0x2852020c555093e 0x31e24f5c2e10d9e 0x141c6f649f58a0e 0x166c0e98b58948b)))))))) (q (q (q (q (q (q (w 0x14dc29e88769497 0xc44190874e9513 0xc54193874e8623 0x18147548ebc8643) (w 0x45c4ad8e410ca2 0x2a3608b89331e02 0x95402a82371df5 0xb3470c8cd505de)) (q (w 0x1da438e86f90596 0xa4c4f08651102e 0x7ec2d688a9022e 0x8742f588b09527) (w 0x33540ee804f0712 0x39fc1668e190272 0x205c3b4871d0df2 0xa4c4f081c10ca2))) (q (q (w 0x99444e4389822e 0x192c1748a930712 0x8dc1778efa84cb 0x386466a82551d62) (w 0x1be44978e7f059a 0x205c40587690e3a 0x45c14989e10ca2 0x35e43ef89b08713)) (q (w 0x67c4a547df9dba 0x207c4388537114a 0x228475388af1956 0x1c0fd82650712) (w 0x30641c442658b5a 0x21c608b829313c2 0x22bc362896b1529 0x20fc5c1889d1d4a)))) (q (q (q (w 0x614438888700be 0x1da438e8e190272 0x9941758651102e 0x99608b85ad0c96) (w 0x20fe45e84c71165 0xc6c15682310721 0x221e6f388ba90e3 0x45c497895b0fbd)) (q (w 0x20dc35347df8aaa 0x197473f85690ed2 0x1b4441a869706b6 0x227600388db0a6e) (w 0x22741a581bb1101 0x45c09c8185109e 0x22be1708a14913b 0x45c09d80611139))) (q (q (w 0x1c4a44ec6d1115e 0x227644e894b983a 0x236c44e88651199 0x1c2be86d1115e) (w 0x227608b8db890cb 0x1f7a50ac86511e2 0x23c450a87130bca 0x24d473f486590ca)) (q (w 0x14440cf835b0272 0x220429b880311e2 0x241c3228cab103e 0x27ac46d8865132a) (w 0x45c33d8887070a 0x288a432c00704ca 0x22a2443c3650322 0x27c43f8486590ca))))) (q (q (q (q (w 0x1c46d87670e36 0x132c46347f1912e 0x224446a8ddf13e2 0x377c66d4a15800e) (w 0x23fc4b98a15022e 0x22ec132886505ce 0x1fc41bc8e7e92e7 0x236c29b881f120e)) (q (w 0x11e43e747f1800e 0x78c2aa8371093e 0x200a3e7c293059a 0x191450ac81f0a22) (w 0xd6c3e78995120e 0x27b4499892f1cfe 0x45c33d87150e26 0x265600388db070a))) (q (q (w 0x2334440834b0055 0x4e44f88185033e 0x225c3f888f1132a 0x99408b800711b6) (w 0x1e22015c97310ca 0x1e262be800713e2 0x58a3f8c537103d 0x131c46f881f0a22)) (q (w 0x24cc73f835b1296 0x1b3c32080070e26 0x9ca44bc9730056 0x1c13288970f12) (w 0xac268857d10ca 0x152c65984a284e7 0x1c7c3e78903197e 0x39fc166835b03ba)))) (q (q (q (w 0x1c4c4f68933125e 0x45c44a89f10e2a 0xa4c432800704ca 0x132c445471f8056) (w 0x1bf44634789911a 0x24bc3e78d908dfb 0x1c5438989ed1266 0x1f3e08b8555113a)) (q (w 0x19042658a1511a1 0x1c2472f48978d9e 0x207c2888cbf0b36 0x225c46188df0bce) (w 0x1c4c4998e7f06b6 0x1e2437e87cf1b72 0x1c13281170e3e 0xac367864110ca))) (q (q (w 0xae454827312e6 0x1942132cc030945 0x10c25142738f0a 0x219a37ec125059a) (w 0x150c76c402b8056 0x172c22884108e3f 0x125c57183b70b9e 0x18a431986710cde)) (q (w 0x14dc3c2c5e50b36 0x209c21f8c1e8f9f 0x1f3a432c4a31362 0x1f3e67f86970bfa) (w 0x127a44bc1b71209 0x10541f8489d88de 0x14e08a80529297 0x26c424f82591241)))))) (q (q (q (q (w 0x3a7c40b486590ca 0x279a4b9c1170ca2 0x1da441b8767152e 0x22f408b89959ab2) (w 0x366a4b9c8a912e6 0x1b443e749e78386 0x27a23e7c5430696 0x39fc4a78769106e)) (q (w 0xde42aa81170d3a 0x236c3e789e991e2 0x1b4444b4a15800e 0x150c4f488978696) (w 0x2854175800711b6 0x25cc06182731102 0x22aa4b9c02b01a6 0x3a455c9731d4e))) (q (q (w 0x70c102497396ca 0x27a638888aa840b 0x33840d587690081 0x45c2d688bb1ab2) (w 0x1d9450c404193d6 0x15541b38d5919c2 0x24bc4ad88648ecb 0x21943898b3e90cb)) (q (w 0x35c2d6889500ca 0x21960208555022e 0x24bc6bc860b1db9 0x32da305c555022e) (w 0x6d441a838304da 0x182c38983cb1086 0x125c70484110866 0x1a5c31986710cde)))) (q (q (q (w 0x1e2443a85430696 0x21944b886cf0996 0x1c4f487650082 0x22ac34e80c30b5a) (w 0xac06380d701a6 0x265441f4041822e 0x1c08b864b13d6 0x17ec4a084108c17)) (q (w 0x83c33785e10106 0xd2c4ae8cff036e 0x1b34544860b0ed6 0x21dc455864111aa) (w 0x104003802b01a6 0x12641f184da8c17 0x9b422d476b8afa 0x1b3c10788350102))) (q (w 0x211452281b50696 0x1f7c38987d10796 0x22343b588c30bce 0x182c3b288b313d6) (w 0x10443b81171156 0x10601580d3000e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(2,11438305440071300743187),(3,16979255381),(8,633902378470275643323539177662),(15,1720444884026638401),(16,846777897163235461),(17,8560118009301034123397),(21,9335092931777203462164),(22,8560307180278673342613),(24,959372835650085017),(30,572010483352567861),(32,626467481985997647437422305305),(40,10330320810210796642311),(41,10330568516987066195975),(43,89464347903039054343880711),(46,1265563178176593945),(49,900803498021822473),(61,92367097765991),(65,1153060607928680605),(76,109962438058089),(77,3320765255824324280364),(78,222105711403052),(79,7047444454062500708488),(80,515041091128496350622567727240),(87,8457975279315060953397518277951494),(91,131407076245681),(94,12081062043),(95,117661972979867),(102,77380661434359820211462366),(104,1823973793681547270),(111,1540370717047709781),(114,8264952076524132671509),(116,25389360799403214108672004),(126,8301976199304294498320),(129,8486204919017993052181),(133,3468379716618840866835),(141,106389051217816168939388937),(144,11363464594523139973161),(152,70125519857961785946972329),(155,1139547610493157502),(165,9408852893623251181725),(169,27203708975713965157236780),(172,210469454010749894714980565017),(173,9445872513898734067886),(174,6789217063576334811268),(177,139103322218702),(178,19647258394216945212899336),(190,436899747228958745),(191,6937153604572396813517444396621845),(202,126035128804232467466305562),(208,1143980832315859029),(211,19647332181198187853430801),(212,10330613552982870097937),(221,1261055727976554521),(228,141304358510688),(243,108202698242201285109817351),(246,10847144917140509089798),(251,74357498236005667501834374),(258,89462466222551896017911816),(262,9445872497403442348204),(263,1153060608063275196),(264,1044959372122824868),(265,76170886942897517291208872),(274,37479061866046405432614940),(286,8707908162161353302184),(287,1116994422614433833),(293,8744747577974843482260),(301,66526963753025),(302,126455716831366),(303,130307094978766),(304,12986944728737727643665),(306,103372345095982698601963542),(307,15200680120022714261529),(309,6896328775943940990410314177626116),(313,69827109249077),(314,9371648620262064889941),(316,77380587498735596450586777),(319,2361444477154332344336),(323,1878069772278399068),(326,19647295310230786880356356),(327,6789217066326187810969),(330,762589200042650530363560067078),(331,6896229739833882330754129684643844),(343,10330415389651463372805),(345,11806479192865219412000),(348,69824827531317),(360,9445872513899808006341),(377,7121289988698641997972),(378,4990064567963310287404148496597126),(379,905329640121639048),(380,126035017979635242799349786),(381,7084410015749225414812),(382,9298023808193998979227),(383,8707908162161353261224),(385,53175366974505505301794327769575997446),(386,9076816018191838306482),(387,869294245831483545),(388,1108009767241474203),(392,1819489987679600669),(396,1711436584052023325),(400,1819487788119474205),(407,19345063877848428137775132),(411,55617081744409742328144007),(413,27203967239142594794635270),(415,1842018978516606982),(420,1585320401457348637),(423,9445872477612233072813),(425,139100905914525),(427,11806208974137992675345),(428,9298023808193663434908),(431,6678523091085048389780),(441,210015244501051),(446,140200686117036),(452,36573769570975876607320084),(458,544992185599828041),(469,14020088505352482988085),(476,139652338819167),(485,10330613552982870114321),(489,9408884439714182586569),(491,92917927051288),(496,1076488417469587590),(501,2535556245424471096730552237522982),(508,562996686222671901),(509,391848905736101908),(512,122608030015634),(515,12839492374438441771036),(516,224306412503116),(527,1148524020670898357),(529,633902378470167534939766292628),(541,1148538315932745878),(544,68629144009654251201440942259461283910),(546,9445872513898734166197),(547,77378373745327715944472721),(549,1153061706366836926),(551,1720444884831887425),(553,1121520016099434630),(562,3542180230654153293840),(563,77380661434346623454322867),(565,1153061709319610556),(566,554659404659050867546205044872),(575,29319919505397767626555414),(585,7859263343236157448361),(590,188022595969049),(598,170428664692761),(622,66526292484149),(629,114859316620739711664037924),(630,98964167385153),(631,1531276106215890964),(632,4686035992510108016665),(633,6789217066326523355284),(634,1153058410314793129),(638,16711753812),(639,10921017483819036778504),(640,9445881489759290073248),(641,4095636594410358423596),(644,9335065917328211648672),(648,9445881522749001294014),(656,761192459464155268),(658,29017651170518961356374044),(659,1139521218791415961),(660,27203967239144242988359686),(662,123709890871453),(664,121510330744989),(669,93098061391700600899706884),(672,105015844151461),(676,1585320400987488321),(679,1783495277937418316),(694,1139534415481462938),(715,74659729605326637284892836),(716,13208364209916567142441),(727,436899747228983325),(729,12581143382363686453321),(733,342312608973602825),(736,4464580493531446640672),(737,16710893592),(738,292754868647698440),(742,77077581330138582339649705),(744,99517144965267),(761,1472738107891236910),(779,77380661434359820144066734),(781,1148557008301424797),(787,1265544484197007380),(789,767561209891769560786784108550),(792,28412966809682178847457300),(811,4464580466589988847624),(818,633901772789642017670159474848),(820,98967322140813),(821,1540278906820042759),(836,2793753),(842,58034195297658184902639641),(847,76473118397796776538341508),(854,9482775003198496850098),(855,4464580484184322637832),(861,1153061708313116862),(862,12544920962996204355604),(878,2804229396311381688324),(879,213856219611140),(880,216055242866692),(881,218254266122244),(882,33551454981403057256972292),(883,124824616366432827151122451),(884,222652312633348),(885,224851335888900),(886,1720444882952634419),(887,762659317740206191054910816260),(888,1265544484197122068),(889,2287567419519688425480),(890,436896998315532336),(891,2821379144015370265563599475942421530701824168),(892,3547445),(893,170434436153382),(894,12618969113984703545351),(896,4612068857384486019092),(897,77380661164111953577476256),(898,490934144717930540),(899,216057927548972),(900,1139538264241840329),(902,127006747828393),(903,13208337187768711176199),(904,16711852128),(907,3449113),(909,3514649),(910,3547417),(911,9445872513898264248477),(912,11474343244840013709350),(913,3350811),(914,63145226393507633703827644599337918546),(915,8264843959344669401113),(916,2547999),(917,3547423),(919,77378373727307819205763225),(920,3252517),(922,960734560171880867621140332548),(923,3186983),(924,99135754550044025355288644),(925,1328615222764298316),(928,1531332181376016466),(929,3481897),(930,3547433),(931,216060075294796),(932,37480242601799905253564444),(933,217707194990636),(934,222657145061452),(935,222105241501740),(936,224854020571180),(937,871608923411475771952847912968),(940,864776896871931929),(941,38552196011854871635480629561312821268),(943,1878051627853299732),(944,8523404684932469547160),(948,3547447),(950,1711436584052031547),(951,1157564200911634496),(952,12987079838376621506589),(954,3350845),(955,1139516821281841321),(960,3547457),(961,544983389372096532),(962,626473528496969908161036492948),(963,3252549),(965,3318085),(967,98966247743509),(968,3252551),(969,3318087),(970,30830597097011191943839748),(972,3449161),(973,3481929),(974,3514697),(975,27381252195),(976,3252585),(977,217709342736460),(978,572023680109568053),(979,1878068121400131634),(980,2662693),(981,1396163718005923847),(982,16711950360),(985,12544222866021097381908),(986,12544222866021097775172),(987,76170886942901916948562052),(989,16711360584),(991,3449175),(992,5132024102214232180264296217116804),(993,1720513054888353857),(995,9298280533713791295624),(996,77077322904563873509220500),(997,5132024102214232180264296217116807),(999,626467483646479369937939046548),(1003,2891897),(1004,4464580475937112850464),(1006,170430141308978),(1007,124830151204862002941583385),(1008,14131746243216962732054),(1009,69827377684533),(1010,140202833862860),(1011,3383655),(1012,9334881263145278742681),(1013,13245226163519336554518),(1014,10330469431197724491796),(1015,1153061709319733421),(1016,9408979015306290307265),(1022,463918595878305799),(1023,732948758678933967724783665156),(1024,1121523315909337272),(1025,139103053717710),(1026,4464580473187864035348),(1027,544992733543440404),(1028,828761848581095571),(1031,3121529),(1032,106115557138606),(1033,1531277205727518788),(1036,4464580475937247166496),(1037,4686017987456105152544),(1038,8486403092793753395252),(1039,1148557008704340161),(1040,14647106647829904506884),(1041,12618144960200697258009),(1042,71335183664443400249737413),(1043,119998505593084561550655492),(1044,15385147574503101579341),(1045,30829305680793252013350916),(1047,170432825442329),(1048,37783396443433098956726304),(1052,17046364245),(1054,756683907134595081),(1056,490941842641748012),(1064,154484739457046),(1080,96725429056282854917668884),(1091,391848905736101913),(1097,126450884223017),(1099,9335065932172424052893),(1100,11363433067675876753413),(1102,1540347077346385942),(1105,124825649627337670324174870),(1110,1153061707239112815),(1111,1153058409308233897),(1154,77380587498735597725876384),(1157,9408978994412817457305),(1158,12618036868861838114889),(1159,12618036870511105556559),(1160,4464580457792821952520),(1161,29319919527889374464344072),(1162,9445881522747122237628),(1163,1720444885033271358),(1164,170430141308981),(1165,1540282755446382614),(1166,6383316631413488566420),(1167,14021056788617746849869),(1168,1720444882952806462),(1169,4464440851152645595156),(1170,28412966809682178847457288),(1171,544758000333963606812479692934),(1172,1540284404713701401),(1173,1387155418501259289),(1174,170430141308966),(1175,3383639),(1176,108210298305266001851498518),(1177,3383607),(1178,2547993),(1179,2287634973514098982932),(1180,9445854485204156858464),(1181,210015244755041),(1182,3416445),(1183,309514329740872988338164072470),(1185,1071984270166614182),(1186,1261055726567235604),(1187,66498963579883003948712076),(1188,1153060609606656157),(1189,99135754496000829826842632),(1190,14094708658023879393302),(1191,1544804497485185046),(1192,1540282755446104086),(1193,170428463489046),(1194,170430141284405),(1195,1153061709319864540),(1196,1531274456680013844),(1197,3383679),(1198,9335178538108174475421),(1199,702645111263600673),(1200,11363464594523139842073),(1201,11363568183911840456729),(1202,633902378470293671466279485628),(1203,1148557009912430812),(1204,14942101413027458990086),(1205,1148557008704118973),(1206,1157518019946799189),(1207,1387155418836803613),(1209,74357498236005664011919492),(1210,127007888842916),(1211,65977140707352),(1212,25703686248),(1213,572023678968537113),(1214,1148557007965921468),(1215,46733606690841),(1216,140204578291884),(1217,1148557009912299708),(1218,1157565308677881920),(1219,1139537712271237289),(1220,4095636601008770613294),(1221,1148557007965921461),(1222,9445854478608161480873),(1223,3137889),(1224,38387453493361538668937248),(1225,84119082680392),(1227,26297272761822387823099924),(1228,77378373754333815486283921),(1229,3416405),(1230,945824577910304293926627541036),(1231,13209264929842041069615),(1232,4464580456143554527252),(1233,29319919527919614859722784),(1234,74357498236005668642955430),(1235,3514721),(1236,8265145769249046364316),(1237,19647332235247982129479712),(1238,1878030185027371028),(1239,4464580488031270838297),(1240,115465033918161135642271766),(1241,140204444541135),(1242,1387176309222187044),(1243,1153061709319864508),(1244,1720444884831944769),(1245,7379400274594278998037),(1246,1148557008301686972),(1247,2629943),(1248,4685765756189017423904),(1249,689132662241525788),(1250,9335164991572211376281),(1251,106115355779241),(1252,7822288786995836600404),(1253,1139511872942481555),(1254,169328347742228),(1255,1139527816062607517),(1256,127007888842789),(1257,84122639433780),(1258,3320765255823988736044),(1259,846777897163399315),(1260,959370087072440467),(1261,117110136283270),(1262,3088693),(1263,2531449),(1264,66524010545172),(1265,170428664815654),(1266,9408978994412616229017),(1267,51509349549918072439445008217874251780),(1269,1139547610426122409),(1270,3416373),(1271,31435871731117794965897241),(1272,10330568534579856220180),(1273,25692699239112873404039188),(1274,995362044612689952),(1275,3514709),(1276,1148557009912398008),(1277,9445854497302006636713),(1278,9335097437577800917128),(1279,4612122915425703338009),(1280,3449209),(1281,544971293066657824),(1282,544992733879042077),(1283,3088725),(1284,544983389372448788),(1285,1720444883154198590),(1286,9335052421375286984858),(1287,1139532215585702045),(1288,15384967400829514850324),(1289,1148557008301629628),(1291,22885113960),(1292,115465033918152339079282710),(1293,139101174472756),(1294,11363577184513824161817),(1295,572003885477265433),(1296,16711753824),(1297,26296534932603932594405401),(1298,563017031751532604),(1299,119861063303365),(1300,12544348967910376710164),(1301,69518990471412669406175314),(1302,8560307186876347433160),(1303,1396185707835703334),(1304,1265540635704983572),(1305,9482747966750613733440),(1306,4685765761686709780512),(1307,1720444884026376243),(1308,1044959372659728548),(1309,9408979025201693458618),(1310,619045283798338812550239895698),(1311,1387154318989631508),(1312,1144052860663316655),(1313,1585320401323089985),(1315,126033652911562739270451205),(1316,1441221704109391904),(1317,1044962121438535813),(1318,9445881522749001547998),(1319,38387896242242555199627289),(1320,170430141186086),(1321,207266465685601),(1322,3320765255821304053764),(1323,2140029502323630850052),(1324,1139538264241578153),(1325,3320792278522472734724),(1326,1135034664614461636),(1327,76171071437359852419358856),(1328,636377653311083267420805570729),(1329,139100905971886),(1330,959382182504931349),(1331,1720444885033271361),(1332,1112492474402766900),(1333,37783433305410893599178784),(1334,15385147558010427047996),(1335,15435374631),(1336,169328817643556),(1337,12618144956902162448454),(1338,4095636596059961507884),(1339,2793801),(1340,99517816225964),(1341,77379554490089513927573649),(1342,1139538264241840292),(1343,9335160511064274591891),(1344,170428463489062),(1345,869295895300423853),(1346,139103053660317),(1347,38387896215219308503482400),(1349,77380661164109754017374368),(1350,1022608598670229541291590926361),(1351,109413085282471),(1352,175928370536496),(1354,77380661164111953577377937),(1355,3514711),(1356,170437121564694),(1357,1540340480477945881),(1358,3320765255824928448516),(1359,9445854497302006735017),(1360,16711360608),(1361,2810165),(1362,1711437685778645084),(1363,1396185707835727910),(1364,9335160511064878760114),(1365,12544222866021097578525),(1367,19647332235247982129446932),(1368,139104127500494),(1369,1711437685778513980),(1370,1261030437799796743),(1371,29319919505397767626555417),(1372,99516876472454),(1373,136904701427878),(1375,170427859386390),(1377,77077544414117043620905126),(1378,1400671166997774358),(1379,139643815895093),(1380,12581147876616525348872),(1382,1441221704109490208),(1385,3800466176181677662233),(1386,1441249191900184608),(1387,140754200355000),(1388,16711868500),(1389,1261090910939324424),(1392,574472488588319747308102787092),(1393,1040433780048076967),(1394,106115557081245),(1395,13909259409475521249300),(1396,4612100396326377136148),(1397,127556503052325),(1399,77380661434362020241326273),(1400,1387155418031357977),(1401,77379554359465331444269213),(1403,1585336894333091872),(1404,9408979025202364457129),(1406,309514329408786528776199782420),(1407,31131979875570177766735876),(1408,4612100396326712680473),(1409,7084112727589907767321),(1410,114860497212369227316109332),(1411,139654017376430),(1412,15200680126069894455316),(1413,38387490413869084560539692),(1414,103915996954781),(1416,12986944727637813633041),(1417,141303955308668),(1419,1044959372122628260),(1420,9076843046387409543207),(1421,257506036793998641153001570312),(1422,139644487065687),(1423,2531609),(1424,4612231011163079073852),(1425,12986944728738130296861),(1427,1860056471401144342),(1428,572010484694687769),(1430,1148557007965921437),(1431,56830784619348350871534148931916283908),(1433,188022998622293),(1434,3210102802481169088534),(1435,4686036011203080978492),(1436,3468379745757778223129),(1437,27808430166941764950343700),(1438,2809977),(1440,170427658059801),(1441,4464580491881843572758),(1443,27808430103891370167156756),(1445,12618969110135271899158),(1447,1245207),(1448,31133160660864922755940356),(1450,1697904893978943508),(1451,69827377684565),(1452,1044959372659425413),(1453,4686036011203080994878),(1455,1035937873579024425),(1456,436899747228958785),(1457,117661166788679),(1458,9076843046387410083975),(1459,77380587377133459514589332),(1460,37783396443444095414935572),(1462,1022420481855627428),(1463,1148526767771533384),(1464,12101951378660031799304),(1465,1022418282630906004),(1466,77380661420849018577494191),(1467,9445602261633180622909),(1469,27649843304),(1470,79169199677481),(1473,1261055728781828116),(1474,954848893111279751),(1475,139101174472878),(1476,12544348966810663952413),(1477,1720444885033402430),(1478,544971293200875552),(1479,93701196901652660139024406),(1480,109959283810345),(1481,27808430103891370167140360),(1482,3579051193653321211912),(1483,9445881522749001416894),(1484,106115355779217),(1485,218254736023556),(1486,7121289990348714803263),(1487,10330320812410021150725),(1488,1585320401323122720),(1489,1720545490481430553),(1490,1062255322732092060519150829588),(1491,4685909893919564873760),(1492,170430141284371),(1493,170428463259667),(1495,12987079838376621940768),(1496,77380661434351023514378446),(1497,12544200348019940556805),(1498,1585320401255964704),(1499,1261025489527668755),(1500,1261054627055607827),(1501,1148540514956067020),(1502,170429872848918),(1503,3394583749617892139028),(1505,13208337187768711561257),(1506,210015244632161),(1507,1148557009912176828),(1508,77380587498746592842129556),(1509,1396143375027191815),(1510,9408979023552426025150),(1511,10330505466592283009046),(1512,170428463464473),(1513,84626615338612293112111126),(1514,1589840493758890006),(1515,12987070831176964505632),(1516,9408965508355497582782),(1517,1720444884831576111),(1518,1720444882952527919),(1519,1148557009039663292),(1520,614076294861681134167680811156),(1521,3320778767723590647824),(1522,767561210113112478022038241296),(1523,113945944440104512735682601),(1524,170427591024662),(1525,1396143375564267558),(1526,1711436584051941421),(1527,1711436584052072507),(1528,10330559509787811454981),(1529,10330505457795518857223),(1530,544953148775759880),(1531,4464580457792821968904),(1532,170437120507942),(1533,14610258205025279508553),(1534,2515249074903823188992562502352900),(1536,77380587498735597255950484),(1537,136904700387367),(1538,141304359002176),(1539,141295700901952),(1540,18858582120),(1541,990910129817288852),(1542,99135754491495030974652441),(1544,11806488233050628382752),(1545,25389360799404313821626372),(1546,1441220604597854240),(1547,10920940888539839766533),(1549,13909313446075121041416),(1552,1441187618108071968),(1553,1720444884026376251),(1554,9445881522747323556028),(1555,11474266673745844420628),(1556,1819489987478298665),(1557,1724914395572043808),(1558,9076798001594171441302),(1559,1531274456948449348),(1561,1589840494832894014),(1562,1860056473280430142),(1563,10920940922624901677064),(1565,571978045544669192),(1567,170982581968993),(1568,14647975849153043628057),(1569,4686035998008135876640),(1570,1824027674583752780),(1571,122416283458847224768331844),(1572,38387896273767753061204000),(1573,12987070831177568526368),(1574,12987070831177568362525),(1575,1130504673687797908),(1576,9076798001593969074199),(1577,7121271974300132548756),(1578,2398355985747843219478),(1579,136346421878869),(1580,29319919527918515347783700),(1581,77380661420849021262217422),(1582,1720444885033402462),(1583,114852565098906733662429217),(1585,15053002578593220976646),(1586,12544348966810663755801),(1588,170428664791065),(1589,4021732521227411881988),(1590,6896289163978562324007950806982717),(1591,1288081174836748302),(1592,8560081976655523119113),(1593,1396172513696170031),(1594,1396172512689307655),(1595,6287802010311379885769544899379204),(1596,544988887534764064),(1597,1585320400517718048),(1598,3407993),(1599,2793593),(1600,23690420328),(1601,4464580493531580956704),(1602,9408961004756541432034),(1603,14020088513050138124341),(1604,12986944728737324933137),(1605,12986944728738130567197),(1607,76472859994754359898669204),(1608,206716307038281),(1610,127556503502957),(1611,1540298698834763798),(1612,37782510954696409440813088),(1613,9408979023553499766974),(1614,188022797295701),(1615,58337681405931764137042065),(1616,135805256892580),(1618,1153060607123431581),(1619,626464158657640977000998150292),(1621,1148557007496159389),(1622,136905037242564),(1623,136904700698693),(1624,126039704213774038393856060),(1626,99516339626118),(1627,136905171460193),(1628,1842020078028251140),(1629,6936816844380297962602180143947780),(1630,9482747976646218530880),(1631,1148557009912316094),(1633,9408965514402811355326),(1634,114859759342597481028755488),(1635,572025880273862718),(1636,1540278906820018201),(1637,544986138151632964),(1638,633883637721715640168799756436),(1639,3088695),(1640,67628085788694),(1641,1126035162276708530),(1642,169328817643540),(1643,544992731664162836),(1644,10330415389651731947542),(1645,10330613566177009647636),(1647,12544222866020157857817),(1648,12655038445049581412374),(1649,70126036420842894237401220),(1650,76170886942895869164757156),(1651,1535760461839351828),(1652,3579082729299630071830),(1653,436899747228958749),(1654,3375225),(1655,66526292648006),(1656,544983389372465174),(1657,1148545463832142025),(1658,76171514132194375289446569),(1659,9445881514501254799550),(1661,2302073),(1662,8560329699926144778374),(1663,1139540463197888669),(1664,9445872513898734166173),(1665,3210116308882205909012),(1666,9335178530960543547549),(1668,170437120507929),(1669,2398360480550706520068),(1670,4612231000717047078932),(1671,45943830283361617287807000),(1672,66524815990809),(1673,1139548159443837116),(1674,391859901523566642),(1676,9187325324955051303060),(1677,1153060607593390268),(1678,1153060607928934588),(1680,170428463489049),(1683,170432825565209),(1684,238052790673433),(1685,11363757346092111798297),(1686,423374102456385561),(1687,8744680027829260558468),(1689,10330505461644010897425),(1691,1387190602873348146),(1692,69827377963105),(1693,206716306792489),(1696,544953148775776264),(1697,1441221704109490201),(1698,175926223011865),(1699,1391629878721429524),(1700,16913375373),(1701,3320765255824458637356),(1702,9335178524913699397813),(1703,153933775577108),(1705,1441221704109490224),(1706,170435509895190),(1708,1396185707835727894),(1709,138554371571901),(1710,1126036811544150194),(1711,636377653938272567027515695273),(1712,436899747228983361),(1714,1387141674135953433),(1715,1585320401323089952),(1716,8117436686676624883865),(1717,4464580493529634553916),(1718,1148557009039925461),(1720,12986944727638283100177),(1721,1044959372659425429),(1724,1860038328989302806),(1725,6287802012427000061084647896956932),(1726,139654017433777),(1728,9408911461862038323398),(1729,1837528577726980174),(1730,4685878361574743728172),(1731,423386199433420853),(1732,1139514621720789020),(1733,1842018980395655174),(1734,15385147560759206117436),(1735,126451958227017),(1737,9445872513898734149806),(1739,2793783),(1740,544987237797503001),(1742,15385147558008279416877),(1743,1697904893777821703),(1744,1842020077893992452),(1746,115465033918153988346748950),(1747,8117288054694178029629),(1749,4464580457792821968916),(1750,129757941899301),(1751,37782363340203724858834988),(1753,544953148775776276),(1754,1540353673946349590),(1756,1261061223655587860),(1758,544992733677658150),(1759,950360688592978068),(1760,544992732872228886),(1761,562997786539630612),(1762,1139538264241643693),(1763,85771571437601),(1764,99135939067026007887781958),(1765,9261373532570748764310),(1766,544992732872228889),(1767,574472488588427835350440443989),(1769,1148554809748234424),(1770,14093884498193632993367),(1771,1148554809747972277),(1772,12544348973408069525524),(1774,28992020584),(1776,9076798001593970114583),(1777,106115422920873),(1780,55616823422429918951276679),(1781,990909030104375444),(1782,1585320401323089945),(1785,1130524467044843668),(1786,544968543817842724),(1787,228702781145113),(1788,4612122914324513988628),(1789,9445881518899099844731),(1790,1837521980522930254),(1792,9408979023553500029150),(1794,217707664891948),(1795,1153060607526084765),(1799,1540278906014343187),(1800,12618036865012607426579),(1801,31133234447846165530746900),(1802,170428396429350),(1804,1261055726097432584),(1805,4464580494630958309396),(1806,12617996332616565071891),(1807,12618036865013211799574),(1810,170430141087763),(1815,36573843403009610410622993),(1816,72240106916522971331068040),(1817,572025880273813598),(1818,109957673000977),(1820,3209967671400791711748),(1821,9408852905719624155286),(1822,14020088513049064382509),(1824,14093884495994609451030),(1825,30830486416546749686530052),(1827,1585320401457225760),(1828,240187571441019956135555612716),(1829,126452360929359),(1830,16710795288),(1832,30829305680793252013326340),(1833,307037240588872628475169177628),(1838,14906410399176231034912),(1840,4464607518978239438870),(1841,140204712665279),(1843,76774611865821897657065497),(1844,762589200042668544762002423814),(1845,9445800424966601416864),(1846,98530332314965985013850118),(1848,864795044384989340),(1849,74357498236005668642668679),(1850,8560329705974398263431),(1852,1783478785128718412),(1854,12987070831177568526401),(1855,1396163717401845785),(1856,9076870068535266394151),(1857,963883583378350217),(1858,169334790332452),(1859,30830929165428868883472390),(1861,70125113957525223174865041),(1863,1396172513494868009),(1865,36573843403005762589687837),(1866,36573843403005762589663249),(1867,1261021641035620360),(1869,10330559516384411435016),(1872,1932073379146440726),(1873,1391641423861981206),(1877,1860038328989302809),(1878,1540282755446259737),(1879,99139185693982980500168729),(1880,12618969110132251762695),(1881,1540282755446358035),(1884,28715308994614063085436932),(1885,1697926884815781926),(1886,1697904892972613657),(1890,1842007985816510510),(1891,4612122914324849532953),(1892,38386973868998523199995908),(1893,11806353092076257017881),(1894,1711436585126027349),(1895,10330568534581466963993),(1896,463922444504735785),(1897,89464347903039054343864345),(1898,1711437685778645052),(1899,15384967400829514850329),(1901,6287802010311490584249486452924437),(1902,12618144956902162350105),(1903,170428463538214),(1904,14093884496543895789647),(1905,3099395315889243996164),(1907,1720444884026400827),(1910,17531121683047830522052612),(1912,1711436585125765173),(1915,12986944723789992796192),(1917,30829748429675369062522886),(1918,15385147574503235821645),(1922,544992735355478069),(1923,1396172515172565033),(1924,69827109388375),(1925,13208422760010325221414),(1926,33551012273072582468943916),(1929,1860157076916592705),(1931,544992736026746945),(1932,130868618329269356206637097),(1933,9076798001593164652694),(1934,130881604994736979389620253),(1935,14647097629632178044934),(1936,10330568516986596392967),(1937,1720444884832075841),(1938,6612798422729536300421297610293289),(1939,9408979023552627589310),(1942,15237452008780970213426),(1943,14093884498192559104071),(1944,563016480049553468),(1945,563016479982395452),(1947,37479061866046405634015260),(1956,10920940892388331790341),(1958,9335065917328211706009),(1961,1720444882952626235)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2580333 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a2040c3611851 0x1fc443d40418082 0xa4c4f34361910a 0x1f3c175889688b7) (w 0xd84655854311ea 0x23fc27688ba85d7 0x34c02080c305d6 0xbae00388d90056)) (q (w 0x13b643d84c510e9 0x31a2305c4c511a1 0x10448147658526 0x1e26069887e8ed7) (w 0x12642be83e309c1 0x150c6f544e185d6 0x1f3c2ab889c8f9f 0x202c49781111196))) (q (q (w 0x1e2427080c30ca2 0x236447f802b05d6 0x10d45fe42eb800e 0x1e2644388b689c3) (w 0x15ee205840d0af5 0x1b0465b86110e3d 0x1a5c18687890cda 0x1b0443f85431956)) (q (w 0x34c263876b0cda 0x22ca38fc2eb0056 0x186c4ae830d110e 0x207a30dc66d000e) (w 0xd6c45980110a66 0x1c24c8e7f0fba 0xfa43ca40118526 0x4f449485890076)))) (q (q (q (w 0x1d9c38d8a97134e 0x23540c985570022 0x21dc36081110c36 0x16b4003871f11be) (w 0x31c06b80d30082 0x4617586410056 0x11dc24f402b9152 0x1b7c38580e68083)) (q (w 0xbae23c8eb281cf 0x391c2c4877117f5 0x1c2e01588668c37 0x1c7e1bb81df1501) (w 0x33b23b5c6d11209 0x1dc62b48123164e 0x2f2a3c4c4c90e15 0x9cc47a4795824a))) (q (q (w 0x1f3e3c488a511e2 0x37606580dd0dd1 0xc823e7c7110f9d 0x9cc45040dd81ba) (w 0x1f3c46d88df000e 0x1f3c46a84d5000e 0x1442190c70b000e 0x48c5a147f19cc6)) (q (w 0xf0c41fc557106b 0x2d02432cd8f11ee 0x24bc49489510b62 0x6ec4d787131266) (w 0x23dc43381110aae 0x6ee45d8cab10fe 0x227609c8b1f19a9 0x3732450c3751df5))))) (q (q (q (q (w 0x22ae14985d903ca 0xa4c2ec81e51b81 0x34c37881389283 0x1bc61498117033e) (w 0x48c73f8ea10ecd 0x212c23088c892a3 0x250608b894092bb 0xde40918ac512a9)) (q (w 0x48c56287dc92e3 0x45c1e549958526 0x279e4998f12935f 0x34b24f4c47d0c79) (w 0x13d2056c29b015a 0xde44a84a1585c2 0x189e313813e948b 0x1c82544c5431a01))) (q (q (w 0x1c8659a82cd0c42 0x1c82549cd550b9d 0x33da4f7c9ef0c4a 0x66c6994aad86fe) (w 0x25c62b48970957b 0x219a4f7c11713dd 0x23dc4a08ac18992 0x262c4548895103e)) (q (w 0xf0c4f749418a6e 0x185455649ef83ca 0x14dc4de8b870c2b 0x131404c8f08955b) (w 0x7d41ed85d2958b 0x2b1448143db8c26 0x77463883f08ba7 0x16742d083c3138e)))) (q (q (q (w 0xd8443e82cd074a 0x1da43ce849709da 0x205c40a80c301a6 0x45c1498653100a) (w 0x18144518b7a86c3 0xdf4453881d0d76 0x1a7408b8361103e 0xd864c58cab0fde)) (q (w 0x207c276cd8f1195 0x15bc262886706c2 0xce42648ab108fa 0x14dc6b689bd061a) (w 0x201406988848673 0xaf21b0c30d0696 0xb4c22281d10c6a 0x36d45cb459d868a))) (q (q (w 0x30c24b862d08de 0x45c73f8cd506b6 0x24bc40b86f90ed2 0xd6c456462d9016) (w 0x45c4058ebd1146 0x207651889f08fdf 0x1042453c3c30c61 0x1745c14a319292)) (q (w 0x224c465405d86ca 0x387a562c8951127 0x27ba565c7dd0c4a 0x152c25149ef8bb6) (w 0x45c40587ef125e 0x117422c84088fdf 0x39c79b8f48959f 0xc461888e5c95a3)))))) (q (q (q (q (q (w 0x117428dc51b0b15 0x2b7e138838e95bb 0x2862188c31106c6 0xde4091894f0fc2) (w 0x10fc2f983ce8fc3 0xb2453985b704ae 0x49449086a90dda 0x4962aa8da506ce)) (q (w 0x17ce4f387d11485 0x24cc497895b0249 0xdac56f412599da 0x28660c68c788ddb) (w 0x21ca539c18d1109 0x269c5214adf831a 0x152c1a44a43902a 0x2bb60cf89448693))) (q (q (w 0x3c1a57ac5550fc1 0x205c3b488f70526 0xd144b588a90ca2 0x359a57dc8bb1206) (w 0x2252587c815134e 0xbac0734afb95f6 0x2c3e5878650962b 0x141c587818d10fd)) (q (w 0x2bec33686970a86 0xa9a57dcaf51206 0xbac14986fd12d2 0x1be4497838d013a) (w 0x202c13b87810ed2 0x25a63288a03102e 0x391c286845902a5 0x20544d385870b12)))) (q (q (q (w 0x1f6440c865504ee 0x21fc12680991196 0x22a46528a63099a 0x22541868afb12d2) (w 0x1f6603d88f682a7 0xe420a9c55702a5 0x1e0438e8d7917a6 0x194408b88171016)) (q (w 0x6640a98867112a 0x54e2ab8afb061a 0x1a5c2838a430ca9 0x23da4b4c9030cda) (w 0x175403d809919e6 0x17ec297841112d2 0x240c33689b70d2e 0x202c4ad87c28a5f))) (q (q (w 0x161c28386970caa 0x269c0a9852f0aaa 0x66457d8655102a 0x177409247c395f6) (w 0x2bec44a852f0f86 0xf6c208412582a6 0x834314866f13b6 0x54e2cd86971792)) (q (w 0x1f82092c12511dd 0x16465c452f8ad2 0x25a61758da08f87 0xaba4edc059173d) (w 0x3c246034a4380b2 0x2bee2be81250cf6 0x33b2592c4cd0131 0x23dc59288670fbe))))) (q (q (q (q (w 0x2bec2ea85d9180e 0x15f4092867b112a 0x16ac2cd85f495f7 0x3c5c57d45a98b52) (w 0x37aa592cb250beb 0x1042593c63d056a 0xf4c3478b2708fa 0x25d438587090b46)) (q (w 0xecc336859b0c8a 0x1ec04c86d911ee 0x15f4092864b164a 0x17d42ea8afb070a) (w 0x240c283881e824b 0x201a23ec8650b0e 0x10220afc16102be 0x11f445d416188ba))) (q (q (w 0x269c40589e70fc2 0x63423ec655102a 0x301c2a182788beb 0x1f8433d887f1176) (w 0x4942fa847d0332 0x7cc05d812c84f3 0x11f626688ca825b 0x273c439427984f2)) (q (w 0xfb400b83ae8beb 0x126c54943af87e6 0x155c13c449b877a 0xa9438581ba84f3) (w 0x21961e187ee8db3 0x1b624bac11719b1 0x31c3754a9384f2 0xfa42514afb81ae)))) (q (q (q (w 0x2c9656e8e790b12 0x128c21a850d17f9 0x14362c485871c8e 0x143473c845f0a35) (w 0x1b8437f8b2500d6 0x1ae00980c50dc6 0x1ac074855705d5 0x4e409e80131d62)) (q (w 0x45c0fd80070cf6 0x1c7449789a70326 0x205c40588150ed2 0x49454988670caa) (w 0x21b222fcf1704f2 0x9e613c845f15ea 0x161c723847709c1 0x155c251849f0b12))) (q (q (w 0x4e409e8eb10026 0x1da438e892f134e 0x195440b880b102a 0x117e33d8279022e) (w 0x9e2270c7930e79 0x3a213cc45f0326 0x4c01d806b08f2 0x4f409c849f0946)) (q (w 0x1c603882f680d7 0x219a22fc5f11471 0x9e42eb850d88fa 0x23dc4fa881e8a37) (w 0x240a28dc5570a36 0x146c1dc851b0fc2 0x22a21dcc8bb0932 0xee4097802b0376))))))) (q (q (q (q (q (q (w 0xac57a89028057 0x6ee13988fc8057 0x1aa015c25b0055 0x1f7c5ea894f0e26) (w 0x1ae08b855506ce 0xd141698b6d08bd 0x9ce27688bb03a2 0xee613989871175)) (q (w 0x146e0158279024a 0x24bc6bc85b10945 0x336c53285868e7b 0x45c39e87130fa2) (w 0x219c31b83b30aae 0x13b40e8845f0a4e 0x117e47b8279024a 0xb642e8852113f9))) (q (q (w 0x149e2ea852190ce 0xcf414e84930c79 0xcf633686450b9a 0x3714293806b1206) (w 0x117c386859b1496 0x4940fd80070cf6 0x146c15282790baa 0x1b6458e402b8056)) (q (w 0x194440582790e7a 0x22e465581ba80d7 0x67c08b887f00d6 0x9cc45484cd10ce) (w 0xac13c812509da 0x524096821e80d7 0x17ec04580790516 0x1e140b7816b1a0a)))) (q (q (q (w 0x21fc2a180f70696 0x296445d82df031a 0xee42cd8a4b0e16 0x1754092849900d6) (w 0x1ae015818504f2 0x13b407bc4cd10cd 0xac0cc806a824b 0x15a430e890c8057)) (q (w 0x1ae4ad892f089e 0x20641c880d10101 0x1c743c0819d027e 0x23ba040c655102e) (w 0x25042e9412d8056 0x240a0b5c12d1176 0x1ac44d41bb80d6 0x3b3c40583c30fde))) (q (q (w 0x195440b871d1582 0x5ac09680991196 0x19540dd880a80d7 0x1ac46586c30132) (w 0x1ae47b816b025a 0x25040b5c4c910b5 0x4b4262806a8377 0x9ce262812c80d7)) (q (w 0x14dc4de830d0c59 0xfc213cc02b116e 0x11e470e43b98036 0xce65568338889f) (w 0xe820b5c02b02d6 0x6f416f876b0eee 0x14dc0b588c110da 0x117e015876f025a))))) (q (q (q (q (w 0x124e45b8e6311e9 0x124c0b584c910d9 0x3c14015876f08be 0x5ae784812500d6) (w 0x273c1868a0510f5 0x3ec16c82c5116e 0x218c45281d10062 0xac035812502d6)) (q (w 0x1b442ce41258992 0x496092886682d7 0x6140db89751109 0xd6c46083610cca) (w 0x1da41498e7f0fde 0x1dbc32988170e3a 0x208c09685370056 0x194c405892f0786))) (q (q (w 0x9e41d988b086c3 0x182c329802b0672 0xd84784802b0ede 0x1a842514279825a) (w 0x202c75e892f1146 0x22a219cc1170caa 0x4b429b88bb02d6 0x1ae035812504f2)) (q (w 0x1ac13cc4c509d9 0x45c565406b825a 0x202c40b8769125e 0x26f430543618caa) (w 0x1e0429b8d45061a 0x4b432a881706c2 0x9e4092806b12f6 0x4f2035c8f7025a)))) (q (q (q (w 0x9e60888125830e 0x4f21b0c3671519 0x2060ce8081022a 0x351418689bd1205) (w 0x195440b87810a6e 0x205c38e808088bf 0x2e0c43340818caa 0x124e32a88170e3a)) (q (w 0x39a28dcc351015 0x168416145278156 0x4bc0dd45a18d32 0x1ac015870b0f9e) (w 0x205c38e82788057 0x17740ddc0650caa 0x2f241a2888910b6 0x4b401584c90a6e))) (q (q (w 0x17466538be084f3 0x222442d80990375 0x4b426482790da2 0x1b4417685f48377) (w 0x192c0dd8d891792 0x4b401584c90a6e 0x177460489f08377 0x54a13cc88910b6)) (q (w 0xd1434d85fb0bfa 0x6ec06182790da2 0x4b401584c90a6e 0xf6c106415380d6) (w 0x17ec2fe800f0822 0x18a433780f10202 0xd146a68bc90d36 0xac0a988b10da2)))))) (q (q (q (q (q (w 0x4b429b806b0b36 0x54e3c4806a8057 0x67404c881b08bd 0xbb44e7885710de) (w 0xe140a984c90c96 0x21fa0ddc12d0056 0x219c032845f0102 0xbb44e780990376)) (q (w 0xe140a984c90c96 0x1744186812d0056 0x132429b864b05da 0x4b4015838502a6) (w 0x132404c84928103 0x4b401580810186 0x54c096402b9196 0x250c131821a8103))) (q (q (w 0x54e571822d16ca 0x20429b816b1175 0x21b20b5c12d0056 0x67443f41bb8ee2) (w 0xd9c1b08779071a 0xd4418681bb1206 0x54c00741bb8bca 0x54e317829f053a)) (q (w 0x14dc3c281bb0b41 0x4b419e816b0992 0x2040e8870d02a6 0xac2f28a4b14b2) (w 0x21fa096c06b0b36 0x240c1b087130fda 0x30c2f28521022e 0x292c19e812d01fe)))) (q (q (q (w 0x17942cd870d14b2 0x5ac035802b0102 0x338464b402b84e6 0x1ae2aa8117149e) (w 0x1722040c80f0c9d 0x28fc246412d8bc2 0x5ae06d813882a7 0x321a0ddc1df1dd9)) (q (w 0x53417c42738bee 0x9e620e85f8829b 0x35c0dd8b9b0599 0x1722176c293018e) (w 0x2e9217cc5cb151e 0x2e2219ec71b13ee 0x2ec21b0c0e119ce 0x19bc34b43db8d86))) (q (q (w 0x124e00388e488bf 0x22d2290c31d1035 0xfca2d0c8b30056 0x1c743ce813d18a2) (w 0x1baa2e8c817102a 0x41e2048107021a 0x174e472802b11b1 0x174e2e984b111b1)) (q (w 0x222a2fac19b1221 0x3a5a305c83d00c6 0x191c700462d80be 0x199622484108c6f) (w 0x36409f80170921 0x1f4c4cd87db0e3a 0x1b662f885aa8d43 0x3602378c32b0de1))))) (q (q (q (q (w 0x359239ec60f07b2 0x4c09c476b8656 0x1ca4496476f827a 0x3a401a803918de) (w 0x2b43b7813d1cfa 0x279c02e87130fa2 0x1d2a01ac1170aae 0x3c9a02eccc517de)) (q (w 0x4b2056c6470ae6 0x482096c6410b36 0x2dcc5ac41218652 0x142c204472983b2) (w 0x19446678be88ee3 0xe452b4777971a 0xb3c3b7813d0532 0x2eac38e87770596))) (q (q (w 0x1e1632888170ed2 0xf23c4cc350ef1 0x17842d347cf863a 0x6dc572839c8fbf) (w 0x11dc2af890c8fc3 0x1fbe0128a5e8abf 0x70430f82730b55 0x9ce18f82ad0552)) (q (w 0x27b449789631c3d 0x34c3f687150e26 0x1c01588d48fdb 0x206e18f8df4901f) (w 0x1d2a411c5791775 0x1a921e6c3cd0f22 0x1ce241ec65f12f2 0x108429247398836)))) (q (q (q (w 0x18de2b986368a4b 0x344a42bc3b70c05 0x33c78f45458a8a 0x7ac1e385be90db) (w 0x222623a848c90df 0x1764329488b819e 0x160c0bb85c09137 0x24b6590848c914b)) (q (w 0x308a4a0c55b0b05 0x4ac257494386e2 0x266c49e8b04929f 0x3b2a4b1c651101a) (w 0x2a8c6644975937e 0x24b650b892c92f3 0x25ee2918b2116d1 0x1a0a4c3cd29102d))) (q (q (w 0x26f62fb8d491b4e 0x4b24dfc50f0d09 0x364374412d8c0a 0x9a430c49f58192) (w 0x3a6a4fec5cf0b92 0x15041d14a0580ca 0x155c2c14541873a 0x28e630e84a0942f)) (q (w 0x241a4f4c67313d1 0x39fc0744a3f8a5e 0x25e44954a4f9752 0x6b41ab497988e2) (w 0x27b449e84ea835b 0xd86195836086af 0x16002873b05d5 0x13ae31a868b057d)))))))) (q (q (q (q (q (q (q (w 0x1a2e2a983bf1249 0x1cee22e85190b15 0x2afa4f3c9e70e25 0xa4c40e4a5783ca) (w 0x29c458f813c903b 0xc7c4d54a5f822e 0x7941e187209357 0x154c22c847e8e43)) (q (w 0x7ac428813c94cb 0x1be45384a8d80aa 0x229e08888a6951f 0x34c4e6810f1d45) (w 0x2a8e0328c369527 0x2ab602a803f0279 0x280a560c0650ba1 0x552565c23b046a))) (q (q (w 0x6ea0aac16f09f6 0x31c06b84fb862e 0xb344e68a710242 0x2bd614987690df2) (w 0xc42582c43d1d0d 0xa4c40d40d181a2 0x454028827c963b 0x1d3c38386e90eaa)) (q (w 0x1461c8838d04a2 0x118a08ac5dd1da5 0x9f62c58587086e 0x5ba231c51d1c5d) (w 0x118a17ec16905fa 0x24f413944638346 0x205c40683a50df2 0x43288a090baa)))) (q (q (q (w 0x1d562cd87de8e0f 0x1f4a3efc3451ab5 0x2aba58fc7db1e3a 0x2c96149819d01a6) (w 0x1d344ea8c291841 0x162c5da845d08b2 0x1dfc3ed8bef198a 0x1c5438d871d127a)) (q (w 0x38f42fc4b278a2a 0x11643d186610d02 0x24f43f9851508ba 0x3314702838e8fe7) (w 0x1fcc2c587db0f02 0x145449e8bef1852 0x162c5da8ace8fe7 0x1ba437587f30fa6))) (q (q (w 0x2ee45f88bcf021a 0x14540d58b271882 0x1fce3eb858a821b 0x1d3a567c515123e) (w 0x128a593c6ed188a 0x45c4978eab1632 0x196c26182e69633 0x2cc60c88a489657)) (q (w 0x16942d3842b0fdd 0x2dc1cd47ef83a6 0x14540be40b78d6e 0xa640dd417d88e2) (w 0x6c4545872e8d6f 0xdc41bb832e8e5f 0x27c43448958865f 0x25660cb858a8d13))))) (q (q (q (q (w 0x7a060c2a10181 0x154371401f8aba 0x197c5124a8b80b6 0xf1c1e0833a966b) (w 0xcbe1b3832e967f 0xeba5a1cc950d0d 0x334428d43af8f0e 0x146e1bc810f0ca2)) (q (w 0x3c8a387c70f18e9 0x6c54e47878c3a 0x1fc632387f0968b 0x2bbe362864715dd) (w 0x18f25a4c6c50fe1 0x15cc1ed463d817a 0xb4621582d087b7 0x1ed228dc55d0a35))) (q (q (w 0x10fc1f647b5874e 0x156422c8582887f 0x166c2f28e74969b 0x2d762a889d496a7) (w 0xe3a05dc0bb001d 0x19cc62d438f8466 0x2dae119878496d3 0x1ae46c9826d1499)) (q (w 0x116463d4b798cda 0x2dfe54587a296f7 0x12ae25384ab0d7d 0x29625c0c26d0c31) (w 0xeea52cc59b0bca 0x2172014c029085a 0x227e44f887501ea 0xabc06b801513c1)))) (q (q (q (w 0x182e305813a855f 0x2e2643080d310f1 0x34ea5cbc02b1201 0x2e7e03285dd1836) (w 0x1042554c4811551 0x21824f4c60f13d2 0x1c025d2c85f000e 0x168a380c3f901c2)) (q (w 0xfe443a4bad944e 0xd825e0c8c3119e 0x240443f88e508e2 0x26447f436191b2) (w 0x236c00388e68133 0x2eb469787549793 0x2f2e2f0859b144e 0x10b6218842d1959))) (q (q (w 0x652218ca41160d 0x26220cac4730a1e 0x1a94129844309ce 0x205c3c0838b0d4e) (w 0x321c210880b12b6 0x24f418f8ab30cbe 0x10644ea46a5901a 0xe441c6868704a2)) (q (w 0x2d2a353ccc517de 0x205c3b4803b0072 0x7b24c4c80b125e 0x19aa1e7c3cf09c2) (w 0x10c52744e18c4a 0x3af44a282cf0ede 0x205c38e8769022e 0x16242858e488cd7)))))) (q (q (q (q (q (w 0xb324a2ce470b0e 0x2de20f6c2cb03da 0x1a0a520c53d0d86 0x8d6191838b046a) (w 0x1ce455284191b91 0x20543ce880d127a 0x1794525438b8c9a 0x185636586148e73)) (q (w 0x225a080c1010e51 0xcac38047298a7a 0xf3e02183ce8e03 0x29922a2c66d0a89) (w 0x176c5514897877e 0x69e13d81a69497 0x1dda13dc4171ca5 0x176c390441786c6))) (q (q (w 0x182e097860a8e43 0xbda3bbc1131519 0x1c40074a4f80fa 0x34169815c94cb) (w 0x266c35e415d94ca 0x13c4338e190e2a 0x57406180ef05ee 0x134c238800714ca)) (q (w 0x3bc03b82f681df 0x4ec2dd8cf080ef 0x123420d88170e3a 0x11c4328880d1336) (w 0x5e417540ef9412 0x24bc08e86e71752 0x20344058769015e 0xa4c3288d9f102e)))) (q (q (q (w 0x30c3c1847110b2 0x2be1f184d300ee 0x5760038b5510d5 0x246c001843d1539) (w 0x202c4978cf101de 0x3be08880038ca2 0x143c247841b07c6 0x1234269865102ba)) (q (w 0x16aa17bc4711336 0x33540e0867f137a 0x215442c81b713c2 0x19440ae8a2905ee) (w 0x123c24683a50a0e 0x134c00085d5000e 0x24f44cd89ed015e 0x3502057c47100ee))) (q (q (w 0x10c01d82cf02ee 0x1e3c057415d9c86 0x1de63e807709a6 0x1da406c80c902b9) (w 0x366440b8b55087a 0x1ec08b865119e2 0xf8c26988670002 0x219a03bc07700f7)) (q (w 0x2bac1ab40af89a6 0x24f41d284890756 0x92c17e415d863e 0x38466a424b9a92) (w 0x16ee003890085ef 0x106c28780ef10b5 0x11c4504848d0e0e 0x3be328880d1336))))) (q (q (q (q (w 0x3bc06d891910b5 0x194440b876907c6 0x3be03b84d30b76 0x10f428f87ab04d5) (w 0x30c06c80c90e4a 0x1da400085d508e2 0x203449e899b102e 0x202c497891b19e2)) (q (w 0xa064c1d10ca2 0x282424684ef0836 0x246c45d88a90192 0x20344cd83e308e2) (w 0x16ec328880b125e 0x444077807700f6 0xef46774003815e 0x122c5a2848c80ef))) (q (q (w 0x3b346368c2e80f7 0x11c4202850f1e66 0x1944406893d1336 0x32659e8c9c815f) (w 0x3be0c883230f09 0x1ea135ca6d1019 0x1d04386407b9dfa 0x1c0440688a91336)) (q (w 0x13b432580990ca2 0x32d41af44058a46 0xa4414988a903a2 0x7c4528864b0132) (w 0x1dc2e781dd03e6 0x101440b887f0ed2 0x166c32289010ca2 0x192c003809909da)))) (q (q (q (w 0xc00085d508e2 0x1c340e88ce280ef 0x1dc41c435f8b36 0x101628a8a2480ef) (w 0x1a121acc22706b1 0xcfa273c66109ce 0x19fe09f813d0226 0x153c20486bd9516)) (q (w 0x117477b454f8ab2 0x1bac19f8bb68e0f 0x15633f805b00aa 0x22f445980771169) (w 0x19fe5f58206867f 0x31742c18b0b14e9 0xcac4b0472596b6 0x178c1da85a68e83))) (q (q (w 0xbc417782ca876b 0x166c2f189a485df 0x3e417942f18c92 0xd9c6158f228bc7) (w 0x95404d419d833a 0x39fc166849f087a 0xa4c499892f1992 0x2c1424f409b822e)) (q (w 0x2cba3c1c1171992 0x36409d47858b62 0xac46b405980b2 0x1e2456647ab800e) (w 0x216621e8f2e8f13 0x22f621c843718b9 0x1dbc09c82eb01d1 0x202c38e892f1312))))))) (q (q (q (q (q (q (w 0x64c3288d41102e 0x246628a851d0aae 0x258612a82590b7d 0xa4c1658b770551) (w 0x269619d83f09313 0x24c24dec6111301 0x205c40587690fce 0x378c4e382189263)) (q (w 0x35aa504c2d303a2 0x1ed40024a5186ca 0x2ea467885b1079e 0x4238811d1c4a) (w 0x3262ab80c8800b 0x47608b81e5132d 0x102c2d8c0090f6d 0x265e2cd89fd03ee))) (q (q (w 0xbf2532c3df03ed 0x32b42d28029039a 0x13d253ac59b0496 0xb841c2863f130a) (w 0x29c406e89cc89eb 0x18c60888630930b 0x123423984750675 0xde44a64a8d8922)) (q (w 0x2a8e0878bf6929b 0x2f42575c1d11d15 0x2f1c4d44b0586f2 0x1944894b2f92fa) (w 0x4e43e1813e9227 0x2a2c4a583f28f87 0x18343fc87fb0e8e 0x1d1e0d58bd68c1b)))) (q (q (q (w 0x1fe6189829918a9 0xdb40cc855d150d 0x18943f58bc28ff7 0x122a3f5c7210c46) (w 0x18f24a5c51508e2 0x32bc34040bf817e 0x153423b89a28c7b 0x10242fc8ecc9347)) (q (w 0x171c35f4b3d8fee 0x1af43d145c7895e 0x162235ecbb90812 0x3c2c3404b4588b2) (w 0x2e342fc824f04a6 0x305466289d506d2 0x1af21b4c74d0fea 0x1fd65da870716f6))) (q (q (w 0xda25a5c6a70b15 0x203449e88170f02 0xda632a880b0fce 0x2e3412782530b7d) (w 0x195440587e712c2 0x2d463b78b508b7f 0x14642c184190d01 0x4442278b5096ef)) (q (w 0x2d462ab81931252 0x4523fac1930fe9 0x1d4459e411584de 0xb3462885bc9753) (w 0x16f6312846f0c42 0x3ba529ca530ca9 0x7e2077cd45021e 0x16c1fa41f9808e))))) (q (q (q (q (w 0x2ee60898bf2976f 0x186030818f17ed 0x219a5b4c40f16d1 0x36125e9c87f01aa) (w 0x248435183270872 0x202c37c895b19aa 0x11cc3288415102e 0x38455584910c3a)) (q (w 0x145c4d3858313ee 0x29c213808c81c3 0x2361138283013e 0x391c2c482331e19) (w 0x7c5ee8a0b06e6 0x1e044ad89a7159a 0x2e3440b880b102a 0x19fa00fc36d0332))) (q (q (w 0xa0e0ef87690e8a 0x22a2193c8111151 0x1e0407744279bc6 0x1d7a077c651102e) (w 0x1944512880d0c3a 0x268221cc52301aa 0x42463b467f821e 0xd04144839e8d47)) (q (w 0x191433986b88513 0x138627087948ebf 0x20465b68d730589 0x237205bce63016d) (w 0x47c07349218a2e 0x2abc62a80190232 0x26861b282931356 0x1ada415c3751055)))) (q (q (q (w 0x12fc47246b78536 0x2aae2db8edc9357 0x349a557c57716d1 0x1232566c7571266) (w 0x14bc4814b698a2a 0x2f7606d8df897ab 0x349a5f0c52f11a5 0x351c3a04be9987e)) (q (w 0x237a5f5c29301a6 0x18944d64bf18a5e 0x36c0b58afd0e2a 0x1c0be8900935b) (w 0x134447784cb11b2 0x26ac3dd88cb10ce 0x11cc5854afd9196 0x23fc455889497e7))) (q (q (w 0x261c32848ab91ee 0x2ff60e08e8497f7 0x23625ffcbfb1205 0x303e0158c09800e) (w 0x306657e8bff11fd 0x306e336857315dd 0x26dc4be842f0821 0x64c44e830d0fe2)) (q (w 0x191c5578c1b11de 0x23940878385180a 0x12cc46c489d981e 0x227460ec0db136f) (w 0x1b6244ecc0f11ca 0x17dc4cd8491074a 0x27844b1880d0382 0x1b6648085150ca2)))))) (q (q (q (q (q (w 0x36c36c84b911dd 0x307e44e84b311b2 0xe00184c511b1 0xc5c66a4c2191de) (w 0x11dc5bb8b509847 0x24f438e849f0c3a 0x269c405892f101a 0x45c3288817102a)) (q (w 0xc5c3318a2496a3 0x30842ab8b509857 0x22744808c1f11ca 0x232c47b88ab1832) (w 0x1bf244ecafd11fe 0x31c06b8e510aae 0x954405892f0712 0x39fc1498117059a))) (q (q (w 0x22ae32888170ed2 0x236445589d115e9 0x16b4465811713fe 0x22ae32888171202) (w 0x16b416681dd16dd 0xa4c32888170ed2 0x239408788cb07aa 0x309410748ab9156)) (q (w 0x14442e785770822 0x2d041ad81dd179a 0x1c4c2ea893317a2 0x43c0c981391b56) (w 0x30144728c1d07aa 0xe14455801112d6 0x2bf447f82a51196 0x2274322812f0526)))) (q (q (q (w 0x12e400188e48a23 0x23fc28888ef0007 0x892288c8cb15fa 0xb3416582ef04aa) (w 0x23fc2888bfe913b 0x1074635451195fa 0x24f46ce86871157 0x187440680e31996)) (q (w 0x1454202865115d2 0x133446c49d18526 0x144443388cb13a2 0x274657e88ff1202) (w 0x2732286c5110a19 0x78c100874b10da 0xa4c4a982cd04aa 0x130447280010246))) (q (q (w 0xc5c28888671196 0x1da448089d10652 0x236432888170df2 0x80657e88ff0a1a) (w 0xb34678878518ad 0x38c260810511ca 0xf5c36c8149019e 0x232c100889505be)) (q (w 0xcac43f81b10526 0x1444433890113a2 0x202c49788170ed2 0x23fc28688d90ca2) (w 0xcc36e420195fa 0x3c23a841d003a 0x27845b489630922 0x145406180eb01e6))))) (q (q (q (q (w 0x804328880d1336 0xcac43f850d11b2 0x2bf447f890113a2 0x239200ec51110ce) (w 0x219c60780f38982 0x232c57e88ff003a 0x134c477401d8a22 0x232c2888867003a)) (q (w 0x8063b48bbc803b 0x232c57e800311fd 0x23bc06488e48007 0x2bf447f800307af) (w 0x269c48c8dec89a7 0x219c08b8651102a 0x23946078901003a 0x2bf447f800311de))) (q (q (w 0x11f626988d908fa 0xd0c480843910fd 0x3ae21a2c30d068a 0x11cc00b84150226) (w 0x4e42c5813f08ea 0x3543d98cdf1646 0x205c38e819f0a2e 0x20544d3880d1336)) (q (w 0x17c6a044398ca2 0x43c0cb8071112a 0xb144eb8ab880bf 0x33f43ec4071996a) (w 0x1c6c40a86530baa 0x1c21e5c8950796 0xd0c02f83cb05a6 0x17e2608867021e)))) (q (q (q (w 0x13044338439136d 0x23fc477805f10fe 0x2f7c3f8825e80bf 0x30144be866d15de) (w 0x2b3c13e4071870a 0x266c49e89a70a2a 0x1ebc40688151202 0xd14620865100e2)) (q (w 0x64c02f84b311b2 0x1304433851b1206 0xc47788cb08fa 0x744548afd11fe) (w 0x2bf447f889519f6 0xa2c2f88aea80e3 0x17c426807105a6 0x74454800308fa))) (q (q (w 0x219a001cafd1196 0x36bc246401d8982 0x1c60408ed480bf 0x237a040c0db15cd) (w 0x36b212fc8eb00ee 0x1dc43b427d8bee 0x1dc46b434590f2 0x5c40ca43cb91c6)) (q (w 0x3d4c2c38b770e4a 0x256c32f855d16b6 0x8ec40a89a71016 0x1934406893d154a) (w 0x5540b344398a2a 0x8e41564155868e 0x178a1a3c3291daa 0x147443b41d583aa))))))))) (q (q (q (q (q (q (q (q (w 0x63464c447d8a2a 0x1eac47144d399d2 0x144640788e08a1b 0x166c3aa88570b49) (w 0x2aa22f1c1db0bc2 0x89c17f46d98546 0x76417f46dd8c32 0x297430183bb0b4a)) (q (w 0x89c0fa83df0816 0x166c17c85cb0b92 0x1c3467a835e83eb 0x12421efc5e10b36) (w 0x102c30c472594ee 0xbfc01782270776 0x574536402f8b46 0x240476388d882bb))) (q (q (w 0x187c64345a390ce 0x114622884528f57 0x22d2229c56f0ebd 0x15be42d88b30d2a) (w 0x19dc27cc4f91ab9 0x1a5636488ae8cef 0xaa23d7c3230ea1 0x1c43c47ab8f56)) (q (w 0x9c44a247b390ee 0x66460a839104ee 0x12fc46347d98aae 0x233c38588c4901f) (w 0x126c14d8e4290af 0x3c8402c8cc9087a 0x1ec438e892f1632 0x16b4613848f0f72)))) (q (q (q (w 0x26a21ec11708e2 0x1c4c0e1851f0a1e 0x11c4502881d0d12 0x36c08b80071202) (w 0x1c6ec89008137 0x16c62d882f48a1f 0x1f04208800b0db1 0x7dc20587ca8d13)) (q (w 0x1b662cd8b070c32 0xc7c66a89ed1bed 0x1f2e4d387f48f63 0x1c346af80250f8d) (w 0x166c32089fb06be 0x8c4028470d8bc2 0x1062a680408f8f 0x22a407f82d718a5))) (q (q (w 0x24666148eca915f 0x1d541db8d5b1021 0xe424bec59b0b4a 0x1c6c3bc82a70f8e) (w 0x1d8c3b3893313da 0xc7c06b80c70356 0x321c6c186848ef3 0x24f44978a390ea2)) (q (w 0x1c5438982310aa6 0x4f452f8165124a 0xb3472880390086 0x288c1b1835d0ef2) (w 0xa4c0d58117063e 0x22ea0b2c0d7018e 0x25d473f4779910e 0x10d413d47c786ca))))) (q (q (q (q (w 0x155c4ca8549093a 0x1d9c54b89a70be6 0x1de43e383871cfe 0x7ec45d816501b6) (w 0x336a0b2c0d30b5a 0x335213dc11713ce 0x59413d4387863e 0x7444be41659176)) (q (w 0x10d616d85e904f7 0x1fe20bec17d11b1 0x132c0be454986ba 0x5f421a84da82fb) (w 0x2be409784990afa 0x2be448088a90bd2 0x240c2f481651152 0x5f61f1800282cb))) (q (q (w 0x19040b286c9153d 0xf7a0b2c5e91206 0xf7e2f4859b0fde 0x11c428a8b611175) (w 0x268221ace4d0d2a 0x23923bcc31f0332 0x240434a890316ae 0x14a23e3ce4d13d6)) (q (w 0xfec2b08567078a 0xc7c1498d871a2a 0x25dc3db88a90826 0x166c3f783df09ae) (w 0x393424385e90c96 0x238445b886305ca 0x3152172c7c70cf6 0xfee09183c586ca)))) (q (q (q (w 0x22a22b0c4d510a9 0x21823fcce4d158e 0x1fe63fc888789aa 0xfea4bacdc31151) (w 0x30c2968a75030a 0x13441fc856112ea 0xc7c44387f91366 0x121c2f488a90526)) (q (w 0xb9433d87c71c9a 0xfe416d83de87f3 0xfe633d8e4d090e 0xb941fc84d510b5) (w 0x135447042e58f8e 0xb944808007174a 0x2ba2172ce4d090e 0x57628a831f02ba))) (q (q (w 0x39345ab84351205 0x2402172c8e505ca 0x393417283f98926 0x2aa41808cbe85cb) (w 0xa846ae43018aee 0x1e1c24543fb8ce2 0x1d8c3b4899b106e 0x130c4334435954e)) (q (w 0xb3a172c2e50a5b 0xbe22b0c2cb0d6e 0x183c67b46b78c32 0x1f1e1498f188f0f) (w 0x13ee153832909f5 0x28405485ff0479 0x17fe0eb8b168143 0x15741bc818d150d)))))) (q (q (q (q (q (w 0x24043678ad68ff3 0x2392443c8bb05c6 0x107c4cc49758986 0x2d5c726441f952a) (w 0x25d456b86c91206 0xb8e44388bb05c6 0xa8c4f4840d1795 0x184c36c48878452)) (q (w 0x26562f086411366 0x8f2171c2e310cd 0x133c3db423d8482 0x26662f0859b0cf6) (w 0x1ab63088a790d59 0x3212108c2110ea9 0x22a24d0c64105ea 0x135c43349d19a32))) (q (q (w 0x23645be86f493af 0x11f42f946f5912a 0x2f2c37a80a1035e 0x1034171838505ca) (w 0x15f42058a2d085a 0x2862cd85e10b86 0x1b5c24285ff0d59 0x28416e8ad7099e)) (q (w 0x245b28999081a 0x19044eb82f5001a 0xb8c1c2857d05ca 0x17842cd88670cf6) (w 0x14b447285c3196e 0x1f04168869e8143 0x19b436089f905ba 0x133c4d089010012)))) (q (q (q (w 0xb942cd85e109ae 0x1042168c4c30142 0x8b45e3829d0cee 0xb9c6e28a6302b6) (w 0x19b436089f90c22 0x166c2f08cb71366 0x170c17282d110d6 0x56e05082e3070a)) (q (w 0x133c0ad8be11205 0xfe20adc8670a5a 0x286296815b0142 0x6720adc6c116f1) (w 0x197c43c88b5064a 0x166c2d881f4833b 0xb7660488e485a3 0x10c433c822b05f1))) (q (q (w 0x1edc14f840d1aba 0x19044cb859b001e 0x102422c899085c7 0xb965d380550a9e) (w 0x1aa47658277164d 0x1c6c4ad877f1286 0x153e0d583670e26 0x153c5e7810905c9)) (q (w 0x3322172c1ab06ce 0x1da43df82cf1806 0xd9c79188371066 0x20da2a7c0a1022e) (w 0xd9c791854f0402 0x842100c0a1022e 0x265a108c5e10b36 0xac46ae89bd0862))))) (q (q (q (q (w 0x1034242821103ae 0xb6c17a800d05a2 0x153e32085e10b36 0x17ec29c82b70d35) (w 0x19bc20845b194fa 0x83434b86130b87 0x14ac3468a3c841b 0x32b415882b7041a)) (q (w 0x37142d883bb0eaa 0xbd400680090a9e 0xb6c2f086410b36 0x22cc00388b4841b) (w 0x83416e81f4856f 0x22a432082db0cb2 0x28409784db0bc2 0x674100856e841b))) (q (q (w 0x12146ae82b5128e 0x10b4108800d0862 0xb442288605081a 0xf7c32f899703ea) (w 0x164c2c789031202 0x83456b8dd30d9a 0x284097864109b6 0x67651085e11152)) (q (w 0x6740fac4bb11dd 0x22dc25d88b4833b 0x183c2bc8a4c8403 0x676388819c841b) (w 0x2f5215ac59b14c1 0x6742f082d19bae 0xb5c13d42f59152 0x356c162427b9152)))) (q (q (q (w 0x76401682110b4a 0x265c25283dd05c6 0x1c3436786c905c7 0x12fc49c859b0bc2) (w 0x16b417a88e1096a 0x22a40ce82d70c82 0x22a40ce82d71002 0x190417184da833b)) (q (w 0x6742be80a1025e 0x1b3c2f08dd70b36 0xb8e45482d715ae 0x7ec17184b511c9) (w 0x12d417142f587c6 0xb8e17a83e3111e 0x22a44f582d707bd 0xb8c2f489eb04f6))) (q (q (w 0x9ec16888a884f7 0x38d4426427b8bc2 0x22ec01a890085a3 0x136c652815704f6) (w 0x15f4050812f0932 0xb8e45483e3033a 0xd417ac27b1175 0x24040ce80a102ae)) (q (w 0x22a41718659139e 0x284097849909b6 0xd61f1819d0afa 0xb8e4e786591949) (w 0x2840ce81930069 0x2ad463183ee806b 0x1f5438e879900aa 0x1c1c22e83a70fb6))))))) (q (q (q (q (q (q (w 0x181446c82e50806 0x6ac44a8065196e 0x22ec0ce80a10b5a 0x15613d88a905c6) (w 0x197c383898f1e45 0x181448088d905ca 0x6ac4728cb7096a 0x2254050819d05ea)) (q (w 0x104202ac03500aa 0xb8e3608bc71c0e 0x2364171810d1201 0x184458688e5096a) (w 0x22a444a8cb71366 0x240c0508035033a 0x32c438a403580aa 0x9ec01a88ba80ab))) (q (q (w 0x32d473a84da806b 0x272c00742e381fe 0x87c74186d707ba 0x184c30880230b9e) (w 0xb8c27981f104c6 0x284097859b196e 0x9ec1f1819d0afa 0x190445489fb05b6)) (q (w 0x1d32011c0350bd2 0x21fc1888add0082 0x24bc3bf87db1176 0x1a2c389871b0e3a) (w 0x8c3ac8065179e 0x28408b819d04f6 0x4fa01ac8e5112a 0x2f4c28a832500aa)))) (q (q (q (w 0x4bc46c887f1202 0x19413d80230eb2 0xc1202ac19d0142 0x27e451d84110562) (w 0xb942fd89031366 0xe9c2a58755195a 0x145c5ca8913074a 0x15446c887f17a6)) (q (w 0x8c3ac812f0c82 0x166c03284b504f6 0xd465b86050bc2 0x22ec0ce88a90142) (w 0x136a011c89504f6 0x1b5c2cd82b51abe 0x6742be80a1025e 0x27ec16d827b07c6))) (q (q (w 0x8c2f486411152 0x7444be83de806b 0x2be42f488a905b6 0x22a401185e9006a) (w 0x12d4462402395fa 0x12fc46940358996 0x104202ac0351186 0x30cc2c3419d8602)) (q (w 0x13dc5e3841084f7 0x2cac40f896b15de 0x19b436086410bc2 0x2efa158c023054a) (w 0x1d7c3d9835b033e 0x2f1c208853309ee 0xb9c40f896b0a0e 0xac442b85e713f2))))) (q (q (q (q (w 0xd433d8cb70c1e 0xa94008805501b6 0x1b0401180a1025e 0x283c3d942b19206) (w 0x564186831d178e 0x190465f8b7906b6 0x1b0401182930142 0x19b43608964856b)) (q (w 0x145c58f858685c7 0x152c17183530f66 0x8c308860f056a 0x22d465b80a10356) (w 0x4bc01182a50022 0xc340ac42b58142 0xa4c05082e306ca 0x1904360820d0046))) (q (q (w 0x2f1c507887485c7 0xd6c0ac830d063a 0x6ac1718cbf16f2 0xad425f820d1162) (w 0xa4c32082b113d6 0xa940088055006a 0x1b04050812f0046 0x134447041599206)) (q (w 0xa94008867b10ae 0xac6050812f0046 0x56415884bb101d 0x1544bf88b082b3) (w 0x4bc01182a50022 0xa8a15ac4bf0142 0x8ac37b42e38016 0x32dc36c8995044e)))) (q (q (q (w 0xa94320859b0bc2 0xd415a89eb0046 0x28409782a50022 0x231c0ac869d0046) (w 0x2bc201ac4bb097e 0xfdc3aa81c1159a 0x4402a864113fa 0x179c2cd81590d3a)) (q (w 0x4bc33d803510ae 0xad601182a50142 0x123c289861d1339 0x266c41b88130922) (w 0xe9469387630ed2 0x287411b81c10eaa 0xad42198acd1256 0x36c1498cb70c0a))) (q (q (w 0xac4008815900aa 0xa94050812f006a 0xc7459240358046 0x166c4128cac80ab) (w 0x1ce453241598bc2 0x2eb2158c59b0012 0x4447242b59562 0x2840978023054a)) (q (w 0x17f45718aba8023 0x28340ac87c1094e 0x12d401a83e3081a 0x18ec2f0859b0022) (w 0xa94151800b017a 0xf4459400b8046 0x13c0c2862701b6 0xc341aa821f02d2)))))) (q (q (q (q (q (w 0x19643678a5915c6 0x1a640e089031afa 0x10b44b386930dba 0x2c20885fb0422) (w 0x18d405e82a30172 0x12d40508023054a 0x32dc2f0859b0022 0x287479188b28017)) (q (w 0x1c5438989ed12b6 0x2ca445940b98526 0xc3c5568efa82d3 0x29241c68a2f0466) (w 0x3c8c41b87810ed2 0x64c0b4829306ce 0x12946ae865d0172 0x27f40fd89eb049a))) (q (q (w 0x1b740e089030c32 0x10442fd821112ce 0x19042d6800b1552 0x12d401182a50142) (w 0xd42cd8cb70c0a 0x21fa005c0110bc2 0x240c45d836700aa 0x166c4f58a590b9a)) (q (w 0x2840058a850bc2 0x1a3c36e40b98046 0x19041738b2b13f2 0x8c15280a1025e) (w 0x357210fc5e10b36 0x17ec34687c105c6 0x27f411384a505fe 0x8c15286410c32)))) (q (q (q (w 0x4425a803507c6 0x2cba171c5e10b36 0xb8c3368aef12d6 0x2c54280b9043e) (w 0x32dc00884b50976 0x27ac4bf88b68017 0x12d400588d50142 0x2e01180110976)) (q (w 0x10a411389670d6d 0x1a242fd8cad05fe 0x8c15286410016 0x4425a803507c6) (w 0x1862005c5e10b36 0xbfc17c85fb033a 0x166c01182a50c82 0x2e611582290bc2))) (q (q (w 0x2a141b3805510f5 0x129c65b8505116e 0xc2448189fd0c32 0x28432084810602) (w 0x17842cd84bb0046 0x2e44f586710456 0xfea02ac0110016 0x8440e9800f0906)) (q (w 0x2e45a980550822 0x123a005c0110016 0x22dc06d8aa71b2e 0x1964110405591aa) (w 0x2704186826f0d2e 0x19c414981ab146a 0x5642fe8269045a 0xe9402a80250816))))) (q (q (q (q (w 0x120c00781d30eaa 0x2aec0ee846f16a6 0x17244ca89eb1206 0x28409784bb0ec2) (w 0xf8c2f0859b0c82 0xa9400884b5006a 0x5a400589b30046 0x74c3aa83a500aa)) (q (w 0x11bc5a98483001e 0x27ac4818abb03ba 0x12ec3b085c9132a 0x166c32080a1025e) (w 0x12d401a83e30bc2 0x26cc01182a50022 0x10d446c40558016 0xe9402a85071176))) (q (q (w 0x120c00781d30eaa 0x2aec0ee89b31206 0x26545a989eb0c0a 0x4bc25d87610b92) (w 0x17842cd86410142 0xa9425a803507c6 0x156008800b0046 0x2d4c02a83fb129d)) (q (w 0x9a44ca8455045a 0x56455d85c90bfa 0x1784005840b0ec2 0xa9409786410b36) (w 0xd41f180a10046 0x2e00884b50976 0x4ea008c30f1df5 0x207a01ac7670e36)))) (q (q (q (w 0x24d450240559006 0x6ec5cd82cd0173 0x349a0acc2930e96 0x2c6205cc10f0172) (w 0x24ac3ab89330936 0x1e0a0b4c29312f2 0x13bc4f9848d0836 0xa4c59c84710f2a)) (q (w 0x1d5c497893301b6 0x676578875d13ee 0x1da43df82650599 0x15546ea88371066) (w 0x223465b81650c0a 0x1344011829311aa 0x45c00589010996 0x177c4b6421f8142))) (q (q (w 0x22dc3a58a150f42 0x5a418f8329062e 0x340c2cd82cd04aa 0x36c4ff8891184e) (w 0x16b43258117043e 0x179c05082930c82 0xf8c005890109a2 0x2ca448141698046)) (q (w 0x3b1c45a8695043f 0x5a447088d3111e 0x132c26880a10046 0x8ae0058901097e) (w 0x8c268821f11c1 0x12fc26588d30142 0x20b431e8490843f 0xaac3ae86f913ee)))))))) (q (q (q (q (q (q (q (w 0x179c1498ae10382 0x234c2cd80db0a2a 0x238401180a10996 0x2c48084bf09a2) (w 0x1694735821284cb 0x211c0e081b50422 0x1be468481a915e2 0x2c243dc89330e3a)) (q (w 0x99430e867d16d2 0x22d45ee821f0d92 0x145476380db0b36 0xa9447088d310f2) (w 0x13442f380a10526 0x2c48084bf0996 0x6a611581fb0046 0x1d542cd83a50879))) (q (q (w 0x16b406d819d0382 0x179c05080230c82 0x87e0d4822b07c6 0xb343b3871b1b71) (w 0xa4c1fb8abb03ba 0x2840d481170046 0x132c10f84d111aa 0x4e451c8c5e84d3)) (q (w 0x2c6438d882d077a 0x1d7437c81f7125e 0x76c15580090eae 0x1d542fb82470382) (w 0xa943208269195a 0x2c48085e70526 0x45c11581fb0046 0x134446a80a10352)))) (q (q (q (w 0x9a6265821f0b36 0x1da437c84fb0599 0x2a6c0fb42e38526 0xa9432081db0012) (w 0x134446a81fb0bce 0x70417187c50b36 0x87c13480c701ae 0x8ac0d481170996)) (q (w 0x8c050800b1202 0xa8c27c816c83b7 0x7dc339800d017e 0x26cc1d883f70822) (w 0x91c1218903195a 0x20dc0ed8dd50452 0x19040e0866905c6 0x240425f85e7054a))) (q (q (w 0x45c11581fb0016 0x18142cd88770352 0x87c26888d5196e 0x35c06380c30996) (w 0x2fe050802304d2 0x84c6a4823d0145 0x1d9c38d89af108a 0x7dc0ee804b059a)) (q (w 0xff41fb83ff1576 0x2fc3aa82110b4a 0x45c10f88d50b36 0x190411581fb0352) (w 0x2840118293054a 0x2c26584d10bce 0x23540ff819c8097 0x5a457682cd0276))))) (q (q (q (q (w 0x132c26885ad022e 0x1c6c3ab893301a6 0xa4c02587410eba 0x8c1f1800b1202) (w 0x18745b440a38142 0x28c47088d304ca 0x34c3a0875d13ee 0x132c25f89010096)) (q (w 0x284011829309a2 0x2c480404b8016 0x8c58180a08147 0x56205fcad90146) (w 0xdbc1ba84750386 0x64c5df8b3b135a 0x56628a80db021e 0x16920b4c1851a9d))) (q (q (w 0x12c01182a5005e 0x2d1a017c5e10b36 0x43c0c981590752 0x1d6a0acc51501b6) (w 0x240c017865f0bee 0x32dc2f0859b0526 0x145401180a101b6 0x8c0ac8ad8805f)) (q (w 0x22520acc0a10146 0xe620b6c1590d2a 0x2e046be871b02d2 0x1edc155840b0eba) (w 0x2f743f781c1061a 0xbc32f82e115c2 0x36c28a816d1206 0x8c051800b0526)))) (q (q (q (w 0x166c050804b096a 0x28ca017ccb70bc2 0xbc4468a1517d2 0x28c01180a10c82) (w 0x2bf40ac84b5070a 0xbe47281f5017e 0x209c23c81790dcd 0xbb440e81c508b6)) (q (w 0x77c73f892f0e96 0xa4c08b8933059a 0x178c0068886817f 0x364d982b114ca) (w 0x2fe1498121017d 0xef441b812d0d55 0xde42b489710ed2 0xbc05080231a4e))) (q (q (w 0x4b605189030cbe 0x23642cd800d196d 0x12c00582a50c82 0x8c4ff85e10932) (w 0x1a7405081650146 0x52a006c02f025a 0x24ac18f88bb05c2 0x26c19e88950eba)) (q (w 0x131c46c836101b6 0x2c149800d11de 0x28401781170932 0x232c09680230146) (w 0xb6c454400b8096 0x230c00388c4801b 0x9ca011c4c70976 0x28a4480402f874a)))))) (q (q (q (q (q (w 0xd0c454404b800e 0x28616b88a88137 0x3122051c18717d5 0x367c734412d8c3a) (w 0x289466a861d0196 0x1be4149832b1b3a 0x194428e880d102e 0x14740c68b0e8197)) (q (w 0x152c28b8a188297 0x22940ba895282b3 0x11c44cd807a82cb 0x187c3c282cc80f7) (w 0x14678801b00f6 0x1454000894b0a1e 0x20344cd88170ed2 0x16328880b125e))) (q (q (w 0x16e02d80d70275 0x2cda03dc10f00c1 0x27520b6c5150872 0xdec0b888bd032a) (w 0x161c2c18b770476 0x197c5528917144a 0x269c406893d0a2a 0x202c4ad8373102a)) (q (w 0x7a0b8c55d0ca2 0x139c353401f8aba 0x3be1b280ee82f3 0x268a07fc0ff1151) (w 0x154c5a241958a16 0x3d607a88a8833b 0x22a20d4c31f15d1 0x266c3da41db853e)))) (q (q (q (w 0x7de68d841083eb 0xce20fdc18d10ed 0x22a2108c3c30bae 0x8c44da421385aa) (w 0xc6c5658391190e 0x8ae1a688a8843f 0x22a20e5c1cb1151 0xb04454423d857a)) (q (w 0x99615f88a88487 0x22a2134c3351151 0x3ec45442738682 0xa7e16188a881f7) (w 0x22a2151c2c51151 0x3c445440ed81da 0x3e607c88a881e3 0x22a2158c2d31151))) (q (q (w 0x73c45442bd85b2 0xa7614e88a8839f 0x22a20e8c1d11151 0x76445441d783ae) (w 0xafe15282e883b3 0x22a215dc2bb1151 0xa9405e42c186a2 0x8601088a8817b)) (q (w 0x22a2161c34f1151 0x2db445442c594c6 0xb565b988a885a7 0x22a216bcb671151) (w 0x262c45442d99012 0xb8e60088a885b7 0x22a2172cccd1151 0x249c45442e7888a))))) (q (q (q (q (w 0xbd66b488a885d3 0x39c2018c0311151 0x3d3445442f9854a 0xc063e488a885ff) (w 0x22a2072c2a501c9 0xc1c454430588ce 0xc26152878e860f 0x22a2195c5011151)) (q (w 0x323c45443358a12 0xcf64f288a88673 0x22a2147c28f1151 0x108c45443418b2e) (w 0xd363f488a88687 0x22a21a7c98d1151 0x4c44544351939e 0xd4e4e288a88263))) (q (q (w 0x22a21aac9cb1151 0xa9417d437b8b3a 0xc86152832085f7 0x1c2a080c1011151) (w 0xbcc4544391854a 0xbf615282fc85e7 0x22a21d8c7df1151 0x276445443df89d6)) (q (w 0xd7e1af88a887ef 0x22a2125c2a50495 0x313c45442a59412 0xff66df88a887f7) (w 0x22a2144c2891151 0x75445443ff9022 0x100e52788a883ab 0x22a2206c41f1151)))) (q (q (q (w 0x189450e441f9506 0x5e00b8015091e 0x108e46d800b11ad 0x10a6469852f1391) (w 0xed2216c5c30d2d 0x109c4e343b58b36 0xfca21ac3990863 0x1d3a1f9c8bd10b2)) (q (w 0x10e6374836f06ea 0x10f607181c513c1 0x20340718a470559 0x3482222c8170df2) (w 0xd4166445186b6 0x115606b8898806b 0x119e211800711c5 0x30b2242c2d50b4d))) (q (q (w 0xc4c3d7449b8c8e 0x42e062810a8627 0x12964f6893d0f55 0x2f0a253c0031175) (w 0x1da43f382c90c46 0x90a26dc8171016 0x1c3c21c44eb8c5e 0x13be31284750592)) (q (w 0x166226dc1e509b5 0x136c3f3835b115a 0x84c20644db9016 0x13de0c68af689e7) (w 0x54a0aac22902a9 0xb320a9c9ed1336 0x22a27cc1e3023e 0xc7462a44fb804e))))))) (q (q (q (q (w 0x10842fc431d8526 0x14260e8834c8a03 0x14ce16080f504c9 0x36f2277c62109dd) (w 0x2b0a12bc25704b2 0x7c3284259853a 0x15a60ed82648a9f 0x24f411185011de1)) (q (w 0xf8c2534223901a 0x15be01588e48a03 0x2bea2c7c93d1685 0x26c22c9c7c300a6) (w 0x165e4ad892f0aaa 0xa7a01dc03b0dd5 0x15741b9459d83ae 0xd94091831c8b63))) (q (q (w 0x56e31f815a863b 0x170e4ea8daf1e61 0xc7c06d802f1dad 0x8c4538402f927a) (w 0x5760ae8c7c8b9b 0x177e03681290291 0x3b9a1c7c38f1031 0x178642087050886)) (q (w 0x178e5ed824f1e15 0x254a1b4c19906d1 0xda201fca81007e 0x1f2a1b4c5510ab6) (w 0x179e40b88150e3a 0x5e621b831f02f1 0x122f4c0c3053d 0x24bc71c891b0aa6)))) (w 0x20344cd850f1016 0x2c5bb0ca2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,1581128),(2,20106541052833911133917052630288531460),(3,16979255381),(5,2040039),(6,136901614182452),(8,2068966730215651793863039443591174),(11,841892317138354110433968857093),(14,14430052376),(15,1697926886628008001),(16,846777894210412596),(17,1139547610023526472),(20,116561655931021),(21,139102516093015),(22,8560307180278673342613),(23,1032535088611969722600581931033),(24,959372834844647476),(26,1844845557902167146504),(29,1842011281465352196),(30,572010483352567861),(31,170428463489031),(32,1540284404982276118),(37,1531271707766267924),(40,3568500362472524113080327141714204949563457540),(41,10330568516987066195975),(42,9408979015305484943553),(43,89464347903039054343880711),(44,10330559509787341668357),(45,10330505473188882989061),(46,980563370873363775201135149088),(47,6896328775944088573362408406745108),(48,4464580480332810338321),(49,900803498021822473),(53,4685936918815998222361),(56,4686036011203349512252),(59,123703179010133),(61,544992734415626257),(64,13909259409475521249305),(65,1153060607928680605),(70,3914977999496187675971710406951044),(76,136352864993385),(77,106115556941876),(78,222105711403052),(79,7047444454062500708488),(80,136902151184436),(81,562979092425809942),(86,1148557008301646014),(87,4612231004015917965384),(91,42540468506039465927842291342470774968),(92,4685855840826284122137),(93,85222285688964),(94,12013756469),(95,8377397775154481604560202005553177),(96,7748474768760792842387),(100,66526963753045),(101,37783396411919995588902941),(102,77380661434359820211462366),(104,792301271699989258836384063494),(110,2250741493063529701382),(111,1540370717047709781),(112,1062190941566178007024063127581),(114,8264825944947502260245),(115,25388475337673277540712452),(116,25389360799403214108672004),(118,84122639949876),(119,68727597441049),(120,117107988783156),(121,13490135126),(122,86321931657268),(123,14295834648),(124,84122639835188),(125,117108257234996),(126,8301976199304294498320),(127,117108525670452),(128,1044952223887433780),(129,8486204919017993052181),(131,3320765255821773955076),(133,3468379716619109343251),(134,37782510914153566225899545),(138,89467041343860341947531289),(141,106389051217816168939388937),(142,31133049971380634846961684),(144,11363757328498919055401),(146,1261023840260243464),(150,38387453493361539474415648),(152,70125519857961785946873908),(155,1139547610493157502),(165,563016480385064989),(166,126035017979635242799349789),(169,15384998935372755279892),(170,58337054090517623159799948),(172,1004369243867357213),(173,1148557009912316124),(174,70122309768655806451425333),(175,4464580491329805754397),(176,15052980062794308763721),(177,139103322218702),(178,58492319661126355583067184031521480737),(180,153942432620564),(181,10330559516384881221654),(182,4686036011203081019477),(184,572025880273756245),(188,7708107968795214563182757754085408),(190,1646785),(191,6937153604572396813517444396621845),(202,4612122917624860950560),(206,12986944724889437282336),(208,1143980832315859029),(211,2398355975300804952081),(212,4612100396326712680468),(214,11806353092076122742801),(221,2140020493476518051844),(228,141304358510688),(229,95119098552372),(231,92919806599220),(232,11342749748),(234,7121289984299857125428),(235,11611185204),(236,11074052148),(237,12013690932),(243,108202698242201285109817351),(246,93702598165043754723098630),(250,15385021453372368724041),(251,9445872497405925638332),(252,126455515504777),(253,954848889419759649),(256,1121501866774675520),(258,89462466222551896017911816),(262,77380661434359820211380431),(263,1153060608063275196),(264,4686017986907825840153),(265,106115288473652),(271,7708108024104677745792057365340192),(273,13910484410567083122741),(274,37479061866046405432614940),(277,103915459944500),(282,114859759342613973703311405),(286,846777896962129972),(287,1116994422614433833),(289,828760198978109492),(293,623993416772075996859885322293),(299,544996584786927663),(300,631419243840446817494164095028),(301,66526963753025),(302,126455716831366),(303,9371959417022582866041),(304,12986944728737727643665),(306,846777896961998900),(307,15200680120022714261529),(308,106115557187636),(309,13909408032113662918716),(313,106115557072948),(314,9371648620262064889941),(316,200118431686700),(317,38387453493361539474243616),(318,127550664253477),(319,2361444477154332344336),(321,15975348769684663377956),(323,1878069772278399068),(324,77378373754327766762922036),(326,19647295310230786880356356),(327,6789185535630768283700),(330,762589200042650530363560067078),(331,6896229739833882330754129684643844),(334,12550823988),(335,846774597487591476),(337,846777896022474804),(338,1044941227764793396),(343,10330721645971466559493),(344,106115288604724),(345,11806479192865219412000),(346,9335097460670028488910),(347,1139528367697559616),(348,69824827531317),(349,103914923008052),(350,101716168220724),(351,1116998273120534581),(352,139100905775156),(353,9445872477611964604468),(354,139100905914420),(360,109960827248721),(361,1022420481855488052),(362,1022418281489924148),(363,77380587377133458105204788),(364,828755250102034484),(365,1148557007965921332),(366,16980295892),(369,77380587498735596114968628),(370,633883637721715628623592063028),(371,9445872513898734166068),(372,544758000333963606810868891700),(373,188022797295635),(374,983018085083673099553510465557),(375,170428396429334),(376,127008023060646),(377,7121289979352054923316),(378,8117436673482284015668),(379,1387155418501259293),(380,864795044049289269),(381,7084410015748688412725),(382,5111711971772292256281481385705525),(383,9335065917327875973172),(384,77077322904563871630131252),(385,53175366974505505301794327769575997446),(386,77380661434346623454306356),(387,869292595154722868),(388,83568588398613),(392,14906410399174955892765),(393,1842040971433844782),(396,1711436584052023325),(398,391848905266167837),(400,9372085527150213128245),(403,106115557081140),(405,9445881489758484693044),(407,4685756755037345120284),(410,9335065917327406268468),(411,55617081744409742328144007),(412,76472859994754358489284660),(413,27203967239142594794635270),(414,9408978994411810791476),(415,9150598488138068787264),(416,74659729605326637284753460),(417,633902378470167534938625310772),(418,8301998720048258031644),(419,114859316629765052390809620),(420,1585389670891225117),(422,9334881253798960111668),(423,9445854478608161382452),(424,1139527816062410804),(425,9335164991570600730676),(426,1139511871331786804),(427,15385147558008749203492),(428,1135012671898640540),(431,70126220888283629453606964),(432,9298122900028573261874),(436,2535600813381837641180871540703297),(441,210015244501051),(445,9445872497404247613492),(446,140200686117036),(451,1387177409069359124),(452,36573769570975876607320084),(453,38388007003775638369280070),(455,96718530149646271223537696),(456,1139537709519003701),(458,544992185599828041),(469,14020088505352482988085),(471,983023526947101451548082380870),(472,1067465274826399796),(474,127007083233413),(476,99135754459968181027012613),(482,292766964483620886),(485,8486515701484524347494),(486,212949263467218826628199448582),(487,30830486416546752706707495),(489,9408884439714182586569),(491,123159664599125),(493,9408979014756534509774),(495,9482766002593492795444),(496,1076488417469587590),(501,2535556245424471096730552237522982),(505,945885326617274931470811078664),(507,959370087072161844),(508,14362312789),(509,1130504672546816052),(510,950360687451996212),(511,8560248620288304250932),(512,122608030015634),(513,905329639316201524),(514,4612235524108890841148),(515,12839492374438441771036),(516,224306412503116),(518,77380661164109752943386676),(523,544971292194111510),(527,869295895099056180),(529,116556286443604),(531,106115422822452),(532,7896161332784381919316),(534,9445872497405120315580),(536,106114751733812),(538,58337681405931763667304500),(540,283750966988161028),(541,1148538315932745878),(542,544982287713116165),(543,99136012854002302860206148),(544,68629144009654251201440942259461283910),(546,1697903792789823493),(547,77378373745327715944472721),(549,1153061706366836926),(551,1540282755445891091),(552,170437120532505),(553,9445881510652964200638),(554,11363433067675876794373),(557,6287762396230233434063541922578436),(559,1153060607593504956),(561,37783396443450691880722449),(562,3542180230654153293840),(563,9335088446873300566118),(565,1153061709319610556),(566,554659404659050867546205044872),(574,954848891298914397),(575,29319919505397767626555414),(578,8560172056894273388596),(585,16980295765),(589,9408839394920943370390),(590,188022595969049),(594,126035128867268016761905172),(595,589888),(597,9408965508355027689662),(598,170428664692761),(617,309514329740872988338164047894),(621,933484170282471397431785865257),(622,66526292484149),(624,12618969110135473250311),(627,1711436584253612092),(629,1112490274037334068),(630,126457259958377),(631,7261870192367526669654697139552260),(632,4686035992510108016665),(633,77380661164096558334091316),(634,1148554807130529916),(635,1585336894333091869),(636,170427658084359),(637,918828893057712269),(638,16711753812),(639,10921017483819036778504),(640,1646656),(641,4095636594410358423596),(644,9334881256547739181108),(646,1139537163924217958),(647,1531277205459083284),(648,1139533865389334624),(653,69827109330969),(656,38387859353240412939878429),(658,32946770778245046251143196),(659,25388475337674377253666820),(660,27203967239144242988359686),(662,16711868440),(663,1040471),(664,121510330744989),(665,9334881261495541506100),(669,93098061391700600899706884),(672,77378373745327715944538272),(674,1148557006959247517),(676,562985691508899862),(679,69827109331009),(687,12618144960200965808201),(688,11437260573068826427396),(692,846777894948724788),(694,1139534415481462938),(695,139102583955577),(701,123160269340877),(711,126039076866870988002525244),(713,123622995624119417853706265),(715,15237582622516415488022),(716,13208364209916567142441),(718,846774598091571252),(720,9335016377178527531072),(721,9298113859840010362933),(724,9150648020036314529956),(727,436899747228983325),(728,210015244525627),(729,12581143382363686453321),(733,8322211925),(734,7261870235288784176543076104953894),(735,36573843430019113010192416),(736,4464580493531446640672),(737,2535600807638517566212861573054508),(738,292754868647698440),(739,42374213577181429352227435052864430230),(742,1387141674136117293),(744,513186687580872898765867060572174262935560),(745,139103321399380),(751,64986551926765506207555719),(752,7748194938311650459776076462014508),(753,945894393560854487196821233711),(755,1697910391537475609),(756,846774597486805013),(762,36573843096727998553006088),(773,84632186827337429963423764),(774,446471402992809861226161458272917132615698),(778,1148541613930717359),(779,77380661434359820144066734),(781,980554901272057160655507292189),(789,767561209891769560786784108550),(790,1261030437330010129),(792,3468379737510031597588),(795,1148557009174143191),(811,4464580466589988847624),(818,119860794851527),(821,113944468610484080885334041),(831,544992731462836244),(848,13023815693936053395461),(849,6287802010311379885769544899420164),(850,113945944534679554819080245),(855,4464580484184322637832),(861,1153061708313116862),(862,693273625967052098187840192537),(879,213856219611140),(880,216055242866692),(881,218254266122244),(882,33551454981403057256972292),(884,222652312633348),(886,11806488200064071442464),(887,762659317740206191054910816260),(888,4612122915423555657753),(889,2287567419519688425480),(892,3547445),(893,170434436153382),(894,12618969113984703545351),(896,68725181423645),(897,77380661164111953577476256),(898,490934144717930540),(899,12986944723789791436832),(900,1139538264241840329),(907,3449113),(909,3514649),(910,3547417),(911,1396185707030372393),(912,3800421132487279058966),(913,3350811),(914,1481734860644581396),(915,8264843959344669401113),(916,1139534413736378525),(917,3547423),(919,77380661164109754017226905),(920,3252517),(922,960734560171880867621140332548),(923,3186983),(925,12987070831176427577376),(926,9408884439714182652111),(928,11363757328498918924313),(929,3481897),(930,3547433),(931,106390084249001693230407705),(932,37480242601799905253564444),(933,217707194990636),(934,222657145061452),(935,222105241501740),(936,224854020571180),(937,871608923411475771952847912968),(943,9445881510652762874046),(946,170428664815641),(948,3547447),(949,1387177408263856153),(950,1711436584052031547),(951,1261025489527685125),(952,15053106167432971141196),(954,3350845),(955,3800358069446904061959),(956,37782510909645567746605080),(960,3547457),(963,9445881510652964102334),(964,38387896201692564689485856),(965,3318085),(968,3252551),(969,3318087),(970,1396163716596441095),(973,3481929),(974,3514697),(975,27381252195),(977,217709342736460),(978,572023680109568053),(979,1878068121400131634),(980,2662693),(982,16711950360),(984,562985691106189332),(985,1139528367697264668),(986,12544222866021097775177),(989,16711360584),(995,15975173135897138208809),(997,15828567476470477824025),(999,572010483352510493),(1003,2891897),(1004,7140200499893041555766133372977193),(1006,170430141308978),(1008,77379554359468630516023453),(1009,69827377684533),(1010,140202833862860),(1011,3383655),(1013,31435871731112847163596822),(1014,255041944922882352690147565590),(1016,9445881522746920919233),(1017,544988887400448032),(1018,12987768889119206875161),(1020,572024229395660829),(1021,572024229395660865),(1022,463918595878305799),(1023,732948758678933967724783665156),(1025,139103053717710),(1026,4464580473187864035348),(1027,544992733543440404),(1036,4464580475937247166496),(1037,4612230989719984816164),(1039,1148557008704340161),(1040,14647106647829904506884),(1041,140202699579596),(1044,15385147574503101579341),(1045,30829932870091758138105860),(1047,170432825442329),(1048,37783396443433098956726304),(1050,544992735825420358),(1052,17046364245),(1054,4686036011203483729982),(1055,544992736026746950),(1056,490941842641748012),(1064,154484739457046),(1068,1720444885033148487),(1074,933484170281939972124926615577),(1078,1787975784867209222),(1079,13208364209916567166983),(1080,96725429056282854917668884),(1092,1531274456545263635),(1093,1531274456545533971),(1097,126457259827241),(1099,3579060206902842753046),(1101,206716307038249),(1102,767560303418801812444239069206),(1103,7379368705414207340568),(1104,30829932951159301686484998),(1105,124825649627337670324174870),(1107,31133308234815860547723284),(1109,490931946432856068),(1111,9187437921541865840692),(1118,1720444885033164879),(1154,77380587498735597725876384),(1157,9408978994412817457305),(1158,12618036868861838114889),(1159,12618036870511105556559),(1160,4464580457792821952520),(1162,9445881522747122237628),(1164,1000352269387117550816654073881),(1166,6383316631413488566420),(1167,14021056788617746849869),(1168,9298113844446847803421),(1169,4464440851152645595156),(1170,28412966809682178847457288),(1172,1540284404713701401),(1173,1387155418501259289),(1174,37783396443447943907213332),(1175,3383639),(1176,13909313462567795212310),(1177,3383607),(1179,2287634973514098982932),(1181,210015244755041),(1182,3416445),(1183,309514329740872988338164072470),(1184,1585320401323032655),(1186,7139717694815128776633433838682144),(1188,1153060609606656157),(1189,12544348973408069525572),(1190,1720545490481430550),(1192,391847255998701593),(1193,170428463489046),(1194,170430141284405),(1195,1153061709319864540),(1196,1585320401323032593),(1197,3383679),(1198,8486403073003550941265),(1199,702645111263600673),(1200,13208337187766832455727),(1201,4612231013362102345748),(1203,1148557009912430812),(1204,15090976935049859096580),(1205,1148557008704118973),(1207,1387155418836803613),(1209,74357498236005664011919492),(1210,16711360598),(1211,65977140707352),(1212,3210116313280722411545),(1213,37783396443444093938540564),(1215,46733606690841),(1216,140204578291884),(1217,1148557009912299708),(1218,11363433065476518027270),(1219,207266465095705),(1220,6288309625574591352972000750649364),(1223,3137889),(1224,38387453493361538668937248),(1225,84119082680392),(1229,3416405),(1231,13209264929842041069615),(1234,54500457420635230185836317093035835398),(1235,3514721),(1236,8265145769249046364316),(1237,16711753814),(1243,14430052436),(1244,1720444884831944769),(1245,7379400274594278998037),(1246,1148555909729673388),(1247,14020088513048997437500),(1249,689132662241525788),(1251,106115355779241),(1254,169328347742228),(1256,9187325323304106098740),(1257,84122639433780),(1258,3320765255823988736044),(1261,10330361346456203501573),(1262,3088693),(1263,2531449),(1264,66524010545172),(1265,170428664815654),(1271,463918595274252313),(1272,10330568534579856220180),(1274,1824004580007124998),(1280,3449209),(1281,544971293066657824),(1283,3088725),(1285,1720444883154198590),(1286,9335052421375286984858),(1288,15384967400829514850324),(1289,1148557008301629628),(1290,1153058410314866857),(1291,1585320401323090000),(1293,139101174472756),(1294,11363577184513824161817),(1295,572003885477265433),(1299,119861063303365),(1301,69518990471412669406175314),(1303,1396185707835703334),(1304,9445872513898600054941),(1307,1720444884026376243),(1311,139654620708951),(1312,9408979023552627589277),(1313,10330415394599735599109),(1314,572004984988868633),(1317,10920936402532599889945),(1320,544992736026566716),(1321,572025880273813601),(1322,3320765255821304053764),(1323,1396172512890789910),(1325,3320792278522472734724),(1326,1135034664614461636),(1331,1720444885033271361),(1332,1112492474402766900),(1333,37783433305410893599178784),(1334,15385147558010427047996),(1335,15435374631),(1336,169328817643556),(1337,1144000075715584033),(1341,77379554490089513927573649),(1342,1139538264241840292),(1343,9335160511064274591891),(1344,170428463489062),(1346,139103053660317),(1348,9445872513898264404125),(1349,1787969185918369801),(1350,102762089251001896586608646),(1351,238048294379556),(1352,175928370536496),(1353,29139474292761),(1356,170437121564694),(1358,3320765255824928448516),(1360,16711360608),(1361,544992731664162824),(1363,1396185707835727910),(1364,9335160511064878801074),(1365,846789374361613980964590247961),(1366,10330505465492771381255),(1367,9445881518899636953303),(1368,139104127500494),(1369,1711437685778513980),(1370,1261030437799796743),(1371,29319919505397767626555417),(1374,10330505459994743455761),(1375,170427859386390),(1376,513186687580872898765867060572174866972697),(1378,126457260343401),(1380,12581147876616525348872),(1384,221504823938215409391160097888951171349235512337645574),(1385,3800466176181677662233),(1386,1441249191900184608),(1388,16711868500),(1389,1261090910939324424),(1391,864776896872185889),(1393,1040433780048076967),(1394,106115557081245),(1399,9408979025751449460929),(1401,77379554359465331444269213),(1405,1842001386330562566),(1407,31131979875570177766735876),(1408,4612100396326712680473),(1410,170432825540633),(1413,38387490413869084560539692),(1416,12986944727637813633041),(1417,141303955308668),(1418,6936816843473492692218193844944900),(1419,1044959372122628260),(1421,257506036793998641153001570312),(1422,563016478237302820),(1424,4612231011163079073852),(1428,572010484694687769),(1430,1148557007965921437),(1432,1441221704109391897),(1433,188022998622293),(1434,572025880273715260),(1435,4686036011203080978492),(1437,27808430166941764950343700),(1438,123324453689184882979864620),(1439,31133160651856074234175506),(1440,170427658059801),(1444,1148557007630491841),(1445,517287690242321588260938783469957032673312),(1446,12987079838376689000521),(1447,1245207),(1450,1697904893978943508),(1452,1044959372659425413),(1453,4686036011203080994878),(1454,29319956358351318570876972),(1455,1035937873579024425),(1457,117661166788679),(1461,299601136839301775907113607190),(1464,12101951378660031799304),(1466,77380661420849018577494191),(1467,114860939934234693262360653),(1468,9445881522749001416924),(1469,1585320400450560032),(1471,27203708975718360653381641),(1473,1261055728781828116),(1474,954848893111279751),(1475,139101174472878),(1476,7895909108658213396501),(1477,1720444885033402430),(1478,544971293200875552),(1479,93701196901652660139024406),(1480,109959283810345),(1481,27808430103891370167140360),(1483,117106310848599),(1484,106115355779217),(1486,7121289990348714803263),(1487,4464440867097980248089),(1488,1585320401323122720),(1489,1720545490481430553),(1490,1139528367697231896),(1491,4685909893919564873760),(1492,940872211925049781171937198124),(1493,170428463259667),(1495,12987079838376621940768),(1496,77380661434351023514378446),(1497,12544200348019940556805),(1498,1585320401255964704),(1499,99135754491495030840303621),(1500,1261048029516038151),(1501,1148540514956067020),(1503,3394583749617892139028),(1504,76170148956014583069712434),(1505,13208337187768711561257),(1506,210015244632161),(1507,1148557009912176828),(1508,1139547059529613432),(1511,10330505466592283009046),(1512,170428463464473),(1513,85772108210197),(1514,2080855),(1515,12987070831176964505632),(1516,9408965508355497582782),(1519,1148557009039663292),(1521,3320778767723590647824),(1522,767561210113112478022038241296),(1523,113945944440104512735682601),(1526,1711436584051941421),(1527,1711436584052072507),(1528,139652204519508),(1529,314470321470393026571303075884),(1530,544953148775759880),(1531,4464580457792821968904),(1532,170437120507942),(1533,69827108970521),(1534,169335864860725),(1535,139646097334297),(1539,141295700901952),(1541,990910129817288852),(1542,99135754491495030974652441),(1543,16979533911),(1544,11806488233050628382752),(1545,25389360799404313821626372),(1546,1441220604597854240),(1547,10920940888539839766533),(1549,1148557008301646017),(1553,1387177408666705940),(1556,1819489987478298665),(1557,563016480049291317),(1565,571978045544669192),(1569,4686035998008135876640),(1571,122416283458847224768331844),(1573,12987070831177568526368),(1574,12987070831177568362525),(1576,9076798001593969074199),(1579,136346421878869),(1580,29319919527918515347783700),(1586,12544348966810663755801),(1593,1396172513696170031),(1596,544988887534764064),(1599,2793593),(1600,23690420328),(1601,4464580493531580956704),(1604,12986944728737324933137),(1605,12986944728738130567197),(1608,206716307038281),(1613,9408979023553499766974),(1615,58337681405931764137042065),(1616,135805256892580),(1621,1148557007496159389),(1629,6936816844380297962602180143947780),(1630,9482747976646218530880),(1633,9408965514402811355326),(1634,114859759342597481028755488),(1635,572025880273862718),(1637,544986138151632964),(1641,1126035162276708530),(1642,169328817643540),(1643,544992731664162836),(1645,10330613566177009647636),(1650,76170886942895869164757156),(1653,436899747228958749),(1661,2302073),(1663,1139540463197888669),(1669,2398360480550706520068),(1670,4612231000717047078932),(1671,45943830283361617287807000),(1672,66524815990809),(1678,1153060607928934588),(1680,170428463489049),(1683,170432825565209),(1685,11363757346092111798297),(1691,1387190602873348146),(1692,69827377963105),(1693,206716306792489),(1696,544953148775776264),(1697,1441221704109490201),(1698,175926223011865),(1701,3320765255824458637356),(1705,1441221704109490224),(1708,1396185707835727894),(1709,138554371571901),(1712,436899747228983361),(1720,12986944727638283100177),(1724,1860038328989302806),(1725,6287802012427000061084647896956932),(1733,1842018980395655174),(1734,15385147560759206117436),(1742,15385147558008279416877),(1753,544953148775776276),(1758,544992733677658150),(1763,85771571437601),(1765,9261373532570748764310),(1767,574472488588427835350440443989),(1774,28992020584),(1776,9076798001593970114583),(1780,55616823422429918951276679),(1785,1130524467044843668),(1789,9445881518899099844731),(1790,1837521980522930254),(1799,1540278906014343187),(1800,12618036865012607426579),(1801,31133234447846165530746900),(1802,170428396429350),(1805,4464580494630958309396),(1810,170430141087763),(1816,72240106916522971331068040),(1817,572025880273813598),(1821,9408852905719624155286),(1824,14093884495994609451030),(1829,126452360929359),(1830,16710795288),(1832,30829305680793252013326340),(1840,4464607518978239438870),(1841,140204712665279),(1843,76774611865821897657065497),(1844,762589200042668544762002423814),(1846,98530332314965985013850118),(1849,74357498236005668642668679),(1852,1783478785128718412),(1854,12987070831177568526401),(1855,1396163717401845785),(1856,9076870068535266394151),(1863,1396172513494868009),(1865,36573843403005762589687837),(1866,36573843403005762589663249),(1869,10330559516384411435016),(1878,1540282755446259737),(1879,99139185693982980500168729),(1880,12618969110132251762695),(1885,1697926884815781926),(1890,1842007985816510510),(1891,4612122914324849532953),(1892,38386973868998523199995908),(1896,463922444504735785),(1898,1711437685778645052),(1901,6287802010311490584249486452924437),(1902,12618144956902162350105),(1903,170428463538214),(1904,14093884496543895789647),(1905,3099395315889243996164),(1924,69827109388375),(1933,9076798001593164652694),(1937,1720444884832075841),(1938,6612798422729536300421297610293289),(1942,15237452008780970213426),(1956,10920940892388331790341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2580333 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f45c8867f10cd 0x199425745f3912a 0x18a4319866f084a 0x141c173869b0b2a) (w 0xb240828625091a 0x109650d86d1059e 0x273202bc5dd00ad 0x22722fcc65313ba)) (q (w 0x201440b81870ed2 0x43c32985f919ae 0xac44045ff8526 0x284a309c0d31712) (w 0xde44838615170e 0x43c30989371b66 0x131c2648185036e 0x112c2ca46138962))) (q (q (w 0x2544483835b0aea 0x14dc4738881148a 0x184c26384b10da2 0x15ba225c4b10ade) (w 0x28fc47345378962 0x12c42258cab0a6e 0x12c4430444b898e 0x112c26388690056)) (q (w 0xb7c44a444b8992 0x112c25e82dc85bf 0x13d45f8456f90ce 0x239400389ef112a) (w 0x112c0be867b0046 0x8e2258bc90ade 0x2204427853d14f5 0x287c0c28187031e)))) (q (q (q (w 0x236c2bac7f1120e 0x1b4401185710976 0x238a011c56f0896 0x184e003800b0976) (w 0x184c5e485710ae9 0x112c36880230846 0x112c46c40238ade 0x21fc0f880828847)) (q (w 0xf642cd81870b9e 0x240c2768a1f0c92 0x17542ee88950fe2 0x124c2b7817d0da2) (w 0x36c2ff80230846 0x15bc1c2867b0846 0x3f42ca40238046 0x287c29e81b7031e))) (q (q (w 0x15c43f888d11cce 0x15bc01188c30926 0x8e0be86d10896 0x20e2b680bd1551) (w 0x33fc0e08a9310fd 0x20c20885fb14fa 0x5f4276859b0c92 0x12f443385d50046)) (q (w 0x23fc041c53705ba 0x291446f40fd8976 0x1ca40038ba50f66 0x13d417088e5098e) (w 0x19ec00584d5158a 0x20c47f80fd02fa 0x131c29b88fe8107 0x236c50f890681fb))))) (q (q (q (q (w 0xd2c2fd842c85bb 0xb740c3888119fe 0x8c36881631836 0x21a20b1c4bb01fa) (w 0x21520b1c1630976 0x61e186834b05ee 0x217c0c386d11a39 0x3f432988170df2)) (q (w 0x14ac22f42dd8106 0x61c16e83d98822 0x1be401186d110be 0x20c07e8653102e) (w 0x8c36883d8830f 0x1be40c3892b061a 0x58c0418653102e 0x24ac18686d11a3a))) (q (q (w 0x194c40b86f9030e 0x58c2e981630106 0x8e07e88d90926 0x12f424984c911b1) (w 0x3ec21440238046 0xbfc19c839d0586 0x12f40de84930426 0x20e0118a1b0da2)) (q (w 0x28fa07ec5d50261 0x284c472802b098e 0x12c446c80231436 0x73c151413191b2) (w 0x2a8c43341638562 0x18441d406380c6 0x16441bd4061821e 0x61e01186d1066a)))) (q (q (q (w 0x2f4a0dec4bb11fd 0xb0e04181310a7a 0xb0c54681e300ad 0x205c3a284330a0e) (w 0x4c4329880d1336 0x6f40c388950bba 0x2a340f1842480af 0x16342c885070046)) (q (w 0x20344cd88170ed2 0x22542ee81310ca6 0xd6c5e981bd030e 0x10cc2c8826f073e) (w 0x286c04181310a7a 0x15e02b86d10046 0x14f443a89bb0be5 0x4c4041817d00ae))) (q (q (w 0x14ac20881bd030e 0x6fc03140578a72 0x19bc50d81f680c7 0x1b44011805705ce) (w 0x5f40c2806283ef 0x6f40c388950106 0x292c0b7810280c7 0x1124433808b0b92)) (q (w 0x18c2ca8469089a 0x70412381d90b3e 0x1a6c04180c305c6 0xb9c3148a1b041e) (w 0x1d14368802300ae 0x17740988653102e 0x102c0de8187112a 0x182a081c1f70ae2)))))) (q (q (q (q (q (w 0x11a422488671bc2 0x5f404180630b2a 0x15c17386330c52 0x205c38e86d10046) (w 0x61c44a85dd0ca6 0x40c0fb8571037a 0x4c2011c385094e 0xc0a011c0230926)) (q (w 0x62c18e40578526 0x185c17c869680c7 0xdbc4aa40838cda 0x24040d582b28207) (w 0x4c645d886711de 0x61e3d18465075d 0x22f430385650881 0x26fa0fbc95b125e))) (q (q (w 0x2dec5ae420f8cc2 0x4c01d4247928a 0x258a009c3f507da 0x2b8c152403b8a2a) (w 0x1b7a152c5e5084e 0x7b2089c1090226 0x44c55f8e9b0072 0xe629d872d0e6e)) (q (w 0x26a20f6c1dd1681 0x220a159caef1216 0x21fa161c47d1242 0xb8e46c82dd8a2e) (w 0xb9e46f800711d5 0xe217cc5a31175 0x205c3b4871d0df2 0xa1c40640398ca2)))) (q (q (q (w 0xa1e66586510c3a 0x205c40686f9005d 0xe61498038805f 0x225217fc6251675) (w 0x4b462c41d183a2 0x9ae1358650825b 0x24f440b87811695 0xc0e40a89a7101a)) (q (w 0x225219ac4b711c9 0x12f447742218442 0x26c151433991ca 0xe7650d826486f7) (w 0x2f7a1d7c8291751 0xf6650d82db085e 0x22121f6c63904c9 0x2cd4468885308c6))) (q (q (w 0x1cc186809b08fa 0x9fa1fac2130042 0x22141938319049a 0x14545f6830704ca) (w 0xe1400788df03b6 0x1fc04b893b0426 0x202c4ad880d127a 0x12dc1fa81450c9e)) (q (w 0x152c3178f1a80ff 0x11844428583060e 0x2344429851508c6 0x1b40248a5311be) (w 0x269c25b814100fe 0x8f203fc64f102a 0xa4430f8685061a 0x94410482c90382))))) (q (q (q (q (w 0x25e0278213049e 0x21fc18c846304fd 0x1da404b8bed070a 0x232c49e88170e8a) (w 0xb0a04bc64f101a 0x25e33d8097096e 0xa8c0a0c1d706f9 0x25c07a809b0732)) (q (w 0x2254109807f028e 0xce447284c104de 0x3b40ed824280ff 0x236204bc1c10426) (w 0x8e421b84190b86 0x1a1c64185c10cc6 0x12dc23e8dc70d0a 0x84039830d0136))) (q (q (w 0x193c406893d0426 0x1cc04b800e80e7 0x205c3a2820b03be 0x225402786570c9e) (w 0x12bc0a283fc80e7 0x161c4ae854b0c92 0x12403681290b82 0x3d404d82f2812f)) (q (w 0x11f46e38096828b 0x84c03984b700da 0x13fc2608815134e 0x51432788170e8a) (w 0x13c44a86570382 0x1ce19c88e500fe 0xe1403985dd094d 0x9cc0ea4073912a)))) (q (q (q (w 0x25e0c6889e80ff 0x230c2ee8c810691 0x3d407d847d1386 0x116442041478672) (w 0x1234239809703ab 0x203420c823b1336 0x160c2c3864d12c6 0x25e061892d0a96)) (q (w 0x7562c1841903a9 0x51c3eb8b91012d 0x11f40798895025e 0x25e19c80f501f6) (w 0xef41ee8bc31191 0x51e4688647095e 0x51c0ea855b1519 0x188423780330252))) (q (q (w 0x3c11d848d08e6 0x1f9c3eb88e502da 0x123430e86851016 0x1944406893d1336) (w 0x30c5c8833912c6 0x3ec23e80ed01f2 0x25c4e9833901ea 0x2ea04bc0f3112a)) (q (w 0x12dc46c40bb8252 0xe942fb85a8828f 0xbcc186826b0d0e 0x24f428a864b03b2) (w 0x4a40078651101a 0x51c1098149024e 0x6e416887f283ab 0x51c28a81d5030a))))))) (q (q (q (q (q (q (w 0x239403980f3012e 0x3a5442140738672 0x17ec045409790ea 0x160c283869902de) (w 0x269c02484af0a96 0x193409488150292 0x7640eb82d1001e 0xd4c16b83df0c76)) (q (w 0x6c41aa8533069a 0x22e50d821301ea 0x12bc2a582dd0b05 0x4a44d381490092) (w 0x764326800f102a 0xa8c534863b03b6 0x22c50d8213073a 0x2d34429404985a2))) (q (q (w 0x145c2e08a8d0346 0x20544cd89a710fe 0xb4404b864d101a 0x3e4076800f0066) (w 0x1cc480808b0186 0x21fa04bc33911ca 0x25c02481851d26 0x1cc480808b05a2)) (q (w 0x240a024c8e50672 0x1874045c87f0ff2 0xb5c28380c3091a 0x20344cd8a1b120a) (w 0x25e10981b90c9a 0xe1460384f710fd 0x25c3268815134e 0xce403989010092)))) (q (q (q (w 0x3b40ed839c812f 0xb7404b40f38426 0x24404640978672 0x6e4004806d0706) (w 0xe6404f822c8013 0x2e64010807f004e 0xd342ef829d001e 0x6e404b80f50a66)) (q (w 0x286c47282130092 0x86039890101e6 0x13da013c14711c9 0x2e4401040498a2e) (w 0x8644a802702fa 0xb6c33683d90565 0x1cc48084b70042 0xce42be88e50426))) (q (q (w 0xc2c05d81488043 0x271c10a829d0cea 0x58c0e5837d0732 0x3d404d81b1028a) (w 0x38c435f40278426 0xfec2548327072e 0x73c03a816306fa 0x49c094800f00fe)) (q (w 0x1b619586470426 0x1bc03a82d9001d 0x1b6109806d0292 0x134257863b083d) (w 0x1ac41c981cb042e 0xcda026c64706fa 0x10d419382bb072e 0x3c094806f009a))))) (q (q (q (q (w 0xcac03680f901da 0x3f4326404d8426 0xb442c587d51402 0x170415284ec80db) (w 0x1b6168806d04e6 0x1340dc8403030a 0xcf4480802708fa 0xce401088e50062)) (q (w 0x6c417282f4804f 0x1b5416180f50136 0x136283857d0426 0x58c00781291bd1) (w 0x1ce0798a1b0426 0x1d6461851710e9 0x134109850905c5 0x1b2026c64b0062))) (q (q (w 0x6140dc807f8062 0x1fa046c4c1009a 0x2203fc0f51b8e 0x1fc1458399084e) (w 0x3c07a8a1b0426 0x23403980f301f2 0x1b2004c04d0982 0x84c1d181850372)) (q (w 0x2cdc48140318062 0xc3413982a509da 0x1b5402684310062 0x24480864b0afa) (w 0x239401080270806 0x15a2004c8ff0672 0x130c004402181da 0x130c47f400991ca)))) (q (q (q (w 0xc64a585ba804f 0x992026c63504c9 0x2dd41cd406d8426 0x75c039c37d045a) (w 0x1fe14e82130d92 0x23fa046c9d111fd 0x134534808d00fe 0x21fa03fc2f30426)) (q (w 0x24046c8ef0296 0x13ea048c07f0602 0xe640b3891d1732 0x1504358857b0802) (w 0xdf41228154812f 0x12640d880970d7e 0x84c0268a690012 0x76c14e82f30602))) (q (q (w 0x398c64d409780da 0x240404b8090813f 0x2461098a69013e 0x23204bc55711a9) (w 0x1b141cc89010362 0x29a4116807304c6 0x241808213009a 0x24403f806d053a)) (q (w 0xbcc0a082f303ae 0x197c28e808a80db 0x1ce48188ef10fe 0x1b60368bd50011) (w 0x23d203fc52f0011 0x23fa045c0090a5e 0x2426488d900ee 0x126426c809189aa)))))) (q (q (q (q (q (w 0x33aa04fc4870012 0x121c463887500ea 0x155c76840bb88e2 0x26c477847d1456) (w 0x11c42438a1b1202 0x225405d80090016 0x27c048809b0012 0x121c04f834f00da)) (q (w 0x48c49f409f82fa 0x235404b847d0177 0x240404d830d0012 0x26c04640f39436) (w 0x2440368a1b1202 0x133c47f80fd8012 0x84c1d0818501e6 0x27c139837d0122))) (q (q (w 0x147405d412980da 0xc3447888811b8e 0x2450d89010136 0x21ec0c488488177) (w 0x23405d41419b8e 0x240a080f3099e 0x24450d89010136 0x1aec2a582691732)) (q (w 0xdf4193812904c6 0x2360368273013e 0x286c480809b00e5 0x234039c09100da) (w 0x24434e808a811b 0x27e2b3849e8117 0x24404581c911e9 0x1474269408b811a)))) (q (q (q (w 0x3f444085570246 0x26c18680090d92 0x1b40468a1b1202 0x2362036c0730116) (w 0x2a8447f407380ee 0x2364e9806c8117 0x2a8405dc5b30a1d 0x234238806d0186)) (q (w 0x2079c7bb0012 0x16b400488cd09da 0x3f6079808d02fa 0x11c403680c30175) (w 0x2ee07e8009011a 0x3f405d839511e1 0x24048808d01e6 0x2ee63f850e811b))) (q (q (w 0x30c05d8d0d10f5 0x11c42dd806d01ea 0x225205dc00900ee 0x148c2d7406f80de) (w 0x1b407a80bb1102 0xf8c4bb80090b76 0x262079c0bb025e 0x23e407985d506be)) (q (w 0x3e407d80bb011a 0x274c0048c5700da 0x2ee26b809980da 0x13cc4ae8d711095) (w 0x1fc65e88fd0286 0x266c3e9809111da 0x240429180bb0096 0x192c23388d710fa))))) (q (q (q (q (w 0x3ec04680990016 0x126403680c301ea 0x23da004c3850012 0x1b2450a404b8016) (w 0x1c8444a406d8c7e 0x240918a150526 0x1eec025863f0d92 0x1b6036889480ff)) (q (w 0x1fe4ba807f1071 0x2362046c5bb12e9 0x17bc44a407f80fe 0x1fe267807e8123) (w 0x140a04cc21d1129 0x25ea05dcf230886 0x6429340f381aa 0x6640c8886281f7))) (q (q (w 0x257c393886281fb 0x5062f3864c8253 0x155c24e876f1975 0x219a0a1c1930222) (w 0x2c65e41458012 0x52e2868466828f 0x8320aac647155d 0x19b457741638c8a)) (q (w 0x2be05785ba82cf 0x178a0b7c18b0a41 0xc7c252418984a6 0x68e1f585ba8317) (w 0x7da0dcc6450b8d 0x1dc0bf41d58792 0x75e0e2845a82ff 0x225200bc0d9002d)))) (q (q (q (w 0x72c44a41d9850a 0x7de14088948397 0x2252106c28b1129 0x17c444a42138bca) (w 0x8762f58894842b 0x225211dc2e11129 0x1e444a42458562 0x1f603e889480f3)) (q (w 0x22520e7c1cf1129 0x7c444a41ef83de 0x7ce0f9889483e3 0x22520e6c1cd1129) (w 0xaf444a41d383a6 0x360068894849b 0x225210cc2191129 0x86c44a4217842e))) (q (q (w 0x2cc45b58d428437 0x9461b3810f0322 0x94e5c68b6b0719 0xdbc0bd83751289) (w 0x3a3c55f812102e6 0x2e82131c1e50526 0x269c13142818a16 0x205c40a87690df2)) (q (w 0xa6413f42638ca6 0x1da403d84ad1682 0xa161188653102e 0x205a145c1d10b4d) (w 0xb7c39742a5951e 0x2c8428e80e68563 0x175c13140b18162 0x30a4111805c81cf)))))))) (q (q (q (q (q (q (q (w 0xa5406386e90dc6 0x164c0298a430fee 0x1be438e8781063e 0x176406893d102e) (w 0x203449e84e70605 0x20544d3858b086e 0x4d45b88df284c7 0x16c72841358186)) (q (w 0xa5a021c0430786 0x106c1d642958c4a 0x3542fa4297891e 0x27d444486e88567) (w 0xaf628a83aa8577 0xa741658b991739 0x114052429d8522 0x26f435c40458152))) (q (q (w 0x3fc1bd40a58d76 0xe44015814a8587 0xac461414b8932 0xb660718e5085af) (w 0xa8a060c1510181 0x12cc46a4151861a 0x2fe45ec42db81b6 0x16645e186050c46)) (q (w 0xb760f289330fce 0x84c2cd81d316b1 0x256c51b8bd085c3 0xde440b880b0ed2) (w 0x46414642e58c9e 0x3e40e782a285e7 0x88412e8098839f 0xbd6048865a84bb)))) (q (q (q (w 0x522180c1f70459 0xc5c0eb414980f2 0x1be43b489e119aa 0x2062181c651102e) (w 0x27476f417582ea 0x1c12183c2771852 0x18245c5430b8842 0x3844545432b86d6)) (q (w 0x71460b85f8866f 0x79474781210872 0x1be43a287690526 0x46408f8653102e) (w 0x8b40e582208673 0x194a023c1ef008e 0x64c66b42a5854a 0x15dc5588956867b))) (q (q (w 0xd265a481671006 0x17a202ac16300a9 0x7441628a8d060a 0x141c1c2896f10de) (w 0x8c45942c596f2 0xd360df840c860b 0x184411681cd162d 0x1d7c35d86750822)) (q (w 0xa221a7c59b0d72 0x115c09a4289837e 0x1e1c2298410826b 0x165409a86b886a7) (w 0x11947574135830a 0x11bc23b862d092e 0x152c251849f077e 0xd4c2098535026a))))) (q (q (q (q (w 0x4d606186450afa 0x1692023c0470431 0x5221a9c5fd039a 0x3b1420441498186) (w 0x31cc5288bb516f6 0x1c1c40b87690526 0x23dc3298815134e 0x23640cc84ed1196)) (q (w 0x33c244801286ab 0xd561aa88ba8027 0x269c40b876902c9 0x5962e08653102a) (w 0x85a1aac35511dd 0x145c245421783a2 0x46431283330676 0x77416782c91c2a))) (q (q (w 0x3c019806f042e 0x1d340e780210ee6 0x2dec1c7826f061a 0x29441b28707176a) (w 0x1e0412681991522 0x20344cd88170ed2 0x13b432a8815134e 0x1c1c1b488f68043)) (q (w 0x20544d381991cfa 0x84037c5150caa 0xd5446c88cb09da 0x3502010c8ef1176) (w 0x1fd443341cf809e 0x20544d388170e3a 0x9be27680210caa 0x94e1b2810f04a5)))) (q (q (q (w 0x1e04137885d0356 0x13b40108655102e 0x50442d426f91b2 0x13b413788b31162) (w 0x94c43141418042 0x194c40b8781116e 0x50445b80fd09da 0x21c435140218042)) (q (w 0x9be2748f2c8283 0x160a199c4591281 0x9f4248416582ca 0x266c06d80810076) (w 0x15a01dc515101a 0x15e4f1836503d6 0x1b0c52089490fc9 0x191c43f80818cda))) (q (q (w 0x205c37c896f1202 0x1dc4728c9104fb 0x12f419f43558042 0x23dc010864b06aa) (w 0xe1c067805686ab 0x1be425e83cb00af 0x195440b87810ed2 0xd5401084ed063e)) (q (w 0x9f432a43559176 0x192c26f802109da 0x1e0402b427d86aa 0xc7c40b86f90ed2) (w 0x13b413e88f70caa 0xb1202bc8cb1176 0x18dc219860504da 0x343c36183db015a)))))) (q (q (q (q (q (w 0x15cc2be869d10d6 0x64412940ad8c8e 0x9b640b878104a7 0x2b4276827d8caa) (w 0x20344cd880b0fce 0x12f432a88170df2 0x1dc47288f709da 0x8202bc0570042)) (q (w 0x24c20840ad897a 0x11602280a70112 0x15c05680ef10cd 0x22ec010807711ca) (w 0x12f413e885c80af 0x1dc02b88b1118a 0x8646c84ed0042 0x228c2df85670c19))) (q (q (w 0x4440c88ead093a 0x20543ce83c30bae 0x3244405892f1c22 0x24e0ec870280af) (w 0xb7c158834b0362 0x77410c40ad8d8a 0x59c2bc80b681df 0x191c43f82f7061a)) (q (w 0x194c40b86f905be 0x19b4362800909da 0x2b64808021015a 0xf1c08f81eb1261) (w 0x1ed40f484ee816f 0x1ba459e83170e9e 0x33c0718d8b1cd2 0x14541998d9d151a)))) (q (q (q (w 0x24f44cd829311de 0x1be43b4880d016e 0x269c40587e7102e 0x13b40048653102a) (w 0x84056800311ee 0x8f2056c64b09c6 0x24c1d1411f853a 0x91436581b70136)) (q (w 0x7ae01189008127 0xe7c33a81d90601 0x5a413ec4510d72 0x219c49580db061a) (w 0x1be438e87690d96 0x38ea0b4c64d102e 0xb435a812b07c2 0x18d431d81db170a))) (q (q (w 0x191c11e82d30546 0xdf46fd412b8ae6 0x4ac18682730d0a 0x24f442a852303a2) (w 0x24c122864d101a 0x1b2c25e81eb02d2 0x2b4323857309da 0x7a4382412b8042)) (q (w 0x1f9c40b87690b7a 0x24f418c8c651016 0x258c20e80f3065a 0x266c29180d50922) (w 0x212a079c64d101a 0x35466b80f30336 0x24c1a6812b00c2 0x191c0f58169048a))))) (q (q (q (q (w 0x1b2c25e84ed0ae6 0x9f2030c021015a 0x24ac5e0830d036e 0x35636580230526) (w 0x26ec421818f19ad 0x3541228093069a 0x193440b87690df2 0x13b425e806110ba)) (q (w 0x15cc01086cb0c8e 0x18145ec4021815a 0x8601088d880c3 0x13b4049c00111c9) (w 0x25c41a40ad8042 0x234c46185d70786 0x25e01080ad11ae 0x8404b807311c9))) (q (q (w 0x1cd2039c4c10043 0x36c157816b0226 0x1c7414988670356 0x22ec32888170df2) (w 0x22dc3b28862812f 0x194440b8769012e 0x1ce01084b900e6 0x8e41d687a9038d)) (q (w 0x11141568a110a3e 0x203418f8b010316 0x25e06d88170df2 0x16ea039c07311b1) (w 0x2b647788e502ba 0x35603980930baa 0x239204bc0970ca1 0x1cc06a80f380ee)))) (q (q (q (w 0x2a7448f8a1681ab 0xc4287890f0036 0x266c49e892f134e 0x1944406880b102a) (w 0x145423883e3015e 0xadc45a88b71202 0x192c06a88b9067e 0x234a06ac0730042)) (q (w 0x1cc06a88b309ba 0x356129886680e7 0x205c3c082530039 0x24c45d80210c9a) (w 0x24e1368650803b 0x84260812b90ce 0x7bc12e41699176 0x1f4126828f0132))) (q (q (w 0x23940bf8b5480fb 0x1944433880b125e 0x1f60e885d500fa 0x9ac40683a50b1d) (w 0x148c19280998ca2 0x124c480807d10fe 0x1754039802103a2 0x1200ec169003a)) (q (w 0x2bc018850f0036 0xf8c0ab8651140e 0x142d78872800b 0x22d445b88bf0a2a) (w 0x1cc010801d056e 0x23640b480f302d2 0x140be8020800b 0x2d240aa8a30800b))))))) (q (q (q (q (q (q (w 0x245200ec6c50cda 0x863628b4902aa 0x82018c20d193d 0x7dc3f040219436) (w 0x42039c1b70742 0x93c1c6803f0466 0x278c0cc83651522 0x205c3b487811176)) (q (w 0x23bc00285ad0ca2 0x1f601f8e688023 0x440aac4bd10cd 0x1f20b4c8bb12fe) (w 0xa417e822f1a16 0x6cc283824b0b56 0x111469b8099019e 0xc7c1c388610382))) (q (q (w 0x204480802f163a 0x1dc00286450426 0x25bc1a287690526 0xcfc32888170df2) (w 0x460b480110c96 0x2aa421d82910df5 0x21ac3b487090822 0x218c328815d102e)) (q (w 0x3c0e983b48053 0x1044116848114fe 0x166c10e870906a6 0xbe17881f103e6) (w 0xe40d5801517e9 0x25c06d88f313c2 0x7742608029005e 0x16b42cd82f107a6)))) (q (q (q (w 0xf5410e83e30c8a 0xf4c01788be802b 0x874322859b0076 0x22dc260865110b6) (w 0x560028011002a 0x44002821d0159 0x32445a4029802a 0x5600a8029116e)) (q (w 0x1dc00884b911c9 0x26042554011802a 0x2b9416f839903b2 0x19142e585c903e2) (w 0x84c00240158362 0x15dc54285468053 0x25ac0b3881f08d6 0x240401dc6c502c6))) (q (q (w 0x59203ec011000a 0x1844572803105a2 0x194440a89a7002a 0x734077408185be) (w 0xdf46de809783b2 0x166c16f808106b6 0x2ecc01c40818426 0xe64338309143a)) (q (w 0x1be414985ad0102 0x1944406899b102e 0x206380887f0a2a 0xc416889591099) (w 0xb7c00a861115ca 0xdf404b8a80802b 0x1da416f801506b6 0x194440a89a7102e))))) (q (q (q (q (w 0x2042ea80390b36 0x4400285ad10fe 0x266c40b86f90526 0x14543808651101a) (w 0x31e200ac8ef00fa 0xb34164817302f6 0xa4c28a82f103ba 0x1f432888170ed2)) (q (w 0xbc201cc005002a 0x205c3b4829303da 0x130401c88630ca2 0x561eb8005002a) (w 0xd3c1ad8b4f12a5 0x1da4014859b0e7a 0x15cc25e8651102e 0x4400a86cb01e6))) (q (q (w 0xa8a008c0050c8a 0x7442d2802d0d22 0xf4c01740158b36 0xa610e86450b36) (w 0x169c2fb83a5050d 0xbe2cd81d10b4a 0xb453e8bbb0685 0x84c0e880150e7a)) (q (w 0x93426089010b36 0x138a00ac011000a 0x1401480150c96 0x84c01740159202) (w 0xe043af40298a2a 0x104411382290aee 0xa2c39e842b0c06 0x166c10981d10b4a)))) (q (q (q (w 0x19ec36d8011000a 0xa41fc864b002a 0x564778011000a 0xb421583b10545) (w 0x84c0e885a50b4e 0x54014c2450b36 0x540be80050022 0x191436180cc802b)) (q (w 0x4140dc402f8ae6 0x1da416482cd06b6 0x18ec0ee8651102e 0xa7c10d82910c6a) (w 0x90412483bb004a 0x169c016842b0c06 0x166c10981d10b4a 0x15cc25c802f000a))) (q (q (w 0x4600a8011000a 0x236400880f30029 0x56063882a8023 0x43c5a0876f1a82) (w 0xa4c0c9833d1a42 0x194440b871d0ed2 0x29bc4f140258b5a 0x4432888170ed2)) (q (w 0xef46e586b88073 0x295c26d835b020a 0x191c40b87691d1e 0x59c0ac887e80fb) (w 0x1c47288bb003a 0x39c480401d8072 0x4400e88f7094e 0x21aa00ec8ef0072)))))) (q (q (q (q (q (w 0xce201cc8bf04a6 0x205c3b48a570bb2 0x1b2c25e80391136 0x742b9807d0d86) (w 0x226c40b87810bb2 0x43c4c440398022 0xe447b407d836e 0x7600e807711ca)) (q (w 0xe618b86630809 0x222c3718c2b0e95 0xee01d88ba8103 0x77c4a982f30f8d) (w 0x1da427c89e306ca 0xec48040978526 0x194421e8817012e 0x36f201dc01d0022))) (q (q (w 0x2042ee81bb06ea 0x367427c84a71116 0x20343b480971336 0x194421e8039102e) (w 0xec28a80110526 0x25c6ee403991de 0x4425c8b908077 0x25e25e80388103)) (q (w 0x34ac45d81c900f9 0x21fc3b486f9047e 0xc2432a8701102e 0x2404040809710ce) (w 0x192c01c857d005e 0x129a00ec01d0022 0x23bc2ea85dd02ba 0x239403b80010b76)))) (q (q (q (w 0x18200ec011003a 0x1da41678e6106b6 0xbe0f28655102e 0x15841b783750e95) (w 0x186115859c8073 0xdf40e08115073d 0x18604d8061053e 0xb203ec37d0149)) (q (w 0xd6c144402d85a6 0xf9c62340978ac2 0x7041038209060e 0xf04257863b053e) (w 0xb743da8105077a 0x151441185bd005e 0x1d143b488ef0c8e 0x1f9c406899b102e))) (q (q (w 0x7942ec86511016 0xbe160866d01ea 0xbe01784c11195 0x1764477806f1195) (w 0x130447b802f1202 0x2ed43a6402f9176 0x10dc2de848b082a 0x322c188858b0a96)) (q (w 0xbc43f8517034a 0x191c47b85d903ca 0x205c3b4878111de 0x202c3f3880d1336) (w 0x22ec3288815134e 0x4641e889a4805f 0x385417784f90406 0x1e8c4ea87910532))))) (q (q (q (q (w 0x2dec13882770e0e 0x2a440cc8bb514a2 0x1e7440b87690f02 0x232c3288815134e) (w 0x16b445d88ef0932 0x2e4400e8011005e 0x1e0406a80110982 0xbe45d8651102e)) (q (w 0xc43385e71a75 0x44477802f0012 0x35425e802f803a 0x20432788170f02) (w 0xa12037c02f1176 0x79452584ff133e 0x2443380650bba 0x1f9c40b87450ed2))) (q (q (w 0x2060018d3b1016 0x1ec02c80971099 0x17740048867021e 0x34ec40b871d0ed2) (w 0x23dc03e822f0006 0x15cc03781c90102 0x44323802f0afa 0x25a43c6401d803a)) (q (w 0x2a741d68553013e 0x143c52e801b0826 0x332c4cd892f074a 0x1944057880d1016) (w 0x177428a88f70b36 0x1c47785d50bb2 0x1dc00085bb08e2 0x6008801d11ca)))) (q (q (q (w 0x2612008c73b048d 0x205c37c82930506 0x1cb43ff401b8c9e 0x7660b81130266) (w 0xe409d836f05d9 0x2362017c10f1a42 0x22ac15e40018002 0x9e4343406f9b3a)) (q (w 0x1f628a893d1b1a 0x20614d80ab0599 0x1db204bc2930241 0x42466d4099862e) (w 0x280a052c6e913ea 0x172055c2770646 0xc7c3e3405d84e2 0x2dec39d8106815b))) (q (q (w 0xa0440b871d179e 0x2be40a89a70326 0x336a064c4b70001 0x6ac1498c730282) (w 0xfa456d849a819b 0x4ac45d40e7877a 0x14c443f40ef8192 0x313428e826281e7)) (q (w 0x3d640a89a7064a 0xabc66a830f0199 0x39c1dc40cd8356 0x4f448885d11826) (w 0x423d8647090e 0x20543ce88170e3a 0x44e3628bb0820f 0x408ac4b710cd))))))))) (q (q (q (q (q (q (q (q (w 0x35606a88ba8243 0x195440b8781025e 0x4ce276812b8242 0xa045bd873b14a9) (w 0xcf40c9805b018e 0x205c38e810f016e 0x240432a8815134e 0x23bc47b88cb00b7)) (q (w 0x13b409081330226 0x23bc02d88f6816f 0x2dc5a484ed0242 0x425888cb0266) (w 0x2de1be8bd880b7 0x2a2c10b81dd0101 0x21343d1804f041a 0x2dec140873b1a82))) (q (q (w 0x64c087807b067a 0x269c40b8769048a 0x13e276864d102a 0x12c409088ef1202) (w 0x4cc02d80010042 0xc07740819196 0x94040c08107c6 0x44e12988b6804b)) (q (w 0x219a07ac1a501e9 0x44c012c0c9004a 0x195440b878110ce 0x283415a41138192) (w 0x19b44018cd3017a 0x90410c41338b36 0xa8411681cd0b4a 0x1acc15f800f19a6)))) (q (q (q (w 0x172c25b83dd0c22 0x2a0408281dd095e 0x192c40b876912a6 0x4170847b0c8e) (w 0xd3c328835b0b36 0x166c39e81330db6 0x191c32581130baa 0x44e000808108f6)) (q (w 0x169a02ac6c500a9 0x84c5138c0b17fa 0x9601288ee8267 0x19cc28280bd19a5) (w 0x423d86470266 0x1dac07940bd8b36 0x44c02a8901017a 0x219c2ea859b0e7a))) (q (q (w 0x40408025096e 0x9600084b113be 0xfb40f983dd04b1 0x14c417481cb04ca) (w 0x11ec161809b01fe 0x183c05b40bd848a 0x3fc05e81cb009a 0x20400082c30136)) (q (w 0x2dfa026c025048a 0x31422c845d0aa2 0xcf45fb85c118f2 0x21fc0c9810f0a3a) (w 0x12cc47788cb1202 0x404080550242 0x39ca026c12b009a 0x334c0ed800f03e6))))) (q (q (q (q (w 0x1cf42d38a270ce6 0x175417081d10b36 0x20401284b1009a 0x96000847b0c8e) (w 0x191c52b8c5105b9 0x25c22a802e809b 0x4259805a805f 0x240402a80d480b7)) (q (w 0x2e4432a88170f02 0x94000805b0966 0x115405740558192 0x1be414988cb10ce) (w 0x12cc5c88655102e 0x15406480250002 0x1c7437c802e80b7 0xa4c03288170ed2))) (q (q (w 0x16c46388630caa 0x12cc5c880c900aa 0x2b2017c0250002 0x344083405586ca) (w 0x17740d58923156a 0x34ec40b871d0f02 0x48445d802500ca 0xbc0a288cb005e)) (q (w 0x2e7c4ed8ee280b7 0x2ad40738109020e 0x191c5608bcf0ea6 0x194000847b090e) (w 0x269c3ce88170e3a 0x64c0128655102a 0xbc0128b9100b6 0x23bc00084b31196)))) (q (q (q (w 0xbe0878124804b 0x9600084b10049 0x22ea02dc6c50691 0x2402040c1211a22) (w 0x16e000808100b6 0x30c057ca271815 0x14fc0878cfb0272 0x942bc85770822)) (q (w 0x942b980fd0002 0xf6425b88671176 0x942bc85770822 0x16e02d89010002) (w 0x2240da81cf0151 0x213422b810f041a 0x10440c98c890b12 0x269c04085790aee))) (q (q (w 0x942a58651102a 0x1be43a0887f0242 0x4841498651102e 0x942b988ef00b6) (w 0x13c05e887e8103 0x15e42a58c790a3a 0x20402d83e3004a 0x4840c980ef0002)) (q (w 0x13e012857311de 0x161c0618507015d 0x15e42a580011246 0x20544d380250aee) (w 0x13c2ee81210caa 0x15cc47781210326 0x2b7a012c8cb004a 0x12cc012404f8332)))))) (q (q (q (q (q (w 0x7c48140258002 0x16e01286551176 0x60c0c080b3029d 0xc4236835b011e) (w 0xb443918079041a 0x2dec38385890812 0x256c4d3855d0b62 0x205c40588150e56)) (q (w 0x240448186530696 0x103c2be802511b2 0x6c416f815709ca 0x5b4481403180b6) (w 0xc6012803111b2 0x21fa02dc27511bd 0x269c46c89030092 0x126012864d102a))) (q (q (w 0x240a018c8670062 0x302040c0250aba 0x3c241812701d6 0x254043822d010a) (w 0x83402280a70152 0x1e40d7801f1176 0x2042c4845705a2 0x240c3298815134e)) (q (w 0x240a022c867004a 0x1140244085804a 0x13da018c0310822 0x232a022c87500ea) (w 0x1fd446c40318062 0x20544d388170e3a 0x232c01880878caa 0x83400f88ba8063)))) (q (q (q (w 0x1e404481af0152 0x2042c4845705a2 0x240c3298815134e 0x21c018802510ce) (w 0x201a018c0491196 0xc2024c5f9044a 0x8dc19840798332 0x1dd400988070bf2)) (q (w 0xddc12b86a88027 0x46416c80488103 0x95c3038ebb007e 0x1da45e28379129a) (w 0x202c4ad8373102e 0x4e1b980131bfa 0x55c2c0857f0a2a 0x20543ce880b12b6))) (q (q (w 0x1e401880850ca6 0x282c01f8528810f 0x2260b683790092 0xdcc040808f88ba) (w 0x1da40ab855d0b06 0x2d34405895b102e 0x2143298815134e 0x21e4658079010e)) (q (w 0x12442281050291 0x6147198197129a 0x2041b988170ed2 0xb7c326880b12b6) (w 0x217c0cc855d1166 0x21c46f81570062 0x21e0188193004a 0x157404ac02514e5))))) (q (q (q (q (w 0x4a053c031010e 0x57c2c0857f08fa 0x1e74405895b00ea 0x25403c8651102a) (w 0x23a009c031010e 0x2042c1887508b2 0x1da405380e106e6 0x269c405895b102e)) (q (w 0x2540098651102a 0x7ec018808700f2 0x3aea009c031010e 0x2f141bc86051d02) (w 0x166c405895b0aba 0x19442ea84ed0c92 0x2342009c013010a 0x10f401d4031808a))) (q (q (w 0x10fa022c0130077 0x124044848908b2 0x144c28a8bc50b62 0x1e740ab871f00eb) (w 0x1da4405895b102a 0x4c0428655102e 0x256c03a4045808a 0x1c7c40a879d1016)) (q (w 0x1d632a88170ed2 0x2d342d8808f02c9 0x55c042871f00f3 0x202c4ad8815134e) (w 0xec32a88170ed2 0xa32022c013008a 0x1c7c1b387c7007e 0x114465403f8ed2)))) (q (q (q (w 0x145c01d8074808b 0x114009802500b6 0xfe01f88168077 0x202c4ad84f700f1) (w 0x269c40b87690e3e 0x266c445803f102a 0x240c32a843d101a 0xc400980250076)) (q (w 0x20544d38025008a 0x1c5c3e540318caa 0x208a01dc77d0efe 0x56c360866d1292) (w 0x23fc4bf852c808b 0x1164303899080b7 0x16c46c40758ab2 0xbea02dc8ff096a))) (q (q (w 0x1b0441180830c02 0x2c4b3815b1306 0x43c1e240798c86 0x84c2d240818526) (w 0x21e0f28aa68107 0x216a044c97f10cd 0x23e45b88b31652 0x25625a8b2911b1)) (q (w 0x219a053c23b05e9 0x2e44634095812a 0x29c43188d5097e 0x12d404786cf012a) (w 0x22ea047c64300b6 0x145446c409580b6 0x12d447780a99202 0x11403c408f811e))))))) (q (q (q (q (q (q (w 0x12d417140459182 0x1142838903165a 0xd2022c05b0a0e 0x12d40544035821e) (w 0x1e636482f480b7 0x23bc047804500b5 0xea45db404591fe 0x1160de804480b7)) (q (w 0x11447f807f0129 0x11d42398b3e808b 0x161c0bc858a811f 0x1c7449e877f0fb6) (w 0x1bca04ac7150e36 0x26400881bb06ea 0x1c7449e8d9d0fb6 0xa4c0878bcf0e2a))) (q (q (w 0x64c03280c701ae 0x11cc1d388408023 0x24f424684910d02 0x1c9402d40af9336) (w 0x263c5a6405b8752 0x7d44ea40b39dc2 0x1d430e87d30c12 0x161c13d831b061e)) (q (w 0xf41b687fb174e 0x21a01ec1990aba 0x1b3c17a40b78ed2 0x4b205cc6430476) (w 0x22ea05ec55d0326 0x2b6447f40b98172 0x23dc01e88ca8183 0x23fc00580450182)))) (q (q (q (w 0x240c47f84bb11de 0x2ba01ec8ff0172 0x2f5c53587d30652 0xc5c1948bf2815f) (w 0x157462180bd18b2 0x2cc0c980af08ba 0xc18489010cbe 0x236443388f71176)) (q (w 0x23fc25a800b008a 0xf447f84b50b46 0x240c47f84bb11de 0x7840c4820a807b) (w 0x11d41e38ec8815f 0x1f6c2468c0d0b0a 0x1c6438e899b0f36 0x2e4c09f83a70e2a))) (q (q (w 0x79a02dc05b00ca 0x1f9c2468a8d0c42 0x1c5438984591336 0x2e4c09f805b07ca) (w 0x232c184819300ca 0x12d446c886711ee 0x124202dc00b1126 0x23c60640b39592)) (q (w 0x1c644cd879b091a 0x23e03280b30e2a 0x240c25d805b11dd 0xf647f8045007a) (w 0x16e3608643014d 0x236402d80891175 0x16e01e88ff096a 0x190c03cc23b00f1))))) (q (q (q (q (w 0x16c03c82f88113 0xf447f84b50c86 0x8044bf88d480b7 0x12d443184990112) (w 0xf447f805b0976 0x2f1c411804c80b7 0x24cc246830d08de 0x1c54389899b02a6)) (q (w 0x36c032866d027e 0x224c46c88f70326 0x13625a88670016 0xa4c0f280110069) (w 0x12d400588d711ba 0xf945e1401180ca 0x1f9c2468621011e 0x2e4c38a87131336))) (q (q (w 0x23dc0c98065027e 0x219c005801101b6 0x232c026800b1126 0xa4c0f280348023) (w 0x194072800b11da 0x4443188c711aa 0x12d425d803d00b6 0x12fc01388ff008a)) (q (w 0x7e4110401191fe 0x166c04140278432 0x1a0a01ec5f7006b 0x11632f8ab30a4a) (w 0xc7c49e806f14d9 0x13628a81a901c6 0x8842d281d90c05 0xa9c06e82aa80b7)))) (q (q (q (w 0x34c453804a80df 0x1e63e788ba8097 0x23942aa804b10cd 0x219a025c8ff0022) (w 0x232c43f804b033e 0x1e2025c8ef1206 0x230203cc8ff00fe 0x21fc03c807f063a)) (q (w 0x69400888e511fe 0x23fc43f807f1176 0x22ea025c04b11de 0x1fb41ad854b1986) (w 0x34c08b89370c62 0x2c47b886716c6 0x4433688ff11ca 0x232c43f818d0096))) (q (q (w 0x1c26788b28097 0x23fc00888e500fe 0x44472804b063a 0x23fc025807f009e) (w 0x2392003c8ef10fe 0x133c433404b8022 0x24041b086f1009f 0x1c02580110526)) (q (w 0x1e477887f11fe 0x23fc02585bb09fa 0x20e0d284a680f3 0x147406980951705) (w 0xa4c26683608113 0x44280808910ce 0x12c03c867b000e 0x21fc00383e30106)))))) (q (q (q (q (q (w 0x131c182400791de 0x1c480804b0b76 0x45c051400791fe 0x219a003c04b000e) (w 0x1c025c8bb00fe 0x18c472400791fe 0x1e43f80070022 0x111c0c282d1156d)) (q (w 0x1b3c1a5823b120a 0x19c4481855513de 0x150c3678a891956 0x240446c83e30786) (w 0x129c47788bb0096 0x16ec003800b11ee 0x18e00888ff11ca 0x240c4c1830d0101))) (q (q (w 0x240400588f700d6 0x16ec46c85430356 0x18c4778901000e 0x393447f801111ca) (w 0x4447f88e50b76 0x18c26388d880c7 0x23fc00888e50b76 0x11fc57d816080c7)) (q (w 0x45c3188777112e 0x2c47b81950526 0x240a03cc5571196 0x64c03c407f80da) (w 0x2c47b806316c6 0x23bc00888e511fe 0x1de203cc8ff0996 0x18c025848702ae)))) (q (q (q (w 0x1e447788ff000e 0x1b4c11d807280f3 0x23fc263807880e7 0x12c06d8e1280f3) (w 0x23fc00588f7094e 0x2a446c801111ca 0x1e4031867b11de 0x19c22e83ee8103)) (q (w 0x2c442a68e790676 0x1ef43e9890d121e 0x1b8437f84710f2e 0x19c6ce807c80cf) (w 0x1ff46c5886d0fee 0x3b1c18f84710526 0x232c0d480e3019e 0x2a400588f716c6))) (q (q (w 0x23fc00888e511b2 0x18c33d88ef0102 0x168c47f84d700f2 0x18c33d88ef0102) (w 0x154c0d1406780f2 0x83c0e1884115fe 0xd5c3da82bd0132 0xc7c238899b127a)) (q (w 0x1f60d480e3019e 0x1f43bd87d30fb1 0x23fc00588f71196 0x4447288d90152) (w 0x18c33d88ef063e 0x1f6040806700f2 0x35ec18380690409 0x1d8c39f86ff035a))))) (q (q (q (q (w 0x13437486e10ef6 0x11c414987fd03ca 0x38c0678ec7063e 0x19c0d4807d07c6) (w 0x23bc46c80a90102 0x2c00888f711ca 0x1e4031867b11fe 0xdfc0ec8af2809b)) (q (w 0x1b4c11d807306fa 0x22ec15c8903023a 0x19e06d800b11ee 0x2c47b8b6312f1) (w 0x1e446c8067063e 0x1c031801111ca 0x23fc268804d11fe 0x13447f87ad009a))) (q (q (w 0x165c5558d78800f 0x3a008c555125e 0x1046a540338066 0x349c47a404d8596) (w 0x1c28d890280c7 0x194440b876900c6 0x2fec0034063800e 0x18e031886680cf)) (q (w 0x1a6003803111bd 0x1c7439d819d0285 0x269c405892f102e 0x944728651102a) (w 0x64c003890100c6 0x18c01288e50296 0x143447d4073800e 0x1f65cb88e480f3)))) (q (q (q (w 0x9447283c31251 0x3244405892f00c6 0x219c477800700e6 0x1ce01188b480c7) (w 0x23a2040c30511b9 0xe24003407380e6 0x1e8c41083f08107 0x1b2c432408994b6)) (q (w 0x1c0128bfe811f 0x128c0bb8aac812b 0x2afc12a80431ca2 0x1c743b481171cfe) (w 0x1944405892f102e 0x20c06380d7000e 0x88a021c09511ca 0x2fc57d80990fee))) (q (q (w 0x1c743b489f109c2 0x203449e88170df2 0x1c328880b125e 0x10c0038c0f1202) (w 0x3242021c09511ca 0x1c0128903130e 0x331a041c04311ca 0xd1c58589d512c2)) (q (w 0x175c0ea855f0716 0x308c1e187e7125e 0x175c0474099800e 0x222047c0071922) (w 0x2643d180d7066e 0x175c0ea855f0716 0x203449e88170df2 0x38441e188150f3a)))))))) (q (q (q (q (q (w 0x1c648880b125e 0x23c02b88ba8113 0x1dc48080891206 0x10c0318083181e) (w 0x238a021c867000e 0x23a202bc8fd004a 0x22d2031c909004a 0x23d2041c8c1004a)) (q (w 0x4f2044c8e1004a 0x24a42ab81930236 0x2a2c30d408f8222 0x28e1498eda8133) (w 0x26e2053c5a1117d 0x1da41b38d5902ea 0x193c405895b102e 0x17346a940b3800e))) (q (q (w 0x197c05940b98636 0x1cc47040b3863e 0x2f604088d480e7 0x1cc012802311e9) (w 0x10c253406380c6 0x21604288e4817f 0x2392060c9b71195 0x1c04a80790722)) (q (w 0xc3c05140799202 0x2561498c730636 0x29c4118835d0145 0x33404a8a03071a) (w 0x6ac37c871d0f02 0x205c3b4829318e6 0xb9a04ac0070ca2 0x25403c40a38002)))) (q (q (q (w 0x1bbc50e40c5817e 0xa5a064c0db052a 0x1b7c3c582bb016a 0x36c064872d0e66) (w 0x1dc0158080816b 0x20a039c51100e6 0x1cc24c806700c6 0x5bc0034063800e)) (q (w 0x20e16d88c68103 0x2d2064c0430181 0x4e409f8017006e 0x1be44cd819101b6) (w 0x194440b880d0e3a 0x10c06280630192 0x303c4724017800e 0x5e0038017006f))) (q (q (w 0x205a05ac2d71189 0x18c2ec864f016e 0x1e40628017000e 0x234425988de802f) (w 0x131405a4063804a 0x1c03180a30a22 0x121c000890280c7 0x10c062801700c6)) (q (w 0x13140004017800e 0x242406288f3000e 0x10c00b88cf00ce 0x231401288d0802f) (w 0x36cc00a813c80c7 0x43c5a08bd1055e 0x205c3b4871d0326 0x5600382930ca2))))) (q (q (q (q (w 0x1a03cc00111bd 0x25405f40a39a72 0x14643b84015802a 0x305410f8050812b) (w 0x1c743c0831f0322 0x203449e88170df2 0x31c06b80070ca2 0x194440b871d1706)) (q (w 0x14600b80bf000e 0x18c03cc4c500f1 0x158c2b58044816b 0xdb43bd8789127a) (w 0x36c18f81911a86 0x5400b865f01a6 0x1c02180b5017e 0x2382022c0db00a2))) (q (q (w 0x5402180450106 0x5c05f87b100a2 0x1c0338084802b 0x1460428006808b) (w 0x232c003807700f1 0x19e03380450086 0x4c40d5827700b9 0x5c33d838511de)) (q (w 0x194440b8781002a 0x129c0338007008a 0x12f400ac8670086 0x10e472801791de) (w 0x54022c4c911dd 0xc84352890080bb 0x446f83670ca2 0x23bc003807700ba)))) (q (q (q (w 0x1f8c05e40678086 0x17400088df00ce 0x1c02188ef00ee 0x3ec154404391ee) (w 0x19e00a812f054e 0x2e5c03cc3350029 0x1bf458a4083800e 0x24bc3b48015025e)) (q (w 0xaa415380191016 0x194440b86f90526 0x32c2ab8019800e 0x2afa05ac043000e) (w 0x1da409189551142 0x1bf40038651102e 0x205c3b482930aae 0x10c328880b125e))) (q (q (w 0x2d418b8329000e 0x20c2d6848700f2 0x16b469c804280f3 0x13040094083800e) (w 0x237c59988ea816b 0x202c4978001016f 0x16b402180070ca2 0x2402041c08300f2)) (q (w 0x2d40038083006e 0x1e42d68043002a 0x10e47b8037800e 0x175c1e1883f000d) (w 0x11446580070086 0x542668051002a 0x21c8e50a5e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17114497145),(1,1581128),(2,1148544363044741160),(3,983093),(4,12953264180),(5,2040039),(6,136901613223976),(8,124826276812129278286307350),(9,64987585124560023427915816),(10,1245237),(11,14429192245),(12,3468379745208492269596),(13,36573843204823186776760326),(14,732891937246901155241738297365),(15,1697926886628008001),(16,9408979014755863240756),(17,16980385985),(18,17114521721),(19,70126183868681498664402984),(20,8523350635138930606120),(21,139102516093015),(22,574468258676400430279296196660),(23,153933574250504),(24,532378297340395715772730220597),(25,9798975495),(26,129757875568680),(27,15502581800),(28,14611217446454457188356),(29,1445708812404727833),(30,127004599754792),(31,113945944264436637530996740),(32,1540284404982276118),(33,117662038794280),(34,14295441504),(35,574460400068223070638363279400),(36,2515318403776746949055696645357588),(37,16710631448),(38,56830784606968950220443951797717270550),(39,16711852056),(41,10330568516987066195975),(42,1950127362490671145),(43,1035897191648772182),(44,10330559509787341668357),(45,5111741692610285312386776544903208),(46,14294974517),(47,6896328775944088573362408406745108),(48,27040635133127201401950927523633897025922515935257),(49,900789202827526216),(51,762596453855854163665596112902),(52,628938527542097742421432213557),(53,4685936918815998222361),(54,140204444229672),(55,93089243690403532216967174),(56,4686036011203349512252),(57,9335016339795132284992),(58,38387195238936259928244256),(59,123703179010133),(61,544992734415626257),(62,117662039375993),(63,136902150701096),(64,572014331643207709),(66,8456708182),(67,11437553339481809395753),(68,1008875593884500054),(69,10268639328),(70,136899466330197),(71,106398090960095012524204057),(72,16712015912),(73,8120705049),(74,1837537373954220110),(75,1387177408263987241),(76,58488607920744742241404834963551043593),(77,106115556941876),(78,222105711403052),(79,1540278906820091926),(80,136902151184436),(81,69827377766453),(82,1002816060207582238714305232900),(83,7896071222853985009728),(84,138552692973661),(85,4612230989719447871520),(86,15975443353524182097961),(87,7748766923128263027132948168384520),(88,170161290143516263122164703314137055281156),(89,572025879132643381),(91,12618716978384657694817),(92,11807303385682694021165),(93,7748194942240917650452603566669868),(96,14429093960),(111,1540370717047709781),(116,25389360799403214108672004),(118,84122639949876),(120,117107988783156),(122,1697925785505505309),(123,14295834648),(124,84122639835188),(125,25388807397082652425232390),(127,117108525670452),(128,1044952223887433780),(129,170430141259829),(133,3468379716619109343251),(134,37782510914153566225899545),(138,14430150680),(143,6288024878813484650594764836995094),(148,1008892088639037473),(154,140707112482503362262236315009963752871247261241485140101743951893),(155,1139547610493157502),(163,1157562001888428096),(166,126035017979635242799349789),(168,828752501322260532),(170,15101255704),(184,572025880273756245),(195,54500457435492022035918848863171559440),(208,1143980832315859029),(211,2398355975300804952081),(221,2140020493476518051844),(222,15101255800),(228,141304358510688),(232,11073388584),(235,767549120633573417244084707346),(237,12013690932),(251,106114751782952),(263,1711436583985127484),(264,4686017986907825840153),(265,15638257704),(266,15638011944),(282,114859759342613973703311405),(286,846777896962129972),(289,828760198978109492),(290,106115287646248),(294,101715093651496),(296,1441221707867627545),(301,66526963753025),(303,9371959417022582866041),(304,12986944728737727643665),(307,15200680120022714261529),(308,106115557187636),(311,1860040528415645746),(319,2361444477154332344336),(325,1044959371517657128),(337,846777896022474804),(338,544992733543440420),(345,36573843348931777044553736),(353,7859182271294428389428),(361,1022420481855488052),(362,1022418281489924148),(368,127007888285736),(370,572023680512360473),(371,1144053407936053374),(373,188022797295635),(378,1153058410314793000),(383,27808430027330176501858324),(385,309521583037360596154547601426),(389,490943490566766636),(393,1842040971433844782),(403,106115557081140),(405,14093884498193162969135),(407,4685756755037345120284),(416,74659729605326637284753460),(424,1139527816062410804),(428,1135012671898640540),(451,1387177409069359124),(453,38388007003775638369280070),(469,14020088505352482988085),(471,69293716905460012705031188472125571116),(486,212949263467218826628199448582),(487,30830486416546752706707495),(505,945885326617274931470811078664),(507,959370087072161844),(511,8560248620288304250932),(515,12839492374438441771036),(518,77380661164109752943386676),(523,544971292194111510),(542,544982287713116165),(551,1540282755445891091),(578,8560172056894273388596),(595,589888),(598,170428664692761),(629,1112490274037334068),(630,126457259958377),(632,4686035992510108016665),(636,170427658084359),(639,10921017483819036778504),(641,4095636594410358423596),(653,69827109330969),(663,1040471),(676,562985691508899862),(679,69827109331009),(728,210015244525627),(733,8322211925),(734,7261870235288784176543076104953894),(738,292754868647698440),(752,7748194938311650459776076462014508),(789,767561209891769560786784108550),(821,113944468610484080885334041),(848,13023815693936053395461),(855,4464580484184322637832),(862,693273625967052098187840192537),(881,218254266122244),(882,33551454981403057256972292),(886,11806488200064071442464),(892,3547445),(899,12986944723789791436832),(907,3449113),(909,3514649),(910,3547417),(911,1396185707030372393),(920,3252517),(929,3481897),(930,3547433),(931,106390084249001693230407705),(932,37480242601799905253564444),(933,217707194990636),(936,224854020571180),(948,3547447),(951,1261025489527685125),(960,3547457),(968,3252551),(969,3318087),(970,1396163716596441095),(974,3514697),(975,27381252195),(978,572023680109568053),(979,1878068121400131634),(995,15975173135897138208809),(1006,170430141308978),(1009,69827377684533),(1011,3383655),(1013,31435871731112847163596822),(1023,732948758678933967724783665156),(1036,4464580475937247166496),(1037,4612230989719984816164),(1044,15385147574503101579341),(1047,170432825442329),(1048,37783396443433098956726304),(1054,4686036011203483729982),(1064,154484739457046),(1068,1720444885033148487),(1078,1787975784867209222),(1092,1531274456545263635),(1097,126457259827241),(1111,9187437921541865840692),(1164,1000352269387117550816654073881),(1167,14021056788617746849869),(1169,4464440851152645595156),(1170,28412966809682178847457288),(1175,3383639),(1177,3383607),(1181,210015244755041),(1182,3416445),(1193,170428463489046),(1194,170430141284405),(1197,3383679),(1209,74357498236005664011919492),(1225,84119082680392),(1229,3416405),(1235,3514721),(1237,16711753814),(1254,169328347742228),(1258,3320765255823988736044),(1271,463918595274252313),(1272,10330568534579856220180),(1303,1396185707835703334),(1317,10920936402532599889945),(1323,1396172512890789910),(1331,1720444885033271361),(1350,102762089251001896586608646),(1356,170437121564694),(1363,1396185707835727910),(1370,1261030437799796743),(1374,10330505459994743455761),(1375,170427859386390),(1384,221504823938215409391160097888951171349235512337645574),(1385,3800466176181677662233),(1386,1441249191900184608),(1410,170432825540633),(1417,141303955308668),(1421,257506036793998641153001570312),(1435,4686036011203080978492),(1437,27808430166941764950343700),(1438,123324453689184882979864620),(1453,4686036011203080994878),(1455,1035937873579024425),(1467,114860939934234693262360653),(1479,93701196901652660139024406),(1480,109959283810345),(1489,1720545490481430553),(1493,170428463259667),(1495,12987079838376621940768),(1498,1585320401255964704),(1500,1261048029516038151),(1503,3394583749617892139028),(1511,10330505466592283009046),(1513,85772108210197),(1521,3320778767723590647824),(1522,767561210113112478022038241296),(1523,113945944440104512735682601),(1527,1711436584052072507),(1543,16979533911),(1544,11806488233050628382752),(1565,571978045544669192),(1569,4686035998008135876640),(1573,12987070831177568526368),(1616,135805256892580),(1634,114859759342597481028755488),(1645,10330613566177009647636),(1650,76170886942895869164757156),(1693,206716306792489),(1696,544953148775776264),(1698,175926223011865),(1709,138554371571901),(1712,436899747228983361),(1767,574472488588427835350440443989),(1799,1540278906014343187),(1805,4464580494630958309396),(1810,170430141087763),(1817,572025880273813598),(1824,14093884495994609451030),(1829,126452360929359),(1846,98530332314965985013850118),(1880,12618969110132251762695),(1890,1842007985816510510),(1898,1711437685778645052),(1902,12618144956902162350105),(1924,69827109388375),(1938,6612798422729536300421297610293289),(1956,10920940892388331790341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2580333 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x237c12f81a111dd 0x1c01b8043000a 0x52002c8e50a5e 0x10e0028037896e) (w 0x4c028c4c10029 0x4e00380050086 0x1600980170009 0x1d22009c01f1165)) (q (w 0x1e7c247840704de 0x21b401f84751112 0x1d2c46a87cd087a 0x1f1c18784b71d8a) (w 0xd9c059808103c6 0x2e4553871f010e 0x5404488b70526 0x1da43c0880b0932))) (q (q (w 0x20344cd88170df2 0x7e00380050c9e 0x1304018801300d1 0x54327801f096e) (w 0x5425e8007004a 0x199c18a814c8027 0xb2c00d81190c56 0x2034149837909f2)) (q (w 0x1432788170ed2 0x153c031401b800e 0x126400a84c11326 0x1c00280130bba) (w 0x2b4403340139176 0x16c402489530232 0x6c1bc84f91276 0x1be43a28015025e)))) (q (q (q (w 0x1c7c149880b12b6 0x1432788170ed2 0xe140348031000e 0x1c01280510026) (w 0xfca009c017006e 0x20543ce880b12b6 0x1c5c88012802f 0x1a009c051000a)) (q (w 0x239200dc013014e 0x1da43ee801f8026 0xa4c003864f102e 0x2b4200dc4870036) (w 0x75c15289cd00de 0x40c2ab837505d6 0x1400a812f12aa 0x205c37c87450ed2))) (q (q (w 0xa4c003880b125e 0x1da400984f911ca 0x1c002864f102e 0x6c1c28293090e) (w 0xc403989008063 0x1c009801b070a 0x4c02a88b48037 0x1aba018c817000a)) (q (w 0xeac20c8f25083a 0x1340fe81ff0942 0x295c55f80b1012a 0x7143a887930aa6) (w 0xd7404e801901f6 0xe1c40d80f506c6 0x5409780ad063e 0x24bc406893d0e8a))))) (q (q (q (q (w 0x1e5437c80971016 0x193c40b87690526 0xc445d8007000a 0x1c243801b0c9e) (w 0x65c130401980ba 0x3d245bb827f13aa 0xbac0dd861d0606 0xdd455f8041093e)) (q (w 0x255409181030aae 0x203449e87450ed2 0x20544d3880b125e 0x193c40b86f9012e) (w 0xe1400f8007000a 0xde3d2801e8063 0x6400a80310089 0x3c2447240198036))) (q (q (w 0x4009890105ce 0x2da00dc0070032 0x1c00080131276 0x256c00c88ef0036) (w 0x1c327880b125e 0x401b825e8037 0x1c00c80130036 0x642668b908033)) (q (w 0x1600a8005000e 0x1c4808c0f003d 0x234c0b888ea802b 0x4c00380050002) (w 0x6e05180148033 0x6400d80df11bd 0x4328880b125e 0x6600a8007000a)))) (q (q (q (w 0x23bc12f87e311c9 0x400980150032 0x1f2002c007000a 0x133c47f4007896e) (w 0xfdc4b94007800e 0xa2c2158d5b00b6 0x166c109803505c2 0x1412281d10c92)) (q (w 0x1e00388668027 0x21200ac4b31721 0x1c480802b0a36 0x6e25888ee8033) (w 0x23fa00cc07d0032 0x23fa00fc019096a 0x1f4404c40198032 0x3b7408b892f124a))) (q (q (w 0x15540cf810b0786 0x23bc015c87f11ee 0x341a884cb1196 0x7c47280070016) (w 0x144808019098e 0x23dc03584a68063 0xd626388ef0016 0x23bc0058ad311ed)) (q (w 0x23940038031006a 0xc600c84c7003e 0x4da01ac4cb1195 0x144f7800d0122) (w 0x24040038031006a 0x1e00c801f11ca 0x7e002800d05e9 0x64005800711ed)))))) (q (q (q (q (q (w 0x14bc08a88e4800f 0x6412d80848033 0x11400280091176 0x146c00cc86711fe) (w 0x76c07882428063 0xc601888ee806f 0x21201fc2450585 0x1401f40318062)) (q (w 0x8546508b8e807f 0x232c48186db0766 0x152c1e785b50f4e 0x38942278e0f013e) (w 0x3ac4074829b08f2 0x336c6a0876f0cd6 0x19ec24381ab01ea 0x1c743b4880d03a2))) (q (q (w 0x1944405892f102e 0xc42978117000e 0xc25380050032 0x24bc40b871d011e) (w 0x194440a89a71016 0xe47780190062 0xc624380c111c9 0x158c2db838b030d)) (q (w 0xb94417807b0ad6 0x1e7440b87691c66 0x22ea020c651102a 0x23da021c0190126) (w 0x240c00984ed0082 0xf8c02188e5004a 0x1c33d84870062 0x4e001857d0032)))) (q (q (q (w 0x47a012c4c51195 0xf447b4031800a 0x74400382111daa 0x724206403d800a) (w 0xc4186803d1206 0x21fc55e884d037e 0x24c45d8245007e 0x1da438e893d004a)) (q (w 0x45c3288817101a 0x15f40e880190026 0xe47f80050006 0xf32009c005006d) (w 0x2f9c3768c1110b2 0x205c3c080631192 0x2d7c327880b12b6 0x20c400b8502804b))) (q (q (w 0x77c1638057107a 0x248c6a0801d03ca 0x2ad4055802500ca 0x193c40b871d0e8a) (w 0x299a012c00516be 0x197c3768c110176 0x12cc2d680248063 0x202c3c0895b0062)) (q (w 0x20643278323102e 0x2144728367002a 0x6c4724015800e 0x6400180150356) (w 0x383c04f8e6c802b 0x1e4437184791c4a 0x2ac032874b022e 0x105c2a4876f00a6))))) (q (q (q (q (w 0x1c743b481171a82 0x1944405892f102e 0x6400a8191000e 0x8c45f240158006) (w 0x79452584ff015e 0x1d143b480650bba 0x202c4ad87e7102e 0x146c00d40259a76)) (q (w 0x6e00c808511ca 0x24bc04740318a5e 0x1c7440a89a71016 0x542538651102e) (w 0x4d201bc0190036 0x23bc0e480611532 0x1da445d890310fe 0x1e74405892f0e8a))) (q (q (w 0x61406185dd102a 0x27c447b80651a82 0x27bc32888170e3a 0xbc0028117094e) (w 0xc2538065006e 0x194440b871d002a 0xe01880190036 0x5603281e50b89)) (q (w 0x1c2001c00311fd 0xa00ccb370616 0xedc6ad401b8096 0x19ec24282d50b4a) (w 0x11a017c005000e 0xc6134832703ee 0xde47284b50005 0xba01ec04f0005)))) (q (q (q (w 0x744267812901fe 0x14001800d0122 0x9c3bf8ad4807f 0x3fc09c83590e36) (w 0x19ec08b802f0186 0xc3401b800b000e 0xffc263803f007a 0x34048838503a2)) (q (w 0x1faa013c0050006 0x224c46581230786 0xc005802701ee 0xc00588f7006e) (w 0xc4f78034807f 0xdc01f8027006b 0x9e001800b11ee 0x21d4008855504cd))) (q (q (w 0x22c403688af11a2 0xf408b8027000e 0xc26581d1006e 0x1fc45d4007800a) (w 0x2c003802b0023 0x3fc01b803d004e 0x24400683ff005e 0x1e002800303a2)) (q (w 0x1c0a3802b1191 0x3fc24a8ca1003e 0x24426583ff005e 0xc00581d1001a) (w 0x1401b803d004e 0xae4f784a6800f 0x1c01b80350079 0x1e001800b11ee))))))) (q (q (q (q (q (q (w 0x131c0078031116d 0x24400983ff0202 0x1400181d1001a 0xdc015801a801f) (w 0x3e0138007001e 0x1c00784c711d9 0x240a001c0030016 0x23fc00180010a9e)) (q (w 0x3b40198a8c800f 0x3e00280c301f2 0x1400380091175 0x1af2003c51b10ce) (w 0x1c4814013975e 0x373a003c0030002 0x6e00282a305a6 0x2f8c4cd893d123d))) (q (q (w 0x6ac2568bb50ec6 0x27448c40278e8e 0x2ad40528bef198a 0x1a843c0871d127a) (w 0xae0d587db0fa6 0x2142003c00711fd 0x2362017c13905fe 0xc60018867011a)) (q (w 0x1a019c00311b1 0x358447240318062 0x12c33d80a90986 0x236400388670062) (w 0xb415140318006 0x69c013402d861a 0x1d1c21b810f06ca 0x6ac28a802b1896)))) (q (q (q (w 0x30c0a8402783ca 0xec1b28bbf1a8a 0xe2015c0050356 0x292c3ff82310e62) (w 0x1c6406c89330e86 0x2f3c0178b1b0e26 0x176c0f28065021e 0x16ec4d5402f800a)) (q (w 0x121201ac00311b2 0x30c15182d519ca 0x239408b84711676 0x23640e8800d097e) (w 0x9c00285ed0006 0x6ac01a867b0a2a 0x2c47b83e3094e 0x4a013c00311b2))) (q (q (w 0x1dfc38b89a70e0e 0xe32009c1ab0efa 0xd9c03a8013005a 0x34048801f1626) (w 0x2394321800303a2 0x5400281ab0b76 0x232c00588f70356 0x4e00188d9004e)) (q (w 0x1940108c3b1205 0x7c0f280271196 0x240400988bb0d9e 0x23642dd88e50c86) (w 0x1400588f70006 0x3401540138326 0x145401388cb03a2 0xc4009800311b2))))) (q (q (q (q (w 0x232c0868005000e 0x1c0188013004e 0x310a006c00311b2 0x4432f801b061a) (w 0x4c28a81d10122 0x28400188d90062 0x14003800d1176 0x232c00588f7005e)) (q (w 0xc40098515004e 0x64c003800311b2 0x1411e40078062 0x4600280a0801b) (w 0xcba009c0050681 0x1404d4015800a 0x8600284ea8037 0x22013c00503a1))) (q (q (w 0x141264009800a 0xb600282448057 0x72014c0050051 0x5544774005800a) (w 0xcc2dd800711ca 0xbe25e88e4803b 0x8d43128299075d 0xd9c517832b10b2)) (q (w 0x1e0432f81e517ce 0x203449e88170ed2 0x1764327880b12b6 0x1c410785e08063) (w 0x203449e8b3d0626 0xd6327880b12b6 0x3c2db80210b79 0xd428f838b1052)))) (q (q (q (w 0x152c3048e4b046a 0x1da44cd893d0fce 0x202c5ad883d0f02 0x197c1b38817101a) (w 0x232c27680850c9e 0x126426184c111fe 0x9c00488bb0b5a 0x23fc03b88e50056)) (q (w 0x23bc00e803309aa 0x240a007c867000e 0x22ec00180010062 0x3c04588670012) (w 0xcc003801d10ce 0x1e00388ee8003 0x2c47f8077005d 0x400388f710ce))) (q (q (w 0x5400c40018066 0x1402f400986e2 0xb2416786250532 0x77c2b586e4800b) (w 0x1647208bab03c6 0x43c1bc882f1746 0x256c40b871d0ed2 0x12007c6511016)) (q (w 0x13fc05782310012 0x19452582b3002e 0x205c3a28769004a 0x256c3f3880d1336) (w 0x7942ec86511016 0x205c3c08250800b 0x1c0de80010ca2 0x341488b048013)))))) (q (q (q (w 0x16e2006c02d0036 0x2a3470d88591c96 0x21fc5e985231772 0xa447b84ed001a) (w 0x24041f1812f004e 0x205c38e87690046 0x256c3f3880d1336 0xc46c86511016)) (q (w 0x3a006c4bb11fe 0x23fc480800d000a 0x22ec25384bb0046 0x236400380010012) (w 0x2140de40058006 0x160038499000a 0xc46c84f10b75 0x9c04880128013))) (q (q (w 0x1b4c1f189ef05ea 0x23dc45d84a70022 0x236403b88ff0016 0x27bc465400d8006) (w 0x18fc363801f09a2 0x23dc00680091206 0x239403b88ff0016 0x400388d9000a)) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h56 h58 h59 h64 h91 h108 h114 h120 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2580333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,Z993,Z1867,Z2799⟩,⟨⟨Z191,Z3958,Z191,Z191⟩,Z1213,(R u121 Z2102 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z505,(R (R Z4163 u56 56) u120 120),Z505,Z505⟩,(R u85 Z1484 85),(R u101 Z2320 101),Z3378⟩,⟨(R u15 Z748 15),(R (R Z1600 u79 79) u91 91),Z2450,Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3872,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1041,(R u37 Z1913 37),(R u57 Z2926 57)⟩,⟨⟨Z401,Z4039,Z401,Z401⟩,(R u121 Z1280 121),(R (R Z2194 u44 44) u59 59),Z3231⟩,⟨(R u15 Z530 15),Z1514,Z2347,Z3446⟩,⟨Z791,Z1657,(R u114 Z2586 114),Z3663⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3903,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1106 85),(R u37 Z1971 37),(R u121 Z3027 121)⟩,⟨⟨Z455,Z4078,Z455,Z455⟩,(R Z1338 u122 122),(R u108 Z2258 108),Z3291⟩,⟨(R u108 Z600 108),Z1537,Z2373,Z3510⟩,⟨Z883,Z1771,Z2626,Z3721⟩⟩,⟨⟨⟨Z159,Z3930,Z159,Z159⟩,(R u85 Z1158 85),Z2029,(R u57 Z3111 57)⟩,⟨⟨Z478,Z4124,Z478,Z478⟩,Z1438,(R u108 Z2274 108),Z3319⟩,⟨Z687,Z1557,(R u15 Z2395 15),Z3572⟩,⟨Z943,(R Z1814 u97 97),(R u114 Z2675 114),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1013 u28 28),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2824⟩,⟨⟨Z288,Z4019,Z288,Z288⟩,Z1222,Z2135,Z3186⟩,⟨⟨(R u27 Z515 27),Z4167,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u85 Z1493 85),Z2330,Z3410⟩,⟨(R u15 Z779 15),Z1609,(R (R Z2460 u44 44) u64 64),Z3637⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1062 85),(R u101 Z1936 101),(R u121 Z2935 121)⟩,⟨⟨Z405,(R (R Z4046 u56 56) u120 120),Z405,Z405⟩,(R (R Z1311 u28 28) u58 58),(R u108 Z2203 108),(R (R Z3236 u59 59) u64 64)⟩,⟨Z547,Z1518,Z2354,Z3465⟩,⟨Z795,Z1727,(R (R u114 Z2592 114) u122 122),Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3909,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),(R u101 Z1985 101),(R u121 Z3039 121)⟩,⟨⟨Z463,Z4107,Z463,Z463⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u108 Z2262 108),Z3297⟩,⟨Z612,Z1541,Z2379,Z3519⟩,⟨(R (R Z908 u17 17) u50 50),Z1782,Z2641,Z3742⟩⟩,⟨⟨⟨Z163,Z3937,Z163,Z163⟩,(R u85 Z1168 85),Z2046,(R u57 Z3124 57)⟩,⟨⟨Z484,Z4131,Z484,Z484⟩,(R Z1443 u91 91),(R u37 Z2281 37),Z3325⟩,⟨Z719,(R u15 Z1561 15),(R u15 Z2401 15),Z3579⟩,⟨(R u27 Z954 27),Z1825,Z2682,Z3789⟩⟩⟩,⟨⟨⟨⟨Z35,Z3861,Z35,Z35⟩,Z1020,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2850⟩,⟨⟨Z332,Z4025,Z332,Z332⟩,Z1235,(R (R Z2143 u44 44) u58 58),Z3199⟩,⟨(R u15 Z519 15),Z1503,Z2336,Z3420⟩,⟨(R u15 Z783 15),(R (R Z1632 u28 28) u64 64),(R u108 Z2474 108),Z3645⟩⟩,⟨⟨⟨Z87,Z3881,Z87,Z87⟩,(R u21 Z1077 21),(R u101 Z1941 101),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z415 1),Z4067,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1316,(R u108 Z2250 108),Z3247⟩,⟨Z566,Z1524,Z2362,Z3491⟩,⟨Z815,(R u114 Z1750 114),Z2604,Z3707⟩⟩,⟨⟨⟨Z146,Z3916,Z146,Z146⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z470,Z4113,Z470,Z470⟩,(R (R u27 Z1367 27) u59 59),(R u108 Z2266 108),Z3306⟩,⟨Z650,Z1545,(R u15 Z2386 15),Z3525⟩,⟨(R u114 Z924 114),(R Z1791 u33 33),Z2645,Z3758⟩⟩,⟨⟨⟨Z177,Z3944,Z177,Z177⟩,Z1187,(R u57 Z2067 57),(R u121 Z3138 121)⟩,⟨⟨Z495,Z4138,Z495,Z495⟩,(R u21 Z1452 21),(R u37 Z2290 37),Z3331⟩,⟨(R u15 Z727 15),(R u27 Z1566 27),Z2413,Z3602⟩,⟨Z969,(R Z1842 u44 44),(R u114 Z2689 114),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1037,(R u37 Z1908 37),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z360,Z4032,Z360,Z360⟩,(R u57 (R u27 Z1248 27) 57),Z2170,(R Z3209 u122 122)⟩,⟨(R u27 (R u15 Z524 15) 27),Z1510,Z2343,Z3436⟩,⟨(R u15 Z787 15),Z1653,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3654⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3895,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1083 21),(R u37 Z1961 37),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z440 65),Z4072,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1328,(R u108 Z2254 108),Z3260⟩,⟨(R (R Z588 u28 28) u44 44),Z1530,Z2369,Z3500⟩,⟨Z820,(R u114 Z1758 114),(R Z2615 u59 59),Z3715⟩⟩,⟨⟨⟨Z155,Z3923,Z155,Z155⟩,(R u21 Z1144 21),Z2016,(R u108 Z3097 108)⟩,⟨⟨Z474,(R (R Z4120 u56 56) u120 120),Z474,Z474⟩,Z1434,(R u108 Z2270 108),(R Z3315 u120 120)⟩,⟨Z678,Z1550,Z2390,Z3564⟩,⟨(R u114 Z929 114),Z1808,Z2656,Z3763⟩⟩,⟨⟨⟨Z184,Z3951,Z184,Z184⟩,Z1194,(R u57 Z2080 57),(R Z3155 u117 117)⟩,⟨⟨Z499,Z4151,Z499,Z499⟩,Z1470,(R u101 Z2307 101),Z3339⟩,⟨(R u15 Z740 15),(R u27 (R u15 Z1572 15) 27),Z2425,Z3614⟩,⟨(R (R Z988 u81 81) u91 91),(R u108 Z1849 108),(R (R (R Z2776 u50 50) u53 53) u56 56),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,Z995,(R u37 Z1873 37),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R Z271 u5 5),Z3959,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1216,(R u121 Z2106 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z507,(R (R Z4164 u56 56) u120 120),Z507,Z507⟩,(R u85 Z1487 85),(R u101 Z2322 101),Z3399⟩,⟨(R u15 Z749 15),(R (R Z1605 u79 79) u91 91),(R (R Z2456 u44 44) u64 64),Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1046 21),(R u101 Z1932 101),(R u57 Z2927 57)⟩,⟨⟨Z402,Z4040,Z402,Z402⟩,(R (R Z1282 u81 81) u91 91),(R (R Z2195 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u27 (R u15 Z531 15) 27),Z1515,Z2348,Z3449⟩,⟨Z792,Z1658,(R (R u114 Z2588 114) u122 122),Z3665⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3906,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1107 85),(R u37 Z1972 37),(R u121 Z3028 121)⟩,⟨⟨Z459,Z4103,Z459,Z459⟩,(R Z1339 u122 122),(R u108 Z2259 108),Z3293⟩,⟨(R u108 Z604 108),Z1538,Z2374,Z3512⟩,⟨Z894,Z1773,Z2630,Z3722⟩⟩,⟨⟨⟨Z160,Z3931,Z160,Z160⟩,(R u85 Z1159 85),(R Z2034 u56 56),(R u57 Z3112 57)⟩,⟨⟨Z479,Z4126,Z479,Z479⟩,Z1439,(R u108 Z2275 108),Z3321⟩,⟨Z695,(R u27 Z1558 27),(R u15 Z2398 15),Z3574⟩,⟨(R u27 Z944 27),Z1818,(R u114 Z2676 114),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1014 u28 28),(R u101 Z1889 101),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R Z296 u69 69),Z4022,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1225,(R (R Z2138 u44 44) u58 58),Z3188⟩,⟨Z516,Z1496,Z2332,Z3412⟩,⟨(R u15 Z780 15),(R (R Z1628 u28 28) u64 64),(R (R Z2461 u44 44) u64 64),Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R u121 Z2936 121)⟩,⟨⟨(R u1 Z408 1),Z4047,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1312 u28 28) u58 58),(R u108 Z2204 108),(R Z3237 u59 59)⟩,⟨(R (R Z559 u79 79) u91 91),Z1519,Z2358,Z3467⟩,⟨Z796,Z1730,(R (R u114 Z2593 114) u122 122),Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3911,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1112 85),(R u101 Z1986 101),Z3052⟩,⟨⟨Z465,(R (R Z4110 u56 56) u120 120),Z465,Z465⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u108 Z2263 108),Z3300⟩,⟨(R u15 Z619 15),Z1542,Z2382,Z3521⟩,⟨Z920,Z1785,Z2642,Z3746⟩⟩,⟨⟨⟨Z164,Z3938,Z164,Z164⟩,(R u85 Z1169 85),Z2048,(R Z3129 u53 53)⟩,⟨⟨Z486,Z4132,Z486,Z486⟩,(R Z1444 u91 91),(R u37 Z2284 37),Z3327⟩,⟨Z720,Z1562,(R u15 Z2402 15),Z3591⟩,⟨(R u27 Z956 27),Z1830,Z2683,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3862,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1023,Z1905,Z2851⟩,⟨⟨Z333,Z4027,Z333,Z333⟩,(R u57 (R u27 Z1239 27) 57),Z2152,(R Z3205 u122 122)⟩,⟨(R u27 Z520 27),Z1504,Z2340,Z3432⟩,⟨(R u15 Z784 15),Z1641,(R u108 Z2480 108),Z3649⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,(R u21 Z1078 21),Z1958,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z417 1),Z4068,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1319,(R u108 Z2251 108),Z3252⟩,⟨Z567,Z1525,Z2365,Z3495⟩,⟨Z816,(R u114 Z1752 114),Z2607,Z3708⟩⟩,⟨⟨⟨Z149,Z3917,Z149,Z149⟩,(R u21 Z1133 21),(R u101 Z1997 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z471,Z4114,Z471,Z471⟩,Z1431,(R u108 Z2267 108),Z3309⟩,⟨(R (R Z665 u69 69) u79 79),Z1546,Z2387,Z3545⟩,⟨(R u114 Z925 114),Z1797,Z2646,Z3759⟩⟩,⟨⟨⟨Z178,Z3946,Z178,Z178⟩,Z1188,(R u57 Z2070 57),(R u121 Z3143 121)⟩,⟨⟨Z496,Z4139,Z496,Z496⟩,(R u21 Z1456 21),(R u37 Z2291 37),Z3333⟩,⟨(R u15 Z730 15),(R u15 Z1569 15),Z2414,Z3603⟩,⟨Z972,(R Z1843 u44 44),Z2693,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1038,(R u37 Z1910 37),(R u57 Z2923 57)⟩,⟨⟨Z370,Z4033,Z370,Z370⟩,(R u57 (R u27 Z1251 27) 57),Z2188,(R Z3210 u122 122)⟩,⟨(R u15 Z525 15),Z1511,Z2344,Z3437⟩,⟨Z788,Z1654,(R u121 (R u114 Z2516 114) 121),Z3656⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3896,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1085 21),(R u37 Z1962 37),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4075 u56 56) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1331,(R u108 Z2255 108),Z3261⟩,⟨(R (R Z589 u28 28) u44 44),Z1532,Z2370,Z3501⟩,⟨Z821,(R Z1760 u97 97),(R Z2616 u59 59),Z3716⟩⟩,⟨⟨⟨Z156,Z3925,Z156,Z156⟩,(R u21 Z1145 21),Z2020,(R Z3100 u122 122)⟩,⟨⟨Z475,Z4121,Z475,Z475⟩,Z1435,(R u108 Z2271 108),(R Z3316 u120 120)⟩,⟨Z681,Z1553,(R u15 Z2391 15),Z3566⟩,⟨(R Z930 u81 81),Z1810,Z2657,Z3764⟩⟩,⟨⟨⟨Z186,Z3952,Z186,Z186⟩,Z1199,(R u121 Z2093 121),Z3158⟩,⟨⟨Z501,Z4152,Z501,Z501⟩,(R u85 Z1475 85),(R u101 Z2311 101),Z3341⟩,⟨(R u15 Z743 15),(R u15 Z1573 15),(R Z2430 u79 79),Z3615⟩,⟨Z989,(R u108 Z1853 108),(R u114 Z2796 114),Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3835,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1010 u28 28),(R u37 Z1875 37),Z2806⟩,⟨⟨Z284,Z3960,Z284,Z284⟩,Z1219,(R Z2112 u97 97),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z512,Z4165,Z512,Z512⟩,(R u85 Z1488 85),Z2325,Z3401⟩,⟨Z777,Z1606,(R Z2457 u44 44),Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨⟨Z403,Z4041,Z403,Z403⟩,Z1288,(R u108 Z2198 108),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u27 Z532 27),Z1516,Z2351,Z3458⟩,⟨Z793,Z1712,(R (R u114 Z2589 114) u122 122),Z3666⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3907,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1108 85),(R u37 Z1974 37),(R u121 Z3036 121)⟩,⟨⟨Z460,Z4104,Z460,Z460⟩,(R Z1340 u122 122),(R u108 Z2260 108),Z3294⟩,⟨(R u108 Z606 108),Z1539,Z2375,Z3515⟩,⟨Z897,Z1774,Z2636,Z3724⟩⟩,⟨⟨⟨Z161,Z3933,Z161,Z161⟩,(R u85 Z1166 85),(R Z2035 u56 56),(R u57 Z3117 57)⟩,⟨⟨Z480,(R (R Z4129 u56 56) u120 120),Z480,Z480⟩,Z1440,Z2276,Z3322⟩,⟨Z712,(R u27 (R u15 Z1559 15) 27),Z2399,Z3575⟩,⟨(R u27 Z945 27),Z1819,(R u114 Z2677 114),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1015 u28 28),(R u101 Z1891 101),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R Z298 u69 69),Z4023,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1230 u120 120),(R (R Z2140 u44 44) u58 58),Z3192⟩,⟨(R u15 Z517 15),Z1500,Z2333,Z3415⟩,⟨(R u15 Z781 15),(R (R Z1629 u28 28) u64 64),(R u108 Z2462 108),Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1938 101),(R u121 Z2937 121)⟩,⟨⟨(R u1 Z411 1),Z4048,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1314 u28 28) u58 58),(R u108 Z2205 108),Z3239⟩,⟨(R (R Z564 u79 79) u91 91),Z1520,Z2359,Z3488⟩,⟨Z797,(R (R Z1735 u33 33) u50 50),Z2594,Z3689⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3914 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u101 Z1987 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z466,Z4111,Z466,Z466⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u108 Z2264 108),Z3302⟩,⟨(R u15 Z621 15),Z1543,Z2383,Z3522⟩,⟨(R u114 Z922 114),(R Z1787 u33 33),Z2643,Z3749⟩⟩,⟨⟨⟨Z172,Z3939,Z172,Z172⟩,(R u85 Z1170 85),(R Z2058 u120 120),(R u121 Z3132 121)⟩,⟨⟨Z488,Z4134,Z488,Z488⟩,(R Z1445 u91 91),(R u37 Z2285 37),Z3328⟩,⟨Z722,(R u15 Z1563 15),Z2409,Z3598⟩,⟨(R Z959 u17 17),(R Z1839 u44 44),(R u114 Z2687 114),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1027,(R u37 Z1906 37),Z2852⟩,⟨⟨Z336,(R (R Z4030 u56 56) u120 120),Z336,Z336⟩,(R u57 Z1242 57),(R u108 Z2158 108),(R Z3206 u122 122)⟩,⟨Z521,Z1506,Z2341,Z3433⟩,⟨(R u15 Z785 15),Z1645,Z2485,Z3651⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z421 1),Z4069,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1322,(R u108 Z2252 108),Z3258⟩,⟨Z576,Z1527,Z2366,Z3496⟩,⟨Z817,(R u114 Z1754 114),Z2610,Z3710⟩⟩,⟨⟨⟨Z150,Z3918,Z150,Z150⟩,(R u21 Z1140 21),(R u101 Z1998 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z472,Z4115,Z472,Z472⟩,Z1432,(R u108 Z2268 108),(R Z3311 u120 120)⟩,⟨(R (R Z670 u69 69) u79 79),Z1547,Z2388,Z3546⟩,⟨Z926,Z1799,Z2647,Z3760⟩⟩,⟨⟨⟨Z181,Z3949,Z181,Z181⟩,Z1190,(R u57 Z2074 57),(R u121 Z3144 121)⟩,⟨⟨Z497,Z4140,Z497,Z497⟩,(R u21 Z1461 21),Z2299,Z3335⟩,⟨(R u15 Z731 15),(R u27 (R u15 Z1570 15) 27),Z2416,Z3604⟩,⟨Z981,(R Z1844 u44 44),(R Z2698 u120 120),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3870,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1039,(R u37 Z1911 37),(R u57 Z2924 57)⟩,⟨⟨Z377,Z4035,Z377,Z377⟩,(R u121 Z1268 121),(R (R Z2191 u44 44) u59 59),Z3211⟩,⟨(R u27 Z528 27),Z1512,Z2345,Z3439⟩,⟨Z789,Z1655,(R u114 Z2579 114),Z3658⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3900,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1103 85),(R u37 Z1969 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z449 65),Z4076,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1336 u122 122),(R u108 Z2256 108),Z3262⟩,⟨(R (R Z590 u28 28) u44 44),Z1533,Z2371,Z3505⟩,⟨Z822,Z1765,(R Z2618 u59 59),Z3718⟩⟩,⟨⟨⟨Z157,Z3928,Z157,Z157⟩,(R u85 Z1156 85),Z2022,Z3105⟩,⟨⟨Z476,Z4122,Z476,Z476⟩,Z1436,(R u108 Z2272 108),Z3317⟩,⟨Z683,(R u27 Z1554 27),(R u15 Z2392 15),Z3569⟩,⟨Z936,Z1811,Z2667,Z3765⟩⟩,⟨⟨⟨Z187,Z3954,Z187,Z187⟩,(R Z1205 u56 56),(R u121 Z2096 121),Z3167⟩,⟨⟨Z502,Z4153,Z502,Z502⟩,(R u85 Z1481 85),(R u101 Z2313 101),Z3351⟩,⟨(R u15 Z744 15),Z1583,Z2435,Z3616⟩,⟨Z990,(R u108 Z1855 108),(R u114 Z2797 114),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3840,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z1011 u28 28),(R u37 Z1879 37),Z2823⟩,⟨⟨Z287,Z4017,Z287,Z287⟩,Z1220,Z2117,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u15 Z513 15),Z4166,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u85 Z1490 85),Z2329,Z3408⟩,⟨(R u15 Z778 15),Z1608,(R (R Z2458 u44 44) u64 64),Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),(R u101 Z1935 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z404,Z4043,Z404,Z404⟩,(R (R Z1310 u28 28) u58 58),(R u108 Z2201 108),(R (R Z3234 u59 59) u64 64)⟩,⟨Z542,Z1517,Z2353,Z3460⟩,⟨Z794,Z1723,(R (R u114 Z2591 114) u122 122),Z3668⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3908,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1109 85),Z1983,(R u121 Z3037 121)⟩,⟨⟨Z462,Z4105,Z462,Z462⟩,(R u27 Z1358 27),(R u108 Z2261 108),Z3296⟩,⟨(R u108 Z609 108),Z1540,Z2377,Z3517⟩,⟨(R (R Z906 u17 17) u50 50),Z1775,Z2639,Z3735⟩⟩,⟨⟨⟨Z162,(R (R Z3936 u56 56) u120 120),Z162,Z162⟩,(R u85 Z1167 85),Z2042,(R u57 Z3118 57)⟩,⟨⟨Z481,Z4130,Z481,Z481⟩,(R Z1441 u91 91),(R u37 Z2278 37),Z3323⟩,⟨Z718,(R u27 Z1560 27),(R u15 Z2400 15),Z3578⟩,⟨Z946,Z1822,Z2681,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3860,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1017,(R u101 Z1895 101),Z2849⟩,⟨⟨Z300,Z4024,Z300,Z300⟩,(R Z1232 u120 120),(R (R Z2141 u44 44) u58 58),Z3198⟩,⟨(R u27 (R u15 Z518 15) 27),Z1501,Z2335,Z3417⟩,⟨(R u15 Z782 15),(R (R Z1631 u28 28) u64 64),(R u108 Z2473 108),Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R u101 Z1939 101),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z414 1),Z4049,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1315,Z2222,Z3242⟩,⟨Z565,Z1521,Z2361,Z3489⟩,⟨Z814,(R (R Z1737 u33 33) u50 50),Z2598,Z3691⟩⟩,⟨⟨⟨Z141,Z3915,Z141,Z141⟩,(R u21 Z1130 21),(R u101 Z1995 101),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z469,Z4112,Z469,Z469⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u108 Z2265 108),Z3303⟩,⟨(R Z643 u5 5),Z1544,Z2385,Z3524⟩,⟨Z923,(R Z1788 u33 33),Z2644,Z3756⟩⟩,⟨⟨⟨Z175,Z3943,Z175,Z175⟩,Z1182,Z2064,(R u121 Z3137 121)⟩,⟨⟨Z491,(R (R Z4137 u56 56) u120 120),Z491,Z491⟩,(R u21 Z1449 21),(R u37 Z2287 37),Z3329⟩,⟨Z723,(R u27 (R u15 Z1565 15) 27),Z2411,Z3601⟩,⟨Z968,(R Z1840 u44 44),(R u114 Z2688 114),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1036,(R u37 Z1907 37),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z353,Z4031,Z353,Z353⟩,(R u57 Z1245 57),(R Z2168 u122 122),(R Z3207 u122 122)⟩,⟨(R u27 Z522 27),Z1507,Z2342,Z3434⟩,⟨(R u15 Z786 15),Z1647,Z2488,Z3653⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1081 21),(R u37 Z1960 37),(R u121 Z2942 121)⟩,⟨⟨Z429,Z4070,Z429,Z429⟩,Z1325,(R u108 Z2253 108),Z3259⟩,⟨(R Z587 u44 44),Z1529,Z2367,Z3498⟩,⟨Z819,(R u114 Z1755 114),Z2613,Z3713⟩⟩,⟨⟨⟨Z151,Z3922,Z151,Z151⟩,(R u21 Z1142 21),Z2011,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z473,Z4117,Z473,Z473⟩,Z1433,(R u108 Z2269 108),(R Z3314 u120 120)⟩,⟨Z671,Z1548,(R u15 Z2389 15),Z3563⟩,⟨(R u114 Z927 114),Z1801,Z2655,Z3762⟩⟩,⟨⟨⟨Z183,Z3950,Z183,Z183⟩,Z1193,(R u57 Z2076 57),(R u121 Z3150 121)⟩,⟨⟨Z498,(R (R Z4150 u56 56) u120 120),Z498,Z498⟩,(R u21 Z1462 21),(R u101 Z2304 101),Z3337⟩,⟨(R u15 Z734 15),(R u27 Z1571 27),Z2420,Z3613⟩,⟨(R (R Z983 u81 81) u91 91),(R u108 Z1846 108),Z2753,Z3817⟩⟩⟩,⟨⟨⟨⟨Z61,Z3871,Z61,Z61⟩,Z1040,(R u37 Z1912 37),(R u57 Z2925 57)⟩,⟨⟨Z400,Z4038,Z400,Z400⟩,(R u121 Z1271 121),(R (R Z2193 u44 44) u59 59),Z3227⟩,⟨(R u27 (R u15 Z529 15) 27),Z1513,Z2346,Z3445⟩,⟨Z790,Z1656,(R u114 Z2580 114),Z3661⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3901,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1104 85),(R u37 Z1970 37),(R u121 Z3026 121)⟩,⟨⟨(R u65 Z450 65),Z4077,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1337 u122 122),(R u108 Z2257 108),Z3263⟩,⟨(R (R Z591 u28 28) u44 44),Z1536,Z2372,Z3509⟩,⟨Z823,Z1770,(R Z2619 u59 59),Z3719⟩⟩,⟨⟨⟨Z158,Z3929,Z158,Z158⟩,(R u85 Z1157 85),Z2026,(R u57 Z3106 57)⟩,⟨⟨Z477,Z4123,Z477,Z477⟩,Z1437,(R u108 Z2273 108),Z3318⟩,⟨Z684,(R u15 Z1556 15),Z2394,Z3570⟩,⟨(R u27 Z941 27),(R Z1813 u97 97),(R Z2671 u50 50),Z3767⟩⟩,⟨⟨⟨Z190,(R (R Z3957 u56 56) u120 120),Z190,Z190⟩,(R Z1206 u56 56),(R u121 Z2100 121),Z3168⟩,⟨⟨Z504,(R (R Z4162 u56 56) u120 120),Z504,Z504⟩,(R u85 Z1482 85),(R u101 Z2317 101),Z3352⟩,⟨(R u15 Z747 15),Z1588,Z2439,Z3618⟩,⟨Z992,(R u108 Z1859 108),(R u114 Z2798 114),Z3825⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
