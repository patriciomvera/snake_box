import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2614020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 53328528744465) (lf 126456722931776) (lf 53328528744465) (lf 53328528744465)) (lf 1564735) (lf 16846135515)) (node (node (lf 110510650499207) (lf 3506497) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447402149) (lf 17046683755) (lf 128104447402149) (lf 128104447402149)) (lf 127007486189767) (lf 1144036915530088654)) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (lf 35737416605737) (lf 15906513101) (lf 16712016073)) (node (node (lf 119307280507029) (lf 139648446742556) (lf 119307280507029) (lf 119307280507029)) (lf 12416622745) (lf 1531270608053633044) (lf 16712016057))) (node (node (node (lf 1409359877) (lf 3375385) (lf 1409359877) (lf 1409359877)) (node (lf 319523) (lf 1925187) (lf 319523) (lf 319523)) (lf 1441187619047702576) (lf 68725987057749)) (node (node (lf 7379454317793297612932) (lf 3260747) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 876603) (lf 57729796874309) (lf 1892579)) (node (node (lf 46732801122309) (lf 3441023) (lf 46732801122309) (lf 46732801122309)) (lf 12953460909) (lf 14027448519) (lf 2072813)) (node (node (lf 102814874558611) (lf 14362632278) (lf 102814874558611) (lf 102814874558611)) (lf 136901614182553) (lf 1540282755446358086) (lf 2072701))) (node (node (node (lf 13221798021) (lf 3227943) (lf 13221798021) (lf 13221798021)) (node (lf 99517145063557) (lf 138551887888456) (lf 99517145063557) (lf 99517145063557)) (lf 680003) (lf 139103053766813)) (node (node (lf 918828891648401540) (lf 3473751) (lf 918828891648401540) (lf 918828891648401540)) (lf 7315234853) (lf 8560262142083443769540) (lf 13208364209916567371814)) (node (node (lf 117108525670533) (lf 85772107743256) (lf 117108525670533) (lf 117108525670533)) (lf 12550824083) (lf 12396644407632502292496) (lf 16040911055)) (node (node (lf 8117288054694580748428) (lf 105564391079976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738222026805) (lf 119311441764553) (lf 17114718431))) (node (node (node (lf 13356032135) (lf 3211569) (lf 13356032135) (lf 13356032135)) (node (lf 15503532199) (lf 139652339056726) (lf 15503532199) (lf 15503532199)) (lf 13490495621) (lf 6510338135)) (node (node (lf 7674566190327676371080) (lf 3359079) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449485359) (lf 1925327) (lf 1908967)) (node (node (lf 10268893319) (lf 138548666662936) (lf 10268893319) (lf 10268893319)) (lf 828761849185206420) (lf 5839167571) (lf 1908945)) (node (node (lf 1318945) (lf 109963242962996) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 123709622395033) (lf 2072801)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 106113677893785) (lf 138551351017536) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956079) (lf 14967070875)) (node (node (lf 84122371432581) (lf 3293509) (lf 84122371432581) (lf 84122371432581)) (node (lf 101716168319113) (lf 139654889193596) (lf 101716168319113) (lf 101716168319113)) (lf 127007083520135) (lf 53332689952801)) (node (node (lf 29139004465171) (lf 3449251) (lf 29139004465171) (lf 29139004465171)) (lf 11215841098488869093392) (lf 15906611405) (lf 1925227)) (node (node (lf 119307280490633) (lf 12080930868) (lf 119307280490633) (lf 119307280490633)) (lf 16711688377) (lf 119311307530437) (lf 8523849851))) (node (node (node (lf 4630618117) (lf 3490073) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 2031811) (lf 1368227) (lf 1368227)) (lf 1441187618913386528) (lf 68725987057693)) (node (node (lf 24740957921293) (lf 3178833) (lf 24740957921293) (lf 24740957921293)) (lf 1532077) (lf 12101532530700077023300) (lf 15906660517)) (node (node (lf 99516071190675) (lf 85771570872336) (lf 99516071190675) (lf 99516071190675)) (lf 11879653521) (lf 16040714439) (lf 16980484269)) (node (node (lf 1286173) (lf 15436374118) (lf 1286173) (lf 1286173)) (lf 4094124059) (lf 119311441748167) (lf 14020088513050138345532))) (node (node (node (lf 4764803079) (lf 3408169) (lf 4764803079) (lf 4764803079)) (node (lf 11611185285) (lf 126458065109076) (lf 11611185285) (lf 11611185285)) (lf 1728707) (lf 123709890863261)) (node (node (lf 5301739535) (lf 3490139) (lf 5301739535) (lf 5301739535)) (lf 12685025453) (lf 8560262142083443769480) (lf 128108608413863)) (node (node (lf 7822122132367603810436) (lf 98966247473176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464594523139899412) (lf 14027448465) (lf 16040714415)) (node (node (lf 8117414157133615890572) (lf 116559507521576) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570860085) (lf 136904298930391) (lf 2089213))) (node (node (node (lf 40133852209159) (lf 3391797) (lf 40133852209159) (lf 40133852209159)) (node (lf 8486285992611741450374) (lf 16644833376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14295801989) (lf 69825364451415)) (node (node (lf 7674638256168252833928) (lf 3539303) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468943) (lf 1679437) (lf 16712016103)) (node (node (lf 14429642887) (lf 92369446043676) (lf 14429642887) (lf 14429642887)) (lf 12819308711) (lf 5839151123) (lf 1007699)) (node (node (lf 6509830173) (lf 126455917625396) (lf 6509830173) (lf 6509830173)) (lf 106115557138589) (lf 8265118743802991411352) (lf 2040001)))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 1204359) (lf 1204359)) (node (lf 106113677861009) (lf 14227767363) (lf 106113677861009) (lf 106113677861009)) (lf 12953575611) (lf 1810525)) (node (node (lf 110511187370117) (lf 3408201) (lf 110511187370117) (lf 110511187370117)) (lf 8560118005452542083208) (lf 7896134315035445444742) (lf 12986944728738600452128)) (node (node (lf 29139004497941) (lf 3391869) (lf 29139004497941) (lf 29139004497941)) (lf 11879702697) (lf 6376005711) (lf 1007723)) (node (node (lf 7969822186296669536392) (lf 1597475) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703129) (lf 121510330671253) (lf 8523833403))) (node (node (node (lf 9463472261) (lf 3326235) (lf 9463472261) (lf 9463472261)) (node (lf 29140078370853) (lf 17047249022) (lf 29140078370853) (lf 29140078370853)) (lf 12953575585) (lf 68725718491165)) (node (node (lf 86321394720901) (lf 3375445) (lf 86321394720901) (lf 86321394720901)) (lf 1925295) (lf 12101532530700077006856) (lf 129757943185572)) (node (node (lf 117110136283283) (lf 105562780467216) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 16040714383) (lf 1957999)) (node (node (lf 85837127663781805736230924) (lf 1925283) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12685107355) (lf 119311441649815) (lf 1139548160517701820))) (node (node (node (lf 9597689991) (lf 3522857) (lf 9597689991) (lf 9597689991)) (node (lf 56628003282983) (lf 138552693194836) (lf 56628003282983) (lf 56628003282983)) (lf 46734143692805) (lf 139103053652125)) (node (node (lf 113261375774854) (lf 3342685) (lf 113261375774854) (lf 113261375774854)) (lf 12684992653) (lf 745551) (lf 1071984270166999206)) (node (node (lf 47830433718291) (lf 109961363914776) (lf 47830433718291) (lf 47830433718291)) (lf 11363464594523139899412) (lf 15101206733) (lf 1958125)) (node (node (lf 6375858203) (lf 11275165736) (lf 6375858203) (lf 6375858203)) (lf 35738221912093) (lf 136903762043033) (lf 17114800353))) (node (node (node (lf 40133852209157) (lf 3359035) (lf 40133852209157) (lf 40133852209157)) (node (lf 10920940892388331929636) (lf 15772467302) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 56630151028807) (lf 8523604055)) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (lf 11745419407) (lf 5436448781) (lf 136904835915945)) (node (node (lf 13745439023113) (lf 109961632350236) (lf 13745439023113) (lf 13745439023113)) (lf 12819161239) (lf 14698602707) (lf 1666398938913718322)) (node (node (lf 4362346513) (lf 138550545711156) (lf 4362346513) (lf 4362346513)) (lf 139101174472861) (lf 1794139) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 3522833) (lf 1597587) (lf 1597587)) (node (lf 1008911880453062800) (lf 15033172035) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 17114325167) (lf 68725718605909)) (node (node (lf 110512261177481) (lf 3539273) (lf 110512261177481) (lf 110512261177481)) (lf 368675) (lf 57729259987013) (lf 15101272273)) (node (node (lf 46732801155093) (lf 3539325) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766697) (lf 7449731143) (lf 2056427)) (node (node (lf 1946378259) (lf 13423108168) (lf 1946378259) (lf 1946378259)) (lf 136901614280857) (lf 990909030104334484) (lf 17114816731))) (node (node (node (lf 11074117765) (lf 3359007) (lf 11074117765) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 126457259802696) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 7121298999747529801888) (lf 123709890978005)) (node (node (lf 112711552868493) (lf 3539285) (lf 112711552868493) (lf 112711552868493)) (lf 3288703013) (lf 114912455614601) (lf 1892455)) (node (node (lf 99516071190661) (lf 9664552976) (lf 99516071190661) (lf 99516071190661)) (lf 12550840499) (lf 53331750395977) (lf 69826438094895)) (node (node (lf 88521223348365) (lf 16912769148) (lf 88521223348365) (lf 88521223348365)) (lf 12550824091) (lf 972895731106496662) (lf 1720444884832075838))) (node (node (node (lf 11208351879) (lf 3260715) (lf 11208351879) (lf 11208351879)) (node (lf 11745435815) (lf 14362173526) (lf 11745435815) (lf 11745435815)) (lf 117111747322053) (lf 69825498701915)) (node (node (lf 97316510998665) (lf 3440993) (lf 97316510998665) (lf 97316510998665)) (lf 1433647) (lf 1794253) (lf 1908841)) (node (node (lf 5838659603) (lf 126454038577176) (lf 5838659603) (lf 5838659603)) (lf 101716973625493) (lf 123709085524113) (lf 1958065)) (node (node (lf 10551960966120767406094) (lf 139649252048936) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 68723570810909) (lf 136903762026697) (lf 17114603713))) (node (node (node (lf 40134926016521) (lf 3375425) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940892388331913224) (lf 2031723) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 56630687948871) (lf 140202833862871)) (node (node (lf 12013723795) (lf 3244399) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 7315628109) (lf 1908905)) (node (node (lf 1261021641035644936) (lf 10469859356) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 104465954029718) (lf 1744981) (lf 1859795)) (node (node (lf 53328528777241) (lf 109964048269376) (lf 53328528777241) (lf 53328528777241)) (lf 139100905906333) (lf 6376087635) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 53330676293657) (lf 12885778496) (lf 53330676293657) (lf 53330676293657)) (lf 4362592315) (lf 14832853147)) (node (node (lf 92919001325703) (lf 3522881) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104984289447) (lf 17047576702) (lf 128104984289447) (lf 128104984289447)) (lf 113812943986823) (lf 1843297)) (node (node (lf 15944596496403) (lf 3359091) (lf 15944596496403) (lf 15944596496403)) (lf 26941055115281) (lf 14832738501) (lf 16712016041)) (node (node (lf 119307817394327) (lf 11274616867) (lf 119307817394327) (lf 119307817394327)) (lf 16711622837) (lf 12544200348022960848916) (lf 16711884985))) (node (node (node (lf 2483101701) (lf 3408153) (lf 2483101701) (lf 2483101701)) (node (lf 417827) (lf 1597547) (lf 417827) (lf 417827)) (lf 1441187619047702560) (lf 53332555767837)) (node (node (lf 1155085) (lf 3293515) (lf 1155085) (lf 1155085)) (lf 10994736881380318609442) (lf 44535120437257) (lf 15638225093)) (node (node (lf 83418980732527781374738436) (lf 3506559) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879686289) (lf 14966989007) (lf 1941709)) (node (node (lf 120407060603027) (lf 15033172003) (lf 120407060603027) (lf 120407060603027)) (lf 9150449853405299277976) (lf 1540282755446358038) (lf 1711436586065690716))) (node (node (node (lf 1105927) (lf 3309863) (lf 1105927) (lf 1105927)) (node (lf 12148088997) (lf 139651399532616) (lf 12148088997) (lf 12148088997)) (lf 811075) (lf 123709890928845)) (node (node (lf 918828892453707908) (lf 3490135) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315365933) (lf 7969930299079227113608) (lf 13208337187768711561254)) (node (node (lf 117110136348821) (lf 10200834072) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 123709085573321) (lf 16040911023)) (node (node (lf 8117414157133615939732) (lf 11274838056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026781) (lf 136903762043093) (lf 17114718399))) (node (node (node (lf 1122313) (lf 3326257) (lf 1122313) (lf 1122313)) (node (lf 11745419399) (lf 126458870415456) (lf 11745419399) (lf 11745419399)) (lf 14295867589) (lf 69825498701903)) (node (node (lf 7674638247921714299016) (lf 3408231) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228243495) (lf 1794243) (lf 16712016103)) (node (node (lf 118207768879239) (lf 139648178307096) (lf 118207768879239) (lf 118207768879239)) (lf 846776247694688404) (lf 6107603027) (lf 1908913)) (node (node (lf 2214830105) (lf 116560312827956) (lf 2214830105) (lf 2214830105)) (lf 139100906021045) (lf 136904298930329) (lf 2072769)))) (node (node (node (node (lf 1204357) (lf 3358983) (lf 1204357) (lf 1204357)) (node (lf 123705863938201) (lf 139650862661696) (lf 123705863938201) (lf 123705863938201)) (lf 8523358271) (lf 14698569883)) (node (node (lf 92918464454789) (lf 3342661) (lf 92918464454789) (lf 92918464454789)) (lf 6789194545579406164104) (lf 127008023109831) (lf 1585320401457348688)) (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (lf 11215908654132681342992) (lf 8707854109071898083468) (lf 893035)) (node (node (lf 6789122479188201341064) (lf 12885426211) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416524441) (lf 117112149942421) (lf 8389615707))) (node (node (node (lf 2483200005) (lf 3522841) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 16912449603) (lf 1466531) (lf 1466531)) (lf 12953575613) (lf 68725718556749)) (node (node (lf 42333143965709) (lf 3211601) (lf 42333143965709) (lf 42333143965709)) (lf 1925293) (lf 12101424440460528091144) (lf 15235326117)) (node (node (lf 117108257235091) (lf 9663963152) (lf 117108257235091) (lf 117108257235091)) (lf 12953460881) (lf 13893165199) (lf 15906480301)) (node (node (lf 51129237069845) (lf 876579) (lf 51129237069845) (lf 51129237069845)) (lf 4228341787) (lf 119311441748119) (lf 1711436585126035516))) (node (node (node (lf 1543626759) (lf 3424553) (lf 1543626759) (lf 1543626759)) (node (lf 12148056197) (lf 14227955796) (lf 12148056197) (lf 12148056197)) (lf 1859779) (lf 139103053717709)) (node (node (lf 9961593105863934074886) (lf 3178845) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12684992677) (lf 8560262142083443753096) (lf 127008828350631)) (node (node (lf 7822230220957683957892) (lf 105563317338136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1387141674136125476) (lf 123709085556937) (lf 140203773452495)) (node (node (lf 4228128791) (lf 117659019165736) (lf 4228128791) (lf 4228128791)) (lf 35738221977645) (lf 123709622509721) (lf 17114833121))) (node (node (node (lf 40134925950983) (lf 3424565) (lf 40134925950983) (lf 40134925950983)) (node (lf 1384489) (lf 138553498501216) (lf 1384489) (lf 1384489)) (lf 7822338331541218279556) (lf 6376087639)) (node (node (lf 1543675923) (lf 3342697) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 5436448837) (lf 15638257865)) (node (node (lf 963853893275631750) (lf 98966515908636) (lf 963853893275631750) (lf 963853893275631750)) (lf 12819308695) (lf 14430150867) (lf 1007667)) (node (node (lf 2214797329) (lf 12080472116) (lf 2214797329) (lf 2214797329)) (lf 139101174472885) (lf 9150593986187843240088) (lf 1843393)))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 1335431) (lf 1335431)) (node (lf 123705863905425) (lf 14228676692) (lf 123705863905425) (lf 123705863905425)) (lf 12953575599) (lf 53332555817045)) (node (node (lf 110512261111941) (lf 3424585) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034123400) (lf 8486430125394151096454) (lf 1585320401457250336)) (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783057) (lf 7449747535) (lf 1941739)) (node (node (lf 7969822190145161576584) (lf 1335363) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184565) (lf 990910679573217476) (lf 17114833147))) (node (node (node (lf 10000343173) (lf 3440925) (lf 10000343173) (lf 10000343173)) (node (lf 24741763391493) (lf 116561655005256) (lf 24741763391493) (lf 24741763391493)) (lf 12953559225) (lf 105180088500219139439820828)) (node (node (lf 95117487743109) (lf 3391829) (lf 95117487743109) (lf 95117487743109)) (lf 1532067) (lf 114912455614661) (lf 127558517031076)) (node (node (lf 86321931657349) (lf 13087408144) (lf 86321931657349) (lf 86321931657349)) (lf 3557187603) (lf 1712209) (lf 69826438291535)) (node (node (lf 88521223397517) (lf 2031651) (lf 88521223397517) (lf 88521223397517)) (lf 16845873339) (lf 122609976533143) (lf 2089087))) (node (node (node (lf 10134560903) (lf 3162411) (lf 10134560903) (lf 10134560903)) (node (lf 56627600613383) (lf 139652204838996) (lf 56627600613383) (lf 56627600613383)) (lf 11953832472922519257092) (lf 9298167940976811278492)) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 12175328519692063703106) (lf 1044962122311188646)) (node (node (lf 1677910023) (lf 116558433779736) (lf 1677910023) (lf 1677910023)) (lf 1387141674136010772) (lf 123709085556881) (lf 16040960177)) (node (node (lf 4228046863) (lf 15771959336) (lf 4228046863) (lf 4228046863)) (lf 68723839311917) (lf 123709622493385) (lf 17114800321))) (node (node (node (lf 40134925950981) (lf 3391803) (lf 40134925950981) (lf 40134925950981)) (node (lf 89464347790445215167578120) (lf 16644882534) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 56630687899719) (lf 8523604047)) (node (node (lf 12013707411) (lf 3309933) (lf 12013707411) (lf 12013707411)) (lf 16040452263) (lf 6241755205) (lf 128108608430249)) (node (node (lf 10330320810210796666888) (lf 116558702215196) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104465954128038) (lf 14430134419) (lf 2056419)) (node (node (lf 6509830161) (lf 139650057355316) (lf 6509830161) (lf 6509830161)) (lf 103915996946589) (lf 6376104027) (lf 3195139)))) (node (node (node (node (lf 873787397950718084) (lf 3178773) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1008911880453030032) (lf 15033983072) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 1144019871287689390) (lf 51133398294557)) (node (node (lf 110512261243017) (lf 3162443) (lf 110512261243017) (lf 110512261243017)) (lf 483373) (lf 40136939708425) (lf 15101206689)) (node (node (lf 29139004465157) (lf 3359103) (lf 29139004465157) (lf 29139004465157)) (lf 97318390276241) (lf 7449862223) (lf 1941613)) (node (node (lf 3959660571) (lf 14227767331) (lf 3959660571) (lf 3959660571)) (lf 106115288604825) (lf 990910679573102740) (lf 17114816699))) (node (node (node (lf 13221601413) (lf 3522847) (lf 13221601413) (lf 13221601413)) (node (lf 99517413531813) (lf 13422649416) (lf 99517413531813) (lf 99517413531813)) (lf 1597507) (lf 123709890977949)) (node (node (lf 95118293049477) (lf 3359063) (lf 95118293049477) (lf 95118293049477)) (lf 4094042157) (lf 119310502125705) (lf 61029942616103)) (node (node (lf 117108257235077) (lf 16644177936) (lf 117108257235077) (lf 117108257235077)) (lf 12148170899) (lf 53331750395921) (lf 13503516619794991923246)) (node (node (lf 121508719763613) (lf 17046683683) (lf 121508719763613) (lf 121508719763613)) (lf 16845856923) (lf 999917878962077846) (lf 1720444884831944766))) (node (node (node (lf 13355835527) (lf 3309867) (lf 13355835527) (lf 13355835527)) (node (lf 96218610196615) (lf 15772336214) (lf 96218610196615) (lf 96218610196615)) (lf 13758963909) (lf 6510338139)) (node (node (lf 97317584773261) (lf 3490145) (lf 97317584773261) (lf 97317584773261)) (lf 3288719399) (lf 1925325) (lf 57731273269289)) (node (node (lf 5838659591) (lf 10201423896) (lf 5838659591) (lf 5838659591)) (lf 103915996881045) (lf 14027399313) (lf 1941737)) (node (node (lf 10551960982613844508694) (lf 105565196386356) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 95509714816837451367415836) (lf 119311307448473) (lf 2072825))) (node (node (node (lf 40134926082057) (lf 3408193) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824421) (lf 2031851) (lf 97318121824421) (lf 97318121824421)) (lf 56630687883271) (lf 140202699612375)) (node (node (lf 14161207443) (lf 3285391) (lf 14161207443) (lf 14161207443)) (lf 35737416622121) (lf 7315496973) (lf 16712016073)) (node (node (lf 1261025489527685128) (lf 15771861020) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 104465551376534) (lf 51132995510293) (lf 1859763)) (node (node (lf 53328528777233) (lf 116561118134336) (lf 53328528777233) (lf 53328528777233)) (lf 9298023808194401697964) (lf 6376087579) (lf 3260675))))) (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 53330676293649) (lf 15772155968) (lf 53330676293649) (lf 53330676293649)) (lf 69823350956091) (lf 14967070931)) (node (node (lf 110511187370119) (lf 3547567) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447402121) (lf 16913465468) (lf 128104447402121) (lf 128104447402121)) (lf 127008023060679) (lf 53332690051153)) (node (node (lf 29138736029715) (lf 3506547) (lf 29138736029715) (lf 29138736029715)) (lf 35737416605713) (lf 15906480325) (lf 15638012073)) (node (node (lf 119307280507017) (lf 11275624488) (lf 119307280507017) (lf 119307280507017)) (lf 12953526441) (lf 1531274456545656852) (lf 136904768684216))) (node (node (node (lf 4630585349) (lf 3424537) (lf 4630585349) (lf 4630585349)) (node (lf 811043) (lf 1925315) (lf 811043) (lf 811043)) (lf 11806208975238779502624) (lf 68725987057741)) (node (node (lf 15944059559941) (lf 3342667) (lf 15944059559941) (lf 15944059559941)) (lf 1433773) (lf 57729259970569) (lf 15638225061)) (node (node (lf 83418980840616371454885892) (lf 3539327) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 106114751733905) (lf 14027448463) (lf 1941677)) (node (node (lf 119859250954395) (lf 15033720928) (lf 119859250954395) (lf 119859250954395)) (lf 1531963) (lf 1540278906820018198) (lf 1711436586065690684))) (node (node (node (lf 1006706695) (lf 3326247) (lf 1006706695) (lf 1006706695)) (node (lf 11342749829) (lf 117661971955796) (lf 11342749829) (lf 11342749829)) (lf 1614019) (lf 139103322218709)) (node (node (lf 1140973575) (lf 3539287) (lf 1140973575) (lf 1140973575)) (lf 7315234829) (lf 8560226109437932765320) (lf 13208364209916567142438)) (node (node (lf 117110136283269) (lf 10939990040) (lf 117110136283269) (lf 117110136283269)) (lf 33538661834773) (lf 14027448521) (lf 17114718415)) (node (node (lf 8117414157133615939724) (lf 13087604776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723839311931) (lf 119311441764505) (lf 1148555359906676926))) (node (node (node (lf 13745036271623) (lf 3277107) (lf 13745036271623) (lf 13745036271623)) (node (lf 15503581351) (lf 15033262176) (lf 15503581351) (lf 15503581351)) (lf 117111747289221) (lf 6510338127)) (node (node (lf 7674638256168252850316) (lf 3424615) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228243471) (lf 1925339) (lf 15638257865)) (node (node (lf 14429659287) (lf 10469269532) (lf 14429659287) (lf 14429659287)) (lf 846777897163456660) (lf 5704933395) (lf 1071986469257216176)) (node (node (lf 2214830097) (lf 117659824472116) (lf 2214830097) (lf 2214830097)) (lf 139100906021021) (lf 136903761928345) (lf 16980385985)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 106113677893777) (lf 13422362691) (lf 106113677893777) (lf 106113677893777)) (lf 8523341883) (lf 16846119067)) (node (node (lf 110510650499205) (lf 3342663) (lf 110510650499205) (lf 110510650499205)) (lf 8560118009301034123428) (lf 118211393151111) (lf 12986944728738600452128)) (node (node (lf 46732801122323) (lf 3219847) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783081) (lf 1695823) (lf 909419)) (node (node (lf 7969714099905612644488) (lf 12886237248) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711622825) (lf 121510599237829) (lf 8389615675))) (node (node (node (lf 4630683653) (lf 3244315) (lf 4630683653) (lf 4630683653)) (node (lf 1859747) (lf 16913031292) (lf 1859747) (lf 1859747)) (lf 12953575609) (lf 51132995575837)) (node (node (lf 9887797121270329483268) (lf 3293521) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433763) (lf 12101532526851584983048) (lf 15637979301)) (node (node (lf 99516339626131) (lf 10939924496) (lf 99516339626131) (lf 99516339626131)) (lf 7084346957107568115856) (lf 16040845519) (lf 16980484301)) (node (node (lf 33537050976269) (lf 1925155) (lf 33537050976269) (lf 33537050976269)) (lf 94905178124558541550665754) (lf 122610110881991) (lf 16980599021))) (node (node (node (lf 4764917767) (lf 3457321) (lf 4764917767) (lf 4764917767)) (node (lf 6641602578041397330052) (lf 15772319828) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1613893) (lf 121510330736797)) (node (node (lf 96216999387271) (lf 3277149) (lf 96216999387271) (lf 96216999387271)) (lf 11611185293) (lf 647245) (lf 131407143297191)) (node (node (lf 1237015) (lf 10201096216) (lf 1237015) (lf 1237015)) (lf 1387141674136125460) (lf 14027432137) (lf 131407143362735)) (node (node (lf 4228079639) (lf 123156577386536) (lf 4228079639) (lf 4228079639)) (lf 35738221977629) (lf 136903762043081) (lf 17114833089))) (node (node (node (lf 13745036271621) (lf 3506485) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727649128487) (lf 139653010145376) (lf 57727649128487) (lf 57727649128487)) (lf 1630279) (lf 8523604059)) (node (node (lf 1812127763) (lf 3178861) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 6241787981) (lf 15638257833)) (node (node (lf 1253401) (lf 105563585773596) (lf 1253401) (lf 1253401)) (lf 12416508055) (lf 14698586323) (lf 811091)) (node (node (lf 4362346521) (lf 15772057652) (lf 4362346521) (lf 4362346521)) (lf 106115557073053) (lf 9150593986187843141784) (lf 1144052860462039232)))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 1597575) (lf 1597575)) (node (lf 123708011454617) (lf 14362001475) (lf 123708011454617) (lf 123708011454617)) (lf 17114341567) (lf 68725987057755)) (node (node (lf 92919001391241) (lf 3457353) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034107016) (lf 8486466157489704943750) (lf 1585320401323032608)) (node (node (lf 29138736029701) (lf 3441021) (lf 29138736029701) (lf 29138736029701)) (lf 12953460911) (lf 5436465167) (lf 1958123)) (node (node (lf 7969822190145161560200) (lf 1597603) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973658265) (lf 990910679573217428) (lf 16980599003))) (node (node (node (lf 11074084997) (lf 3490077) (lf 11074084997) (lf 11074084997)) (node (lf 29139809902597) (lf 117661166649416) (lf 29139809902597) (lf 29139809902597)) (lf 12953559201) (lf 105181121531399715726917660)) (node (node (lf 95118293082253) (lf 3424597) (lf 95118293082253) (lf 95118293082253)) (lf 1053944579064430754) (lf 119310502125765) (lf 129757540286628)) (node (node (lf 99516339658901) (lf 117657408552976) (lf 99516339658901) (lf 99516339658901)) (lf 11289668610479358230546) (lf 53331750412361) (lf 69826438291503)) (node (node (lf 103914654638235) (lf 2031779) (lf 103914654638235) (lf 103914654638235)) (lf 12819325083) (lf 999917878962176198) (lf 69826438225983))) (node (node (node (lf 11208302727) (lf 3195179) (lf 11208302727) (lf 11208302727)) (node (lf 10846892702916925472774) (lf 123159664394326) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 11953868501719538221060) (lf 1826911)) (node (node (lf 82209907356971112272592904) (lf 3375457) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 15906218125) (lf 1695949) (lf 1071984270166769830)) (node (node (lf 5838675991) (lf 117657945423896) (lf 5838675991) (lf 5838675991)) (lf 103915996995749) (lf 14027432081) (lf 1958121)) (node (node (lf 6375530511) (lf 16644374568) (lf 6375530511) (lf 6375530511)) (lf 68723839311901) (lf 136904298930389) (lf 2089185))) (node (node (node (lf 22541666230281) (lf 3277117) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920940888539839889416) (lf 138553901154406) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 47833655336967) (lf 123710025195735)) (node (node (lf 14161191059) (lf 3342701) (lf 14161191059) (lf 14161191059)) (lf 16040583343) (lf 7315497029) (lf 2040041)) (node (node (lf 10330320810210796666888) (lf 117658213859356) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104465954128022) (lf 14698569875) (lf 2056403)) (node (node (lf 6510092321) (lf 12885450816) (lf 6510092321) (lf 6510092321)) (lf 139100905971885) (lf 6241869907) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 15435874371) (lf 1335331) (lf 1335331)) (lf 1581121) (lf 68725718605853)) (node (node (lf 6198790635083801870468) (lf 3195211) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 385059) (lf 57729796874311) (lf 8302034753247350751392)) (node (node (lf 46731190509573) (lf 3383707) (lf 46731190509573) (lf 46731190509573)) (lf 11879686313) (lf 7449731087) (lf 68726792233005)) (node (node (lf 6107144219) (lf 14228414548) (lf 6107144219) (lf 6107144219)) (lf 136902151184553) (lf 1761367) (lf 16846119099))) (node (node (node (lf 11074183301) (lf 3227941) (lf 11074183301) (lf 11074183301)) (node (lf 95119098552453) (lf 15772221512) (lf 95119098552453) (lf 95119098552453)) (lf 565315) (lf 139103053766869)) (node (node (lf 112710479093893) (lf 3408215) (lf 112710479093893) (lf 112710479093893)) (lf 3288702989) (lf 119311039013061) (lf 61029808365639)) (node (node (lf 117110136316053) (lf 138548129792016) (lf 117110136316053) (lf 117110136316053)) (lf 1532083) (lf 53331750363153) (lf 13503584176538449985582)) (node (node (lf 121508719730829) (lf 17046986878) (lf 121508719730829) (lf 121508719730829)) (lf 9224227824150620029082) (lf 999917328870719638) (lf 1720444884026638398))) (node (node (node (lf 11208417415) (lf 3326251) (lf 11208417415) (lf 11208417415)) (node (lf 127005338443943) (lf 16644751446) (lf 127005338443943) (lf 127005338443943)) (lf 14295834821) (lf 53332690001999)) (node (node (lf 97317584773257) (lf 3514795) (lf 97317584773257) (lf 97317584773257)) (lf 4228259887) (lf 1695939) (lf 197919140266056)) (node (node (lf 10268893331) (lf 15771828248) (lf 10268893331) (lf 10268893331)) (lf 846777897163571364) (lf 15101206673) (lf 1941713)) (node (node (lf 10551960982613844508686) (lf 12080144436) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 106115557187765) (lf 136903762026649) (lf 16980582625))) (node (node (node (lf 79791760605864921497911300) (lf 3440961) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335525) (lf 16912449643) (lf 101716168335525) (lf 101716168335525)) (lf 98531217785703672605851654) (lf 140202699579599)) (node (node (lf 14161240211) (lf 3309935) (lf 14161240211) (lf 14161240211)) (lf 26941189333009) (lf 14027432133) (lf 16712016041)) (node (node (lf 1261025489527668744) (lf 16644276252) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12953526453) (lf 1531274456545771588) (lf 1728691)) (node (node (lf 53330676293661) (lf 117660629778496) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401632412) (lf 104576584825608357357961242) (lf 3293443))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521223381137) (lf 16644571200) (lf 88521223381137) (lf 88521223381137)) (lf 4362592303) (lf 16846151899)) (node (node (lf 110512261111943) (lf 3178821) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318121808009) (lf 17047683198) (lf 97318121808009) (lf 97318121808009)) (lf 118210990497927) (lf 53332690051105)) (node (node (lf 46730922074131) (lf 3252619) (lf 46730922074131) (lf 46730922074131)) (lf 35737416572945) (lf 13758931085) (lf 136904835670185)) (node (node (lf 101715094446217) (lf 12080021539) (lf 101715094446217) (lf 101715094446217)) (lf 12953526425) (lf 121510599237843) (lf 2056315))) (node (node (node (lf 1409392645) (lf 3473689) (lf 1409392645) (lf 1409392645)) (node (lf 1351843) (lf 2031683) (lf 1351843) (lf 1351843)) (lf 1441187619047604256) (lf 53332555702301)) (node (node (lf 24740152582149) (lf 3359055) (lf 24740152582149) (lf 24740152582149)) (lf 1417379) (lf 57729796874249) (lf 15906660549)) (node (node (lf 86321931657363) (lf 83572547584016) (lf 86321931657363) (lf 86321931657363)) (lf 12953460905) (lf 14966972615) (lf 16980484301)) (node (node (lf 119859250946194) (lf 15435874339) (lf 119859250946194) (lf 119859250946194)) (lf 4228358203) (lf 1540282755446259734) (lf 1711436586065559612))) (node (node (node (lf 1543577607) (lf 3375401) (lf 1543577607) (lf 1543577607)) (node (lf 12148121765) (lf 123159530176596) (lf 12148121765) (lf 12148121765)) (lf 1630403) (lf 123709890928797)) (node (node (lf 3154255887) (lf 3391835) (lf 3154255887) (lf 3154255887)) (lf 11879686309) (lf 8560262138234951729288) (lf 13208364209366475784230)) (node (node (lf 6641530511650192507012) (lf 92369177608216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661720085) (lf 15101206735) (lf 17114718383)) (node (node (lf 8117414155484147122316) (lf 109962437656616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 33539064504349) (lf 123709622509769) (lf 17114833145))) (node (node (node (lf 22541666164743) (lf 3375413) (lf 22541666164743) (lf 22541666164743)) (node (lf 15503515783) (lf 15772418144) (lf 15503515783) (lf 15503515783)) (lf 13758931077) (lf 8523620447)) (node (node (lf 7674638256168252850312) (lf 3457383) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449600047) (lf 1053962173398220994) (lf 15638257833)) (node (node (lf 14429642899) (lf 10940022812) (lf 14429642899) (lf 14429642899)) (lf 12416606375) (lf 6107619411) (lf 1007715)) (node (node (lf 4362346525) (lf 123157382692916) (lf 4362346525) (lf 4362346525)) (lf 106115557138605) (lf 9150593986187843240136) (lf 2040033)))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 1597573) (lf 1597573)) (node (lf 123705863938193) (lf 13423370312) (lf 123705863938193) (lf 123705863938193)) (lf 8523341871) (lf 9224371956933029675162)) (node (node (lf 92919001325701) (lf 3375433) (lf 92919001325701) (lf 92919001325701)) (lf 8560081976655523119240) (lf 127008023044231) (lf 1585320401457348640)) (node (node (lf 15944596496389) (lf 3375485) (lf 15944596496389) (lf 15944596496389)) (lf 97318524493969) (lf 5436465223) (lf 876643)) (node (node (lf 7969822190145161576596) (lf 548899) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16711622809) (lf 119311307415701) (lf 8523833435))) (node (node (node (lf 4630814725) (lf 3277083) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 17046683715) (lf 1351717) (lf 1351717)) (lf 12953575601) (lf 68725718556701)) (node (node (lf 9887797121271134789636) (lf 3342673) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1532079) (lf 12101532530700077023240) (lf 129757943185604)) (node (node (lf 117108525670547) (lf 98965710602256) (lf 117108525670547) (lf 117108525670547)) (lf 1466419) (lf 14966972559) (lf 16980484269)) (node (node (lf 85837127663781805736280084) (lf 1335403) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819341499) (lf 122610110881943) (lf 16980353213))) (node (node (node (lf 79187223900077411688054791) (lf 3506473) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1368103) (lf 16644735060) (lf 1368103) (lf 1368103)) (lf 46734412161093) (lf 139103053717661)) (node (node (lf 113811198713999) (lf 3293533) (lf 113811198713999) (lf 113811198713999)) (lf 15906218149) (lf 745549) (lf 1071984270166999238)) (node (node (lf 1677910035) (lf 13087473688) (lf 1677910035) (lf 1677910035)) (lf 1387137825643986964) (lf 114912724066449) (lf 9372022478413690945710)) (node (node (lf 6375563287) (lf 126455112319016) (lf 6375563287) (lf 6375563287)) (lf 68723839311925) (lf 119311441666201) (lf 2089209))) (node (node (node (lf 22541666164741) (lf 3522869) (lf 22541666164741) (lf 22541666164741)) (node (lf 10920688686960707141640) (lf 15435915366) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 47834058006599) (lf 69825364418639)) (node (node (lf 5570224147) (lf 3195245) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 7315529805) (lf 136904835915977)) (node (node (lf 18143619768341) (lf 13087506460) (lf 18143619768341) (lf 18143619768341)) (lf 12819259559) (lf 14295916691) (lf 679987)) (node (node (lf 6509830169) (lf 16644472884) (lf 6509830169) (lf 6509830169)) (lf 139101174472877) (lf 9150593986187708924056) (lf 3162371)))) (node (node (node (node (lf 1335443) (lf 3457297) (lf 1335443) (lf 1335443)) (node (lf 1008911880453062808) (lf 14362894422) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 17114325179) (lf 53332555816989)) (node (node (lf 110511187435657) (lf 3490121) (lf 110511187435657) (lf 110511187435657)) (lf 385069) (lf 1646665) (lf 15101305041)) (node (node (lf 46730922074117) (lf 3506557) (lf 46730922074117) (lf 46730922074117)) (lf 11879702673) (lf 6375989319) (lf 1925347)) (node (node (lf 1269787) (lf 13422362659) (lf 1269787) (lf 1269787)) (lf 136901614280873) (lf 972894631594852500) (lf 16980598971))) (node (node (node (lf 13221568645) (lf 3522845) (lf 13221568645) (lf 13221568645)) (node (lf 10773096719422698307588) (lf 123158724870216) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 12953526449) (lf 105181121517887267174711324)) (node (node (lf 112710479126669) (lf 3490133) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 119311039013063) (lf 129757942939812)) (node (node (lf 117108525703317) (lf 123154966773776) (lf 117108525703317) (lf 117108525703317)) (lf 1482931) (lf 53331750412305) (lf 61029808201775)) (node (node (lf 103914386186381) (lf 16912449571) (lf 103914386186381) (lf 103914386186381)) (lf 16845889723) (lf 999917878962176150) (lf 1720444884832075870))) (node (node (node (lf 13355786375) (lf 3244331) (lf 13355786375) (lf 13355786375)) (node (lf 10847144907794593103878) (lf 126458199326806) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 11953868503918561476612) (lf 53332690034775)) (node (node (lf 82209907429036952849072136) (lf 3408225) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8707709976289488437388) (lf 1679555) (lf 1071983720075411622)) (node (node (lf 47830433718279) (lf 123155503644696) (lf 47830433718279) (lf 47830433718279)) (lf 103916265447589) (lf 15101206729) (lf 1958097)) (node (node (lf 6375858199) (lf 138549740404776) (lf 6375858199) (lf 6375858199)) (lf 68723570810925) (lf 123709622493337) (lf 2089153))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 40133852274697) (lf 40133852274697)) (node (lf 10920940892388331929608) (lf 139653412798566) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 56629748359175) (lf 123710025162959)) (node (node (lf 10403111059) (lf 3211631) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715618958) (lf 5167947789) (lf 1908937)) (node (node (lf 1261025489527685140) (lf 123155772080156) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 101167016493206) (lf 8043744303020015894674) (lf 2056371)) (node (node (lf 35736342732825) (lf 13087801408) (lf 35736342732825) (lf 35736342732825)) (lf 139100905971869) (lf 6241869851) (lf 3227907)))) (node (node (node (node (lf 872488965) (lf 3326229) (lf 872488965) (lf 872488965)) (node (lf 303139) (lf 15436636262) (lf 303139) (lf 303139)) (lf 35738356260897) (lf 53332555767885)) (node (node (lf 7379454313395251101828) (lf 3244363) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 876591) (lf 44535120453641) (lf 1859683)) (node (node (lf 46732801187861) (lf 3408255) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766673) (lf 100949364644900102929432590) (lf 1639370194860736556)) (node (node (lf 10404369013426366930962) (lf 14362001443) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136902151184537) (lf 52232641372183) (lf 9372081034554964132026))) (node (node (node (lf 13221666949) (lf 3309861) (lf 13221666949) (lf 13221666949)) (node (lf 11611218085) (lf 16644636744) (lf 11611218085) (lf 11611218085)) (lf 581699) (lf 121510733455517)) (node (node (lf 112711552966797) (lf 3424599) (lf 112711552966797) (lf 112711552966797)) (lf 7315267629) (lf 119310502109321) (lf 13208364209916567371846)) (node (node (lf 99516339626117) (lf 139647641436176) (lf 99516339626117) (lf 99516339626117)) (lf 1466515) (lf 12396576851988690042896) (lf 17114718439)) (node (node (lf 6936696433977169445004) (lf 98967321215016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1548349) (lf 123709622509781) (lf 17114816703))) (node (node (node (lf 13355901063) (lf 3178801) (lf 13355901063) (lf 13355901063)) (node (lf 11342766215) (lf 138552827412566) (lf 11342766215) (lf 11342766215)) (lf 117111478853765) (lf 69825498701911)) (node (node (lf 6493974569610265067656) (lf 3539297) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719375) (lf 1794255) (lf 1621353597059530792)) (node (node (lf 118207768879251) (lf 16644243480) (lf 118207768879251) (lf 118207768879251)) (lf 846777897163571348) (lf 1728595) (lf 1941681)) (node (node (lf 10551960982613844475918) (lf 13087703092) (lf 10551960982613844475918) (lf 10551960982613844475918)) (lf 106115557187741) (lf 136904298930377) (lf 16980582593))) (node (node (node (lf 84122371432583) (lf 3473729) (lf 84122371432583) (lf 84122371432583)) (node (lf 92919941079177) (lf 16913358972) (lf 92919941079177) (lf 92919941079177)) (lf 118211393167559) (lf 1144037465621479630)) (node (node (lf 7748434236364146507923) (lf 3342703) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622097) (lf 14832771277) (lf 15638012073)) (node (node (lf 84122774184073) (lf 138548935098396) (lf 84122774184073) (lf 84122774184073)) (lf 12416622761) (lf 1531274456545771540) (lf 137454121795762)) (node (node (lf 35736342700049) (lf 123158187999296) (lf 35736342700049) (lf 35736342700049)) (lf 9298010295745849426076) (lf 14967087323) (lf 3326211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1682545c4730b41 0x25f2546c4790cba 0xefc1e687b10c9e 0x2a4648488d8951f) (w 0x2a563478a93904a 0x2a5e08c862102ee 0x1eea54cc33706e9 0x15842d14a9b8f12)) (q (w 0xb2c16681be953b 0x1e8c3b4857c953f 0x2a8e3b487ba9543 0x208440688bb0b4d) (w 0x1984553c17b154b 0x30628380c09553 0xd32555c6610b4d 0xe441af4aad8232))) (q (q (w 0x19f42da4aaf87d2 0x2ace48e88ba9563 0x12b42d38ab5911e 0x244255bc4730db6) (w 0x2aee46b8ab99226 0x2afe3478abd8f46 0x2b062838503038d 0x2b0e033806f000d)) (q (w 0xd8a562c77b0da1 0xec40d34ac78486 0x2082564c1c10392 0x2b362d18acb9566) (w 0x6a567c76f0b45 0x164c2ca803f025e 0x2b4e3ba859495a3 0x6a56ac5610afd)))) (q (q (q (w 0x246a56bc1290272 0x2b6e4878ad9923a 0x1e2433887a70f76 0x19dc23f85ba95bb) (w 0x51422f859695bf 0x2b8e088834c95c3 0x2aaa572c76f079a 0xe844e04ae782aa)) (q (w 0x1f1c4f94ae9940e 0x278a575c9ef13e2 0x2bb64f789e10bb2 0x281c4fc85d913f5) (w 0x17742f28a3295df 0x28fc2ed8a4e95e3 0x17644a94af195e2 0x2bce578895f12a2))) (q (q (w 0x2bd62f285e3146d 0x2bd453485e1147d 0x25442ef895695eb 0x165257bcaf512be) (w 0x24744584af9827a 0x20ca57ec8bb15f7 0xd240d8886b1212 0x2bfe489887a8693)) (q (w 0x28221cfc39f15d1 0x282a580c7d30f8e 0x2c065808a890fbe 0x2752581c90d1139) (w 0xe7e574839f0736 0x246c574c91d11a9 0x1602583c693160b 0x1dc2584c5a115fa))))) (q (q (q (q (w 0x2752481c80d1206 0x21aa585c3950732 0x1f345034b0d9212 0x2c065808a85150e) (w 0x235c587c9131165 0x2c4e39086ae9623 0x22ea58ac6ff0d5d 0x2c5e3468ae995d2)) (q (w 0x219a58ccae90b41 0x237446d4b1b901a 0x1a4c58fc881163b 0x2c8e57f88689643) (w 0xd3a592cb1d0d21 0x16e2593c80310d2 0xe744af4b29890a 0xe761cf89471296))) (q (q (w 0x20cc595c9091169 0x1eda596c1b10b06 0x245c3d34b2f8ed2 0x2cce48988d69663) (w 0x27ba59ac4590b25 0x2c2e58589bf0742 0x21e259bc4870b75 0x24744874b39923a)) (q (w 0x25ac09e89729677 0xc6618c82b4967b 0x26fa59fc4590b35 0x293a5a0c9c9027a) (w 0x20d25a1c9ef027a 0x234c4514b45900e 0x2d1e15184d310b6 0x2d2638a87470569)))) (q (q (q (w 0x6a5a5c25f06ed 0x1c1c3c24b4d8262 0x2d46243801a969f 0xdd25a9c23b06c9) (w 0x200442e4b558802 0x15ac2ca485d8546 0x2d6612f837896af 0x2cf409a813713c5)) (q (w 0x2d6e3278594967b 0x2d7631f864d09cd 0x21a25afc2c70569 0x28a400d4b619226) (w 0x23744364a29936a 0xd3c5b2c8b716c7 0x179452e4b678b02 0x174451a4b698b9e))) (q (q (w 0xd7a5b4cb69147e 0x9641bc4b6b87ee 0x2dbe20b82b496db 0x109c5b8cb391235) (w 0x2dd6591842896e7 0x2d425bbc8dd116d 0x8a41484b51888e 0x19d459b4b79844e)) (q (w 0x2dee48e88e0966f 0xdda5bec78f0f75 0x1dbc2c04b7f8efa 0x216e42d82a29703) (w 0x139a5c1c5290e9d 0x183a5c2c5ff0a06 0x6c2307c5750346 0x8ac1bb4b878c52)))))) (q (q (q (q (q (w 0xcdc5b54b898452 0x3e4234801a96d7 0x140c27386010efe 0x28f411485950b2e) (w 0xfc01e86b29717 0x16dc5c580f10036 0x24525c5c56b0452 0x2e3e1a68b8d961a)) (q (w 0x44431483d90f4e 0x2d765ae8ad09723 0x2d325c9cb8d0f4d 0x140c3574b4d828a) (w 0x28f42ff84e70a12 0x181c23184e6972b 0xfc00d80f30efe 0x2e2c5ca85950b26))) (q (q (w 0x28f42488a330ad6 0x1b240308229088e 0x18a43d34b8b8d96 0x15b428484e6972b) (w 0x93401e85970b36 0x1abc359827d059e 0x1e1452d822908ba 0x11640a0859a972f)) (q (w 0x15bc273801b0c9a 0x2cfa5cccb5d0ada 0x11742cb4b9b8c9a 0x2e7e04b8192973b) (w 0x16525d0c6110f4d 0x1e925c2c597170a 0x14043574adb95b6 0xe0c4a44ba389fa)))) (q (q (q (w 0x1c8c3b24ba5871e 0x10a434882f90a66 0x2444401887b11ae 0x181c3c387a709ce) (w 0x1dfc0fe86290caa 0xdb41b389410b6e 0x25744b08b5d079e 0x2e94114856b071e)) (q (w 0x2ea62318592974f 0x10e25d5c8790845 0x24425d6c2ef05d6 0x2ebe2118aff95fe) (w 0x21f25d8c1330329 0x1aca5d9c84b1212 0x2ede1178bb588ba 0x2ee62cd803d1769))) (q (q (w 0x25825ddc79d0efd 0x184432583531726 0x2ef62cb85930202 0x11645dfc54d0995) (w 0x18a45c9834a9783 0xd45da4bc387b2 0x2f1e2ec8bc1178b 0x17645e4c3830f09)) (q (w 0x1dfc3c38bbc9797 0x2edc5e3801b0ade 0xe241b3894b079a 0x184114844708b2) (w 0x2ede4a485d90f0a 0x16845dec76f0699 0x203440288bb10d6 0x197c3d3890f122a))))) (q (q (q (q (w 0x258c1ec86290202 0x18043cc89610b2a 0x2f1e2b687870f2a 0x2f1c5e6c3670efd) (w 0x25245db84e70ada 0x1e145cc89411796 0x121424085d912aa 0x184114846d088e)) (q (w 0x2ede4ae86cb0d92 0x1a3c31487db12c1 0x168445d880d11aa 0x1f140fe89630cbe) (w 0x157c1c483691296 0x2f1e3c2846d179a 0xf644a587df12c1 0x19842d04bcb879a))) (q (q (w 0x21ac1a6876f179f 0x245440688051176 0x16543d38101121e 0x1f6c4b086530c52) (w 0x149c5e387750f0e 0x111c2ce849109be 0x6a4030868308da 0x3c400d4bc79796)) (q (w 0x164c2ca85b7007e 0x2f2e2b586010c0e 0x122c2b584e7179a 0x8a42238bc712aa) (w 0x257436586cd00c2 0x25243648785176e 0x2e9c3258ba8978f 0x13543c283891296)))) (q (q (q (w 0x2f1c26a84910ad6 0x1b2c3668061088e 0x1a3a5d3c6c9176e 0x258c32f8bc783ea) (w 0x244440188d70f9e 0xe244a583cf0f4e 0x1844327895512c2 0x1e1c5ae8ad10916)) (q (w 0x18411484470eea 0x2524364878512ba 0x23da5d3cba71282 0x2c0e39d84d31606) (w 0x189430a8bcd8812 0x24843d38a9b0f6e 0x22fc4068805121e 0x197c3c485a11176))) (q (q (w 0x143429387c512c6 0x157c2b589550922 0xf3c1b483670efe 0x256c030846d088e) (w 0x2f464a48961129a 0x111c248856b16b9 0x2f425e9c0610452 0x1ae41c4894b0fb6)) (q (w 0x1b243c286cb0d9a 0x1ac25d3cbb7174e 0x242445f4bd1845e 0x2e9a5ebc92117ab) (w 0x2e9e36487850706 0x7d45ecc40b084d 0x2f76484889297b7 0x2f862578bdf91b2))))))) (q (q (q (q (q (q (w 0x103c1514be38d26 0x241c3fb4be5881a 0x2fa6003885717cf 0x2fae38d844d0d5d) (w 0x212a5f6c3f50569 0xf8c5f64bef9212 0x2fc60fa869297db 0x246c5f9c40b1535)) (q (w 0x11b4254888f101a 0x2fca5fac9550cbe 0x227a5f9c65f1242 0x134c0038be797ce) (w 0x1cc2b380ef17ef 0x12b42d085a700d6 0x2fcc4028893117e 0x250c2368bf50a72))) (q (q (w 0x255432f894d12b6 0x1edc204873a97eb 0x1a5fcc7891536 0x2fee4a6894302b6) (w 0x9d25fec71b0f49 0x1fe43fb8bfb005e 0x159c07784d3113e 0x212c45f85a10b4e)) (q (w 0x14e42518bf3100a 0x197c4a6895b049e 0x2f745f94bff92c2 0x1e8a600c025095e) (w 0x13cc27a880d121e 0x227c5fc84d31236 0x1fdc3fa87f911ee 0x159c0778bfb0fe6)))) (q (q (q (w 0x25843c4894d12b6 0x22fc4028bf29807 0x168460185a6980b 0x2fd45ff8c01180a) (w 0x25844aa865f08da 0x2014425826e97eb 0xc1c102869311b2 0x30c0d980fe97ff)) (q (w 0x39c07181310676 0x7400d80a1049a 0x5345ff89271806 0x1c943af822f0abe) (w 0x1abc35985a10b4e 0x111c22684a5180a 0x184127822908da 0x25444a389610cbe))) (q (q (w 0x2fe40fa8b068367 0x1c3f987f511ee 0x129407785a0894b 0x12ac2d3806b00e6) (w 0x2fcc4028893117e 0x256c4a1846d0366 0x258432f8951129a 0xedc3cf40ef928e)) (q (w 0x6ce19f877f06ea 0x1fdc5fd801d0036 0x534269889f0ff2 0x169c2af85670ad2) (w 0x2fcc40288bf0b42 0x251c5fa80ef0a72 0x256c4ae822908da 0x137c26a8951129a))))) (q (q (q (q (w 0x1244290852b0a1a 0x197c3d98061088e 0x252c130896112aa 0x1e0c35c87e90fb6) (w 0x1b2c5db8ba70b86 0x2af434540ef8d92 0x200c48887a6894b 0x249e55d87a69127)) (q (w 0x2f9c2694abd8d2a 0x2ede19b8360974f 0x3bc5f3c7cf12c5 0x2fce32f85a081df) (w 0x1e8a5fac71b0d5d 0x22c4487857d17d6 0x1e242d088bb101a 0x2fae31085610cbe))) (q (q (w 0x2fee45989131121 0x254c4b08beb17cd 0x1b2c36487db08da 0x91c1ae4beb81de) (w 0xf941fc82b497ff 0x300612186b087cb 0x1eea601c2f101a1 0x199c3498c05960a)) (q (w 0x1ffa603c40b03ea 0xcec07f47ff9002 0x1ac43af82949003 0x2fe2604c3970486) (w 0x22743fa88f70cce 0x1ae42be856309a6 0x252c310894d12b6 0x247c3e789630fd2)))) (q (q (q (w 0x2fe6096801a8feb 0x250419b835f027e 0xf3c1ea8949174a 0xcf43bf4c0b877e) (w 0xad42b8879d181b 0x1abc391872509ce 0x1fd2607c95d089a 0x244440185390a6a)) (q (w 0x1e9c48a8805116a 0x1e243f4894b1816 0x1fd631087cf12c6 0x303c3fa81f50d29) (w 0x1e9c488880311ae 0x18411484471816 0x255424586cb0d92 0x2fac07789530c42))) (q (q (w 0x258c3c487e91296 0x9943ed89610f9e 0x2fae559890e8feb 0x114a605c8dd1185) (w 0x226c443c7f1110e 0xcf415a4c0f89a6 0x1e9c20f8a9a9823 0x235448789210d1e)) (q (w 0x22ec45f880d100a 0x1e24310841f8b42 0x252c4b189610cbe 0x15843f487cf0fb6) (w 0x1fd44a8848512aa 0x3be077895308da 0x18843c48561083d 0x1fd611786b2883f)))))) (q (q (q (q (q (w 0x2fc640688d517e1 0x304e311811f0afd 0x1eea60acbf50f45 0x305e406891b0cce) (w 0x21a260cc7890f4d 0x2aec34a4b339666 0x1a3c58f84229837 0x2c6658c868e983b)) (q (w 0x1e8a60fcb110d1d 0x15fc45a8805122a 0x308e5d787a69843 0xd34591cb230845) (w 0x309e493868e984b 0x2b9c614cae90d1d 0x1e6c15a4c2b83de 0x30b657f87a48f37))) (q (q (w 0x2b9a617c3cf0852 0x2aa2618c80d1176 0x30ce0f78aa982aa 0x26fc554c07b1551) (w 0x225e46e8896986b 0x2aa45214c37909e 0x21a45e8834a9873 0x10a438d887b1006)) (q (w 0x20aa61dc3cf185e 0x30f60be882b9012 0x245261fc0d101cd 0x1e8c2c28c419656) (w 0x1ac4359871b089a 0x1e9c3b4857e9887 0x201c48a88b7188b 0x201e435886d100a)))) (q (q (q (w 0x22de3fc87f7000d 0x1dac623c22f1885 0xf3c403834d06a6 0x22d42bf4c498c42) (w 0xd3448a876f100a 0x5f2625c8070f4e 0x8bc35b4c4d9046 0x311c1a74c4f8e36)) (q (w 0x1e8c48a880510d6 0x21ae3c4862117ea 0x15842bf8afd17e5 0x314628486ae988f) (w 0x22cc1a7876f0afd 0x2a540be4c5390d2 0x31561c189f2952b 0x5ea62bc6670d1d))) (q (q (w 0x13f42354c5980ea 0x316e35887650082 0x139c62ec5711775 0x1c4c3928723056a) (w 0x316e62d86ae98bf 0x8a4132836718be 0x1041264c618af2 0x1ac43578383058e)) (q (w 0x31861148c610ebe 0x318e08c83cf1895 0x1d92632c85d11fd 0x31a62998c678e36) (w 0x1b34364844718c1 0x98424584850d96 0x31ae27a87a298c3 0x226c3f888ed0e3d))))) (q (q (q (q (w 0x14cc3b24c6d89a6 0x25a403d897098df 0x994608837498e3 0xdbc62f4c738452) (w 0x1c94114826518e6 0x136c0d9436f8e26 0x10400d846b09b2 0xdbc63ac6af0d62)) (q (w 0x1e142d885a918ef 0x1b240308229088e 0x15e424584850d96 0x161263cc7b30f42) (w 0xcdc1ae4c7b8202 0x2a46548884a98fb 0xcf463fc3b70efd 0x99411482b518e6))) (q (q (w 0x214640488509903 0x31e2641c33b0035 0x16a463a4c6198c2 0x31d622387850b62) (w 0xa8a404c80910dd 0x92c641486f97d2 0x1e8a5f4c36506be 0x91c63e4c798e36)) (q (w 0xdc282846a9907 0x90c60486b10d66 0x8a41c18c749813 0xe0c5db4c7580c2) (w 0x31d63e78c74990b 0x5ec080814d01fd 0x139c101860d02fa 0x1ec3f487231416)))) (q (q (q (w 0x208c3e78a4313b2 0x1e1c3d189111006 0x6c2b9833b0efe 0x18411484470496) (w 0x3212643c71b0e26 0x1acc282846b007e 0x111c63a8c09190e 0x1fa45054c098f42)) (q (w 0x27cc08c8c4918eb 0x321e403834c9893 0xf3c08c8c898ed6 0x27044df8c6398c6) (w 0x30243e78c489917 0x3bc36586c918c2 0x188424584850af2 0x312642b82a29813))) (q (q (w 0x243c2bf87690f45 0x1dbc6104c619162 0x1ec2564c8d8ed6 0x324644f84d2991f) (w 0xad21eec3dd0569 0x25b4649c3f307c2 0x1da43d34c95940a 0x22cc488857d192f)) (q (w 0x1f6c5444c999006 0x1c843584c9b8f9e 0x21a44898822993b 0x22cc5c0834e993f) (w 0x328e4018ca190d2 0x282652c03d06bd 0xb2c1af4ca7806a 0x32ae1238c809953)))))))) (q (q (q (q (q (q (q (w 0x2252656c119069d 0x32be41388959202 0x31f2658c0b10391 0x1cbc3d84cb38706) (w 0x32de43e8426996b 0x5f465cca930d29 0x32f61c18a989977 0x160265fc72f0d61)) (q (w 0x7e44b64cc1889a 0x1dac3dd4cc38406 0x331e5878822998b 0x1a664c61f0af9) (w 0x1ac23f8c7f10fde 0x111c650822f18be 0x317c3574ccb8232 0x208c4018ccb089a))) (q (q (w 0xd9c4f8811902fa 0x1ec11484470706 0x16a41148c769997 0x332c2d4c7850b62) (w 0x80c130826513ae 0x1b2c3648061088e 0x326c3d9848b0af2 0x282263bc4851482)) (q (w 0x1f6c63b8ccb8fd2 0x2fe2604c0ef1812 0x324c659835f007a 0x32aa5fcc3370706) (w 0xf400d80f501e2 0xcdc3658cb306be 0x8a40308a7f0706 0x3ec3bf4c77888e)))) (q (q (q (w 0xad41d783b3197a 0x1acc12582470036 0x1e142f484b518ee 0x111c1328383066e) (w 0x1b2403082290d06 0x29fc60485790d96 0x2136480884c98ef 0x2fcc64d4cab904e)) (q (w 0x221c3f74ccd88da 0x54430f87ef800e 0x221e03d806700de 0x5da667c1510fdd) (w 0x314c650817d110e 0x22f440688031042 0x28241018ccd1176 0x26dc130838913ae))) (q (q (w 0x221e08c85611456 0x11342c08c311161 0x1b2c364846d0d66 0x221c11781190ac2) (w 0x302452f8c7713e2 0x1bc667488781de 0x5f40bb858100ce 0x4642b088211162)) (q (w 0x2b9a650c61f0406 0x32846294ccd88da 0x22ec45e880d1006 0x9844eb87f5199a) (w 0x17a425a84971996 0x27c408c88870f0a 0x1b2c364868318ee 0x302452f857901de))))) (q (q (q (q (w 0x1a3a443ca2b136e 0x7e43474c538c46 0x107e32f841e98ef 0x30aa650c14d0b4d) (w 0x1c643cd4c2b8cc2 0x15843108b188f37 0x15fc6638176999f 0x334e663857e99a3)) (q (w 0x335610f82231959 0x335e310846d1855 0x12d45fa8c8d10d5 0x1a0c1c487850bd2) (w 0x4642bc86cb0d92 0x318c4fe87d314c2 0x3bc6048cd70c42 0x10c42178c3e8fa7))) (q (q (w 0x27f41ea8422885f 0x32f449a8401085e 0x5dc0be814d00ea 0x3052217c82310f6) (w 0x22cc488857f0ed2 0x120425a842f1006 0x17a425b84bb03f2 0x2fe44e5878512ea)) (q (w 0x111c13082650706 0x1b2403082290d06 0x296c31085790d96 0x221c66b87d313ca) (w 0x2fe2217c0ef1812 0x25d425bc22904ca 0x1f4c4f2842f0226 0x1842238cd714b6)))) (q (q (q (w 0x10be4438c0901de 0x1a3a3e9c119188d 0x2424412486b83ae 0x2fca49ac87d110f) (w 0x10ba5fac65f1852 0x15845f9442f8fb6 0x30265738a6097f3 0x5da60ac38913f9)) (q (w 0x10146324c3f82aa 0x1edc3dd82e70e76 0x335e038817c991b 0x10a459ccb391175) (w 0xad43d68c0c99b3 0x3376205842299b7 0x1e1266fc66114c1 0x92c00d4ce18bb2))) (q (q (w 0x1a3a671c77f0ade 0x11a43594ce591aa 0xad41d98ce299cf 0x170c2ec849109c2) (w 0x32143c2835f0596 0x2d341328383066e 0x1b240308229088e 0x18a46154b4d8d96)) (q (w 0x111c1c185a89857 0x121436586c900c2 0x30ac52287cf0916 0x2d3452880ef08da) (w 0x27222d4c7db085e 0x12dc4b94ce384c2 0x293403084470b52 0x5f225bc42f169a)))))) (q (q (q (q (q (w 0x2b0c41285a9822a 0x23643fb8805000e 0x144c42b86930ff2 0x30ec1808c8d0546) (w 0x2a6c3db84050812 0x292c508899b0d72 0x1e243f489fb0406 0x31a23fcc7cf14a6)) (q (w 0x10a434987a505f2 0x215e43c88d5121e 0x1dbc2b481570ff1 0x22ec48d85a10b4e) (w 0x1e2432f8857101a 0x27ec5298203079e 0x9844e487e90f9e 0x1b2c36686c908da))) (q (q (w 0x294425b89e301de 0x316a3fcc7db085e 0xd9c62f4857888e 0x208c0bd814d06de) (w 0x1c6c3d289111006 0x27ec1e7807b0452 0x1f3c52987890fd2 0x2f44137436f84ca)) (q (w 0x10a443e88051096 0xf3c1b7885705f2 0x1ec3f489fb0406 0x1b34364824f088e) (w 0x12dc4f180ef0d96 0x28cc24587db14a2 0x10bc3fc8a45090a 0x25b21b7c42f19c6)))) (q (q (q (w 0x2e623fcca0516ba 0x8a422384910bb2 0x2d4072484b80c2 0x2d36330869290af) (w 0x2d761a6876b0f4d 0x2e6640188691222 0x10046124bd191ae 0x1e643bf87c5065e)) (q (w 0x21ec2114c3b8ada 0x12142e18bd298b7 0x2d8c1a6484b9096 0x9ec3584b639052) (w 0x169c574869284f7 0x317e657817a97a7 0x18a45c8876f17e9 0x2aa44fc4b918f12))) (q (q (w 0x7bc0774c698902 0x27042368c68991b 0x212c615896c98d3 0x11b44fe8c8d18d2) (w 0x1fa4502836f01de 0x1e1c4494c2b84c2 0xf640be877f1046 0x330c1b381110c52)) (q (w 0x212c3c287f900f6 0x122c2e1856b13f2 0x28144e08c2b090a 0x18411484470fd2) (w 0xdbc07786cb0d92 0x1fe63ed8ccb04c2 0x2902615c4690b35 0x80c23684811552))))) (q (q (q (q (w 0x9844eb80ef0ff2 0x2fca634c7db14be 0x200c45d886915ca 0x32364108823101a) (w 0x156c657c45d0995 0x5f40318075127a 0x17641018c9b191a 0x212c248897f0222)) (q (w 0x11b42238a5f18d2 0x1fe41b786c900c2 0x9844eb8a7f01de 0x118c3fa4c698fb6) (w 0x139c401886906a6 0x1dfc0be8bcb1046 0x25fc1b383cd0222 0x2904425878500f6))) (q (q (w 0x121424585c30ad6 0x111c53f89d718d2 0x1b2c36480610452 0x80c130836f0fb6) (w 0x2ea23fac0ef0ff2 0x2f2c2738c270c22 0x1dfc32a87190f0e 0x1e141b683670b6e)) (q (w 0x111c24585c30ad6 0x1b2c36480610452 0xf3c077820306de 0x3132434c7f90fea) (w 0x132c48880631006 0x184427f81010f4e 0x1dd422c85930b2e 0x11742c94bcb8f0e)))) (q (q (q (w 0x2f2c2738601189b 0x18422384910bb2 0x1dd438c83cf0406 0x25c455489689797) (w 0x11b42238ad112ea 0x108a554c0610452 0x208c43d817703ae 0x1e9c61389111006)) (q (w 0x2aa41e782030c22 0x1efc3cf4aa98406 0x1c6464083750552 0x1d92568c7770eea) (w 0x10a438d8c6985f2 0x2014488887d0f4a 0x5dc41188251006 0x2aa43c18ad1029a))) (q (q (w 0x1dd41e782030d96 0x120429084df0f0e 0x1fe43fa88691796 0x3bc3ed836f04c2) (w 0x10a2554c6c90d9a 0x2094402887d18d2 0x36c0e148058406 0xecc1968c71038e)) (q (w 0x1d943cf82a90776 0x1c6c402817b0f9e 0x10743d387a50c22 0x5343c387190406) (w 0x102c3e78c0881b7 0x200c45d887b0846 0x36c4878911101a 0x36e1e7820308da))))))) (q (q (q (q (q (q (w 0x11a41dd80ff0035 0x1dd438c87cf0f3e 0x2b443c185970eee 0x1204554810101b6) (w 0x1dd45e584df0a42 0x1b240308229088e 0xdbc3ed86cb0d9a 0x1fd4077826504c2)) (q (w 0x2a6a06dc8690ff2 0x246c604840b0cce 0x2982196c46d1176 0x1e943c489d91872) (w 0x10a417c87650e36 0xcb44068879121e 0x98436686c908da 0x120429083cf0406))) (q (q (w 0x1f3c3fa80ef0916 0x272c32f89d8865b 0x15bc19f877e8f07 0x279461a89e09007) (w 0x3bc2368203065a 0xcb6240848b096e 0x1fe4402c7e913b5 0xcb613084b7065a)) (q (w 0x1a3c0808c3d11bd 0x1ec32a8b85101b 0xe341b689bf0b6e 0x111c24885c30ad6) (w 0x7e431489ed00c2 0x27c44f6884b12d6 0x170c3c28b8b10d2 0x1f6c07784470922)))) (q (q (q (w 0xdbc196842f096e 0x164a217c0610d92 0x1e64273845918a2 0x197c4f987c50eea) (w 0x20964f685d90caa 0x27cc38d87890f51 0x24bc2ad87cf0eca 0x245c21482f9060e)) (q (w 0x1a3c46d88dd1102 0x25ac31483d5104a 0x26fc4ed884b0406 0x1b2c22389e513da) (w 0xcb425b80ef0d9a 0xda41c4838d090a 0x1b2421785d90f0a 0x21b45ae47a986de))) (q (q (w 0x2e9c5614825922e 0x1e0c54089bb145e 0x132c22c84e71876 0x13c429986550cba) (w 0x1a3c03181510bf6 0x5dc0d781b10d2a 0x20a441a88db02fa 0x2e5c5c8882511ba)) (q (w 0x111c23681110c52 0x121425b86cd0d96 0xf3c0778203071a 0x17643c2832d0ff2) (w 0x1ea41b786c9085e 0x2fd43e789808f07 0x20d43088bb8906b 0x1dfc00d855f08be))))) (q (q (q (q (w 0x1e0c06d89751006 0x111c23682291096 0x80c1b384850d96 0x18419687f901de) (w 0x1b2421785d90f0a 0x2a0a06dc7a906de 0x25ea196cbf50f9e 0x1844314859b0282)) (q (w 0x6c2af845f065a 0x1c6452d88030efe 0x1ea43fc820301b6 0x1b2c223846d0452) (w 0xd9c242806101de 0x1b2421785d90f0a 0x1fd44f840db86de 0x36e3ed84b701b6))) (q (q (w 0x1774077c38f0f09 0xd9e06d86c9065b 0x36a1b7cb1f0d29 0x1f6c4f8442f871e) (w 0x1dfc0ae8576896f 0xad41d783b31532 0x994642835f0596 0x137c25b8ad7066e)) (q (w 0x17442f2849109c2 0x111c114842f0f0a 0x36c36586c900c2 0x17443c2436786ce) (w 0x36c1c786c90f07 0x28245f888ba8f53 0x326c3f48bf90cbe 0x9323faca5f08da)))) (q (q (q (w 0x1d7c39280e70112 0x3823fcc6af0d66 0x1fe4235803b0112 0x22c4609897f040e) (w 0x326c5fc88bb123a 0x15843fa853d127a 0xd0c1148a5f1482 0x1244295852109aa)) (q (w 0x1b2c3d48061088e 0x11b406d82610d92 0x15dc66d40e186ce 0x10400586b1197e) (w 0x15dc3bf47f588d6 0xad4126833d0016 0x1abc35987ad0e5e 0x8a407087ad8fea))) (q (q (w 0x137c26a82650686 0x1ea403084470922 0x1b241b382610d96 0x3843d68a5081c3) (w 0x1ea424884d509be 0xd0c03084470452 0x1b2c1b3826104ca 0x17743c240e18d92)) (q (w 0xe3c2f2878486cf 0x1fd636480db0f5b 0x38427087830921 0x111c1c783670fea) (w 0x38606d86c900c2 0x1e0e1ec811f190d 0x1fd61e781f5184d 0xd423fccb230695)))))) (q (q (q (q (q (w 0x23bc38f4351900e 0x144c39d88f7121a 0x1c2c27782c3081e 0x1e9c34587bb0f6e) (w 0x243c46a89210f46 0x22ec45f891d1212 0x201e33387890b4e 0x20d61ec81e9184d)) (q (w 0x1dc439d822518c9 0xf241a2851305ce 0x1edc54d870b0586 0x24143d187a70d16) (w 0x237448788d51242 0x22fc461891d1212 0x15845fc8c471176 0x16da1a2c6210f12))) (q (q (w 0x18443d1484b8ad6 0xeec1dc877e90d3 0xeee32f83448773 0x111c27087ad0921) (w 0x53415b8c728f5b 0x2a6c2d3840117ca 0x237448e89231176 0x1cea45dc8db11aa)) (q (w 0x2a6c486840f11ee 0x248444e88c38f6e 0x189430a890909a6 0x1e242d38807117e) (w 0x199c1a28a111496 0x23be3f489fa900f 0x14e434549118816 0x227c26986251553)))) (q (q (q (w 0x7400387f7120e 0x157c2b381b30036 0x248448488bf17e6 0x1e243d089110f76) (w 0x266c5088a4b0cce 0x6ce0ad8159029a 0x237442a89231185 0x201c0d988db1176)) (q (w 0xd14525899b1466 0x1b2c23686b90452 0x1eb433380e10f12 0x124428684df06ce) (w 0x1b241c787850bca 0x6ce030844701b6 0x1fd41a2c7e913f9 0xd9c0d98a450c42))) (q (q (w 0x1e2406d86c9071e 0x3ba0d9c66701c2 0x36c36481b30ba2 0x1eb65ea85a08367) (w 0x19843fac1f51631 0x29842b08c750fef 0x1e1452985d10c42 0x11b40d9842f06ce)) (q (w 0x1f3c07080db0d92 0x201e17880de8367 0x6521d8c3b107f5 0xfee2f283a10136) (w 0x1e1244fc3070851 0x198466748bb8732 0x278c070846d03ea 0x1b2406d842f06ce))))) (q (q (q (q (w 0x20140d987a913ca 0xf9c1ee40e18366 0xf7616583fc8367 0x2fa245fc24b06c1) (w 0x3ec2bb48c38452 0xebc3bf8c7311b7 0x321416582b50766 0x1b2c2238229066e)) (q (w 0x138426f88c304ca 0x2b5c45d85e50922 0x1ea4217836701c2 0x1b2403084470452) (w 0x141435840db81b6 0x1f9c53640e18d66 0x13863e780db085f 0x165a364c1ed02f5))) (q (q (w 0x18bc3c146cb8ad6 0x19c420587ba8f07 0x230e62087a68f53 0x1e12488c5c30f09) (w 0x1dfa561c5df0df6 0x139438b8a2511b6 0x4c0b548db8e32 0x19c42d34a25802e)) (q (w 0x230c2bf4ad188e6 0x2b5e3c488c38c5e 0x2d1a5c2c62f0afd 0xad25c5c19b033a) (w 0xaa420d4b91848e 0x1a843694b97854a 0x5aa5dcc6e3174f 0x12c25e5c00b0012)))) (q (q (q (w 0x32946594be597f6 0x19d42da4be9866e 0x15cc2dc4bf18ae2 0x59c5144bfb82ce) (w 0x30d63388a869813 0x30e654e8afd0afd 0xf7e1ef83ed0569 0x238261dccd302e9)) (q (w 0x2e42470c6bf1676 0x1841bb4b3b8822 0xf45144b9180be 0xcdc1af8c7d01e2) (w 0x1ccc39a8b46987b 0x31963b686c298a3 0x1b42634cab50959 0x1bbc3c24c718d42))) (q (q (w 0xdd417782688ddf 0x64a640c77d16fe 0x2bf42d24c8780aa 0x32362b0847315aa) (w 0x4e40ca803506c1 0x333e37d8a42994b 0x2b258dcb1b1235 0x2bec48d40298052)) (q (w 0x239e48088e6815b 0x28ca48dc1651711 0x5841344afb8e02 0xdcc1ba822905d6) (w 0x336e0488bb099a7 0x21ba671c0c71715 0x66c0cc80c5018e 0x3160f281db03be))))))))) (q (q (q (q (q (q (q (q (w 0x1b5a674c6ad0b2d 0xcc0c74ceb88da 0x1b8c3c24ced8326 0xd7c1d783dc99df) (w 0x9941b943dd86c2 0x33ce22684c299e3 0x212a67ac41506e5 0x1cc43674cf78b7e)) (q (w 0x33ee38d86b499f3 0x2d7a67ec5cb0325 0x15c3694b5f85da 0x340609e859699ff) (w 0x3402681c77b06b9 0x1ffc0034d058ad6 0x6c40548b8a8fff 0x1b4a683c1e5035e))) (q (q (w 0x106a684c6a10dc2 0x73c0d74d0b875e 0x242445e88330b42 0x22ce45988b51226) (w 0x2dba45ac40b15b9 0xabc1fe4b6f8832 0x343e17983729a1b 0xcdc54c82ef06ed)) (q (w 0x344e5b887bc9a23 0x342e54c8d111a15 0x16da654cca906c1 0x33cc51f4d158cf2) (w 0x345e1d9877e99e7 0x34661ea862f1169 0x1094441c8851105 0x2dbc54c4d1b924a)))) (q (q (q (w 0x1ea45eb85a29a3b 0x34863c48d1f8ce2 0x342e19b8d0b06bd 0x12b2691c4151531) (w 0x1bac2644d2588e6 0x158456b4d278aae 0x1741b94ad78226 0x239648488e49a53)) (q (w 0x1aba484c6450b29 0x33e2695c72308b6 0x47c5c24cf988da 0xa9415783fe9a5b) (w 0x34be35086ce87ff 0x29ca61cc5611871 0x165a698c5a108e6 0x19c43d64d33806e))) (q (q (w 0x346c3d447ad9242 0x20ea68dc40b0f12 0x2b6c54d483b910a 0x34d63c487b895b7) (w 0x1ea2693c4891a4d 0xf544b84d378f12 0x102c5b94d399482 0x19c454d4d3b9a6e)) (q (w 0x30601d80c09a7b 0x1e7a601c0591805 0x1c543a7479f8e32 0x125622384948e9f) (w 0x1242249c4470925 0x11242bb4491888e 0x11ae222846a8aef 0x9a256fc5c715bd))))) (q (q (q (q (w 0x89c12642698452 0x2e0e38a8b82849b 0x3412691c37d1a45 0x89c5af4d058b8a) (w 0x2abe09a8aae96bf 0x95238fc70b0e3d 0x88412b42558442 0xcd6111833484af)) (q (w 0x115a22ac43d08a9 0x10f42294457887a 0x11f621f847c88a7 0x1cea39ec70d0e79) (w 0x87c11b473b8e1a 0x8e610f8238846f 0x2fa264ac98d1929 0x17343c24be98706))) (q (q (w 0x2b460aa8ad09a7f 0x314241ac6291069 0x1ff40034c518e1a 0x1fce3f980068ffb) (w 0x13a003c7fb000d 0x214c151404f9016 0x202e42a82a28ff7 0xcd2151c8590545)) (q (w 0x21c41d6433590ca 0xeb643983ac90a7 0x134a42ac89b09a5 0x22842694859913a) (w 0x21c645184d290cb 0x147a269c8a509a5 0x231c2fe451f914e 0x17f646485fc90e7)))) (q (q (q (w 0x20e23b8c9050ee1 0x24740274839923a 0x214e48e8852809f 0xeb228fc91d0a3d) (w 0x244c43943ad9226 0x205e480881690e7 0x17f2414c8dd1051 0x221441b45fd91ba)) (q (w 0x20664428818906f 0x21523fdc90b0ff5 0x24343f948559216 0x202e486880a8fe7) (w 0x20f242cc90d10b1 0x241c420483d920e 0x1e47d80069083 0x2192151c8fb0545))) (q (q (w 0x234c409486591f6 0x221646988889027 0x233a444c8d31159 0x234c3fe489b91a6) (w 0x21c646988708ffb 0x2112418c8771061 0x21dc40f484590ee 0x218e43b8862903f)) (q (w 0x6a26ec4dd0035 0x111400d44498892 0x21de4c8801a888b 0x6a44eca230035) (w 0x111c00d443b8876 0x112e225801a888f 0x6a26bc4d70035 0x271400d44e389c6)))))) (q (q (q (q (q (w 0x228e507801a9143 0x6a452ca130035 0x28b400d48a793ee 0x231e518801a915b) (w 0x6a464ca170035 0x253c00d48cf943e 0x237650d801a91a7 0x6a47dc9df0035)) (q (w 0x25bc00d49019266 0x6600c84e68037 0x139a482c99509cd 0x54273400f801e) (w 0x139e4d88904802b 0x227243bc21d10ed 0x264c21d489d935e 0x112e116844a8877))) (q (q (w 0x228a450c9851141 0x267445248a39332 0x229e4c688a6914b 0x231a456c9b91159) (w 0x268446448c7937a 0x233e4d488ce9193 0x2372469c94511a5 0x262447d48dd934a)) (q (w 0x2406496890091f7 0xde200dc9670035 0x574453490598e6 0x33ec3d5490782c2) (w 0x166c2cb86110ef2 0x24360428d269217 0x244e1e683cf12fd 0x2476199833110dd)))) (q (q (q (w 0x24b61a9834d046a 0x155c499c6f7195d 0x5400c8a28929f 0x132a4b7ca7b001e) (w 0x264637b855708c2 0x264e0b0815d0889 0x26560b0815d1451 0x32324ccc2610da5)) (q (w 0x47c1ec8d2d1166 0x22ce31784730ac2 0x2686121833b06c1 0x22824d8cb6f06e9) (w 0x27a24e2c12b0276 0x22da4efc9e108e6 0x168c2d3856908ea 0x283e120836093ef))) (q (q (w 0x284e1e783d512d5 0x285e5bf825f0891 0x3240ed8ce303bd 0x9843684a1b83be) (w 0x287e37c86a10e7e 0x3a2511cb750695 0x158c5fb4a2d8a66 0x331c2c24a318aca)) (q (w 0x2e041a64b7582fa 0x312a5c0cb61161e 0xc4c15a4c4b9912 0x100421c4313863e) (w 0x2df632c8b7c98e7 0x5f2644c12d1149 0x196c3474cc7821e 0x88410f827099c7))))) (q (q (q (q (w 0x29ec189893a84e3 0x2c143474cfb936a 0x184c32c8b7d1a4f 0x350e32c868e9a83) (w 0x184c6714d458c26 0x41c0a781769a8f 0x352e1be8c7c9a93 0x2c3c56c8aa30afd)) (q (w 0x353634788d711aa 0x21d26a7c67b12dd 0x2072151c3db0546 0x185c6a143db800e) (w 0x21d623f8ab0903b 0x1652558c64b1669 0x40c3fe4b35828a 0x5400c88a69a87))) (q (q (w 0x544634d51801e 0x3a26a9ca83001e 0x37a6aac0b1011a 0xdf41ba4d57816a) (w 0x356e20687ba9ab3 0x3576033815302f5 0x20826afc07b02f5 0x20ec0ed4d6195b2)) (q (w 0x188434a4d63924a 0x1c443d28a7c9acb 0x1c443d14d678e16 0x35ae2e085949ad3) (w 0x30226b6c78d0f4d 0xb843dc4c0982d2 0x10f42be4d6f85ba 0xb843de4d718882)))) (q (q (q (w 0x4040be4d7385ba 0x35de42a88a89aeb 0x12142da4d798a7e 0xcdc1be835e9af7) (w 0x15ac2e085b69afb 0x5a40b388ac9aff 0x218e43184d29b03 0x9d26b4c70b1ad1)) (q (w 0x1eaa6c1c221043e 0xf146b64d858576 0xf6e1ed81249b0f 0x3626037811702f9) (w 0x1afa027c04f1041 0x145e28b851b8a36 0x7726c5c3eb1af9 0x1ec13a4d8d833e))) (q (q (w 0x364629a8c909b1f 0x364e1be83eb18f9 0x133e26884cf0a7d 0x233408381030c6d) (w 0x36566488865116e 0x1eda6b5c56b1ad5 0x1eea6cbc7110e1a 0x1d926ccc4050f22)) (q (w 0x12143674d9b8ab6 0x367e2b585989b3b 0x1eda6d0c07b095d 0x198c3498da38a26) (w 0x369e20284229b4b 0xf6a6acc3371ab1 0x10422243db81d6 0x36ae03d817c9b53))))))) (q (q (q (q (q (q (w 0x36b61e284030845 0x36126c6c2df1b19 0x17045944d85857e 0x5144564daf8ad6) (w 0x36ce3b38da49b63 0x36d62b581430b31 0x36a26dbc4010f75 0x28146a84da9844e)) (q (w 0x23e647c873a9aa3 0x1ee26dcc407084d 0x140c3294dbb8f22 0x642234dbd8b2e) (w 0x13ac2778aa09b7f 0x370e47f873a9b83 0x1ca605a872905ad 0x5ea437c3d310dd))) (q (q (w 0x371e3478dc59526 0x216a6d3c3c51b4d 0x1b426e4c2fb0602 0x12c26e5c74304ca) (w 0x36b25efc69317be 0x306257fcd8715fe 0x1dcc3e24dcd877e 0x374660485b69b9f)) (q (w 0x16e26e9c1311739 0x130a6eac48702d2 0x14c4b7854d08b2 0x21d42da85b90cf6) (w 0x108a22cc4870ad6 0x15ac2de4dd79106 0x376e5f086949bb3 0x11344158d751b3d)))) (q (q (q (w 0x35d63498bdf11be 0x108a6cccd99168d 0x5f26eec88710fa 0x2b643de4ddf926a) (w 0x344e68984269bc3 0x1ec26f1c82b1b11 0x50c6be4de58f2e 0x2b643dd4de787d2)) (q (w 0x17042b58d7a9bd3 0x15142a6896e9af7 0x2ebe5d78c189bd7 0x2a22693cd271535) (w 0x1d0c36a4ded8cce 0x37c66ef84269bdf 0x35746a48d89116d 0x37ce3c48c269abb))) (q (q (w 0xf546114df58cce 0x30b42114c238c52 0x198c32c8870985b 0x188c0898d4c9bef) (w 0x2a0c00c8d529bf3 0x37866f088d49aa7 0x1652406c6111019 0x2a6a6fdc56b0b86)) (q (w 0x2c7c3474dfd95b2 0x38060808b6a9bff 0x1a3a701c88702e5 0x18846a64e058c42) (w 0x382629d86949c0f 0xad2705c6290d1d 0xd72706c321062a 0x1a4a707c22b044e))))) (q (q (q (q (w 0x384e0be8e119526 0x38560a181450035 0x259e4b383e91c1d 0x36fe23f84871b7d) (w 0x32da70ac1311c29 0xdc2604cb7910e 0x4c42cb4e178992 0x386e588857e9c33)) (q (w 0x18043cf4e1d8d1e 0x121c0b485ba9c3f 0x388e2b984489c43 0x38963478b050f6d) (w 0x722713c7890f6d 0x324c1af4e29816e 0x102c6894e2b8286 0x2c1454d4e2d8cce))) (q (q (w 0x218e43183089c5f 0x16d2718c2ff1b71 0x145c3494e3388da 0x114c44288f28a2f) (w 0x143c35f4e358e3e 0x39228bc5170a26 0x10a271bc0e70062 0x19943494e39860a)) (q (w 0x38f612c83729c77 0x1b4271fc67b0b69 0x13863d986cf09c2 0x1242720c3cf0f49) (w 0x16ce02f85270b66 0x1efe3df83b70f3d 0x390e100853d0d25 0x39407380310185)))) (q (q (q (w 0x314e0fe8c528187 0xd7a722c53b0d21 0x149c24a4e47826a 0x392e2428bfa9c93) (w 0x63a726c61115b9 0x15c2494e4f82ca 0x33fe02a8cfe9ca3 0x64255dcabb0d21)) (q (w 0x168a729c37700aa 0x2ba42d14e558ed2 0x5942db4e578d1e 0x199c3c488349cb3) (w 0x1e24449891e906b 0x396e31483d91536 0x309a27bc4f70361 0x34b41ec8e5d8ed2))) (q (q (w 0x188434788d7161e 0xbcc36682689a5b 0x2240ca42f380c2 0x47c3118d4c9cbf) (w 0x398e37a87849cc3 0x39960b28b7f0b71 0x124a733c0850891 0x39ae2db8e698a4e)) (q (w 0x39b60c780530329 0x39be61387691cad 0xdca60dcc1b0f55 0x31945454e71958a) (w 0x1c9412386b098cb 0x39d629980e69ce7 0x36e36780db0da1 0x1ac25a6c1f51699)))))) (q (q (q (q (q (w 0x2acc2d14e778d42 0x207e40f84d29cf3 0x62a73dc4a10d85 0x1aba73ec1330112) (w 0x343a73fc6e30d42 0x51445f4d0f85ea 0x3a0e2b585b89d03 0x24008814907b9)) (q (w 0x3a1e22e859a9d0b 0x3a260a281311141 0x32f2745c2671771 0x39e2694c3371a52) (w 0x1a4c60388d50ed2 0x3a3623985a69cf3 0x1a3a747c05d04d1 0x1a8406d4c05980a))) (q (q (w 0x55c3ff4e918dc6 0x324426989f702a2 0x3a5637d8ce09d27 0x164a74bc44d0b25) (w 0x1bec69f4e998ad6 0x3a7609f88be9d37 0x2ffa377c5cd0ddd 0x174c6264e9f87ce)) (q (w 0x3a8e17582689d43 0x3a0a641c3f31905 0x159c72b4ea582d2 0x10a2753c6150cae) (w 0x3aa61e98d859b0a 0x17e62f985f90afd 0x1652755c6a10efd 0x15f2756c593007e)))) (q (q (q (w 0x23c5d84eaf961e 0x3ac60fc86949763 0x36a26b8c6211ae1 0x3ace1b2835f0676) (w 0x161275ac11102ed 0x314a75bc1130c46 0x7a472b4c538cbe 0x117c2cd4eb98cc2)) (q (w 0x18bc5d74ebb8282 0x12043674ebd87aa 0x2f605e8ac89d7f 0x2c62760c11f0699) (w 0xb3c1264ec38cc2 0x242e22e890a9d8b 0x2d3a763c64f0f61 0x149c2dc4b4f8742))) (q (q (w 0x170c2db4ec98b6e 0xe4e1c9835e9d97 0x3b362ca85030b2d 0x1a3a6decdbd0b29) (w 0xc1c2134ecf83de 0x16d402f85b69da3 0x123624685ba9da7 0x3b562b585c31da5)) (q (w 0x16e276bc46b0d65 0x2bf46b84ed980ba 0x110408c858095fb 0x2bf45154d71887a) (w 0x3b6e03b817a95fb 0x2ac25a7c5e5169d 0x2d6a558c56b0b82 0x15ac2e28edd826e))))) (q (q (q (q (w 0x3b862a284ca9dbf 0x3b8e2a5845b0985 0x3a1a772c1ed0845 0x2cdc00a4e87827a) (w 0x15bc2ca4b3795be 0x12360b1848c9dcf 0x2cda4c8c0911321 0x2140b184871dc6)) (q (w 0x3b8e2b78b9c966f 0x1b52774c45d0981 0x15c47694eeb890a 0x3bbe1e7834a9ddb) (w 0x2ca2778cb7b0d85 0x2c1c3de4ef38ae6 0x3bde09b8dfa9deb 0x3be62aa80b701d1))) (q (q (w 0x11fc2a286f71dd1 0x3bf60fe84229df7 0x16d277fc6610d1d 0x176c7434f018926) (w 0x4f42e28b569d0f 0x3a6622e8e9896af 0x16da781c40106f5 0x1de43574f058ae2)) (q (w 0x3c2619f83769e0f 0x3b163598ec50d5d 0x155c2654f0b8ef2 0x3c3e1c78a269e1b) (w 0x3b8a788c2610521 0x2140c94ee38256 0x3c3c3c28a269e27 0x394e0b08e529e1f)))) (q (q (q (w 0x3c3e51386f51e1d 0x2f3e220843f179d 0x285450887db15fa 0x178c2e885dd1432) (w 0xde257ecf0f144e 0x9841bb4f0f882a 0x3c5e09e83609e2b 0x3c6602a80571cc9)) (q (w 0x1ea278dc4d90cfd 0x3ba78ec78915b2 0x3c862f18f1f8dea 0x3ba791c5d11e3d) (w 0xd82792c5e50df6 0x64a793c2430252 0x3cae2f08f298136 0x3fa796c2cd0499))) (q (q (w 0x3cc62ba8f2f8346 0x3cce1bf8243176d 0x229279ac3cf0845 0x388a79bc1290272) (w 0x388e2dd85b7091e 0x3ce6121833906b9 0x307a186c30d0631 0xc663118c1303d2)) (q (w 0x307e27c85f309a5 0x2afa79dc73f0da9 0x93279ec6210f12 0x1abc1658f3f8082) (w 0x3d0e35089989e83 0x3d1631087891c49 0x379615a83e51bc9 0x3d1e08681210ffd)))))))) (q (q (q (q (q (q (q (w 0x234a7a4c6211931 0x257400780150032 0x15bc09888009e97 0x3ad60f18eb49e9b) (w 0x38fa48ec91d0699 0xf645ca4e3f8ae2 0xf5c3d34b958f12 0x14f40f986929e9f)) (q (w 0x5942e585ba9ea3 0x3d0e3738f429ea7 0x3bbe10f82231ddd 0x197c3b88c0b1539) (w 0x1dc611282230ac2 0x261c1e78b231ddd 0x7d4205838f1a16 0x26da591c7b31316))) (q (q (w 0x1fa45918f558fb6 0x13ec0574b238202 0x3d5e3e789ba815f 0x1f9c4d14b239646) (w 0x34dc7ab4b239646 0x26dc777886715b2 0x262c0b2899f0fb6 0x92c43b4f598fd2)) (q (w 0x261c0b0815d190a 0x188472b4f599eb2 0x4047ac8b229eb7 0x3d6679989829647) (w 0x314c0bb8e0112c9 0x2354462882b0406 0x380632f8a9d1566 0x26dc70087df1315)))) (q (q (q (w 0x38061c187710f12 0x5ec080814d1a15 0x32f27aec38302fa 0x16840a68aa30802) (w 0x360c349849d0b4e 0x2acc56c884d11be 0x3d7441088271056 0x107432f87b300f6)) (q (w 0x207c0924f5d8406 0x235449181771b4a 0x23145598c0b1056 0x395c2d186250c52) (w 0x26ac4c780050006 0x80c75387890cbe 0x265c7ae8f588007 0x309c30885950bb2))) (q (q (w 0xcdc0a1835f077e 0x1e24101865f0706 0xf546134005936e 0x144b281258c52) (w 0x26dc3c480030abe 0x266c101865f0686 0x38ac4b240039c02 0x108c70283d51336)) (q (w 0x24944918883163a 0x32f468884011536 0x1f6c4db8003029a 0xe0c19b89ad043a) (w 0x2dba001c2030cbe 0x158469089bb1906 0x21dc6948169133e 0x8740a1813f1336))))) (q (q (q (q (w 0x1f6c4db8383135a 0x5da002c0f1029a 0x4040a6881f9bba 0x144b283d503da) (w 0x34a420087db136e 0x325c5c24ddd8706 0x5dc4118b0f1572 0x265a700c62f07aa)) (q (w 0x38044cd4f5d8df6 0x25946ee8877028a 0x40407881ed000a 0x160a687db136e) (w 0xad407d83b31819 0x92c350826510ee 0x10044d38d2906e6 0x220413a84230db6))) (q (q (w 0x5ec4138829109a 0x26b410e822100f6 0x268c1018ca9043e 0xcdc1af83bf0fce) (w 0x5340028383190a 0x3d5a002c0051eb2 0x1e142e6899f0006 0x268c00289970df6)) (q (w 0x360a001c3830fce 0x11cc61940059956 0x262a6c1c07b1957 0xe0018ddd8fd2) (w 0x267a7abc4131c79 0x1f442e489bb15ae 0x15840aa8c3a95af 0xf74080898b03ee)))) (q (q (q (w 0x18bc0d98cbd066e 0x324c4b287db136e 0x26b41c180031a22 0x11b473d4f59843a) (w 0x2c742de8eb70d2a 0x245c32a8b7b1656 0x30646a6890f122a 0x17344cb87cf1376)) (q (w 0x2b5c4d18f59133e 0x1bf43c2829500c6 0x4c407a899b0c5e 0x10044db82250442) (w 0xad416582c9077e 0x262c4b281f7075e 0x32f464983dd0202 0x87468889ad0366))) (q (q (w 0xddc13089a70fb6 0x2b5e1c183370006 0x39ee01986fd0529 0xddc12f8ad710ee) (w 0x6cc19b8c9307ba 0xad416582c90fb6 0x344410e8cbd075e 0x2b5e4d683830006)) (q (w 0x2dd47acc44d0d6d 0x1bbc4cb807b0dc6 0x3a141348155133e 0x26dc2bc862f1c02) (w 0xb2c169837702da 0x25940fb83af056a 0xcdc64983dd0202 0x2b5c4c187db197a)))))) (q (q (q (q (q (w 0x34444d681b31316 0x1bbe10e83830006 0x1b6c2398ef110f1 0x24444cb899f0846) (w 0x3806112822119c2 0x1603d800502f9 0x380436c86fb132e 0x51443b8267134e)) (q (w 0x260c377899b0262 0xf740fb810115ae 0x6cc649898b12ca 0x1f6c4d6821d077e) (w 0xe0c19b83771a22 0x1bbe0018cbd0802 0x1b647ae81010009 0x268a002c2811306))) (q (q (w 0xa062998699180e 0x1a6603a83071be1 0x6e607381b901c5 0x1f9c43c8c171345) (w 0xa040dc82f9084e 0x4b443b805500b2 0x143c286991256 0xddc121898303da)) (q (w 0xd7c0808be906ba 0x1e2420083370dde 0x1f6c4db8d1d1376 0x32f44d68383043a) (w 0x18a462b40058006 0x1f9c44089a3163a 0x144b283d50846 0x8741238d1d1376)))) (q (q (q (w 0x26dc20081ed135a 0xcdc377835d0fb6 0x160018cbd0706 0x32f40028b3b1315) (w 0x26b40018d11043a 0xe0c19b86ef06ba 0x88423986c28007 0x107c4c54005844a)) (q (w 0x267c4cb84730fd2 0xd9c2e885e51336 0xe0c4d386f50f0a 0xc4a187db136e) (w 0x1f9c4d187cf1376 0x22c40808ad4843b 0x1fa40a689031a16 0x267c31087710ac2))) (q (q (w 0x1e141b385d11336 0x250c1c182250446 0x1f3c4dd87890006 0x1f9c4d187db136e) (w 0x16e2001c21d0dc6 0xc4d9421d82ca 0x87c1108d8e8007 0xd760b48b4a8503)) (q (w 0x2a8a377c1e70845 0x156c265477195b2 0x2b5e1328c70935b 0x353259dc4851a11) (w 0x39a5a5c62303d2 0x168a073c55d0426 0x174c6574b2f965e 0x366a60bc5611336))))) (q (q (q (q (w 0x5f2638c2f90e62 0x3c640c94caf80ea 0x1b640028f5c9b1f 0x37c63be83609b37) (w 0x38062b585c11739 0x1e12742c7791769 0x14142354ef18dfa 0x1e2432f87b69ebb)) (q (w 0x3d863108ad49ebf 0x37ba7b1c53d0d29 0x15bc6e9425d84ba 0x37be2ed8b9c9ba7) (w 0x3d9636885290921 0x3d9e0b080830315 0x262c7b4c7e91365 0xc4c38b611dde))) (q (q (w 0xc77789869ed7 0x3dbe22e85989edb 0x3bfa7b8c3891365 0x3dce58e8eff83de) (w 0xa527b6cb611ed9 0x3d7c4d14f75848a 0x156c3808c1718e2 0xc1c4cb80631256)) (q (w 0x884138828104ea 0x26cc48f8849043e 0x219c11282231206 0x24643c487a50e36) (w 0x261c1e78eef1012 0x176462642718006 0x19bc6d184aa9257 0x39fc42a844d08de)))) (q (q (q (w 0x1b6c38f89a711da 0xa64495899700f6 0x9c438d89ab131e 0x18442fa84f90abe) (w 0x1e2460c89030f4a 0x89411187cf1376 0x219c1e7891f1122 0x26cc77788091232)) (q (w 0x266c00189871ed6 0x26cc1c689831257 0x26ca60bcf711316 0x305e60b8943071e) (w 0x1e12638c6e906cd 0x177463889a71b36 0x26cc60b8f6b11c6 0x10047384c719336))) (q (q (w 0x366e211873104c2 0x9c41018f5f1306 0x1f3c4c589bb079e 0x1ba43f389a30fd2) (w 0x3a544cb8005134e 0x238c43d8003130e 0x26cc60b8f6b123e 0x1663889431336)) (q (w 0x26cc3f4892b1315 0x80c6cd8f5e84e3 0x1f3c4c589bb079e 0x21ec00189870fd2) (w 0x9c44c18f6b123e 0x305c3c285d51346 0x266c4d980050db2 0x10a431288629257))))))) (q (q (q (q (q (q (w 0x80c3478e430ace 0x1ccc32f8bf3079e 0x1fa44dd89a31316 0xa643c287cf0baa) (w 0x261c4d5898f053a 0x11cc36384730006 0x33844cb892b134e 0x266c112822104e2)) (q (w 0x238c46b88bd10f6 0x1b644d98c171ed6 0xd9c4a14221800a 0x26cc00286d90442) (w 0x1382002c99b182e 0x88c1a842218e7e 0x2c8c0018987043e 0xf3c2f189a30c42))) (q (q (w 0x3da44c58003130e 0xe3c73189b3000a 0xe343c242719366 0x18843e889a28533) (w 0xa764368b770afe 0xc4c3886719a9 0x26ec14e8cd486a3 0x88c1a889030f12)) (q (w 0x261c08c8561044a 0x1413889430006 0x26c2f340059366 0x250a112c18f0316) (w 0x88c66a834f1646 0x9c60018987043e 0x632002c0051ea9 0x13b431b429d8136)))) (q (q (q (w 0x1600289b286a3 0x3694287876917e5 0x218e6668f4289c3 0x882471c5330d25) (w 0x24643d342218dd2 0x20241e786210f12 0x9c44db89a31376 0x261c3ed87e70f9e)) (q (w 0x1b6c14042718006 0x37542478997134e 0x4bc4a188771d4a 0x18446fd8ead026e) (w 0x2f0c48c89651832 0x3db43c488091092 0x268c4dd83cf1dde 0x1f6c3f387cf136e))) (q (q (w 0x170c2b5821f0446 0x144cf82711336 0xa62001c003130e 0xc4c1821f8e06) (w 0x267c138899b0b86 0x312a001cddd000a 0x57c77940058c42 0x9c6020846a8447)) (q (w 0x63a140c5cf1651 0x1cc46374877870e 0x64c21883789257 0xe00189b29287) (w 0x34a24a6cafd1299 0x15ac76549658706 0x261e6b8894c9307 0x3a624c5c13d1e6d))))) (q (q (q (q (w 0x176c771498f8b82 0x88e2e78222932f 0x24324a7c5d3129d 0x17844c8490d8bc2) (w 0x266e2e08efa9323 0x3c9a4cfc70b183d 0x1bb412e49a3872a 0x269e1c58f6684bb)) (q (w 0x2cda4d5c1f11c61 0x7f461149b38b9e 0x11662e08458936f 0x1a624ddc1f51c59) (w 0x7e46fc469983fe 0x2c8e32f8e7895fb 0x37024d1c33b1345 0x21c5144b298c56))) (q (q (w 0x187c2694b3793aa 0x43c6a14bc38c26 0x2f942be410f8006 0x94c033827497cb) (w 0x1fbe00187ee84a7 0x26825b2cb6506a5 0x140c13849a18262 0x15a40a885a48a07)) (q (w 0x2b2c54e4c1788e6 0x4e44834acb82ee 0x308e37e828c983f 0x1dbc3d38c411709) (w 0x11cc35f4c418ed6 0x1e4e3c9877e98df 0x168a638c3951c8d 0x11e45fb4ccd82a2)))) (q (q (q (w 0xc54e85a102a2 0x335623985a497ef 0x15f2694c5710b79 0x1ffc3f784d30c32) (w 0x31ac2be4d438006 0x35c655c8b0f0c56 0x15f43d3802d10dd 0xc55c8b0f0afe)) (q (w 0x366e09c8e5e90df 0x368e2eb82150329 0x169a66fc66719bd 0x7cc4944dc195d2) (w 0xcdc5634ddd83d2 0x37e61e987a6958f 0x16ea716c1ff1c71 0x2fc2718c05300ae))) (q (q (w 0x19a43db4bf1890a 0x19ac2d14e398f1e 0x223423e4e4782aa 0x22361988aac88fb) (w 0x1b22556c7790b31 0x13b434746c982aa 0xc0624e5f8d26 0x2e2e0018b8a818b)) (q (w 0x3142683c0031a0d 0xc4964c518006 0x1fc600187f0925b 0x1fca003c003000d) (w 0xc51847f38006 0x1ffe00187fe9463 0x1ff245bc003116d 0xc42d47fd8006)))))) (q (q (q (q (q (w 0x286e0018a1a90b7 0x312242ec00310b9 0xc3fd4c498006 0x202e001880a8ff7) (w 0x36624fbc00313ed 0xc5a34d998006 0x37260018dc8968f 0x3572151c0030545)) (q (w 0xc6ca4d5d8006 0xf6e00183da9b2b 0x2472738c0031d25 0xc7a3491d8006) (w 0x39e629a8b468007 0x2972749c40b1dc9 0x255274ac95f0b8a 0x3a5674a85c30bba))) (q (q (w 0x254a74cc25f0525 0x2942765ca450ba2 0x4cc5144ee38fb6 0x7d46124ee5824e) (w 0x3bbe2058667198a 0xd44779c8651199 0x77402587fe9df7 0x46c0d5810903b6)) (q (w 0x76c02581dc9e4f 0x434001819f0097 0x20c44658f2706a2 0x397c28984d310aa) (w 0x20e4386868f0d26 0x3c9e4408b1d10f2 0x1ef40fa8423144e 0x1eec3c88b7d1536)))) (q (q (q (w 0x3cde777840b0cce 0x2d1a7a3c7fd10b5 0x3b2a7aacd79060a 0x18446fd4ecb9d2a) (w 0x261c3478a151422 0x2acc5878b1d179e 0x21e443d88811e4e 0x3bbc0808f370846)) (q (w 0x2a6c5be87bb0f22 0x199c20587bd03ea 0x3bbe5628376979f 0x1a8413086e70da1) (w 0x290429e893c9e4f 0x3d9e3a787649e6f 0x2f3c6ebcdd71249 0xdda5e7c1f50816))) (q (q (w 0x1ec46f2877704b2 0x3dae0d381c69ed3 0x3db616782c70ec9 0x1f603e87f1101d) (w 0x22dc42d882d1b19 0x197c6a6480f8ffa 0x195c3098e1c9b1b 0x28a404181929ee3)) (q (w 0x23727bbcbb1132a 0x299c00c800f002a 0x3dee3ff84d29ef3 0x16da705c1fd1c15) (w 0x34427bec57302ce 0xe1c1ba4f7f8702 0x212a7c0c77d02ca 0x232c319484b82ca))))) (q (q (q (q (w 0x2cc06f4f8390aa 0x1ada7c2c0890626 0x5545654f878492 0x22da7c5c1ed1f13) (w 0xdfc63e4f8d82a6 0x197432b8c909f1f 0x3e4e170873a9f23 0xdd4608c2591821)) (q (w 0x26c27cac38d06f2 0x2d72608c3791822 0x2ae45b0862f023e 0x4e41c088be96bb) (w 0x3e5e5b787c4917f 0x3dea760c3cd1d81 0x18845e34f99889e 0x3e7601984c29f37))) (q (q (w 0xef27cfc1450b31 0x1ac27d0c7730ef6 0x1c4c26d86af04e2 0x337c54d44db8e2e) (w 0x3e9602b84909f47 0x136a7d3c16506ed 0x3c40ca4fa98bca 0x1bd453d4fab8326)) (q (w 0x2a6c3368c509f5b 0x1fa453d4faf8f72 0x5e641581789f63 0x3c027d9c91109b5) (w 0xdd2780ced50ad6 0xdca7dac3731d1e 0x3a3e19b8d591d1e 0x299a6d1c13b1b45)))) (q (q (q (w 0x4ec0ca4fb78bbe 0x3eee01783529f73 0x328223ec7ff08f9 0x25ea650c37b08da) (w 0x1aba4bdca7f1d8e 0xaac7dec6b11e7e 0x62a155c7170e26 0x1746434fbf8266)) (q (w 0x321e1c38e4e80bb 0x393e0af812b0321 0x36c7e0c7e714cd 0x64a7e1c7170e2a) (w 0x49c2234fc582ca 0x3f1e103818d0266 0x3f0e3708fc314f5 0x300638b87131801))) (q (q (w 0xefc1e683cf12f5 0x29ea4bdc7130e32 0x4647c54fc98f9e 0xcdc46d83769f97) (w 0x17542ef84da91b7 0x1f6c53f4fcd94f6 0x296c51e8473083e 0x28142e885e51f9f)) (w 0x299c7e18a711f62 0x1fa3 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,4612122914324513988628),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(20,9887797135016103903245),(37,10551960982613844508679),(39,84929621543246900267909127),(46,7969822193993922060423),(62,178283314408939000453610389508),(86,3137877),(87,9887945740058838016004),(94,544759511306622050728527675525),(96,108313439240333),(97,515044718053547161499015979150),(98,47522051017481406482645613344060481540),(109,9187550532977523703905),(112,127558517104804),(115,8301827550826086908040),(119,136904768684185),(135,14942159953224739758086),(146,37783433305411992103944221),(188,1950072384023330824),(217,8633945525140149616802),(220,62870636581021727692275848),(270,972895731106496665),(271,16711876777),(272,140204444541154),(273,1040449724912705683),(274,41210611658986026705938331489403060372),(283,1315075283132653572),(284,1315079681447600132),(294,810742502202318980),(297,89464348038143194538647559),(298,1324083581899038726),(299,1324114368627269638),(302,127006881996969),(308,1035923583082487942),(312,954875284611965093),(317,8707908162161151910055),(320,8523364151435908554902),(332,136904768684201),(334,65289410611503914898604180),(337,307041168527758110209454997532),(341,129208186994856),(377,131404995559591),(390,8633945523490613698722),(393,8633945523490613641361),(396,3579091735399373381661),(406,136904768659609),(410,1801471740275482642),(418,136903559659584),(420,1866130252360779871084523250941964),(424,105181121517887267174752284),(430,968375086901174407),(435,1121523864859771033),(439,1445708812874547232),(457,9187347846801680384148),(462,101709120864280),(463,101715093749800),(470,126035017979635242799349786),(472,9298023808193998979227),(476,124258908332187),(477,314474552673922235021151223861),(493,207993875794555024665588318212),(494,623979815286658158755778363540),(495,8633945525139679756445),(498,9335106447525364908189),(509,9187383865151929393300),(511,1135011022027219100),(527,38388006895679902000398401),(535,139654687866976),(541,80273342496835),(546,887298196832829572),(547,896305396087570564),(548,950348591616016516),(549,124804368744580),(553,1459208065542299652),(554,1459212463588810756),(555,1459212463857246212),(556,9408956488511255027847),(565,954875284611965060),(574,252563344724350999821138575364),(582,8191327264457945718919),(584,963883583378350214),(585,1035941177416278150),(586,1035945575865442438),(594,37783433354953239219109968),(603,136901278269492),(615,1513259508011958288),(617,15053020595190753755202),(619,923326993851793540),(621,129208187257032),(622,932334193106534532),(624,7748752081750438496603893685411872),(625,986377388634980484),(627,119860593524899),(635,703177750449056501326776868884),(641,995412079304810661),(651,886471457437845056170932953120),(653,108202698242201286787850310),(655,124825649582289029129879566),(699,981902380739747986),(724,10330415389651463372805),(729,122608969900183),(764,1531276106215890964),(766,129661795582611912733114394),(775,9224371956933029240979),(844,2398355975300804935697),(868,1261055728781828104),(869,972895731307806868),(887,1441187619047702557),(911,200118431744044),(916,76471494859125663271723153),(925,1648378493358686254),(926,1648386740299874350),(935,1144045712428351662),(952,1860056471401291838),(961,562996686222671901),(969,1148557008368713906),(973,1148555905367113890),(975,1144052860663316666),(980,1720444884831887425),(982,1724948482110406726),(991,138555311210687),(1001,314466089824205014045945143321),(1015,22972247214609227875139588),(1016,1751936540138848260),(1017,1769950938648330244),(1018,29319919527919614859722817),(1019,3579082729299630407745),(1020,19647332235247982129479712),(1021,1751958533056086060),(1022,1823994134176776196),(1023,1842008532686258180),(1024,7748447747163028619411),(1025,137454121820307),(1026,136901277777972),(1027,53199193175658590463164552),(1028,3547445),(1029,1769972931565568044),(1030,66798649100343070398029832),(1031,214020291254243630300654520572190951057104303491694596),(1033,3318029),(1035,3481873),(1036,3547409),(1038,12987079838376621506589),(1039,19647332235236435579551764),(1042,15790975927630359339028),(1044,3514649),(1045,3547417),(1048,3350811),(1050,572025878662783005),(1051,3547421),(1052,3383583),(1053,3547423),(1054,3252517),(1056,3252519),(1058,3350823),(1061,999917878962200729),(1062,3481897),(1064,3547433),(1065,124826092160020613624643610),(1066,14352044320389790793794),(1067,62870636653085369849487502),(1068,14499618272979467206722),(1069,1819512527466643500),(1070,1842030525603495980),(1073,12618613370846498709529),(1074,14794766178158820032578),(1076,1711489362825265260),(1077,12986944727637142274071),(1079,38091780385586974664184160368549709326000882597894),(1080,14942340130748496445506),(1081,126035018123768025208995866),(1082,9408812373322977894601),(1083,7969862722541807911060),(1089,3547457),(1090,3318085),(1091,3449113),(1092,3318097),(1094,11363577188362718978073),(1097,1878069772278267964),(1098,3481929),(1099,3514697),(1101,3318109),(1102,80273342496875),(1103,11806208974137992675345),(1104,756685010740740136),(1105,900800198816596040),(1106,954843394345042004),(1107,864771401797632064),(1110,1134987379439861884),(1113,309516142871316460355549659165),(1114,4686035995259021303868),(1115,1787965337157812228),(1117,1121523865061073049),(1119,99517748945029),(1121,37783433251362199170162708),(1123,1143994578694602878),(1124,963850593599782998),(1127,1035908187637710950),(1129,684627416702812184),(1133,8670933601524328603814),(1134,1008886589873487968),(1136,14056914437307206746182),(1137,1585381974309847072),(1138,3449191),(1139,3481959),(1143,136903425425472),(1148,1783486482179801134),(1149,810728206269186100),(1152,657604719426961424),(1153,1860053722890649650),(1154,8634116662475946819734),(1155,864775251229179968),(1156,9335065929974743187604),(1157,940899719710366487994025615420),(1158,1040455222470844551),(1160,1121523864994226360),(1161,1134992872366907445),(1165,118209849352345),(1166,51177427936563469212387987540404125700),(1171,1589839396126556220),(1173,1062977067220328529),(1174,51177427936563469212387987541813526534),(1177,972894631460675720),(1178,2629913),(1185,65289115531156028491219080),(1190,548888),(1191,123709353959560),(1202,136901949825159),(1203,869295895300300828),(1207,136354073264332),(1213,1058463014783000629),(1217,1121518367436087446),(1219,186922681524277),(1221,815235655193903188),(1223,120960709206217),(1224,123708548259973),(1225,887298197302730884),(1226,136349710737540),(1227,117111478493331),(1228,1044962122311188649),(1229,118211795869897),(1231,15053034108739421585474),(1232,959367887847760019),(1233,99517144965267),(1235,761196308224704647),(1237,175926222905361),(1238,8560262138234817093768),(1240,77077654905419305472770198),(1241,8634089654623218638983),(1243,4612235510912603635741),(1245,572017632325673008),(1250,7859069664260307075112),(1263,8486403092793753395252),(1275,983027757818548728225922727940),(1287,6789217068525546537093),(1289,810733703222796349),(1291,63777626147688221615734916),(1293,389300641935232441916208542080816939974673),(1295,17114652841),(1297,19647258416744840498020384),(1298,117658684162199),(1300,136349240836228),(1302,6493974569610130817105),(1304,262468981064678267941168398340),(1349,12618036868861838114889),(1350,12618036870511105556559),(1351,626473226892776360596723966005),(1352,2892073),(1353,2892057),(1354,29319919527889374464344072),(1355,309514329740841444447195701270),(1356,104465954152598),(1357,1720444885033271358),(1358,1540282755446382614),(1359,6383316631413488566420),(1360,114860497212369227316109380),(1361,1720444882952806462),(1362,1265563178176659478),(1363,28412966809682178847457288),(1364,12986944728738600427593),(1365,1540284404713701398),(1366,1022438075987951764),(1367,869294245831483545),(1368,1139528917520589001),(1369,3383639),(1370,2810185),(1371,255044061059611549399232200712),(1372,3416445),(1373,14056855885013754445856),(1374,37783433305410893599178784),(1375,37783433354953239219109920),(1376,7564052382712138514580),(1377,136904298799288),(1378,1071984270166614182),(1379,103366241099924),(1380,66498963579883003948712076),(1381,28412966877236173258014740),(1382,1265563178176757782),(1383,1540282755446104086),(1384,12618144960200697258009),(1385,1130524467246309524),(1386,1531274456680013844),(1387,130857454854319),(1388,3383679),(1389,38388007008281438160666684),(1390,4686035995259021279292),(1391,1013428127551529110),(1392,7969952822025367494789),(1393,11363464594523139842073),(1394,11363568183911840456729),(1395,1540284404713701401),(1396,2892119),(1397,98964503232564),(1398,977380080823631924),(1399,977386677893398592),(1400,119307279958088),(1401,119302649348120),(1402,119307280056392),(1403,119303454654488),(1404,8117540287063797440665),(1405,1121524414547656776),(1406,38386973864499874327928857),(1407,563000535318749216),(1408,8456732736),(1409,274854729019115366590001463342),(1410,3137889),(1411,1724931989905735712),(1412,28412966877263664068984852),(1413,101715093651496),(1414,3449141),(1415,3416405),(1416,2892117),(1417,139103792021700),(1418,1062973770363863209),(1419,12654903335411828523040),(1420,29319919527919614859722784),(1421,3137845),(1422,3514721),(1423,2892097),(1424,1445708813008764960),(1425,38386973832971928358617110),(1426,15827743316089871400992),(1427,1878030185027371028),(1428,14021056788617746849869),(1429,3449173),(1430,1866192158128120523177374324523020),(1431,115465033918161135642271766),(1432,1927609368179343420),(1433,2892085),(1434,8117540287063797440645),(1435,9150490364358582894632),(1436,2810177),(1437,127008023060646),(1438,689132662241525788),(1439,8117540287063462060180),(1440,6198795141428650868776),(1441,1116976830227316788),(1442,3514653),(1443,262470492037476332793191841836),(1444,1148549309102653602),(1445,38386973864499874327928852),(1446,1585320400987488321),(1447,136902687924377),(1448,7933005284632488460420),(1449,6936804533563641110676),(1450,101167016362047),(1451,990910129817165977),(1452,855785095612776583),(1453,9335025395928627650708),(1454,15385147554160458506269),(1455,1053947328648847525),(1456,3416373),(1457,1265544484197122068),(1458,1535760461839237140),(1459,25692699239112873404039188),(1460,119307279974472),(1461,1139511872942481556),(1462,855785096015585430),(1463,1148546560659128482),(1464,3137857),(1465,1724914395571945504),(1466,27808430103891370167140360),(1467,3514709),(1468,1044936279962443912),(1469,3383655),(1470,1720444883154198590),(1471,116010826121366),(1472,15384967400829514850324),(1473,1144045712428294318),(1474,12544348966810663755796),(1475,703187724824897537175839735820),(1476,12349366422),(1477,262466865186185465618499870747),(1478,3121461),(1479,1715904446934171668),(1480,109413756452999),(1481,1391681012522254396),(1482,14020097521897922011165),(1483,139650863194285),(1484,15385147558008749203476),(1485,7969952819276588228756),(1486,972894631594893460),(1487,65289410679057909309161617),(1488,1711489362825265212),(1489,127558517137613),(1490,136901613223960),(1491,127558852591782),(1492,990910679573217485),(1493,1855518784765788192),(1494,7121289990348647751840),(1495,38388006873149807692054560),(1496,65288783422205409042309253),(1497,2629929),(1498,1044959372659728548),(1499,101167217803412),(1500,136904701427878),(1501,1017933926403367090),(1502,1387154318989631508),(1503,8560262140434176311432),(1504,8560262144832491298952),(1505,123314344747336099095494722),(1506,8560307180828496044165),(1507,1585320401457348673),(1508,136904768684213),(1509,117657945956485),(1510,21103746043025664075431042373938323519),(1511,572010483352567861),(1512,13023964316573926596628),(1513,29319919505397767626555414),(1514,3449175),(1515,3137879),(1516,1441221704109391904),(1517,1441221706257014832),(1518,3449161),(1519,257520848090832965900827885576),(1520,13023869734385554604040),(1521,257520848090832965900962103304),(1522,257519336601526065335468851208),(1523,136899399237656),(1524,136901815607429),(1525,3121495),(1526,9335106447525834768546),(1527,3449129),(1528,8523409192380991725769),(1529,12618144956902162448454),(1530,38386973855493775927328800),(1531,31240779577655527425639675988981227375052806209540),(1532,12618144956902162473030),(1533,118761685827731),(1534,1711498158918287420),(1535,846777897163571373),(1536,129208187003049),(1537,13825794191),(1538,38387896215219308503482400),(1539,572024229395562561),(1540,136353871487108),(1541,3514711),(1542,137454121795771),(1543,262470492037476336092465086468),(1544,631420149206582900915682164886),(1545,12544222866021097578525),(1546,1121513967375269952),(1547,12618036865012607426579),(1548,1711437685778513980),(1549,37782916796576829731733536),(1550,29319919527907518889558048),(1551,7084364959959796064320),(1552,37783433354950489835978772),(1553,9187307307807158878372),(1554,19647332235247982129446932),(1555,37783433305411993916112928),(1556,1544788004811014176),(1557,990910679572709509),(1558,37783433354935644885319712),(1559,37783433354935644281241632),(1560,1860039978257006617),(1561,436896997308571656),(1562,139654620504151),(1563,2695465),(1564,3468402264857574031380),(1565,227806659927586938473215590408),(1566,9150431838457100951686),(1567,1261055726567235604),(1568,37782326446705681365180436),(1569,574472488588319747308102787092),(1570,114860497212360430753120276),(1571,38386973855493776128655380),(1572,1783483730447679532),(1573,4612100396326377136148),(1574,990910679573217481),(1575,127556503052325),(1576,314470321470415540720478142508),(1577,106390158035979087915786269),(1578,1144051206965936180),(1579,1585336894333091872),(1580,10330361346455935041553),(1581,1873533183275270176),(1582,1017933926738911410),(1583,1481701871268839432),(1584,15200680126069894455316),(1585,4612100396326712680473),(1586,7261949420530040974526888299511846),(1587,1071984268623085677),(1588,12654934849062871531528),(1589,14020088513049064480837),(1590,32947139699609123953328172),(1591,108202919607636519910301769),(1592,6936791021115223023769),(1593,7121289990348714803263),(1594,139654687866944),(1595,12986944728738600034329),(1596,1711498158918287452),(1597,1531305793096949828),(1598,103366442524836),(1599,1017928977325973682),(1600,69521019982594984262156422),(1601,101167217877149),(1602,136901345706132),(1603,7969961819876021706900),(1604,64079746868077093224218708),(1605,475423382946137693177195593753),(1606,31133234447846165530722324),(1607,99135754459968184181399577),(1608,14610298737421724516418),(1609,8633927506343123763357),(1610,7084401004151520624668),(1611,1711436584052219964),(1612,15385147558010427047996),(1613,16711139452),(1614,139103792021668),(1615,2531609),(1616,103370500236973927715029079),(1617,15384967400829044949012),(1618,65288783476258500376731781),(1619,7379454324941129851014),(1620,828761849185280148),(1621,3800466176181677531144),(1622,11363577184513824161817),(1623,10330361346455935025169),(1624,66497856775238581375606917),(1625,136901815607460),(1626,1139548159443697837),(1627,1265547233580154912),(1628,1265564827779727392),(1629,29319845686869884097691656),(1630,136901949825174),(1631,1139538264241578148),(1632,1531332180906229780),(1633,864776896871931929),(1634,1720444882952634419),(1635,10330320812410021150725),(1636,12544222866021097775172),(1637,138555176222784),(1638,12617996332616565071891),(1639,1144051210187161672),(1640,27808430166941764950343700),(1641,69520245219349387025907865),(1642,12618036865013211799574),(1643,10330505461644010881029),(1644,1544770410342907936),(1645,65289410679057909577621637),(1646,1441221704109490208),(1647,139652338819167),(1648,1121523864859910328),(1649,1585320401323122720),(1650,1855536379099578400),(1651,1044959372659425413),(1652,8597155632980245651604),(1653,1071983720075149383),(1654,7969822190145161576581),(1655,136904701575352),(1656,1040435979876712623),(1657,74961370746404434629689413),(1658,1148524020201046182),(1659,1013431976379195542),(1660,1044962122310475847),(1661,1116998822943662096),(1662,68010010282024888819695752),(1663,1044962122310688903),(1664,7969952822025031950489),(1665,1022420481855627428),(1666,968391031027835033),(1667,386578382959305069783817540949021120692241),(1668,15503769766),(1669,9371810781740125044884),(1670,9298023808193663434908),(1671,131403989008559),(1672,101167217893526),(1673,38387453479834795660148768),(1674,9408852906269715611798),(1675,1017928977191755954),(1676,4686035992510108016669),(1677,38388006850631809420886048),(1678,77077654905420954740211862),(1679,4686022481711024578582),(1680,4686035992509906690070),(1681,140200686035094),(1682,99135754595085519187116040),(1683,38388006895683750760792096),(1684,999919528229519510),(1685,127558517104841),(1686,37782510954692559136620573),(1687,130857454854342),(1688,103372308197990951555842121),(1689,7969952822021810364549),(1690,1720444885033402430),(1691,1720444885033214017),(1692,9298059818841827450941),(1693,4686035992508765700128),(1694,1720444885033214014),(1695,1121523864994128056),(1696,4685909893919564873760),(1697,3791296842547661555304992802129661419673665540),(1698,12987079838376621940768),(1699,1585320401255964704),(1700,1261054627055607827),(1701,106115490029732),(1702,314466089898014508338383159316),(1703,9408956492909435797708),(1704,981897982156210240),(1705,1144034165945630846),(1706,62871559003799854209179781),(1707,53199119357155448965939336),(1708,106115624247446),(1709,1720444884831944763),(1710,119996218156275477900427289),(1711,10330505466592283009046),(1712,3137817),(1713,14130629332913497522198),(1714,12987070831176964505632),(1715,208924121587772),(1716,208915598762076),(1717,990910129817329812),(1718,1711436584052031547),(1719,1720444884831576111),(1720,15385147574503101579341),(1721,1720444882952527919),(1722,299484210213223333887750577621363996172296),(1723,12433582936723997425730),(1724,262470492148165809933201719312),(1725,1040453574143418569),(1726,106115490029716),(1727,999917329072070806),(1728,1135025313731870844),(1729,3800466176181677662233),(1730,940931148534558564588571697184),(1731,1711436584052072507),(1732,10330559509787811454981),(1733,139101174407316),(1734,314466089824205014045408100372),(1735,65289927187891973176606855),(1736,980480551227314684194674253890),(1737,139101174407332),(1738,168797668150216573936684183442075429158916),(1739,210015244607582),(1740,519972560299795235629690440237428496515116),(1741,65288783476248604302254213),(1742,8781695141208057897161),(1743,990910129817288852),(1744,99135754491495030974652441),(1745,68009936535594184767242373),(1746,115465402853049207104331808),(1747,11806488233050628382752),(1748,108312969494662),(1749,10330505466592283009044),(1750,1441220604597854240),(1751,1040449725718405270),(1752,76170185763930494244798588),(1753,115465402853036562720612384),(1754,8117535783463230546077),(1755,1720480069539807326),(1756,1441187618108071968),(1757,1720444884026376251),(1758,623989487689483388551901184148),(1759,579421832775745762476176982148),(1760,1589822351347335190),(1761,1837529677708247086),(1762,1589788262325731336),(1763,29319919527889374464360456),(1764,14905446628855839596585),(1765,127558852821167),(1766,1711471770773463132),(1767,1148548762098712766),(1768,9150584978438899777668),(1769,972894630990749843),(1770,972895731106521223),(1771,1724914395572043808),(1772,999917329072046230),(1773,257520848017045989606123896840),(1774,85771571437601),(1775,1445673074249859080),(1776,1589840494832894014),(1777,15975263196342934249477),(1778,626468995135826796303411855517),(1779,117110941851805),(1780,1860056473280430142),(1781,136354073288905),(1782,1144052852139499615),(1783,959382182840967316),(1784,950360688592978068),(1785,38388006895683750760775712),(1786,4686035998008135876640),(1787,122408425186410819356295234),(1788,14020088513049064382509),(1789,1121517267924459668),(1790,1860056473481756734),(1791,1445708813008863264),(1792,118211795820692),(1793,15532302638996890222600),(1794,12987070831177568526368),(1795,314474552489441282384118153236),(1796,12986944727638081798161),(1797,12987070831177568362525),(1798,1053948428160475298),(1799,103366442524835),(1800,1265564827913945120),(1801,29319919473846178935898120),(1802,959366236432547868),(1803,8560262142083443769477),(1804,7969952822025031950483),(1805,1589821251701587988),(1806,29319919527918515347783700),(1807,1144052860663341242),(1808,999917878962102407),(1809,69823657410009289765077124),(1810,38387896273767753061204000),(1811,1720444885033402462),(1812,66498484090639526938181777),(1813,579420320474669516182225436829),(1814,11806208974138261053457),(1815,1589840495839526974),(1816,999917878961578119),(1817,999917878962176071),(1818,4021732521227411881988),(1819,7674638256168252850309),(1820,1720444884026613847),(1821,1585320400517718048),(1822,855785096216961193),(1823,1148538315999994054),(1824,14020088513050138124341),(1825,12986944728737324933137),(1826,106389051217826614702506001),(1827,1540281106178916377),(1828,1035950524204638342),(1829,1040450275608436883),(1830,8154032906457613582396),(1831,65289927318509556509859976),(1832,1035941177416278153),(1833,7969822200040766210183),(1834,1540298698834763798),(1835,29319919527919614859411478),(1836,999917878962176153),(1837,38388006895683748747452445),(1838,37782510954696409440813088),(1839,1585320401457225760),(1840,314466089897982970496003866653),(1841,16711876792),(1842,7969961822626411495577),(1843,63778253305456582278062212),(1844,1035950523265114246),(1845,569517707998579934010404946054),(1846,7969822190145161560199),(1847,309514329740872988338164072470),(1848,465523892125557326400555437718122614956036),(1849,127558516908205),(1850,6493974569610265034833),(1851,129757943226532),(1852,17614238560735380151456110419145769004),(1853,75262421465556245397282949),(1854,55616491367525793297211525),(1855,136905037242564),(1856,959367887847833733),(1857,972895731307823254),(1858,1044952225699930276),(1859,990909029500231833),(1860,7859128219301800099880),(1861,136904701427847),(1862,12618036868861838041110),(1863,69520355926838725850808488),(1864,136905171460193),(1865,1441221704109490201),(1866,119311306506264),(1867,990910679573217349),(1868,8560118009301033877639),(1869,136903627710648),(1870,828761849185149061),(1871,869295895300423853),(1872,1013430876733325513),(1873,1035925232349929606),(1874,972895731307823239),(1875,4612122917624860639254),(1876,114859759342597481028755488),(1877,137454457340082),(1878,990910679573217413),(1879,1878051627853299780),(1880,12986944727638283100185),(1881,7268863942938726662278),(1882,1261037034668236822),(1883,12544222866020157857817),(1884,3579082729299630071830),(1885,8117540287063193264261),(1886,38388006841624610300231709),(1887,8781695141208057831625),(1888,11363577191111095369757),(1889,3579082729299630407712),(1890,8560307171481238175876),(1891,9335178530960543547549),(1892,972895731106570390),(1893,1121515609998917656),(1894,972894631594926228),(1895,1585320401457348633),(1896,11806208975237504303121),(1897,999917878962176135),(1898,1121518367436087431),(1899,70126036420845093461983364),(1900,7969961829224420794503),(1901,10330505461644010897425),(1902,9335025395928627650713),(1903,1139528917520195737),(1904,8560262141533687939208),(1905,136903425753172),(1906,1116979029519540358),(1907,990910679572709523),(1908,8560262144832692625606),(1909,8781695141207319584934),(1910,999919528296767623),(1911,8781695141205238923414),(1912,136903694680233),(1913,12876304794493026664514),(1914,38387453493361538668937248),(1915,9187469458837173674137),(1916,7563957791726800871560),(1917,20605184100368234344513846969725632540),(1918,11806353092076257116189),(1919,1585320401323089945),(1920,616563660990074482535658275016),(1921,97867676172351),(1922,999919528296767638),(1923,129757943062724),(1924,101166211055763),(1925,8560239617486827618436),(1926,8560302678878136598664),(1927,1148524020200947862),(1928,8560329682881567031432),(1929,65289410679057909309161607),(1930,1040432680939102358),(1931,7859141737249454194841),(1932,7969961814927749488775),(1933,1144037465621381325),(1934,1860056473481699393),(1935,16711876761),(1936,16711950489),(1937,16711868569),(1938,16711753881),(1939,15973802153),(1940,65289410679062857581273238),(1941,68009493773195773224362134),(1942,810740302977540228),(1943,66196437058138960729112723),(1944,8080475631340185878675),(1945,12148088980),(1946,11806479192865823432736),(1947,9298059812248247607377),(1948,846779546632364201),(1949,1148545463832068262),(1950,38388006945224996063715360),(1951,887308094182588581),(1952,71335183664430754255143077),(1953,15503769769),(1954,38388006954232195318456352),(1955,262463237744553761983627837444),(1956,15385147560759206117436),(1957,981897982155882520),(1958,959366236768223379),(1959,14020088513049064284205),(1960,1585320401457192977),(1961,1013431976379072665),(1962,144294679032498808326202026140991415001134),(1963,869295895099072681),(1964,129757942677573),(1965,309514329740850469241991987222),(1966,1067469673342738564),(1967,14093884498193632993367),(1968,12544348973408069525524),(1969,12986944727637813362705),(1970,574474002033391393989526339718),(1971,628944875140655635248625090734),(1972,344404972296493977741264909972591955124374),(1973,544759510679549845812714553484),(1974,1071984268623061157),(1975,990909030104375444),(1976,29319808824936074953621524),(1977,1932097572630618137),(1978,8560118009301033877637),(1979,614083548268970821759007924370),(1980,1008926177124515936),(1981,262470492037476332790507159556),(1982,122060287959187),(1983,99517547618454),(1984,968389931314954393),(1985,2150173130585465956269840052797468),(1986,38883833842328280688153713251624009861),(1987,1062977068563013765),(1988,3468379745756368805908),(1989,3468379745758583398420),(1990,14647012045846229434372),(1991,103366241099940),(1992,119687567288493311217205314),(1993,1648378493358686257),(1994,75264266203015660738723990),(1995,77078245444454833737531554),(1996,17614096571487847391846150224063021060),(1997,12987070831177568526401),(1998,65289669010057028514783365),(1999,8117526774614708363397),(2000,1022421581635739802),(2001,115461787683026678271713342),(2002,963883583378350217),(2003,968375086901149849),(2004,9187537022177701953689),(2005,7969822190145161552008),(2006,1925353),(2007,63473212974271282552515532387802103852),(2008,1925313),(2009,9187537022177567637688),(2010,8486358059002610696360),(2011,1121525514395787360),(2012,65289853400915678338285701),(2013,11363505130768278126597),(2014,8707908162161353261224),(2015,55616491367525793297137797),(2016,16712032352),(2017,1925351),(2018,7969961814928219381896),(2019,4381493223491685054086858595696774),(2020,2089195),(2021,3468379745758583627801),(2022,129208187363545),(2023,5050901887812640683317996861169729),(2024,75264303249650933426020437)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614020,get4 s2614020 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614020 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29ec1c68fb30bd1 0x21727e9cfcd02da 0x2f0c7eac3c10796 0x309439a87331faf) (w 0x10041978d131a9a 0x2b2c0a6837906ee 0x236c32f89ed0232 0x80c7e985cd14b6)) (q (w 0x29c417c8a210e12 0x3ec45028a671f86 0x2a0c7e6838d149a 0x2572384ca7b1f92) (w 0x29ec52687091fa2 0x1c267e68fc91506 0x27b42d3897b19b1 0xdcc1bc8337029a))) (q (q (w 0x25ee7d88a0505f2 0x2acc56c8aa31515 0x109c66cc8791443 0x80c1c6897b0802) (w 0x257451e865f08e6 0x170c2ee85d914b6 0xbe47e68a670e12 0x3f0c5388fb1140a)) (q (w 0xa647e48a8314f6 0x1884631470994f6 0x3f461c182aa9f9b 0x29327e9c7090f0a) (w 0x17742e885e51f9e 0x3ec45028fc314e2 0x3ece7d98a5a9f9f 0x3f663108c6313d9)))) (q (q (q (w 0x25ec2008b731535 0x167432f84730bd2 0x28f43ed8a7f1f66 0x3f447e18a7105f2) (w 0x3f3c4ae82030d06 0x3ec450287091fa6 0x29fc46d8fd892f7 0x17642e68a4d0fb6)) (q (w 0x28147e7895d12f6 0x1c247e98fd11f62 0x8d41a547099f82 0x25ee23084c491b7) (w 0x29ea7e0c3d3168d 0x11cc63247098e12 0x1c247e48a8298cb 0x3f2610184268e13))) (q (q (w 0x2a9a7e7c07b0d91 0x1c227e9c1ed02aa 0x1ec13c47099f5a 0x16e4728818c9f5b) (w 0x9a40308ea49ca3 0x3b660308ed89fb3 0x31965598b7b18c9 0x1c5c389828304f5)) (q (w 0x184249427b8e12 0x3f6e117834a8507 0x299a1a3c3470851 0x1f3c3f38a83179e) (w 0x29ec3ed8a7f079e 0x3eca7d8cfb1140a 0x15dc2ce87631a7e 0x27b41c183370efe))))) (q (q (q (q (w 0x139438c85791f62 0x9ec13480110e2e 0x29ec7e187090562 0x9dc63288468563) (w 0x3ecc36d807b0cbe 0x93c17c8ce1147a 0x1f3c54187e714ce 0x1d8c196895d14e2)) (q (w 0x3f0c38482b1149a 0x3f4413d89d314f6 0x9ee13d8a7b0ec6 0x1ac2158c5c31fb1) (w 0xaaa272c7170e26 0xe641554709871a 0xe0c38442ab8742 0xd9c7d487848e13))) (q (q (w 0x1d8e1e78bce86cf 0x2f7a155c2ab06cd 0x1ec53885330db6 0x36c10187650cbe) (w 0x33845338a5b147a 0x1c4c38a85d51222 0x1fa4502827b0e2e 0xd9e54182ab12ba)) (q (w 0xd9c26d84bd0ec9 0x300435789d3089a 0x9ec38b87130e2a 0xd2a1b3c7850f9e) (w 0xcbc29986931666 0x1dfc10187650cbe 0x24442c48a6714b6 0x9ec38a87190baa)))) (q (q (q (w 0xf3c54182ab12ba 0x1fa450287db14fe 0x8bc38987170d5e 0x1e141b389ed09ca) (w 0x3f347db427b8f9e 0x27b413d8a4d09b6 0x29fc3f48a0506ce 0x1e14155895d0fb6)) (q (w 0x1854628427b8e12 0x2a2c3b68c6e8557 0x3d7c4908bd511ca 0x1bd413d43678cbe) (w 0x12f632f868a84f7 0x164c2cb81370ca5 0x139609b818e89b7 0x10a2384cdff0851))) (q (q (w 0x239463747139bbe 0x10a45d982788e2b 0x1c6602d84928e2f 0x3a3a13dc27b14f5) (w 0x1ccc3db476d86fa 0x1fec476495d8cc6 0x274e3fe8dc891db 0x15024f6cdc90851)) (q (w 0x13cc34a45419aee 0x3a4a502c5390962 0x1fcc4304a3d877e 0x2936184807100d2) (w 0x312252dc4051b75 0x35746484a679aba 0x1ec2584a718cda 0x29ee2ac869c8963)))))) (q (q (q (q (q (w 0x1ffa53fc569116d 0x1e92541c15102ae 0x12423c6c78d0792 0x80c79a4b3380be) (w 0x31be3148c769803 0x1a521d6c3310759 0x4047994c778c3e 0x1024202885a9aef)) (q (w 0x37fe2b08d709b77 0x1b02615c1411855 0x23c7df46c18ece 0x38263128e089d1f) (w 0x11aa79ac13b0321 0x14dc5a34fa9806e 0x14cc2614fb19356 0x3ede37b8bb49f67))) (q (q (w 0x22da272c20909c9 0xcd44814fbf8242 0x146a150c7110542 0xa846488bf708f2) (w 0x2acc2b08007116e 0x233431a42a196f6 0xb6c12b433590ca 0x52228dc27504f2)) (q (w 0x18d66c58d93007a 0x21963d887870f6d 0x126e012849b0fdd 0x1c2c3888e411405) (w 0x2fde1e68352919b 0x2daa6c9c0851159 0xdda7e1c1350702 0x1b9479d4fd18702)))) (q (q (q (w 0x11442378f7a9fb3 0x3f7e1c38f0e9fbb 0x3f861c3841506e9 0x1b4a7f1c7ff1785) (w 0x36dc1ba4fe584ce 0x8a415a4db78f0e 0xdd41bb84110826 0xe044b04fe784f6)) (q (w 0x3fae19b8fd09fd3 0xd4a17ec2fd1891 0x356a7f6c2310796 0x1e3c2694d5b8f22) (w 0x3fc615f82789fdf 0xe9e3c883a70f75 0x3fce31586191921 0x1ada17ec30305f9))) (q (q (w 0x3122181c7210dee 0x1fba7fac403080e 0x3fde2bf858109e6 0x350c2be84f50f55) (w 0x3f726a1c8b71fe6 0x29aa7eec44f08ea 0xe47964ff98cc2 0x3fee0ad85a49e5b)) (q (w 0x3ff6115822906e5 0x3fea7ffc3330ffd 0x5844564ffb88ea 0x1aba801c15d2003) (w 0xad2802c6a10dc2 0x9ec48242b584f6 0xf9613d83e4920b 0x6ca649c27b1925))))) (q (q (q (q (w 0x9ec1ef41b384f6 0x2d7e13d8b5e87bf 0x2fb25b7c27b16dd 0x9ec68e4bed84f6) (w 0x26c613d89b09a3b 0xc4a007c27b001d 0x9ec00a431384f6 0x6613d8018802b)) (q (w 0x3832715c27b1c55 0x9ec6df4e0d84f6 0x26ce13d89b29b7f 0x3792186c27b0619) (w 0x9ec7ca4de584f6 0x3da613d8f689f2b 0x3e127cbc27b1f2d 0x9ec6084f8584f6))) (q (q (w 0x3046160823884f7 0x1b3a803c00f11f5 0x22b2804c6e50e7e 0x54467500b8032) (w 0x3c32806c00f0032 0x401a786c09b0e0a 0x1ac2803c019002a 0x1be411f900f8e4a)) (q (w 0x404e20a8438a023 0x1be411f87250d6d 0x3c00c88a0a02b 0x40661e787aaa02f) (w 0x402a80dc76b0695 0xa72805c00f002a 0xf2c42d429d8bc2 0xf544b4501d8782)))) (q (q (q (w 0x255c08c89e6a03f 0x406e80d87a6a043 0xd82811c7210d6d 0x3c32812c22b044e) (w 0x90c7c74f0d8bc2 0xa4a814c3f7204f 0x38f2815c3290e0a 0xcdc1f98c9516de)) (q (w 0x324c5a94c95931a 0x3f425a9c41916de 0x19844f34fd184be 0x2d660b08b58a05b) (w 0x40be188831d0569 0x160275ac1551d69 0xfa481350318006 0x40d67a18a76a067))) (q (q (w 0x3eca81bc1551871 0x3ece0be869300c6 0x3fda13dcb6f04f5 0x5544b04ff7805e) (w 0x4b409f88d2a073 0x1e2c439503b9282 0x40f619b8fd090e7 0xa2a81fc25f1159)) (q (w 0x3fdc1a9504180a6 0x405e00a90169fef 0x2602821c4110569 0x11cc81a50458c46) (w 0xcdc78a503588da 0x3c543bd8998a08f 0x134a825c6f32093 0x351472f8a830a1e))))))) (q (q (q (q (q (q (w 0x197c0b781170d26 0x40bc149504d887e 0x410e2099042a09f 0x1ffa7ccc4511f31) (w 0x303a828c107022e 0x2fb48134c0f887a 0x2fb4176828aa0a7 0x12ec19e904ea0ab)) (q (w 0x1c14130904b1e2a 0x413e6b78420a097 0x43409088b71fe5 0x168282bc5810afa) (w 0x3c544d44c6998d2 0x11cc63449a98456 0x4166376904898d3 0x26d214ec20b0539))) (q (q (w 0x416e1138989190a 0x1bc47b2cf650da5 0x1c1c2ef8784a0bb 0x25f4089895ea0bf) (w 0x9646498ac6a0c3 0xcdc5438b5306e6 0x418e3e889ee96a7 0x2dba832c44d0989)) (q (w 0x419e1b9828b0592 0x27cc816d0632059 0x21ba831c6711aee 0x1cd446b80eb078a) (w 0x3d147028e57184e 0x11ec31087890ac2 0x5346905069883e 0x1682836c56120d7)))) (q (q (q (w 0x1f9c4f7506f93be 0xfec4a450719aee 0x277c83481e10406 0x107c4ee810113d2) (w 0xfec378904887f7 0x158420f846d20d6 0x2a7482685a087f7 0x41262b08c0b163a)) (q (w 0x41c44f383fb096d 0xfee6bb89ef20c6 0x27c2826c9951a39 0x1f3c4f950638f8e) (w 0x35dc835c9ef20d3 0x248c3dd43fb87f6 0xdcc54e84011816 0x342c12c8789029a))) (q (q (w 0x2dac1f48c931412 0x41c619b835f0f66 0xcdc6548fe71a15 0x201640289eea0e7) (w 0x32545054d779aee 0x6ca64ac1a907d2 0xfec6bb4f579eae 0x35de0aa8d2087f7)) (q (w 0x14742fb84f30669 0x77c0ed85810f7a 0x7b441d8b0f1246 0x22f46058d210816) (w 0x53461c8a9d118a 0x19c41bb8a270ac2 0x97c0d483370d06 0x16042518cf2866b))))) (q (q (q (q (w 0x20ac587853302ea 0x2a7446288bd1646 0x15840a6805300be 0x2a12251c2030cbe) (w 0xde42008e072052 0x17ac32f82030946 0x28a412f833514d2 0x4d4096813f12be)) (q (w 0xfec2ce85791e66 0x314c3118e1a866b 0xd6c82a44a38ac2 0x97c68c8a85204e) (w 0x4a4514808316b2 0x230a2f5c9b50272 0x3dea461c78907aa 0x940cc851d008a))) (q (q (w 0x76c0ef85810f7a 0x20ec587892302ea 0x231445e8c0b1056 0x30e454e862d0c36) (w 0x7dc338840b02aa 0x25f479985eb12be 0x289c1fd8561066a 0xdcc6418b6e808b)) (q (w 0x4b409f8a2904be 0x2a1c4da833716a6 0x3f445144045808a 0x3ccc09c8129132a) (w 0x11ec1504335866e 0x1eac0cc84fb003e 0x245c0d781b10b4a 0x2ddc33588371566)))) (q (q (q (w 0x30ec61c88b91162 0xa862b0862f170a 0x3c427dcbcb0291 0x186e2ce85790bd7) (w 0xa845bb87671661 0x2fb4542862f170a 0x26d45138561077e 0x3444539902702aa)) (q (w 0x7dc799861b208e 0x1144be833512be 0x3484463404587f6 0x5740b084192002) (w 0x9646888373029a 0x416c6428c930482 0xcdc09a8fc318e2 0x80c3108d8c8543))) (q (q (w 0xbb4820816a866b 0xcdc649825906e6 0x186e3f388dc8833 0x10044dc8013066a) (w 0xd6c20c89451ffa 0x4fc096859d07ee 0xa841fd8f33204e 0x31fa316c561008a)) (q (w 0x4fc20d8a170896 0x8a412f9073025a 0x18b465e8d1106ee 0x11420e83370f66) (w 0x4b41ad84188c5b 0x289420cc59d204e 0x8ec68e466b8b3a 0x97c64988c71966)))))) (q (q (q (q (q (w 0x19ac68883770452 0x18b4799812d027e 0x11419b85610542 0x3de43ee900a8543) (w 0x135c26e84a31186 0x4e4316c01b09c6 0x13ec078856102c2 0x16742bc8f3301e2)) (q (w 0x13ee150804507f6 0xab4159841b1ff9 0xab63d9841d09f6 0x158409c81290c59) (w 0xcd43f3897689f7 0x18b62b088c31282 0x128c335c7e714d5 0x13ec829862d12fe))) (q (q (w 0x1004114825f20e6 0xab465e8d1106ee 0x11419b83fb0f66 0x419c46342ad8542) (w 0x3c419b813902fe 0x5fe078816b06b6 0x32cc463823b16dd 0xcdc1b9817f17d2)) (q (w 0x3234451417f81e2 0x233c4568b4f0c5e 0x13ee2bc81490036 0x2fb427d81391795) (w 0x98412c80f1029a 0xab41fd8f3302fe 0x18b62ce80450542 0x112c224879309f5)))) (q (q (q (w 0x9843168be9118e 0x53419b859d02fe 0xa841568f3301e2 0x5220bfc3fb008a) (w 0x18b6078800902c2 0x26f470787c707f9 0x18b40bf82a70566 0x11420e85791e66)) (q (w 0xf720bfc2ad0542 0x2e5a156c35f17da 0x12fc2f44793883a 0x1f4435b8785052a) (w 0x15e409487930dfa 0x111435a44bf8b3a 0xddc12f82290896 0xb2416984bf1cf6))) (q (q (w 0xab41ad83af056a 0x32f468883770452 0x5fc8138337083a 0x410a022c0450542) (w 0x40cc503417f8476 0x325433890708543 0x12fe19b905b06be 0x263220cc1350831)) (q (w 0x5fc453479392ce 0xddc649825f1966 0x1e4c20c8cbd1a22 0xa8425f812d027e) (w 0x5fe02283370352 0x9643c48cf5150d 0xcdc1df81b30f4e 0x245c56382a1936a))))) (q (q (q (q (w 0x2a143178b8516ee 0xa8481344199b16 0x18bc5c28b77122e 0x28a409c8635150a) (w 0x10642bc80f10c5a 0xa862b08a0712fa 0xf9c0d9904316d9 0x3e3c11d8fe68833)) (q (w 0x26d450382a10832 0x307c2f542a1866e 0x10662ce85791e66 0x32a40d990431c79) (w 0x3d5a25fc3370726 0x1bc427d45eb866e 0x5240c087df1176 0x3c431685eb17d2))) (q (q (w 0xa842bc8419097e 0x10ac7074419829a 0x106620c898d1ffa 0x417c4a58eff13fd) (w 0x1b0c23989f9169e 0x235c48b87a70ece 0x22c45878b7716f6 0x2fb4504862f170a)) (q (w 0x28048138561077e 0x93c688904712da 0xcdc15083770452 0x3f9c11d8cb28857) (w 0xddc114842b0bd6 0x1140bf82a10832 0x27ba022c3fb066e 0x5fe022906d096e)))) (q (q (q (w 0x1f444f3862120c5 0xa864f7902d1872 0xfec0bf89f3029a 0x3e94149417f808a) (w 0xad418e904b0833 0x26643c282f50a52 0x1dec1bc86f1158a 0x41ba215c377067a)) (q (w 0x24844a48bd5169e 0x158469b86711aee 0x27bc4c4817f0856 0x34da25fc59d008a) (w 0x12fc4f844fb8f5a 0x12fe02289ef0fb6 0x7d458c862115d5 0x277c3e889e70cc2))) (q (q (w 0xa840aa8949169e 0xa864f989ef0ac2 0x1bc42f5c7c31589 0xde425f89f30542) (w 0x1144f783fb06ee 0x179479442a182fe 0x1f9c20f89e6897f 0x18d613089ef13be)) (q (w 0x279c101865f1eb5 0x18d45a7905f1292 0x18d23c9c9ef0ac2 0x21bc46b4635808a) (w 0x18847028409080a 0x5440ab865f066a 0x417c4a489e70406 0x1e243c98635169e)))))))) (q (q (q (q (q (q (q (w 0x27bc4ee83fb0ac2 0xadc5a34335808a 0x1e4e00e87fc8c6b 0xa844f78335096d) (w 0x1a7c6214335808a 0x22c45bd86c30ece 0x1f1c4f886210afe 0x1bf43e8823f13ce)) (q (w 0x27a44f7856113be 0x2c3c46b8efe8d3f 0x18843b3c57f0d87 0x25244f387c713e2) (w 0x9ec34f8b4f20be 0x93c130833513e6 0xfec2b0817f0542 0x5fe02289ef1312))) (q (q (w 0x2012150c7e913dd 0x32fa022c04502fe 0xdfc4f7417f847e 0x1160228335871a) (w 0x1b421fdc0992055 0x18ec4b7469f8e86 0x1eb61028f628c77 0x1f0e33081f51cad)) (q (w 0x2016188825b0525 0x395a437c0831451 0x1be4358496783de 0x188c75c4a178e42) (w 0x32fc15a4a2592fa 0xbac5f68f391a06 0x10e2175c291052a 0x20c4564aeb841a)))) (q (q (q (w 0x324c1b24b31811e 0x22dc7c84b53826a 0x90c5bc82ea970b 0x5e60bc88c485d7) (w 0x1acc358803f1eb9 0x307e3108cd096f3 0x30ee09f812d1159 0x5ea4b3c66112cd)) (q (w 0x97c5144c71996e 0x23c041844a98ff 0x268c37c82eb142e 0x192431d42eb8486) (w 0x1c8c22d86b68c77 0xbae1ca82ea9347 0x106250bc19703b5 0xcf45628529205e))) (q (q (w 0x10661308f1520b2 0x3cac1058d1912f9 0x3236204904e9907 0x125264ac1ed02ed) (w 0x32de26384cb0a42 0x34c265fc2610855 0x534490841917aa 0x167469086711a6e)) (q (w 0x1be42b08a3f136a 0x320c4c8899499e7 0x1d7c35b4c8399e6 0x24c1228461052a) (w 0x35dc4af4cf38df2 0x320e54285611906 0x1ada3a5c74b0921 0x340e37f824508c2))))) (q (q (q (q (w 0x320c698c7d5150d 0x362e6bb8a869907 0x381e1c5895f150a 0x381a70dcacf0699) (w 0x320e2b08c830faa 0x1a84703c26120b9 0x248271ecf4300be 0x1f9c64147158e2a)) (q (w 0x11847888cb69907 0xe2c4ca8161048a 0x25f273dc09b0dfe 0xa76080811f053a) (w 0x158475cc14d0f85 0x349451f4f118c42 0x3d24031809b1122 0x405411f844d052a))) (q (q (w 0x287c13d8a73063a 0x3c4437c89b50716 0x1fb47e683cf12be 0x10740228a8514d2) (w 0x3484536427b9906 0x30645f58a9c9123 0x224431087c2943f 0x197c50f48918ac2)) (q (w 0x3c542f58378943f 0x19845e345eb84c2 0x2fae64f8176978f 0x1ef428982e9168d) (w 0x187c3098b2303be 0x20ec49183cb0782 0x2f3c3e181f50816 0x53454e88c51816)))) (q (q (q (w 0x349632f8a2b0ac2 0x128a794cb91088d 0x1bc42f54f33823e 0x1f3c0a688908bd7) (w 0x13ea448cc8304f6 0x2bd42398f398ac2 0x255a57ac6fd0532 0x32fc5318af51aee)) (q (w 0xe342b0859d14da 0x2ad42544af5934a 0x22443e78af49eaf 0x1fd2448cc8304f6) (w 0x106453b847319be 0x15842ce89bd1486 0x1f3c310838d0dfa 0x1d8c13d8f11169e))) (q (q (w 0x350a3fac0451122 0x2ae47a4857f005a 0x5640ad8479161e 0x3e6c3e18b1911ae) (w 0x17ac4ac81f50cc2 0x1fd42f48963092e 0x15842ce85790ec6 0x1bf414c838d079e)) (q (w 0x3c447e6894d0c42 0x114641827b1122 0x1fd623987f68bd7 0x31a23fbcd251935) (w 0x8fc226829500c6 0x3142448c31d202a 0x2f3c6ad8e5f0796 0x10045be87bd03ea)))))) (q (q (q (q (q (w 0x235449188911f2a 0x197c5f98ab31816 0x26e453586fd1512 0x2246239838d1456) (w 0x19845a68c6511a9 0x1f3c4484af5849e 0x29d2448cf251482 0x16743fb8891197e)) (q (w 0x320c53580450ac2 0x9ec1c685eb1372 0x1fde3308f8a84f7 0x9ec4b088918232) (w 0x320c2f58a6b008a 0x17ae757891e84f7 0x29a4634c7eb140d 0x34963f489fe9907))) (q (q (w 0x34926a1cf2513f1 0x9ec6418d258fce 0x18ac30c8b469907 0x2a6c1df8c729d5f) (w 0x248c1ce8c738f4e 0x22f460581191572 0x2a7461c832703c2 0x15843c4865f1cae)) (q (w 0x2a143108a0704d6 0x3d6e3eb8a869e23 0x9ec503814d1e22 0x31ca788c0451906) (w 0x22c45bb8ad9122e 0x15e411281010afe 0x31ce3c485610b3a 0x7841048d2d12f9)))) (q (q (q (w 0x2a1c32f832718e6 0x31ce54286210d06 0x824747833f1451 0x25f420a8fe116b2) (w 0x257c63986610632 0x1141358561073a 0x3c4413d8a071906 0x31cc08c876698e7)) (q (w 0x2a1431080450ac2 0xe1478747679906 0x23b6476871e98e7 0x3d7c54d83c905ce) (w 0x248c3d387a31e9e 0x22f46058ab91bfe 0x197c3c48621153a 0x37d40e58adc9a5b))) (q (q (w 0x252c1b38d429d1f 0x2a6c0e5868e9a87 0x22c45878ad911ae 0x216c3fe81210afe) (w 0xf241eb8d430e6a 0x28040ac815b1d1e 0x1142b0859d197e 0x197c310898d13ea)) (q (w 0x534135839d1416 0x34b650580451a5a 0x197c6968119206d 0x18843b380451416) (w 0x1f3c641827b1412 0x9ee3b387e90ece 0x16842378fdd20ad 0x248430c8b0f17aa))))) (q (q (q (q (w 0x22d40ac815b123e 0x1d9e6908d370ce2 0x3fd2641c763150d 0x2c443454d2d916e) (w 0x377c2114b118afe 0x377e2b08d769a87 0x3a3e11382290519 0x9844cc84bb0525)) (q (w 0x11ec23c8f7a9e1f 0x81c29e893a88f3 0x5740fa8f771646 0x1f8c20c8a07029a) (w 0x3c4651f89b50b3a 0x187c4918c5110c9 0x2a2c58c8c0b0c22 0x1be47888a7308e6))) (q (q (w 0xf2c1e08d410e42 0x7d45e7840b077e 0x16742f38a3f144e 0x197c18c897d0af2) (w 0x281a788ca690ac2 0x1f847888f5d8fc6 0x1f245434f6392be 0x9ec0228f631eef)) (q (w 0x14541748d989ec7 0x20ec49181df0f7a 0x2a7427688c51816 0x197c2b08b230f86) (w 0x145620581f51a82 0x39ee2f0859d1cf5 0x19c4236844d1611 0x3cac34d84c90996)))) (q (q (q (w 0x15842f08e7b053a 0x265214ec6ff0136 0x37ac832469b99e6 0x2c2630886410afa) (w 0x1ec47b4877302fd 0x235c5878b0882ff 0x18443478bf508da 0x7d45e783bf02fe)) (q (w 0x1bfc04d89b50ac2 0x3ccc4be87210cbe 0xa74503817f94d2 0xc6618c897c853b) (w 0x11434d87e30539 0x3d8c13d8f7704f6 0xa764af838b12be 0x9ec53487cb1869))) (q (q (w 0x3f2c0224b098cc2 0x9ec53487e5140e 0x2b2a61ac29d1612 0x5547ae81190406) (w 0x11414e8b09186a 0xf2c28a429d84f6 0x20e40ee4515979e 0x26ac584c19f10f2)) (q (w 0x22dc42d882d018e 0xf2c1e08d410ffa 0x24ec5e7840b02b6 0x25f451381e1040e) (w 0x4840868a871e66 0x19c47c54225844a 0x2c3c7fb8b80905b 0x1f6c13d4c3596c2))))))) (q (q (q (q (q (q (w 0xe3465f427b853a 0x2acc46a8b4c997f 0x39ee1018f8899e7 0x2a2a64ac1551929) (w 0x2a4413c4ae995d2 0x31661008c589523 0x2a72795c201195d 0xefc1a9417982f2)) (q (w 0x5e633881789ec7 0x36a7b4c43d1f31 0xb2c1264f7b8e62 0x3e3e0428a289f17) (w 0x3e56230824b0d65 0x2ae0d880ab1a0d 0x281a64fcc9f06a5 0x3e963f18f998fb6))) (q (q (w 0x3f2e39f87411aa5 0x26ec5ed82e91611 0x1c6e4885b105e 0xf046a0815b0ffa) (w 0x2f3c0fa85150796 0x484799865f0816 0x2447c74007821a 0x20be3a08ebe85d3)) (q (w 0x2f3a584cb711989 0xb1c3584ebf877e 0x2f3c5434f8f9f7a 0x1e5432087b09fa3) (w 0x18440fa8e1c8c83 0x1eda7eec7e114d2 0x160439888b115b2 0x1abc358844d1eda)))) (q (q (q (w 0x1ec43b987871f7a 0x1c843208deb1fba 0x3afc3e48a870dee 0x3ccc4be865f0ac2) (w 0x29a47d287c9150e 0x29e400389ef0fc2 0x3e943e48a87144e 0x28fc4f787e114d2)) (q (w 0x1f6c4ea4fdd8fb6 0x36a7eecfdd1fef 0x372c15a50299f96 0x1e0038c46a057) (w 0x43423a846f1fc5 0x16042be8bf30242 0x247c4908b0f17aa 0x19443b2873110ca))) (q (q (w 0x1134020846b09fa 0x1abc3588f8f07f2 0x15e437086a11f7a 0x197c39084970ac2) (w 0x29e4308800687f3 0x1ea2003cfa5144e 0x1c8400387b10f0e 0x2a2c605892308e6)) (q (w 0x3ccc4be83f914e6 0x289c4f789d51f4a 0x1f24543865f14f2 0x15847ee87db14d2) (w 0x29a43e48a871d7e 0x1f843ed89ef1f4a 0xfe63708e76800f 0x290c432cf2512c5))))) (q (q (q (q (w 0x3afe4388dba9cef 0x5ea7eecf25128d 0x1ec7094fe380ce 0x239c362502d8406) (w 0x1ec0fb871291cf 0x40be20587bc8e27 0x142a819c16d1749 0x116c328854f016e)) (q (w 0x8c41a546518e5a 0x32c60998cb08e5b 0x69a584cb091849 0x182c2bb46098c12) (w 0x33141a640fd81fa 0x21e443d8ad916c2 0xef2305c40b0842 0xef619e8c0d01fa))) (q (q (w 0x34a25f8c5c717e1 0x17144254c0d8cf6 0x22fe19b88be9097 0x268a5acc38b16b1) (w 0x171472749a38dee 0x12fe1d084be9a53 0x28c2417c6eb105d 0x159c7234a318882)) (q (w 0x1fbe21e87ee9c8f 0x11f2727c5c31e01 0x10fc24d447d887e 0x2c8e0fa8b228937) (w 0x3e12620c62f1881 0x1bcc7874f01801a 0x11e621f84789e1f 0x36da7b8c5671ee1)))) (q (q (q (w 0x40941564db78eee 0x10663768418855b 0x126a50dc1e51435 0x84478040498092) (w 0x2d761ec8b5c8937 0x38724b3c15512cd 0x33cc5fc4f018ac2 0x3e944168a8699e7)) (q (w 0xdea7c2c7db12be 0x1f2c53450378eee 0x20b454388912083 0x1f6c4f7895f1f4a) (w 0x3c4434d817e905b 0x2a1c003882d0716 0x5fe3ed89ef1f4a 0x3d0c20c85291665))) (q (q (w 0x1f840bf44199e4e 0x128c4be417f8f92 0x1f6c543817f1f86 0x1f6c5348f851f4a) (w 0x20b60f6895e8d37 0x1a6a448c0850991 0x150c007469b8fc2 0x2fb45ff454b8a96)) (q (w 0x257c1c08f7f1a3a 0x1f6c4da833702aa 0x2cce0a6869b02fe 0x3e943ed87f712bd) (w 0x1fdc7e18a248fef 0x1f6c599817f0ac2 0x5fe3ed869b2082 0xd3a34dc1f702ed)))))) (q (q (q (q (q (w 0x3b940c747f7846a 0x2c265848422944b 0x2502599ccf90f79 0x31c24a0c1fd0406) (w 0xa8a5ffc07503fe 0x108c17d8301074e 0x9ba638c2031f92 0x102c6384cf99b92)) (q (w 0x44c82488811246 0x5fc3d0895f0232 0x3e9432f89d514f2 0x356c6e484248227) (w 0x2b6402687fd0816 0x23545fa8e571106 0x7f431183bf11be 0xd7c08e810b18a6))) (q (q (w 0xe047e1833712fa 0x29e40bf81010ac2 0x1c7d2865f144e 0x27545348a870226) (w 0x4132003c7c90fb6 0xe0419b88bf1952 0x2240c6410b936a 0x4760aa8d1e8227)) (q (w 0xe2c003c7e1000d 0x892629c11912be 0x4042bc859d029a 0x197c08c895f14f2) (w 0x2a1c28a8a69150e 0x14561bf8006844b 0x5fc0808b6b20c1 0x314c0bf4b6b8fb6)))) (q (q (q (w 0x29e41124c538fb6 0x314c3e48a69144e 0x1f6c0038fa502fe 0x5fc28a89ee82ff) (w 0xbac5b542258fb6 0x1f6c0bf89ef000e 0x11aa003c7e1044a 0xdd20bfc4b309fa)) (q (w 0x3d041fc42258ef6 0x2ccc2d042eb8d42 0x1ef2259c40b0ce2 0x1dec398837b0802) (w 0x11b40a686d30daa 0x2acc56c8bf30b46 0x3c22545158cbe 0x2b32599c0150032))) (q (q (w 0x24ea5b5cc9502aa 0x36945e64c5380ea 0x397c6cb8aa30f6e 0x11043b488df124a) (w 0x347e5668176979b 0xccc0a88beb069d 0x15a40a88d1e8667 0x2a96552817697d7)) (q (w 0x1ef472f85351d7d 0x2b6432f8e39205a 0x5f441588df1042 0x2c4a68fc20300f6) (w 0x293c35086e508ba 0x24ac8164b13800e 0x3e3c543865f1a3e 0x1a8437087210f92))))) (q (q (q (q (w 0x2d847f68a2714f2 0x28fc03d817d1046 0x29a2495c2031626 0x1f6c4958b138fc2) (w 0x1f6c4f7492b9fee 0x1f6c4af492b9256 0x2d6a495c92b1a3f 0x5da6d2c12f0ade)) (q (w 0x19840aa86931526 0x24ac7ae4a9383de 0xf42cd492b8fb6 0x3afe2348ce71c73) (w 0x392270c4e10d25 0x11045f943138626 0x8d428d4f11887e 0x2c40a081c89e83))) (q (q (w 0x1a843728bb49e87 0x1ea43388e548dcb 0x3e163ed8a4e9cab 0x26a42155041800e) (w 0x26a613086b9071a 0x1bc4703805f1331 0x26a46708e3c9c0f 0x26a62ce86f1071a)) (q (w 0x197c2d185671799 0x218a5e6ca07150e 0x5540bb88211566 0x41044d48a070406) (w 0x192c4b748639256 0xbb415a49a98c7a 0x338471e842aa08f 0x29a44d286f1071a)))) (q (q (q (w 0x9842ce904110c6 0x102c584442b9256 0x2dac3b888208de3 0x2a1c2058671192a) (w 0x10ac3ee8a070f96 0x2b14650442b8fc6 0x1edc20087310daa 0x197c28a87691546)) (q (w 0x37a28acad91566 0xf4442d41b7836e 0xcf41bd43c38786 0x1f2e198834c8ee3) (w 0x100436b877b06e5 0x2cbc551846d0e62 0x2acc56c85a30b4e 0x1cc467585a08daf))) (q (q (w 0x347a431c7bd1546 0x4bc47d442b8856 0x32860978a289257 0xf2c1a982b90851) (w 0x266425a859899d7 0x1bce37987730eea 0x139c00a80190889 0x16824ccc46908c6)) (q (w 0x23e2220c43f0882 0x169c59789f70a32 0x38f602f837891f3 0x11d60348475154d) (w 0xf94820c7510f61 0x1de434f86d12097 0x412c36a504d8eea 0x17b437984b504ba))))))))) (q (q (q (q (q (q (q (q (w 0x193c826859916b6 0x167413089b512fa 0x44408086ed0d06 0x1b2212ec007149e) (w 0x1ec2af8155159a 0x16742f68a3f0b2a 0x11f225ac64f0d06 0x20ac28c817b00ce)) (q (w 0x2b645e685a7165e 0x80c32f87b31566 0x133c1a8447d940e 0x19c3f888a91196) (w 0x5ec62c868f0d26 0x1e8423e882111aa 0x80c513865f000e 0x12d424b8155140e))) (q (q (w 0x1ae44be8a0713aa 0x41408a81110202 0x2c4c527825d0cbe 0x9763f1842b000e) (w 0x11d21a8c1571fc5 0xb9c551442b82ae 0x11f647c8b2f0b46 0x9e212ec25d13dd)) (q (w 0x1f6c12e4347868e 0x2acc56c847c84bb 0x108c2028dc888fb 0x9747bb44b58852) (w 0x220c4288346899f 0x1bb63d08c9a868f 0x5ea12ec25d099e 0x159c2d144cf9c22)))) (q (q (q (w 0x206c09145a38cd2 0x27da091c94d0fe2 0x257a379c8b702b6 0x20746c847f184ba) (w 0x1fc240dce5f0d26 0x53472a47f18fb6 0x23e601d8ac89197 0x370a437c08f10dd)) (q (w 0x410c4824acd90ba 0x2c4c371832c920b 0x10c4964bcd8fe2 0x1c5e68a4e9b23) (w 0x1c5e68a470fba 0x1bdc7838b9c8fbb 0x164a5e6c72108ba 0x384631e8dc38ada))) (q (q (w 0x2dac4118b6115c9 0x5da5b5c1111d6a 0x2acc70d4b6396c6 0x5dc411882116c2) (w 0xbae37082ea9c37 0x395649d8077147d 0x2fca618cc311041 0x360c5214eb58ede)) (q (w 0x327c0be4f0792c6 0x3f8e1e68111193f 0x386a62fcc5f095d 0x3c40a3504b82aa) (w 0x413e2738448a09b 0xa4a7e9c6711fa5 0x14d426950538652 0x14e47c850558a72))))) (q (q (q (q (w 0x21c46e450578d1e 0x416e29a8870a0b3 0x417629c86270d29 0x224282fc2fb084d) (w 0x102482f48918bb6 0x39416880c2a0bf 0x41960f4896ca0c7 0xad2836cb1d178d)) (q (w 0x176c2c94317862e 0x383c4c4506f88ba 0x27dc0ac86f29c1f 0x3bce77986368de7) (w 0x2a0a67fccff01d1 0x1bc663507180de 0x41d603785a8998f 0x138656c8ab309c1))) (q (q (w 0x10a283bcd971501 0x164a1e8c3d10602 0xb9c39d50799e16 0x3a5c256507b8f6e) (w 0x3a5e54584730abe 0x365630b86271b29 0x1ffa83ec40f0f79 0x131283fc115020a)) (q (w 0x2ed2840c6ff08ba 0x2c7447150838dfe 0x89413e837a91c7 0x4047b150858ef6) (w 0x3d8e3b98aad0f62 0x421e113822d2105 0x2a2a647c473191d 0x2acc3d486710ed2)))) (q (q (q (w 0xe0478b508995b2 0x423609d8f0aa117 0x1302847c10f0785 0x1bba848c4cb00ae) (w 0x153400746ef879a 0x11ec2d350938a8a 0x15a4666447b82ae 0x29ee1078a7a8ad3)) (q (w 0x5ea666c2890995 0x1ff20f1c15503c6 0x166266bc10f19ae 0x11a435a509588c6) (w 0x1fec42f50978496 0x10145a350998612 0x1e45488692a137 0x2a4610283070a7a))) (q (q (w 0x37246dd83310ff1 0x102c543509d8602 0xc3c403828aa13f 0x34058824116a6) (w 0xc3e1ca8095040e 0x3cd2140c1650501 0x16ac5bf4f358122 0x2a043e78a788b57)) (q (w 0x42867918a7896ff 0x3a4a697c7411a5d 0xf3c851c9191106 0x1f9c53c50a59c82) (w 0x42a64cc8592a14f 0x2272855ce170889 0x41da856c16702d2 0xac283bc7b30cce)))))) (q (q (q (q (q (w 0x34441bb8cef0dfa 0xcdc1c185c31222 0x34463ed8a788563 0x18442b584691f3d) (w 0x199c79e8abf1496 0x1c4438590ad03de 0x2b643108c609f3f 0x41cc83b8a4b0202)) (q (w 0x1ecc38583830562 0x344453e8f9f14f2 0xac64ad8a5914ca 0x3ab430881ef1b8d) (w 0x16d444e814d0caa 0x170c5fd8ea50b72 0x1f6c53e4c618ad6 0x24445258d119e7a))) (q (q (w 0x7bc1c6870b0e06 0x1c2c6884dc78cce 0x318452581ef0cce 0x29e46e389d100f6) (w 0x34465de857e98c3 0x280c36c83891221 0x2ae44728e410d7e 0x29bc6cb891f1242)) (q (w 0x164c0978445091e 0x15ac2e18dfb1d5a 0x18a43088a4b12f2 0x1f6c53e8abf1e7a) (w 0x1c3438889af0e16 0x199c23689eb0e1e 0x29e451d8c6103de 0x24e404689ac935f)))) (q (q (q (w 0x1f6c53e8c2f060e 0x274450186fb08c2 0x1c2c74d838d0712 0x24e60f785cd0e22) (w 0x2744501826d1a25 0xdec1c683890802 0x1b1c35f824f06ee 0x19546cb892111ca)) (q (w 0x42b444e833f1efa 0x12142438a6f1272 0x1734387870d08da 0x21a4756426d83de) (w 0x2a5c48f8a4b1572 0x22740a686551b2e 0x1c2c6ea85b90b6a 0x7bc1368bfb0e22))) (q (q (w 0x188461046bf8b9a 0x157c2b58a4b0232 0x1afe388870b0d7e 0x292c08c8cc11f65) (w 0x2494415855f0ad6 0x248c58e891f161e 0x1c4608c81768d8f 0x3c2cb85231f39)) (q (w 0x292c558845f1c22 0x16d444e814d0e22 0x20ac3638dd50b72 0x1afc53e8d97124a) (w 0x9b433381ef17f6 0x27ac53c89af0b9a 0x256c8538a650562 0x9b652c8b7f2142))))) (q (q (q (q (w 0x7e431483d9184d 0x138c7be84948563 0x15c01984df0bfe 0x164c26084cb0ca6) (w 0x8b43bc875d173a 0x1b945da89a30d6e 0x1c8c32946bf88ba 0x166c3bc856d0d5e)) (q (w 0x3db2363c45d173a 0xa9426a854d0e9e 0x9a45cb837a8e9f 0x3c415287251cfe) (w 0x51c1268011067e 0x11743e786bf007a 0x3aac24a46bf8d8e 0x137c2ff86011306))) (q (q (w 0x3c407985930ca6 0x24c02b84470ade 0x1d7439184c10996 0x421c3f386c708ba) (w 0x12542ff85b690d3 0x132c290854d0032 0xa2400880f1098e 0x1e145a78593028e)) (q (w 0x1abc35b87790486 0x11744348d031cfe 0x1afa434c7e70d8e 0x1adc3c28359071e) (w 0x1f9c363845d0fd2 0x1c6c72046bf90d2 0x3fcc30e81228d8f 0x48e4a688b71922)))) (q (q (q (w 0x21a62cd908d0b25 0x1a4a49cc4f50e3d 0x2e4424849ad840a 0x1b4c1bb87410b62) (w 0xe145b645b18da2 0x2966030837a935f 0x2a5e4f1800713c9 0x3ef25a7c47f0b69)) (q (w 0x2d3a5b6c6b1059a 0x11225a7c6770b8e 0x2d3c7108f7d1c2e 0x19dc2e3854308fe) (w 0x148400a84928a87 0x16e4302867e969f 0x1bfc35b46058b76 0x59c2224b7f88ba))) (q (q (w 0x840bb4bfb82d2 0xf4c38b402182f6 0x106a38bc2030602 0xddc176833d061a) (w 0xf5c39642ed86f2 0x1cb63be8ecc861b 0x28c2630c61509a5 0x16142bf8047004a)) (q (w 0x35e2518c17702fa 0x59c07f4cc185fe 0x6a681c573067e 0x188431488a51b6a) (w 0x3c8c5224dc78c22 0x57445f88a49c43 0x32a44ce8d1d1f3b 0x3e7e19b838f1ca6))))))) (q (q (q (q (q (q (w 0x394c7cf8f9d20e5 0x33927cec337071e 0x3b8c57d862918ca 0x294a57dc6d90cbe) (w 0x78457d8ce58f9e 0x93c133805d1492 0x4d44c5862d06ee 0xe3c45d8f9d167a)) (q (w 0x1f9c52383370686 0x744524afb9c42 0x41cc379816102ba 0x382c30a8b3d1922) (w 0x14e45ea8b1d0d1e 0x301c49089230a6a 0x29443c481f51a6e 0x28443f487db13f6))) (q (q (w 0x5b457983431496 0x294c3f38a470cbe 0xe3c57d87cf1c42 0x38866f4887895f7) (w 0x1aca7cec3cd179d 0x3dec7134f9f8dc6 0x14e477d8b189ef7 0x2c8c5be8aa30a6a)) (q (w 0x248c0fa840b1a6e 0x3ece33085a71816 0x307283bcbcf19c9 0x421e0f386610c52) (w 0x41da846c53d17c5 0x1fa44fd9077879e 0x3c8452389e31dc6 0x1d8c5294afb95f6)))) (q (q (q (w 0x5ae078816aa143 0x2a2a853c1ff113d 0x1ada856c5670cd2 0xd34117876b0d8e) (w 0x3d9a363c3cf06a6 0x33527b3c4d509fa 0x20845b08ab315ca 0x42be088869b1046)) (q (w 0x1b4a858c7cf1511 0x401a859c229045a 0x42aa85ac67d0cf6 0x88c2e784c11db2) (w 0x1bd476250ab890a 0x3c94196846a9d8b 0x1acc3588505001a 0x26d411682270dea))) (q (q (w 0x1c841fc4945928a 0x42e64dc8227216f 0x8b411480131ec9 0x42ee27c8f829ecb) (w 0x42f611682270d61 0x5944258e690b71 0x3efa734c5c50ad6 0x89c7db4fbf821a)) (q (w 0x2e345ca4fb7845a 0x38ce32a8e32a17f 0x1a2a860c5210925 0x89c07050c38cca) (w 0xe1c48d40e1845a 0x246e323859a845b 0xff2862c67919ed 0xa9c70783610286))))) (q (q (q (q (w 0x262415982270456 0x141c27e80e8854f 0xe4478b42b388d6 0x32ba27ec2270456) (w 0x18e42734caf83fe 0x45c3fe44e78c86 0x170c2cb4e0f820e 0xcdc0d98392a18f)) (q (w 0x18a470a85988727 0xcdc3bf50c98c22 0x43362ec8592a197 0x246a26dc5dd09b5) (w 0x7c469d491b8bae 0x397c2378c60a19f 0x3bfe3308ae71dfe 0x165a868c7690b49))) (q (q (w 0x58481e50d38276 0x435609e835ea07b 0xd923f9c1050fe5 0x14a43b250d799d2) (w 0x227e102889ea1b3 0x406e5b08ab92035 0x436e18381f10851 0x43543be90d70f09)) (q (w 0xe642ee8e62a1af 0x437e3568784a1bb 0x437452950e18b36 0x90c4f950dd93e6) (w 0x259440188c6a1c7 0x38ac15a82ad0766 0x1a847488d0f0726 0x26f41aa82cb0496)))) (q (q (q (w 0x10bc543835706b6 0x259c53042ad950e 0x166c2af856b0c22 0x437c53689630b2e) (w 0xe4e1ab835b0fce 0x17642e18f0714c1 0x1f9c53689d90726 0xab654382ad14ee)) (q (w 0xe4e0a68c3102e9 0x554632882102e9 0xddc1278a6119be 0x50c4c081f90726) (w 0xcdc1c1835f0202 0x175453686db08e6 0x290c03d85c314c2 0x1a521c9c9d90bb2))) (q (q (w 0x133a618c5390c4a 0x127428d44cf80f6 0x237c77f8693108a 0x209c4158ab3109a) (w 0x1b2461984751042 0x1f6c54487e91416 0x276403d8a2f1502 0x337c0aa8a6d03de)) (q (w 0x290c5368a610726 0x8bc2ec85d50b86 0x122c697439392c6 0x333e66787848a37) (w 0xab462a83931cc5 0x2a1c4f990dd21c6 0x7dc7f142ad94a6 0x315624b8cce8727)))))) (q (q (q (q (q (w 0x40643d0871b0d7d 0x246462a87811936 0xf3411783531012 0x1e064b189810222) (w 0x235c5e3899b14c1 0x2a246a983cf2036 0x1e04327863f0c9a 0x1f9c536822f18ea)) (q (w 0x149c6a947818c22 0x18fc32685b91306 0xe4c0bd8981029a 0x208c63a856b0406) (w 0x387c3bf4c5580f6 0x93419786a50552 0x33a4080803d069e 0x282c1c487df0f0a))) (q (q (w 0xd3e5438343045e 0x193c54483cf2035 0xd3c352c3931302 0x8bc2b58c5516c2) (w 0x290c4ec807b0c22 0x1f9c53689630f02 0x1844352434f950e 0x31566c18a768d4b)) (q (w 0x29da667c9d90dc6 0x333c3c24d539e0e 0x8bc3528a0b0712 0x1e0452189d900f6) (w 0x2a1c3f38a6d12c6 0x1a521c4c34f14c2 0x4140ab88b720ae 0x80c0be817b0b52)))) (q (q (q (w 0x208c46b87e91416 0x2a041a78a610712 0x276403d8611145e 0x29b44b187811486) (w 0x38e21a7ca870fce 0x117478543898082 0xe2462686fb0f03 0xe4c7b58980989b)) (q (w 0x15b42c587e91416 0x327a2c5c9630ade 0x31d4667c203079e 0x41e42c585950202) (w 0x1ec3ed86f51512 0xaa416582cd1486 0xd3c1c4824d189a 0x258c4ec8343045e))) (q (q (w 0xd3e54387e714da 0x9341678e7f18a9 0x29b41a1803d0b1e 0x290c2e18a610fce) (w 0x162e4ec89630bb2 0x170c5308e7f1aa5 0x3a2a62ac2cf0bb2 0x68c4638c3308da)) (q (w 0x3c1c53b80db1f96 0x258c521807b14da 0x1ec50583931302 0x118c0e389631486) (w 0x31542c686ad0d56 0xd0c12682cb059a 0x170c53087e714da 0x282c1c989810b16))))) (q (q (q (q (w 0x1764521807b045e 0x354a0d1c9d912c6 0x15b435787232052 0x1bd42348599155a) (w 0x1a9441186c88d57 0x290c03d8a6d0d56 0x29843f381a312c6 0x8bc505858b0b86)) (q (w 0x37a0d1c9d90bb2 0x8342c5c0e90a4a 0x1aae80d88d68d4b 0x1aba0d1c7e90345) (w 0x315637a86c98e46 0x68e54381a3069d 0xcb21a7c7811739 0xf3c3fc47818dea))) (q (q (w 0x14f41b7889e8ff3 0x2a1c3c081a286df 0x68c37e832c8347 0x14d45e94d53950e) (w 0x175410f4e1f8cba 0xf48634e2b94da 0x2a1a71cc56b0082 0x1c1c67046ed8dda)) (q (w 0x300459c8ace9dff 0x1cf44734b398ff2 0x387c53b88c1094e 0x10645738aa717a6) (w 0x2ce42038255206a 0x1ffc3fe88ff1086 0x386c23a8105022a 0x298466f8a4302aa)))) (q (q (q (w 0x1c0c1c689111dfe 0x9ac1178a2f137a 0x282c1e7896303da 0x1bb47158a890fd2) (w 0xab46a981a3150e 0xcf415a41a394a6 0x149c4cc42559fce 0x15ac71185b90bfe)) (q (w 0x18fc352800e855b 0x18fc00744758c9a 0x3dc0df44a78c9a 0xf641a946ed81e2) (w 0x180c0d3473d8222 0x15bc70c48438392 0x1a3c288853e9183 0x43c6e448e78d2a))) (q (q (w 0x354e66f868e9673 0xec60e083b10391 0x363a70cc4eb08ad 0x19d47824d8f870e) (w 0x3bfe3508f9e9c57 0x434a783c5d11175 0x4dc4c04f6b88be 0x3f2e31f85949f3f)) (q (w 0x111a48dc1371235 0x9327f1c03d01e6 0x7c47684a9f953e 0x2d1c6e48db89da3) (w 0x351c29c853510e2 0x237c6c38ea90d2a 0x20a44158ab91102 0x1c7a6dcc6211046)))))))) (q (q (q (q (q (q (q (w 0x32443c587a31bf2 0x23c431085390a6a 0x3fd421348f19572 0x237c4418ea92053) (w 0x361c6e488f10d2a 0x4152478c6211572 0x23c446b86951a8e 0x357c0a987fd0ffe)) (q (w 0x36e46ae8d491b12 0x216a478c6210406 0x194a6dcd05f1bee 0x3ba281ac4d509be) (w 0x197c6f94ee98df6 0x36fc23f800e9be7 0x148c27f90069b7f 0x192405e50558bfe))) (q (q (w 0x102c5d740bd89b2 0x415e18390ce8c93 0x51a36ac36d0da9 0x7b45ec50798012) (w 0x30e632f8c3897b3 0x2522780c6211e01 0x431e2b0862112ce 0x433e2b0862112cd)) (q (w 0x1e7a493c9270d15 0x434e1dc877f0c1a 0x1dc286ec46d1819 0xd0407f44118822) (w 0x16dc303877e8683 0x1dfa3b8c0f101e6 0x165c30082ad01f2 0x1a842b587710b2a)))) (q (q (q (w 0xab6391900481f3 0x415426047719332 0x3e282acd7b090a 0x99c68450e38016) (w 0x3bb42494d09891e 0x9ac5854eed9c7e 0x1c403488b6a1cb 0x420e1229082a1cf)) (q (w 0x1a4234bc69713cd 0x38be333840b1c5e 0x1b406a802702f9 0x170c2b585b480db) (w 0x43a639290048b6b 0x38ba875ca8d168d 0x276c3e789f30c22 0x27bc25b85330542))) (q (q (w 0x276c34b81f50d2e 0x1dd482046978542 0x40ba6cec7791b3a 0x199c4f34e2f8cce) (w 0x41066df85baa05f 0x3c6a733c0911ccd 0xac2c04f1b89aa 0x332211cc23908a2)) (q (w 0x1b8428d4cc9889e 0x41ee83d87ba8a37 0x43b633185350d15 0x16e2877c23f0515) (w 0x59c1bb50f1891e 0x4bc7b750f3867e 0x420287bc56f21eb 0x3242840c0870906))))) (q (q (q (q (w 0x197c3998a8b14fe 0x15ac2e08dd494ff 0x4ec69950f993c2 0x11b432a8be29a67) (w 0x2d1a87dc5b90b6e 0xcac07450fd8cb6 0x40cc73150ff8422 0x285a731c5c513de)) (q (w 0x5044954a179076 0x41342ff8f049257 0x132c28480330ca6 0x43e449586970d7e) (w 0x125c700898f08ba 0x1f9c25b87a11cc6 0x3c422345098dea 0x16d62da8ed51306))) (q (q (w 0x1ec35fc21f137d 0x1a3c46f882b02fa 0x43e615089db0406 0x3b54727892b2069) (w 0x252408090f90caa 0x279c25b87a11cc6 0x184428489e10fce 0x26245fd8982a203)) (q (w 0x37a62058de8a207 0x440c32a868f11aa 0x1844880859708d2 0x80c25b87890ad6) (w 0x1f9c4f382a113b6 0x203a880ce631292 0x5f415d814f00e2 0x369c5ec8e9302ee)))) (q (q (q (w 0x10c441882b1076 0x25ac3dd892b124a 0x43e431486150816 0x37ec2da81010caa) (w 0x14244f091011d5a 0x15ac4c489eb13ba 0x279c10184b70f12 0x276c73189490fce)) (q (w 0x3b645dc42bb8542 0x2782284c56b091e 0x41343148daf21f2 0x3ab4284892b12d6) (w 0x12dc73189490ad6 0x40415d87e713ce 0x41544f045098caa 0x1424308859121f2))) (q (q (w 0x279c73189490caa 0x40415d86e90fce 0x284c205881e8a13 0x3b544c1892b029a) (w 0x80c25b81010a12 0x398c4a487e713ce 0x440a284c2a113b6 0x1d0436a459188d2)) (q (w 0x17fc8038ec90a4e 0x3b342cb85950b22 0xaec37487850a12 0x3b3a15dc9ef0ad6) (w 0x4483c45098cce 0x16461008eda8a4f 0x1b562578e190959 0xaee15d85c313dd)))))) (q (q (q (q (q (w 0x2ea2407c4691b3d 0x15ac30890b50b86 0x3f0215dc2bb13e6 0x36b47e48429080e) (w 0xaec4f7492b8406 0x3ab42da8dfa8577 0x27bc2dac56b0b86 0xaee4c486110576)) (q (w 0x38ea107c20f0d39 0x2d247cb4a138a6a 0x2ea68738c909693 0x202408f8bbd1825) (w 0x2ee646b8b0f11be 0x16522d6c5ad0f89 0x4cc05e4bbd9d2a 0x11aa05ec20b0016))) (q (q (w 0x258201dc03b0a0e 0x1fca283c9d70742 0x197c27047f3822a 0x5840ae88a489c3) (w 0xebc16490469c33 0x4960fe81248593 0x38ee04a83a120a5 0x398e0a781531a59)) (q (w 0x1fba766c14f1f19 0x3b3e2c0857f09e6 0x2eea244c4891fc9 0xdb44004bbb8aea) (w 0xdea400c33706be 0xbd61328ad705ea 0x34ae00c8d2b0921 0x4435086d30a52)))) (q (q (q (w 0xd7a76ac5750ae6 0xda619b83af06d2 0x11ac76dc82f0031 0xd5c35986b10a0a) (w 0x2c35083bd1532 0x3ec2b9856f0eea 0x3b5436840fb8aea 0x1a8407a80fb06d2)) (q (w 0x14a40b38d2a81eb 0x4436986d106f6 0x3d43bf83b70f3a 0x3b6a07dc6a1066e) (w 0x2de435986b10a0a 0x4c40788a9906b2 0x1e741db80fb1002 0x3d43bf83b90766))) (q (q (w 0xad207ac3370d42 0x5c35082651ce6 0xd6480740fb81ea 0x3c417a8377056a) (w 0x3ec07a8017066e 0xb4c1b143698d42 0x2952169c2470d62 0x1a7c15a43bd9a6e)) (q (w 0x3d407d836905a6 0x3d619b86a1002e 0xd8c15a85771a2d 0x12445bc872509be) (w 0x241258f950d62 0x2b5c1148267088e 0xcdc35086d10d9e 0x122422240fb81ea))))) (q (q (q (q (w 0xb4c359803f16f2 0x3d419b86a1048e 0xda63a886ae85a7 0x1dfc2bb84d908d6) (w 0x1b4c02f837b076e 0xcdc350848904ce 0xda22bac0fb01ea 0x3d43508575088a)) (q (w 0x15d616982b501f6 0x92c2bbc7510d61 0x15d607d86a10aea 0x17c2238f950921) (w 0x9943a682f50da6 0x3d419b86a10aea 0x89c2bb42f581f6 0x3ee35080fb05ea))) (q (q (w 0x5217acfb71ec9 0x1dfc2b689990d92 0x124402f837b076e 0x39cc15a83370d9a) (w 0x3ec17a86a11b96 0x339c22243b78e82 0x36a41b444918d66 0xedc36982670922)) (q (w 0x3ec17a80f50d42 0x111c1258490876f 0x1a8436886cf04ce 0x15d607d82f501ea) (w 0x15d41db845d06d1 0x1b3a07dc6a101f6 0x36a422386af0ea2 0x1a8407a84910496)))) (q (q (q (w 0x42f43a886d0876f 0xede35083b70452 0x3a248c48f1fc9 0xda422284670e82) (w 0x99416982b518ba 0xcdc36986cf2166 0x3ec24883b701ea 0x317481543698d42)) (q (w 0x92c3598467001e 0x3d419b82d3088e 0x122c3508491076e 0x3b5a07ac0fb06d2) (w 0x3d4006822701c2 0x12441db8369090a 0x3eb2070c6a101f6 0x1ec7e940f59766))) (q (q (w 0x38637080e081f7 0xb4e12383f506c5 0x290a1b4cd3713b1 0xede5208a351a6e) (w 0x410c0d982471a95 0x32a44d88d0a87eb 0xe1c8094575866e 0x1e0c08f8c408aef)) (q (w 0x1b2655c8ba08d3f 0x2972366c9990d5d 0x149a3a6ca4f000e 0x1df439685930c9a) (w 0x164c31f85268f07 0x21ca400c56d0b2e 0xe8a439c5630c32 0x2b5e1bd8379066e))))))) (q (q (q (q (q (w 0x3cd25afc33d16bd 0x11748744ba18bb6 0xb742778b469767 0x361c21484230f56) (w 0xd4445b4c419d52 0x42da68bccc71953 0x140e39090050a06 0x1a3c34986151cf1)) (q (w 0x124c2dc4d2b9cbe 0x1e921aec35d1e2a 0x352e1e98421057e 0x39ce54d82e71c4d) (w 0x25ba5b2cb650b01 0x3f8a73cc6390c86 0x104c4d74ed5844e 0x126e154849a935f))) (q (q (w 0x34ba658c2071961 0x17647744d2f8dc2 0x38ee3818e3a9daf 0x31321fac41307e9) (w 0x1b6c6474c4d8bb2 0x363e0b08d8e991f 0x2b3234fc3d90d3d 0x14147b34acd8e1a)) (q (w 0x3b6e11490aa8a0b 0x387a4a1c3871285 0x40942ba4e1f88de 0x27de22089f68aeb) (w 0xcca5ffc30717fd 0x11043794333820a 0x13b62768efa8883 0x421a176cb8905d9)))) (q (q (q (w 0xa7c66046f387aa 0x33067648e50853f 0xdba47cc03f11f1 0x794055436f840a) (w 0x79614f8f548157 0x2cfa14fcd691881 0x4644f84b3f825e 0x313c80d4c4192c2)) (q (w 0x2ae4226857b2032 0xb2c0e4457b879e 0xab2165cf2d0762 0xcfc79842ad88b6) (w 0x35a61e98e2c989f 0x23fc269866920f5 0xa9468648ff9fde 0x111c224821c9a1b))) (q (q (w 0x1e2c2f987a6843b 0x34dc5b88e928be7 0x31de29c8c769c5b 0x2fe05f872b0a15) (w 0x1cae1be904306e5 0x3b9a571c3d915c5 0x388466e4e51825e 0xad2710c40b19bb)) (q (w 0x3b9e3bd833d2022 0x15d2774c6830cd5 0x4046208efb8706 0xcdc1bf8a0e9e2b) (w 0x15b431c8ea086ff 0x98478785b0941f 0x20ac46f84e08b63 0x947674ea19042))))) (q (q (q (q (w 0x138429a88b10b02 0x3c3e32f85610d26 0x2acc5fc80490b01 0x3c3c46b88d5161e) (w 0x3ba454240498ac2 0x36240a887ee9dd3 0x221c2c0871106a2 0x158443d887d161e)) (q (w 0x3c3e7748ff88fdf 0x3cb650482031f12 0x3cc654287b31935 0x22f46c4847917f1) (w 0x3a846c44f359046 0x3fb476783c1168e 0x3cd45b08b0f186a 0x187c0ab87ef20be))) (q (q (w 0x38747b88acb17d6 0x310432f85610406 0x29ac5158a7d13e2 0x28f23f7c9611dd2) (w 0x404824835f1102 0xe0c19b90391596 0x1fa450482030fde 0x1b6c5208f2512c2)) (q (w 0x2a2432f89d714fa 0x2a147748a6b1e62 0x2a0c6f188b88fdf 0x80c5658581147b) (w 0x3c9447589611882 0x15845158a410dba 0x3845428ee914d6 0x1dac6f446dd94ea)))) (q (q (w 0x2d9e2c08b671162 0x3f40d3833f1d55 0x40408f897f1582 0x11ac26c879f16ce) (w 0x10415486dd092e 0xfe47de844d045e 0x16743a882eb1cfe 0x1b644eb85610af2)) (w 0x3a447988a890cbe 0x1a847748a6b150a 0x1fbc53a80e113e2 0x34f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,4612122914324513988628),(3,16979255381),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,1261025489527685125),(20,9887797135016103903245),(29,116561655931021),(34,6235476935654773530676),(36,172879561050065740747816087380402316058630),(37,10551960982613844508679),(39,84929621543246900267909127),(46,7969822193993922060423),(54,693328631907169929454030012421),(62,178283314408939000453610389508),(85,47189744013587044282383003896950980625),(86,3137877),(87,9887945740058838016004),(94,1013422626637553797),(95,8117504253867792375965),(96,108313439240333),(97,515044718053547161499015979150),(98,47522051017481406482645613344060481540),(109,9187550532977523703905),(112,1892533),(115,8301827550826086908040),(119,136904768684185),(122,97020134275630486685777945),(124,571994494808431418821982707844),(125,38386604835034561826332697),(126,117661972979867),(133,1148554256569278612),(135,14942159953224739758086),(137,65287897906426778783719557),(142,4686022481711024578585),(145,20771337599837721755763337266649415684),(146,4612235510914549817373),(181,963853893275656326),(188,38386604889053015457300488),(191,954878033323925636),(209,139649050722388),(211,76168525300234488409399361),(217,869298644079460514),(219,467994533489602041545992814728),(220,62870636581021727692275848),(241,1261055726365909000),(242,17614096561584327188257083269163991089),(263,68010268698602297355378833),(270,65289927088808932613865604),(271,16711876777),(272,140204444541154),(273,1040449724912705683),(274,124807321944214),(278,118210453332121),(283,1315075283132653572),(284,841887481435206282696890613797),(294,810742502202318980),(297,89464348038143194538647559),(298,7121271970452378763414),(299,1324114368627269638),(302,9335092931777203462169),(308,1035923583082487942),(310,876630),(312,954875284611965093),(317,761166618121920597),(320,1040449725517078681),(321,1035941177416278183),(332,136904768684201),(334,9150346227178059522133),(335,517282369375186869726752533728843304239136),(336,12953485364),(337,307041168527758110209454997532),(339,9298118385435709562932),(341,21104030009139818081447655068085469228),(342,15503827145),(344,37783433305411991298613273),(345,524947030216791854562606645380),(346,102266259734690),(349,968391029953372212),(356,105016045478050),(357,5111711971772587440219856609452180),(361,1139510223473844372),(372,1117003218775326857),(373,1062976518337495208),(374,9371774749094010208406),(377,131404995559591),(378,1044962121506005155),(382,14610298719827592028177),(385,139101711401124),(390,11363757328498919055401),(391,6678482549341814923397),(393,515041393876433066745964642444),(395,837766849014022289),(396,74959156637158852818255925),(406,136904768659609),(409,3209972179399069605907),(410,12416524340),(416,7748474768760792842387),(418,136903559659584),(419,8782540869556344792471200375939080),(420,1866130252360779871084523250941964),(423,574469468081893935421320233092),(424,10330568516987066195975),(430,4381532852081860014238305399152790),(435,314474552969101674194794111049),(436,115461787475859993350643752),(439,29319845655362830996938769),(447,99517144924293),(452,990910679572848773),(457,2398315440155648008200),(462,101709120864280),(463,101715093749800),(467,1720444882952626235),(470,126035017979635242799374362),(472,5111711971772587458231506138464396),(475,115461787854211297900560449),(476,124258908332187),(477,314474552673922235021151223861),(478,115460680878382255698608193),(481,14905446628856040898589),(488,11806208965891655467037),(493,207993875794555024665588318212),(494,623979815286658158755778363540),(495,869298643609600157),(498,1139514621251829917),(506,106115691356322),(509,905324691513983121),(511,1135011022027219100),(520,106115422797974),(524,8523359642337582325922),(527,38388006895679902000398401),(533,3468379739159299039239),(535,139654687866976),(541,80273342496835),(544,14648255077280830267396),(546,887298196832829572),(547,896305396087570564),(548,950348591616016516),(549,124804368744580),(553,1459208065542299652),(554,1459212463588810756),(555,1459212463857246212),(556,9408956488511255027847),(565,954875284611965060),(570,4482939943200919493154118489407621),(572,262474421489161483201370275844),(573,12618036868861837647879),(574,8376949633909195151592244694401028),(580,1044962122311213191),(582,8191327264457945718919),(584,1044962122311327879),(585,1035941177416278150),(586,1035945575865442438),(589,7121222419309793493125),(593,38386973832974677137661972),(594,37783433354953239219109968),(595,995412629462950021),(600,99135754491495030840434713),(601,7748727289708030253349767551270977),(602,1000352270494106844473351020576),(603,136901278269492),(606,12987079838376689066064),(607,9187383865151929393302),(615,240188780329932554224498057238),(617,15053020595190753755202),(619,923326993851793540),(621,5111783781967674704429161278636185),(622,932334193106534532),(624,124834577955048838641868832),(625,986377388634980484),(626,65289853441461269392728214),(627,1013431426489106595),(630,2515281262251981731508037960089628),(635,703177750449056501326776868884),(637,4686035992509906731073),(638,959372835650035865),(641,1139537714150539464),(642,76775349870719781284741294),(643,9298280511169976664088),(644,1585336894333091865),(650,124830151204883445431672919),(651,886471457437845056170932953120),(653,15503909071),(655,124825649582289029129879566),(659,810733705035423879),(672,262472305868950137102397882384),(673,8560302678328783478946),(677,1013429776953188485),(692,1540282755445891091),(698,864792295672823956),(699,9408708775685859311769),(701,1032512115073613660091230625813),(709,7637744768020833730696),(712,10330613570575056158737),(721,1540300897656692758),(724,10330415389651463372805),(725,977399330800861350),(726,77078245444445487419154622),(728,574474002033404895990906224809),(729,122608969900183),(730,9187478468785342161058),(757,1724929240522702916),(761,1711436584253612092),(764,1531276106215890964),(766,129661795582611912733114394),(770,76775054659769705311027350),(772,122608030015634),(773,38386863053417298377703444),(775,9224371956933029240979),(781,1121476580557750368),(790,954848893044170887),(794,428359293447726618612752400430),(797,1117016417478754461),(800,1139540462795194525),(804,4686035995257544867872),(808,1139523419156750481),(821,138555176222816),(843,121510062096436),(844,2398355975300804935697),(845,10330469431197724491796),(847,68725181423645),(850,62569032400989367489888392),(853,13023964316573926596644),(863,1121515066551074856),(864,13208422760010325221414),(865,1535780805422014489),(867,940927525705171359821822599188),(868,1878122549037973564),(869,972895731307806868),(870,8707908162163903733966),(874,812186592599899355134134648836),(875,1022608294704956338390071697430),(882,127007888842916),(886,6936696433976968110220),(887,1441187619047645213),(888,38386863053417298377572372),(889,4612122915424361234461),(900,29319919527907518755242016),(904,10330559516384881221654),(905,180758892994059742028555821076),(906,115758705980227952252215369),(907,2535558721303479567159450793091080),(908,1035941177416278159),(911,200118431744044),(916,76471494859125663271723153),(917,7121258461852519940258),(918,972894631259168916),(925,1648378493358686254),(926,11363757328497979400217),(933,77077839584549018143350918),(934,139104865665236),(935,76775349870719781553152165),(945,572025878662881333),(947,172884213733421723996520405304915589038133),(950,8486371573100229017768),(952,1040451374985887949),(960,16711852185),(961,534854479835226632475915780231),(966,1711436585125765173),(969,1824030971037630470),(973,1148555905367113890),(975,1144052860663316666),(980,1720444884831887425),(982,12986944727637813633041),(991,138555311210687),(993,3579082729299630366742),(997,1387141674538803220),(1001,314466089824205014045945143321),(1006,1139537711398125655),(1016,1139537711398584407),(1017,14499438108649850052614),(1018,31133418937806000879116353),(1019,11363433067675876753413),(1020,37781330218939061262123040),(1021,1751958533056086060),(1022,1823994134176776196),(1023,1842008532686258180),(1024,66196658576715274691739783),(1025,137454121820307),(1026,8560118008751278063751),(1027,53199193175658590463164552),(1028,3547445),(1029,1769972931565568044),(1030,66798649100343070398029832),(1031,990910129816895621),(1033,3318029),(1035,3481873),(1036,3547409),(1037,65803925514002631188525785215066701853),(1038,12987079838376621506589),(1039,19647332235236435579551764),(1042,15790975927630359339028),(1044,3514649),(1045,3547417),(1046,136349642924065),(1047,127008761307337),(1048,3350811),(1050,572025878662783005),(1051,3547421),(1052,3383583),(1053,3547423),(1054,3252517),(1056,3252519),(1057,465521675725580317569332691084),(1058,3350823),(1061,122060220833945),(1062,3481897),(1064,3547433),(1065,124826092160020613624643610),(1066,14352044320389790793794),(1067,62870636653085369849487502),(1068,14499618272979467206722),(1069,1819512527466643500),(1070,1842030525603495980),(1073,7748727289405614060789395989651518),(1074,1144051208039677976),(1076,574470677118448066485179187353),(1077,12986944727637142274071),(1079,1116985626589282441),(1080,14942340130748496445506),(1081,15385147559110341468186),(1082,9408812373322977894601),(1083,7969862722541807911060),(1089,3547457),(1090,3318085),(1091,3449113),(1092,3318097),(1094,11363577188362718978073),(1096,70125556787483129102409863),(1097,1878069772278267964),(1098,3481929),(1099,3514697),(1101,3318109),(1102,80273342496875),(1103,11806353092076122742801),(1104,756685010740740136),(1105,900800198816596040),(1106,954843394345042004),(1107,864771401797632064),(1110,1134987379439861884),(1113,309516142871316460355549659165),(1114,4686035995259021303868),(1115,1787965337157812228),(1117,1121523865061073049),(1119,12147957893),(1120,972894630655205523),(1121,38388006841633956350369812),(1123,1143994578694602878),(1124,963850593599782998),(1125,14094852786408309579841),(1126,1711473419906539573),(1127,1035908187637710950),(1129,684627416702812184),(1133,11363464594523139940357),(1134,1008886589873487968),(1136,14056914437307206746182),(1137,1932159145617375264),(1138,3449191),(1139,871611341004838065631303827472),(1142,4021867631414518071340),(1143,136903425425472),(1144,2535563673064374704558034179661849),(1148,66498963746517840032841861),(1149,810728206269186100),(1151,8276168942867201505423600160178242),(1152,657604719426961424),(1153,1860053722890649650),(1154,8523265057948509159574),(1155,864775251229179968),(1156,9335065929974743187604),(1157,940899719710366487994025615420),(1158,1040455222470844551),(1160,1121523864994226360),(1161,1134992872366907445),(1165,1013427027301343385),(1166,51177427936563469212387987540404125700),(1171,37783433305411993916276796),(1173,435582200996410978102041023924234304749593),(1174,51177427936563469212387987541813526534),(1177,972894631460675720),(1178,2629913),(1180,200118431686700),(1184,702645111263600673),(1185,7969862725840342794376),(1186,1335320),(1190,548888),(1191,123709353959560),(1198,14093884496543895789647),(1202,136901949825159),(1203,436899747228958745),(1207,136354073264332),(1213,8560226109437932273797),(1217,1121518367436087446),(1219,186922681524277),(1221,815235655193903188),(1223,120960709206217),(1224,123708548259973),(1225,887298197302730884),(1226,136349710737540),(1227,117111478493331),(1228,119861063303365),(1229,118211795869897),(1231,15053034108739421585474),(1232,959367887847760019),(1233,13758963876),(1235,761196308224704647),(1236,1139547059999383758),(1237,175926222905361),(1238,12986944728737795022865),(1239,106114617516182),(1240,9408668237791386419350),(1241,1013428127148482695),(1243,4612235510912603635741),(1245,572017632325673008),(1250,7859069664260307075112),(1257,2150098845719447346883892655210500),(1263,8486403092793753395252),(1270,1000352269719158943043914375200),(1275,119998505593084561550655492),(1282,871608923411475771952847912968),(1287,123709756711113),(1289,1585320400450560032),(1291,15975578477455921643542),(1293,47522051017484428944849675546773340177),(1295,314474552489432276285918773270),(1296,124826276812127629019258942),(1297,19647258416744840498020384),(1298,614083548268930287712825688198),(1300,136349240836228),(1302,6493974569610130817105),(1304,56497869158019043824780075127055523860),(1310,8296349829297598653112739694845975),(1318,12130544221903226470881691335905116169),(1324,896320791397974151),(1325,1720444884026400827),(1331,46525129998359798723265975957856714777),(1336,381137354596054816905554896647528785379353),(1341,68010268698602296885616785),(1343,31241013746371141844342455478259598410942477549572),(1345,15089828501747556081668),(1349,12618036868861838114889),(1350,12618036870511105556559),(1351,626473226892776360596723966005),(1352,257520848090801436303577874449),(1353,436896997979660308),(1354,29319919527889374464344072),(1355,1139528367697461300),(1356,104465954152598),(1357,1720444885033271358),(1358,1540282755446382614),(1359,445709195115306919975552450692),(1360,114860497212369227316109380),(1361,1720444882952806462),(1362,28412966809682178847457300),(1363,28412966809682178847457288),(1364,12986944728738600427593),(1365,1540284404713701398),(1366,1022438075987951764),(1367,869294245831483545),(1368,1139528917520589001),(1369,3383639),(1370,2810185),(1371,255044061059611549399232200712),(1372,3416445),(1373,14056855885013754445856),(1374,37783433305410893599178784),(1375,37783433354953239219109920),(1376,7564052382712138514580),(1377,136904298799288),(1378,1071984270166614182),(1379,103366241099924),(1380,66498963579883003948712076),(1381,28412966877236173258014740),(1382,4095636594410358423596),(1383,1540282755446104086),(1384,12618144960200697258009),(1385,1130524467246309524),(1386,1531274456680013844),(1387,74960485221607612618047638),(1388,3383679),(1389,38388007008281438160666684),(1390,4686035995259021279292),(1391,1013428127551529110),(1392,7969952822025367494789),(1393,11363757328498918924313),(1394,11363568183911840456729),(1395,1540284404713701401),(1396,13023865238483448250441),(1397,58337681405931764137042065),(1398,977380080823631924),(1399,977386677893398592),(1400,119307279958088),(1401,119302649348120),(1402,413503408993093168356997537857),(1403,119303454654488),(1404,8117540287063797440665),(1405,136903425990740),(1406,38386973864499874327928857),(1407,563000535318749216),(1408,8456732736),(1409,274854729019115366590001463342),(1410,3137889),(1411,1724931989905735712),(1412,314465182133603519358027694100),(1413,101715093651496),(1414,3449141),(1415,3416405),(1416,29319919527918515348176916),(1417,16980574304),(1418,1062973770363863209),(1419,12654903335411828523040),(1420,29319919527919614859722784),(1421,3137845),(1422,3514721),(1423,2892097),(1424,1445708813008764960),(1425,4685909891720206098454),(1426,15827743316089871400992),(1427,1878030185027371028),(1428,14021056788617746849869),(1429,3449173),(1430,1866192158128120523177374324523020),(1431,115465033918161135642271766),(1432,9297920205609078169724),(1433,124809201172684),(1434,8117540287063797440645),(1435,9150490364358582894632),(1436,17613609744133712665672854680073576454),(1437,127008023060646),(1438,689132662241525788),(1439,66498890031623881197068435),(1440,6198795141428650868776),(1441,1116976830227316788),(1442,3514653),(1443,262470492037476332793191841836),(1444,9408965499556988289186),(1445,38386973864499874327928852),(1446,1585320400987488321),(1447,8486484173537817460935),(1448,7933005284632488460420),(1449,55617266207344130883035289),(1450,101167016362047),(1451,990910129817165977),(1452,104464947290247),(1453,9335025395928627650708),(1454,1878069769794920477),(1455,105015374389413),(1456,3416373),(1457,18135842874288826065534996),(1458,25692699239116721896062996),(1459,2576098778083847034452452623810580),(1460,119307279974472),(1461,3468379734762661847065),(1462,8707908162161353228429),(1463,140200551743650),(1464,3137857),(1465,1724914395571945504),(1466,27808430103891370167140360),(1467,3514709),(1468,8560307180278673342613),(1469,3383655),(1470,1720444883154198590),(1471,1062966623538061476),(1472,15384967400829514850324),(1473,1144045712428294318),(1474,2150175607069896720337864199553028),(1475,703187724824897537175839735820),(1476,12349366422),(1477,262466865186185465618499870747),(1478,3121461),(1479,1715904446934171668),(1480,109413756452999),(1481,1391681012522254396),(1482,14020097521897922011165),(1483,139650863194285),(1484,15385147558008749203476),(1485,7969952819276588228756),(1486,972894631594893460),(1487,65289410679057909309161617),(1488,7859218300090709098629),(1489,127558517137613),(1490,136901613223960),(1491,127558852591782),(1492,2150158270771006149771421596925961),(1493,1855518784765788192),(1494,7121289990348647751840),(1495,38388006873149807692054560),(1496,65288783422205409042309253),(1497,127007888842925),(1498,1044959372659728548),(1499,101167217803412),(1500,13023838211936069525533),(1501,1017933924859789459),(1502,8117526774611486359576),(1503,8560262140434176311432),(1504,8560262144832491298952),(1505,123314344747336099095494722),(1506,8560307180828496044165),(1507,1585320401323089985),(1508,136904768684213),(1509,117657945956485),(1510,1139529467276370068),(1511,572010483352567861),(1512,13023964316573926596628),(1513,29319919505397767626555414),(1514,3449175),(1515,3137879),(1516,1441221704109391897),(1517,1441221706257014832),(1518,3449161),(1519,257520848090832965900827885576),(1520,13023869734385554604040),(1521,257520848090832965900962103304),(1522,257519336601526065335468851208),(1523,136899399237656),(1524,136901815607429),(1525,3468379716618840866835),(1526,1139514621721690274),(1527,3449129),(1528,1040455223679312073),(1529,12618144956902162448454),(1530,38386973855493775927328800),(1531,11363487112520337170452),(1532,12618144956902162473030),(1533,968382232652865668),(1534,1711498158918287420),(1535,2398355975300804952081),(1536,96718677692073663508422681),(1537,13825794191),(1538,38387896215219308503482400),(1539,572024229395562561),(1540,136353871487108),(1541,3514711),(1542,1148538315932745878),(1543,32039854985043498058162180),(1544,1315111018065862660),(1545,12544222866021097578525),(1546,1121513967375269952),(1547,12618036865012607426579),(1548,1711437685778513980),(1549,37782916796576829731733536),(1550,29319919527907518889558048),(1551,309514329408786528776199782420),(1552,37783433354950489835978772),(1553,9187307307807158878372),(1554,19647332235247982129446932),(1555,37783433305411993916112928),(1556,1544788004811014176),(1557,990910679572783237),(1558,37783433354935644885319712),(1559,37783433354935644281241632),(1560,12987070831176427577376),(1561,436896997308571656),(1563,2695465),(1564,38386973855493776128262164),(1565,9297974251003831173244),(1566,9150431838457100951686),(1567,1261055726567235604),(1568,9297969744653746610197),(1569,574472488588319747308102787092),(1570,114860497212360430753120276),(1571,38386973855493776128655380),(1572,1783483730447679532),(1573,4612100396326377136148),(1574,75263749797780331957649573),(1575,986374640124461203),(1576,314470321470415540720478142508),(1577,1116971875176751113),(1578,136904365940932),(1579,1585336894333091872),(1580,10330613552982870114321),(1581,1873533183275270176),(1582,1017933926738911410),(1583,257515709381291294091886379016),(1584,1010196854899879905402200621122),(1585,4612100396326712680473),(1586,124825428261900238379884582),(1587,1071984268623085677),(1588,16644841536),(1589,14020088513049064480837),(1590,32947139699609123953328172),(1591,12987070831177568067609),(1592,34896919883391119651762633498302736053772807798809),(1593,1148524019194314902),(1594,139654687866944),(1595,12986944723789791436832),(1596,1711498158918287452),(1597,1531305793096949828),(1598,103366442524836),(1599,1116985627528806532),(1600,69521019982594984262156422),(1601,9372062950878026932277),(1602,136901345706132),(1603,7969961819876021706900),(1604,64079746868077093224218708),(1605,475423382946137693177195593753),(1606,115464222261428487545389103),(1607,99135717629532080812924953),(1608,14610298737421724516418),(1609,851279847053607069),(1610,1261055728781828116),(1611,1711436584052219964),(1612,15385147558010427047996),(1613,16711139452),(1614,139103792021668),(1615,18135842811238431282331656),(1616,9150544413602230616196),(1617,15384967400829044949012),(1618,65288783476258500376731781),(1619,7379454324941129851014),(1620,8052809885368284702762095066890244),(1621,3800466176181677531144),(1622,11363577184513824161817),(1623,10330469437794794242065),(1624,8117414155484079988869),(1625,136901815607460),(1626,1139548159443697837),(1627,574473699433001609407595872390),(1628,1265564827779727392),(1629,29319845686869884097691656),(1630,136901949825174),(1631,9187518997880366186646),(1632,4665489063924366819391797042790548),(1633,864776896871931929),(1634,1720444882952634419),(1635,10330361346456203501573),(1636,12544222866021097775177),(1637,138555176222784),(1638,574469467897426503481458761893),(1639,309514328670786163637647212552),(1640,27808430166941764950343700),(1641,69520245219349387025907865),(1642,12618036865013211799574),(1643,8215069157966257656968425051930630),(1644,97020982960991158001016894),(1645,65289410679057909577621637),(1646,38387896201692564689485856),(1647,139652338819167),(1648,1121523864859910328),(1649,1585320401323122720),(1650,136903425769556),(1651,1044959372659425413),(1652,8597155632980245651604),(1653,96725429056282854917668884),(1654,7969822190145161576581),(1655,136904701575352),(1656,1040435979876712623),(1657,38386973832974678144630849),(1658,1148524020201046182),(1659,1013431976379195542),(1660,8194826372417464354146006098804744),(1661,1116998822943662096),(1662,68010010282024888819695752),(1663,4706091024657320830525482317480071),(1664,7969952822025031950489),(1665,118207835963539),(1666,968391031027835033),(1667,386578382959305069783817540949021120692241),(1668,15503908999),(1669,9371810781740125044884),(1670,1135012671898640540),(1671,131403989008559),(1672,102770058275970783923052564),(1673,38387453479834795660148768),(1674,9408852906269715611798),(1675,8052809885368284702762095335383058),(1676,4686035992510108016669),(1677,38388006850631809420886048),(1678,9408668239440653861014),(1679,16979787800),(1680,4686035992509906690070),(1681,140200686035094),(1682,16710893632),(1683,38388006895683750760792096),(1684,7933059319581075726472),(1685,479138343962291102634094280808997119688736),(1686,262463238002884740209226858500),(1687,15503843526),(1688,16644841598),(1689,7969952822022145908869),(1690,1720444885033402430),(1691,1720444885033214017),(1692,9298059818841827450941),(1693,4686035992508765700128),(1694,1720444885033214014),(1695,1121523864994128056),(1696,4685909893919564873760),(1697,19647332235236435579535368),(1698,12987079838376621940768),(1699,1585320401255964704),(1700,1261054627055607827),(1701,114859759342613973703311405),(1702,314466089898014508338383159316),(1703,9408956492909435797708),(1704,981897982156210240),(1705,12987651859851130929184),(1706,62871559003799854209179781),(1707,53199119357155448965939336),(1708,106115624247446),(1709,210015244501051),(1710,119996218156275477900427289),(1711,10330505466592283009046),(1712,3137817),(1713,14130629332913497522198),(1714,12987070831176964505632),(1715,208924121587772),(1716,11806479192864682352657),(1717,990910129817329812),(1718,1711436584052031547),(1719,1720444884831576111),(1720,15385147574503101579341),(1721,1720444882952527919),(1722,299484210213223333887750577621363996172296),(1723,4686035992509906690073),(1724,262470492148165809933201719312),(1725,1040453574143418569),(1726,106115490029716),(1727,999917329072070806),(1728,1135025313731870844),(1729,3800466176181677662233),(1730,940931148534558564588571697184),(1731,1711436584052072507),(1733,76775939693587300212023321),(1734,314466089824205014045408100372),(1735,7969961819876021706887),(1736,51178016225478991900676069276831260692),(1737,76169742915970285777748092),(1738,168797668231353639991157475904853425307652),(1739,210015244607582),(1740,519972560299795235629690440237428496515116),(1741,65288783476248604302254213),(1742,626467786099326739774585774268),(1743,990910129817288852),(1744,99135754491495030974652441),(1745,68009936535594184767242373),(1746,1139529467276009619),(1747,11806488233050628382752),(1748,108312969494662),(1749,10330505466592283009044),(1750,1441220604597854240),(1751,1040449725718405270),(1752,76170185763930494244798588),(1753,115465402853036562720612384),(1754,8117535783463230546077),(1755,14094442976985704554590),(1756,3568292112821534112498423335988793390680842272),(1757,14905541226988472623148),(1758,623989487689483388551901184148),(1759,8043748802220925706402),(1760,1589822351347335190),(1761,990912329042010308),(1762,1589788262325731336),(1763,4361203391989789400602839052197981),(1764,14905446628855839596585),(1765,127558852821167),(1766,1711471770773463132),(1767,1148548762098712766),(1768,9150584978438899777668),(1769,972894630990749843),(1770,972895731106521223),(1771,1724914395572043808),(1772,999917329072046230),(1773,257520848017045989606123896840),(1774,85771571437601),(1775,4686035992510108016665),(1776,1589840494832894014),(1778,76473265944715673285705885),(1779,117110941851805),(1781,136354073288905),(1782,1144052852139499615),(1783,959382182840967316),(1784,950360688592978068),(1785,38388006895682650913603616),(1786,4686035998008135876640),(1787,122408425186410819356295234),(1788,14020088513049064382509),(1789,1121517267924459668),(1790,1860056473481756734),(1791,15385147574503235821645),(1792,118211795820692),(1793,15532302638996890222600),(1794,12987070831177568526368),(1795,75264155684703896891367575),(1796,12987070831176427241489),(1797,12987070831177568362525),(1798,106115355779234),(1799,14942245541958624911366),(1800,1139531116745236676),(1801,29319919473846178935898120),(1802,959366236432547868),(1803,8560262142083443769477),(1804,954847243776589908),(1805,232759023736076107084845989908),(1806,29319919527918515347783700),(1807,3579060206902842753046),(1808,4686022485558174384160),(1809,69823657410009289765077124),(1810,38387896273767753061204000),(1811,1720444885033402462),(1812,66498484090639526938181777),(1813,1013430327178879126),(1814,4686035992508765798425),(1815,1720444884026662977),(1816,999917878961578119),(1817,972895731105652807),(1818,4021732521227411881988),(1819,7674638256168252850309),(1820,1121514519010779269),(1821,1121489227089125521),(1822,896320791800758407),(1823,1148538315999994054),(1824,14020088513050138124341),(1825,12986944728737324933137),(1826,106389051217826614702506001),(1827,188022595969049),(1828,1035950524204638342),(1829,1040450275608436883),(1830,8154032906457613582396),(1831,75264118773201901591314632),(1832,990910679572783251),(1833,7969822200040766210183),(1834,1117002668414541833),(1835,29319919527919614859411478),(1836,999917878962176153),(1837,38388006895683748747452445),(1838,37782510954696409440813088),(1839,1585320401457225760),(1840,314466089897982970496003866653),(1841,262463238002884740209696759812),(1842,7969961822626411495577),(1843,7785431311701242953865),(1844,8486470664937689784454),(1845,569517707998579934010404946054),(1846,7969822190145161560199),(1847,309514329740872988338164072470),(1848,465523892125557326400555437718122614956036),(1849,1720444885033271343),(1850,6493974569610265034833),(1851,1144051203006070808),(1852,1117016417478811854),(1853,29319919505400516070023188),(1854,55616491367525793297211525),(1855,136905037242564),(1856,959367887847833733),(1857,972895731307823254),(1858,1044952225699930276),(1859,990909029500231833),(1860,7859128219301800099880),(1861,136904701427847),(1862,12618036868861838041110),(1863,1044936280432255139),(1864,136905171460193),(1865,1441221704109490201),(1866,119311306506264),(1867,465560780758335966848161577772061756563464),(1868,8560118009301033877639),(1869,136903627710648),(1870,828761849185149061),(1871,869295895300423853),(1872,10367642179909597126688),(1873,1035925232349929606),(1874,972895731307823239),(1875,4612122917624860639254),(1876,114859759342597481028755488),(1877,137454457340082),(1878,990910679573217413),(1879,2535563671855448907461402672087084),(1880,12986944727638283100185),(1881,7268863942938726662278),(1882,12618144956902162350131),(1883,12544222866020157857817),(1884,5571353610007513546817),(1885,8117540287063193264261),(1886,38388006841624610300231709),(1887,8560307184677793996933),(1888,11363577191111095369757),(1889,3579082729299630407712),(1890,9187496469987362930820),(1891,9335178530960543547549),(1892,972895731106570390),(1893,1121515609998917656),(1894,1787965337627713540),(1896,1441187619047546897),(1897,999917878962176135),(1898,896314743211597958),(1899,1121513419163902150),(1900,972895731106242695),(1901,574474001627545014367587459225),(1902,9335025395928627650713),(1903,1139528917520195737),(1904,8560262141533687939208),(1905,136903425753172),(1906,1116979029519540358),(1907,98417969012898),(1908,16913277052),(1909,8781695141207319584934),(1910,631418941461512557183219908808),(1911,8781695141205238923414),(1912,136903694680233),(1913,2515281262251981731506388558430236),(1914,38387453493361538668937248),(1915,9187469458837173674137),(1916,7563957791726800871560),(1917,1121501872479453332),(1918,11806353092076257116189),(1919,136904701411492),(1920,37782510954693660795731988),(1921,97867676172351),(1922,999919528296767638),(1923,1121523864993964185),(1924,101166211055763),(1925,8560239617486827618436),(1926,1013420430231675033),(1927,138546787377239),(1928,1540300898059345987),(1929,65289410679057909309161607),(1930,623997042516337023134806482965),(1931,7859141737249454194841),(1932,7969961814927749488775),(1933,139653010940109),(1934,1860056473481699393),(1935,16711876761),(1936,16711950489),(1937,16711868569),(1938,16711753881),(1939,15973802153),(1940,7342632901535245418628),(1941,10330613552982870097937),(1942,623979812814402588027828510740),(1943,66196437058138960729112723),(1944,17114824828),(1945,38386973832974677137858589),(1947,9298059812248247607377),(1948,4686035992510108057665),(1949,1148545463832068262),(1950,38388006945224996063715360),(1951,887308094182588581),(1952,6004321182859828933574743132520453),(1953,66498779238544706290983045),(1954,38388006954232195318456352),(1955,262463237744553761983627837444),(1956,15385147560759206117436),(1957,981897982155882520),(1958,959366236768223379),(1959,14020088513049064284205),(1960,1585320401457192977),(1961,1013431976379072665),(1963,12654934852911363571780),(1964,129757942677573),(1965,16644579454),(1966,16980574272),(1967,14093884498193632993367),(1968,12544348973408069525524),(1969,6247608626919592062976466960687140),(1972,262470492295739760873408970758),(1973,7969952822025367265413),(1974,1071984268623061157),(1975,990909030104375444),(1977,1932097572630618137),(1978,8560118009301033877637),(1979,16980574334),(1980,1008926177124515936),(1981,7748497032860723172618638864425054),(1982,122060287959187),(1983,99517547618454),(1984,968389931314954393),(1985,2150173130585465956269840052797468),(1986,16980279380),(1987,1062977068563013765),(1988,3468379745756368805908),(1989,851279296895164548),(1991,8707908162161353302184),(1992,119687567288493311217205314),(1993,1648378493358686257),(1994,1044959371854258309),(1995,9408965508355497230498),(1996,16980115520),(1997,12987070831177568526401),(1998,572010483352510493),(1999,9371905340287721914396),(2000,1022421581635739802),(2001,115461787683026678271713342),(2002,2072640),(2003,968375086901149849),(2004,954875284611965065),(2005,7969822190145161552008),(2007,63473212974271282552515532387802103852),(2008,435579043897361968613270922097335309008913),(2009,172881056634390048085893715139839213666326),(2010,8486358059002610696360),(2011,14295834787),(2012,65289853400915678338285701),(2013,11363505130768278126597),(2014,8707908162161353261224),(2015,14647097636781151133702),(2017,139100368904345),(2018,7969961814928219381896),(2019,4381493223491685054086858595696774),(2020,11806353092076257017881),(2021,8080646798916378140820),(2022,4612122914324849532953),(2023,10330568534581466963993),(2024,9372062935482716618805),(2025,4685864846377076596744),(2026,15089914069593136472110),(2027,17614238568164229386743457245607403566),(2028,1148544912062988454),(2029,1387199398966370354),(2030,1121506819408461848),(2031,1148524018992881814),(2032,1148524019798188182),(2035,869295895099048086),(2036,1135008823070654488),(2037,99516943638678),(2038,11363487112520941248532),(2040,89464532510089730620424200),(2041,119688268305299409180672066),(2042,1783483730917580844),(2043,16979918888),(2045,1540278906820042759),(2046,12752191651),(2047,15089733919010300411908),(2048,9297848146915528573052),(2049,1134991228871409788),(2050,15839584452),(2051,981897982156111924),(2052,1148544913740734662),(2053,1135026966690889852),(2054,1035947774888738918),(2058,13154754729),(2059,981897982156013608),(2060,14020088505352482988085),(2061,15385147558008749203492),(2062,14905446628856040955950),(2063,6198808639032118452264),(2064,8264952076524132671509),(2065,139103791775908),(2067,12617949353),(2068,119695462535472760259706912),(2070,240188780329932567419241570324),(2071,1008905281101094964),(2072,1012737713966424133435226759174),(2073,136901614051380),(2074,1135030266232430748),(2075,138001461330070),(2076,1134990677303287831),(2077,6678405983748827086872),(2078,99517144965255),(2079,9297920213305659523196),(2080,549711271869839665271319838870),(2081,106115691282594),(2082,9371648620262064889941),(2084,8701468188776658409987367395074069),(2085,28412966764657727915630612),(2086,6641530511650326749316),(2087,65894242622850078675615876),(2088,15089819494548301324294),(2091,4686035992508765642769),(2092,2150158270771006118245676664365097),(2093,1002763471934451529142858489922),(2094,12986944719391476154397),(2095,11806488200064071442464),(2096,1116978479696093205),(2097,515044718533180521813973803150),(2098,864776896872185889),(2099,5172482445883181336213251081650312),(2100,136901278285876),(2101,12080627764),(2102,1932097572630618177),(2103,990909030104375449),(2104,123615875086324775648419849),(2105,1144015472569794708),(2106,10330415394599735599109),(2107,75263454253501204348280885),(2109,115465919361883271307444302),(2110,1720444884026638383),(2111,15089733919008555704326),(2112,7859249837935705792647),(2113,1017930627264356485),(2114,1022421580360491158),(2116,15237582618667453587521),(2117,959366238378950809),(2118,257520848090801439051752808456),(2119,2150098845719558013830939430526982),(2120,8560262142083443753095),(2121,119860794826885),(2122,990909030104408212),(2123,1062973771169046661),(2124,32038674262801896899411984),(2125,21103644591356310488466182758950354988),(2126,67128589915620850930703460413957505056),(2127,139654620258367),(2128,76774611528019490816663605),(2129,1715941281379090457),(2130,38388007008281436214435865),(2131,11806208974137992618001),(2132,8117549295912521187534),(2134,12618144960200965808201),(2135,255041944922882352690147565590),(2136,138555176239228),(2139,16980435108),(2140,15503483004),(2141,2211045119104011747347490360803356),(2143,11400659863431165681693),(2144,1035942826683719814),(2145,1585320401323032655),(2146,1148541614467752086),(2147,54407270255860006139895860),(2148,527425932573040667241065750621),(2149,137454121795765),(2150,9187469457737461080260),(2151,563003285574426649),(2152,1540298698364862486),(2153,9372081020809457844379),(2154,7859159753297432559769),(2155,616559429417538320172630352020),(2156,8707908152267560771760),(2157,1441187618913329169),(2158,1148538315932352583),(2159,1121515067693007013),(2160,75263749811297728177938580),(2161,69823546729544850930417811),(2162,101716168220724),(2163,14647043593583743614985),(2165,3813571725788089097428966604677465285943738412),(2166,12987079838376689000521),(2167,6789194547778630762632),(2168,8523368657784918950023),(2169,118209849376915),(2170,8117526774615043711123),(2171,990909029500035219),(2173,35893517124237668732998863819085447176),(2174,2150175607069564678944540112306220),(2175,7674714813513627435144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614020 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fac750804902f9 0x29ac32f8acb02ae 0x69c66540499dd2 0x2446c941a7950a) (w 0x128e251897e87f3 0x3ba45358101026a 0x1fbe08c8f888dbb 0x2a124f8ceff14e9)) (q (w 0x332e5048c358fd2 0x285a6c4c6f51509 0x2a740e088c503ea 0x57480081830072) (w 0x4d42ba8c85029a 0x29ac308862312fe 0xe0c665841d1dd2 0x3ae42ba4039950a))) (q (q (w 0x102c01c86dd0307 0x16746c487850bd2 0x332c20e85610af2 0x326c32f84b70706) (w 0xe67748a6b150a 0x5344158f15187d 0x15843478e5711be 0x2584101841d150a)) (q (w 0x7067748a6b1996 0x1c043c285e52071 0x2a1401c84b70706 0x10147078dc8942f) (w 0xefc63883510852 0xd7c44089231056 0x2a740809049118a 0x7043118a171596)))) (q (q (q (w 0x1e142f289610406 0x326c32f80390e02 0x29f425b8383066e 0x275c7748a6b1456) (w 0x39ea01ccccb150a 0x3ba453589611882 0x3c9466580390686 0x3ba45358661150a)) (q (w 0x80c7878aca8383 0x3ba453589611882 0x285e66580390686 0x32c2565d0b11509) (w 0xefc4898f370c22 0x2b2c5e78b230f86 0x53450b815d2002 0x332c7748a6b0ac2))) (q (q (w 0x4162489c1c10072 0x2f6c6a38d5b1c3e 0x2354462888303ea 0x2a7460589231566) (w 0x22f45878cc90cbe 0x29f4565865f153a 0x3ba453585611456 0x70452089d71996)) (q (w 0x14d42378cf29597 0x29ac66581c11482 0x7d45354c719dd2 0x2f92679cccb1dd2) (w 0x2f0c26980630a72 0xe08080030316 0x2d9c5e182350ffd 0x35047b480031c3a))))) (q (q (q (q (w 0x29f4205815b02b2 0xe40d385611456 0xe3c0e08a4113ae 0x29ac665865f150a) (w 0x27c2001cc711dd2 0x2f7c1178473089a 0x3cdc03c8a9117c6 0x2a147748a6b127a)) (q (w 0x29044eb8ccb034e 0x81c00141a78382 0x33cc48981a71596 0xe7748a6b0cbe) (w 0x29ac0018f3312fd 0x42c466580391dd2 0x184c7b44003950a 0x160456a8a890092))) (q (q (w 0x208c58787cf1992 0x1ec0be815102ae 0x25846208a170406 0x29ac2b08a7d0006) (w 0xe41a18a851dd2 0x70452089d71996 0xe64158d5c8007 0x29ac08081270945)) (q (w 0x5740c540499dd2 0x9ac28389610092 0x3dd2024ca850006 0x25413585070652) (w 0x2a14001870312c2 0x25471d8049207e 0x1fa450489610006 0x23fa024ca851936)))) (q (q (q (w 0x2a2c23784992062 0x2acc56c8cc917f2 0x1a4c46b88d5161e 0x69e32f85610a7a) (w 0x3cdc53a8ae90d25 0x26e425f8cbf1482 0x3ba453585610b3a 0x2ec20e0c003150a)) (q (w 0x2c8c4bf8f370bca 0x5748008e570c46 0x197c02481c1029a 0x15843f48c9b1412) (w 0x141c4b08ee914d6 0x126542800304d6 0x235c5fc849d0d19 0x197c4588b0f1566))) (q (q (w 0x128458b8bf88383 0x15840e0857d0932 0x29f413d41c18cbe 0x56c0d3427b8006) (w 0x282449e8f371646 0x188c4bf8209040e 0x28ac53e8a410382 0x25820d3cee914d6)) (q (w 0x69c2f28a8501de 0x1247988a8904f6 0x25840018a850e06 0x3cb4535404999e6) (w 0x1fa402481191dd2 0x6242ba4049950a 0x79421241a7830a 0x47444185370f22)))))) (q (q (q (q (q (w 0x184c30f8b230816 0xefc54e8e57118a 0x28ac8398ac7029a 0x1f3c544865f0ac2) (w 0x29ac50489610406 0x17a404c893d092e 0x12dc1cb8c35034e 0xa642bc859d1dd2)) (q (w 0x12453e80450db2 0x128a04cc003150a 0x22b404c8101025a 0x69c2f48093010e) (w 0x1b642bc859d0532 0x30d45048a7d008a 0x12dc1cb87cf1512 0x29ac54280490006))) (q (q (w 0x30ec4bf40999dd2 0x100412f8d8d0c46 0x3ba45358a9906ee 0xc1cb87cf1512) (w 0x2a1402484b7066e 0x86c0e241a78202 0xfec64983b50182 0x20145cb841b098a)) (q (w 0x3ca4299896504be 0x235409f8693115a 0x18443118ab312fe 0x5340788e57153a) (w 0x197c2b089b9034e 0x2641cb87cf1512 0x282410184b7066e 0x5b42f48a6b186a)))) (q (q (q (w 0xa642bc859d1dd2 0x12453e80450db2 0x79204cc003150a 0x38bc6ad84250a26) (w 0x220c4918b230816 0x231460586130c3e 0x5341df8a9d1cae 0x125c04c9073158e)) (q (w 0x28ac0b682030bd2 0x28242b085790b3a 0x1f3c544865f186a 0x12dc7748a6b072e) (w 0x29f402286d90532 0x2660018a850092 0x1b74839837f2005 0x30d4504809912c2))) (q (q (w 0x12dc1cb87cf1512 0xe54280490006 0x17740c7843521ad 0x1260018a51150a) (w 0x400c699877d1949 0x3aaa04cc18f032a 0x402c19e879d0ada 0x26e46e5882f056a)) (q (w 0x3061568bb30d42 0x29aa04cc13d0131 0x3fa404c40f19dd2 0x374c1fc409982da) (w 0x5b47f4813d0322 0x27c2ff8e30834f 0x34142b580371b7a 0x8240248a5f16ae))))) (q (q (q (q (w 0x26407886830422 0x64201bc13d0322 0x4f41ca89a11662 0x3fa401b85748093) (w 0x4f40b681a70092 0xdc45f9002806f 0xdc2ee8a84806f 0x158c2b28f68806f)) (q (w 0x3c4a024c5850afe 0xdda04cc1630b9e 0x15cc68a40f1866e 0x3c1a0d3c5cb02be) (w 0xc52f81c18dea 0xde542803714a2 0x16b210dc64f1b69 0x1ec54a427b85e6))) (q (q (w 0x19c02783508533 0x13e08b90511506 0x13c2bf8a3d183d 0x37247e482e305ca) (w 0x80c2698871168e 0x13e32b865d0ac2 0x235c6ff878920d5 0x1b0c2be84eb1aca)) (q (w 0x2a5c00185610406 0x9ba033c9e313ca 0xb8c229807b0472 0x20fc42d8dc91f92) (w 0xd448288e0f1116 0x220c41588511d52 0x19c10189dd13d6 0x15842bf81170afa)))) (q (q (q (w 0x2a5c4f180031b0e 0x197c835423993ca 0x80c11c88df1c0a 0x278c4f28a970006) (w 0xd445c28e048473 0x246448b882b163a 0x15fc08381170472 0x158410189dd13d6)) (q (w 0x278c4f28a970006 0x41440bb423980ce 0x197432b859f09a6 0xd447028d87009e) (w 0x20ac46b89171d52 0x22e45878b771106 0x2a5c00180670472 0x80c4ee89eb13c6))) (q (q (w 0x41c40be404f93ca 0x4dc0ca406782ee 0xb8e32f8e728473 0x13a179c211173d) (w 0x3592027c5790c42 0x3574814437f8406 0xed66ae8ff4872b 0xaee31082bb13c5)) (q (w 0x3ed21fcc4650b35 0xc8c18b43fb9a1e 0x7d43338c04862f 0x279c15d84b68837) (w 0x102c20d42bb8fce 0x276c3f389e70837 0x27cc3c482bb0542 0x299a21ac4b70577))))))) (q (q (q (q (q (q (w 0x25c7e34453a0be 0x1f3c21a4499890e 0x80c5fa9068886b 0x10d415089db13ca) (w 0x41a2251c7e713ce 0x165c08082990cbe 0x80c4f284a30abe 0xa844ed804f13c6)) (q (w 0x1f9c4f384b7086a 0x3a443a88e7e8947 0x279422684a313be 0x125c3f389e7086a) (w 0x12fe37189de8947 0x1a1474b86e913d1 0x12dc02789e3095e 0x22544108ab30c22))) (q (q (w 0x279403d817d104e 0x1f9c4f38203086a 0x12fc36c82a113b6 0x18442cd8101092e) (w 0x13c4f1844d0946 0x279c21a89e5096e 0x3c2c15089db0fce 0x164c2cd896b0282)) (q (w 0x113425186110c52 0x276c02789e304d6 0x279c25b84350542 0x9ac78544a38fce) (w 0x25ac75d844d219a 0x276c02789e30c52 0x279c25b84350542 0x184425189e10fce)))) (q (q (q (w 0x153c6e19006897f 0x131c49786970a42 0x278c03180750996 0x10d415089db009e) (w 0x1bec3f389e7096e 0x43346268e848a9f 0x1de45e28f0a8b2f 0x2a0c44584548b3f)) (q (w 0x20ac0be817b005a 0x27cc32f868f11be 0x1bec25f854f0f9e 0x277402784a313c2) (w 0xa844ed8203096e 0x10d44f287e713ce 0xb8a016c6bf089a 0x138222ad05f16e2))) (q (q (w 0x128e43c8881163a 0x2d1c53f82330e2d 0x80c36d8be30a72 0x2fcc2b3865f08f6) (w 0x2e7440685968467 0x157c11989e108ba 0x11544ee89eb17e6 0x2a6c2028ab30406)) (q (w 0x1cc474889e912ba 0x1e244f2865f1c4e 0x1bd43e789f315b2 0x87c4df804f13c6) (w 0x12dc21a82a113b6 0x165a119c7e713ce 0x277c76b845d0d2e 0x1cc4748823308da))))) (q (q (q (q (w 0x27cc32f8ad91c4e 0x13c4f186f50f9e 0xa844ed821f137e 0x27943f389e7096e) (w 0x1d047484233886a 0x278400a8c8f13d2 0x117423188fb0ada 0x166c00e8e510b2a)) (q (w 0x4041ed861112d6 0x5ec0be868f1c16 0x208444788d506a2 0xb410189dd0466) (w 0x278c3e789f30cbe 0x276c10f89bf009e 0x1f9c4f384b70542 0x153a016c43513ca))) (q (q (w 0xb403d89e108ba 0x87c4df804f13c6 0x279c15089db096e 0x106a016c4350fce) (w 0xa844ed804f8f12 0x1f9c4f384b70c42 0x18842b0857c8467 0xb478f894887b7)) (q (w 0x19846e08bc6805b 0x235c3b48892886b 0x12fe3308bc71632 0xb42ee823313c5) (w 0x95c67c4233a0d2 0x19c22a8da70056 0xae00088450406 0xac4df8e07197d)))) (q (q (q (w 0x21c46488e7121ce 0x15a4349853509a6 0x20ac4288bd5163a 0x248c30a86251106) (w 0x3d7c71289251242 0x197c37480db0e62 0x279411089f30f12 0x12dc4ee89eb1312)) (q (w 0x279c4a4820313c2 0x1ae415089db0fce 0x1ba456c8f7a8057 0x279c1018e0511aa) (w 0x278c15089db0fce 0x1f9c8174257896e 0x252401685c304ae 0xae110802b13e6))) (q (q (w 0x95e29a846f17c5 0xae11986a10055 0x115632b85671631 0x55420d86291f65) (w 0x15e43e789f30f12 0x27ac2ce89df0bd2 0x278401684b713ba 0x1f9c4f382331292)) (q (w 0xae01582a113b6 0x12dc01582bb13c9 0x1794863402b8f9e 0x2bb43f389e7096e) (w 0xac2e689e5092e 0x3d4a015c9ef005a 0x106a016c48b0cee 0x3ac2119c7890c42)))))) (q (q (q (q (q (w 0xbec62442a18c52 0x1d3c786824c8577 0x1bdc4d1845b1322 0x5ec0a99050896f) (w 0x134c64890e702fa 0x14d434944e19a92 0x31dc50984e08a9f 0x3b9c1ba44e19a8e)) (q (w 0x44e09981128b2f 0x1a522d6c46d0869 0x179631483d5053e 0x1a1616d82e10d89) (w 0x11e234bc1550b4d 0x13bc3d146bf8042 0x35e2361c6250d16 0x15a435f46c59652))) (q (q (w 0x19840f78ae702aa 0x39643bb827a8d7f 0x3e047f08fdf0b7a 0x138213dc41502ca) (w 0x26bc2cb44e183de 0x1b760498f748b2f 0x12c629c844f0961 0x83a374c4570955)) (q (w 0x14ac38c420f8c8e 0x6ce0d9802a8a57 0x31aa37dc3eb0055 0x4c46d8470389e6) (w 0x7bc33084ce8e33 0x20363118a50900b 0x2ba422c3810ae9 0x9e16181ad004e)))) (q (q (q (w 0x3542057c67d1a9d 0x38401541ad8ee2 0x244e0b190f091f7 0x2af2497c3372115) (w 0x2c3c1ec8c130ed2 0x2526310869511ae 0x25ae52f800314a1 0x2b6a4c4c6210afd)) (q (w 0x46400249a18f12 0x2ed401e8ec4800b 0x1764380845d173a 0x1d4e3a98f8e9373) (w 0x2c9a4dfc6671a99 0x1c4460f88230ede 0x197c78049db8232 0xb9c0268f4693bb))) (q (q (w 0x48460283d70792 0x37cc7a28e57021a 0x197c4ee8bf50f12 0x3012026c6210ac2) (w 0x277e32f8e570ed2 0x31424f0d0bf0e79 0x183c5a849e38ac6 0x38d2307c7990cf6)) (q (w 0x19ec782479989ea 0xf643178b9293cb 0x27a624184c093cf 0xaa4f5ceb30d95) (w 0x121470b437d86fa 0x14c1bc49ef8dd6 0x111c26049f180aa 0x27ce0b4816717f6))))) (q (q (q (q (w 0x5400c84450981 0x150c4f98e2b1b7e 0x27ce2ab86f70b8e 0xfb4421c843037d) (w 0x28f66f3802a942f 0x33613180cd05ed 0x2d1a17bc33f1e5d 0xdc4b04a7f881e)) (q (w 0x188431489729523 0xaae31282aa952b 0x429254bc8d7178d 0x3ad41a54ac78f12) (w 0x2494490880917aa 0x14d48164acb9ebe 0x80c82f8db9168e 0x22361e0888c95ab))) (q (q (w 0x3fb463b8d4515aa 0x20ac5b0888111be 0x4640be88231052 0x217256ac07b0406) (w 0x23fc7f68a5b20be 0x14e45b08ad91102 0x208c41088291d42 0x1ec101817d205a)) (q (w 0x407425a4a5b8cbe 0x397c47f44b5a0be 0x22042518ad9163a 0x1ff43ff84b510f2) (w 0x10ac52d8115020a 0x29442e18a5f0cbe 0x80c53e8a2b15aa 0x11142e68e4a91ff)))) (q (q (q (w 0x1a84060848912d6 0x297a060d0b90dc6 0x4046d48a5b0922 0x15b431f85951ca2) (w 0x2b544bf8a510d9a 0x1ae403d88ff0726 0x29f451587410e62 0x290411782211512)) (q (w 0x1abc35880410182 0x1b8c35080db0ea2 0x3064eb80e10056 0x3bc19685d112d5) (w 0x16c677385b091ff 0x2584060838d043e 0x36c85c875911fe 0x30635086e31b96))) (q (q (w 0xe343ac8e8f0b61 0x16c635086e31b96 0x10041338e3d1d15 0xcbc19f87f91b52) (w 0x1d6611780e10056 0x1fe635887630345 0x1a84070802b0442 0x2eec00c4a5b8dc6)) (q (w 0x3c62e85e895ab 0x2b54222846908c2 0x296c3928723056a 0x36c3a08dcb0d06) (w 0x3f340b686e30d42 0x25d2230c0e10056 0x8bc0d181c71596 0x1c6c35882eb16da)))))))) (q (q (q (q (q (q (q (w 0x1e1c3068c2d136e 0x16342c489991d56 0x17a423684010b1e 0x1244745805f06f6) (w 0x1a0c23082670912 0xf3c3a082210e62 0x1b8c35080db0b62 0xac1018fcd02da)) (q (w 0x3d7c52241c781c2 0x1dfc487856d15b2 0x1e2462e879d1c82 0x1c940d1800f056a) (w 0x3bfc7628c550e36 0x88439881c71cfe 0x36c2d887411b96 0xac7e686e30d42))) (q (q (w 0x1c943fc41c781c2 0x8840e3833d056a 0x3f3437186a11b96 0xbd20e3c0e10056) (w 0x3f340e3899d0b86 0x71e070802b0dc6 0x177417ac76312c5 0x2bec4a944618056)) (q (w 0x2a5a230c4610913 0x1d44357844d1e92 0x188435086e301b6 0x1626070802b079e) (w 0x8842c6c2f50055 0x30435081c701c2 0x17443b18a608c1b 0x71c23085890c1a)))) (q (q (q (w 0xac06086a10442 0x3842c641c781c2 0x1a4c2878c6c88c3 0x2ae458e8d670f4a) (w 0x248c21f86150c4a 0x197c5658df3123e 0x327a287c7891ebe 0x25d431f85950202)) (q (w 0x28d42b6807b0726 0x29144e5845d0d9a 0xe4e10186b1045e 0x16dc2c4c6070f3d) (w 0x36a419f85731d56 0x143c1c9849117f6 0x11847e682030346 0x8bc02082a9056e))) (q (q (w 0x1abc3588fbd044e 0x71c10f80ef0ea2 0x8843a080c1079e 0x36c39880e10056) (w 0x3262060c6e30d42 0x23fc4b041c78af6 0x1186355868e8727 0x3aaa060c7db0181)) (q (w 0x12446d4833f0ae6 0x3d7a287c6e30d42 0x143c4fe85610bd6 0x11ac15484d90f3e) (w 0x1ac47de844d0082 0x36c39887510d5e 0x1a841108a0b0dc6 0x1f6c504862101c2))))) (q (q (q (q (w 0x87a2bdc7e913f6 0x5546af421f8b62 0xee415a458d83c2 0x163c0e481c3016a) (w 0xbaa1dccf431d8a 0x16341dc83bf17fa 0x25b4721863f1262 0xac44158ab9163a)) (q (w 0x197c492891f1246 0x1cc42e189fd1ebe 0x6b42b689c1131a 0xac37180db0e82) (w 0x282c3ed8a090f12 0x11121dcc6a10442 0x3944498858d19fe 0x2c744b68e430c7e))) (q (q (w 0x249449182b11056 0x1e244c68f5f0cbe 0x124407c8da88b1b 0x2db4234858d182a) (w 0x1d443ab86af0d62 0x252c50483b919de 0x15ec19687db035a 0x372c398802b13f2)) (q (w 0x26341108a0b0e82 0x87c4e080e10ea6 0x30437186a101b6 0xdb42dc40f98fd2) (w 0x3a6c59d84850ae2 0x4647b041ad8b9a 0x27ec2b689b886db 0x3d7c48f8b0f06da)))) (q (q (q (w 0x28246a881ad13fa 0x3c943ed82ad1296 0x1d04505821f01f2 0x38401582210fd2) (w 0x1b8c35080db0e62 0x119c00740c18182 0x3e63b58e4081b7 0x245c358834d0e36)) (q (w 0x22e45bb822f1012 0x4642b0858116ca 0xf3c71641ad879e 0x255c52a8a6d0773) (w 0xcb42ea85c313fe 0x1fa4070802b0dc6 0x1f6c33586a10442 0x40842e883bc88cf))) (q (q (w 0x243c4048ad906a6 0xf3c3c48e411232 0xac4ff8a6d148e 0x258c08c8a52877b) (w 0x243c5598ad90966 0xd4c3b5876f1c82 0x258a259c3cf0696 0x20a41db8d371f9e)) (q (w 0xede433886d15b2 0x219c1db8ad906d1 0x2b1c53043698966 0x39021b4c36912aa) (w 0xda401543b7971a 0x1ec08c817886d3 0x27e450589fd02aa 0xda44e0894b13f6)))))) (q (q (q (q (q (w 0x177c2f185c90056 0x3bfc38d822f077a 0x8843f480e11cfe 0x1f6c33586a10dc6) (w 0x158452a417988ce 0x255c59585d10afa 0xf3c60c8c63122a 0x29b478e890e86d3)) (q (w 0x19ac3f389ff0442 0xef635087e90fb6 0x3f40f087590efd 0x136456082cb0f3e) (w 0xaa45b2846b0202 0x3ef4175822f0082 0xef4720871b0d62 0x2bdc4ab8497071e))) (q (q (w 0x1b8c52a8561035a 0x1a7c4bb8789079e 0x29b452383690c22 0x1f9c4ff86a10442) (w 0x5e422687e908ce 0x38401587db0cd6 0x2de439283b081fb 0x329c15941ad8d62)) (q (w 0x6b479f8041058e 0x429c0be893703c2 0x2e0403d887b1046 0x255c8108a370076) (w 0x3f479184910b9a 0x1a7c4bb83690c22 0x27fc5368a47079e 0x5e422687e7139a)))) (q (q (q (w 0x38401586e308ce 0x19ac35082210fd2 0x162471140fd8fb6 0x1ac4020850f17f6) (w 0x1b8c15487250d5e 0x3de20bcc6a10442 0xad4391833d18ba 0x38428d81791f7a)) (q (w 0x1f6c35086e31b96 0x5e607e87e7134a 0xf3c0bc8e2d14a9 0x1f9c4ab89ff14da) (w 0x1f6c33580fd01de 0x1b8c35087e90442 0x30606080e10056 0x306060821f1e4d))) (q (q (w 0x345a070cc290b4d 0xf4c42e40ef8ad2 0x1da41db834c81fb 0xd320bcc3cf0ede) (w 0x37d454840f981f2 0x33c20d6c3bf07d6 0xbec695421f8826 0x7d46d684290602)) (q (w 0x387c64842218cc2 0xace082817121ce 0x5342678e3318bd 0x2f6a165c07b21f6) (w 0x2012175c6671642 0x224c45e436982aa 0xef60f686f0876f 0x3d7a1f5c0771c25))))) (q (q (q (q (w 0x282c4fe8f61015a 0xa62056cfcd0232 0x28146fb44138cce 0xb9c56644679a56) (w 0x25cc09f8c888967 0x143e5b88a9a827f 0x433c00145699802 0x3d84001457b800e)) (q (w 0x2c74270457d800e 0x16262f985e489c3 0x163619d813106c5 0x11222d8c3ab168d) (w 0x44e0c6811300fe 0x17741cc8df10b29 0x15ac2e185928733 0x3c25383f88bab))) (q (q (w 0x2ae44408d8487f3 0x177e1e988231052 0x179630a878b124d 0x18841e781c71895) (w 0x17ae29e8948838f 0x3f2a303c9eb0055 0xd543d8460d8ada 0x1e5431e856d1d56)) (q (w 0xbae0fa82ea86ab 0x413a2a5c54b1c2d 0x407c4eb46ab801e 0x5141c48df08dc7) (w 0x1b8c4e046f1966a 0x27f41ea89748dc7 0x27ec00389fc8e83 0x1aae00a86aa8ea3)))) (q (q (q (w 0x1a3a3a9c8831f91 0x2c3c02447599bc2 0x1fe639c8ef48f3b 0xf0461248058a6a) (w 0x23fe32a89829127 0x439a493c7e913f1 0x5ea4cec17b020a 0xe5c01549b9a1ce)) (q (w 0x27ae3c48c2e872f 0x268a52dc6471ca1 0x2b062a6845b199a 0x38da56ac64f1d75) (w 0xfa40154adb862e 0xece1d9879e87d3 0x1b2a574c7691c49 0x4dc5cd46cb88d2))) (q (q (w 0x19342e08b3e95db 0x2bee0a0880e95ef 0x37ba58bd0c90055 0x1bac7754b21826e) (w 0x37c02b90c09647 0x2c9e29580b510ae 0xa7a598c73118cd 0x1174434429f8be6)) (q (w 0x50c01548698bb6 0x1e8437183cf166b 0x66c4294b3b9382 0x1c844cc900490a7) (w 0x1fa43b189c0967f 0x2d964eb87cf13b2 0x1b8c4e4864d0b69 0x220c58e8e931c0a))))))) (q (q (q (q (q (q (w 0x199c54d89251246 0x1a0c4c2867f0816 0x1f3c4ec84d909aa 0xac0e089470406) (w 0x1fa44e089d716ca 0x108c20089648383 0x21f44438c9489b3 0x13644e587e91382)) (q (w 0x50c74489471282 0x27040808b3b1682 0x50e01585790fd2 0x276226cc5d91735) (w 0xefc74989418f9e 0xac1c1833706be 0x26163f489c10286 0x2d963f4814d1df5))) (q (q (w 0x26160e0898513ad 0x19341ee8d0d1f69 0x3c5c45d86ad0b36 0x1774585872d21aa) (w 0x3044c283dd928e 0x7040a1802b0fd2 0x3041ee48bb93ae 0x7040a1802b0fd2)) (q (w 0x43443d343dd93ae 0x1b8c314810308f2 0x3a9c27489d112d2 0x270410180c1139e) (w 0x7044e589d70fd2 0x387c60b8ba8930b 0x844c284d9138e 0x2d94753817702f6)))) (q (q (q (w 0x2ae444383dd0406 0x21e443d887d1566 0x270c01581431176 0x1fa44e089d713a2) (w 0x273c0e089cb09d2 0x157c84a40218182 0x1b1a1eeccd50287 0x225425686d908c6)) (q (w 0x208c413802f16c2 0x439c08a85a9193e 0x270c2698c911506 0x1b1e1e784e913a2) (w 0xf7436381431519 0x19343f489c10406 0x13644e38c1708e6 0x11520a1c0c1139e))) (q (q (w 0x439c2d443dd8c2a 0x134c6488a8308ab 0x261632e854e9177 0x261464888bb1371) (w 0x246448b882b163a 0x27444e18c170286 0x271c23983dd09d2 0x1fa44e0820309b2)) (q (w 0x5ea0a1c0c1139e 0x1b1a45dc1770566 0x23544c288bb02a2 0x22f4559882b1572) (w 0x11cc1ee8143118a 0x27444e184d9138e 0x80c06089cf09d2 0x22da0a1c7e91382))))) (q (q (q (q (w 0x55c0a88f91003e 0x5dc0be8c6f170e 0x209441188d7168a 0x136631481111732) (w 0x1dbc19882dd21d5 0x33ac30a8c010852 0x2e645598881069a 0x208c410882916c2)) (q (w 0x30fc363c203079e 0x13644b481430202 0x273c4e889c30406 0x27041e784e90182) (w 0xaf42d841438fd2 0x6bc16e86570cba 0x108c2148e0b170e 0x209443d88d7168a))) (q (q (w 0xaf61e786291732 0x136632684630b35 0x270c15e8969026e 0x1fa44e084e913a2) (w 0x16c60a189470bba 0x1fa44e083cf097d 0x1e2c32b81249177 0x42408d88bb08f2)) (q (w 0x3044e789d10c52 0x25a245dc7e91382 0x13a408088bb09b2 0x16c40a189470bba) (w 0x275c01081f51396 0x860e087e91382 0x50e3f481f51381 0x60e3f481831381)))) (q (q (q (w 0x18842b0802b1616 0x272c01089c913ae 0x1e2c23c45b18382 0x48433084bf184e) (w 0x16c41e78c4b021a 0x13a43f489c113a2 0x275c31080c1139e 0x7044e580211392)) (q (w 0x11cc76141438286 0x439c032853e8b63 0x20ac46a817b06fe 0x21644628ab31156) (w 0x19747c888b70b4a 0x395c08b810708f2 0x322c5b28cd11d4e 0x270c0a189470406))) (q (q (w 0x13a43f489c113a2 0x18842b080c1139e 0x272c01089c913ae 0x2c3c54b40658382) (w 0x18843f489c10afa 0x4d401541079396 0x41e08081068287 0x1922d2c3cf1895)) (q (w 0x70401089c9020e 0x1624705402193ae 0x4d44b486e303fa 0x245c54685a50056) (w 0x2ddc4418ab311ae 0x15f445c88b1161e 0x275c4e185610c42 0x1fa44e080c1139e)))))) (q (q (q (q (q (w 0x13c40d840658202 0x209446b8b450d2a 0x18a40fe82bd1732 0x2d0459d813712d2) (w 0x27444e180651392 0x4043f489c113ae 0x19ec3b189d880cb 0x3b4c0b18ec9202e)) (q (w 0x27245a0856b138a 0x7f43108df4820f 0x7063f489c112d2 0x279480b867d0919) (w 0x22840b181c113b2 0x4e409a81290dc6 0x41c31085a50056 0x275c03289cb0ba2))) (q (q (w 0x40401087e91382 0x1f3c02789d88043 0x1fa44e089d70c42 0x102c333850e80cb) (w 0x1fa459d89c11d26 0x1944e489471282 0xaa010c9d70042 0x18945cc4107997a)) (q (w 0x272209ac8230d8e 0x19ec776406580ca 0x13c4eb41c189be 0x37ec30887e91382) (w 0x1f3c4ec802100ca 0xaf619d802a80cb 0x38219dce5d1631 0x273c4e3847316ca)))) (q (q (q (w 0xe62287c02b0182 0xac58585dd21c2 0x166c86f8df08733 0xacc55345898b2a) (w 0x1b1c0be42b39c36 0x2f7437446c78406 0x134c29a898511b2 0xe3e1c78e528dc7)) (q (w 0x1ba63c58615184d 0x1c2423082b91fe9 0x3efc1e781f5183a 0x16942b087c302b6) (w 0x2e940c142b98c42 0xac2b08621219e 0x1844792850e8307 0x1fa44e081f50732))) (q (q (w 0x60e0c189c90cc2 0xd7c1df8e2d1281 0x60c4a38383066e 0x60e3f489c10056) (w 0x2ae42ec8c4d1215 0x169c15988bd138e 0x270c308862508f2 0xd0c06089cf13a2)) (q (w 0x386c08a81050dd2 0xace3f489c1079e 0x5541598e5d12cd 0xae44e483cf03ea) (w 0x27044e189d10cc2 0x60c7ee82b38fd2 0x271c23984be8733 0x7d406089cf0732))))) (q (q (q (q (w 0x1fa44e08183079e 0xe3c61588a08733 0x16544b4877d0ade 0x17741cc86110c52) (w 0xae44e482b3128e 0x27444e186610306 0x2eaa0c1c7e91382 0x2c3c66442b39442)) (q (w 0x1940c189ca8573 0xaa010c9d70042 0x1dac612406597d2 0x60e1e689b703fa) (w 0x31121c8c3910055 0x6c21ccc8b91232 0x12fe3178399106e 0xaa1f9c3f30055))) (q (q (w 0xd84015423b8476 0x143e54c802a86c3 0xaa1afc35f0055 0xf9c01543838706) (w 0x4f609e802a87cf 0xaa1b1c3630055 0xd0c0a3436586ca 0x52e1a1814a828f)) (q (w 0xaa096c12d0055 0x4c401541298252 0x4e609c802a8263 0xaa0a2c1450055) (w 0x904015435986b2 0xe061c0802a8483 0xaa19bc3370055 0xf8401543398672)))) (q (q (q (w 0xf8e1f1802a87c3 0xaa121c2430055 0x92c0154247848e 0xe8e1a183a28497) (w 0xaa126c3430499 0xd6c015435786ae 0xfde1fb802a86b7 0xaa42ccaf90055)) (q (w 0x32cc01548a198fa 0x22ee649802a9157 0xaa485cc850055 0x340401549419a46) (w 0x259e682802a928f 0xaa4b4cbed0055 0x30f401549b79a16 0x270e68e802a9383))) (q (q (w 0xaa1ffc34307fd 0x35f401549c59ab2 0x2726570802a938f 0xaa4e5ce150055) (w 0x3a1c015496592ca 0x274674e802a939f 0xaa4c5c98b0055 0x3d3401549d79e2e)) (q (w 0x2a661a18f0a93b3 0xaa570cbb70055 0x366c0154af996ae 0x1db63b6802a9617) (w 0xaa59dcf7f0055 0x3f0c01548bf917e 0x2d5e7f5802a9683 0x40825b2d0730055))))))))) (q (q (q (q (q (q (q (q (w 0x2abc0154b678686 0x2db681d802a955f 0xaa5b8d0270055 0x42c0154b5396a6) (w 0x2de67ca802a8217 0x1f7212ec34304b9 0x425c01547dd8686 0xc3e187802a970b)) (q (w 0x3b125c6cdc70055 0x13f40154b938686 0x1fc61a187f089fb 0xaa5cbc3432099) (w 0x43540154b9f9e0e 0xec61a183b0974b 0x3e2a5d5d0cb0055 0x40f40154bb18686))) (q (q (w 0x2306460802a976f 0xaa54fc343153d 0xd0c62043f587ea 0x1e0e1a187829777) (w 0xaa2bac5750055 0xd0c40042d385a6 0x149e1a185269003 0xaa5e2ce810055)) (q (w 0xd0c25b472b8e56 0x3c6078802a896f 0xaa01bc0370055 0xd0c2cf421b8436) (w 0x2f6e6f8802a8b3f 0xaa497c92f0055 0x2a440154bc99792 0x2116422802a9523)))) (q (q (q (w 0xaa2c6c58d0055 0x4fc01547198e32 0xd3e1a1834e827f 0xaa0d6c1ad0055) (w 0x1bc4015435586aa 0x2f9674f802a8de3 0xaa1a1c34310d1 0x1dbc656402b8b12)) (q (w 0x9401185818b02 0x293c0608a488b13 0x132637b84c890d3 0x142e05b845b0a15) (w 0x1fda5f4c23106a5 0x1c52b47f7822a 0xf841b14bed90d2 0x180c0d243398672))) (q (q (w 0x16fc2b590a8834b 0x2fd66d58a3e87c3 0x25ba07ec3c501f9 0x305e2ff8c1589fe) (w 0x2aee3148abb1729 0x21d260fcebb1941 0x143a614c56b0b82 0x423c795450f8702)) (q (w 0x237c441882b20be 0xc1c0fb868f0e12 0x2acc44380ee985f 0x36ea077c87910fa) (w 0x32440778efd07a2 0x185c32f81fd10e2 0x43c5f54c358c4e 0x36ec6248351116e))))) (q (q (q (q (w 0xf4482f8cc7080a 0x30d42518ea11dfa 0x3662087c65f03fa 0x2b6446f881d1cbe) (w 0xf44410882b1d42 0x40c5f54351a0be 0x2fae3e48a848207 0xd4446f8a871c16)) (q (w 0x29e40778d171056 0x39ba077c103144e 0x5543e48a8507aa 0x1da4092435183ee) (w 0x2b6455988ca824b 0x2d8455c80f89197 0x29a43c48d3081f3 0x202448c87ab0c52))) (q (q (w 0x2b8e3b583cd15c6 0x30d654383bd12bd 0x27ca61dc7891f5d 0x190c4cd84e7001e) (w 0xd92273c98f0c72 0x31b231cc13921ca 0x1e944ae86250c2a 0x32424f9c7890f4e)) (q (w 0x5bc45b8c3d9cbe 0x1c0014c3f822a 0x125c20c8a728007 0x10661c289b50b3a) (w 0x23541ed84a10d15 0x2a2c45e8ab3161e 0xa7400186210ac2 0x21da14ec41914f2)))) (q (q (q (w 0x3b943ab8e37132a 0x24ec1338c030656 0x257c6978ba70d9e 0x11b44be81e103e6) (w 0xeec41a804d219e 0x1b8447d87d7150e 0x289c53c80030d42 0x167434185e714e6)) (q (w 0x257a1ddc4970af2 0x271a1edc3871b06 0x257c830836d07d2 0x6b21b6c1010006) (w 0x271c543897d03d2 0x5b419b810b155e 0x3d44044893a835b 0x82443b8195132a))) (q (q (w 0xdb40d6811f12fa 0x23547b0810107b6 0x2a2c45e8ab3161e 0x179c14e89d50776) (w 0x15e434186610c42 0xc2b0859d092e 0xdb63f58a68853b 0x7a462b429d853a)) (q (w 0x154c05c83128777 0x3441ae896f013e 0x172c71581931d92 0xa942b989b5042a) (w 0x28a419f8fe70552 0x25f2189c165070e 0x21dc0808ee51696 0x199c1c383750802)))))) (q (q (q (q (q (w 0x3f84543831314d2 0xd760b28a29067e 0xf6e333811f1695 0xa940688c1510ad) (w 0x148c29788568833 0x72420c848b0b7a 0x62404f82f7016a 0xbde514857302ca)) (q (w 0xbdc20ccee50315 0x2a1c1ed897d07da 0x29a41ba84011fc2 0x43cc134835d0626) (w 0x28a419f8fe7054a 0xc6217bc165070e 0x62c56c8ee51546 0xc7c7a8809f11aa))) (q (q (w 0x3f9c15482f719f6 0x199c1c383750802 0x2a1c24b831314d2 0x594514833f1fc2) (w 0xc663f18a8485ef 0x3d4446a8ad91536 0x3b940c580951276 0x100417b83db12fa)) (q (w 0x29a4333838706ea 0x3f8454384970626 0xbde0b28a29067e 0x7841048e6112f9) (w 0xc4c534866705ee 0x3f841ba8a870802 0xe1c24b8a29067e 0xf1c42942f782ca)))) (q (q (q (w 0x22dc06b82fd081a 0x1da42b284510192 0x304c2c280490ede 0x235c46a8819161e) (w 0x14f4333868d11be 0x35e03c8623023e 0x2f7425784710091 0x235c46c86db161e)) (q (w 0x1954133868d14e6 0x35c543827b1fbe 0x59451389d500f2 0x24ec29e81e10086) (w 0x25f4311811f0422 0x9ee10a8a690412 0x9ee13d843116b1 0x3f7c49d80d7150d))) (q (q (w 0x62c4ea805500fe 0x6a40f4814b134e 0x441c38a270af2 0xb5435a414b8086) (w 0x3c6c54f81bf08d6 0x62402b85bd0c12 0x1ecc00884970af2 0x32d454241898b96)) (q (w 0x7cc6a686110c42 0x305c0e242d58cce 0x1a9402d85bd0c12 0x33ec05a80df01d2) (w 0x62c08082d51276 0x1ddc3bd83ed0312 0xde41bb84012086 0x440b284110b56))))) (q (q (q (q (w 0xbdc6c785cb14d2 0x355a06fc9b5070e 0x626154893b19f6 0x11c402486210631) (w 0x3d445f188d7161e 0x62429e81f300f2 0x62c12a86db0202 0x99c02a826314e6)) (q (w 0x26d433380df00b2 0x52c4be8043070e 0x9ec6c785cb14d2 0x3d6c4ea816505ee) (w 0x95417690ee81bf 0x26bc12f886f18e6 0x26d417b801101be 0x285a06fc165070e))) (q (q (w 0x37d47ad414b8552 0xefc1f88a850c42 0x410c12a8379175a 0x24ec01881f30296) (w 0x26d47728e7d0316 0xc6004800b070e 0xde45d687e307fd 0x52e4da904304aa)) (q (w 0x62654288351eb5 0x17ac67d41c587de 0x99e3e68577150a 0x99c54388350631) (w 0x7a40a582a9038a 0x172c534803112fa 0x37c0b2838719da 0x1ad421882248063)))) (q (q (q (w 0x161422682490e5e 0x1a3454288d7161e 0x47c0f08667106a 0x2524542414b8c46) (w 0xe1c0a58a870f9a 0x14f4104897d03c2 0x85453482111276 0x7164a48b008297)) (q (w 0x35c346847717c1 0x1b6c03c81c50cce 0x95453989af13aa 0x14f4311814b120a) (w 0x824534893b12fa 0xc40f082150422 0x10741c3816501be 0x3442018c9b5144e))) (q (q (w 0x297206bcb61161e 0xc653c829d0062 0x1aba06fc2311fe1 0x52e22d87230dee) (w 0x4ce099812709ad 0x11dc1298c370da9 0x1ec36d88850ffa 0x12d484e80f4838b)) (q (w 0x327c08a8105038a 0x27ca07ac07b0db6 0x21e443d8ad91572 0x390427c871e838b) (w 0x119a133c3cf0f4e 0x245448b8bdd163a 0x369c42e88f504ce 0x8c40e2905f096a))))))) (q (q (q (q (q (q (w 0x1e24101807b01ea 0x1ada07ac6db079e 0x132a0e2c6ff0486 0x2972133c6f72126) (w 0x1f6c52e427b9e42 0xb563e78a60853b 0x297414e8a5f0ec6 0x426a14ec27b14aa)) (q (w 0x7f477e905f07a2 0xbde3ed8a5e85db 0x3b2c01542fd94ba 0x18a43108b3d148a) (w 0x9ec52a816d0c22 0x2972189ca5d2066 0xc4c027435d8f9e 0x298413d8a55053a))) (q (q (w 0x29741a282fd06ba 0xa767ce897c84f7 0x3edc73385db1265 0x13fc32942fd932e) (w 0x198459288248627 0x1aaa1aec3d903d2 0xbf41e3c4ff0a8a 0x2e621edc9970ada)) (q (w 0xd0a1f7c3d90c52 0x1aaa1a1c3db0dee 0x2c5426385010a42 0x1de42ed845d0dfe) (w 0x265c7db8e670ada 0x273a1a1c34305fa 0x15b417e8343078e 0xd7454242fd932e)))) (q (q (q (w 0x4047928a6912fa 0x214223434384f6 0x2e4a1aec4cb0982 0x28a422584c70136) (w 0x251c4cb8fb7088e 0x176c17e8f6b08ba 0x121c1a143c78dee 0x21400a84c70c7a)) (q (w 0x2e745908947078e 0x41bc27f85330c22 0x1bdc1ae85450aae 0x265c2ed82fd1ed6) (w 0x1b3217ecfb708ba 0xd0e3298b330e42 0x2dfc144827f06ed 0x2745cb80f30eba))) (q (q (w 0x15b45ce8033028e 0x155c2ad85450686 0x117426384c109fe 0x165a079c6f705fa) (w 0xe1482186dd172e 0x405437b82fd1f6e 0xd0a13fc32708ba 0x1bdc22e8ab11c22)) (q (w 0x167c5ce42899336 0xd7622e80930066 0x1ada1e3c2870499 0xcc01e84cb0eba) (w 0xf6e70086f708ba 0x3edc1ed8f7d088d 0x268c11789e087b7 0x60c0e6817287e3))))) (q (q (q (q (w 0x20cc5038829035e 0x1cf458687d710da 0x7e41f881a30f9e 0x380408086110af2) (w 0x18c32989a3045e 0xa242ff83130996 0xf6422e86f709ce 0x1d3c560824c82e7)) (q (w 0x268c37b87cf0f0a 0x25f40b98a68839b 0xd40e6895f150a 0x194c18989a30996) (w 0x121414483db0bfe 0x1bdc17e845d09ce 0xab424a417381e6 0x1c6c80c41cd89aa))) (q (q (w 0xa1c40487651232 0x3db4503824d0e7a 0xd7481a85290fd6 0x117465b84950972) (w 0x5cc07986110dee 0x8bc4be82fd12be 0x3b547554287950a 0xd0c2b68601173a)) (q (w 0x1bdc14384811cf2 0x7360b980f3039a 0x32dc7b683c70ec9 0x9746f5803d0a52) (w 0x38445e687211352 0x3cc37b845d039a 0x5cc52e82fd12be 0x2a1c48f87a8839b)))) (q (q (q (w 0x18443ea8b9915c6 0x1fac50383d90222 0x1254542871b206a 0x73437283030d6e) (w 0x11744af897d14ba 0x5cc07986f705fa 0x1f9c3ed9034839b 0x5cc0e680c1092a)) (q (w 0x253c32940f381e6 0xd3c3bc80870296 0x149c4008b9d179a 0xbf422e80f30012) (w 0x3afc0a340f38dee 0x164c2cd87790ade 0x1bdc17e845d01e6 0x21c770801481e7))) (q (q (w 0x15b454c84490296 0x164c6158e510ef2 0x3cc37b845d1f6e 0x11242a29080828f) (w 0x3edc2b786ab1532 0x27a20b9c6f708ba 0x1aba0e6c0150a8a 0x112c260825d8eba)) (q (w 0x5cc5ce812f088e 0x193431f81cd1f6e 0x117437b80f3028e 0xa1c1ae8266850f) (w 0x117407981470c7e 0x2de426e40f38dee 0x18343bc86ab039a 0x3edc59a8b9b173a)))))) (q (q (q (q (q (w 0x117407988c10dee 0x164c2ab8342828f 0x135c26e84490982 0x230437b8fb7088e) (w 0x99e0a3845d01e6 0x7360e6854d2121 0xa1e5bc87791391 0xa1c22e81cd04cd)) (q (w 0x3ca20e6c6f701e6 0x2e743ae86b706b2 0xa1c271877b2122 0x3cc4608fb70dee) (w 0x99e0e6856d08ba 0x1e143ae83590d6d 0x7ac6ee89368513 0xab665c8f2a83d7))) (q (q (w 0x257c534893b03d6 0xa2413384c7166e 0x404507814705fa 0x15b42c98611173a) (w 0x138c848855b0a66 0x23047db8287039a 0x51e22e86f701e6 0x27540fc82ad12bd)) (q (w 0x25f44af8a691276 0x42440a3825c83d7 0x230414381cd09c6 0x1bdc22e8fb701e6) (w 0x15bc2b686aa81e7 0x73631f90f4828f 0xdea12ec43706e5 0x99e262805500a6)))) (q (q (q (w 0x1ada143c05f14b1 0x2ab2144c725048e 0x15b40b942ad966a 0x38945988abe82e7) (w 0x410c12e43138f12 0x1d943bd8ea30fda 0x1d146e7425d8d5e 0xa1c13343439c92)) (q (w 0xd0e1a1849484cf 0x10045b78fa30345 0x20ac5ea86be869f 0x249449085f50c4a) (w 0x337c54d8d77009e 0x2dbc8218a8715de 0x2bcc7db82670802 0x29a453c8579092e))) (q (q (w 0x29cc22e82890ba6 0x17642e08a5d0dca 0x1bdc5da877b01e6 0x1eac836891686b3) (w 0x28a42c6835d877e 0xd8a1e3c779162e 0x2bbc1e3814506ba 0x170452e8579092e)) (q (w 0x2c5c35b871b0ef6 0x174c2ec8a6906b2 0x2ed43bc845d01e6 0x5ac570435d8dee) (w 0xd741fa837d138a 0x170417e8fb706b2 0x1bdc35b875d01e6 0xefc737416b88ba))))) (q (q (q (q (w 0x2764503814d138e 0x2ab44be8603185e 0x2c5c5148131039a 0x92c53c8a2708ba) (w 0x37ac0b5824313aa 0x11ec2a68545028e 0x80434988d51566 0x2bcc299855b1276)) (q (w 0x29a432f8579092e 0x29cc2e08a5d0ba6 0x73607985d911f6 0xcdc3b682630e55) (w 0x9e435d826e84c7 0x7341318aef060e 0x214456c834f1c4e 0x197c34988df11aa))) (q (q (w 0x117437b82891f6e 0x297447d8a73045e 0x29a410085330b82 0x156c49d80750ba6) (w 0x17640b5824313aa 0x15e424b80f315e6 0x73631f82ac80eb 0x281a131c7571f2d)) (q (w 0x98c32a83510fae 0x2a1c0e6897d0c52 0x2bcc7db877300ea 0x174c5348579092e) (w 0x297422e86f70512 0x3cc2ec8deb0b82 0x25f431481ea80eb 0x7365348101166a)))) (q (q (q (w 0xefc1ea89c7140d 0x1a5446b8ab90f56 0x3dbc308863f12fa 0x1d4357871b039a) (w 0x37ac49d81470402 0x14cc2ad854d0a8a 0x15e424b8af305fa 0x3cc2ec85d314d2)) (q (w 0x5ac121845d0dee 0x7363008baa80eb 0x7ae3c4865f157d 0x2ae45d587870f45) (w 0x2bbc5e3826391ae 0x161c0e68653147a 0x29a42bc84970c22 0x17042ec8a5d0ba6))) (q (q (w 0x2f1c52e41cd8f42 0x174c2ec8a690b82 0x15bc131426f81e6 0x2b641a782671452) (w 0xcdc2bc826f11aa 0x170403a86af0e36 0x1bdc144816b0496 0x17645348fb708ba)) (q (w 0x362a131c0f30ba6 0x15bc514826716de 0x25f459a8f6f0abe 0x125c57982630c52) (w 0xcdc2e98a690af2 0x52c357871b039a 0x17642e08a5d00ea 0x3cc144816b0496)))))))) (q (q (q (q (q (w 0x7367db845d0dee 0x3d6c31481f903d5 0x7345038a3d12fa 0x1bdc22e86af0e36) (w 0x29a42bc849715e6 0x17642e08a5d0ba6 0xc543b241cd81e6 0xfd41be876d07f6)) (q (w 0x1d920f5c33711f6 0x98e1fd83731d46 0x3dc4be80d9037d 0x2b5c1a8809d01ba) (w 0xd0c7518655098a 0x3edc12e87651f2e 0x2bcc37b82fd08ba 0x170452e85d314d2))) (q (q (w 0x125c2bc8aef0ee6 0x27607985d91452 0x9a456b80f71f41 0x1fb43e087471692) (w 0x4c41318357013a 0xbf41338b171452 0x3cc2e985d914d2 0x92c3d0845d0512)) (q (w 0x1de43b9833711f6 0x1d40e686a903d6 0x3edc37b816b0486 0x2745b787ec813b) (w 0x1d40e686a903d6 0x1bdc14485d31f6e 0x5ac12187a108ba 0x297203ac0f30bb2)))) (q (q (q (w 0x174c53485c10cc2 0x1ec204ec0f30bb2 0x3bf206ccf6f06b6 0x417c6248405074e) (w 0x2b647d283d101de 0x1a3c46f88d51106 0x1f240fc8a870cbe 0x364308864f12fa)) (q (w 0x7143b9877913aa 0x2a1439083030d5e 0x2bcc37b845d00ea 0x29a453c8579092e) (w 0x17042ec8a5d0ba6 0x2fdc7d2407581e6 0x1a3c46f88090222 0x1f240fc8a870cbe))) (q (q (w 0xc0c327822f12fa 0x15e424b8af308ba 0x176452e85d314d2 0x184403a80f30b82) (w 0x40647b9891681b3 0x7bc55f40dd8e36 0x1f5c54387890cbe 0x1adc38d80dd140e)) (q (w 0x125c57986f708ba 0x29742e98a690af2 0x36454286110b82 0x3de03a80f30bb2) (w 0x2acc23d83330f25 0xb9c566885b049a 0xf241eb832711aa 0xc4c3478c051c4a))))) (q (q (q (q (w 0x29e451381ef1be6 0x37ac32f8789045e 0x24ea0b5c96f0a1a 0x14c40f0820101ca) (w 0xb1c7b682cd0626 0x19346f5896f02d6 0x197c158897d0c7e 0x1f5c3088a870f12)) (q (w 0x15e424b8af30dee 0x170452e85d314d2 0x176406c8a8500ea 0x11820dfc0f701e6) (w 0x2bbc1e782030cc2 0x2a1407b822f037e 0x125c579861101b2 0x29742e98a690af2))) (q (q (w 0x1d407985c10bb2 0x2ab40a5814681b3 0x3de06c845d1ede 0x32020dfc1012095) (w 0x248418bcb0746 0x3dc0a5882f02e6 0x2740df8f6f155a 0x297417e845d1f6e)) (q (w 0x2bcc10180d90b82 0xf3c2e985d914d2 0x3cc2bc8aef00ea 0x1004842409d892e) (w 0x21ec5d888cb0846 0x2d843d88a8f007a 0x2a1c3b98aad10ce 0x1c843e486af1ec6)))) (q (q (q (w 0x2bbc101809d150a 0x125c57986f708ba 0x29742e98a690af2 0x1d407985c10bb2) (w 0x3a620b9c22f01b2 0xe141358a29166e 0x197c158897d21ee 0xc9c3eb8a870f12)) (q (w 0x15e424b8af3048a 0x170452e85d314d2 0x5cc3f18a8500ea 0x3cc2ec86f701b2) (w 0x99c2998a92837f 0x35840bb41c5885a 0x2a1c0aa81ef1a7a 0x3ed20e6c401082a))) (q (w 0xa9487b8a29038a 0x73439286af0ef6 0x3dbc080824d1766 0x1f8c54281bf1532) (w 0x5cc22e86f701b2 0x29a42e08a5d00ea 0x15e424b8af30ba6 0xe2c0f30bb2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8322211925),(2,4612122914324513988633),(3,16979255381),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,1135044006570106920),(19,1207024627612819469),(20,9887797135016103903245),(21,75263749811297728177799220),(22,1040455223410811033),(24,9150454339406364483637),(27,138548733771828),(28,130880867070920388507861017),(29,116561655931021),(34,6235476935654773530676),(36,841831266642862133021270769670),(37,10551960982613844508679),(38,2576175536713696768907899732140064),(39,572025878663102529),(46,7969822193993922060423),(50,136901815214132),(51,1012719580152844817852717539348),(54,693328631907169929454030012421),(58,14295834676),(62,178283314408939000453610389508),(76,7933005276386017091719),(78,117111478812797),(85,47189744013587044282383003896950980625),(86,5152261935697389953410177455005721),(87,1148554259388358860),(94,1013422626637553797),(95,8117504253867792375965),(96,2040039),(97,515044718053547161499015979150),(98,47522051017481406482645613344060481540),(102,8781505959783715446919),(107,15384998935372755279892),(108,14832804041),(109,119860593467525),(110,586821361132215936762383867929),(111,89464532510094128935411720),(112,29319919527919614054105110),(115,8301827550826086908040),(119,65967969568596936395267506744143880217),(120,101166211055668),(121,14497259721),(122,1416267478904515311244318992743585573117435929),(123,117111814430868),(124,126035128867268016761905172),(125,38386604835034561826332697),(126,15089999660526313381934),(129,3468379716619109343251),(131,136901949571124),(133,1148554254690189364),(135,172881056634404904272801227475779668123673),(137,35893435875760034625076810092987433105),(142,4686022481711024578585),(145,20771337599837721755763337266649415684),(146,4612122919273859915805),(148,84122639949876),(150,86321663205428),(152,117107988783156),(153,7563894739682481840262),(154,3133424859191373293143475735843297000618663956),(156,84122639835188),(158,117108257234996),(159,7822090597270244720668),(161,86321931657268),(162,117107988668468),(163,117112150016204),(165,15168282825),(181,1520409199464685219726612660333764719180535107948760178713),(185,117111478812837),(188,4612172452821238980628),(191,954878033323925636),(193,37782510824075525559132180),(196,9298276011966583971869),(209,139649050722388),(210,121508518396059),(211,1148541614467260563),(214,74960521948451574077161524),(217,869298643609600052),(219,467994533489602041545992814728),(220,62870636581021727692275848),(223,117111478624421),(224,9408875425917187055816),(226,959377232622755972),(227,126039076547078578135113781),(230,614076597203564261650267840532),(241,1261055726365909000),(242,17614096561584327188257083269163991089),(263,68010268680586249578455185),(269,9335020892328060756020),(270,65289927088808932613865604),(271,1040437629144154287),(272,479170744280076426255796091080669873537065),(273,1040449724912705683),(274,124807321944214),(278,118210453332121),(281,572025878663045185),(283,1315075283132653572),(284,65289853400915678606860424),(285,95119098552372),(288,92919806599220),(289,11342749748),(291,11611185204),(293,11074052148),(294,774711505958502453),(297,89464348038143194538647559),(298,7121271970452378763414),(299,257520848090864494397089906696),(307,70125372288514445299564679),(308,1035923583082487942),(310,876630),(312,954875284611965093),(317,14362550358),(319,64382716354884282078109749),(320,1040449725517078681),(321,1035941177416278183),(323,109414159106183),(324,127556503576628),(332,240188780772654411993527296020),(334,9150287691927305855029),(335,517282369375194297971451155817807286337568),(336,12987070831176628543513),(337,307041168527758110209454997532),(339,9298118385435709562932),(341,2576175538225075449395465035399212),(345,2576121063724821755389052287680544),(346,102266259734690),(348,15385021453372368724041),(349,119687567144357779625836585),(350,12013690932),(356,105016045478050),(357,35893517124223765827742313507539124249),(361,1139508573870653492),(362,136903559987286),(369,14093884498192760496175),(372,1117003218775326857),(373,572010484359241776),(374,3568292112821534100119627774984186879459794973),(377,65289410719603500095029393),(378,76772397918730644395302936),(379,136903559970902),(382,14295834777),(385,139101711401124),(390,11363757328498919055401),(391,6235706646177697013812),(395,102266460979345),(396,16644579452),(406,136904768659609),(409,3209972179399069605907),(410,12416524340),(411,1466420),(412,842263300809064500),(413,309514329740872988338835390496),(416,7748474768760792842387),(418,136903559659584),(419,8782540869556344792471200375939080),(420,1866130252360779871084523250941964),(426,76473265994280010949894196),(431,846777896961998900),(432,828760198978109492),(433,846774597487591476),(434,846777896022474804),(435,314474552969101674194794111049),(436,3579060207452598640665),(438,16644579424),(439,29319845655362830996938769),(446,12953526324),(447,106390084249001693230407705),(448,12416393268),(449,16711622708),(452,990910679572848773),(455,9187451424093672472711),(456,106115288473652),(457,1135044010865295384),(458,435607954788799593032101026912852355842073),(459,136901614182452),(460,15938549880221713530900),(462,101709120864280),(463,101715093749800),(465,9150449853404493840437),(467,1720444882952626235),(470,126035017979635242799374362),(472,5111711971772292256281481385705525),(473,1144052860663316669),(474,46525129998359798981596954183455735833),(475,1544803399852851260),(476,4686035992508765741081),(477,1585336894333091869),(478,38386863053417298377515028),(481,14905446628856040898589),(488,11806208965891655467037),(494,4612122917624860950560),(495,869298643609600157),(496,8302025744948517314766),(497,139100906020916),(498,1139514621251829917),(499,106115557072948),(500,106115556941876),(501,240188780329932549276225929233),(503,15385147560757058314260),(505,103915459944500),(506,106115691200564),(507,139100905775156),(508,65894427121817113412665477),(521,314466089824141939459355779092),(524,614073875976916142143262752902),(525,572024229395660865),(527,38388006895679902000398401),(533,3468379739159299039239),(535,139654687866976),(538,3579082729298825060374),(541,80273342496835),(544,14648255077280830267396),(546,887298196832829572),(547,896305396087570564),(548,950348591616016516),(549,124804368744580),(553,3568500369119495732698076815473187578810990617),(554,8052809881137044388154088483864581),(555,1459212463857246212),(556,9408956488511255027847),(560,309514329740872973494287368224),(565,954875284611965060),(570,4482939943200919493154118489407621),(572,262474421489161483201370275844),(574,8376949633909195151592244694401028),(580,136903425425432),(582,8191327264457945718919),(584,1044962122311327879),(585,1035941177416278150),(588,4381532849361518494536726897410193),(589,7121222419309793493125),(593,11843381705806361255968),(594,37783433354953239219109968),(595,995412629462950021),(600,812120101421570639296444309529),(601,4095636594410694066220),(602,1000352270494106844472881258528),(603,76775276061225488577929269),(606,12987079838376689066064),(607,37782068079683264107937804),(612,972891882211819656),(615,240188780329932554224498057238),(617,15053020595190753755202),(619,923326993851793540),(620,972894631258988692),(621,5111783781967674704429161278636185),(622,932334193106534532),(624,1062237182425375939430101565465),(625,986377388634980484),(626,65289853441461269392728214),(627,123709488275657),(630,2515281262251981731508037960089628),(635,703177750449056501326776868884),(637,4686035992509906731073),(638,959372834441994292),(641,1139537714150539464),(642,76775349870719781284741294),(643,9298280511169976664088),(644,1585336894333091865),(645,71334740861516989435453585),(647,104463873523764),(650,124830151204883445431672919),(651,886471457437845056170932953120),(653,15503909071),(655,124825649582289029129879566),(659,702645114753835061),(661,126457260597391),(672,262472305868950137102397882384),(673,8560302678328783478946),(677,70125999554385140944257157),(679,12986944728737727979552),(692,314474552489441271389002047513),(698,864792293592432692),(701,53332153114649),(702,1531277205459083284),(704,841892317138421679822616076308),(708,841892317138354110433968857093),(709,7637744768020833730696),(712,10330613570575056158737),(721,1540300897656692758),(722,4612100396326712680468),(724,10330415389651463372805),(726,7342241041083630362646),(728,31133418937806000879116320),(729,122608969900183),(730,9187478468785342161058),(746,1121517267924459716),(751,10367633169960086642720),(754,4612122919274396909628),(761,1711436584253612092),(764,1531276106215890964),(766,129661795582611912733114394),(770,76775054659769705311027350),(771,534855084593248318369779728436),(773,38386863053417298377703444),(774,986407079945412756),(775,5172559208745083154613084496306308),(781,1121476580557750368),(790,954848893044170887),(794,428359293447726618612752400430),(796,6936736970222039244852),(797,1117016417478754461),(800,1139540462795194525),(804,4686035995257544867872),(808,1139523419156750481),(821,138555176222816),(834,13208337187766832341039),(843,1540282755446259737),(844,2398355975300804935697),(845,10330469431197724491796),(847,68725181423645),(850,62569032400989367489888392),(863,6937277362911205783909408464011289),(864,13208422760010325221414),(865,114860939934234693262360653),(866,517285692445210994337682371364177278681104),(867,1393940871747516479141375800033539079272562696),(868,1878122549037973564),(869,972895731307413637),(875,1022608294704956338390071697430),(878,8560194574893215719557),(881,305331442622103786821238652270900169754440400944300036),(882,127007888842916),(884,4612122919274396745760),(886,6936696433976968110220),(887,1441187619047645213),(888,8117540287062052216884),(889,4612122915424361234461),(893,139101174472756),(897,1711436586065436741),(900,29319919527907518755242016),(904,10330559516384881221654),(905,180758892994059742028555821076),(906,115758705980227952252215369),(907,2535558721303479567159450793091080),(908,9298118361792853803060),(916,76471494859125663271723153),(917,7121244947754700259380),(918,972894631259168916),(925,1648378493358686254),(928,7896071240446439505981),(933,77077839584549018143350918),(934,139104865665236),(936,1139528367697559616),(937,15975317252734615683097),(940,38387453493361539474243616),(945,572025878662881333),(947,172884213733421723996520405304915589038133),(952,1040451374985887949),(960,16711852185),(961,534854479835226631924347887669),(966,1711436585125765173),(972,490931946432856068),(973,1148555905367113890),(974,1032474032692810695355735900166),(975,1144052860663316666),(982,12986944727637813633041),(991,138555311210687),(993,3579082729299630366742),(997,1387141674538803220),(1001,314466089824205014045945143321),(1006,1139537705760907317),(1015,3468379745757778149401),(1016,1139537709519003701),(1017,14499438108649850052614),(1018,31133418937806000879116353),(1019,11363433067675876794373),(1020,314466089897960461844319952928),(1021,1751958533056086060),(1022,1823994134176776196),(1023,1842008532686258180),(1025,137454121820307),(1026,314466089897955954946157699104),(1027,53199193175658590463164552),(1028,3547445),(1029,1769972931565568044),(1030,9298113844446847803421),(1031,990910129816895621),(1033,3318029),(1035,3481873),(1036,3547409),(1037,65803925514002631188525785215066701853),(1038,12987079838376621506589),(1039,19647332235236435579551764),(1042,15790975927630359339028),(1044,3514649),(1045,3547417),(1046,136349642924065),(1047,127008761307337),(1048,3350811),(1050,572025878662783005),(1051,3547421),(1052,3383583),(1053,3547423),(1054,3252517),(1056,3252519),(1057,56826376431345253139759244),(1058,864775251162202164),(1061,122060220833945),(1062,3481897),(1064,3547433),(1066,14352044320389790793794),(1068,8117540287063797211188),(1069,1819512527466643500),(1070,1842030525603495980),(1073,7748727289405614060789395989651518),(1074,1144051208039677976),(1076,14227914836),(1077,12986944727637142274071),(1080,14942340130748496445506),(1081,15385147559110341468186),(1082,9408812373322977894601),(1083,7969862722541807911060),(1089,3547457),(1091,3449113),(1092,3318097),(1094,11363577191111498047513),(1096,70125556787483129102409863),(1097,19647332230744382502076436),(1098,3481929),(1099,3514697),(1101,3318109),(1102,80273342496875),(1103,11806353092076122742801),(1104,103366442385460),(1105,900800198816596040),(1106,954843394345042004),(1107,864771401797632064),(1109,136901815468084),(1110,1134987379439861884),(1113,309516142871316460355549659165),(1114,4686035995259021303868),(1115,1787965337157812228),(1117,851275997957562420),(1119,10268745780),(1121,38388006841633956350369812),(1123,1143994578694602878),(1124,963850593599782998),(1126,1711473419906539573),(1127,1035908187637710950),(1129,684627416702812184),(1133,11363464594523139940357),(1134,1008886589873487968),(1136,14056914437307206746182),(1137,1932159145617375264),(1138,3449191),(1139,871611341004838065631303827472),(1142,4021867631414518071340),(1143,136903425425472),(1144,2535563673064374704558034179661849),(1148,66498963746517840032841861),(1149,1892404),(1151,1121514519010656351),(1152,657604719426961424),(1153,1860053722890649650),(1154,8523265057948509159574),(1155,864775251229179968),(1156,9335065929974743187604),(1157,136900204724276),(1158,1040455222470844551),(1160,1121523864994226360),(1161,8523368657784918974599),(1165,1013427027301343385),(1166,51177427936563469212387987540404125700),(1171,136902620020800),(1173,435582200996410978102041023924234304749593),(1174,51177427936563469212387987541813526534),(1175,117108995465268),(1178,2629913),(1180,200118431686700),(1184,140200685781044),(1185,7969862725840342794376),(1186,1335320),(1190,548888),(1198,14093884496543895789647),(1202,136901949448244),(1203,968391031027605556),(1204,1139514621251829812),(1205,138552828133500),(1207,136354073264332),(1213,8560226109437932273797),(1217,1121518367436087446),(1218,12986944724889437282336),(1219,186922681524277),(1220,12544348973407935283220),(1221,689132665597231156),(1223,120960709206217),(1224,123708548259973),(1225,887298197302730884),(1226,136349710737540),(1228,119861063303365),(1230,8052809881137044388154088483897365),(1231,15053034108739421585474),(1232,4686036004055584063548),(1237,175926222905361),(1238,12986944728737795022865),(1240,9408668237791386419350),(1241,1013428127148482695),(1243,9371810781738044653620),(1244,983009018693486852242999001106),(1245,572017632325673008),(1247,38386973855492675073212436),(1248,9150431838455087546420),(1249,9408668234492180348980),(1250,106115623993396),(1251,106115489759284),(1253,959348643239198748),(1256,828760198508224564),(1257,2150098845719447346883892655210500),(1259,7859141735599247138868),(1261,309514329408655926586499080214),(1262,38388006895679902000087060),(1263,38386973855493774584840214),(1265,2576140873485459673672115334627372),(1266,1148538315999994006),(1267,11400650854581838192669),(1269,38388006945207401125904416),(1270,1000352269719158943043914375200),(1271,8523368657784785150085),(1272,104465953792135),(1275,119998505593084561550655492),(1282,871608923411475771952847912968),(1289,1585320400450560032),(1293,47522051017484428944849675546773340177),(1295,314474552489432276285918773270),(1296,124826276812127629019258942),(1297,19647258416744840498020384),(1298,614083548268930287712825688198),(1300,136349240836228),(1302,6493974569610130817105),(1304,56497869158019043824780075127055523860),(1310,117110941655092),(1318,12130544221903226470881691335905116169),(1325,1013428677709635731),(1331,46525129998359798723265975957856714777),(1336,381137354596054816905554896647528785379353),(1341,68010268698602296885616785),(1343,2576128490155799620174094440808492),(1345,15089828501747556081668),(1349,12618036868861838114889),(1350,12618036870511105556559),(1351,626473226892776360596723966005),(1352,138546787024920),(1353,436896997979660308),(1354,954848891298914397),(1355,1873550777474801729),(1356,8560239617486022017077),(1357,1720444885033271358),(1358,1540282755446382614),(1360,114860497212369227316109380),(1361,1720444882952806462),(1362,28412966809682178847457300),(1363,28412966809682178847457288),(1364,12986944728738600427593),(1365,1540284404713701398),(1366,1022438075987951764),(1369,3383639),(1370,2810185),(1371,255044061059611549399232200712),(1372,3416445),(1373,314474552489441279634735104029),(1374,37783433305410893599178784),(1375,37783433354953239219109920),(1377,136904298799288),(1378,1071984270166614182),(1379,4686036004053637832729),(1380,66498963579883003948712076),(1381,2576175537922622588514282166984740),(1382,4095636594410358423596),(1383,1540282755446104086),(1384,12618144960200697258009),(1385,1130524467246309524),(1386,9335025395928023670917),(1388,3383679),(1389,62871005538427247334113413),(1390,4686035995259021279292),(1391,1013428127551529110),(1392,101166076821556),(1394,11363568183911840456729),(1395,1540284404713701401),(1396,38387453493361539474415648),(1397,58337681405931764137042065),(1398,7969952819276588228761),(1399,977386677893398592),(1400,119307279958088),(1401,119302649348120),(1402,413503408993093168356997537857),(1403,7933059331129169125523),(1404,990910129816936500),(1405,990910129816969349),(1406,38386973864499874327928857),(1407,563000535318749216),(1409,274854729019115366590001463342),(1410,3137889),(1411,1724931989905735712),(1412,314465182133603519358027694100),(1413,65288783381669163299807284),(1415,3416405),(1416,29319919527918515348176916),(1417,16980574304),(1420,29319919527919614859722784),(1421,3137845),(1422,3514721),(1423,2892097),(1425,1071983719337238694),(1427,569512871704852527901645709457),(1428,14021056788617746849869),(1429,3449173),(1430,1866192158128120523177374324523020),(1431,115465033918161135642271766),(1434,117108525670452),(1436,17613609744133712665672854680073576454),(1437,96217536315444),(1439,1139537713949221070),(1440,139098758258740),(1441,1116976830227316788),(1442,3514653),(1443,262470492037476332793191841836),(1444,9408965499556988289186),(1446,1585320400987488321),(1447,8486484173537817460935),(1448,7933005284632488460420),(1449,55617007907890002828402740),(1450,101167016362047),(1451,91269733990452),(1453,9335025395928627650708),(1454,1878069769794920477),(1455,105015374389413),(1456,3416373),(1457,18135842874288826065534996),(1458,1144015470489403444),(1459,8264825944947502260245),(1460,119307279974472),(1461,3468379734762661847065),(1462,5608481308422950846488),(1463,140200551743650),(1464,12617850932),(1465,1724914395571945504),(1466,27808430103891370167140360),(1467,3514709),(1469,3383655),(1470,1720444883154198590),(1472,15384967400829514850324),(1473,1144045712428294318),(1474,1062973771168653364),(1475,703187724824897537175839735820),(1476,12349366422),(1477,262466865186185465618499870747),(1478,4361203381411245748106015319760948),(1479,1715904446934171668),(1480,109413756452999),(1482,14020097521897922011165),(1483,5756068781163868618805),(1484,15385147558008749203476),(1485,7969952819276588228756),(1487,1121523864993734708),(1488,7859218300090709098629),(1489,127558517137613),(1490,7859159753297231028276),(1492,2150158270771006149771421596925961),(1495,38388006873149807692054560),(1497,127007888842925),(1498,1044959372659728548),(1499,92919001309236),(1500,13023838211936069525533),(1501,9297843628468399939605),(1502,8117526774611486359576),(1503,8560262140434176311432),(1504,8560262144832491298952),(1505,123314344747336099095494722),(1506,959367887646138420),(1508,136904768684084),(1511,572010483352567861),(1512,13023964316573926596628),(1513,29319919505397767626555414),(1514,3449175),(1515,3137879),(1516,1441221704109391897),(1517,950360687451996212),(1518,3449161),(1519,257520848090832965900827885576),(1521,257520848090832965900962103304),(1522,869295895099056180),(1523,136899399237656),(1524,11363464594522804396052),(1525,17114792060),(1526,1139537163924963430),(1527,3449129),(1528,1040455223679312073),(1529,12618144956902162448454),(1530,84633957858827069777190932),(1532,12618144956902162473030),(1533,968382232652865668),(1534,1711498158918287420),(1535,2398355975300804952081),(1536,96718677692073663508422681),(1537,13825794191),(1538,38387896215219308503482400),(1539,572024229395562561),(1540,136353871487108),(1541,3514711),(1542,1148538315932745878),(1543,32039854985043498058162180),(1544,1315111018065862660),(1548,1711437685778513980),(1549,37782916796576829731733536),(1550,29319919527907518889558048),(1551,614084758375580238029186572422),(1552,37783433354950489835978772),(1553,9187307307807158878372),(1554,19647332235247982129446932),(1555,37783433305411993916112928),(1556,1148536116775346377),(1558,37783433354935644885319712),(1560,12987070831176427577376),(1561,436896997308571656),(1562,628948498966022859168418275348),(1564,38386973855493776128262164),(1565,7748194943147648823083879971110956),(1566,8032705744873831707122461506551840),(1567,32154218092820564943392167222132992806042644660230),(1569,574472488588319747308102787092),(1571,38386973855493776128655380),(1572,1783483730447679532),(1575,986374640124461203),(1576,314470321470415540720478142508),(1577,1116971875176751113),(1580,10330613552982870114321),(1581,1873533183275270176),(1583,257515709381291294091886379016),(1584,1010196854899879905402200621122),(1585,4612100396326712680473),(1586,124825428261900238379884582),(1588,16644841536),(1590,32947139699609123953328172),(1594,139654687866944),(1595,12986944723789791436832),(1596,1711498158918287452),(1597,1531305793096949828),(1599,1116985627528806532),(1601,9372062950878026932277),(1603,7969961819876021706900),(1606,115464222261428487545389103),(1607,99135717629532080812924953),(1608,14610298737421724516418),(1610,1261055728781828116),(1611,1711436584052219964),(1612,15385147558010427047996),(1613,16711139452),(1614,139103792021668),(1615,18135842811238431282331656),(1617,15384967400829044949012),(1620,8052809885368284702762095066890244),(1621,3800466176181677531144),(1622,11363577184513824161817),(1623,10330469437794794242065),(1624,8117414155484079988869),(1629,29319845686869884097691656),(1632,4665489063924366819391797042790548),(1633,864776896871931929),(1634,1720444882952634419),(1635,10330361346456203501573),(1636,12544222866021097775177),(1639,309514328670786163637647212552),(1641,69520245219349387025907865),(1643,8215069157966257656968425051930630),(1644,97020982960991158001016894),(1645,65289410679057909577621637),(1646,38387896201692564689485856),(1647,139652338819167),(1648,1121523864859910328),(1649,1585320401323122720),(1650,136903425769556),(1651,1044959372659425413),(1652,8597155632980245651604),(1653,96725429056282854917668884),(1654,7969822190145161576581),(1658,1148524020201046182),(1659,1013431976379195542),(1662,68010010282024888819695752),(1665,118207835963539),(1667,386578382959305069783817540949021120692241),(1668,15503908999),(1670,1135012671898640540),(1673,38387453479834795660148768),(1676,4686035992510108016669),(1677,38388006850631809420886048),(1679,16979787800),(1680,4686035992509906690070),(1682,16710893632),(1683,38388006895683750760792096),(1684,7933059319581075726472),(1685,479138343962291102634094280808997119688736),(1686,262463238002884740209226858500),(1687,15503843526),(1688,16644841598),(1690,1720444885033402430),(1691,1720444885033214017),(1692,9298059818841827450941),(1693,4686035992508765700128),(1694,1720444885033214014),(1695,1121523864994128056),(1696,4685909893919564873760),(1697,19647332235236435579535368),(1699,1585320401255964704),(1700,1261054627055607827),(1701,114859759342613973703311405),(1702,314466089898014508338383159316),(1705,12987651859851130929184),(1706,62871559003799854209179781),(1709,210015244501051),(1710,119996218156275477900427289),(1711,10330505466592283009046),(1712,3137817),(1713,14130629332913497522198),(1714,12987070831176964505632),(1716,11806479192864682352657),(1717,990910129817329812),(1718,1711436584052031547),(1719,1720444884831576111),(1720,15385147574503101579341),(1721,1720444882952527919),(1722,299484210213223333887750577621363996172296),(1724,262470492148165809933201719312),(1725,1040453574143418569),(1727,999917329072070806),(1728,1135025313731870844),(1729,3800466176181677662233),(1731,1711436584052072507),(1735,7969961819876021706887),(1736,51178016225478991900676069276831260692),(1738,168797668231353639991157475904853425307652),(1739,210015244607582),(1742,626467786099326739774585774268),(1743,990910129817288852),(1744,99135754491495030974652441),(1745,68009936535594184767242373),(1746,1139529467276009619),(1747,11806488233050628382752),(1748,108312969494662),(1750,1441220604597854240),(1751,1040449725718405270),(1753,115465402853036562720612384),(1755,14094442976985704554590),(1757,14905541226988472623148),(1758,623989487689483388551901184148),(1759,8043748802220925706402),(1762,1589788262325731336),(1764,14905446628855839596585),(1765,127558852821167),(1766,1711471770773463132),(1767,1148548762098712766),(1768,9150584978438899777668),(1770,972895731106521223),(1771,1724914395572043808),(1772,999917329072046230),(1773,257520848017045989606123896840),(1774,85771571437601),(1775,4686035992510108016665),(1778,76473265944715673285705885),(1781,136354073288905),(1782,1144052852139499615),(1785,38388006895682650913603616),(1786,4686035998008135876640),(1787,122408425186410819356295234),(1788,14020088513049064382509),(1789,1121517267924459668),(1790,1860056473481756734),(1793,15532302638996890222600),(1794,12987070831177568526368),(1796,12987070831176427241489),(1797,12987070831177568362525),(1798,106115355779234),(1799,14942245541958624911366),(1801,29319919473846178935898120),(1804,954847243776589908),(1805,232759023736076107084845989908),(1806,29319919527918515347783700),(1807,3579060206902842753046),(1808,4686022485558174384160),(1810,38387896273767753061204000),(1811,1720444885033402462),(1812,66498484090639526938181777),(1813,1013430327178879126),(1814,4686035992508765798425),(1815,1720444884026662977),(1820,1121514519010779269),(1823,1148538315999994054),(1824,14020088513050138124341),(1825,12986944728737324933137),(1826,106389051217826614702506001),(1827,188022595969049),(1830,8154032906457613582396),(1831,75264118773201901591314632),(1832,990910679572783251),(1834,1117002668414541833),(1835,29319919527919614859411478),(1836,999917878962176153),(1837,38388006895683748747452445),(1839,1585320401457225760),(1841,262463238002884740209696759812),(1842,7969961822626411495577),(1844,8486470664937689784454),(1845,569517707998579934010404946054),(1846,7969822190145161560199),(1847,309514329740872988338164072470),(1849,1720444885033271343),(1850,6493974569610265034833),(1851,1144051203006070808),(1857,972895731307823254),(1862,12618036868861838041110),(1865,1441221704109490201),(1866,119311306506264),(1869,136903627710648),(1872,10367642179909597126688),(1874,972895731307823239),(1875,4612122917624860639254),(1876,114859759342597481028755488),(1878,990910679573217413),(1879,2535563671855448907461402672087084),(1883,12544222866020157857817),(1885,8117540287063193264261),(1886,38388006841624610300231709),(1888,11363577191111095369757),(1891,9335178530960543547549),(1892,972895731106570390),(1893,1121515609998917656),(1894,1787965337627713540),(1896,1441187619047546897),(1900,972895731106242695),(1901,574474001627545014367587459225),(1902,9335025395928627650713),(1903,1139528917520195737),(1905,136903425753172),(1906,1116979029519540358),(1911,8781695141205238923414),(1912,136903694680233),(1913,2515281262251981731506388558430236),(1914,38387453493361538668937248),(1915,9187469458837173674137),(1916,7563957791726800871560),(1918,11806353092076257116189),(1920,37782510954693660795731988),(1921,97867676172351),(1924,101166211055763),(1928,1540300898059345987),(1932,7969961814927749488775),(1933,139653010940109),(1936,16711950489),(1937,16711868569),(1938,16711753881),(1940,7342632901535245418628),(1948,4686035992510108057665),(1949,1148545463832068262),(1950,38388006945224996063715360),(1952,6004321182859828933574743132520453),(1953,66498779238544706290983045),(1954,38388006954232195318456352),(1956,15385147560759206117436),(1957,981897982155882520),(1959,14020088513049064284205),(1960,1585320401457192977),(1963,12654934852911363571780),(1964,129757942677573),(1965,16644579454),(1966,16980574272),(1967,14093884498193632993367),(1974,1071984268623061157),(1975,990909030104375444),(1979,16980574334),(1980,1008926177124515936),(1982,122060287959187),(1985,2150173130585465956269840052797468),(1986,16980279380),(1987,1062977068563013765),(1992,119687567288493311217205314),(1993,1648378493358686257),(1995,9408965508355497230498),(1996,16980115520),(1997,12987070831177568526401),(1998,572010483352510493),(1999,9371905340287721914396),(2002,2072640),(2003,968375086901149849),(2004,954875284611965065),(2005,7969822190145161552008),(2008,435579043897361968613270922097335309008913),(2010,8486358059002610696360),(2011,14295834787),(2012,65289853400915678338285701),(2013,11363505130768278126597),(2018,7969961814928219381896),(2020,11806353092076257017881),(2022,4612122914324849532953),(2023,10330568534581466963993),(2024,9372062935482716618805),(2025,4685864846377076596744),(2026,15089914069593136472110),(2027,17614238568164229386743457245607403566),(2028,1148544912062988454),(2029,1387199398966370354),(2032,1148524019798188182),(2035,869295895099048086),(2041,119688268305299409180672066),(2042,1783483730917580844),(2043,16979918888),(2045,1540278906820042759),(2046,12752191651),(2047,15089733919010300411908),(2050,15839584452),(2052,1148544913740734662),(2054,1035947774888738918),(2060,14020088505352482988085),(2061,15385147558008749203492),(2062,14905446628856040955950),(2065,139103791775908),(2070,240188780329932567419241570324),(2073,136901614051380),(2075,138001461330070),(2080,549711271869839665271319838870),(2081,106115691282594),(2082,9371648620262064889941),(2085,28412966764657727915630612),(2088,15089819494548301324294),(2091,4686035992508765642769),(2092,2150158270771006118245676664365097),(2093,1002763471934451529142858489922),(2094,12986944719391476154397),(2095,11806488200064071442464),(2097,515044718533180521813973803150),(2098,864776896872185889),(2099,5172482445883181336213251081650312),(2106,10330415394599735599109),(2107,75263454253501204348280885),(2109,115465919361883271307444302),(2110,1720444884026638383),(2111,15089733919008555704326),(2116,15237582618667453587521),(2118,257520848090801439051752808456),(2119,2150098845719558013830939430526982),(2121,119860794826885),(2124,32038674262801896899411984),(2127,139654620258367),(2128,76774611528019490816663605),(2129,1715941281379090457),(2131,11806208974137992618001),(2134,12618144960200965808201),(2135,255041944922882352690147565590),(2136,138555176239228),(2139,16980435108),(2141,2211045119104011747347490360803356),(2144,1035942826683719814),(2145,1585320401323032655),(2146,1148541614467752086),(2151,563003285574426649),(2153,9372081020809457844379),(2156,8707908152267560771760),(2157,1441187618913329169),(2158,1148538315932352583),(2161,69823546729544850930417811),(2163,14647043593583743614985),(2166,12987079838376689000521),(2169,118209849376915),(2171,990909029500035219),(2174,2150175607069564678944540112306220),(2175,7674714813513627435144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614020 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149c5cb826906f5 0x1abc3bd81cd038a 0xa945d987250202 0x2bcc54c824d1ede) (w 0x174c5348579092e 0x1f8c54285c114ba 0x117437b80d902e6 0x17640df807505fa)) (q (w 0xccc65441c581e6 0x23140f78c911056 0x5ac5f986150c4a 0x131423687d7150e) (w 0x15b40a5850d0a8a 0x3dbc55680f70abe 0x7401e8249006a 0x2a140df89d5038a))) (q (q (w 0x117411781730fc6 0x15e424b8af30dee 0x174c5348a79144e 0x3cc2e085d914ba) (w 0x384a01ac0d900ea 0x99c299855b18a6 0x125c0f78af2807b 0x174c2ec8a690af2)) (q (w 0x37cc7ad40f781e6 0x52e4be862907b2 0x52c52e416b825e 0x197c821803c8297) (w 0x50451487d7150e 0x40452e816b0296 0x2bcc7db80f713aa 0x174c5348579092e)))) (q (q (q (w 0x1dec1818a850b82 0x2ed455686b70e4a 0x36422e86f7006a 0xf607985d900ea) (w 0x22f4546806709a5 0x5e430a8625026a 0x80c06e83cf01f2 0x2bcc4ea803d15de)) (q (w 0x29e45138579092e 0x170452e85d314d2 0x2a143728a7300ea 0x1c6c07985d90606) (w 0x2ed455681010d6e 0x36422e86f7006a 0xc0c04e8a84807b 0x117401a80f30bb2))) (q (q (w 0x1b7487b8c7e80cf 0x410c1c2827f06e6 0x1d407985d91f6e 0x3645da8aad0ef6) (w 0x117401a86b70e4a 0x19c01e83270dee 0xf672386be806b 0x2b64559865f165d)) (q (w 0x19b43398f8280cf 0x276123836280eb 0x5ea06cc53d1359 0x199c6ad40dd9d9a) (w 0x3de33e899881e7 0x375a0a5c7e71399 0x52a0b5cd370816 0x864ea8ff70042))))) (q (q (q (q (w 0x16020a5c5cb1cb1 0x1abc358844d045e 0x14e425441738232 0xb6c3604179889e) (w 0x346400141bf9ade 0x15cc0b385bc838b 0x7ae41584e0839b 0x9262c284eb1461)) (q (w 0x97628883cf053d 0x3b02131cc7b06c5 0x160c3b7876913ce 0x2972133c82516ee) (w 0x82137ca3f1d1a 0x304806427f8736 0x19d44b7429f92de 0x30c06782b4855b))) (q (q (w 0x264c42240c389aa 0x24bc09e83890b36 0x41d43fe84b48563 0xb362e38a7a858f) (w 0x43f216dcb710041 0x22d2181cd2b1426 0x20344bf43138c22 0x1d2c3694315952a)) (q (w 0x2ae455043438da2 0xf3c3b3434f961e 0x1bc64f43518ac2 0x90c010406f822a) (w 0xd5e5748e1c8487 0x772133c11f04cd 0x1eea064c6730192 0x424c26143599ac6)))) (q (q (q (w 0xd7614a802086b7 0xd821c4c77d06bd 0x27121cdc129057a 0x9ec116816507ea) (w 0xf1e585893a845b 0x57e0af81631451 0x64402b83890b71 0x20ec062438982c6)) (q (w 0xf6e17e8a3e818b 0x293a1f8cef10041 0x177401543fb806a 0x2372015c611152a) (w 0x41c4b2815d117e 0xf9c4d2904314d2 0x2a540d643ff938e 0xfa437d803707fe))) (q (q (w 0x293a0d6c7e9138e 0x53455543ff8912 0x25f2206c22d1282 0x2a1a015c6290056) (w 0xdc3c484118216 0x68a216c9c70df6 0x2acc58e840d0776 0x10b43d3890f122e)) (q (w 0x24bc2bc83bf12fa 0x1bec01b81ad0056 0x11cc1c889c707d2 0xf6c0d6402b845a) (w 0xac53943bb8fd2 0x13f40d9821f0fd2 0xcdc1c889c7035a 0x1fac3f48a690776)))))) (q (q (q (q (q (w 0x2a1c0f489dc8057 0x25f45a18941006e 0x16744ca8a690e9a 0x50c09c8101045a) (w 0x1fac3f4802b027a 0x6b62008d268057 0x342041c0830041 0xc7c24d80e90a4a)) (q (w 0x7a60448211054a 0x82108cd8f1cd1 0x3b644a1422d8dfa 0x5b44a2821d02c6) (w 0xa4401041639a52 0x5941c089c2843b 0x1014180885c8523 0x417c7ea84230852))) (q (q (w 0x72c6fe88b0863f 0x199c780857d1872 0x26477243918c42 0x160a04cc7e90412) (w 0x2940ce8aa3181e 0x341c5c381af081e 0x14dc41b8ad91656 0x246448789150a76)) (q (w 0x25f45ca83d91576 0xbcc49d81f30132 0xe4452e8b6902ca 0x18840188387147e) (w 0x1fa453c816d129a 0x26601581010cce 0x80c21489351abd 0xdcc12c88ba8723)))) (q (q (q (w 0xeee19a83371ffa 0xfcc05a86ed1085 0x1f444af43db8552 0x33f21f4c1f512ae) (w 0x25dc022897502ca 0x79c1c0897312f2 0xa544eb8b530db2 0xcdc152831b0476)) (q (w 0x11604a838103c2 0xc3c120890b12f9 0xca460180e6852b 0x39e04a88dd09ba) (w 0x79c07381390529 0x2dbc4e1837302ba 0x7d44a28337008a 0x1161f48bb70702))) (q (q (w 0x419c1b883bb12f9 0x23c31c818b1216 0x78419b81390482 0x7c448040e78702) (w 0x57409488448483 0x2edc20e80e70482 0xfa44a2804503ce 0x39e1e38a28808b)) (q (w 0x6c4c9891b1c31 0x39a120c15d02c2 0x5740b083810fa2 0x6042f1810a852b) (w 0xfa40f081f1052a 0xdcc4038fb48303 0xf6c0448b6f19a6 0x24dc46e81430162))))) (q (q (q (q (w 0x5840ae818112ee 0x7c41c08945066e 0x7d41f4804503ce 0x178c4be418183c2) (w 0x1740c5814312ee 0x2cec5ab826900aa 0xe0402281e70302 0x7b40f081f507d2)) (q (w 0x7d40f68956808b 0x4a40f3801a8303 0x23ec02242958272 0x178c0f3897c808b) (w 0x6c0448928861f 0x6540ae81e703e2 0x6e0f0818f1cda 0xa54316805d06ed))) (q (q (w 0xcdc187801b027a 0x230a00dc38103c2 0xe044db405d8ac2 0x6c022841d0286) (w 0x138c3f3896e832b 0x251445f84d709ba 0xa560ae816102da 0x1f9c0f081f101cd)) (q (w 0x6540b0815d030a 0xa540c540e78702 0x6c0a181e101ce 0x7d446e401b8702) (w 0x6c0b0815d117e 0x25dc0a18b6481cf 0x6c07381e703ea 0x60400dc0450702)))) (q (q (q (w 0x1143f3882c808b 0x7dc4af401b8036 0x1bd4514404592fa 0x6163f48a2881cf) (w 0x65622287e71369 0x308a14ac5f30dd1 0xd82187c38d0ebe 0x310c08081190706)) (q (w 0x1e24222822b128a 0x65446e88a50c42 0x112c6d48c9d115a 0x1114114830e8457) (w 0x36a422586f50d62 0xc3e3e789bc8453 0x22743f4898d01ea 0x25140ca88dd0876))) (q (q (w 0x327445680c1119e 0x15e46d4844b0dea 0x842228fb71146 0xe0c15340f58452) (w 0x36a464e87e901ea 0x3d622286f50896 0x1bd407a822b061d 0x8207aca29088a)) (q (w 0x272c09f41958e0a 0x8a620f8002827f 0xa115c0c11c9d 0x5041fc430f93ba) (w 0xeee26a877086e3 0xa1e3ce050005 0xcdc39543db9e02 0x9565c4825487d3))))))) (q (q (q (q (q (q (w 0x2b6a1fcc8350005 0x1c2c476440d801a 0x7a600481e8883f 0x2e32216c8b30005) (w 0x1c34581443181ea 0x11163858c6c886f 0x11d2228c5cf0931 0x197412b445d8162)) (q (w 0x6fe17081be84af 0xac207cc3cf01f1 0x2c47c42b18056 0x13602680028017) (w 0x44a233c7891919 0x45c2c44113840e 0x99e1ec826688eb 0x821d0c3a10041))) (q (q (w 0xc74010431b8636 0x8f611e8020863b 0x8211dc23b0041 0xc9c0104325864a) (w 0x11ee3838020864f 0x82240c6f90041 0xe34010448b8dce 0xe161c28020871b)) (q (w 0x82194c3290041 0x25401043118622 0x26e04d8020812b 0x82047c08f0041) (w 0x21c010408b8116 0xe2e1c58020810f 0x8219ac3350041 0x9640104285850a)))) (q (q (q (w 0x96e12d802084b3 0x82130c2610041 0x914010423f847e 0x24e0498020848b) (w 0x8213ec27d0041 0xe5c010425f84be 0xa361468020872f 0x82145c28b0041)) (q (w 0xa3c01042938526 0x9a613582688043 0x27a126c26b0499 0x9ac050409f84d6) (w 0x9ae13583a28143 0x4d2077c20301dd 0x39c3574135879e 0x22b407a844b0e42))) (q (q (w 0xe8e30a8ce2851f 0x90c35944959922 0x17343ae84c08933 0x12863e78a288937) (w 0xa3c218804f118e 0x12a63f38a288863 0x229a218c43111ba 0x9320c2c431030a)) (q (w 0xb3e35786b3059e 0x39c07a844b030a 0x10c613086d2830b 0x2292257c3270525) (w 0x16f4115814d13b6 0x13742248447051e 0x8ac250867e8457 0x7bc51486b3045e))))) (q (q (q (q (w 0x125c26e84e311a6 0x3d407384990d06 0xe843c2422b8896 0x61411543a18ba2) (w 0x137427187e71ef2 0x1abc24d88a309ae 0x111c0738a290896 0xb3c1d0418581ea)) (q (w 0x112c5148185173e 0x1aca073c0e701ea 0x439c36341858902 0x1ccc2cc8c910202) (w 0x37cc56586110c4a 0xf7412183cf0666 0x80c67088a308e6 0x237445388c70457))) (q (q (w 0x23243f387e90f9e 0x227421d827d1222 0x112411780f5051e 0x135c26e84e3053e) (w 0x9f6514822d044e 0x229c463822b1191 0x1f3c48888cf1e96 0x30411684db0fd2)) (q (w 0x1e8407a889d0876 0x135c224822f051e 0x237411384dd09c6 0xcdc1c08ba48457) (w 0x1f3c02788c6853f 0x229431087e9114e 0x3d422484d709b6 0x5b44a284e30f42)))) (q (q (q (w 0xa3c51487e711ba 0xb3e37a82ce8667 0x10ee22580f51452 0x39c113c2270d65) (w 0x10ec22580f50902 0x111e1c689108877 0x3d41674499845a 0x8ac0c2449b8896)) (q (w 0x12a422580f50936 0x112c07a82cf071a 0x3f3430d41859452 0x229414787e9114e) (w 0x28a419988d3030a 0x4041df835e830b 0x1f3c463830f1be6 0x18840c283370706))) (q (q (w 0x1fa44538203051e 0xccc46987e711ba 0x22ac134827c8457 0x1e7c1d98373055e) (w 0x1124271877f0f7e 0xe0c3f487cf054e 0x112c11588a5066e 0xccc469828f0f42)) (q (w 0x8ae0c28a290182 0x3d407386f5044d 0x8ac4648a290896 0x3d601a8a4081cf) (w 0x3e9a113c385095d 0x97c073422b8716 0x8941bc880304fb 0x12043b2428f871a)))))) (q (q (q (q (q (w 0xd243b78b2c854f 0x7e0118025003e 0x8e53c87e91405 0x963f487db1411) (w 0xabe06087e91401 0xb3e18e83110569 0x26d451f8b692081 0xd2626f84d50b3a)) (q (w 0x39921d9c6212031 0x644772848704be 0xe2c04d85cf02ca 0xa1478480e68897) (w 0xa161c5808f0106 0x28fc52e84730d2d 0x2a141e78c34890f 0xab633b82ac8937))) (q (q (w 0x15ac23281410b31 0x9841c28cf48283 0x2b443ec8a8688cb 0x14407244a19566) (w 0x4ac43b405181d2 0x12be0478da28953 0x3eac0c9816101cd 0x12a60ae84a882c3)) (q (w 0xddc200877b10c5 0x98436b814d06f2 0x39a25ccad91566 0x3d02260c1610106) (w 0x2104220800100e6 0x1ce09380e68003 0x8246438ced1b1e 0xde2093c165070e)))) (q (q (q (w 0x1ca261c25f02d2 0x5940c9818f1e32 0x64e2538eba80e7 0x64c71f863f0c1d) (w 0x6841a044a79852 0xd0611683a08343 0x1df42b7838f01cd 0xe862aa80e2871f)) (q (w 0xd72262c46912cd 0x120414944c78652 0x135e7358e828997 0x2e5a26dc24519cd) (w 0xe343c244dd9d5a 0x3c640b144e388f6 0x262b583870012 0x8ac149833d059d))) (q (q (w 0x1bdc5df41638716 0x3ee40b0422b88b6 0x24bc1c78ce888b7 0x21621c7cbc9027a) (w 0x3a9407344fd8f5e 0x38e448544ff9e52 0x2dcc3dc4501828a 0x135e2b584d68a43)) (q (w 0x14e02980571d05 0x9a2292c38116c9 0x59c879837505de 0x79c21642ef867e) (w 0xddc5af8292885b 0x96415a452986f2 0x2dbc19e83790a5f 0x3484535453b9362))))) (q (q (q (q (w 0x33a40a687af0abe 0x24bc14f85250de2 0xcb42ee813d071e 0x1f3c53687e913fe) (w 0x3ce4001438fa066 0x1fa44ff838f148e 0x298c7928a3708e6 0xe3e3e78a6d0182)) (q (w 0x291a2a0c4eb0a81 0x1f6c1968a6b06a2 0x29b45328a190dea 0x1fa44ff8a370f9e) (w 0x2b821c7cf25071e 0x122c149454d8486 0x2cc0f4429384c2 0x7a619f8fe08167))) (q (q (w 0x7a22a9c3c90f95 0x13e420f41e982ba 0xe3e1c78a688abf 0x87202ec05d12ed) (w 0xb2414645658a52 0x22c263457786e6 0x102439a8d348b03 0x138e2ec84e28b07)) (q (w 0xf9c0d9825907d1 0x37642f785ba87cf 0x97c11343e98926 0xd72043c087032a) (w 0x96c02a82b50476 0x96e01a8a428477 0x124e24082430d6d 0x69c4c889b301cd)))) (q (q (q (w 0x8ee11d828c834f 0x6400a800f01cd 0xe1c25784c0801f 0x562eb82150952) (w 0x8fc05a831b05ad 0x1cbc11f86b08033 0x20c04781848637 0x14a411e827c8107)) (q (w 0x9f619f8082830b 0x12be0ae81290ae9 0xcd412f816901e1 0x14a61c78a548983) (w 0x430a2c3c8cd14f9 0x196c43945898a6a 0x164e1c58fc48b1b 0x5c006801301cd))) (q (q (w 0x4e0588a2c801b 0x3b3403e89ab1891 0x261c23a8d4902a6 0x5e08c8ceb111a) (w 0x26c1c58cdb02c1 0x6203ec5e10416 0x1dec13140198e5e 0x58635b86b1089a)) (q (w 0x2c3c55c8c971311 0xc9457542638c42 0x11d62948956864b 0x105c04182cf0525) (w 0xe2c777837302ba 0x1cfc2458261158a 0x11943bd8430859f 0xdcc02f834286e7)))))))) (q (q (q (q (q (q (q (w 0xe14130841506f2 0x34b202fc4650ef6 0x6041ca43439ff6 0x73425d8f7c86e7) (w 0x20604680810876 0x272046c2071c51 0x91c394409d87e6 0x30c418141cd87ee)) (q (w 0x31dc5098870872b 0x59428743f39a8e 0x105e27a841e882b 0x2ae47a489390f55) (w 0x4041d844318c42 0x3d246c3841688cb 0xf3c55c86210766 0x12ee1e48d6c882f))) (q (q (w 0x181a287c4030605 0x2be409e87af0712 0x1dc52643898b8a 0x16e46948b508b2f) (w 0xe2c0b2809b1742 0x3a2cdc5c10ad6 0x9141ae459f8c7a 0x1e32122c093032a)) (q (w 0xdea14dc29b088a 0x2d243a2833d0506 0x1e6a141c00d1f2e 0x34141903704b2) (w 0x16ae09d86ca8507 0x367a199c13b0665 0xd44a845bb9332 0x17460fa90648b9b)))) (q (q (q (w 0x77c0ee80ed033d 0x67e8228a5281db 0x9840b190f30105 0xca414941df8916) (w 0x82413f84388ba7 0xcbc7818cc484ff 0x1a1c18f8bc28bb3 0xc7c26945e38cc6)) (q (w 0xc7e32c85390d12 0xec1f281330391 0x1b848028dcb0922 0xee00687270d42) (w 0x1c8401d82712009 0x2d1a01dc503216e 0x257a099cc5120fa 0x224a138c38d0716))) (q (q (w 0x221c27044918662 0x14ba270c87d1102 0xdd41bc82b7067a 0x5f424f8684867b) (w 0x24845a3882b11ca 0x344c3de8535124a 0x2c241e58c511dea 0x34fa24fc2030922)) (q (w 0x1c4223dc47b071a 0x20ac4048b0f002e 0x384c46f88d71106 0x5e10181190d26) (w 0x14be23d844b12bd 0x2e041a9802f181d 0x2024675402f96c2 0x198c40245e79106))))) (q (q (q (q (w 0x8bc24090228bd7 0x4645c08353089a 0x17be211887b16c2 0x1dc46f83090ea5) (w 0x14d44308e130d26 0x40745a3880b1bee 0x102c24885ef0796 0x17be08c8a2714f2)) (q (w 0x1ef449281eb1245 0x127c27084271f26 0x17bc20481190cce 0x21c447e87c9150e) (w 0x187c3ed8a79144e 0x17bc20485eb0c26 0x1f6c51f87c9150e 0x3b20f5c6130c3e))) (q (q (w 0x344c49282df1076 0x3b614b87350266 0x3b20efc00d03bd 0x1ccc77a42978cce) (w 0x379216fc6630a6a 0x6600687210032 0x3bd429e849f9276 0xf047ea8c5105b2)) (q (w 0x199c5e783bf0796 0x77c53982df1786 0x7ac138895f0816 0x1f245438a2714f2) (w 0x184c30f87db147e 0x36cc28b41eb8c22 0x145e46f88e9124a 0x1f6c2f5c7c9213d)))) (q (q (q (w 0x3f540178c5a8be7 0xbe30f86131786 0x144c29b83091375 0xf2c4058861002e) (w 0x29e401786631612 0x125c3e48a87144e 0x14bc08c85f30922 0xc263ed81f503d6)) (q (w 0x26ec13087311645 0x5c07681e514e6 0x6a45e188310cce 0x289c53c861f0c26) (w 0x124424b87c9150e 0x5e297811903ea 0x1ce477a8537093d 0xb641f280170cc6))) (q (q (w 0x7d40f585f30612 0x18443ed87c9150e 0x3f5c5e74017801a 0x77c2058a7305be) (w 0x184c2f7827112be 0x7d45138a790c3e 0xc6a0f5c7c9150e 0x1c843d88de50ee6)) (q (w 0xb64184c00d07ca 0x1b6430881eb0637 0xf2c84c41eb802e 0x3bd45848d130a6e) (w 0x124401786630e66 0x2c247ea88ea87cb 0xbc1f286630dbe 0x7d45138a790bd6)))))) (q (q (q (q (q (w 0x4643e48a87002e 0xc6c0f58a3f0a5e 0x1f6c00b86d90c22 0x3f546dd87f8802f) (w 0x234444d8bcf0796 0x3bcc31b86630a6a 0x4262017ca2714f2 0x109c06c83cb0782)) (q (w 0x248c4418b1d0846 0x7ae32c8b7d124a 0x24ec72a853d1ae9 0xb6400c431b947e) (w 0x2f3c1df8a7903d6 0x80c32c831b0816 0x257c51f87c9150e 0x426200cca4f1dbe))) (q (q (w 0xf2c1e080d30e6a 0x2f3c175831b1dea 0x102c1018a790cce 0x1f245438edf12be) (w 0xb8456643e5949e 0x3bd41e583c10923 0x199c2058bcf05d6 0xbc266853907ca)) (q (w 0x6a43d08a3f0032 0x2a1c76f895f0406 0x184400b8a4f0f92 0x301c3c38a8e8033) (w 0x1f245438721179e 0x293c01a8a3f0a72 0x102c0f543e5802e 0x2a1c53c830905b2)))) (q (q (q (w 0x80c3e48035147e 0x7ae36c8edf12be 0xba16cc3bb12dd 0x28fc00c83e503d6) (w 0x18443e48a87006a 0x257c10181a90f42 0x1f6c00b8a4f1dbe 0x667ce8a86802f)) (q (w 0x7ae4be802f8f92 0x15ac095891301cd 0x1f6c00b81ea8613 0x149c4c784d6802f) (w 0x2e4475243bb972e 0x3a544af82711cd2 0x2ef21f2c59d149e 0x167424fc95f026e))) (q (q (w 0x144e527856b12fa 0x300405f88e31101 0x34101840116de 0x19f433d85ba817f) (w 0x5f45098ba88a4f 0x21b40a78829163a 0xdec197834d16c6 0x4bc05f80e704be)) (q (w 0x50429381010b1e 0x29e432a80af0b5e 0x80c54283cf144e 0x267440f40bf947e) (w 0x53c22a8ecc8283 0x2c745098c910282 0x300443e8881110e 0x18d20a0c203079e))))) (q (q (q (q (w 0x37641f482830a1a 0x844048fda88ab 0x1f14287875511be 0x40dc15b831d065e) (w 0x1841418057050e 0x2bec6048dd908aa 0x50420084070806 0x289c53c8683017e)) (q (w 0x293c30a8625079e 0x28fc101816d12fa 0x2a1431086290a26 0x1e0a010c611002e) (w 0x3a0c26b828708c6 0x2bc33e83711812 0x3742030c1c102da 0x50420080611d5a))) (q (q (w 0x289c53c8a3f0042 0x15ac4be86150c4a 0x18a45438513149e 0x184400b8a850c42) (w 0x307c5cd896e8043 0x170422c8875094e 0xdea030c00d0ad6 0x1b445628dcf0b66)) (q (w 0x50420082611e76 0x122c51f8a2714f2 0x144c03080210e7e 0x18543128611150e) (w 0x18a44be8621149e 0x1112010c017150a 0x1d8c01040bf856e 0x3da010c017150a)))) (q (q (q (w 0x126467242838382 0x36ea1b8c0210c42 0xcf60068401067a 0xa5a1b8c76306e1) (w 0xb7c5e18b471062 0x2f3c20583cb0782 0x6a414bc61f0c26 0x80c223831514a2)) (q (w 0x29d453e8a2b045a 0x111e8588a410182 0x29440d481f5052d 0x111c2838911062a) (w 0x28ac1168a412162 0x11ec0608a7514fa 0x5e00b802106e2 0x20ac26790751cc5))) (q (q (w 0x2d1c46f85350cca 0x100c20382030a1e 0xcbc4d840218282 0x8c41c88a23029a) (w 0xf3c01082b70602 0x9ac1018a2714f2 0x9ae006841d02da 0x1c5a16cc51b05b1)) (q (w 0x9ac64143718462 0x15ac2ce849f147e 0x9ae527897d006a 0x8c401087cf145d) (w 0x111e3b1807b199e 0x9b422382831485 0x170c060859d0ec6 0x16d42ea8dfb0202))))))) (q (q (q (q (q (q (w 0xdc40104283801a 0x284451986db00f6 0x9ac14188691496 0x188431486250c2a) (w 0x41da141c611002e 0xa0c3108611131e 0x18a4312861504d6 0xa0e30880170c42)) (q (w 0x1f3c3b18f9f12c5 0x9ac14183ff1bf6 0x188431486250c2a 0xbaa135c0170c22) (w 0x18dc29a889b1b92 0x124417542839de6 0x102c26685391dea 0x17c416c8a7286e3))) (q (q (w 0xf2c1e083710506 0x80c5138a79179e 0x19543e48a870af2 0x5c51f826b150a) (w 0x9ac5f54447806a 0xa0c2f882d888ab 0x2f3c1e583c106e2 0x9ac22a8a870cce)) (q (w 0x15e41018a2714f2 0x29cc2238d7b147e 0x13cc5ef4371802e 0xb1a141c28309da) (w 0x53c223c8831056 0x2df41ac892502a6 0xb7c141878f0bee 0x80c5e7840b0782)))) (q (q (q (w 0xa0e33386db00f6 0x5c51f8455150e 0x15e41358a2714f2 0x42da1b8c03506e2) (w 0x28fc03d8c9f045e 0x115608883cd0406 0x35ac2e084dd1b5d 0x6a42b5816d08aa)) (q (w 0x2a1c28b82ec88ab 0x20a441587c91102 0x28fc03d86db02fa 0xd41018a2714f2) (w 0xf34088845514e6 0x18441b886270c2e 0xdc61358a85002e 0x1a84370872102e5))) (q (q (w 0x2fd44118b61161e 0x25ba0b9c1190406 0xefc69787210c82 0x12143418bcf1e36) (w 0x302222ac7c9150e 0x16f42ad808112f6 0xefc34c8d9d1276 0x121408c8bcf0816)) (q (w 0x2a1c22a81730dd6 0x25f453981730f92 0x2a141b88a4f0c46 0x206308801704d6) (w 0xbec49280391891 0xf0462889bb1c5e 0xe61018bcf0796 0x29e400b87c9150e))))) (q (q (q (q (w 0x184c1358a85144e 0x2041b88a4f0c3e 0x2a1476f81ea8103 0x2044af826b149e) (w 0x1cc418389ba82e7 0x2345d18f6d1276 0x2f3c235824d077e 0x1c848028a870082)) (q (w 0x1a8485b86e10f92 0x1060808579150a 0x2f3c1df8d9d0501 0x2363e48a870dd6) (w 0x2a1400b86110082 0x25f4040895f04d6 0xea020c1730c46 0x178c06c893b040e))) (q (q (w 0x1134651887b11ae 0x1c84802822f150e 0x5c51f90b70f92 0x9ac5428a2714f2) (w 0x25f42bc808112be 0x23402081730c46 0x257c1358a850c22 0x3dda01dca730102)) (q (w 0x289c53c81f5052e 0x5cc311826b150a 0x114430240418076 0x24ec2868cb102be) (w 0x26ec17d8307168e 0xefc1e583c118a2 0x289c53c8683179e 0x2da43e4800d150e)))) (q (q (q (w 0x18442ce8041147e 0x257c1358a85002e 0x25f430f86130102 0xee01d81730c46) (w 0x9ac020c7db14e9 0xe2040c03b0182 0x290201cc61f0c26 0x29444b080350506)) (q (w 0x6a43ed8a2b14fa 0x9ac01d80811936 0x3bdc771408d802e 0xec1358611011a) (w 0x37ec75683ba811b 0x3040b9c56b0b86 0x1f6c0b98a5083d7 0x18440468f230182))) (q (q (w 0xe2046c03b04d6 0x1f6c4b08a7d1456 0x2040468f231936 0x5e00b826b0076) (w 0x19541e783bd12ad 0x1f3c53640398fce 0xe4040c7e70077 0x342da8dfb0202)) (q (w 0x2363f38a468073 0x3bdc04640398072 0xf3c30540398072 0x1f6c01c866a82e7) (w 0x429a01cc0170c22 0xbba135ccaf126a 0x1ffa008c0c10022 0x267c5b08b811f76)))))) (q (q (q (q (q (w 0x19cc43d8153029e 0x102c1de8e93103e 0x19ac1e78181158e 0xec4ab8b671432) (w 0x3c8c00b80390fb6 0xe341f840398fce 0x2320c0c5c90077 0x1f6c335428383d6)) (q (w 0xa0c3f389770c5e 0x3c8c01c80170c22 0x337427c80748073 0x29e4416840b158e) (w 0x1e241e7895f144e 0x29a40d487e1150a 0x29a46988039002e 0x2c4a03ac0170072))) (q (q (w 0x1112141c039002e 0x21ec5b083530582 0x30d45638e930ce6 0x1ecc4af8119144e) (w 0x1d43158619079e 0x34c401c8283150a 0x1d601c801714d2 0x61c06882a50761)) (q (w 0x2dc77c805101ca 0xc8c232817281a3 0x28920b9c41d05f2 0x2dc0b9805101a2) (w 0x337205bca85083a 0x57c05b893b03e2 0x2f42a887890816 0x19dc33c82ad150e)))) (q (q (q (w 0x1f8454283cf0caa 0x52a05bc5cb0416 0x151c2a8896f0ae2 0x172c10580b70d3a) (w 0x5c5348075016f 0x1ca03ac0390c22 0x594676816d04e2 0x2a1a039c16d04e2)) (q (w 0xf3432a8679077a 0x2f64be895f0222 0x18bc068c7e11509 0x380a0a5c5bf149e) (w 0x3a4c2db887d029a 0x257c0888045079a 0x15ac00b8a69017a 0x1d44be862f149e))) (q (q (w 0x3ffc26940bd8072 0x126c2058673184a 0x2a1c05e807100d2 0x293c27387d5147e) (w 0x2a14317861d0c62 0xf345138a790fc2 0x25f44af8111008a 0xe400b8a6900ea)) (q (w 0x29a403a897d0296 0x48a034c039002e 0x77402587bd0a3a 0x6ac43c883915b2) (w 0x2c2437781090236 0x29e432a81e70816 0x18c4034816d079a 0x1d44be8283150a))))) (q (q (q (q (w 0x293c034884b0072 0x25f41418a850c5e 0x29a4698803900ea 0xaaa00bc0170072) (w 0x154c2ec87b7061a 0x2264447880915b2 0x1e2403d86db095a 0x252c500846d0932)) (q (w 0x27fc4fc89f51412 0x1fa45fd8ea51baa 0x4042ea844d0182 0x394421d8ed91bf6) (w 0x15ac3088ead03d6 0x8041f54039801a 0x195401c404b8a7a 0xe63ed801711de))) (q (q (w 0x1a64ff86211411 0x5c3ed80390fd2 0x1d600b8fa48073 0x1fa405ec06913f5) (w 0xe42e1810980ea 0x16d40844039802e 0x3400b86110072 0x4261eb8be88073)) (q (w 0x16d42ea867b01ed 0x343088a0b017a 0xe400b87db0fd2 0x14d4583895c8073) (w 0x97c02b822681ef 0x2e0c5a782a68237 0x1a9c627826108c6 0x340c6cf90d304b2)))) (q (q (q (w 0x39c097833f21e6 0xe14193856b0236 0x410a08dcafb0902 0x97c261828d047e) (w 0xa9a091c00d070a 0x25bc353852d0a46 0x340c6278d9f21a6 0x48c073812f067e)) (q (w 0x302408d85bd1e36 0x15ac01a848115f6 0x3954846411b864e 0x89a091ca3f1276) (w 0xf7c07482590ec2 0x8347a180b10116 0x293a045c00d064e 0x281c30887b30236))) (q (q (w 0x1884314897d002e 0x39d208dca69150a 0x48c5f1820d0656 0x123c02b8a730db6) (w 0x11b451f807b00b6 0x1a9c86090d880af 0x383416c85bb0d46 0x6846278d9f21a6)) (q (w 0x39c097833f1a06 0x2bec60485bd00ae 0x1844006856b006a 0x18a44be8017140e) (w 0x199c3d98621149e 0x29a44af81ef0236 0x15e01c8075150a 0x2b642a981090265))))))))) (q (q (q (q (q (q (q (q (w 0x5f4411882116c2 0x1e2407b84d320fe 0x29ca091c07b03de 0x29e402181231a12) (w 0x148c3b24123944e 0x16ec35186a70a5a 0x313c6cf90d31c1a 0x4bc19f8d030342)) (q (w 0x28fc604812301ce 0x1ecc2b5803515f6 0x36fa091c00d150a 0x48c02b414b989e) (w 0x189400b8a070c22 0x293c314897d0c2a 0x2a1408d86670c42 0xe4534895f00ea))) (q (q (w 0xe400b8a071eb6 0x19d433b83e08073 0x15ac57d8dd080af 0x5c63440758b7e) (w 0xe601c87e70072 0x3ab4095800901cd 0x293c2b58e95177a 0xe40b686110b3a)) (q (w 0x2da208dc017140e 0x46c01c859d0062 0x25f40938017140e 0x281c534811b0c46) (w 0x84208dc039002e 0x8542e5813b0612 0x2a143178a4f09ce 0x5c50380390fca)))) (q (q (q (w 0x293c2b58bbd0236 0x5b4308859d0c5e 0x281c01c87e5150a 0x25f2091c11b002e) (w 0x46c2e58123024e 0x3c8c00b8a070072 0x10747d240178072 0x25f453481890073)) (q (w 0x13c40558d788237 0x6bc0d8895d033a 0x396c41b8ad9081e 0x199c48c890f1576) (w 0x2ae1ec8b950f12 0x48e326863f001d 0x4ee1e483d71891 0x30a4253864d001d))) (q (q (w 0x18600685c100c2 0x39c05d823d05ad 0xdd412c833f04aa 0x2ee1c284c306f2) (w 0x20ac0ba814d035a 0x1a4c1df871b11be 0x199c3c48df5094a 0x395429e81ef064e)) (q (w 0x28fc3eb8a871276 0xe140d6832482e7 0x61e3eb8a870cce 0x30246a684010175) (w 0x5cc01a8245149e 0x1c6c0c38385064e 0xefc3338789157e 0x7bc3eb8a871bea))))) (q (q (q (q (w 0x31c06a40bb802e 0x3b34408813b004e 0x28fc72a853d0b22 0x24ec0f78a2714f2) (w 0x4645278035022a 0x20ac40c81870176 0x142455f83bf11be 0x199c0f780171bea)) (q (w 0x9e3eb8a870f12 0x117c26f847f06b5 0x2a12049c1930126 0x257c08d8039004e) (w 0x102c4df402794d2 0x208c1f78bea8177 0x1a3c12e86948237 0x20ac55c888111be))) (q (q (w 0x165a0b9c8231052 0x5dc0be82e1029e 0x237c441882b084e 0x199c28483cb0eb2) (w 0x5c1018bcf0816 0x31220a7ca3f144e 0x2f64170859701ba 0x1d6446f88831056)) (q (w 0x199c28483cb0782 0x4141018bcf0816 0x29e400b814f022a 0x28fc5348a07144e) (w 0x235c4358c0081bb 0xf3c5cc817710f6 0x5c513820302e6 0x32440eb89b8829f)))) (q (q (q (w 0x30c42c483a30282 0x50610181730d1e 0x101c2cb8e6302f5 0x2ae460084291d52) (w 0x50446f88d71106 0x5cc0a78115020a 0x2a1c3e48a85079e 0x289c53c801701ba)) (q (w 0x28fc5348a070406 0x2ba06ec95f004e 0x5340318d7f1782 0x2a1c08d869b02fa) (w 0x281c10185c11f3a 0x179c48e414f8222 0xb74023801f1012 0x10a4388817d1172))) (q (q (w 0x208c28882491dfa 0x35c347869510f6 0x5c0a78a4f1772 0xf341018a2714f2) (w 0x7e0ca8111140e 0x16e40978af70295 0x24c6ea8c0901ce 0x7c4be856b0b82)) (q (w 0x2ec543401f801a 0x11e7e68a850f92 0x5c00f8a4f0232 0x257c06e8a070406) (w 0x2a1a00fc02714d2 0x20ac08d88df0a12 0x5c51f807b02fa 0x44453481f9003e)))))) (q (q (q (q (q (w 0x9e4be803512be 0x1f2454381ef0825 0x1e8c61884448127 0x2d8455c88df0212) (w 0x196433188231056 0x1e2403d829902fa 0x2a140f78f5b0177 0x289c00b8a3f0126)) (q (w 0xd400f8a6912be 0xc7c5434093940e 0x2a1434a87c90a6a 0x20ac0b9888111be) (w 0x1ec14c817d1052 0x289c53c8017147e 0x257c04980350406 0x4ea049c01f14d2))) (q (q (w 0x2b646af8ecd1ce6 0x37d446f88d51056 0x7bc08a86670a12 0x3e945428f5b01af) (w 0x289c53c8017147e 0x371428440dd940e 0xd406e410983de 0x220c18f40dd94d2)) (q (w 0x2af461389190a6a 0x46e1e787891832 0x42446f8153088d 0x27b2097c2030a12) (w 0x220c3fe813b9b5a 0x5046af88df02a6 0x1f245428173079e 0x28fc03d812f150e)))) (q (q (q (w 0x80c5138a79002e 0x52e3b18a848283 0x17040308b5b150e 0x45408280dd0282) (w 0x15ac01380930202 0x9e00f8a6912be 0x1f8c22287a31509 0x1da429a8cad0462)) (q (w 0x15fc2fc86950ede 0x2d845878ab911be 0x2dd4411882b089e 0x4645138bf50532) (w 0x1112049ca3f00f6 0x16143d18563089e 0x3765878ab90afe 0x7c00b81ef0125))) (q (q (w 0x257c0138a4f14d2 0x1fdc3cc4093940e 0x15fc2c287a30ede 0x4645b08b0f1572) (w 0xf5c284878911ae 0x2a147ad8141800a 0x281c04984970fc6 0x293c534801f002e)) (q (w 0x353200fc95f004e 0x80c02340938816 0x9c5278119003e 0x7e534895f002e) (w 0x7c323805700e9 0x2b7c715800e804f 0x3415a40478b8e 0x53e00688ba80eb))))) (q (q (q (q (w 0xf7a0c3c00d0365 0x345b74189801a 0x67600689688327 0x37920d0c00d0891) (w 0x3482141ab801a 0x6ce0068904835b 0x438a0ebc00d0a85 0x341fa41dd801a)) (q (w 0x7e600682c883d7 0xc5a106c00d1e51 0x342284211801a 0x44e0068112842b) (w 0x902061c00d0185 0x341584227801a 0x9060068290847b 0x13fa122c00d059d))) (q (q (w 0x340b14249801a 0x8ee006823a82c7 0x15da12ac00d07cd 0x3429d425d801a) (w 0x36006859a84e3 0x7a141c69f149d 0x318c527429198d2 0x7a013ca85004e)) (q (w 0x5c32442978fc2 0xa444be83cd008a 0xa5c542801f1a62 0x5c3f08026808b) (w 0x1144af8291003e 0xf3c8518c18803f 0x1160af8ec8804f 0xd220afc1dd01cd)))) (q (q (q (w 0x5452741dd8cfa 0xc452740158062 0xb642d5815e8523 0x16740b68e951226) (w 0x24734415f8ad6 0xa440b6859d1d2a 0x331214bc01f147e 0xa5a158c32f16aa)) (q (w 0x7c148801f02be 0xbc14bca07147e 0xa7414b42b592fa 0xc7405c83a0853b) (w 0xe2c2c982710432 0x14d45c540b982ca 0x101c0d7869107a2 0x60c5a28b1d10f6))) (q (q (w 0x7f41e6882507de 0x8640808dbc8433 0x70405784e90172 0xad4542829d150e) (w 0x3a0c029805b0caa 0x15ac74a8e691096 0x289c53c80170b3a 0x107451f897d02da)) (q (w 0x29a400f8165052e 0xa5c0178a6880a7 0x1a7c542402f92fa 0x14c527802f00b7) (w 0xe2c0ef405392fa 0x57c02941c1803e 0xbc5428283003e 0x79c324402f92fa))))))) (q (q (q (q (q (q (w 0x43143f08a87150a 0xbc4be83cd002e 0x14e00f8165052e 0x293c02d87e1005d) (w 0xc62017c97d00a6 0x340c88a4f0132 0x173c04d8a8702ca 0xe743eb801f005e)) (q (w 0x36503801f02da 0x28a2029c035005d 0x173c0048ba105de 0x2a12004c38702ca) (w 0x293c08f8f5d0156 0xbcc49d81fb0012 0x5c5438165070e 0x125c4be8a79144e))) (q (q (w 0x29cc00f802f0b9e 0x1f5c534800d140e 0x644be4009940e 0x300c05c896e801b) (w 0x5940b181dd13ca 0x173c24b81950136 0x3420e801f005e 0xa200cca690012)) (q (w 0xf4442d81b11026 0x100c2038b4521b6 0x2d740c1882510f6 0x47c3e48a8504ce) (w 0x25bc2748053149e 0x640b281dd13ca 0x241e681fd001a 0x125c4be8a79002e)))) (q (q (q (w 0x29a400f802f0b9e 0x18143bc882e8013 0x12142e781650502 0x7c0178009001b) (w 0x1de46f58eda8033 0xa68048fd91c7e 0x2437584850032 0x2600f802f0b9e)) (q (w 0x7c0b284b7008d 0x7c0d3802f0012 0x28a200cc02f0012 0x64111890d13de) (w 0xbc2e780090aae 0x2bc4254009803e 0x293c09b83e50e5a 0x66004801f02da))) (q (q (w 0x4dc42584d9015d 0xbe004801f149e 0x14e4ae8b0521d9 0x16e66085730225) (w 0x235c39a82b9168d 0xf2c1e082df0ed2 0x106c6a0868f0eb2 0x7d43338bcf0816)) (q (w 0x11c41a3879c8133 0x376c46f88d708ee 0x14f418382050f5a 0x293a055c6db00f2) (w 0x3b7c0a540af8132 0x5c0578009003e 0x2a1c51f8a79144e 0x147a057c29714e6))))) (q (q (q (q (w 0x31c39b84710cca 0x2c3c6648417088a 0x235c46a87690f16 0x14f43d68abd1836) (w 0x25ba05cc3cf03ea 0x2d477c8c0d0b16 0x24ec04a8207164e 0x9c415b831d0172)) (q (w 0x5c5f581650716 0x28fc5398009144e 0x171452780af052e 0x8c421840c7803e) (w 0x21ec09d411fa036 0xf3c0fa88f3023e 0x376c14a905a823f 0x1ac55c8bdd02f2))) (q (q (w 0x1ff446b88d908ee 0x434090811f07e6 0x7d45f583cf0b4a 0x171452780c70db6) (w 0x7c53c8a27002e 0x2bc14b8a3f14e6 0x66057801900d7 0x81c15b80b91275)) (q (w 0x5941c5807304e2 0x289c00b801917d6 0x28fc5398009003e 0x6603580af052e) (w 0xbe035802f015d 0x24ec0b2820700b5 0x2fac2d280ab0202 0x2bc0358019005e)))) (q (q (q (w 0x29e400b8a3f052e 0x29a45398009003e 0xbe0938a068033 0x1ae00f85cf0012) (w 0x2ae004844b003d 0x1902035c06b0031 0x11fc26440af8e42 0x2e600f85cf0a8a)) (q (w 0x2c745be8e450265 0x21e4440873315b2 0x7d41838ed11376 0x1812063c40b0cce) (w 0x24ec04b82150172 0x2f3c1e583c1018e 0x289c00b8a8702ca 0x173c534800914f2))) (q (q (w 0x29cc00c80ab003e 0x14dc22240b980d6 0x1a442c690190462 0x65c55c901b163a) (w 0x340c43d88810caa 0x28a477290db1efa 0x25c04880851276 0x289c00b84e90456)) (q (w 0xf3c00f85cf0012 0x27944b7408583ea 0x293c042816503ba 0x2e43e48061150a) (w 0x125c2e7806b0156 0x2400f8a690032 0x82c2e580728033 0x186004801f0032)))))) (q (q (q (q (q (w 0x16a035c7eb0031 0x102c768893b02ca 0x3b9460c89191106 0x19dc24683cf150e) (w 0x1f8431d8a850faa 0x1840358a07016e 0x6410585cb002e 0xba02dc01f0012)) (q (w 0x7c00480190b96 0x18ec0b28ade805f 0x6402d802f016e 0x70400cc009003e) (w 0x7c0af8018805f 0x36c0bf8f6c80b7 0x1b3c6e590050356 0x140c85b8721015e))) (q (q (w 0x1d6454283bf0e62 0x199c2058763179e 0x18635086e103ea 0x47c0e388d707e5) (w 0x18454387c9150a 0x7d451f8a79144e 0x16c28d86e1149e 0x29a400c8009002e)) (q (w 0x18ea017c297005e 0x1fac50380b7005a 0x64004801f005e 0x2400680188013) (w 0x173c014400d803e 0x28a2014c6eb090a 0x345f8890d0a96 0x88c24286eb0052)))) (q (q (q (w 0x7c00c80090b9e 0x199c0f783568013 0x235c1eb80dc801b 0x278a00ccd65157a) (w 0x3470e83c907ae 0x6429c86671bea 0x9da006c05303de 0xc7a00cc251037e)) (q (w 0x23fc347401f926a 0x2e640bb88d7029a 0x294c6318a0a8053 0xbe6318a46805b) (w 0x19dc02b8643001d 0x2a247e68a5280a7 0x1adc2828fa880af 0xc74392823f06ba))) (q (q (w 0x464006405b854a 0x244450489fb0f12 0x27e4116838d0fb6 0x1fa45008a0b13ea) (w 0x1fa44a589ff0182 0x1f3c00480170fce 0x1fa4004400d8012 0x1ae3f3895680c3)) (q (w 0x28240f780d70175 0x27d400480170fb6 0x252c0068a0b1406 0x27fa006c06113f2) (w 0x18400680738fce 0x3600487cf0012 0x3045248fcd0081 0x294404c8a888083))))) (q (q (q (q (w 0x1862ce826d1456 0x1f6c03087630059 0xb624c841d0082 0x28cc7e687db1481) (w 0xb624c802d0083 0x291c3ed8c630cd5 0x1f9c24c802d00c3 0x126404c8952805b)) (q (w 0x25644a8896312ae 0x304016894d12b6 0x46c53a402d8fce 0x5f2042ca1d14ee) (w 0x1ec1018299003e 0x414097401f8a6a 0x9b45158a89003e 0x2382048c07b0b3a))) (q (q (w 0x10fc2218c270f6a 0x46c3c48baf1832 0x19fa04cc3cf0db6 0x26044c18ec90c7e) (w 0x404088814d1bf6 0x28bc0b980291abe 0xb2c04883cf0132 0x1f9c06080850db6)) (q (w 0x9b42e187db0ad6 0x2902014c2030b3a 0x1f6c0148a430ec6 0x9c3354029805a) (w 0x1f9c3ed802914da 0x7e00f8cba804f 0x80c50e8a490232 0x80c00f402980f6)))) (q (q (q (w 0x294408c801f80f6 0x80c01480991456 0x167413687db00ae 0x104013802d0182) (w 0x1f9c0138061004e 0x1f6c3b18960804f 0x9c4b187e712ae 0x360068009002e)) (q (w 0x9e5248fcd14e9 0x3600487cf0019 0x27ea014c47b0011 0x5c01480350282) (w 0x2401287e91416 0x1fa4039800d092e 0x37b404940298012 0x80c5288a891776))) (q (q (w 0xb47e690a0805b 0xba016c7db006a 0xb433580350fce 0x343ed80170052) (w 0xbd44b0400d8012 0x1ac3f4894b0fb6 0x243e78009001a 0x1d32004c0091e46)) (q (w 0x360048a85006a 0x386a00bc67114b9 0x10ac70f84d320fe 0xb609a81768053) (w 0x134c873907f0d8d 0x80c1ee865d1f22 0x8dc80d402f88e6 0x994562821e8083)))))))) (q (q (q (q (q (q (w 0x15e21981890e86 0xf5c3d2871b054d 0x3cc39882ab0a66 0x354c7138bd30f12) (w 0x3e9454287d7150e 0x5545038a27064e 0x11cc330895f03de 0x248c6c1800914ba)) (q (w 0x2acc6058ab911aa 0x257c5398487117a 0x2451f8a5d0cc2 0x27dc5eb907a80c3) (w 0x21c4648811511fa 0x208446a86c302ea 0x145470f8ea7121e 0xa4c54380630f12))) (q (q (w 0x122c1c2826100be 0x281c53c8a27064e 0x19844af81ef02aa 0x1fc454286b9147e) (w 0x17e0048a5d00c2 0x2b3c3fb847d1eb5 0x208c4108b611566 0x18435c805f1abe)) (q (w 0x5545038a27147e 0x2974330895f03de 0x1fbc1fd405f8012 0x2974330895f03de) (w 0x10da02fc05f0012 0x3a8456c806705c6 0x17c1b640619042 0x2b94545405f940e)))) (q (q (q (w 0x208c4108b611566 0x179c6dd8a2080d7 0x439c40d88df11aa 0x197c035817d19ae) (w 0x5440ab81110406 0x4d42d4406ba15e 0xa4541907f00e2 0x3dc215862509a6)) (q (w 0x80c3c4865f1be6 0x80c0164071879e 0x76c17280ca805b 0x397c77985f703b2) (w 0x29e45138e1f086a 0x397c01440918cc2 0x205404883cf1d4e 0x1dc3f9883b11aa))) (q (q (w 0x1fbc55288c51566 0x2dac5738c330856 0x29cc23981550cc2 0x28fc52e8a79144e) (w 0x17c53482030012 0x1894014407792be 0x18942d68f3a8123 0x1ba4543802904c2)) (q (w 0xf3c0aa866102d6 0x1dc3f8848b150a 0x28fc52e8a79144e 0x17c53482030012) (w 0x41fc14c407792be 0x24e29c84ed09a6 0x24c85684471189 0x10ac5538be302a2))))) (q (q (q (q (w 0x95c23980030cbe 0x24e101807b0db6 0x2a143f88d8314e5 0x257c0048a3f14ba) (w 0x8204cc07714d2 0xe4437485390602 0xf3c0aa866106d2 0x29a410180770132)) (q (w 0x17c52e8a79144e 0x864af8009147e 0x297454286711eed 0x2a143f0802080ef) (w 0x2ae0b58d308133 0x10a44cf82bf10b9 0x30643d285831b4e 0x20a455c8ad91102))) (q (q (w 0x2de3c488231042 0x2452e882d0155 0x17c04c83cf0042 0x306485d87a48043) (w 0x33ac2af40998f12 0x2d845cc80f91102 0xf3c0be88231052 0x2e620289d28157)) (q (w 0x389c64784d10e75 0x2f7422b901b0c66 0x21f4118871d15b2 0x36ec4f5887910f6) (w 0x222c4688dc9096a 0x1fcc83f87fd11ee 0x2ac08c8115020a 0x10ac66e8409080a)))) (q (q (q (w 0x5a055c789079e 0x1f5453440178012 0x257c7e683fa8177 0x17c004802100ee) (w 0x29a400b8d3080ef 0x2acc2d1401780ee 0x277c4108ea109da 0x554549840b192a)) (q (w 0x8203bc2030006 0x1c8c28540c7801a 0x2974416904a8197 0xf3c00b895f0012) (w 0xfea00bc05f018e 0x844af80170232 0x429c49a8c58802f 0x17e4ca818a8043))) (q (q (w 0x2a12063c0951962 0x2c147a840d79f4a 0x1464554843681b7 0x9bc2d385a31ce6) (w 0x2acc56c8067163a 0x18a45ca890f122e 0x2a1c32f8a3f144e 0x1f5c06ec00914ba)) (q (w 0x24ec0458994821b 0x22e55988d51ea2 0x22c137829314e5 0x62c3308a3f064e) (w 0x22e52e8209026e 0x24ec13f81bd0d49 0x37cc56e81f30802 0xc9c04586110246)))))) (q (q (q (w 0x39cc21b408b94ba 0x18942398ad900ce 0x2af470f8bd311aa 0x14f40f98f510bca) (w 0xa42033c7890cc2 0x19c49d80950116 0x4344be87d7150e 0x2452e8a27147e)) (q (w 0xedc54e408b802e 0xfe41fd410d8c42 0x2452e8a8712fa 0x47e2ed82388237) (w 0x82408f810d149d 0x198454387890236 0x297400b808b0136 0x5c1cf87d70012))) (q (q (w 0x5a045c0d7140e 0x287c543410d870e 0x13944be411f8c42 0x3d5a093ca4f15e2) (w 0x11cc36d826f089a 0x15b402b8a730b32 0x2b240e485330ec2 0x574058845d21fe)) (q (w 0x4dc195818b132a 0x25f4527893b0412 0x2a1c06e811f00ce 0x43451f8017144e) (w 0x1f5c0048a5d0cc2 0xaf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,65969876607802838155950695660552364073),(1,8322211925),(2,4612122914324513988633),(3,16979255381),(4,1761333),(5,8117549285463603519621),(6,136352931741749),(7,14631420108),(8,1121514517064474665),(9,53198639728292135961665617),(10,74961702720219023751421992),(11,16644243509),(12,7748766923128263027132948168384520),(13,4362502177),(15,172881056634402424161482288060179467673620),(16,29318849472622859036835857),(17,876608),(18,16711123008),(19,623991300856338407472222347289),(20,9683530061420486110305043533878771789551070552086),(21,12953264180),(22,170158797820741757707318536198358858645524),(23,93545788386145527065908552389117127930400909899743238),(24,9150454339406364483637),(26,1745097),(27,138548733771828),(28,2072769),(29,16711876648),(30,846835615589746799793427546137),(32,8458487799488015562978386795364356),(34,74961370777936233856442500),(35,1013428127350202518),(36,841831266642862133021270769670),(37,3579091728798478139409),(38,314468810091766587698415312928),(39,572025878663102529),(40,7674638256168252833927),(41,1013432526336352469),(43,41210124829139085648249392402098626582),(45,628943666140967975131796578344),(46,4543646026898238104786255187812372),(47,74960189938586196898807940),(48,382498484449121688016560358702853910691862),(50,136901815214132),(51,2576175533993244676832669351460881),(52,9298167925025503092800),(53,172881056756109265415283791985043514302489),(54,693328631907169929454030012421),(55,18135842833758628912242693),(56,1416267478904515311246132898013367328699752473),(57,136902083346496),(58,12483674284),(59,21104009714349000279137521714086486036),(62,1013420427614298152),(64,16711139424),(65,689131016530862120),(66,2832537683056700511749613585152963435261403168),(67,110513871708200),(69,74956979772720673542438934),(70,136903425523796),(71,84121834528808),(72,93545788319239207749667507220211263658334770960736278),(73,11602052036813190164409318060932028972446676910105),(74,84122371432488),(76,517250301749823222766139517874676651491356),(77,110511187370024),(78,801735851965055028),(79,7379346223155702169641),(80,7379382251952721133609),(85,778601280548179628880193426138208659718440295602373992456),(86,5152261935697389953410177455005721),(87,139102919295133),(89,869289846107152517),(91,382498484449131593350447798069839689908256),(92,21103644531931259114162261711701196804),(93,17114792032),(94,9298167936027263213632),(95,6383064391346146607170),(96,2040039),(97,515045625116864774940935815313),(98,71946615440029235647253068076711813124),(99,41210530464966266690181796419207307304),(100,86442881931259165788028945),(101,8117504253868127789201),(102,8781505959783715446919),(104,16644841596),(107,16644014144),(108,12986944728737325260817),(109,1724931989905678353),(110,628948500737049919424699801622),(111,89464532510094128935411720),(112,29319919527919614054105110),(115,9798992004),(118,1728750012462785400515650242660890895220494952491670306844),(119,8052730660229118212312928069328921),(120,101166211055668),(121,210015244525627),(122,138552760303688),(123,314473646016451016044577366048),(124,15385147566805177770004),(125,38386604835034561826332697),(126,15089999660526313381934),(129,3468379716619109343251),(131,136901949571124),(132,4685909894465293828104),(133,1148554254690189364),(134,136352395370549),(135,172881056634404904272801227475779668123673),(137,534853873601235722806479700113),(141,9372062992663428472885),(142,4686022481711024578585),(143,628948497969912202083290284054),(145,121510330744989),(146,4612122919273859915805),(147,614076596945435974544757686300),(148,84122639949876),(150,86321663205428),(152,117107988783156),(156,84122639835188),(158,117108257234996),(159,671110017394835484),(161,86321931657268),(162,117107988668468),(163,117112150016204),(167,103915527053364),(176,841870561897551867150017929268),(181,4686035992508765798432),(192,136904298913832),(194,574459795199435346410422206504),(195,106115557081140),(201,17114325164),(202,15638011944),(206,139100905914420),(207,9371900838335818244189),(208,116008275722372),(209,139649050722388),(210,121508518396059),(213,9335115471767049961629),(214,12953575596),(217,1040437629144105110),(219,467994533489602041545992814728),(220,62870636581021727692275848),(226,572004987136647197),(227,126039076547078578135113781),(230,9334845229949743407156),(235,1044958823038181577),(241,1261055726365909000),(242,17614096561584327188257083269163991089),(244,140200685805715),(245,12953575476),(252,12819341489),(262,896317492863058052),(263,68010268680586249578455185),(264,12483698833),(269,9335020892328060756020),(270,8560118003803140194344),(272,479170744280076426255796091080669873537065),(274,124807321944214),(275,8301723966934272868380),(276,4685909891720541683777),(278,16712015912),(281,572025878663045185),(285,574460400068223070638363279400),(286,990910679572750388),(287,11611185192),(288,1148536114023440436),(289,11073388584),(290,1148544908840575016),(291,11611185204),(292,65289927318509558187573380),(293,11074052148),(294,774709854475821097),(297,89464348038143194538647559),(298,106115556081704),(300,11745419304),(301,139652271947848),(302,70124671235668553455927336),(303,11208286248),(304,15503515688),(305,15385147560759206051860),(308,1035923583015108649),(309,2398346968101550194705),(310,876630),(311,103372308125991632708026390),(312,1148519071593185320),(317,14362550358),(318,806228455133192232),(319,58337681405927364815429672),(322,1049422835884302376),(323,109414159106183),(324,127556503576628),(325,6789194543930004275240),(326,8560118009300832780328),(327,75567051163834215077806120),(329,1040432680804614184),(332,240188780772654411993527296020),(333,940872212109517221909569691701),(335,117110606078004),(336,12987070831176628543513),(337,307041168527758110209454997532),(342,1117016417613045964),(343,16710942784),(344,14094141217117429284915),(345,2576121063724821755389052287680544),(349,119687567144357779625836585),(350,12013690932),(355,3568500369119495685656052648375407914512433158),(358,68010268698601747129802897),(361,1139508573870653492),(362,136903559987286),(365,12616892456),(367,38387195238936259928244256),(369,14093884498192760496175),(372,1117003218775326857),(373,572010484359241776),(374,3568292112821534100119627774984186879459794973),(377,65289410719603500095029393),(379,136903559970902),(382,14295834777),(385,479138343962291097193928092543165833510944),(390,11363757328498919055401),(391,4685909891720541372436),(392,11879702568),(393,8154032906457613606972),(394,1135023664799686749),(397,337596666116700528635621289864618783801369),(398,11879686184),(403,12953460776),(404,11879456808),(406,136904768659609),(409,959350843269857414),(410,12415565864),(411,1466420),(412,842263300809064500),(413,309514329740872988338835390496),(414,1000311167864884772604549259304),(416,136903627317288),(417,465523891983560647902682038612027393589252),(418,136903559659584),(423,15385147566806989971524),(424,2576175536713327825012629216698421),(426,76473265994280010949894196),(428,38387896201690913408499734),(430,8560118009300698333224),(431,846777896961998900),(432,828760198978109492),(433,846774597487591476),(434,846777896022474804),(435,314474552969101674194794111049),(439,29319845655362830996938769),(441,3568500385237318224431173835825506336647749657),(446,12953526324),(447,106390084249001693230407705),(448,12416393268),(449,16711622708),(452,9335020892327255416884),(453,12416393256),(454,16711622696),(455,123155570753623),(456,240182432915918712263783161878),(457,1135044010865295384),(458,58488567378209362339718681320772436000),(459,136901613223976),(460,15938549880221713530900),(461,828752501658509364),(463,101715093749800),(465,1585335794821455904),(467,1720444882952626235),(470,126035017979635242799374362),(473,114852565035850290759737397),(474,46525129998359798981596954183455735833),(476,4686035992508765741081),(481,14905446628856040898589),(483,12986944728738264948768),(488,11806208965891655467037),(493,3579091736499086163988),(494,4612122917624860950560),(497,139100906020916),(500,41210733378205472860082304990200381574),(507,139100905775156),(509,16644644948),(511,14227767320),(518,7674683292164526555269),(520,1116976830160551988),(522,118210251923508),(523,1032479775274921298433243725868),(524,614073875976916142143262752902),(525,572024229395660865),(527,490934144717930540),(533,3468379739159299039239),(534,31133049971391631574081565),(535,139654687866976),(539,33551455035463848864268334),(544,14648255077280830267396),(546,4021795574921199894572),(553,3568500369119495732698076815473187578810990617),(557,7969952807728964640904),(560,309514329740872973494287368224),(563,115464222261430136812830767),(570,123159664394264),(572,262474421489161483201370275844),(576,1908776),(580,136903425425432),(581,15638257704),(585,129755525840936),(586,8032705750616561405189478536462368),(592,1022613434152444298603577024537),(593,11843381705806361255968),(596,7969952812676766965907),(599,864792293793751092),(600,812120101421570639296444309529),(601,4095636594410694066220),(602,1000352270494106844472881258528),(604,124830114099704672834740264),(605,1711436584052023349),(606,12987079838376689066064),(607,37782068079683264107937804),(608,118206560108584),(610,968391028141760564),(611,8560118002702353498152),(613,828759099600601128),(615,240188780329932554224498057238),(617,15053020595190753755202),(621,1044959372659171368),(624,97020208170713515693719577),(625,136903493492776),(626,65289853441461269392728214),(630,2515281262251981731508037960089628),(635,703177750449056501326776868884),(637,4686035992509906731073),(638,76472528043447319862124596),(640,1121514519010517044),(644,1585336894333091865),(651,130568674459805665699946528),(653,15503909071),(656,38387896273750158727315488),(658,1143998428059172916),(660,123159664861280),(661,126457260597391),(672,262472305868950137101928120336),(678,101165002293288),(679,12986944728737727979552),(690,8560118003802200670248),(692,314474552489441271389002047513),(698,864792293592432692),(701,53332153114649),(702,1531277205459083284),(704,8560118002702353473576),(707,1711506409751666741),(719,1139532216055480524),(728,31133418937806000879116320),(742,117108189495320),(744,105563586043937),(745,1040432678724239400),(751,10367633169960086642720),(754,4612122919274396909628),(766,129661795582611912733114394),(774,986407079945412756),(797,1117016417478754461),(800,1139540462795194525),(808,1139523419156750481),(821,138555176222816),(865,114860939934234693262360653),(866,517285692445210994337682371364177278681104),(867,1393940871747516479141375800033539079272562696),(868,1878122549037973564),(869,972895731307413637),(881,305331442622103786821238652270900169754440400944300036),(884,4612122919274396745760),(889,4612122915424361234461),(893,139101174472756),(897,1711436586065436741),(900,29319919527907518755242016),(905,180758892994059742028555821076),(906,115758705980227952252215369),(907,2535558721303479567159450793091080),(908,9298118361792853803060),(925,1648378493358686254),(928,7896071240446439505981),(934,139104865665236),(936,1139528367697559616),(940,38387453493361539474243616),(945,572025878662881333),(960,16711852185),(993,3579082729299630366742),(1001,314466089824205014045945143321),(1006,1139537705760907317),(1018,31133418937806000879116353),(1021,1751958533056086060),(1022,1823994134176776196),(1023,1842008532686258180),(1028,3547445),(1029,1769972931565568044),(1031,990910129816895621),(1035,3481873),(1036,3547409),(1037,65803925514002631188525785215066701853),(1038,12987079838376621506589),(1044,3514649),(1045,3547417),(1048,3350811),(1050,572025878662783005),(1051,3547421),(1053,3547423),(1054,3252517),(1062,3481897),(1064,3547433),(1066,14352044320389790793794),(1069,1819512527466643500),(1074,1144051208039677976),(1077,12986944727637142274071),(1080,14942340130748496445506),(1089,3547457),(1091,3449113),(1092,3318097),(1096,70125556787483129102409863),(1098,3481929),(1099,3514697),(1103,11806353092076122742801),(1104,103366442385460),(1114,4686035995259021303868),(1115,1787965337157812228),(1119,10268745780),(1121,38388006841633956350369812),(1133,11363464594523139940357),(1139,871611341004838065631303827472),(1144,2535563673064374704558034179661849),(1149,1892404),(1153,1860053722890649650),(1155,864775251229179968),(1156,9335065929974743187604),(1160,1121523864994226360),(1165,1013427027301343385),(1171,136902620020800),(1173,435582200996410978102041023924234304749593),(1174,51177427936563469212387987541813526534),(1190,548888),(1198,14093884496543895789647),(1205,138552828133500),(1207,136354073264332),(1218,12986944724889437282336),(1221,689132665597231156),(1226,136349710737540),(1232,4686036004055584063548),(1245,572017632325673008),(1247,38386973855492675073212436),(1248,9150431838455087546420),(1250,106115623993396),(1256,828760198508224564),(1272,104465953792135),(1282,871608923411475771952847912968),(1289,1585320400450560032),(1293,47522051017484428944849675546773340177),(1296,124826276812127629019258942),(1300,136349240836228),(1310,117110941655092),(1325,1013428677709635731),(1331,46525129998359798723265975957856714777),(1336,381137354596054816905554896647528785379353),(1343,2576128490155799620174094440808492),(1345,15089828501747556081668),(1349,12618036868861838114889),(1351,626473226892776360596723966005),(1352,138546787024920),(1354,954848891298914397),(1355,1873550777474801729),(1357,1720444885033271358),(1363,28412966809682178847457288),(1369,3383639),(1370,2810185),(1371,255044061059611549399232200712),(1372,3416445),(1374,37783433305410893599178784),(1377,136904298799288),(1381,2576175537922622588514282166984740),(1383,1540282755446104086),(1384,12618144960200697258009),(1385,1130524467246309524),(1386,9335025395928023670917),(1388,3383679),(1398,7969952819276588228761),(1400,119307279958088),(1402,413503408993093168356997537857),(1404,990910129816936500),(1406,38386973864499874327928857),(1407,563000535318749216),(1415,3416405),(1416,29319919527918515348176916),(1417,16980574304),(1420,29319919527919614859722784),(1421,3137845),(1422,3514721),(1423,2892097),(1428,14021056788617746849869),(1429,3449173),(1434,117108525670452),(1436,17613609744133712665672854680073576454),(1439,1139537713949221070),(1440,139098758258740),(1443,262470492037476332793191841836),(1446,1585320400987488321),(1451,91269733990452),(1456,3416373),(1462,5608481308422950846488),(1466,27808430103891370167140360),(1467,3514709),(1469,3383655),(1470,1720444883154198590),(1474,1062973771168653364),(1479,1715904446934171668),(1495,38388006873149807692054560),(1505,123314344747336099095494722),(1506,959367887646138420),(1508,136904768684084),(1511,572010483352567861),(1512,13023964316573926596628),(1513,29319919505397767626555414),(1514,3449175),(1515,3137879),(1516,1441221704109391897),(1517,950360687451996212),(1518,3449161),(1521,257520848090832965900962103304),(1522,869295895099056180),(1523,136899399237656),(1525,17114792060),(1526,1139537163924963430),(1527,3449129),(1530,84633957858827069777190932),(1532,12618144956902162473030),(1534,1711498158918287420),(1535,2398355975300804952081),(1538,38387896215219308503482400),(1539,572024229395562561),(1540,136353871487108),(1541,3514711),(1542,1148538315932745878),(1543,32039854985043498058162180),(1544,1315111018065862660),(1548,1711437685778513980),(1549,37782916796576829731733536),(1550,29319919527907518889558048),(1552,37783433354950489835978772),(1555,37783433305411993916112928),(1558,37783433354935644885319712),(1560,12987070831176427577376),(1564,38386973855493776128262164),(1565,7748194943147648823083879971110956),(1566,8032705744873831707122461506551840),(1567,32154218092820564943392167222132992806042644660230),(1571,38386973855493776128655380),(1572,1783483730447679532),(1580,10330613552982870114321),(1583,257515709381291294091886379016),(1584,1010196854899879905402200621122),(1586,124825428261900238379884582),(1588,16644841536),(1594,139654687866944),(1596,1711498158918287452),(1607,99135717629532080812924953),(1608,14610298737421724516418),(1612,15385147558010427047996),(1613,16711139452),(1621,3800466176181677531144),(1624,8117414155484079988869),(1633,864776896871931929),(1635,10330361346456203501573),(1643,8215069157966257656968425051930630),(1644,97020982960991158001016894),(1645,65289410679057909577621637),(1646,38387896201692564689485856),(1647,139652338819167),(1650,136903425769556),(1659,1013431976379195542),(1665,118207835963539),(1670,1135012671898640540),(1677,38388006850631809420886048),(1679,16979787800),(1680,4686035992509906690070),(1682,16710893632),(1683,38388006895683750760792096),(1688,16644841598),(1691,1720444885033214017),(1692,9298059818841827450941),(1693,4686035992508765700128),(1694,1720444885033214014),(1696,4685909893919564873760),(1697,19647332235236435579535368),(1701,114859759342613973703311405),(1705,12987651859851130929184),(1706,62871559003799854209179781),(1710,119996218156275477900427289),(1711,10330505466592283009046),(1712,3137817),(1716,11806479192864682352657),(1720,15385147574503101579341),(1721,1720444882952527919),(1724,262470492148165809933201719312),(1728,1135025313731870844),(1729,3800466176181677662233),(1731,1711436584052072507),(1736,51178016225478991900676069276831260692),(1738,168797668231353639991157475904853425307652),(1739,210015244607582),(1743,990910129817288852),(1744,99135754491495030974652441),(1746,1139529467276009619),(1750,1441220604597854240),(1755,14094442976985704554590),(1757,14905541226988472623148),(1764,14905446628855839596585),(1766,1711471770773463132),(1767,1148548762098712766),(1772,999917329072046230),(1773,257520848017045989606123896840),(1774,85771571437601),(1775,4686035992510108016665),(1781,136354073288905),(1782,1144052852139499615),(1785,38388006895682650913603616),(1786,4686035998008135876640),(1787,122408425186410819356295234),(1788,14020088513049064382509),(1794,12987070831177568526368),(1796,12987070831176427241489),(1797,12987070831177568362525),(1799,14942245541958624911366),(1806,29319919527918515347783700),(1807,3579060206902842753046),(1808,4686022485558174384160),(1810,38387896273767753061204000),(1811,1720444885033402462),(1813,1013430327178879126),(1814,4686035992508765798425),(1824,14020088513050138124341),(1825,12986944728737324933137),(1830,8154032906457613582396),(1835,29319919527919614859411478),(1847,309514329740872988338164072470),(1849,1720444885033271343),(1851,1144051203006070808),(1865,1441221704109490201),(1869,136903627710648),(1875,4612122917624860639254),(1879,2535563671855448907461402672087084),(1883,12544222866020157857817),(1886,38388006841624610300231709),(1891,9335178530960543547549),(1893,1121515609998917656),(1902,9335025395928627650713),(1905,136903425753172),(1906,1116979029519540358),(1918,11806353092076257116189),(1924,101166211055763),(1928,1540300898059345987),(1936,16711950489),(1937,16711868569),(1938,16711753881),(1950,38388006945224996063715360),(1954,38388006954232195318456352),(1959,14020088513049064284205),(1960,1585320401457192977),(1964,129757942677573),(1965,16644579454),(1967,14093884498193632993367),(1979,16980574334),(1986,16980279380),(1987,1062977068563013765),(1996,16980115520),(1997,12987070831177568526401),(1998,572010483352510493),(2008,435579043897361968613270922097335309008913),(2020,11806353092076257017881),(2022,4612122914324849532953),(2023,10330568534581466963993),(2024,9372062935482716618805),(2025,4685864846377076596744),(2035,869295895099048086),(2041,119688268305299409180672066),(2042,1783483730917580844),(2062,14905446628856040955950),(2070,240188780329932567419241570324),(2073,136901614051380),(2088,15089819494548301324294),(2091,4686035992508765642769),(2092,2150158270771006118245676664365097),(2094,12986944719391476154397),(2095,11806488200064071442464),(2097,515044718533180521813973803150),(2111,15089733919008555704326),(2116,15237582618667453587521),(2119,2150098845719558013830939430526982),(2134,12618144960200965808201),(2139,16980435108),(2144,1035942826683719814),(2151,563003285574426649),(2157,1441187618913329169),(2158,1148538315932352583),(2163,14647043593583743614985),(2166,12987079838376689000521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2614020 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f422686c90b31 0x2974539826f156e 0x39340e440b1947e 0xdd41f680b50802) (w 0x15bc19f80b10366 0x1fc04489951452 0x293c49d8209026e 0x47c3c4806712fa)) (q (w 0x5c5138a8701ba 0x29743308063147e 0x15c08687d70012 0x336c4ca84e480af) (w 0x293c578897d0412 0x2974543811f106a 0x1f5c24b80170012 0x35c0458057021a))) (q (q (w 0x29c06a4057940e 0x110473981d3168e 0x2acc56c8a210536 0x189464888191572) (w 0x3dc46f88d711aa 0x7cc7a885e51be6 0x18c04a893b0a7a 0x25f410481370316)) (q (w 0x29e45138789106a 0xc45278661029a 0x2452e8a73002e 0x3c2404140679eb6) (w 0xc9c033829304c2 0x5345038a3f01ae 0x19e00b839f00ae 0x9c203fc2090831)))) (q (q (q (w 0x1fc08d81e9030a 0xc9c0ca835d010e 0x5c1cf80670136 0x19e02b814d140e) (w 0x2f8a03fc10d140d 0xc2a043c4730db6 0x211c3d28273057e 0x27c63280d3121e)) (q (w 0x18c1bc89f1049e 0x2fc4d040898db6 0x8d40448401035a 0x215445b885f003a) (w 0xd9c39987351922 0x2263c4865f0db6 0x2d454d80db1275 0xfb421c81c90802))) (q (q (w 0x22453981b30642 0x4dc0c5815902b6 0x18a4527897d0412 0x184430a86250c42) (w 0x2a1c32f8a79144e 0x1fc51f8a0701ae 0x5c02b814d00ce 0x3192044c00914ba)) (q (w 0xeac405408b8db6 0x159c2fe88f7056e 0x29cc21b873b0366 0x14e41bc824f0116) (w 0x39cc25e90ed0802 0x2b6458e8a9b1c4e 0x2243d3890f122e 0x2a1c32f80d70f12))))) (q (q (q (q (w 0x28fc0a68a79144e 0x19c03f800914ba 0x281c3eb8a0700ae 0x1884314812680cf) (w 0x13946ee8df28113 0x125c04485db05e6 0x29745438017029a 0x72c026408b8012)) (q (w 0x2b6454d808b149e 0x1e2404487a7121e 0x289c543865f001a 0x5c0048a5d14f2) (w 0x1fc02b814d140e 0x281c3eb8067092e 0x254059805e801b 0x293c7a881371276))) (q (q (w 0x2a6c4918031163a 0x82413f8401035a 0xc9c06b83d912fa 0x341df8a07002e) (w 0x2974543865f147e 0x10e202bc07f0012 0x17e19580b5035a 0x197c70f8a7f06b1)) (q (w 0x3540e98a9a80cf 0x2354033881915b2 0x14f40f98f5111be 0x28c02f893b00f2) (w 0x4dc0e181c9032e 0x188430a8625149e 0x28fc53c8a270c22 0x19e10487890cbe)))) (q (q (q (w 0x197c70f84b306b1 0x20640e980d48113 0x389446f80891a4e 0x14f40f98f51010e) (w 0x28c02f893b00f2 0x4dc0e181c9032e 0x197c51f8031149e 0x25f403382090f12)) (q (w 0x35c1e483d707b2 0xefc543807f00ae 0x297400b8a07001a 0x12cc69340898012) (w 0x14f40f980871c4a 0x1e63c4865f00f2 0x1b8422290ad14e5 0x1b0c3d1871b0eca))) (q (q (w 0x248c55c8bd5163a 0x14c454d891f1242 0x152421c80e50802 0x1e449d832b00be) (w 0xc452781230a1a 0x25f410480670112 0x1e241ec83c907ae 0x197c03f805701ae)) (q (w 0x281c00b8a27150e 0x297451f800d077e 0x15e50387d70012 0x24542874d006a) (w 0x12a4174845a80cf 0x3a203cc3870bb6 0x25c2ad832b00be 0x293c02681f31276)))))) (q (q (q (q (q (w 0x289c543838700f2 0xefc0048a5d14f2 0xf644be820900ae 0x5c503800d00ce) (w 0x42da006ca070fae 0xe2c25c4057849a 0x197c66c8efc80bf 0xddc13e856480cf)) (q (w 0x1e61c5848b04c2 0x3203fc12b0665 0x31a043ca871f3a 0x193c06c893b040e) (w 0x422454283bf11aa 0x293c09b8763179e 0x197c00684730452 0x2452e8a3f150e))) (q (q (w 0x21c4be80170716 0x23c2e9893a8113 0x1e446a899501b2 0xe2c0448a7300be) (w 0x2a1c32f800d002e 0x17e0048a5d147e 0x22606c8b1f113d 0xbaa045cfd10019)) (q (w 0x15a047c53d060e 0x81c65881c9016a 0x28fc543808f1276 0x4dc32783bf00be) (w 0x22c1e78a850e9a 0x21c4be8009001a 0x2f5c5be4057802e 0x354c5a684ed215a)))) (q (q (q (w 0x102c84482df11aa 0xc02b8a7303ea 0x28fc043808b079e 0x2a1c0068a79144e) (w 0x224202bc00914ba 0x2a3c241875d0eb6 0x2bb43ba81470342 0x2bc476e8da515aa)) (q (w 0x134542897d149e 0x7d43b18f9d179e 0x2452e8a79144e 0x125c543800d002e) (w 0x49458c405780ae 0x2fac02fc1fd0c52 0x5c1228a7308e6 0x343308a3f00ae))) (q (q (w 0xd0a043c00914ba 0x56418082351566 0x39bc384846111aa 0x18a40928e0b0de6) (w 0x2fac33083cd03fa 0x15c53c8a27010e 0x2452e8a3f001a 0xa2c36c8af4810f)) (q (w 0x3d64255408b86ba 0x8fc0458063050a 0xc743b487a50e36 0x2acc5ee82710b42) (w 0x235446c814d1572 0x14f47a88bd311ae 0x343e48a85079e 0x91453984730716))))) (q (q (q (q (w 0x5c3308a3f00ae 0x2f4a045c00914ba 0x62c0a689950026 0x24ec10380950652) (w 0x29cc23986610116 0x28fc02b82450716 0x25f409b800914ba 0x1102009c017010e)) (q (w 0xd2c1868ff5046a 0x220c4048ab30846 0x21e1e788df11aa 0x2acc5b088db0881) (w 0x261443c887b1922 0x1ba404382211862 0x2043c3cf0cc2 0x2fbc2d08a8b093a))) (q (q (w 0x21e443e8c911566 0x1ba41108b4d130a 0x2d1a000c3cf0cc2 0x168417d830108de) (w 0x23544418ab30852 0x309c312800111be 0x21c3b5876f0662 0xf3c00986610dd2)) (q (w 0x29e451387c9150a 0x297451f800d00ae 0x16c453940018012 0x28fc02b8017048a) (w 0x293c00186210ac2 0x4e0048a5d0002 0x235c16e8301082d 0x18841e38c1d0e12)))) (q (q (q (w 0x1984045c003079e 0x452780130137 0x7d40048a5d001a 0xeca000c035001a) (w 0x11e455c8c9909ea 0x2c6446b81590242 0x3e6c3e183db0dd2 0x91453981f50cc2)) (q (w 0x158402b801714f2 0x293c00183cf0c42 0x340048a5d0002 0x4c0fa809a8027) (w 0x29740068001149e 0x6942ca40018012 0x3654382710552 0x45348015002d))) (q (q (w 0x1fc12f84ca8027 0x562eb838b0322 0x9bc00e80c51189 0xc1400a814d132a) (w 0x288443c842505f2 0x1f74205867114e6 0x29e451387c9150e 0x24ec0f0800914ba)) (q (w 0x82c4be83cd0426 0x29a42eb838b08b6 0x4c50380170002 0x12042b24015947e) (w 0x64403f801d84be 0x453485d70716 0x20ec50d4057802e 0x346c4928631060a))))))) (q (q (q (q (q (q (w 0x102c69b8671116a 0x2a1402b814d1a62 0x24ec4be83cd002a 0x116c0f082130416) (w 0x2452e8a79144e 0x28fc0098a070716 0x5c0008a690bae 0x3241d68b46802b)) (q (w 0x18c417f83051076 0x346c492891f0c3a 0x102c69b88b50f12 0x25f400683cf03e2) (w 0x63c54281970416 0xcfc49d890901fe 0x254095856f02ba 0x289c2eb80150106))) (q (q (w 0x29a40048a5d14f2 0x281c00b838b0002 0x281a006ca3f0026 0xc2b0801309f6) (w 0x29cc239800d149e 0x74772401580f2 0x10b44be820b0316 0x4534807914e6)) (q (w 0x4c50380170716 0x297451f800d149e 0x3484698401d8012 0x4534801d029a) (w 0xc2b08013140e 0x297451f800d149e 0x57400a400d8012 0x297400b800d0106)))) (q (q (q (w 0x29a46988a3f0012 0x7141fd400d8002 0x25f40048a5d150e 0x5c3f58a0700fa) (w 0x1f54006800114d2 0x281a006c00114d2 0x29e4513803106a2 0x2a1c0018a3f002e)) (q (w 0x5aa009c00914ba 0x1f8454283d903ce 0x25f4543800914ba 0x453487eb140e) (w 0x4e0098a4e802b 0x7600a80010175 0x29743f090571509 0x1fac503800d0012))) (q (q (w 0xc6543800114d2 0x89c52d81130b29 0x82c0d484df0016 0x4dc48d85d70af2) (w 0x2c30686808017 0x742eb820f026e 0x29a42ae8009002e 0xc449d80130002)) (q (w 0x2a141e78a5d0626 0x1fac50380090fc2 0x1f54543800114d2 0x24ea005c00114d2) (w 0x364477240138062 0x35544ca818d0202 0x10846a582f905f6 0x247c44188091572))))) (q (q (q (q (w 0xf3c69b840b124a 0x1e2400a87eb140e 0x25c10987e1150a 0x289c54380130ab2) (w 0x340048a5d14f2 0x29a400b800b0bc2 0x453487d50002 0x2e11a806e8003)) (q (w 0x472006c27b12a9 0xea009c5670f1e 0x11cc7e940158bd2 0x2ae404c401780f6) (w 0x9e0138a62803b 0xc600080090689 0xc202bc66301ed 0x2400082f70ec6))) (q (q (w 0xc43f38a548063 0x2416a80090002 0x9400040318002 0xa3c11284da804b) (w 0x2b645108db70802 0x390c5e988d5029a 0x11cc32f82010a7a 0x1be1c680c11402)) (q (w 0xc0c3b283d717f9 0x3d7c17180f30e62 0x14e455c88d51246 0x22f45598c0b0a66) (w 0x5540f78ad117a6 0x11cc03789310652 0x280450189f5045a 0x197c3c480010182)))) (q (q (q (w 0x1be4ff80311416 0x1bc03cc03513f1 0x43e787e913f6 0x1fa40004025804a) (w 0x43f3802480df 0x240c1c682b0804b 0x22c40a686bd15b2 0x30e4623865f015a)) (q (w 0x27fc50087890afe 0x1f9c3f48a0b00d2 0xc2b081190f9e 0x3040048025000e) (w 0x30c2003c0310002 0x55c017862517a2 0xf3c101802d02a2 0x5c444586e2804b))) (q (q (w 0x1c2034c11520fe 0x1da038c47307ba 0x42b203bca2b14fa 0x109c61f8d7317ae) (w 0xacc43c88d5203a 0x53419e8a2105be 0x10ac08281150ffa 0x13b203ec65f0406)) (q (w 0x387c0708bd30026 0x11cc035807700fa 0x80c32f84e31482 0x29d453e8a2b12d6) (w 0x30400480030cd6 0xe3401887db000e 0xee401840138002 0x792009c013000e)))))) (q (q (q (q (q (w 0x220c491842912ba 0x2f4c2d388c51816 0xb408a810508f2 0x37cc31286e90f12) (w 0x197c2b48405079e 0x1ae5068a3b005b 0x4c536800919bd 0x1de00087cf0fce)) (q (w 0x28bc03b809101c1 0x11cc1ee83cf1502 0x3f3452984e31486 0x1f9c53682031936) (w 0x3040098a77000e 0x1de01880010f9e 0x235c41f871d0081 0x14e461887fd1836))) (q (q (w 0x9401781150c4a 0x24fa012c203079e 0x1b1c0258063098e 0x3f340d18a81145e) (w 0x11cc101833b0c4a 0xcec3128069079e 0x1dc0a88157004a 0x138c521847307ba)) (q (w 0xf3c7e6820314a6 0x28bc5368a771502 0x1f9c1c680131936 0x30411680070f9e) (w 0x96a003c0310002 0xabc00040138f9e 0xf34087801e804b 0x1f6c000401f8222)))) (q (q (q (w 0x1ff425184b4805f 0x2a0c0a8804189a6 0x189430a800b0052 0xbc53a8085079e) (w 0x1c101865f0856 0x3045378a1d0f66 0xa601280310002 0x30401487e714c5)) (q (w 0x10c07340298002 0xa401a8a388097 0x1a014c0010182 0x18e01480311b06) (w 0x4031806f00e5 0x7e00f809280c7 0x10f47888ab5191d 0x1c3c38a8d9680d3))) (q (q (w 0x1c400f40738e1a 0x80c32f806900e6 0x13ac438401f8db6 0x22544408c8f096a) (w 0x317c0bd88271052 0x19a423986db00f6 0x2e46a140698cde 0x4441e687130016)) (q (w 0x1554007407180f6 0x1c400e887a80e7 0x2dc0a88157058e 0x7c334866f00d2) (w 0x544038401d879e 0x742158aa70156 0x7600f847300f6 0x2f7464785411b41))))) (q (q (q (q (w 0x19a43378099122a 0x107a034c4730db6 0x119c54d80df080a 0x2ae44918e410e06) (w 0x22f4605888310a2 0x1b6c55b85a7118a 0x1c63c483cf08e6 0x2a2c04c876f171d)) (q (w 0x24b203bc3cf215a 0x3e449180df08ce 0x302c44188511012 0x1f61e788c5117a) (w 0x1ccc1a68b1b1c4d 0x1f454580770ede 0x1b6c03d815702de 0x1c40fb83cf003e))) (q (q (w 0x740fb81ff00d2 0x4017866b079e 0x18c00f807b0af2 0x7601880070052) (w 0x1a600087e71431 0x1a400e87e714c9 0x40038063003e 0x1e200ec0290062)) (q (w 0x18e000801d0fd2 0x134c11887331595 0x2a0c3fe885b08f2 0x55c20484050c4a) (w 0x37cc374800b02a2 0x29041e7806b0ad2 0x102034c65f0406 0x5440ab86251506)))) (q (q (q (w 0xb46f986e90016 0x2e32f8203079e 0x1c017803500d1 0x18c018801d0052) (w 0xb601a8a0c8053 0x1f6c48f8ab90b0d 0x197c01680291b2e 0x400e87e90062)) (q (w 0xd43f38a368053 0x400e8029005b 0xa63ef8750803b 0x1bc4fd80bd0fa5) (w 0x401284730052 0x1a0c004801d0062 0x7c5f68026804b 0x40608009004a))) (q (q (w 0x1a0c00e80070062 0xf5c3fd88a8803f 0x14277853f0792 0x2c4410087350e66) (w 0x188405687891842 0xc2b08119009a 0x8c50089f513f6 0x743d980c10012)) (q (w 0x7c3f480310cbe 0x2c77140058002 0x292400f8a4b1422 0x80c045801d0182) (w 0xc400280070cbe 0x349400040058002 0x377c001400b800a 0x740468000803f)))))))) (q (q (q (q (q (q (q (w 0x2c018801f000a 0x2e3e78a0a800b 0x7600280010fd2 0xbc567808714e9) (w 0x19847e788211566 0x80c003803102aa 0x3045378a1d003a 0x1c0188d830002)) (q (w 0x140408000800f 0x96c5294007800e 0x1ba2003c005000e 0x1f3c003401f8cae) (w 0x10bc00040078002 0xc40018fcd000a 0x43e78007003a 0x1e1968962800b))) (q (q (w 0x400ec7e91295 0x12240008781000a 0xe4a011c0050002 0x1d8c00280010dea) (w 0x1a011c023005e 0x40118a530dea 0x1e00087cf000a 0x11d4011c7e70001)) (q (w 0x1e0048005000e 0x3d3c3d182e3083d 0x2ae46b889230976 0x2fe43c488bd1816) (w 0x158400087cf18ea 0x1400680030c42 0x29da012c0070012 0x92013c7cf0ec6)))) (q (q (q (w 0x3400082af08e6 0x9a012c009000a 0x3400180010182 0x1c0128009000a) (w 0x9431085610fea 0x24002800d0006 0x1f9c23a4025800e 0x40048005004a)) (q (w 0x18840e38a96804b 0x2544380802308ea 0x401287e91296 0x1400680070006) (w 0x3c9449340278012 0xa60138001004a 0x940008bcf1ced 0x140068003079e))) (q (q (w 0xa43e780070012 0x34013838f0002 0x60118009000a 0x20746fb854f10e1) (w 0x2cfa002c1fd20ba 0x192c2cf40078a36 0x8e33984448013 0x114a012c62b0c32)) (q (w 0x1894630402783da 0xbe31884f68053 0xbb2018ce2b00a5 0x1492002c0050786) (w 0x40cc1c4404182ca 0x131400480450002 0xdc2e2856b15f2 0xfdc76340098002))))) (q (q (q (q (w 0x1f6c51f40458002 0x29cc2058066809b 0x25f41df800111f6 0x1343ed8b41053e) (w 0x1042026c00105fa 0x413d804d027a 0x2f6c27e836480a7 0x177481987c70346)) (q (w 0x4f42bc804d00a6 0x8f2026c00104f6 0x13429485d70c8a 0xdc0048f990002) (w 0x39a004c0010056 0x13042a68bc50262 0xde0008337066a 0x1c840038355216d))) (q (q (w 0x2b4c02240078002 0x44124404d8c9e 0x14e19b83830a02 0x454285c30076) (w 0x18e0a286ca8077 0x19e01d80091a3d 0xc6c29982110ec9 0x6ac3a48667180e)) (q (w 0x1ab43c3879712de 0x190404e836308c6 0x2cd41fb821b008a 0x19c50382030c9e) (w 0x1b6c3e48a870e42 0x28fc01d800714e6 0x419b8037006a 0x84429980c2808b)))) (q (q (q (w 0x1e5c2318c0712de 0x1ec46cf87870f2a 0x1a63e48a870e42 0xa6439a8153211d) (w 0x18443ac8c1d0212 0x102c047893b00d2 0x29e400482170cce 0x1a0c01b807b144e)) (q (w 0x28fc0338a070406 0x29cc3e48a87006a 0xb4c022897d000e 0x1a6000803b066e) (w 0x6440e905d0009 0x213444088df0a2e 0x20a44158b7b15b2 0x1636d8821104e))) (q (q (w 0x54c60e82df1b29 0xefc10186670816 0x5f46af810100d2 0x1144be8005198e) (w 0x1f240038a8714e6 0x1ec5138a790076 0x19c5038203006e 0xec5898035147e)) (q (w 0x1c2e18052800f 0xec01c8001006e 0xc4411d8a28800f 0x2f140ce83e30262) (w 0xcd416d854d0902 0x2a140008243066e 0x459a804c8033 0x36ec3c88cdc806f)))))) (q (q (q (q (q (w 0x5f466b8c49211e 0x220c41583d120be 0x3bc081881b11be 0x289c53c865f0856) (w 0x25f47bb820300f6 0xd451f8721006e 0x257c01a86830bda 0x2a140038a5d0012)) (q (w 0x2a145898019140e 0x1c6200cca850072 0xb6c2a6825d04be 0x8b41cb8243066e) (w 0x3d201bc0190002 0x258400382f71b06 0x30453a866b0012 0x62003c0370032))) (q (q (w 0xd82003c0070fb6 0x18a004c2bd0262 0x400440198002 0x16fc0188cf68013) (w 0x409e80408063 0x8740fc89f0806f 0x412f8335051a 0x39c01dc4810073)) (q (w 0xcdc19a8bc50012 0x106000824305b6 0x640b3816901cd 0x1a018c5bf0062) (w 0x2a1c14f83bf02d6 0x29740158a070036 0x257c09e810b006e 0xec51440378002)))) (q (q (q (w 0xcd416d8009178a 0x11600083370486 0x3f2026c6671c41 0xa41e2883101da) (w 0x106c02686250c2a 0x14e3c486670816 0x1e2402b8a2714f2 0x28fc00d88fb14e6)) (q (w 0xd40188a69000e 0xf5402640638002 0x29a400d878900c6 0x40038a5d0062) (w 0x205c03687fe80c7 0x3ac0a981d5110e 0x21f443f86650052 0x2241b7802104d6))) (q (q (w 0x1032010c53d21b6 0x48c0dd8549019e 0xa60008b35101e 0x340c17881b5036d) (w 0x302451480a106f6 0x24ec10880cd0052 0x1d41df87470042 0x29e4003833906c6)) (q (w 0x1140b68a3f144e 0xd401b803114d2 0xcdc04e81930036 0x24aa010c001166a) (w 0xe8c5098dad20b2 0x225c58e887f140a 0x93c13a884f109a 0x8bc1258c0906f6))))) (q (q (q (q (w 0x1ec5138a790042 0x29cc51f80450db6 0x6c01a803711f6 0x64c003803114d2) (w 0x459a8337013a 0xa6459c87088043 0xa1c1d28dd90caa 0x107419b819307fa)) (q (w 0x40b480430036 0x376c86e896e8053 0x14429985490aaa 0x5a4014832305a2) (w 0x6c03d8a2714f2 0x41b7893b12fa 0x10e46f83948053 0xe4441585df05f6))) (q (q (w 0xdec1d2814d1abe 0xcdc3d0819307fa 0x146000801b083a 0x14ac86084d520c5) (w 0x307432a85bd07d2 0x6c19b837b0802 0x1d546e740678002 0x11a47c38b850b5e)) (q (w 0x19c604836b0032 0x9a402887250646 0x29e43d08d0d0052 0x23ec53986db144e) (w 0x18a41b7893b0ad6 0x28fc003897d07aa 0x85c01a8a69008a 0xdc0b680310042)))) (q (q (q (w 0x10a00cc001083a 0x20ac2ef84070806 0x18a41ea817d1a86 0xcdc00c83628053) (w 0x844be80290202 0x1ec0188a690036 0xd451f8037008a 0x40038a79144e)) (q (w 0xe8c50984448033 0x225c58e87ab140a 0x9d4424884f1572 0x64c604837b049e) (w 0x8bc123824b0e2e 0x1ec19b8a270032 0x29cc51f80450db6 0x6c01a803711f6))) (q (q (w 0x844be862907aa 0x40188a69000e 0x2f1460485748033 0x25f401480190202) (w 0x1c0318a870042 0x1ec19b8a2714f2 0xc45348a3f008a 0x107401a803714ba)) (q (w 0x302200cc0010036 0xdf45f28fe7178a 0xcdc52e8019140e 0x32ac53940198002) (w 0xdc022807b11f6 0x401a8a3f0032 0xdc07d80448043 0xd451f801908e6))))))) (q (q (q (q (q (q (w 0x34c400088fb14e6 0x2082010c02114d2 0x360c0f18a690942 0x845038a3d12fa) (w 0x28fc022807b0032 0xdc47d8a73006a 0x6a402940198002 0x15c02f80528043)) (q (w 0x258c23987890cbe 0x3b2c2e6895b12b2 0x3040038579129a 0x1bd45e487cf0f02) (w 0xa6000801b0032 0xb6c004803901cd 0xe0c19b8bc50486 0x82004c0010032))) (q (q (w 0x41368a150036 0x843a0804c8043 0x298452b878900ae 0x86000801b146a) (w 0x2cd41af83bf1c59 0x41a018c001066e 0x4942008e57029a 0x34e44b88cdd0c52)) (q (w 0x4c3c4865f0062 0xa4010801b0f42 0x1fa43e786f51222 0x640608383006a) (w 0x846c18001000e 0x1bd448880090052 0xe0c01a87e90f9e 0x400380190182)))) (q (q (q (w 0x133c29c80608027 0x55432f8ea71abe 0x4c50e8a3914ee 0x1c00d80290042) (w 0x1f3c3f480350182 0x1bd400483831222 0x2802003c0010032 0x27f400e89271b06)) (q (w 0x1fa44888009000e 0x1e0406080350dea 0x1e00080190706 0x27fc23a801714c5) (w 0xb44888a6d14aa 0x1bd43f487cf0fce 0x10400c83830182 0x122003c001000e))) (q (q (w 0x40409c81290096 0x31e40b040098002 0x4e0008b0f1572 0x14a00bc75f06b9) (w 0xc17b40198c52 0x86000835e803b 0xcda014c00106f9 0x4123402d8002)) (q (w 0xd600086fa8063 0x228201bc00107ed 0x408340418002 0x116000814e8087) (w 0x61a024c00100c9 0x40ce404b8002 0x14600089c0809b 0xa8a029c0011389))))) (q (q (q (q (w 0x44e8405f8002 0x18e00088be80c3 0x2d5a032c0011681 0x45b640678002) (w 0x1ae0008c1080d3 0x7aa036c0010215 0x42ba406f8002 0x1de00088fa80e3)) (q (w 0x2a4203cc00101e1 0x409f407d8002 0x20e000812c80ff 0xe02042c0011315) (w 0x41c140878002 0x22e00081428113 0x90a046c0010511 0x401540918002))) (q (q (w 0x6e000801a8057 0xcd2049c0010481 0x41cd40958002 0x26600082da812f) (w 0x12ba04dc0010a99 0x4249409d8002 0x28600084c0813f 0x732051c00104a9)) (q (w 0x420a40a78002 0x2ae46e680128003 0x1c00a40138f12 0x2b63f38a3e8157) (w 0x2c64b5801d0e99 0x2ce0c0834112ad 0x1c4a9803b0109 0x25404d80990122)))) (q (q (q (w 0x964240825c810b 0xb403e80b5809a 0x2de04c80950122 0xb400380b514a1) (w 0x2e604c80950122 0x24401680b51509 0x2bf205fc099012a 0x29ac4bf8ded0816)) (q (w 0x326c12c804d008a 0x604116825d0f9e 0x254048802d017e 0x2c405c80b70132) (w 0x39a026c0070172 0x2540488063012e 0x2de050895f012f 0x1f3c059804f12c5))) (q (q (w 0x25c034862f016e 0x21404a809b0142 0xec04b40b3809a 0xee04c809112be) (w 0x1f3c46188650029 0xe404b80690fce 0x342b0803b045a 0x24400380850166)) (q (w 0x25404d81010132 0x2a540274015809a 0x6043e78a4714a6 0x1fc0d48007149e) (w 0x26c04884810072 0x10a01dc099012a 0x4942008e57029a 0x294c54a865f1a4e)))))) (q (q (q (q (q (w 0x293c3f387cf148e 0x1fc0d4803b148a 0x24400384810072 0x6c04c80950136) (w 0x439c0f2403b809a 0x66c0cc842502f6 0x17ec64881d1039e 0x38140d7851109e2)) (q (w 0x208c46b88370542 0x98c25f839910f6 0x289c534897d0c42 0x6c04d8101077e) (w 0x9b4026803b002a 0x97412c80450b3a 0xb404a80910902 0x5c04f40698132))) (q (q (w 0x59c0a4803f0066 0x16c03a83af0086 0x1140348e9b0f9e 0x1c240825d04b2) (w 0x2640488077005a 0x540b680950136 0x30ec054893a802f 0xdd460485810816)) (q (w 0x23403a83a5075e 0x2cac2c2844d005e 0xe6448a891f106e 0xefc60c8013097e) (w 0x289c00d809b0202 0x25f4317807714e6 0x120412e8259008a 0x26401680950122)))) (q (q (q (w 0x13400b81811a62 0x433c53440178076 0x303a019ca5d005f 0x2cac6bc8eb7014a) (w 0x196425f891509e2 0x28544ba8c190a22 0x188455e8c2704da 0x40404c83bf061e)) (q (w 0x5400d80950136 0x1343c480170076 0xfc02e8a54807f 0x2ac24b809b0202) (w 0x97412c804502da 0x5401d80170066 0xb404a8091009a 0x111201fc0990902))) (q (q (w 0x245c27887ab058a 0x235c5bb865d06fe 0x15f400f83db097e 0x29840cf898104c6) (w 0x11401f8a2f14da 0xcc3e7825d04b2 0x24401680070902 0x26c0808099077e)) (q (w 0x5c026801b012a 0x39a00ac0150076 0x26c01680610106 0x230c698401f812a) (w 0x120401c801f12fa 0x2640488a5d0ac2 0x13404a809b0202 0x1f9c01d8017002a))))) (q (q (q (q (w 0x9641464015802a 0x120400bc3270096 0x254048800713f6 0x2822019c0150132) (w 0x24401680a3016a 0xee00a8099012a 0x5404c80a3140d 0x1f3c6fa8a0a807f)) (q (w 0xefc4ff8cc3007e 0x25b431780971296 0x26405180a1003e 0xee019803b002a) (w 0x28c01d8181140d 0x5a01dc0150132 0xc3c5054017812a 0x11600b8a068087))) (q (q (w 0x252c66187cf0085 0x5c4fe89ff007e 0x120401c8097003e 0x26c08080990122) (w 0xec0198015012a 0x12043f38044802f 0x5c00a80990122 0x1c7c28a50802b)) (q (w 0x7e0038a4e802f 0x1e2402b8019009d 0x1f3c3f38a53148e 0x28442ce826d0036) (w 0x28cc00b80771492 0x1c00f80891d36 0x40431189be802f 0x4038897d0802)))) (q (q (q (w 0x18c043899500ca 0x107453480170036 0x18443a481aa8033 0x19440538759001e) (w 0xc1c3b2893b0e62 0x1c8400d801505f2 0x37ac333840b0dee 0x30f2007c037015e)) (q (w 0x1ccc4438b1d1aba 0x2f644dd887d1102 0xce2058d410cce 0xcc0078afd12f9) (w 0x6c00a840b0cce 0x289c00b859d04da 0x257c534807714e6 0x41445fa400f8032))) (q (q (w 0xd645e1882b02a6 0x3cc1d4841b124a 0x138421186670f22 0xde2058a27147e) (w 0xdc013800500bd 0xb7c82f84230602 0x289c20584e10066 0x540078a3f00f6)) (q (w 0x29cc2ce826d0036 0x644af8a6900ee 0x2a12002c017150a 0x1606880051eee) (w 0x109a007c08b00e1 0xed46ae8dad0576 0x22c75e897c8033 0x265400080710802))))))))) (q (q (q (q (q (q (w 0x6c20e8063010e 0x12013c005002e 0xde53480170466 0xe616680cb0559) (w 0x155c308862f12fa 0x25f431d80388077 0x6c01d8baf07aa 0x75c2ab8017000a)) (q (w 0x35846ae40398dee 0x337201dcc491876 0xec1e28c2d0046 0x289c2ce826d0036) (w 0x257c03b8a730f12 0x5418082fb004e 0x5c00286190c56 0x383c03582528047))) (q (q (w 0x2dd41a7884d022e 0x35742278823104e 0x20f400a807b0076 0xf146e4803f9892) (w 0xe451f8023175e 0xbec18083071276 0x5c2ce826d0036 0x1403b8a73144e)) (q (w 0xdc00a802712be 0x10e6ae8ff28047 0x10c6fc8d8714cd 0x1cd43998ab9110e) (w 0x109c290887b10fa 0x1674136801b0046 0x143c48a27002e 0x9c4af807714e6)))) (q (q (q (w 0xe2011c40b002a 0x8c36d8a3f0816 0xdc00a807714e6 0x13a45388a9a8073) (w 0x1ccc0238ad9110e 0x14840a6887910fa 0x9b400d8bff084e 0x1e2451380170b3a)) (q (w 0x28fc013895f000a 0x1dc53980230db6 0xe449d8307006e 0x1ca011c40b002a) (w 0x21ea013c0e30a92 0x24ec183842504c6 0xf540fc82d1004e 0x16402a897d0082))) (q (q (w 0x4040458031181a 0x24c106806701ce 0x2654000809d00da 0x540168063010e) (w 0x2a1c00b801b083a 0x9e0028a690046 0x237c1bf8b2911cd 0x208c4158b0f1572)) (q (w 0x31244448d5d0063 0xc0417d86211b92 0x188457f88f1060e 0x9b400d8015006f) (w 0x289c00280170b3a 0x2ca46ae84948073 0x2c741bf868f0a22 0x22045878ab9110e))))) (q (q (q (q (w 0xe47e4887b10fa 0x6c00a802712be 0x1884513859d04da 0x9e00b800514d2) (w 0x1674136801b006d 0x540028a69144e 0x9c200800112be 0x38247d84039802e)) (q (w 0x20ac46f837f0746 0x316200ccd690032 0x22044438b1d10d6 0x100c310801910fa) (w 0xdcc45780308033 0x188421483d301fa 0x1444362403191e2 0x2c741bf868f0746))) (q (q (w 0x21ec4408b0f1572 0x23c420380190062 0x44af80390c42 0x5453480270802) (w 0x142ce826d0036 0x2a1c3ea8a27002e 0x8cc4ab40018046 0x5c3e78f2312c6)) (q (w 0x43ed807d0002 0x6e4299902c800b 0x40403c805900aa 0x846c080e70292) (w 0x3a4c49e83bf0092 0xcc270808f05f2 0x29d43358a410cce 0x1c3ed8c9b1456)))) (q (q (q (w 0x9b400d8077005a 0x22474d80110b3a 0x140b680170002 0x18ac01f4011802a) (w 0x29b451b803b0db6 0x6c03b803714c6 0x4400280171d36 0xbec00080890f9e)) (q (w 0x16741368dc90602 0x8cc5174019802a 0x9461640239432 0x641e28baf19ba) (w 0xdc53687890816 0x1674136801b0602 0x1f3c0118015000a 0x6600b80010022))) (q (q (w 0x29b439987890a41 0x963108ff314c6 0x8bc03d86db04f1 0x14240098a63146e) (w 0x22474d801700ee 0x29b2009c0150002 0x4a013ca4311e2 0x221c58e8d5d004a)) (q (w 0x21ec43e888117de 0x64013840b17b2 0x1dc3e786f50046 0x3a6c2ce826d0036) (w 0x1400b80010112 0x43f38011002a 0x1c3a6896a8003 0xf1c1ff40058002)))))) (q (q (q (q (q (w 0x1c69b8923163a 0x11d400686610036 0x40403640118002 0x293c4af83db150e) (w 0x6c00380050022 0x400684750cc2 0xefc0a68e6e8023 0x3874080802100e2)) (q (w 0x122400185610c42 0x11d433080110112 0x6c20e802d000e 0x82008c001001a) (w 0x5ac4be83bf0116 0x21c00d802d038a 0x4006801f12be 0x4e00880051a62))) (q (q (w 0x29bc4ac8eaf0011 0x11cc2378b0f0042 0xefc1e983c505f6 0x5ac69d84fb123e) (w 0x6c03b802d1a6e 0xc2b08015129a 0x440448ac3015a 0x1c2448001001a)) (q (w 0x247908be68013 0x2972004c0110026 0x145278ddf0002 0x2ea002c009000e) (w 0x293c52e8a870af6 0x240008007000a 0x20ac5ea803c800b 0x301449289210c4a)))) (q (q (q (w 0x1f9c3c48d3d148e 0x292452286711dc6 0x6c03b80071496 0x102c00280090002) (w 0x295401b8032801b 0x9b450a8a570fce 0x54004801b00ee 0x14000800d003a)) (q (w 0x4006801d1bbe 0x3392006c0050012 0x15ec0404011800e 0x4400082d50012) (w 0x82000c005001a 0x18846138101077e 0x1e24016865f061e 0xac50340038006))) (q (q (w 0x37d2002c95f0002 0xefc01a8a85062a 0x5a4604805100c2 0x1bc01481ef00a6) (w 0x1c5038a5d14d2 0x260028001005a 0x26004800118d1 0x1c527802f0161)) (q (w 0x31a4004859d000a 0x3d6c50340058002 0x107a002c0050002 0xe9c16182e70962) (w 0x3cf46028ad917ba 0x235446c8df51e8a 0x1e2428481ef0cce 0x282405e89ff1296))))) (q (q (w 0x27ec3ed87e71e46 0x3a6c4fc86db000e 0x280400a80050112 0x44fe80770002) (w 0x2600080050016 0x17440318907001d 0x27fc2bd80031296 0x2400280890fce)) (w 0x2c000800713f6 0x143f48001000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h91 h114 h120 h122 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2614020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z795,Z4072,Z795,Z795⟩,Z1553,(R u101 Z2310 101)⟩,⟨⟨Z174,Z3618,Z174,Z174⟩,⟨Z1019,Z4160,Z1019,Z1019⟩,Z1797,(R Z2434 u79 79)⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,Z1193,(R u101 Z1934 101),(R u120 Z2690 120)⟩,⟨⟨Z595,Z3960,Z595,Z595⟩,(R u91 Z1423 91),(R (R Z2141 u44 44) u58 58),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4092,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R (R Z1628 u28 28) u64 64),Z2341⟩,⟨⟨Z191,Z3666,Z191,Z191⟩,(R u21 Z1057 21),Z1830,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z479,Z3883,Z479,Z479⟩,(R u120 Z1223 120),(R u101 Z1985 101),(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨Z650,Z3998,Z650,Z650⟩,Z1440,(R (R Z2191 u44 44) u59 59),Z3158⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z923,Z4112,Z923,Z923⟩,(R u37 (R u1 Z1677 1) 37),Z2365⟩,⟨⟨(R Z296 u69 69),Z3721,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1083 21),Z1865,(R Z2616 u59 59)⟩,⟨⟨Z503,Z3918,Z503,Z503⟩,(R u121 Z1280 121),(R Z2035 u56 56),(R u120 Z2838 120)⟩,⟨⟨Z719,Z4019,Z719,Z719⟩,Z1501,Z2251,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3546,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z971 91),Z4132,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u114 Z1754 114),(R u15 Z2389 15)⟩,⟨⟨Z401,Z3784,Z401,Z401⟩,(R u21 Z1133 21),(R u101 Z1896 101),(R u120 (R u114 Z2674 114) 120)⟩,⟨⟨(R u91 Z546 91),Z3938,(R u91 Z546 91),(R u91 Z546 91)⟩,(R Z1338 u122 122),(R u57 Z2067 57),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z777,Z4038,Z777,Z777⟩,Z1532,Z2267,(R u128 (R u120 Z3304 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3339,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z815,Z4077,Z815,Z815⟩,Z1562,(R u101 Z2317 101)⟩,⟨⟨Z178,Z3639,Z178,Z178⟩,⟨Z1029,Z4167,Z1029,Z1029⟩,Z1801,Z2444⟩,⟨⟨Z465,Z3861,Z465,Z465⟩,(R Z1205 u56 56),(R u101 Z1939 101),Z2700⟩,⟨⟨Z606,Z3984,Z606,Z606⟩,(R u91 Z1427 91),Z2145,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3437,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4098 u60 60),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R (R Z1632 u28 28) u64 64),Z2345⟩,⟨⟨Z261,Z3689,Z261,Z261⟩,(R u85 Z1062 85),(R Z1839 u44 44),(R u114 Z2574 114)⟩,⟨⟨Z488,Z3896,Z488,Z488⟩,(R u120 Z1227 120),(R u101 Z1996 101),(R u120 Z2794 120)⟩,⟨⟨Z671,Z4004,Z671,Z671⟩,(R u21 Z1455 21),Z2198,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3509,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u114 Z928 114),Z4117,(R u114 Z928 114),(R u114 Z928 114)⟩,(R u101 (R u65 Z1703 65) 101),Z2370⟩,⟨⟨(R u15 Z309 15),Z3739,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1104 85),Z1869,Z2630⟩,⟨⟨Z507,Z3923,Z507,Z507⟩,(R Z1309 u28 28),(R u120 Z2047 120),(R u120 Z2842 120)⟩,⟨⟨Z723,Z4023,Z723,Z723⟩,Z1507,Z2255,(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨Z150,Z3564,Z150,Z150⟩,⟨Z985,(R Z4138 u60 60),Z985,Z985⟩,(R u114 Z1758 114),Z2394⟩,⟨⟨Z405,Z3792,Z405,Z405⟩,(R u21 Z1145 21),Z1905,(R u120 Z2678 120)⟩,⟨⟨(R u91 Z558 91),Z3943,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1372 91),(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨⟨(R u15 Z781 15),Z4043,(R u15 Z781 15),(R u15 Z781 15)⟩,Z1538,Z2271,(R u128 (R u120 Z3308 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z820,Z4081,Z820,Z820⟩,(R u91 Z1580 91),Z2329⟩,⟨⟨Z182,Z3653,Z182,Z182⟩,Z1039,Z1813,(R Z2459 u64 64)⟩,⟨⟨Z471,Z3874,Z471,Z471⟩,(R u120 Z1215 120),(R u37 Z1960 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z615,Z3990,Z615,Z615⟩,Z1432,Z2161,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3449,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z894,Z4102,Z894,Z894⟩,(R u128 Z1642 128),Z2349⟩,⟨⟨Z284,Z3707,Z284,Z284⟩,(R u85 Z1068 85),(R Z1844 u44 44),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z495,Z3903,Z495,Z495⟩,(R u57 Z1242 57),(R u101 Z2000 101),Z2806⟩,⟨⟨Z697,Z4008,Z697,Z697⟩,(R u85 Z1481 85),Z2205,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3515,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z943,Z4122,Z943,Z943⟩,Z1727,Z2375⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3749,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1110 85),(R u37 Z1879 37),(R Z2642 u123 123)⟩,⟨⟨Z516,Z3928,Z516,Z516⟩,(R Z1313 u58 58),(R u120 Z2051 120),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u15 Z740 15),Z4028,(R u15 Z740 15),(R u15 Z740 15)⟩,Z1514,Z2259,(R u128 Z3296 128)⟩⟩,⟨⟨⟨Z156,Z3589,Z156,Z156⟩,⟨(R Z1011 u28 28),Z4149,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1771,(R u15 Z2401 15)⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1167 85),(R u37 Z1909 37),Z2682⟩,⟨⟨Z567,Z3949,Z567,Z567⟩,(R u91 Z1384 91),(R u121 Z2102 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u15 Z785 15),Z4048,(R u15 Z785 15),(R u15 Z785 15)⟩,Z1542,Z2276,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3399,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z827 u79 79),Z4085,(R Z827 u79 79),(R Z827 u79 79)⟩,(R u91 Z1597 91),Z2335⟩,⟨⟨Z186,Z3660,Z186,Z186⟩,(R u21 Z1045 21),Z1821,(R u128 Z2478 128)⟩,⟨⟨Z475,Z3879,Z475,Z475⟩,Z1219,(R u37 Z1970 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u15 Z619 15),Z3994,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1436,(R Z2168 u122 122),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z908 u50 50),Z4107,(R Z908 u50 50),(R Z908 u50 50)⟩,Z1653,Z2356⟩,⟨⟨Z289,Z3715,Z289,Z289⟩,(R u21 Z1077 21),Z1851,Z2594⟩,⟨⟨Z499,Z3912,Z499,Z499⟩,(R u121 Z1268 121),Z2022,Z2826⟩,⟨⟨Z708,Z4014,Z708,Z708⟩,(R u85 Z1490 85),(R Z2220 u123 123),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3522,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z967 91),Z4127,(R u91 Z967 91),(R u91 Z967 91)⟩,Z1749,Z2385⟩,⟨⟨Z391,Z3760,Z391,Z391⟩,Z1129,(R u101 Z1891 101),Z2647⟩,⟨⟨(R u15 Z525 15),Z3933,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1328,Z2055,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u15 Z746 15),Z4033,(R u15 Z746 15),(R u15 Z746 15)⟩,Z1519,Z2263,(R u128 Z3300 128)⟩⟩,⟨⟨⟨Z160,Z3614,Z160,Z160⟩,⟨(R Z1015 u28 28),(R Z4156 u60 60),(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1782,Z2414⟩,⟨⟨(R u65 Z446 65),Z3821,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1182,(R u37 Z1913 37),(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3955,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R u91 Z1392 91) u123 123),Z2117,(R u121 Z2942 121)⟩,⟨⟨Z790,Z4067,Z790,Z790⟩,Z1546,(R u37 Z2287 37),Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3331,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z796,Z4073,Z796,Z796⟩,(R u15 Z1556 15),(R u101 Z2311 101)⟩,⟨⟨Z175,Z3619,Z175,Z175⟩,⟨Z1022,Z4161,Z1022,Z1022⟩,Z1798,Z2435⟩,⟨⟨Z460,Z3833,Z460,Z460⟩,Z1194,(R u101 Z1936 101),(R u120 Z2691 120)⟩,⟨⟨Z598,Z3981,Z598,Z598⟩,(R u91 Z1424 91),(R Z2142 u58 58),(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4093,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R (R Z1629 u28 28) u64 64),Z2342⟩,⟨⟨Z247,Z3668,Z247,Z247⟩,(R u21 (R Z1059 u5 5) 21),Z1831,(R u114 Z2570 114)⟩,⟨⟨Z481,Z3885,Z481,Z481⟩,(R u120 Z1224 120),(R u101 Z1986 101),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨Z651,Z3999,Z651,Z651⟩,Z1446,(R (R Z2193 u44 44) u59 59),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z88,Z3505,Z88,Z88⟩,⟨(R u114 Z924 114),Z4113,(R u114 Z924 114),(R u114 Z924 114)⟩,(R u37 (R u1 Z1678 1) 37),Z2366⟩,⟨⟨(R Z298 u69 69),Z3722,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1085 21),Z1866,(R Z2618 u59 59)⟩,⟨⟨Z504,Z3920,Z504,Z504⟩,Z1288,Z2042,(R u120 Z2839 120)⟩,⟨⟨Z720,Z4020,Z720,Z720⟩,Z1503,Z2252,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z141,Z3551,Z141,Z141⟩,⟨(R u91 Z979 91),Z4134,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u114 Z1755 114),Z2390⟩,⟨⟨Z402,Z3786,Z402,Z402⟩,(R u21 Z1140 21),(R u101 Z1898 101),(R u114 Z2675 114)⟩,⟨⟨Z547,Z3939,Z547,Z547⟩,(R Z1339 u122 122),(R u57 Z2070 57),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u15 Z778 15),Z4039,(R u15 Z778 15),(R u15 Z778 15)⟩,Z1533,Z2268,(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3340,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z816,Z4078,Z816,Z816⟩,(R u15 Z1563 15),(R u101 Z2320 101)⟩,⟨⟨Z179,Z3641,Z179,Z179⟩,Z1036,Z1808,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z466,Z3866,Z466,Z466⟩,(R Z1206 u56 56),Z1957,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z612,Z3987,Z612,Z612⟩,(R u91 Z1428 91),Z2152,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3439,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4099,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u128 Z1636 128),Z2346⟩,⟨⟨Z262,Z3690,Z262,Z262⟩,(R u85 Z1064 85),(R Z1840 u44 44),(R u114 Z2577 114)⟩,⟨⟨Z489,Z3898,Z489,Z489⟩,(R u120 Z1228 120),(R u101 Z1997 101),(R u120 Z2795 120)⟩,⟨⟨Z678,Z4005,Z678,Z678⟩,(R u21 Z1461 21),Z2200,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3510,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u114 Z929 114),Z4118,(R u114 Z929 114),(R u114 Z929 114)⟩,(R u101 (R u65 Z1704 65) 101),Z2372⟩,⟨⟨(R Z323 u5 5),Z3742,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1107 85),Z1870,Z2636⟩,⟨⟨Z510,Z3925,Z510,Z510⟩,(R (R Z1310 u28 28) u58 58),Z2048,Z2849⟩,⟨⟨(R u15 Z730 15),Z4024,(R u15 Z730 15),(R u15 Z730 15)⟩,Z1511,Z2256,(R u128 Z3293 128)⟩⟩,⟨⟨⟨Z151,Z3566,Z151,Z151⟩,⟨Z989,Z4139,Z989,Z989⟩,Z1760,(R u15 Z2395 15)⟩,⟨⟨(R u1 Z408 1),Z3800,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1156 85),(R u37 Z1906 37),(R u120 Z2679 120)⟩,⟨⟨(R Z560 u79 79),Z3944,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u91 Z1373 91),(R u121 Z2093 121),(R u57 Z2925 57)⟩,⟨⟨(R u15 Z782 15),Z4044,(R u15 Z782 15),(R u15 Z782 15)⟩,Z1539,Z2272,(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z821,Z4082,Z821,Z821⟩,(R u91 Z1584 91),Z2330⟩,⟨⟨Z183,Z3654,Z183,Z183⟩,Z1040,Z1814,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,Z1216,(R u37 Z1961 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z616,Z3991,Z616,Z616⟩,Z1433,(R Z2164 u122 122),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z895,Z4103,Z895,Z895⟩,(R u128 Z1645 128),Z2351⟩,⟨⟨Z285,Z3708,Z285,Z285⟩,(R u85 Z1069 85),Z1845,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z496,Z3905,Z496,Z496⟩,(R u57 Z1245 57),Z2011,Z2823⟩,⟨⟨Z699,(R Z4011 u60 60),Z699,Z699⟩,(R u85 Z1482 85),Z2214,Z3211⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3517,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z946,Z4123,Z946,Z946⟩,(R Z1735 u50 50),Z2379⟩,⟨⟨Z353,Z3756,Z353,Z353⟩,(R u85 Z1111 85),(R u37 (R Z1888 u5 5) 37),(R Z2644 u123 123)⟩,⟨⟨(R u15 Z517 15),Z3929,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1314 u28 28) u58 58),Z2052,(R u120 Z2889 120)⟩,⟨⟨(R u15 Z741 15),Z4029,(R u15 Z741 15),(R u15 Z741 15)⟩,Z1515,Z2260,(R u128 Z3297 128)⟩⟩,⟨⟨⟨Z157,Z3591,Z157,Z157⟩,⟨Z1012,(R Z4151 u60 60),Z1012,Z1012⟩,Z1773,(R u15 Z2402 15)⟩,⟨⟨(R u65 Z440 65),Z3816,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1168 85),(R u37 Z1910 37),Z2683⟩,⟨⟨(R Z586 u28 28),Z3950,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R u91 Z1389 91) u123 123),(R u121 Z2106 121),(R u121 Z2939 121)⟩,⟨⟨(R u15 Z786 15),Z4049,(R u15 Z786 15),(R u15 Z786 15)⟩,Z1543,(R u37 Z2278 37),Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3412,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z828 u79 79),Z4086,(R Z828 u79 79),(R Z828 u79 79)⟩,(R Z1603 u79 79),Z2336⟩,⟨⟨Z187,Z3661,Z187,Z187⟩,(R u21 Z1046 21),Z1822,(R u128 Z2481 128)⟩,⟨⟨Z476,Z3880,Z476,Z476⟩,Z1220,(R u37 Z1972 37),Z2753⟩,⟨⟨(R u15 Z621 15),Z3995,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1437,(R Z2169 u122 122),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3467,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z920,Z4108,Z920,Z920⟩,Z1659,Z2359⟩,⟨⟨Z290,Z3716,Z290,Z290⟩,(R u21 Z1078 21),Z1853,Z2601⟩,⟨⟨Z500,(R Z3915 u60 60),Z500,Z500⟩,(R u121 Z1271 121),Z2026,(R Z2829 u56 56)⟩,⟨⟨Z713,Z4015,Z713,Z713⟩,(R u85 Z1493 85),(R Z2221 u123 123),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z968,Z4128,Z968,Z968⟩,(R u114 Z1750 114),(R u15 Z2386 15)⟩,⟨⟨Z393,Z3762,Z393,Z393⟩,(R u21 Z1130 21),(R u101 Z1892 101),Z2657⟩,⟨⟨(R u15 Z530 15),Z3934,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1331,(R u120 Z2056 120),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R u15 Z747 15),Z4035,(R u15 Z747 15),(R u15 Z747 15)⟩,Z1525,Z2264,(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨⟨Z161,Z3615,Z161,Z161⟩,⟨Z1016,(R Z4157 u60 60),Z1016,Z1016⟩,Z1785,Z2420⟩,⟨⟨(R u65 Z447 65),Z3823,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1187,(R u37 Z1915 37),(R u114 Z2687 114)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3956,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R (R u91 Z1393 91) u123 123),Z2135,(R u121 Z2943 121)⟩,⟨⟨Z792,Z4068,Z792,Z792⟩,Z1548,(R u37 Z2291 37),Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3333,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z797,Z4074,Z797,Z797⟩,Z1557,(R u101 Z2313 101)⟩,⟨⟨Z176,Z3620,Z176,Z176⟩,⟨Z1025,(R Z4165 u60 60),Z1025,Z1025⟩,Z1799,Z2437⟩,⟨⟨Z462,Z3840,Z462,Z462⟩,Z1196,(R u101 Z1937 101),(R u120 Z2692 120)⟩,⟨⟨Z600,Z3982,Z600,Z600⟩,(R u91 Z1425 91),(R (R Z2143 u44 44) u58 58),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4094,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1630 u64 64),Z2343⟩,⟨⟨Z258,Z3670,Z258,Z258⟩,(R u85 Z1060 85),Z1834,(R u114 Z2571 114)⟩,⟨⟨Z484,Z3886,Z484,Z484⟩,Z1225,(R u101 Z1988 101),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4000,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1447,(R (R Z2194 u44 44) u59 59),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u114 Z925 114),Z4114,(R u114 Z925 114),(R u114 Z925 114)⟩,(R u101 (R u65 Z1692 65) 101),Z2367⟩,⟨⟨(R u15 Z305 15),Z3724,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u21 Z1086 21),Z1867,(R Z2619 u59 59)⟩,⟨⟨Z505,Z3921,Z505,Z505⟩,Z1294,(R u120 Z2043 120),(R u120 Z2840 120)⟩,⟨⟨Z721,Z4021,Z721,Z721⟩,Z1504,Z2253,(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z146,Z3559,Z146,Z146⟩,⟨(R u91 Z980 91),Z4135,(R u91 Z980 91),(R u91 Z980 91)⟩,Z1756,(R u15 Z2391 15)⟩,⟨⟨Z403,Z3787,Z403,Z403⟩,(R u21 Z1143 21),(R u101 Z1901 101),(R u114 Z2676 114)⟩,⟨⟨(R u91 Z548 91),Z3941,(R u91 Z548 91),(R u91 Z548 91)⟩,(R Z1340 u122 122),(R u57 Z2074 57),(R u120 Z2908 120)⟩,⟨⟨(R u15 Z779 15),Z4040,(R u15 Z779 15),(R u15 Z779 15)⟩,Z1536,Z2269,(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z817,Z4079,Z817,Z817⟩,(R u15 Z1569 15),(R u101 Z2322 101)⟩,⟨⟨Z180,Z3651,Z180,Z180⟩,Z1037,Z1809,(R Z2457 u44 44)⟩,⟨⟨Z469,Z3868,Z469,Z469⟩,Z1213,Z1958,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z613,Z3988,Z613,Z613⟩,(R u91 Z1429 91),Z2154,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3445,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4100,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u128 Z1639 128),Z2347⟩,⟨⟨(R Z270 u5 5),Z3694,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1065 85),(R Z1842 u44 44),(R u114 Z2583 114)⟩,⟨⟨Z491,Z3899,Z491,Z491⟩,Z1229,(R u101 Z1998 101),(R u114 Z2796 114)⟩,⟨⟨Z688,Z4006,Z688,Z688⟩,Z1470,Z2201,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3512,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z930,Z4119,Z930,Z930⟩,Z1712,Z2373⟩,⟨⟨Z332,Z3746,Z332,Z332⟩,(R u85 Z1108 85),(R u37 Z1873 37),Z2639⟩,⟨⟨Z512,Z3926,Z512,Z512⟩,(R (R Z1311 u28 28) u58 58),(R u120 Z2049 120),Z2851⟩,⟨⟨(R u15 Z736 15),Z4025,(R u15 Z736 15),(R u15 Z736 15)⟩,Z1512,Z2257,(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z152,Z3569,Z152,Z152⟩,⟨Z996,Z4140,Z996,Z996⟩,Z1765,(R u15 Z2398 15)⟩,⟨⟨(R u1 Z417 1),Z3810,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1157 85),(R u37 Z1907 37),(R u120 Z2680 120)⟩,⟨⟨Z565,Z3946,Z565,Z565⟩,(R u91 Z1375 91),(R u121 Z2096 121),(R u57 Z2926 57)⟩,⟨⟨(R u15 Z783 15),Z4045,(R u15 Z783 15),(R u15 Z783 15)⟩,Z1540,Z2274,(R u128 Z3313 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z822,Z4083,Z822,Z822⟩,(R u91 Z1586 91),Z2332⟩,⟨⟨Z184,Z3656,Z184,Z184⟩,Z1041,Z1817,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z473,Z3876,Z473,Z473⟩,(R u120 Z1217 120),(R u37 Z1962 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z617,Z3992,Z617,Z617⟩,Z1434,(R Z2166 u122 122),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z897,Z4104,Z897,Z897⟩,(R u128 Z1648 128),Z2353⟩,⟨⟨Z287,Z3710,Z287,Z287⟩,(R u85 (R Z1075 u69 69) 85),Z1846,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z497,Z3908,Z497,Z497⟩,(R Z1256 u27 27),Z2016,Z2824⟩,⟨⟨Z700,(R Z4012 u60 60),Z700,Z700⟩,(R u85 Z1487 85),(R Z2217 u123 123),Z3231⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3519,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z957 u27 27),Z4124,(R Z957 u27 27),(R Z957 u27 27)⟩,(R Z1736 u50 50),Z2382⟩,⟨⟨Z375,Z3758,Z375,Z375⟩,(R u85 Z1112 85),(R u101 Z1889 101),(R Z2645 u123 123)⟩,⟨⟨(R u15 Z519 15),Z3930,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1319,(R u120 Z2053 120),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R u15 Z742 15),(R Z4031 u60 60),(R u15 Z742 15),(R u15 Z742 15)⟩,Z1516,Z2261,(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨Z158,Z3602,Z158,Z158⟩,⟨(R Z1013 u28 28),Z4152,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1774,Z2409⟩,⟨⟨(R u65 Z441 65),Z3817,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1170 85),(R u37 Z1911 37),(R u120 (R u114 Z2684 114) 120)⟩,⟨⟨(R Z587 u44 44),Z3951,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R u91 Z1390 91) u123 123),(R u121 Z2109 121),(R u121 Z2940 121)⟩,⟨⟨(R u15 Z787 15),Z4065,(R u15 Z787 15),(R u15 Z787 15)⟩,Z1544,(R u37 Z2281 37),Z3320⟩⟩⟩,⟨⟨⟨⟨Z35,Z3417,Z35,Z35⟩,⟨Z830,Z4089,Z830,Z830⟩,Z1606,Z2339⟩,⟨⟨Z188,Z3663,Z188,Z188⟩,(R u21 Z1049 21),Z1824,Z2483⟩,⟨⟨Z477,Z3881,Z477,Z477⟩,(R u120 Z1221 120),(R u37 Z1974 37),Z2773⟩,⟨⟨(R u15 Z622 15),Z3996,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1438,Z2170,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z921,Z4109,Z921,Z921⟩,(R u37 (R u1 Z1666 1) 37),Z2361⟩,⟨⟨Z291,Z3718,Z291,Z291⟩,(R u21 Z1079 21),Z1855,Z2606⟩,⟨⟨Z501,Z3916,Z501,Z501⟩,(R u121 (R u91 Z1274 91) 121),Z2029,(R Z2830 u56 56)⟩,⟨⟨Z717,Z4016,Z717,Z717⟩,Z1496,(R Z2222 u123 123),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3525,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z969,(R Z4130 u60 60),Z969,Z969⟩,(R u114 Z1752 114),Z2387⟩,⟨⟨Z396,Z3763,Z396,Z396⟩,(R u21 Z1131 21),(R u101 Z1894 101),(R (R (R Z2668 u50 50) u56 56) u60 60)⟩,⟨⟨(R u91 Z541 91),Z3935,(R u91 Z541 91),(R u91 Z541 91)⟩,(R Z1336 u122 122),(R u120 Z2057 120),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u15 Z748 15),Z4036,(R u15 Z748 15),(R u15 Z748 15)⟩,Z1527,Z2265,(R u128 Z3302 128)⟩⟩,⟨⟨⟨Z164,Z3616,Z164,Z164⟩,⟨Z1017,Z4158,Z1017,Z1017⟩,Z1788,Z2425⟩,⟨⟨(R u65 Z450 65),Z3824,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1188,(R u101 Z1932 101),(R u114 Z2688 114)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z3958 u60 60),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u91 Z1421 91),(R (R Z2138 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z793,Z4069,Z793,Z793⟩,Z1550,Z2299,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3337,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z814,(R Z4076 u60 60),Z814,Z814⟩,(R u15 Z1561 15),(R u101 Z2316 101)⟩,⟨⟨Z177,Z3632,Z177,Z177⟩,⟨Z1027,(R Z4166 u60 60),Z1027,Z1027⟩,Z1800,Z2439⟩,⟨⟨Z463,Z3854,Z463,Z463⟩,Z1199,(R u101 Z1938 101),Z2693⟩,⟨⟨Z605,Z3983,Z605,Z605⟩,(R u91 Z1426 91),Z2144,Z3105⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3436,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4097 u60 60),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R Z1631 u28 28) u64 64),Z2344⟩,⟨⟨Z259,Z3680,Z259,Z259⟩,(R u85 Z1061 85),Z1837,(R u114 Z2573 114)⟩,⟨⟨Z486,Z3895,Z486,Z486⟩,(R u120 Z1226 120),(R u101 Z1995 101),(R u120 Z2793 120)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4003,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u21 Z1449 21),(R (R Z2195 u44 44) u59 59),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3508,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u114 Z927 114),Z4115,(R u114 Z927 114),(R u114 Z927 114)⟩,(R u101 (R u65 Z1698 65) 101),Z2368⟩,⟨⟨(R u15 Z308 15),Z3735,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1103 85),Z1868,(R Z2620 u59 59)⟩,⟨⟨Z506,Z3922,Z506,Z506⟩,Z1305,(R u120 Z2045 120),(R u120 Z2841 120)⟩,⟨⟨Z722,Z4022,Z722,Z722⟩,Z1506,Z2254,(R u128 Z3291 128)⟩⟩,⟨⟨⟨Z149,Z3563,Z149,Z149⟩,⟨(R u91 Z982 91),Z4136,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u114 Z1757 114),(R u15 Z2392 15)⟩,⟨⟨Z404,Z3789,Z404,Z404⟩,(R u21 Z1144 21),(R u101 (R Z1904 u69 69) 101),(R u114 Z2677 114)⟩,⟨⟨(R u91 Z554 91),Z3942,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1369 91),(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨⟨(R u15 Z780 15),Z4041,(R u15 Z780 15),(R u15 Z780 15)⟩,Z1537,Z2270,(R u128 (R u120 Z3307 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z818,Z4080,Z818,Z818⟩,(R u15 Z1573 15),Z2325⟩,⟨⟨Z181,Z3652,Z181,Z181⟩,Z1038,Z1811,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z470,Z3873,Z470,Z470⟩,Z1214,(R u37 Z1959 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z614,Z3989,Z614,Z614⟩,(R u91 Z1430 91),Z2158,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3446,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,Z4101,Z883,Z883⟩,(R u128 Z1641 128),Z2348⟩,⟨⟨(R Z272 u5 5),Z3696,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1066 85),(R Z1843 u44 44),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z492,Z3901,Z492,Z492⟩,Z1235,(R u101 Z1999 101),(R u114 Z2797 114)⟩,⟨⟨Z694,Z4007,Z694,Z694⟩,(R u85 Z1475 85),Z2203,(R u128 Z3200 128)⟩⟩,⟨⟨⟨Z113,Z3514,Z113,Z113⟩,⟨Z936,(R Z4121 u60 60),Z936,Z936⟩,Z1723,Z2374⟩,⟨⟨Z336,Z3747,Z336,Z336⟩,(R u85 Z1109 85),(R u37 Z1875 37),(R Z2641 u123 123)⟩,⟨⟨(R u15 Z513 15),Z3927,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1312 u28 28) u58 58),Z2050,Z2858⟩,⟨⟨(R u15 Z737 15),Z4027,(R u15 Z737 15),(R u15 Z737 15)⟩,Z1513,Z2258,(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨⟨Z155,Z3570,Z155,Z155⟩,⟨(R Z1010 u28 28),Z4148,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1770,Z2399⟩,⟨⟨(R u1 Z421 1),Z3811,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1166 85),(R u37 Z1908 37),Z2681⟩,⟨⟨Z566,Z3948,Z566,Z566⟩,(R u91 Z1378 91),(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨(R u15 Z784 15),(R Z4047 u60 60),(R u15 Z784 15),(R u15 Z784 15)⟩,Z1541,Z2275,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3395,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z826 u79 79),Z4084,(R Z826 u79 79),(R Z826 u79 79)⟩,(R u91 Z1592 91),Z2333⟩,⟨⟨Z185,Z3658,Z185,Z185⟩,(R u21 Z1044 21),Z1818,(R u128 Z2475 128)⟩,⟨⟨Z474,Z3878,Z474,Z474⟩,(R u120 Z1218 120),(R u37 Z1969 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z618,Z3993,Z618,Z618⟩,Z1435,(R Z2167 u122 122),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z906 u50 50),Z4105,(R Z906 u50 50),(R Z906 u50 50)⟩,(R u128 Z1650 128),Z2354⟩,⟨⟨Z288,Z3713,Z288,Z288⟩,Z1076,Z1849,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z498,Z3909,Z498,Z498⟩,(R u121 (R u91 Z1265 91) 121),Z2020,Z2825⟩,⟨⟨Z705,Z4013,Z705,Z705⟩,(R u85 Z1488 85),(R Z2219 u123 123),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3521,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z962 u27 27),Z4126,(R Z962 u27 27),(R Z962 u27 27)⟩,(R Z1737 u50 50),Z2383⟩,⟨⟨Z378,Z3759,Z378,Z378⟩,Z1128,(R u101 Z1890 101),(R Z2646 u123 123)⟩,⟨⟨Z521,Z3931,Z521,Z521⟩,Z1325,(R u120 Z2054 120),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u15 Z743 15),Z4032,(R u15 Z743 15),(R u15 Z743 15)⟩,Z1518,Z2262,(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨Z159,Z3613,Z159,Z159⟩,⟨(R Z1014 u28 28),Z4153,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1775,Z2413⟩,⟨⟨(R u65 Z443 65),Z3820,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1180,(R u37 Z1912 37),(R u120 (R u114 Z2685 114) 120)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3952,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R u91 Z1391 91) u123 123),Z2112,(R u121 Z2941 121)⟩,⟨⟨Z789,Z4066,Z789,Z789⟩,Z1545,(R u37 Z2285 37),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3420,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4090,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1609,Z2340⟩,⟨⟨Z190,Z3665,Z190,Z190⟩,(R u21 Z1052 21),Z1825,Z2488⟩,⟨⟨Z478,Z3882,Z478,Z478⟩,Z1222,Z1983,(R (R Z2776 u50 50) u56 56)⟩,⟨⟨(R Z643 u5 5),Z3997,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1439,Z2188,Z3155⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u114 Z922 114),(R Z4111 u60 60),(R u114 Z922 114),(R u114 Z922 114)⟩,(R u37 (R u1 Z1672 1) 37),Z2362⟩,⟨⟨Z293,Z3719,Z293,Z293⟩,(R u21 Z1080 21),Z1859,(R Z2615 u59 59)⟩,⟨⟨Z502,Z3917,Z502,Z502⟩,(R u121 (R u91 Z1277 91) 121),(R Z2034 u56 56),(R u120 Z2837 120)⟩,⟨⟨Z718,Z4017,Z718,Z718⟩,Z1500,Z2250,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3545,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z970 91),Z4131,(R u91 Z970 91),(R u91 Z970 91)⟩,Z1753,Z2388⟩,⟨⟨Z400,Z3764,Z400,Z400⟩,(R u21 Z1132 21),(R u101 Z1895 101),(R (R Z2672 u56 56) u60 60)⟩,⟨⟨Z542,(R Z3937 u60 60),Z542,Z542⟩,(R Z1337 u122 122),Z2064,(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u15 Z749 15),Z4037,(R u15 Z749 15),(R u15 Z749 15)⟩,Z1529,Z2266,(R u128 Z3303 128)⟩⟩,⟨⟨⟨Z172,Z3617,Z172,Z172⟩,⟨Z1018,Z4159,Z1018,Z1018⟩,Z1796,(R Z2432 u79 79)⟩,⟨⟨Z455,Z3825,Z455,Z455⟩,Z1190,(R u101 Z1933 101),(R u114 Z2689 114)⟩,⟨⟨Z593,Z3959,Z593,Z593⟩,(R u91 Z1422 91),(R (R Z2140 u44 44) u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z794,Z4070,Z794,Z794⟩,Z1551,(R u101 Z2304 101),Z3327⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
