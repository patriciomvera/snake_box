import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2742545 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126456722931776) (lf 57349) (lf 57349)) (lf 11745419407) (lf 132506252353741) (lf 3195139)) (node (node (lf 113809185431687) (lf 17047576702) (lf 113809185431687) (lf 113809185431687)) (lf 1548349) (lf 69825364451415) (lf 3547567)) (node (lf 153933305790472) (lf 175926223028272) (lf 62129454227529) (lf 3441023)) (node (lf 56627600613383) (lf 1695949) (lf 132507192107185) (lf 131951999451166))) (node (node (node (lf 11074084997) (lf 983107) (lf 11074084997) (lf 11074084997)) (lf 62125695639569) (lf 14765670596) (lf 3375385)) (node (lf 1237139) (lf 139100906021021) (lf 140202699579599) (lf 3359055)) (node (lf 14832378013) (lf 1630403) (lf 893035) (lf 139647641436176)) (node (lf 8486322024707295297670) (lf 14832771277) (lf 1728691) (lf 15436374118))) (node (node (node (lf 13356032135) (lf 14362173526) (lf 13356032135) (lf 13356032135)) (lf 132504104607913) (lf 1810525) (lf 3457321)) (node (lf 17044108140563) (lf 35738356211743) (lf 141302345490593) (lf 3440993)) (node (lf 123705863954585) (lf 56630687948871) (lf 1135037413930401964) (lf 131951596797976)) (node (lf 10994736881380318609442) (lf 100949364644900102929432590) (lf 1153060609606910172) (lf 126455112319016))) (node (node (node (lf 110510650499207) (lf 16107044964) (lf 110510650499207) (lf 110510650499207)) (lf 34638307581975) (lf 139103322218653) (lf 3473719)) (node (lf 118207768879239) (lf 106115691307167) (lf 1071984270166999206) (lf 3457393)) (node (lf 1859747) (lf 8486430125394151096454) (lf 140203773452495) (lf 10469965852)) (node (lf 11611185293) (lf 44535388905489) (lf 1153061708313116862) (lf 109963377180726)))) (node (node (node (node (lf 1335429) (lf 12885884992) (lf 1335429) (lf 1335429)) (lf 16040452239) (lf 132505178546321) (lf 3326211)) (node (node (lf 113811198828687) (lf 16912449656) (lf 113811198828687) (lf 113811198828687)) (lf 35738221977645) (lf 123710025195735) (lf 3342663)) (node (lf 17044376608787) (lf 141300197744817) (lf 57731139051561) (lf 83572547584016)) (node (lf 88859811084653856798556166) (lf 1794255) (lf 132507057856689) (lf 11275624488))) (node (node (node (lf 1105927) (lf 117661166649416) (lf 1105927) (lf 1105927)) (lf 106114751783081) (lf 188022327394326) (lf 3522841)) (node (lf 1253523) (lf 106115557073053) (lf 8265145767599913156766) (lf 3424599)) (node (lf 88521357615255) (lf 55530505183301) (lf 1925347) (lf 92369177608216)) (node (lf 57727112241161) (lf 15906480325) (lf 991285) (lf 983075))) (node (node (node (lf 22541666164743) (lf 138552827412566) (lf 22541666164743) (lf 22541666164743)) (lf 12282405043) (lf 53332555702301) (lf 3195179)) (node (lf 30238650343447) (lf 69823350956063) (lf 9445746397716005126304) (lf 3539297)) (node (lf 123708011454621) (lf 98531217821735768159698950) (lf 62129856897071) (lf 86871887822876)) (node (lf 1532067) (lf 14966972615) (lf 1153060608667254972) (lf 139649252048936))) (node (node (node (lf 110510650499205) (lf 15435915366) (lf 110510650499205) (lf 110510650499205)) (lf 170427993604118) (lf 139103053652125) (lf 3277117)) (node (lf 118209782145171) (lf 140200551866551) (lf 1908841) (lf 3252619)) (node (lf 55528088969221) (lf 44535120453641) (lf 8855513644349823500462) (lf 92369580261406)) (node (lf 1433647) (lf 62127843385361) (lf 141304359002305) (lf 126456051843126)))) (node (node (node (node (lf 1597575) (lf 13423370312) (lf 1597575) (lf 1597575)) (lf 62125695688745) (lf 1761491) (lf 3482023)) (node (lf 10035389090457605734408) (lf 68723839311901) (lf 140202833862871) (lf 3490121)) (node (lf 837756402579759250) (lf 1153027620231151792) (lf 66527500509225) (lf 105562780467216)) (node (lf 127005338443943) (lf 1679437) (lf 9445818464107209818288) (lf 12886237248))) (node (node (node (lf 9597689991) (lf 13422649416) (lf 9597689991) (lf 9597689991)) (lf 132504104607919) (lf 122060220809366) (lf 3522847)) (node (lf 12147957893) (lf 139100905971885) (lf 9371950412022486253726) (lf 3178845)) (node (lf 105014166282383) (lf 13490495621) (lf 62129722662989) (lf 13087473688)) (node (lf 10920940892388331913224) (lf 1695823) (lf 17114833147) (lf 100066832859176))) (node (node (node (lf 22541666164741) (lf 15033262176) (lf 22541666164741) (lf 22541666164741)) (lf 12282388627) (lf 139103322218715) (lf 3326251)) (node (lf 47832447000599) (lf 96111964126363120197550110) (lf 59930162274341) (lf 3506535)) (node (lf 8264866511433774596240) (lf 127008023060679) (lf 110620845065368920025317422) (lf 105563585773596)) (node (lf 4094042157) (lf 16040714383) (lf 210015244632126) (lf 12080414772))) (node (node (node (lf 7379382255801213173892) (lf 138553901154406) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 104465887019158) (lf 69825498701915) (lf 3326271)) (node (lf 118209782145159) (lf 140200551833759) (lf 57731273498665) (lf 3473785)) (node (lf 99517145063557) (lf 12101532530700077006856) (lf 62129856913489) (lf 13087522846)) (node (lf 4228243495) (lf 123709085573321) (lf 141304224686305) (lf 138550679928886)))) (node (node (node (node (lf 1089541) (lf 819267) (lf 1089541) (lf 1089541)) (lf 35737416605713) (lf 14430134419) (lf 3293453)) (node (lf 7674638256168252850316) (lf 106115557187741) (lf 140202833862815) (lf 3244363)) (node (lf 51131384569883) (lf 1153027620096835744) (lf 132506789159081) (lf 126453501706256)) (node (lf 127005875364007) (lf 6241755205) (lf 2056403) (lf 14362632278))) (node (node (node (lf 10134610055) (lf 139651399532616) (lf 10134610055) (lf 10134610055)) (lf 106114751766673) (lf 6376104027) (lf 3227943)) (node (lf 1482909) (lf 35738356244535) (lf 193520556818524) (lf 3244383)) (node (lf 88521357631633) (lf 56630151028807) (lf 139104396091565) (lf 10201366552)) (node (lf 1044931881915957384) (lf 6375989319) (lf 17114816699) (lf 109962437656616))) (node (node (node (lf 40133852274697) (lf 139653010145376) (lf 40133852274697) (lf 40133852274697)) (lf 12685058227) (lf 15101305037) (lf 3326257)) (node (lf 118207768879251) (lf 140200686117051) (lf 1612349146718330918) (lf 3285391)) (node (lf 319523) (lf 118211393151111) (lf 132507192058031) (lf 123155772080156)) (node (lf 7315365933) (lf 62127843434569) (lf 140203773386943) (lf 138550545711156))) (node (node (node (lf 918828892453707908) (lf 983147) (lf 918828892453707908) (lf 918828892453707908)) (lf 1531963) (lf 53332690001951) (lf 3440961)) (node (lf 7896026205551489900678) (lf 1581121) (lf 66527500755017) (lf 3219847)) (node (lf 30239724216359) (lf 1044949476249747592) (lf 13577312605488510992432) (lf 10604019742)) (node (lf 11879702695) (lf 132505178595473) (lf 1157564758318907584) (lf 109964048269376))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885778496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 132505178579089) (lf 3227907)) (node (node (lf 96217938927759) (lf 16107110512) (lf 96217938927759) (lf 96217938927759)) (lf 35738222026805) (lf 69825364418639) (lf 3178821)) (node (lf 153933305790472) (lf 175926223011888) (lf 62129454227497) (lf 3473791)) (node (lf 56628540203047) (lf 1679555) (lf 141303419363505) (lf 10604183582))) (node (node (node (lf 13221601413) (lf 1597560) (lf 13221601413) (lf 13221601413)) (lf 62126769446929) (lf 1761367) (lf 3424537)) (node (lf 1269907) (lf 106115557138605) (lf 122609976598687) (lf 3178833)) (node (lf 1302559) (lf 1728707) (lf 909419) (lf 85772107743256)) (node (lf 1384489) (lf 15906513101) (lf 137454121795762) (lf 1335403))) (node (node (node (lf 7305658333200028598407) (lf 15772336214) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030800529) (lf 68725987057755) (lf 3506473)) (node (lf 30238247673875) (lf 69823350956087) (lf 1153045214564942032) (lf 3473761)) (node (lf 106113677910161) (lf 56630687883271) (lf 1957999) (lf 10201530392)) (node (lf 1433773) (lf 14966989007) (lf 1153060609606910140) (lf 11275165736))) (node (node (node (lf 110511187370119) (lf 983140) (lf 110511187370119) (lf 110511187370119)) (lf 1396149973036613654) (lf 16980353229) (lf 3506487)) (node (lf 118209782161559) (lf 140200686117039) (lf 1044962122311188646) (lf 3482023)) (node (lf 1351717) (lf 8486466154191170060422) (lf 140203773452463) (lf 138548935098396)) (node (lf 15906218149) (lf 62128917192781) (lf 1148555359906676926) (lf 117659958689846)))) (node (node (node (node (lf 1597573) (lf 138551351017536) (lf 1597573) (lf 1597573)) (lf 8781505959783715618958) (lf 132506252353681) (lf 3350935)) (node (node (lf 927837190414786694) (lf 17046683768) (lf 927837190414786694) (lf 927837190414786694)) (lf 35738221977629) (lf 140202833862875) (lf 3375433)) (node (lf 50029725442067) (lf 141300197744801) (lf 66528037642313) (lf 85771570872336)) (node (lf 88859811120685952352403462) (lf 1925327) (lf 141303419347121) (lf 12080930868))) (node (node (node (lf 2617434119) (lf 123158724870216) (lf 2617434119) (lf 2617434119)) (lf 97318524493969) (lf 1540282755446259734) (lf 3522845)) (node (lf 12147990675) (lf 139101174472877) (lf 9371954918371161194654) (lf 3473751)) (node (lf 88521357582479) (lf 55530236715013) (lf 2056427) (lf 98966247473176)) (node (lf 10920940892388331929636) (lf 13758931085) (lf 1024101) (lf 1335416))) (node (node (node (lf 40133852209159) (lf 139652339056726) (lf 40133852209159) (lf 40133852209159)) (lf 12550840499) (lf 68725987057693) (lf 3244331)) (node (lf 47830836387863) (lf 69823216705591) (lf 1153045214564843680) (lf 3359079)) (node (lf 123708011454617) (lf 118211393167559) (lf 69826572574799) (lf 10940022812)) (node (lf 1053944579064430754) (lf 16040714439) (lf 2089087) (lf 13087703092))) (node (node (node (lf 110512261111941) (lf 15772467302) (lf 110512261111941) (lf 110512261111941)) (lf 1396149973036613654) (lf 9298167940976811278492) (lf 3326269)) (node (lf 100615985488007) (lf 140200551866527) (lf 62129454243941) (lf 3375481)) (node (lf 88255274378863047984037892) (lf 12101532530700077023300) (lf 9372026984762365821102) (lf 98966650126366)) (node (lf 3288719399) (lf 62128917192721) (lf 141304358904033) (lf 12214689846)))) (node (node (node (node (lf 1335443) (lf 14362001475) (lf 1335443) (lf 1335443)) (lf 62126769446959) (lf 1794259) (lf 3514795)) (node (lf 6493974569610265067656) (lf 95509714830349899919687724) (lf 123710025162911) (lf 3539273)) (node (lf 981886983818403986) (lf 1153027620231151776) (lf 132506789404873) (lf 109960827043856)) (node (lf 100616656707719) (lf 5436448837) (lf 9445818464106941382832) (lf 1597603))) (node (node (node (lf 10134560903) (lf 131954818023496) (lf 10134560903) (lf 10134560903)) (lf 132503030849681) (lf 118211594469526) (lf 3178789)) (node (lf 1253509) (lf 139100905971869) (lf 1843297) (lf 3244381)) (node (lf 122606218043535) (lf 918844288368394372) (lf 62129722662957) (lf 109961363914776)) (node (lf 792726454291169416) (lf 5436465223) (lf 16980599003) (lf 105564391079976))) (node (node (node (lf 40133852209157) (lf 131956428636256) (lf 40133852209157) (lf 40133852209157)) (lf 12550824083) (lf 16980353243) (lf 3178801)) (node (lf 47832447049751) (lf 96114251522628260181950494) (lf 1892455) (lf 3539303)) (node (lf 8265006124671624773784) (lf 118210990497927) (lf 110621361574202983892762670) (lf 13087506460)) (node (lf 7315267629) (lf 8781650092566125265038) (lf 210015244501054) (lf 126455917625396))) (node (node (node (lf 7379454317793297612932) (lf 139653412798566) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 100617260679318) (lf 53332690034719) (lf 3350935)) (node (lf 6715326495144419672198) (lf 140200551768223) (lf 66528037642343) (lf 3506553)) (node (lf 774711505958748292) (lf 1044949476249747652) (lf 62129856716849) (lf 109961766567966)) (node (lf 7449468967) (lf 132505178595529) (lf 141304224686273) (lf 139650191573046)))) (node (node (node (node (lf 9592613182895642705925) (lf 1597540) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 62126769446957) (lf 1810643) (lf 3326221)) (node (lf 7674638256168252850312) (lf 139101174472891) (lf 140202699612375) (lf 3260747)) (node (lf 1279055281468424204) (lf 565315) (lf 131957033582792) (lf 131951059927056)) (node (lf 127005338427527) (lf 7315497029) (lf 2056371) (lf 15033720928))) (node (node (node (lf 11208351879) (lf 123159664394326) (lf 11208351879) (lf 11208351879)) (lf 132504104607917) (lf 1558297154291458074) (lf 3309863)) (node (lf 1482885) (lf 35738356244511) (lf 1585320401457348688) (lf 3293535)) (node (lf 106113677910173) (lf 56630687899719) (lf 132507057627309) (lf 126454038577176)) (node (lf 1044931881915941000) (lf 7449731143) (lf 2072701) (lf 117659019165736))) (node (node (node (lf 40134926016521) (lf 15435874404) (lf 40134926016521) (lf 40134926016521)) (lf 12685058213) (lf 16980386013) (lf 3391797)) (node (lf 100615985504407) (lf 106115691372719) (lf 1612345848116068390) (lf 3342703)) (node (lf 1351843) (lf 127007486173319) (lf 140203907735759) (lf 10469802012)) (node (lf 11879686309) (lf 62128917192783) (lf 1153061709118554334) (lf 139650057355316))) (node (node (node (lf 9961593105864873598982) (lf 1925240) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4228358203) (lf 69825498701903) (lf 3473729)) (node (lf 1253401) (lf 35738356260913) (lf 66527500754985) (lf 3416479)) (node (lf 56628003282983) (lf 1044949476249731208) (lf 13577312605488510795824) (lf 126454441230366)) (node (lf 12819243183) (lf 123709085556937) (lf 1157563658807279808) (lf 117660629778496))))) (node (node (node (node (node (lf 1106053) (lf 15772155968) (lf 1106053) (lf 1106053)) (lf 12819226767) (lf 132506252353737) (lf 3252619)) (node (node (lf 113811198713999) (lf 138554572243056) (lf 113811198713999) (lf 113811198713999)) (lf 35738222026781) (lf 69825364418591) (lf 3227975)) (node (lf 18790686728) (lf 106115691421873) (lf 66527500738633) (lf 3506559)) (node (lf 56628540137479) (lf 1794253) (lf 141303419347177) (lf 138549069316126))) (node (node (node (lf 1351813) (lf 16913031292) (lf 1351813) (lf 1351813)) (lf 91880723694654925561987088) (lf 188022797295686) (lf 3473689)) (node (lf 10403111059) (lf 106115557138589) (lf 140202699579551) (lf 3211601)) (node (lf 10551960982613777399830) (lf 1859779) (lf 1941739) (lf 86871619387416)) (node (lf 26940786663433) (lf 14027432077) (lf 1024121) (lf 1925283))) (node (node (node (lf 1122313) (lf 131955757547606) (lf 1122313) (lf 1122313)) (lf 132504104607889) (lf 53332555816989) (lf 3522857)) (node (lf 47830433718291) (lf 35738356146207) (lf 1013431976714698912) (lf 3490145)) (node (lf 123705863954577) (lf 98530627489893313900199942) (lf 69826572574823) (lf 138548666662936)) (node (lf 1532077) (lf 16040730831) (lf 1153060609606779068) (lf 131952670539816))) (node (node (node (lf 110512261111943) (lf 16912449636) (lf 110512261111943) (lf 110512261111943)) (lf 170428463505446) (lf 14832738461) (lf 3522871)) (node (lf 100615985488019) (lf 140200686117023) (lf 1071984270166769830) (lf 3506545)) (node (lf 55528357437477) (lf 8486466157489704943750) (lf 131407143362735) (lf 139648446742556)) (node (lf 15906349229) (lf 62128917192777) (lf 141304359002353) (lf 123157516910646)))) (node (node (node (node (lf 1204359) (lf 139650862661696) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 8855446076609906966728) (lf 3375365)) (node (node (lf 44533509398537) (lf 139654889193596) (lf 44533509398537) (lf 44533509398537)) (lf 35738221912093) (lf 123710025195679) (lf 3424585)) (node (lf 102815008792731) (lf 141300197728433) (lf 66528037642281) (lf 92368640737296)) (node (lf 100617059377319) (lf 1794243) (lf 9445818464107210014928) (lf 12215148598))) (node (node (node (lf 4764917767) (lf 13422592072) (lf 4764917767) (lf 4764917767)) (lf 132503030849705) (lf 1540282755446259734) (lf 3359007)) (node (lf 1286291) (lf 139101174472861) (lf 9371954918371161129118) (lf 3490135)) (node (lf 105014166282391) (lf 11953940561512599404548) (lf 1941613) (lf 100065759117336)) (node (lf 10920940888539839889416) (lf 15906611405) (lf 827445) (lf 16912769148))) (node (node (node (lf 40134925950983) (lf 15033204832) (lf 40134925950983) (lf 40134925950983)) (lf 12148170899) (lf 12839492372788972978204) (lf 3260715)) (node (lf 30238247673863) (lf 69823216672815) (lf 1153045214430625952) (lf 3424615)) (node (lf 123708011454609) (lf 127007486189767) (lf 69826572574767) (lf 92369446043676)) (node (lf 1417261) (lf 16040845519) (lf 69826438225983) (lf 117659824472116))) (node (node (node (lf 110512261177481) (lf 131956831289446) (lf 110512261177481) (lf 110512261177481)) (lf 105015642742935) (lf 1826911) (lf 3211583)) (node (lf 118208171532423) (lf 105015642808479) (lf 66527500755045) (lf 3424633)) (node (lf 88255274414894044026257412) (lf 12101532526851584983048) (lf 9372022478413690945710) (lf 100066161770526)) (node (lf 4228259887) (lf 101553310987325458780586000) (lf 141304358904001) (lf 131953610063926)))) (node (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (lf 35737416605737) (lf 1728659) (lf 3547567)) (node (lf 7674566190327676371080) (lf 95509714816837451367415836) (lf 140202833862863) (lf 3162443)) (node (lf 1286173) (lf 9445602264933595480224) (lf 132506789404841) (lf 117657408552976)) (node (lf 127005875314855) (lf 6241787981) (lf 9445818463007429755056) (lf 13423108168))) (node (node (node (lf 11208302727) (lf 13422755912) (lf 11208302727) (lf 11208302727)) (lf 106114751766697) (lf 122060220711062) (lf 3309861)) (node (lf 1482905) (lf 139100905906333) (lf 53332690051153) (lf 3277149)) (node (lf 8191210140627843072142) (lf 1630279) (lf 110016824868412175078228012) (lf 117657945423896)) (node (lf 1044931881915957412) (lf 6376005711) (lf 16980598971) (lf 11274838056))) (node (node (node (lf 40134925950981) (lf 15033368672) (lf 40134925950981) (lf 40134925950981)) (lf 1482805) (lf 14832853149) (lf 3211569)) (node (lf 47832446984199) (lf 106115691405495) (lf 61029808136231) (lf 3309933)) (node (lf 8265006124671490523280) (lf 127007083520135) (lf 140203907735783) (lf 109961632350236)) (node (lf 4094009381) (lf 1712209) (lf 1720444884026638398) (lf 131953475846196))) (node (node (node (lf 42333143965709) (lf 16107044971) (lf 42333143965709) (lf 42333143965709)) (lf 104465886920854) (lf 53332690001999) (lf 3375425)) (node (lf 7895918115861830975622) (lf 9371810785588751483038) (lf 62129454243913) (lf 3539321)) (node (lf 810742502000967812) (lf 936859236700815496) (lf 62129454063665) (lf 117658348077086)) (node (lf 4228243471) (lf 114912858284177) (lf 141304224555201) (lf 12885450816)))) (node (node (node (node (lf 9463472261) (lf 15436636262) (lf 9463472261) (lf 9463472261)) (lf 35737416572945) (lf 1728709) (lf 3293455)) (node (lf 7674638256168252833928) (lf 103916399665309) (lf 122610245099679) (lf 3293515)) (node (lf 1279072873654468620) (lf 581699) (lf 131957033582760) (lf 9664659472)) (node (lf 127005875298439) (lf 7315628109) (lf 1859795) (lf 819235))) (node (node (node (lf 11208417415) (lf 14362116182) (lf 11208417415) (lf 11208417415)) (lf 132503030833297) (lf 14967087323) (lf 3326247)) (node (lf 810733705035399300) (lf 69823350956091) (lf 193520556818512) (lf 3318163)) (node (lf 123705863954589) (lf 47833655336967) (lf 139104127393965) (lf 10201423896)) (node (lf 385069) (lf 5302181903) (lf 141304224768221) (lf 123156577386536))) (node (node (node (lf 40134926082057) (lf 876644) (lf 40134926082057) (lf 40134926082057)) (lf 103366241173668) (lf 139103322218701) (lf 3359031)) (node (lf 118208171548823) (lf 106115691372703) (lf 13208364209916567142438) (lf 3375473)) (node (lf 1368227) (lf 127008023044231) (lf 140203907735727) (lf 126454307012636)) (node (lf 12685025453) (lf 53331750395977) (lf 1153061709118554302) (lf 105565330604086))) (node (node (node (lf 87420906365063) (lf 16912449643) (lf 87420906365063) (lf 87420906365063)) (lf 12819341499) (lf 53332689936415) (lf 3506497)) (node (lf 153933305790472) (lf 1441187619047702576) (lf 57731273269289) (lf 3359103)) (node (lf 30239321546759) (lf 647245) (lf 13577312605488242360368) (lf 10604077086)) (node (lf 16040468655) (lf 132505178579145) (lf 3162371) (lf 123158187999296))))) (node (node (node (node (node (lf 1204357) (lf 131954281152576) (lf 1204357) (lf 1204357)) (lf 16040583343) (lf 123709085524113) (lf 3293443)) (node (node (lf 96217938911367) (lf 139654083887216) (lf 96217938911367) (lf 96217938911367)) (lf 68723839311931) (lf 105785658223678075989245982) (lf 3293511)) (node (lf 87971199107208) (lf 106115691421857) (lf 66527500738601) (lf 3539327)) (node (lf 88858040197222780681601030) (lf 1695939) (lf 132507057856721) (lf 139648580960286))) (node (node (node (lf 1613957) (lf 17047249022) (lf 1613957) (lf 1613957)) (lf 91882494582086001678942224) (lf 188022797295638) (lf 3490073)) (node (lf 12147957907) (lf 139101174472885) (lf 140202699514015) (lf 3359063)) (node (lf 10551960982613777367054) (lf 1613893) (lf 1958123) (lf 10939990040)) (node (lf 57727649128487) (lf 14832738501) (lf 991333) (lf 16107462768))) (node (node (node (lf 13745036271623) (lf 14362280022) (lf 13745036271623) (lf 13745036271623)) (lf 8855301943827497320592) (lf 68725987057741) (lf 3162411)) (node (lf 17044108140551) (lf 69823350956079) (lf 1153045214564941984) (lf 3514795)) (node (lf 123708011454623) (lf 98531217785703672605851654) (lf 62129856897103) (lf 139648178307096)) (node (lf 1532079) (lf 14027448463) (lf 1139548160517701820) (lf 11275272232))) (node (node (node (lf 92918464454789) (lf 17046683748) (lf 92918464454789) (lf 92918464454789)) (lf 170428463505430) (lf 16980353181) (lf 3178813)) (node (lf 118208171532435) (lf 105015911309471) (lf 1071983720075411622) (lf 3539313)) (node (lf 55528894308389) (lf 1646665) (lf 140203773255855) (lf 10940039198)) (node (lf 15906218125) (lf 53331750363153) (lf 141304359002337) (lf 12214632502)))) (node (node (node (node (lf 1335431) (lf 13422362691) (lf 1335431) (lf 1335431)) (lf 35737416622121) (lf 8855378520966094717072) (lf 3449251)) (node (lf 10035389090457605750796) (lf 68723839311917) (lf 123710025162959) (lf 3457353)) (node (lf 120407194837147) (lf 869299194305052832) (lf 62129453998121) (lf 100065222246416)) (node (lf 96218610196615) (lf 1053962173398220994) (lf 9445818464107210014896) (lf 12885426211))) (node (node (node (lf 4765048839) (lf 126457259802696) (lf 4765048839) (lf 4765048839)) (lf 106114751783057) (lf 122060220809414) (lf 3490079)) (node (lf 1482899) (lf 103915996946589) (lf 9371954918370892693662) (lf 3359067)) (node (lf 122606352326807) (lf 13758963909) (lf 68727060930661) (lf 105563317338136)) (node (lf 10920940892388331929608) (lf 15906480269) (lf 25233924200) (lf 17046986878))) (node (node (node (lf 13745036271621) (lf 126458870415456) (lf 13745036271621) (lf 13745036271621)) (lf 12550856883) (lf 15101305051) (lf 3309867)) (node (lf 47830433718279) (lf 69823216672799) (lf 1053968771877191842) (lf 3457383)) (node (lf 7084274890716363292816) (lf 113812943986823) (lf 69826438291503) (lf 100066027552796)) (node (lf 3288703013) (lf 14966972559) (lf 210015244632158) (lf 123157382692916))) (node (node (node (lf 110512261243017) (lf 15436021862) (lf 110512261243017) (lf 110512261243017)) (lf 104465887019174) (lf 53332690034775) (lf 3277119)) (node (lf 118209782210711) (lf 140200551833775) (lf 57731273498697) (lf 3449251)) (node (lf 99517413531813) (lf 12101532530700077023240) (lf 1974385) (lf 105563719991326)) (node (lf 7449485359) (lf 101553901283135817486237712) (lf 141304358772929) (lf 12214796342)))) (node (node (node (node (lf 873787397950718084) (lf 15033983072) (lf 873787397950718084) (lf 873787397950718084)) (lf 62125695672361) (lf 14698602707) (lf 3383707)) (node (lf 7674638247921714299016) (lf 106115557187765) (lf 123710025097375) (lf 3195211)) (node (lf 51129237069837) (lf 1153027620231053472) (lf 128108608430249) (lf 9664495632)) (node (lf 127004935774343) (lf 7315529805) (lf 2056419) (lf 14362001443))) (node (node (node (lf 13355786375) (lf 138551887888456) (lf 13355786375) (lf 13355786375)) (lf 132503030833321) (lf 999917328870719638) (lf 3211559)) (node (lf 1286277) (lf 1564735) (lf 1585320401457348688) (lf 3211615)) (node (lf 8191210140077751713934) (lf 47834058006599) (lf 139104396091597) (lf 123155503644696)) (node (lf 1044928033423917192) (lf 7449747535) (lf 17114816731) (lf 13087604776))) (node (node (node (lf 22541666230281) (lf 138553498501216) (lf 22541666230281) (lf 22541666230281)) (lf 169328817643556) (lf 139103053766813) (lf 3244337)) (node (lf 100615582834835) (lf 106115691405471) (lf 1612349146718330950) (lf 3244399)) (node (lf 303139) (lf 127008023109831) (lf 132507192058063) (lf 117658213859356)) (node (lf 7315234853) (lf 53331750412361) (lf 141304358756543) (lf 12080578612))) (node (node (node (lf 9887797121270329483268) (lf 16108052592) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 855784546461073558) (lf 69825498701911) (lf 3408193)) (node (lf 7896026205551489900690) (lf 9371806279240076607646) (lf 62129454243881) (lf 3187075)) (node (lf 1368103) (lf 1044945627757707400) (lf 13577312605488510992464) (lf 123155906297886)) (node (lf 7449600047) (lf 132506252353743) (lf 141303419248833) (lf 13087801408)))) (node (node (node (node (lf 1122437) (lf 16107724912) (lf 1122437) (lf 1122437)) (lf 62126769446953) (lf 1810629) (lf 3522833)) (node (lf 1812127763) (lf 139100906021045) (lf 140202699612319) (lf 3342667)) (node (lf 12684894365) (lf 1614019) (lf 128108541313192) (lf 138548129792016)) (node (lf 8486285992611741450374) (lf 14027432133) (lf 1859763) (lf 1335396))) (node (node (node (lf 13355901063) (lf 126458199326806) (lf 13355901063) (lf 13355901063)) (lf 106114751733905) (lf 9224371956933029675162) (lf 3424553)) (node (lf 1237015) (lf 35738356211759) (lf 193520556802128) (lf 3375457)) (node (lf 106113677910169) (lf 56629748359175) (lf 1080994218401956012) (lf 15771828248)) (node (lf 483373) (lf 7449862223) (lf 139105067180221) (lf 11275108392))) (node (node (node (lf 92918464454791) (lf 1925220) (lf 92918464454791) (lf 92918464454791)) (lf 1499191) (lf 123709890863261) (lf 3424567)) (node (lf 100615582834823) (lf 140200686117047) (lf 131407143526599) (lf 3441009)) (node (lf 1466531) (lf 7896134315035445444742) (lf 132507191861423) (lf 131951865233436)) (node (lf 15906250925) (lf 62127843418185) (lf 1153061709118423230) (lf 13087719478))) (node (node (node (lf 96216999387271) (lf 17046683755) (lf 96216999387271) (lf 96216999387271)) (lf 9224227824150620029082) (lf 69825498701855) (lf 3522881)) (node (lf 18790686742) (lf 175926223028284) (lf 66528037642341) (lf 3383707)) (node (lf 56628540153895) (lf 12175328519692063703106) (lf 13577312604388730732592) (lf 15771877406)) (node (lf 12819226791) (lf 114912724066449) (lf 3187075) (lf 12885721152))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1092447c2c105fd 0x119c3b048918676 0x188c37786c09127 0x225e1248270912b) (w 0x72a44cc2cf0ba5 0x133216cc2d905c6 0x1a9c215489b8bde 0x227608186210c2e)) (q (w 0x1284217489f88f2 0x228e37f86a69143 0x1aac30886cf09b5 0x229637f865c8c23) (w 0x22a613388a78c42 0x11fc44c48ab81fe 0x1240288002915b 0xb340bc8264915f))) (q (q (w 0x18cc325816b0382 0x17f430185ff0c0a 0x167c270416b8006 0x18ce2a285d082f3) (w 0xe3c03c8081012d 0x22ce2cc85da9163 0x104c21080270665 0x22de4518620916b)) (q (w 0x174a45cc103084e 0x183e354860f0e02 0x170245dc0d304cd 0x37421848bd8b62) (w 0x22fe37f86fc81bb 0x10d2460c60f084d 0x72a461c48f0696 0x171216bc2d705c2)))) (q (q (q (w 0x2022462c5b10bd2 0x231e42a8783028e 0x1a5a33bc6fb0ced 0x4fc3bb46fb8df2) (w 0x16c42e248c98296 0x233615388c49197 0x233e39787450e8e 0x1bf4468c6ff0d7d)) (q (w 0x171246ac4bd11a7 0x235e2f385b10562 0x222444585e91011 0x1b3c37186aa91b3) (w 0x2376178827091b7 0x138a468c8d10d4d 0x1b1c36248df832a 0x12f4470c67d0d8b))) (q (q (w 0x196e33b865a91c7 0x1c1233bc3510865 0xcbc21046138c26 0x239e2d885c291cb) (w 0x1294474c3530869 0x23b616185d291d7 0x232a477c6ff0ce9 0x13b442648f18bce)) (q (w 0x23d6452867491e7 0xc6247bc2350395 0x101426648f98482 0x110429685c691f7) (w 0x1b2c37f86dc91fb 0x240605a87d691ff 0x1f6a481c59b0b85 0x1af434e47db816a))))) (q (q (q (q (w 0x24160e0837f0c9e 0x5a483c19304e5 0xef42124909815e 0x243612083109217) (w 0x1712487c353002d 0x182c3284911854e 0x64c13a46518382 0xacc2e2491385ba)) (q (w 0x245e2da81ca922b 0x37248cc2b70601 0xe7c1bc40dd894a 0x76c0e5437786ee) (w 0x1eac41180169237 0x11a429b85c89047 0x24761a9843288d3 0x247e3a084ff0e71))) (q (q (w 0x72a490c18d04e9 0x23bc37e492385d2 0x196e32d83028dfb 0x1fea477c321121d) (w 0x6da487c83b0296 0x1722492c15b02ba 0x1bbc37649278a5a 0x1b2a494c6790ddb)) (q (w 0x168413946cb8dfe 0x24b622e84c29257 0x23c2327c64f0381 0x65c0dc492f88b6) (w 0x118448a49318a2e 0x8d40b781ba9267 0x24de37e8632926b 0x1a9e30b86a7084d)))) (q (q (q (w 0x24ee25e89398d7e 0x1dc63b38771002d 0x5740af82730f19 0x24fe23b893a927b) (w 0x250628c82410371 0x250e1ab834d1051 0x9a24a2c8f505fd 0x242230bc6170cba)) (q (w 0x196c12b465d8176 0x20f20b3c167043e 0x196e3e682578b5a 0x98a3e6c4110861) (w 0xb0c132426391ea 0x18fc37786789213 0x1aa637786a8928f 0x252e21289498e02))) (q (q (w 0x1a324a6c2c90601 0x2546360894f8dde 0x255625e895386de 0x197a4abc5b10bb5) (w 0x2566380865f8dde 0x1c924adc5d304ca 0x1ba4301495d81a6 0x72a4afc0030c96)) (q (w 0x1bbc31f49618562 0x25824b1c6df0c7f 0x11dc2124961853e 0x43c22b843e92cb) (w 0x259e1618300821f 0x94e12985b50b45 0xa8615082b50395 0x12f415ac8d30ba5)))))) (q (q (q (q (q (w 0x25ae164896988fe 0x168a304c60b0c11 0x1b1c356460b849e 0xadc2e946638cc6) (w 0x25be12781ca92db 0xbfa4b8c5b30b45 0x12fa4b9c4b911c2 0x77c2c6497587ca)) (q (w 0x234425c49778b26 0x16344bb854092f3 0x25ee2dc81ca92ef 0x227a4bec66304d1) (w 0x1b1c348489f8196 0x6bc1b786430d23 0x190e10f850f07ca 0x414314c6150c51))) (q (q (w 0x260605f810292ff 0xa4c1c3eb0979 0xc424c2c6050c06 0x15024c3c1ff03f2) (w 0x15062c785930746 0x1b6a4c4c0570205 0x2fc07f498b8ca2 0x6644b78270931b)) (q (w 0x92412e498f82ba 0x191630a86449323 0x72a30ac6150cc9 0x143c1b746658322) (w 0x7024c9c05d07ca 0x254425f495f92be 0x192e32581c0932b 0xdfa4cbc05d06d9)))) (q (q (q (w 0xa5c0e546998d32 0xabc14e81ca9333 0xabe37186e0853b 0x1b8c34746e18d86) (w 0x1c4a4cdc6250d1f 0xc02389c3e507d6 0x180c457499d8cf2 0x324135499f8c0a)) (q (w 0x17fc2fe80029343 0x17fe16789a08bfb 0x19024d1c2dd061d 0x269631286418dc6) (w 0x1ab635686130b9d 0x25ea4d3c0bf0855 0x15c38a452b8a56 0x26a6066810292f7))) (q (q (w 0x181430188af0006 0x181637786228c07 0x22be07f86238cf2 0x25e44b249ab8602) (w 0x16c42ee497988ee 0x26be065876c935b 0x7dc2a882bd1315 0x4124c5c5cf0ba6)) (q (w 0x15cc25e49b180a6 0x26d631181029367 0x17408149b78606 0x10ac46884bc9373) (w 0x266e4cd810291a3 0x26ee3b9805d0ed1 0x168a4dec47f0ba5 0x1b224dfc41504a2))))) (q (q (q (q (w 0x270e25c89c192fe 0x10324e2c8e1097d 0x24e04d8093074a 0x121c1bf86fb0d6d) (w 0x22e100808a874b 0x2662100c21d0605 0x98c180440d8546 0x1ade296857884c7)) (q (w 0xc0a37dc963035d 0xb242e94963915e 0x1740d74999890a 0x3c07a49c78a1e) (w 0x76c12e49c98026 0x272e0ef85c30b36 0x173a4e6c0830135 0x101c1ba49cf8a8a))) (q (q (w 0x274e377870093a3 0x184e31386130ba5 0xbd60e181c505e9 0x2756003800501e9) (w 0x275e07484190865 0x72a4ecc4110865 0x177a14cc2990552 0x18a407e42a98932)) (q (w 0x92c0b9825c93b7 0x266c1b749dd838a 0xfc02082729337 0x284012882293bf) (w 0xc8432e49e19322 0x15e447f84d68cbb 0x1bbe37786de91ff 0x22624f1c6dd0af9)))) (q (q (q (w 0xb6c14c49e5890a 0x13324f3c3170632 0x27ae22e89e987f6 0xb5a366c9d30d99) (w 0x274e18983190476 0x24f2367c6e30d9d 0x123c26546e381c6 0xcd427349ed87ee)) (q (w 0x5dc05f827293df 0x1a36377868c93e3 0xb5416d823b0395 0x1baa377c3130632) (w 0x27d621389f39146 0x9fa4fbc2d50395 0x116c2e4410d821a 0x27ee16f826e93f3))) (q (q (w 0x27f628884fb105d 0x97248dc1fb1235 0xe8c26649ff8b3e 0x280e1d780789403) (w 0x1032304c6090005 0x141c4304a058462 0x6741394a078a1a 0xc5c16d840c9413)) (q (w 0xbbc4914a0b8632 0x1774101826e9247 0x9ca506c5b105de 0x283e124889703fe) (w 0x72a508c6fd0ba9 0xdba509c5b5141e 0xfa42a2857d0d1a 0x28562a285788d1b))))))) (q (q (q (q (q (q (w 0x19fa50bc5430bc5 0x7e413a467f8d02 0x286e49188969433 0x109a50ec33b09b5) (w 0x287e24289991292 0x1722510c21d0e39 0xb7c44b4a2383c6 0x9245068960944b)) (q (w 0x289e29585dc941b 0x28a6202851306f1 0x28ae43082210e2d 0x3de07c800d01ed) (w 0x3e60a382d7062d 0x1b8a516c03d04dd 0xa6c0e546e384be 0x7f44d64a2f8556))) (q (q (w 0x286418b4a31945e 0x1a043184a1985b6 0x28a61aa8a288c63 0x17842ef855d0a55) (w 0x144428688329467 0x92406d88dc946b 0x282c50286ee91bb 0xa8c11d8318940b)) (q (w 0xee01d808a9417 0xd92045c5270ad9 0x149c2b443658642 0xd8619083608ad3) (w 0xd7a267c325099d 0xc7c199435f8642 0x6860ae81a08667 0xd8a0cfc15d033d)))) (q (q (q (w 0x149c2b543638642 0x1496292853e8ad7 0x5d20b9c15b02e5 0x56c48d417582b6) (w 0x14d629085348a7f 0x62a0c3c159030d 0x5640c4418b82b2 0xc6e18d832c8313)) (q (w 0xd22196c31d0689 0xc741a34345863a 0xd262918552868f 0x5b22a8c5230aa1) (w 0x3ac489416d82ae 0x15b607688ea8aa7 0x2872475c0651261 0xac44e5491389de))) (q (q (w 0x24c60e489dc9237 0x242a1c6c38d1169 0xc3451848b58906 0x1a3627a868c861b) (w 0x5aa458c0111161 0x181c001416b82ae 0xe30080028c0f 0x70200dc60d0035)) (q (w 0x19240e046018c8e 0x70632681c08c1b 0xdfa323c69506fd 0x1a6c1bf46498d2e) (w 0x1a5634e837e8c9b 0xf021bfc69f06fd 0x1abc21d43c18d42 0x18b637f862c8877))))) (q (q (q (q (w 0x10ea1e0c6ff0781 0x1b1c313443b8dfe 0x18be363862e8c4f 0x187a315c6810c55) (w 0x1bdc300461f8d02 0x191e37b86468c03 0x1832001c6f90005 0x1be4324460d8df2)) (q (w 0x18e637486388c93 0x702340c6e90d09 0x1b6432641c18db2 0x186635e86188c9b) (w 0x1a1a30ec6bd0c39 0x1af435d46858d7a 0x181e35e86068d0f 0x19c234ac6bd0d29))) (q (q (w 0x19cc31e46718ce6 0x19ae339866a8c7b 0x196230dc6730c35 0xe1c00b46598ce6) (w 0xc8e1918016870f 0x5a18fc31f002d 0xc9400b43218642 0xe0e1c18016864b)) (q (w 0x5a339c7b7002d 0x204400b46979036 0x1a763fb80168d37 0x5a34fc825002d) (w 0x207c00b46a1904e 0x1aee40a80168d5f 0x5a35ec7df002d 0x1cc400b46c7903a)))) (q (q (q (w 0x1ba640b80168db3 0x5a37bc7cb002d 0x541c740178ea6 0x1be63c9838e802b) (w 0xe3a005c00b071d 0x1e9437c40118022 0x133e0b084ce871f 0x19ca192c1610649)) (q (w 0x1e7c34b46738f12 0x1a6e3ca869a8d2f 0x1a7a34ec7910d39 0x1ebc350469f8f5a) (w 0x1abe3d386ae8d43 0x1af235dc7990d75 0x1e8436346bd8f1a 0x1b6639386d88d8f))) (q (q (w 0x1bda374c79b0dd1 0x1d2c00b46f78f16 0x1be64c78274802f 0xc321c6c3850719) (w 0x144584305860a 0x1444283882c861b 0x4400a88228dff 0x22ea398c87b0016)) (q (w 0x1854133474b8582 0x27943c9c7070ea7 0x17123cdc0d3059e 0x1ede29287a583ca) (w 0x5d2123c1fb048d 0x145c47581b703b6 0x248c1384175832e 0x1f7e49482fe8f97)))))) (q (q (q (q (q (w 0x1fde202851906f1 0x20463ea84ff0fa1 0x205643384ff110d 0x205e3f384ff0fd9) (w 0x206e27f850b1059 0x207627684ff10d9 0x21923dbc7b70b81 0x130a40fc5a50b4e)) (q (w 0x209e24a882587ee 0x22c63b982c10fc1 0x169c45dc5a90fa1 0x10841d487b69217) (w 0x263e22d88bd0b62 0x272e2aa819509c1 0x28bc18282e3062d 0x8bc11c89f6860b))) (q (q (w 0xc5a4eec3190626 0x28bc11789e585b6 0xc1418949dd93ba 0x27de2a185d0860b) (w 0x20d250ec59709ce 0x28c619a83511326 0x97251bc2810605 0x24c41258a39804a)) (q (w 0x7ec51dc1cb1263 0x28f618c83131236 0xdc251fc3e506e1 0x77c48b4995932a) (w 0x257a48bc5c90b8a 0x177a4afc17b0302 0x150c2bc4a418b62 0xa9c51e4a438a5a)))) (q (q (q (w 0x940f18172947b 0x17242e2859b04ba 0x8e411781ca948b 0x2926022809c948f) (w 0x1362525c0c31309 0x293e2a28a4d82fe 0xb2c0d581650c9d 0x174a528c2cd04c2)) (q (w 0xf8c1bf4a5388e2 0x14c41bf4a5587b6 0x295425e857f08f6 0x18243038a5114a6) (w 0x3fc02880490186 0x182452a4a57820a 0x14c42bb4a5994a6 0x29760d2826a94b7))) (q (q (w 0x15cc52a84710b9d 0x173452d837e94bf 0x297c25e847b08e2 0x174252dc2cb0ca2) (w 0x23f42bf4a618ae6 0x11cc25c48fd897e 0xa541698473888a 0x183452a86670cda)) (q (w 0x199e13d86510c02 0x6ba336c24b0219 0x176a531c10304c2 0x15e425c854308da) (w 0x239c2e2852d0882 0x29240814a658b62 0x12f2524c0c907aa 0xc0a533c57d0b9a))))) (q (q (q (q (w 0x148c2bc4a69843e 0x55c0d54a6b8a42 0x105c087415782b2 0x298a087c5b3093a) (w 0x1c5a0acc6450c52 0x2942531c7790286 0x14402480c30c0e 0x2946314815901fe)) (q (w 0x14d24f0c0f113c1 0x182229ac6950daa 0x12e236ac0510092 0x30c1334a6d91a6) (w 0x5a40be860914df 0x29bc36a81b1035e 0x3bc16e827094e3 0x1fbc3c18a738492))) (q (q (w 0x1434281886294eb 0x29de23884b88a07 0x3fa53cc18b0355 0x249a4f8c1ab13e2) (w 0x249e25f857f0882 0x29ee3f982e50ed9 0x29ec16e82df0f0d 0x29f61d6852494f7)) (q (w 0xb943c14a7f8b86 0x2a0e24d87309503 0x2a164d68a41079a 0x19a2543c5b50b89) (w 0x41214ac2950382 0x39c19246698c0a 0xdd4219833101da 0x10442d184cf06a2)))) (q (q (q (w 0x2a2e05c875a9513 0x2902546c0b90ec9 0x169c5454a8f85ca 0x1d9452b875a9517) (w 0x2a4632286290172 0x1e253bc44514ed 0x26c1ba83ab0472 0x1a8403e8353012a)) (q (w 0x3fa549c0af0176 0x2a4c3c38a958192 0x1bd431487211072 0x15c02e8045022a) (w 0xeac03c4a9387aa 0x2541ba81cd152f 0x1f41a981ab02d6 0x3fc34b80c304c2))) (q (q (w 0x1c5c41680af0176 0xb3c1658a570ef2 0x18a430a83d51526 0x1b1437588bf0c8a) (w 0x45437882af0de6 0x124028805d008a 0x25637a815900ae 0x2ec1a980af063d)) (q (w 0x16f4236842f0842 0x249c25e87af1072 0x17404a8a6711fa 0xabc548841102b2) (w 0x22fc37986c50de2 0x1de204ac6f50dd6 0x294c52a8a71152a 0x14452c8a92822b)))))))) (q (q (q (q (q (q (q (w 0x18a407f8105019a 0x185453786eb117e 0x144304416b8dea 0x6ac0d8817d0b7b) (w 0xdfc538853503ae 0x12f42228449077e 0x5ac2bf857d097e 0x18542dd809514de)) (q (w 0x1bc41578a910c8a 0x1bac45f86f30d8a 0x295c53140958dea 0x219a0b5c3eb059e) (w 0x18a40b58a598b4e 0x1bac45f86f50c8a 0x1bc415786f30d8a 0x29c4531416b8b5e))) (q (q (w 0x294c08a8a550246 0x11cc3c3411587d6 0x1c84538814314aa 0xfac0b5811510ce) (w 0x1bd432286290c2a 0x1bcc36286eb117e 0x30c2de41158b5e 0xdfc07f8105019a)) (q (w 0x12f42228449077e 0x25408a857d097e 0x22fc36282af1522 0x1bac37986f10c52) (w 0x247204ac5af0dea 0x2ec07f86bd017e 0x1bd43148411015e 0x5ae2d387e6822b)))) (q (q (q (w 0x26ec239c351085d 0x11fc2a2897f0ef6 0x16f623684110346 0x9244c8816313e1) (w 0x55c04a816a923b 0x247437882af14d6 0x16bc37a86290c8a 0x17a453240958a06)) (q (w 0xabc37986c5012a 0x25628185af0de2 0x26ee54689670ea1 0x18a41618a570ffd) (w 0x27c6535864502ae 0x27c41808a710ffd 0x185433f8a7714aa 0x27c6535864502ae))) (q (q (w 0x111403b810b0239 0x12452a86190c0e 0xa34328864f00a2 0xc0c15c82bf02b2) (w 0x19fc4f8880d0602 0x29ac32281570c56 0x26ea08ec3e307d6 0x4e43a846198172)) (q (w 0x19fc08e86188273 0x1bcc36286eb117e 0x16bc37882af0dea 0xa4c1638650823b) (w 0x19ac03b811b04f6 0xa3418140778c36 0x1dc0df81bd05a2 0x12430480ff013e))))) (q (q (q (q (w 0x18a433f897f00a2 0x19c432281570c56 0x27e2d387fe80ef 0xfac37a80770592) (w 0x1b1453b8a5507c6 0x1bc41578a6b0de6 0xd4c34e40778b5e 0x3bc05780bb0866)) (q (w 0x26f43b7411b8822 0x1fe43ee811b037f 0x16ec12a80770602 0x1bac45f86f50cfe) (w 0x1bc4157892707ca 0x46e2d786f30d8a 0x2ec21983530d41 0xb143c380ef015e))) (q (q (w 0xc04181828d0cce 0x46c40687f31072 0x19fc2dd82551516 0x29ac37a864502ae) (w 0xabc493811d07ca 0x16bc37986c50de2 0x4e4388411b8822 0x4e623685d2823b)) (q (w 0xc043ee80ef0862 0x19fc2dd825500ee 0x1bd420886eb117e 0x17e408d42938b5e) (w 0x254281856f0966 0x2bc05d869c8237 0x3fa168c7f90ada 0x267c325456d8186)))) (q (q (q (w 0xae415f861982b2 0x19fc181828d0602 0x18a42b6864502ae 0xb4454a876e8c37) (w 0x18ae37a86290c36 0x11454482490229 0x133a08ac6f512fe 0x3bc2d1843709be)) (q (w 0x149c08a87e10492 0xb4418082b70bc6 0x104437a867f094a 0x1bc41578a6b0c56) (w 0x263421941158a06 0x168c26782d186a2 0x20143fc87dd0492 0xd441ba44df8822))) (q (q (w 0x171c2d1841f099e 0x1dcc022852d0492 0x6bc2bc877f0eda 0x199c0f881f7058a) (w 0x29ac0ab85bb04aa 0x23f41f283d50822 0x137c181828d0602 0x19fc545862b022a)) (q (w 0x29ac37a86450c52 0xf941ea85cb012a 0x1b1408d85b111fa 0x16bc37882af0de6) (w 0x3bc21840958a06 0x46e0bf84da822b 0x10bc19a83511002 0x1b2c37a861b0ff2)))))) (q (q (q (q (q (w 0x18ae20885af0dd6 0x199e167847f0ba9 0x254335c5a71031 0x19c6538837e812b) (w 0x299c1ce83bf0872 0x12fc25e857f0afa 0xdd20abca6b02ae 0x169c41e4711869e)) (q (w 0x1d8204ac0950eff 0x2ec18f499f8172 0x10cc21080ed01ce 0x21bc25c83510882) (w 0x14cc2bc85450b9a 0x1eac16682cb0ca2 0x26ee20888790f52 0x26f630a864514e1))) (q (q (w 0xd4409cc139085d 0x1b4c3838a4f10de 0xf9441a87a9137a 0x208443c8a7714aa) (w 0xb3c4dd878294af 0x21e453b8a5514ae 0xf9441a84111042 0xd4452881389377)) (q (w 0x1b2c45f8a4f10de 0x1ea436486bf0c8a 0x4e6208882110f2 0x18a40ac856d0da9) (w 0x26ec52a86e7137a 0xf9441a813914ee 0x4e641088790f52 0x1a4c36aca31085d)))) (q (q (q (w 0x299c1bf846d137a 0x21e43d48a77097a 0x15fc29884111042 0x1514437854b10c6) (w 0x18624ddc5030afa 0x26f41bf46198596 0x22fc2b6861914a6 0x26ec36486bf0c52)) (q (w 0x14cc298854d0a96 0x1ea4281857f0afa 0x15b6431882110f2 0x12f4437846d0da9) (w 0x1b2c4a786c5149e 0x15b436e86df0dca 0x104443185030272 0x17122b6c88b133e))) (q (q (w 0x239c5428619875a 0xd2c45046d58b62 0xeb422987309377 0x29462d888e70b8a) (w 0x23ba52bc46311c9 0x10fc21780a30176 0x295c39884530936 0x16c420887ab1376)) (q (w 0x32454086d494cb 0x186c081880911b2 0x208443c85bb0c52 0x1b9c47e461b8b96) (w 0x2e43b0861b0d92 0x299441a805d07ca 0x15b6281856d0b62 0x186e31486451239))))) (q (q (q (q (w 0x10cc07880bb0649 0x21ec2678a3113ae 0x3c4411491d8822 0x1cc41a589d70866) (w 0x24742d185b30176 0x20d452b861b0d26 0x924208850307ca 0x1cc248ec56d0fde)) (q (w 0x10c4518c4a3093a 0x186c3644a6781de 0x299a30dc47f097a 0x249a533c41114ae) (w 0x1744bf86c90dce 0x29d42fc8a67106a 0x222c48e861b0f06 0x1fbc2b785030966))) (q (q (w 0x15b604a88470ada 0x19a436086df11f9 0x299441a805d07ca 0x211c281856d0b62) (w 0x2ec1904095812a 0x10bc218835301ce 0x104452b8a310f56 0x186e2a284d68adb)) (q (w 0x1b7e19a835110de 0x191430a89f102ad 0x4400a869c923b 0x295c493c49b0016) (w 0x20141b3862b1376 0x15fa315c4110fea 0xf941b881b109a2 0x247440649f180ba)))) (q (q (q (w 0x1b1437588bf0c56 0x27c43fc87f514d6 0x1a4437882af0ffe 0x16bc37a86450de6) (w 0x1dc14981be8c57 0x1bac45f85bb04aa 0x1fec31585af0fea 0x11b408a85bc80ef)) (q (w 0x104403b84bd0afa 0x1bc4157862b0fba 0x1fec3a886f30d8a 0x16bc37a867f0606) (w 0xa9c15982810a06 0x16c426f4077812a 0x18ac03b8115901a 0x1ffc3fd875113e2))) (q (q (w 0x191434882af0606 0x1bcc378867f0c52 0xa0428185af0dea 0x1de04a82a70566) (w 0x4e6410813902ad 0x10cc07880bb1045 0x1b7c09c87ef13ae 0x20d42088a651116)) (q (w 0x1b14431850313e2 0x1b2c31f894f055e 0x19e433d867d114a 0x20243b083030cea) (w 0xa9c1598077108e 0x1a8203bc0950502 0x256440800b0022 0x200409cc5e91481))))))) (q (q (q (q (q (q (w 0x46c43984a510e6 0xc5208dc33506a2 0x29cc3f3415785ca 0xf8c25f41bf8ffe) (w 0x50c539870e8527 0x16f60668a4a89bf 0x18ae25e85730b9d 0x11fc3e680ef0edd)) (q (w 0x19ee10f862b08da 0x41236fc05d0209 0x19423a8c265034a 0x247652f8a610596) (w 0x3fc18f80bf11d1 0x20e421080af0176 0x110423688c50f5e 0x27c620884bf097a))) (q (q (w 0x46c1a882e510e5 0x2a3a08dc411085e 0x46e08d88390bd2 0x16c4267824d0b45) (w 0xd4c439886b01e6 0x1044217843106a2 0xadc52e810290d7 0x1dcc2f48a410192)) (q (w 0x293408d886b1072 0x21ca08dc25f01f6 0x231441c8a4d05a2 0x46c23684b90882) (w 0x27c42b9811b8822 0x1f7433d811485a3 0x1b7c37588bf043e 0x1bd431486f30d8a)))) (q (q (q (w 0x10c208ac5030b5e 0x104425e846d131a 0xd44493842e8cf7 0x19ec2b98a4d1002) (w 0x19ea493c80d1376 0x1de40df8a4b923a 0x1e7442e862b08fe 0xb7c3f341bf9032)) (q (w 0x15cc2f4811b062a 0x1ffc0df89f110ce 0x87c10686df0b4e 0x18a430a82170422) (w 0x1bac45f86cb0dea 0x140c2d786f30d8a 0x1f8c52d87508237 0x18ac23f87751346))) (q (q (w 0x185410b8211041a 0x1bac45f86f50c52 0x1bc415786f30d8a 0x210440987970b5e) (w 0x1f8a0dfc21f0ff6 0x12fc0f387751492 0x118c29282e505be 0x231447383150882)) (q (w 0x1c540df884b0bd2 0x15bc08d883d0ff6 0x1dc10f8221041a 0x1bcc36286f50c52) (w 0x298a08dc5030b5e 0x15cc2d385cf08fe 0x22fc11081150cf6 0x18a437986c50dd6))))) (q (q (q (q (w 0x6fe28185af0dea 0x18ae11085a714c5 0x199e23f89b30ccd 0x6fc333862b013d) (w 0x1b1437588bf043e 0x6fe28185af0de6 0x9405780f10d41 0x1fcc124825d0862)) (q (w 0x26ec2b440258822 0xb8c3f0886b09a6 0x17a42ef895705be 0x9620880250b62) (w 0x1104315c8c514b1 0x137c012846d0972 0x8842b780fb022a 0x18a437986c50dbe))) (q (q (w 0x6fc28185af0dea 0xb4610f82d0804b 0x293421783511001 0x19ec0a98573094a) (w 0xb443fc880d0172 0x104436f81bf004a 0x185410f84b301f6 0x1bac36586f50c52)) (q (w 0x140c2d786f30d8a 0x6fe0648266804b 0x1dc08d80250efd 0x85c1088a4a804b) (w 0x87c401878f0fea 0x1b7c3fc8a57124e 0x20143fd8411022a 0x22fc3628025054e)))) (q (q (q (w 0x1bac37986290d96 0x87c28185af0dea 0x277c219402580ee 0x2bc05d882301e2) (w 0x23a208ac4110492 0x2bc411811b81da 0xb4620884210662 0x293c4c9817d0689)) (q (w 0x2294365868f04ca 0x17408286210c4a 0x193c16582d1106a 0x11ec34c86950d02) (w 0x12f4220844908da 0x208443c87a9097e 0x1d420beca77108e 0x194430a86290596))) (q (q (w 0x84448e8a550e0e 0x11fc3c144df842e 0x29dc26f84bd02fa 0x21e43d482170422) (w 0x1b7c41a417d9042 0x69408142178ada 0x85c3c180c90bfe 0x5f436486150c52)) (q (w 0x18c4092417d908e 0x137e45f85d2834b 0x4543f7850302f9 0x1dc42380b90ec2) (w 0x7c0394115804a 0xf4421b80970066 0x79c4ab83c50796 0x294423185250942)))))) (q (q (q (q (q (w 0x236453288c511ce 0xa9c20881151116 0x9442388090e3a 0x1dc1068221043e) (w 0x15bc0d180fb0b76 0x218a03bc81f004b 0x5f644481158b56 0x208a012c02500ee)) (q (w 0x174203bc0e701da 0x1752110c1ed03de 0x239a333c1ed03de 0x17b40ab467b8bd2) (w 0x1d464fb859082af 0xfbe1f786470d45 0x2902351c5e512ad 0x80c4b0478f85e2))) (q (q (w 0xdfa293c15d0a4e 0x50c0ab46598cb2 0x7bc0f584d882af 0xee41df84d68f2f) (w 0xa9c1528762877f 0x201631486f48feb 0x1a62420c5550b25 0xa9c473486b87ae)) (q (w 0x2476153899091d3 0x1fb2493c2df0621 0x264e3f887dd0be6 0x173a4f8c53905ad) (w 0xaf42e949f78a46 0x17942f488069493 0x20342f988869497 0x17b44464a4f9496)))) (q (q (q (w 0x293e52788851016 0x16ba402c8050b5d 0xdba52dc6410de2 0xedc2e74a5d80ba) (w 0xbfa52fc47b097a 0x1a5a530c2870576 0x2ec1a98a67815e 0x20b2539c4110866)) (q (w 0x3fc05f8a730dbe 0x2a062d786f50c52 0x2a1607f80bf14e5 0x26a2544c0510209) (w 0x4434b49a98092 0x6c2545c00b002a 0x19da546c16900a2 0x2ec34f46778822))) (q (q (w 0x2a4640280fe951f 0x2a4e08289a50361 0x24a618189290b5d 0x255a54cc47b0ba5) (w 0x14e44734a9b8ab6 0x202a54fc2b1153b 0x17944654aa18b4a 0x2fc0bb82769197)) (q (w 0x2a9600a83209547 0x2a02553c6db0aa1 0xf541bc4a818b4e 0x1b042368033097a) (w 0x2ec21780a1063e 0x2a1453984210c0a 0xd44274879f0822 0x141c37f84fb10b6))))) (q (q (q (q (w 0x22540814a739502 0x10cc23680bf0972 0x1c5a542c411085e 0x11402b83790812) (w 0x13a45398441150a 0x13ec42d8351140e 0x29ce54086ff0a0e 0x27c618a89f10b29)) (q (w 0x193a540c55d12c1 0x1382542c20f042a 0x2a7a554c5590332 0x4435d4aab8bca) (w 0x1aee42180150016 0xc42421c2db0621 0x29cc3bf4aad85ba 0x12f44a8837094e7))) (q (q (w 0x2abe26f867492a3 0x6ba169c66f05a5 0x12fa337c301128e 0x23b2558c05d1382) (w 0x112c4cf4ab394da 0x2ade5398114956b 0x2bc4118353085d 0x2ae620880bb08da)) (q (w 0x2aee1a980f10865 0x2ec55d80af1045 0x248c2ef4abd8822 0x2afe2d885e5153e) (w 0xcd4560c411086d 0x25fc349836f1587 0x1744318509096a 0x12fa562c46d106a)))) (q (q (q (w 0x19a433c495392a6 0x2b1e14282ff0cd3 0xaf4564c0b90ec2 0xcd44a983dd120a) (w 0x21e43d48411086e 0x17443185091042 0x193a565c215041e 0xc0c15e82c7051a)) (q (w 0x1d84566c6690602 0x2ac41ee86950172 0x1e0c0778ac51596 0x222c23d847108fe) (w 0x1ea43d5846d157e 0x220c410887b10f2 0x2adc4448809004a 0x211c3f7883500ba))) (q (q (w 0x2a0436a4ab194e6 0x179454f8923135a 0x2a06444887b0f56 0x2b161428aaf05fd) (w 0x241435882bd089a 0x11144cf4acb8c8e 0xe541eb8acb159f 0x2b4e4e084bc95a3)) (q (w 0x208443c87a915a2 0x2a04445820f042a 0x202441a805d1106 0x1ac4566844c95a3) (w 0x191e02e86470d2a 0x208443c87a9159e 0x1b2425e839507ae 0x20d402e8ad112fe))))))))) (q (q (q (q (q (q (q (q (w 0x20244418a811116 0x2a0652489048d63 0x1fbc55886b11385 0x17455b8025108e) (w 0x28ea358ca73106a 0xe842e049c392c2 0x7ec39885370b22 0x255c2ee849b0942)) (q (w 0x179454f89c30aba 0x222443d87ab0b62 0x112456389049387 0x1ea41078215133e) (w 0x174404882110f2 0xdc41cc8646933f 0x12d44cf897f0d26 0x142441088790f52))) (q (q (w 0x2024161805d10c6 0x180a323c47108f6 0x1854314869914de 0x2654364832b0652) (w 0x180e02e8509097e 0x83c10a8ac91209 0x208443c805d0f52 0x229431f8a70933f)) (q (w 0x267c18086750cf2 0x191c30183dd06fe 0x21e43d4847b08e2 0xb0c43185091042) (w 0x83c56546479012 0x21e43d48acf042a 0x220c4e1888b1042 0x18fc338499f8346)))) (q (q (q (w 0x19d433c8a53114a 0x267c4bf83010e0e 0x1ea4569839507ae 0x218c284882110f2) (w 0x191c40482c300ba 0x68c44189c31116 0x1afc45f88ec8ce3 0x191c3388ab2933f)) (q (w 0x20d435889c31116 0x9444188470346 0x191e5398ab71012 0xc02338c8bf0ba9) (w 0x2af43f746b19422 0x191c53988471423 0xb4651882d09477 0x19e4092811905fd))) (q (q (w 0x3fc31086050c5a 0x110416887830192 0x2e452b87611566 0x28ec55c82c30822) (w 0x270c44588890c8e 0x211c0128883156e 0xb4653988090346 0x191e03b8a310869)) (q (w 0x28ca4e1c8a504cd 0x289a51dc5ed05b2 0x17b411d823105b2 0x29c62cc8420944f) (w 0xa9c54f82d90da9 0x222c2f681151112 0x220c423887b0f56 0x1b56168802514e6))))) (q (q (q (q (w 0x261419a832b06d9 0x2fc06180cd086e 0x180c0ac86c886db 0x56602e8509097e) (w 0x2294347836d04d1 0x1a6408286210c4a 0x4ec0bb87610892 0x2242af83150416)) (q (w 0xb5c0e587310462 0x14e42cc85b50b66 0x11042e485c50a6e 0x21ec43c87a90f56) (w 0x17cc02e85091042 0x1a044d483448113 0x1a6431486cb149a 0xca436486bf0b9a))) (q (q (w 0x254c4ca84bf0c06 0x11c423d805d0a12 0x22441088790f52 0x11c423f878314ea) (w 0xa9c23686d508f6 0xb4441a8ab71112 0x218c42380251106 0x118c398436d94e6)) (q (w 0x16cc28f85570c07 0x170c2e485950b22 0x50c18a82d70a72 0xf541f3871d12a7) (w 0x1eac0d1820d06da 0x17cc153883510f6 0x220c1688ab71112 0x1b5423f8783004a)))) (q (q (q (w 0x1ea40ac436d94e6 0x20d4431882110f2 0x1d420acc47108f6 0xb5c4de85390e0e) (w 0x9140a18315056e 0xf9c1ee871d06fe 0x2241b6815907aa 0x11c423f878314ea)) (q (w 0x1ea43d5846d08f6 0x211c410887b10f2 0x1b5443188350a12 0x2adc44485f3054e) (w 0x94539888305a2 0x5dc4f0827282b3 0x4143128641035a 0xa9c124891d02c6))) (q (q (w 0x111409d876086db 0x28c416b8089062a 0x16cc29b87310762 0x172429c81cb0462) (w 0x17cc22085c50b6a 0x40a044c7ab10f6 0x1e0c16780c90c26 0x22602e88470112)) (q (w 0x40c06482170f05 0x17425b86c90c52 0x12de4548102842f 0x1e0a3a8c2cf0192) (w 0x1c74122875112a6 0x22410b83d507ce 0x17cc0ac836d0fde 0x1b5455b8889054e)))))) (q (q (q (q (q (w 0x68c41a850900ba 0x211c431887b0f56 0xb440128a731106 0x5662d588888113) (w 0x21ec2368a3b153e 0x222c44185ed0f56 0x11fc2b68782842f 0x9140a1831486db)) (q (w 0x16ac1b688888adb 0x27c210bc217108e 0x17cc12284090286 0x29cc10b886286db) (w 0x85e04482d1004a 0x218c3a8c5f302b1 0x104423948a99106 0x16cc186882288e7))) (q (q (w 0x17242e28539015e 0x10ba4a9c0b910f6 0x26a639889958696 0xa9c52b895308a6) (w 0x2ec45485ab1112 0x91402288630822 0x220c02b871d0812 0x9453982d1108e)) (q (w 0x11cc43748a98112 0x2fc56149bd89e2 0x18a4365810309b6 0x22224f0c6c90d7e) (w 0x27c62f984b9156a 0x26a251dcab50971 0x229c2ff49a98b66 0x2fc3c185ff8206)))) (q (q (q (w 0x1cc41a584350c8e 0x295c4d485c508a6 0x27c451d8889054e 0x11cc437817f13c2) (w 0x170a323c4110176 0x3242ff45818b02 0x220c32388468bff 0x218c50888a9137a)) (q (w 0xb440128a73108e 0x191e36a82170112 0x164404b853900f1 0x114c25683cd079e) (w 0x295c05c89531462 0x1d442d58889054e 0x211c25984110176 0x218c20482450b96))) (q (q (w 0xb4402286d50c8e 0x29cc44180570e3a 0x270a012c089004a 0x40c3c18621059e) (w 0x2ec21980bf00ee 0x28ea03bc3510822 0x104452b88891382 0x5fc2ff87831462)) (q (w 0x2844012807710de 0x211c04482170c8e 0x22b2012c6d514e6 0x29b42e9407792b2) (w 0x85e33483008113 0x72c4b085390b85 0x10bc01f80f285a3 0x11c434a43518862))))) (q (q (q (q (w 0x11c434c45ff88f6 0x10e4243464788f6 0x220400a8094890f 0x19c633886be812b) (w 0x1b5641c84a50ee5 0x40a3a8c8e10971 0x12e2440c1af134a 0x8c40e548a78896)) (q (w 0x56c12e423b8476 0x2a7c16c48a982be 0x2fc19a8436915b 0x254e44a84bc91c3) (w 0x5a4d2c35d0865 0x2a9200bc0b90176 0x1d224d4c34b06a6 0x4435749bd8172))) (q (q (w 0x19d24e0c877002a 0x1841bc49e19386 0x5e057801693e3 0xc840af8971071d) (w 0xb0c4e14971864a 0x2676302899c9387 0xc02267c529099d 0x14a616189c30cea)) (q (w 0x98a508caaf0601 0x81c2b4426382fe 0x28ee52089571463 0x173a536c4190645) (w 0x25da469c4b911a6 0x118c45e49778ab6 0x3243ba4a738a6e 0x1e5e3cb8300953f)))) (q (q (q (w 0x2a9606482c104cd 0x12f2557c3a90665 0xbc19643bf877e 0xafc0c182649563) (w 0xedc1d984d69567 0x2621dfc3bf156b 0xc0a55bc09b003a 0x11f425e42198432)) (q (w 0x2af60c6826e9573 0x272a561c49b085d 0x1b1437949cb8a2a 0x2b261f384bc958f) (w 0x26404d801d00f1 0x2b2e1f884ca803b 0xc12566c5f10b81 0x8ec4f2430585be))) (q (q (w 0x1bbe377829b145e 0x1a32567c555144d 0x24e425c468d8676 0x2b5656384bc95a3) (w 0x2b5e3df84ff0f89 0x26b2182c5e90609 0x17cc3774ad98bd2 0x151c19c84d68ddf)) (q (w 0x2b6e2a285d48673 0x2b763dc84f90f81 0x12f256fc50b0f89 0x3ac3394ae188f2) (w 0x2bc3394ae381ca 0x28b444b46738176 0xcec2154a2d8492 0xab423388c495cb))))))) (q (q (q (q (q (q (w 0x2ba6220808895cf 0x1822575c0d1084d 0xdfc21380c5019e 0xcdc45a83c095db) (w 0x135a1e0c8a30a96 0x1a3245ac42b11b6 0x1a2c1b7468d80b2 0x2bbe202859491b7)) (q (w 0x17424a4c949139d 0x5344ee4af18d9a 0x2bce068842893bb 0x183a57ac0270841) (w 0x178257bc4770586 0x10142614af98aba 0x2bcc4f985ae95f7 0x2bfe20584c895fb))) (q (q (w 0x16c42f14b018be2 0x2c162aa85da9607 0x372583c7050ba5 0x12542f040dd8822) (w 0x139a585c55b1613 0x12642f04b0d8ac2 0x156c25385e0961f 0x1bac4518af29623)) (q (w 0x22de45b80fe9627 0xd5c4504b15885a 0x2c664f082fe962f 0x6fa58dc0d10859) (w 0x10442174b1d859e 0x10bc01f8430963f 0x2c8e1d485249643 0x10da592c2c10601)))) (q (q (q (w 0x11b42614b2781da 0x14dc1994b2987aa 0x2cb602c81029657 0x28c62ed8a310bbd) (w 0x2082597c47711d9 0x104452b4b318cd6 0x4943178b069667 0x2c1e1ac84368c5f)) (q (w 0x2c8259ac04106f1 0x28042e44b378b32 0x223c47a874a9403 0x2ce6249811a91eb) (w 0x164259dc4910985 0x17d44884b3d83f6 0x122c2db843e967f 0xf0c1e285e09683))) (q (q (w 0x2d0e2098b40878b 0xe8c21085990b81 0x5042584b45873e 0x2d2620b8b20968f) (w 0x15f25a2c3a11689 0xb0c2e84b4b843e 0x2d3e05f8266969b 0x147a5a8c3f30b25)) (q (w 0xd341bc4b538346 0xf241e585da96ab 0x2d6623c84b896af 0x6da5adc361085d) (w 0x105c21841b7832e 0x2d7e07187cc96bb 0x18e06f8063020d 0x1322083c91904ed))))) (q (q (q (q (w 0x116c2104b6187aa 0x116c2f388bc96c7 0x2d9e0ca827296cb 0x62a54dc4951535) (w 0xbc413b418b8c72 0xe041fb897696d3 0xbac33649778bd6 0x10c41ae8a6c8cdb)) (q (w 0x7f42b54a6d886a 0x23de11488f696d7 0x6460c8822d0371 0xdec1e5803706c9) (w 0x7cc0c34b6d86e6 0xce25b7c4d709b6 0x142c2d7433989ea 0x4400a86d896e3))) (q (q (w 0xaa25b9c73f0016 0x21b2154c5990bce 0x26b25bac4f90a16 0x3441334b779246) (w 0x72a5bdc8a516f3 0x17142e081e504fa 0x21dc00589c096fb 0x270620b8ac290ef)) (q (w 0x239221ac0e30869 0xf442b448e588b2 0xecc1a342098412 0x2b0e23b84268ad3) (w 0x11dc45bc8b7084d 0x17419d889e96ff 0x2e0e16d8abc9703 0x2e1602b821d042d)))) (q (q (q (w 0x1e72483c0f1120d 0x287a3cec7a90b4e 0x29407a47a98196 0x1a0436b40a58326) (w 0x2e1e02b8104943f 0x198633086cf09b1 0x2e2622e85250b85 0x17425c5c5551359)) (q (w 0x12fa4acc2c312b2 0xf2c1af4b8d8896 0x2d425c7c8df09c2 0xd542714b518ab6) (w 0x79c2924b91832e 0x2bdc5614b93875e 0x13325cac0d115ef 0xf5425e4b978786))) (q (q (w 0x77c2924b9988da 0x14dc20085949737 0x280622e8a00973b 0x2e2a5cfc6cd139d) (w 0x17ac4134b8b8bca 0x136e27684da904f 0x55a5d0c4ed09b1 0x14540c84157848a)) (q (w 0xe36229838c8323 0x25da30dc4eb0c35 0x140ba438b8716 0x25de2f3898e82eb) (w 0x22b229ac5210a69 0x17d44ee48ad8bda 0xf0624183c0931f 0x12ae2558389095d)))))) (q (q (q (q (q (w 0x5d2257c4f11499 0xf641e0417580ca 0x13ec283885a8783 0x1f1c036871c93bb) (w 0x2e8e0b7891c949b 0x255a4fec9fd15b9 0x17ac57f4add8bce 0x14e411e859495ff)) (q (w 0x16cc22b8914974b 0x24561d485c888af 0x101c2664ba78666 0xcec06284289753) (w 0x2eb613d82649757 0x135a5d7c1ef09b1 0x217c5454bb18676 0x2ece2d885a29517))) (q (q (w 0x2ed629c82b10b91 0x2ede228845d1515 0x15740f28b7d1465 0x14dc545848b12ae) (w 0x2a6c5db88f10b82 0x7962d8879f10be 0x222a5dbc0c5084d 0xcec2144bb98b4e)) (q (w 0x5b60e7816c9777 0x212a0e7c81f1111 0x1e1a5dec47f08f2 0x2ef65de877508ee) (w 0x206c43085051065 0x1a5c2d38822977f 0x2f0e2b185e29783 0x20f43bc80d315a1)))) (q (q (q (w 0x21ea5e2c5a70fce 0x213242fc85f0b4e 0x1214213487b8b4e 0x21525e4c0d3178f) (w 0x169442b4bcb90f6 0x2f3e2d28848979b 0x2f461f583e71065 0x13225cbcb97098d)) (q (w 0x273a22fc40108be 0x34c13548d591aa 0x12042e74bd3859e 0x2f1e0658bc697ab) (w 0x2412344c689068d 0x2f5e3ce84810906 0x40a5ecc5e70f1d 0xe5425c4bdb8196))) (q (q (w 0x1e744c54bdd897a 0x257e3ce895e9317 0xa2fec79d0bf9 0x1e7430440038f3a) (w 0x26163ce89848c13 0x193a303c79d0c0d 0x1e74328464f8f3a 0x192e3ce864a8ca3)) (q (w 0x1832300c79d0c01 0x1e740e0460d8f3a 0x2a063ce8a808383 0x2a12482c79d1209) (w 0x1e7414a4a858f3a 0x16f63ce85bc852b 0xbfa3cec79d15d9 0x18ec0c44aed8592))))) (q (q (q (q (w 0x13b43f44bdf8c0e 0x193435a4be18fce 0x15444c286d68c9b 0x22444b283bb067a) (w 0x18d630386348d6b 0x163629b83fd0b19 0xbfc18182b91509 0x2f9622d873697c7)) (q (w 0x290421e83cd16e5 0x23341d685e915b2 0x2dca5f3c2a70cf6 0x11e45e24be988a6) (w 0xb7c46684230882 0x2f945f382e50e4a 0x12845b94be5919a 0x1d0a5f5c957087a))) (q (q (w 0x2fac39a8be597ca 0x19ec46683ad0bd2 0x9341a84beb854e 0x2f9439a825d0b42) (w 0x19ec0f18beb0bb2 0xb6416f82e5054e 0x78e39f872717ce 0x176620c80e90861)) (q (w 0x6d21d3c3a71229 0x1992010c1b90042 0x1cfe272866582ba 0x25ba48ac1ef0aa1) (w 0x25be13a87cb031a 0x2f96198801f06e9 0x2c9a5f3c03706bd 0x5fc4d04b2786ba)))) (q (q (q (w 0x2fae0cf826e9343 0x2faa5f6c17f035d 0xdaa516ca2d0492 0x34430b4beb8676) (w 0x1a26304868897df 0x139c13b8335134d 0x2fc62d38a8a934f 0x9e01380a30641)) (q (w 0x2d8a051c0d10a51 0x104457a45298822 0x24125fac45b17e7 0x9241374bf7857e) (w 0x2246451889097f3 0x1bd430a817f1211 0xa3e14789049213 0x2fee15b80bf04ed))) (q (q (w 0x6c25fec0cb1139 0x28e40b94bff80ba 0x242648485ae9803 0xd82601c6510db5) (w 0x25145bc40418082 0x11dc1f288d4928b 0xb0c3c985d496f3 0x2eea3c9c47701a2)) (q (w 0x11b45754c059146 0x1d463a8830295d7 0x14c629985311209 0x273a603c6690605) (w 0x2c6a4a5c33b1296 0x8540d84b1b88ee 0xd0c26d416582ca 0xe6425f41818302)))))))) (q (q (q (q (q (q (q (w 0x19521a1c3dd06e2 0x89c029804b0006 0x195615e85d08007 0xfb2604c3b30849) (w 0x14430343ed80ae 0x1741b84c0b820a 0x12f42218a5486e3 0x33c30444438972)) (q (w 0x124c3e64c0d818a 0x74c2bb40ef81de 0x27d42d741d38afa 0x303e109864e93eb) (w 0x18360c4860d0c6d 0x304616382bd0c9d 0x273a18bc2dd062d 0x30563758c13917e))) (q (q (w 0x305e0f881f709b1 0x15fa3efc7df0b5d 0x33c0804c1983b2 0xa346084c1b8092) (w 0x2f6624c8bd8983b 0x213443281e510cd 0xdfc2408a4883cb 0x10941dd85ce983f)) (q (w 0x308e0a284cc9843 0x2bfa2b4c5690849 0x17ac2f04aff8932 0x30962aa849905e2) (w 0x309e15385f51489 0x6ba614c57710e9 0x9aa0b6c1ad02da 0x20e20d6c5d109aa)))) (q (q (q (w 0x6be3f0877317b2 0x9ae15385f50631 0x1d1a535c21f14d5 0x78e395874503c6) (w 0x9c2509c85f1425 0x5740e5496d92da 0x9c413982d505b6 0x9241394c2b90be)) (q (w 0x30be2ac84e6985b 0x1de203ec07d0085 0x1f9c426886717b2 0x2ddc16f87909863) (w 0x192a619c85f135a 0x1ea61ac2bb058a 0x233442b407b83ea 0x1ff20fac8590f9e))) (q (q (w 0x4e261bc5f10be6 0x17d442c4c3985be 0x57c0ae826e9877 0x17a42f387fc987b) (w 0x30fc61d880c987f 0x30fe2aa85dc9877 0x23f2620c2df0bbd 0x158c56e4c438502)) (q (w 0xb6642f82d8988b 0xc320e5c85f0395 0x217c16b430d90be 0x1be642f86f885af) (w 0xa822a0c85f0a81 0x217c14e42a190be 0x103642f840c853b 0x279a14cc85f0531))))) (q (q (q (q (w 0x217c4e949e790be 0x281642f8a0493a7 0x248a29fc85f0a7d 0x217c07c492390be) (w 0x28be42f8a2e81f3 0x28324b0c85f12c1 0x217c50d4a0d90be 0x1f2e42f87ca9437)) (q (w 0x28f2005c85f0015 0x217c48b4a3d90be 0x291e42f8a46922f 0x52008c85f0021) (w 0x217c1b6401590be 0x2afe42f8abe86db 0xb42513c85f144d 0x217c11d42d190be))) (q (q (w 0x22b642f88ac8477 0x1bba567c85f159d 0x217c18246ef90be 0x26a642f89a8860b) (w 0x2df24c7c85f131d 0x217c5bb4b7d90be 0x23de42f88f696ef 0x199239fc85f0e7d)) (q (w 0x217c4b7466590be 0x7560ea8a7890bf 0x232439b81470e49 0x25be00586f69193) (w 0x15fa53cc0eb04e9 0xafc327457f843e 0x31264fd86bc988f 0x1af20fac1f50ff9)))) (q (q (q (w 0x1b1a625c00b002a 0x313600580150022 0x4740a1813b0e15 0x54008896e823b) (w 0x3c0ae8c4892df 0x3126009815f0012 0x2432627c29b11ed 0xa9c45485e9115a)) (q (w 0xe6e1cd857698a3 0x23dc48b85b51711 0x9ac47c82291236 0xb5447b426b854e) (w 0x27925c4c3190626 0x2e2414d8a2f11ee 0x2be61798af893cb 0xbcc0e54c5392c2))) (q (q (w 0x9bc09480a498ab 0x217c0e5824f04fe 0xa0c144864e814b 0x9fe07286968253) (w 0x1bc3fb428381d6 0x1fde2ae89608513 0x232a42fc2f31785 0x6e25e1c5e518a6)) (q (w 0x2af2629c2430a32 0x8dc0e54abd9246 0x31241824c57845a 0x31660a3876c860b) (w 0xb9e17682e70395 0x1cba18bcc4f062d 0x8d40524c4f83c6 0x29616f83110452)))))) (q (q (q (q (q (w 0x12a21b2cb5706c9 0x12a652089ad079a 0x21e0c780870085 0x17125abc5631359) (w 0x14642c94c5b92c2 0x28bc1884c5d880a 0x31861288b6698bf 0x14542aa82370b1d)) (q (w 0x312e0088c4a8b1f 0x15f216ac2d50395 0x9245b34c638a92 0x2d9c2cf88de98cb) (w 0x31a60f8818898cf 0x9aa62ccc590fc9 0x24743d6426b8bea 0x64c53c4c6b82b6))) (q (q (w 0x51c18b8b8898db 0xb6c16a43178bea 0x9ae454826a85ab 0xb9a16dc63d0311) (w 0x6ca637c99102de 0x31ba638c96103f6 0xfdc2644c6f92c2 0x14546334c738be2)) (q (w 0xe561ca836a98cf 0x5dc0ca84d910d1 0x8a414c4c758a46 0x208a14ccb8913ce) (w 0x2df24f3c0eb01ca 0x1b842be42ef85de 0x2e0e5c1840c8dc3 0x285a5c4c25b18e1)))) (q (q (q (w 0x5bc4914a1788da 0x2e0e1248b8298e3 0x314a63bcbe70371 0x14ac3364c5380da) (w 0x1844579466d8396 0x2bce06880fe8c23 0x31ca63cc4970e61 0xe8c2644c7b892e)) (q (w 0x179c24c87b70b82 0x127c3984c7d8b62 0x320604d871c98ff 0x236e1e0833711b5) (w 0x130a0dbc517036d 0xe141d184cd168e 0x2d1e3db85c10702 0x6da641c67f0dcd))) (q (q (w 0xd0446841b780ca 0x1362642c47507b6 0x40a643c5490306 0x84c180499d933a) (w 0x322e1c185249913 0x188214cc1490531 0x31ac3c84c05980a 0x122c24a8730991b)) (q (w 0x31fe2538c7e991f 0x31da648c34f0021 0x93c0bc83cb18ae 0x5e60ca8b6718ce) (w 0x186a080c04b0201 0x8242f14b678676 0x2bc426c4135826a 0x2bc64ef83208413))))) (q (q (q (q (w 0x12fa5fbc2b917ed 0x261461a4c5787d6 0x31de176827698cf 0x1cc2649c4010999) (w 0xfac2be4c958916 0x32661118300992f 0x215264dc3eb11c6 0x202446c85f508ee)) (q (w 0x11743984c9d8b76 0x27ac41a4c9f88a2 0xae46234ca190aa 0x328e1648ada988f) (w 0x11b423b878f1115 0x292652c4790f06 0x3fa052c9e50b62 0x25f42134ca78196))) (q (q (w 0x32a60fd891692fb 0x16c42ee83cd1481 0x16d453f89169957 0xc54523822f0472) (w 0xc5629c82d8845f 0xb5a086c10d0395 0x291e2e183110a72 0xc565c5831511cd)) (q (w 0x1cc253fc5570b25 0x1404441443d887a 0x141c3cf450190c6 0x281c56b4cad8f12) (w 0x2b5e51a87b8940f 0x32be49288f70371 0x2492658c56315b1 0x1382492c79500de)))) (q (q (q (w 0x36c50c45638ac6 0xd3427240db827e 0x32ce0658782869b 0x2e8c65ac2d504dd) (w 0x32c265bc249032a 0x32c651782ab05b2 0x43613b81990219 0xb52330c66104d1)) (q (w 0x32c62c4cb99746 0xc5c3bc4c5981a2 0x13cc42d4317909a 0x14e42c74cbb90c2) (w 0x72c33285628b1f 0x29fe1f98a7e8ac7 0x72a086c2e70219 0xbac0e54cbd8a72))) (q (q (w 0x33062898834997f 0x164a4e6c2331399 0xb9c13b820303f2 0x15745bb42038396) (w 0x156c21e85de9987 0x14e429b8b771246 0x16c43d588e70b8a 0xbac62a443d8bca)) (q (w 0x16d455481ca98ab 0x125c2614aa98b2e 0x1be2662c3f1092f 0x15c54946f985ce) (w 0x198e33184269527 0x1eda663c05d15a5 0x31da664c5c10746 0x1746034c778332))))))) (q (q (q (q (q (q (w 0x332e2e6857c980f 0xf641e0854b13c5 0x3336109812893c7 0x30d2667cb7b0c41) (w 0x62e16082c50316 0xc0a61acc95098d 0x8c54b48e391c6 0x2a5e2f38a9a8047)) (q (w 0x2bfa54dc5f11739 0x14345354aff828a 0x28562798a1494d7 0x1a225cec4fb17d9) (w 0xa743364689863a 0xc1612f8304853b 0xc5a298c5210a61 0x60c5d743178f3e))) (q (q (w 0x25b62cd896c8cdb 0x29246dc3d911b5 0x14540bc40a58bd2 0xed61da8c0882f3) (w 0x2ec24c5c9f71315 0xa9c1354baf89de 0x29046228b7c84d7 0x302624f8b7297db)) (q (w 0xde264ac2eb05a1 0x11442614cd1880e 0x5744b04cd3891a 0x335e4b085c699ab) (w 0x143e28784fd10d9 0x17142e485b51979 0xfcc2af8592997b 0x336602c810487e7)))) (q (q (q (w 0x336e2d98451168d 0x2e6e2e18b9b0631 0x15aa246c48d18f1 0x21c1bc84e5078e) (w 0x21e1aa81970086 0xc021e3c6df0f8d 0x5dc083456b9822 0x31e650f85508dbf)) (q (w 0x1eac21e87f716ed 0x2f0a21ecaab0bca 0x186447347f78932 0x25840b789908c33) (w 0x337e30b862099bb 0x30d2601cc030691 0x12545654c35972e 0x20d46508c35193e))) (q (q (w 0x2672565c8550bce 0xa7c4984c3580ae 0x34c3318bd2993f 0x15343584663890a) (w 0xc045bd867497a7 0x86c10986509943 0x338e05f8c6499c3 0x1f02672c6ff0f71)) (q (w 0x27764ee87bf09da 0x339e27984fb0f89 0x1bfc67285050f7d 0x28d456f8ad68dff) (w 0x141428887be95af 0x334e6698a8a95bf 0x17945c5858f1245 0x163c0b089ca8b1f))))) (q (q (q (q (w 0x219c27688728b1f 0x23ce479884e9397 0x150c13b82b70ba9 0x2fc27184e50b3e) (w 0x22fc4b28427066a 0x1a82271c4771146 0x13b439d4ce581d6 0x2a1c0e54ce98e72)) (q (w 0x13b43d04a8792c2 0x13b441747a18f3e 0x13e442d4ceb8a0a 0x138227ccceb105a) (w 0x5740b087af0aaa 0x6445f3873e89c3 0x24920c8c1c70ab2 0x1cfe274879f0a0a))) (q (q (w 0x171240ec81d1975 0x93c2b149258b2e 0x654491826f0b3e 0x1e9c27f879e849f) (w 0x32ee34283468ac7 0x13ce41984f3105d 0x2fee17f8bfb01fd 0x1f5c675c5ad10c5)) (q (w 0x29dc1d983ee99db 0x262a677cbdd097a 0x16b43eb4cf1917e 0x30445e9864e99e7) (w 0x33d606288b697a7 0x23c22b4c6850ad1 0x16cc3db4cf7946e 0x1b8637084bc99f3)))) (q (q (q (w 0x3ac67dc06100f9 0x32aa67ec19d06aa 0x225407f4cff85be 0x11e406584bd1a03) (w 0x341665888c49a07 0x131a683c5590b25 0x231c3c189eb091a 0x231e40488550bea)) (q (w 0x4124b6c47712d9 0x1742888805900a 0x16c43d288bc9a13 0x342e4858cec8f4b) (w 0x11e4686c0cb116d 0x34461b489649a1f 0x344e0af815d04e5 0x33ea68ac31d12c9))) (q (q (w 0x1f5267dc19d06aa 0x101c6114d178b52 0x1e1c41c872108b6 0x179442c478790b2) (w 0x33341804c238be2 0x1be2666cc1105fe 0x16a43e746f99a26 0xc4c65483188f9f)) (q (w 0x7060e082d28627 0x180a169c47715a1 0x7ec0e5460388a6 0x16cc52b87309953) (w 0x4bc57d4d138b32 0x6545c74d1991f6 0x23c44cc888a971f 0x86c6084d1b88b6)))))) (q (q (q (q (q (w 0xc9419088de9a3b 0x237e1ad8010864b 0xa141468c0f0601 0x19fc13b8bfb056e) (w 0x303e31480ff017e 0x347e142828d0c9d 0x347617f8d1d0605 0xcca690c8a31585)) (q (w 0x1664566439f873e 0x2fb252bc53714ae 0x2fb62d885e70932 0x333468e81bd0251) (w 0x1f2094c4770ad2 0x27bc21241bd80be 0x2fb24f7c5d50a86 0x3443534bed88b6))) (q (q (w 0x348e197848c999b 0x1884666c4771999 0x333c07f4d2595e6 0x34a669086209a4f) (w 0x218a597cb2f0e8d 0x2c02695c5ad0b52 0x6542714b01828a 0x34be4cc87829a5b)) (q (w 0x1092698c0e50649 0xcf444e431d863a 0xb1c35a44258096 0xf5c3ce8bd514a6) (w 0x52418946b588ee 0x34ce48587d68627 0x2b565b883e515a9 0x2b0a212c0cf0849)))) (q (q (q (w 0x270c3754d3581a2 0xab42fa83129a6f 0x34e615b8b7a8627 0x1b141a186b50979) (w 0xd0e23b89f70d22 0x2f4a35ac3e51275 0x347410f828d050a 0x2f4e31081029277)) (q (w 0x1d943ac8bd90e91 0x7dc35b4d3b8e9e 0x26be06889ae8d6f 0x25d269ec9530205) (w 0x109a69fcb71158e 0x29dc4354d418902 0x190a435cbdd097a 0xcf4026842b0056))) (q (q (w 0xcf62248904809b 0x10ae1f2821f11c5 0x1da26a1c33316c5 0x88c3dc870d19f6) (w 0x88c3864d45843e 0x35c630470d843e 0x139c1e8804298c3 0x145c0434d4786b6)) (q (w 0xb3c06988c0810f 0xc8c18f8b629183 0x2d8e0058015071e 0x2e5c1c684010022) (w 0x17c422d88fb099a 0x2a9e3288aa69a93 0xa0414588930b89 0x165429c82d48517))))) (q (q (q (q (w 0x104c21048938622 0x337c07f4d4b88a6 0xc5665883149a9b 0x29cc46284531515) (w 0x144c1e4835e9a9f 0x5740b084e109ce 0x1bc4a0435f801e 0x20d419d88b480df)) (q (w 0x22de06888b6916b 0x18826a8c8910d15 0x2302448c1051122 0xd7c5824d5388ee) (w 0x16c42e583150aaa 0x3556153890a86bf 0x231422982d90951 0x12cc6aa867b0a72))) (q (q (w 0x169c3cf44a98846 0x216a254c4a9118b 0x169c3bc485b8b4e 0x24946178a869aab) (w 0x2be2617c2a7176a 0x1e2c4b781cb093e 0x2c4415382ab0536 0x169c6a7429b85ca)) (q (w 0xb945398b110536 0x118c65588768537 0xa6c3ea88cd08a6 0x3444c4429b85ca) (w 0x353e0b7825c92df 0x243452382d70b36 0x28f2523c2a70482 0x246c0b9413f827e)))) (q (q (q (w 0xbae1758b109237 0x1d0a51ec8a50e95 0x28f4310890115e6 0x1f5c21e87ef0f06) (w 0x16441a4d579012 0x5fc3314d598e3a 0x25c030851e8cc7 0x180c1fc80811126)) (q (w 0xc4416a8bb503c2 0x2ec0a88823048a 0x1fbc48e8a05015e 0x2e43d584d30cc6) (w 0x2063e382a70f06 0x2e943018559150d 0x33042048a7f0b26 0x1c7402e8245106a))) (q (q (w 0x2dec31089890206 0x78606587ab059e 0x14e41fc85570b21 0xc4461782d50c06) (w 0x208c122819d13be 0x281405780bb02a2 0x21bc0f087ef0492 0x1f1c05a87430102)) (q (w 0x2e43c187ab0966 0xdc1864081854e 0x70c0e282f683c3 0x180c17581ca85ef) (w 0x2aac63f8bc315f2 0x246a175c7ab14e6 0x24741248aad1472 0x168a2abc2a7148e)))))))))) (q (q (q (q (q (q (w 0x57c0b0838f0826 0x14e40ee85908cc7 0xbcc5be48938786 0x354c3bc491b8b62) (w 0x29fe2d98876940b 0x2f263fc2b704cd 0x52c6a44cc1802a 0x33060058cc09aa7)) (q (w 0x156c5bb889312ad 0x356e2458b049127 0x357641a805d17b5 0x24726afc17f1225) (w 0x300615382491802 0x1efa253c4a715f1 0x26844374af98b4e 0x330c54349a1914a))) (q (q (w 0x4445a18bf09987 0x116c05c87f7152e 0x327c05788c514e6 0x198c6614b4394b2) (w 0x16c422d8bb5152e 0x169c0f2466394e6 0x34469341e58b76 0x25a661c2c3193f)) (q (w 0x3586119806100fe 0x2c2265eca2f1979 0x2ebc39942e385c6 0xa9c12e4d638e76) (w 0x33026b2c15b02be 0x29cc478848b023e 0x2bc0884cc188b6 0x1fdc5f884131682)))) (q (q (q (w 0x2a1c0e380b914e6 0x44652c845b176a 0xd8a5a0cc6d0d39 0x8140f0c3d303c2) (w 0x1fdc2f08c73029e 0xfdc1c48381092a 0x29645da8a870abe 0x8b42af85930a2a)) (q (w 0x2ed41fb8423150e 0xd8c54b87ae86c7 0x116c48580b9016a 0x245c150814e86c7) (w 0x3174144822d0486 0x33141e683c90f5e 0xd8c47d8afb104e 0x2bd46a1428988b6))) (q (q (w 0x2140f042a188b6 0x226a042c3890702 0x233448541e18296 0x5fc308436388b6) (w 0x5fc19d86108793 0x4418f84208abf 0x2cc0548b45071e 0x2d1c2668cdb0b32)) (q (w 0x1eda308c45b0296 0x169c430489b94fe 0x29fe0a58b96922f 0x139a171c56705c5) (w 0x15962b2819b06b6 0x16c422d8cc903c1 0x13ce5ba84f283c3 0x184254bc55f1069))))) (q (q (q (q (w 0x27e2308c45b14fe 0x166c1538d4f0a4a 0x130a5bac45b0f6e 0x33e43984bf187f6) (w 0x52c53f84cd168a 0x18845ed4c7388b6 0x16641504d4396f6 0x125e1fb84969a9f)) (q (w 0x116c6648b451a9d 0x35a61c783229acf 0x333e1608ccf194d 0x143c41984f7105d) (w 0x1ee427a87c08a1f 0x1bba287c50f0f8a 0x2ed454346ef8296 0x2ff62428bfc9ad7))) (q (q (w 0x12a227ec4fd0abd 0x129c65f429b8536 0x127c54544a99622 0x70c119801c997f) (w 0x2f8c0f48d1e803b 0x111434a8bb5150e 0x12e45ee83d70882 0x347c5f14d6d897a)) (q (w 0x35be22484be97c7 0x83c1804d7187ba 0x2f8e5f182bf1ae7 0x1efc05a8d090e71) (w 0x16a42d3882d0fa2 0xa6e2b7829a9aeb 0x29126bbc255013e 0x16a414d4d79854e)))) (q (q (q (w 0x2c6a14dc7ff10ce 0x228c362898919de 0x1bd437586f30c52 0x2f4a58dc0d108ee) (w 0x16bc4be8ccd0352 0x4fc39c80d11636 0x1e7c42e88c10ef2 0x6a623b87bf1032)) (q (w 0x2d43bc8d0f0e71 0x15bc0d487e70aae 0x1f4405c875b0f3e 0x169c3ff829b0b52) (w 0x6a643d8d7506ce 0x16c458884a71929 0xeec63c83468537 0x9944b284d503e6))) (q (q (w 0x2b0c16180d50baa 0xa3410c40d588ee 0x297c0f9c3ef120a 0xa6c65f8bc28433) (w 0x23d43bc43bb8f3e 0x15745bb87e70776 0x1e7c4658d6b0502 0x1afc5ac43bb9556)) (q (w 0x2ddc3bc87e7147a 0x114c545855b0536 0x1f4455583bb0882 0x169c3cf8a730b52) (w 0x22fc06a44a78352 0x256a06ac8a51146 0x35437585af034e 0x35623b82c31422)))))) (q (w 0x12f45ee8a770431 0x1bd4379867f0d8a 0x69e23b88bf1492 0x13a44ee819909c5) (w 0x8660f481a70b5e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,152458630924802334858062705820768063848457),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,12147802140),(13,15200423381303346397189),(14,596749970605233053198149886094),(16,1044931881915957381),(17,108313439338637),(18,815204864639705113),(19,896324638614970502),(29,113260906021007),(32,1035941177416278183),(38,6936863888217669286326006142279687),(49,905324141154082951),(55,8892235973167320187033),(59,1400689309610598431),(61,9961593115210722435078),(62,59847953106111429574983815),(64,348491185450946298596285065075115367866455),(66,2654101775293129250961359343008973535396987025),(67,5152326320369263705272777752772743),(68,572010485298987070),(69,1144045712428351662),(73,4868332964281059952614886513688712),(74,1144034165945630846),(79,12885893184),(81,4685864843627626627097),(82,5172640911275706999898107370815640),(106,2576165635006771215280497408532521),(109,9445602261084432228505),(110,140202162249881),(119,123709488029855),(123,963870386419859607),(124,77379554359460933129224351),(128,1261048029516054535),(131,96720817879233314876301360),(134,41543060570417834259477853543242899606),(135,1139531116677685405),(136,5192923329040788625405212273655929),(138,1024120),(141,999917328266420359),(142,725166955476254736),(148,31243165790062034667771597465085746602278830645254),(154,5172633491494854327299237135769750),(156,1148557008100139198),(159,633901771793463782397942423705),(171,9408924951217557463185),(172,16912416869),(178,89464348029149190027550728),(179,4169419059958877954089),(181,12214804534),(182,6004316231099598000573751083728900),(185,94569275629700),(186,1040442026922156167),(188,596756922297743321426036015254),(190,2064504),(192,108203325431501441642864647),(195,10846928735012546469894),(196,10847144907794660253702),(197,262474118335261271873208705030),(200,4888635188481643205678709427503273),(207,1035923583082487942),(208,1035927981531652230),(210,15975303740284385574934),(211,4605617050409656779363785051329350254522122269),(212,633901773564544868255284256832),(214,945879886450987568304639893526),(215,76472860026247664137322526),(219,1040442026183917703),(222,59848063818106017361830023),(223,1396149973036556313),(224,311992928758686608703401328670),(229,102266259734690),(231,2064508),(233,13577312605488242360365),(234,402943173672859393384863905456401867415558),(240,77380661434356521273663641),(241,7121127828872801714200),(242,9445872508944623018080),(249,29231281732643855111468430980750954842354400739357),(250,67707963033333395198836788),(256,1441187618913329169),(257,348489191426448074502500003894478792548502),(260,4685968447862754230310),(267,292768063860973576),(268,309060008099964275399754612142141518958734970519560221),(272,210015244132399),(279,5192923328737376506827091821723793),(285,1085473625552068770),(291,8855301951524280041616),(295,77077581330114941900103842),(297,1139534964633067667),(299,14362001461),(305,31132238211059700178690070),(309,9335065917328211648672),(319,6752224486340569366628),(321,824246153117728868),(324,42540427911502140456262530537400246359),(325,77380587633803446117179445),(327,20771337592410081520240230993746149422),(329,1585329197751697485),(330,307041168527758110209454997532),(332,77379554359464781218594973),(333,633902378470253115977070035103),(334,77075699505508196780597405),(336,1139534414877393096),(340,9408979012006815711391),(343,3481969),(346,194072325898302),(360,633901773896662832675353378978),(361,572010485164728342),(362,869299743725289634),(363,869299742987010207),(364,1148524020670759074),(365,15089896044747857125382),(369,9445881507353221144751),(371,860288145685758111),(373,77380661434357068076408952),(375,633902378470293655521213210786),(378,1144019871287582878),(379,1144019320927789214),(386,1148557006153900192),(390,4422080338314117699579800034803847),(393,9335065932172423872669),(394,77380661434357071432130722),(395,76471679358089394440110110),(397,1459221259950268420),(398,188022797295683),(399,887298196832829572),(400,896305396087570564),(401,950348591616016516),(402,574474000446768720772995268740),(406,12027664488512367419398),(409,112163609419908),(412,1612350795918467145),(414,17614238568165740544017971682778382365),(417,2630048225703114755991216331392294082327467280043341840388),(418,12027736550504854511622),(419,12027736546106405347334),(420,13503584176538181550126),(422,8781695141206782714022),(424,67103316034419602213765266),(431,77380661434357071432302785),(432,1035941177416278150),(433,1148557008301465721),(434,77380661420840224095264902),(438,5132046386947922168615372374401169),(440,99135754491495030840434713),(443,1044947826982305928),(447,15053020595190753755202),(449,923326993851793540),(451,932334193106534532),(453,9408974517204690936015),(454,16980336840),(455,119860593524899),(458,99135754550044025355288644),(461,111225344864159681416372293),(463,114912388489348),(466,2555846082063747991168796903096350),(467,1153060606586691772),(474,188022327484495),(477,42540468506036744885400359253482070081),(479,13209454081026391023695),(480,15237582624165011775561),(482,1153061706366836926),(483,1261100262694133785),(484,31435871731111196889522201),(502,6815127335798129937043953392230409),(503,2271892346101135253292025345753104),(505,77380144830928721678827695),(518,869298644079460514),(530,423386198627786759),(533,34155733495842075348271145),(538,999917328065290393),(541,1860038329325281306),(542,9408979020801029611640),(545,1010265462141191375150966882370),(555,1153060607526084765),(559,77380144799411770892746909),(564,9445872508949925167261),(569,127008492937417),(579,105785658223679725256687646),(582,1013432525396369528),(587,9445818456959310487711),(595,5192928284428313602638201815310423),(596,77380661380295180246335647),(597,1144037465621446814),(599,13208364209366676987945),(603,279253415144636424),(615,1884387),(621,13208413748962578186278),(623,227057674731582),(624,1085495069048594558),(633,1080990367828877417),(636,126457259958377),(638,3800421132487614603289),(640,131949449257033),(641,7584161833),(647,1080990367829262441),(658,131957301805228),(659,1139542110049312935),(660,139103322169540),(661,1148555905367113890),(664,279807395833728110513388732462),(666,307042076661112988414421516332),(671,105015844151461),(672,77380550699847784445903020),(680,13503521126143398363182),(681,869295344739147911),(683,633901773564405264917200126111),(687,31435871731112846156963865),(689,131952335069289),(690,1040455772629491847),(692,1002834798742294250698641571846),(693,122113314269300151913152556),(694,77380144655278989489987729),(703,111225344855152482161532969),(704,77380587633869978248642737),(710,77380587593335931865243849),(711,9408979020804250853545),(734,14647012062339038109700),(748,122060220588179),(766,1751936540138848260),(767,122408425186410819356295234),(768,1751958533056086060),(769,139103053660280),(770,3449113),(771,1823994134176776196),(772,1842008532686258180),(773,1126024165750956215),(774,262474118076930293647676858374),(775,188574767759422),(776,633902076238793718617968484505),(777,154489907298366),(778,3547447),(779,227052842434582),(780,9445881522749269713084),(781,13208440776058035019846),(782,3318031),(783,3547409),(785,2629913),(787,3514649),(788,3547417),(789,9335043399330544205945),(790,3383583),(791,4685896367174139985942),(792,3547423),(793,1720444884228038718),(794,1319590975911280644),(796,3252519),(798,3350823),(799,3449129),(800,3481897),(801,279803768023161519357078847496),(802,3547433),(803,119688342092277903713206338),(804,14499618272979467206722),(805,1783483730447679532),(806,12876304794493026664514),(807,1819512527466643500),(808,1842030525603495980),(810,1720444884026400827),(812,11252991316006586122306),(813,14362771542),(814,109413554995334),(815,3449143),(816,4058752127205888016406),(817,77380661434357071029395637),(818,1040433780048076967),(819,1720444882952527919),(820,21542150152),(821,991299),(822,13208337187765825708079),(823,31434469665959508711882760),(824,1589840494832894014),(825,99517077700648),(827,127008023060630),(829,1148557009039663292),(831,3547457),(832,3252551),(834,3318087),(835,3318111),(836,30830486416546749686530052),(838,314470925933311835585707712529),(839,3481929),(840,3514697),(842,14942340130748496445506),(843,80273342496868),(844,14610298737421724516418),(845,900800198816596040),(846,864771401797632064),(847,1134987379439861884),(848,1143994578694602878),(849,1148557009375576286),(851,227055460081686),(852,3449175),(854,188574767890526),(855,1080944183911415920),(856,4685968442362645954608),(858,4169401061505099178006),(859,111229919670200759126196271),(861,981902380337037398),(862,819735405523927094),(866,3514721),(867,1035908187637710950),(869,3383655),(870,3137895),(871,3481959),(874,8228216240753963761694),(876,684627416702812184),(879,96720817879224513078886439),(880,34156213156237184156172336),(881,118209782243481),(884,1008886589873487968),(886,3449209),(887,76473450434684854616735897),(891,810728206269186100),(892,1040432130780553366),(893,13614165527149926465544),(894,3137857),(895,109962438058089),(902,756683909819277361),(904,7674777890300112208007),(905,900799097895395409),(920,119860593524856),(927,761197957491925097),(933,1396163717603188767),(936,3579091739246523285552),(937,238048428613654),(952,711649014467035166),(959,14362288214),(963,633902076238280237332417462288),(967,9445881522747390484639),(969,38387453493357689371549721),(971,108210667240147475707183151),(973,69824827285535),(974,56826646987983072070380302455355416580),(976,126454776930409),(978,1153061709319733421),(980,572004985794191385),(987,9445872513900076564684),(997,9408663734191759048854),(998,14899929238),(999,123157382897760),(1005,139648245415988),(1007,544992733879058492),(1018,869298644079050780),(1019,631425893485978639896442847391),(1026,66527433007112),(1032,1080962874736451636),(1034,1144046255204147305),(1035,1080963974248079414),(1037,109959283875945),(1038,131956831363177),(1039,2064505),(1041,80273342496888),(1042,9445818456959444811983),(1043,1148550411231920335),(1056,77380661380308928101482672),(1057,9445602263833748308143),(1069,15436030054),(1071,9408965504507206557855),(1077,8032705751221024315005589015511069),(1083,1080983771162443888),(1085,15033376864),(1088,31433842382079911780335624),(1095,1441187618913443871),(1096,3800452665382795419656),(1097,633902378470253115977607078050),(1098,2892057),(1099,104465887043734),(1100,1720444882952577055),(1101,77380587588822434888384624),(1102,3468379737509561810952),(1103,3579060201952221798408),(1104,1148536116574019782),(1105,3383639),(1106,3383607),(1107,1585335794821480477),(1108,12617949347),(1109,34088551653398),(1110,77078356138407532808282274),(1111,21542150166),(1112,7379517371482253041727),(1113,1153061708313116883),(1114,495212287547492676043396538390),(1115,51682885427225),(1116,423386195406536712),(1117,12080586852),(1118,1153061709319864540),(1119,3383679),(1120,572008835561480223),(1121,1013428127551529110),(1122,1335417),(1123,76472675563307229744988190),(1124,869283245211238424),(1125,1148557009375428796),(1126,1148557007965921461),(1127,66497598484775708381413400),(1128,3579091736498750930966),(1129,572017632325910620),(1130,4685981958111478136912),(1131,9408979012007419617453),(1132,1157494381789249600),(1133,38387564205347329960124424),(1134,1148518522441425049),(1135,1040451374381850759),(1136,999917328869679127),(1137,3579091732649453518896),(1138,123709152665801),(1139,1153061709319864508),(1140,9445881522748330090677),(1141,1040442026653720711),(1142,1720444882952658999),(1143,7933005284632488460420),(1144,1148557008301686972),(1145,1035951067718557792),(1147,869296994543542434),(1148,9445818439364976648352),(1149,9445818456959310438560),(1150,61151627840759840220177423281523654704),(1151,34156213174255431560249392),(1152,10268639284),(1153,1153060608666992819),(1154,262470492037476332793191841836),(1155,968374537145360519),(1156,38387859353261304466300969),(1157,1474681),(1158,9445818439365111021737),(1159,7895931627206777421888),(1160,9445872513898734166197),(1161,13208332683068834390054),(1162,13503521126143398363185),(1163,16107118704),(1164,175934678769712),(1165,77380661434345523875430559),(1166,1139516820879220900),(1167,1080947481573662744),(1168,855784546259771542),(1169,1148522920622260386),(1170,1153060608063275196),(1171,9445881489759759950000),(1172,544992733879042096),(1173,116010759012502),(1174,9445872500154973159629),(1175,140204712927420),(1176,103366643851432),(1177,9445872513899069612189),(1178,8560158544446727987336),(1179,1445725306958438462),(1180,194070111248406),(1181,8194885799887981709009001524830237),(1182,10939973686),(1183,572010484829126678),(1184,8892235973167320187016),(1185,1040445326731427912),(1186,3210026236890128506905),(1187,2629929),(1188,1544804498760589406),(1189,4685981958111276752969),(1190,1441221704109391903),(1191,3449161),(1192,31435650401713008532815880),(1193,154487894032464),(1194,31435650401713008532832264),(1195,1153061709319880926),(1196,1400689310483095607),(1198,5829855722268025618455),(1199,2150190453584585897409895756611588),(1200,1139514621721690274),(1201,292766964349345814),(1202,1540300898059345990),(1203,1441221704109449264),(1204,572010484359217183),(1205,572010484359241759),(1206,115461676862963292083855447),(1207,10330568524684251570193),(1208,626461136084909589234153734276),(1209,3579091739246523301948),(1210,1585329197751697481),(1211,1148557009308360914),(1212,572010485164728390),(1213,7895855029175781105673),(1215,29058342920),(1216,153941761531912),(1217,1585329197751713809),(1218,1787965337157812228),(1219,1153027620096827559),(1220,1261030437330010129),(1221,945824577541333385854440710188),(1222,18791718937),(1223,9335065917328345809041),(1224,103366375415972),(1225,9482446177196128600118),(1226,999917328870793417),(1227,99135754459968184181399577),(1228,1720444882482896927),(1229,31435023117833409453539336),(1230,2398355979149095649288),(1231,1589840493758914615),(1232,1022607990111849779350733053977),(1233,7121289989798958989471),(1234,1040449725516660871),(1235,56829324605287432133439569433671221335),(1236,65894390187793823386845316),(1237,292768063860973590),(1238,1153061709319880894),(1239,819741999438700567),(1240,153936527040517),(1241,12987016795678822875185),(1242,176473294159880),(1243,2398346971949840908296),(1244,1261048030589820950),(1245,1148536116574019785),(1246,99516405760028),(1247,137454121574547),(1248,140202431144134),(1249,1860056469454905366),(1250,176478126571600),(1251,89464679944432381115809817),(1252,963859941059395735),(1253,1144040757646008425),(1254,72845455265533977341075592),(1255,1720444884228038750),(1256,8301940165559205372040),(1257,77380144655277888233537695),(1258,963857191877664901),(1259,118210789040275),(1260,14430027926),(1261,238045945315336),(1262,126455112474729),(1263,109413689344135),(1264,176475777458198),(1265,38387564205347329960124464),(1266,77380587377132908953485472),(1267,824246153117728888),(1268,9445746396615486808224),(1269,9445872500153832251552),(1270,9445818456958974943392),(1271,7748727289405614060789395989651518),(1272,8560226109437932347527),(1273,3088727),(1274,544992735825420310),(1275,210015244607582),(1276,1153060608667295932),(1277,1148524020133937318),(1278,1035937876733272169),(1279,124807187701924),(1280,9445872500153832145056),(1281,1067447680156934276),(1282,5829743139426986025015),(1283,131952670613609),(1284,1040432131183132807),(1285,9445818439364506919072),(1286,77380661434328480908484770),(1287,100617462079638),(1288,572008834085142576),(1289,76473819180408546650243222),(1290,111225861422538290866479152),(1291,1148555356684542047),(1292,9445602261084432236694),(1293,9408663735841026490518),(1294,115461677079162465094197310),(1295,3006791),(1296,648584321401495593),(1297,9445872497403912102053),(1298,1148524020133961878),(1299,9408924975956904779938),(1300,8892371098750474584199),(1301,1080943082117406761),(1302,8486358058453056209064),(1303,1139516821281816738),(1304,77380661420845722727334094),(1305,77380661380303427791585442),(1306,1080973869852729385),(1307,175934544551984),(1308,103366241173637),(1309,77380661434356521609445582),(1310,1860034479222349855),(1311,99136086640987943144554504),(1312,1153061709319749822),(1313,13577880128860883583024),(1314,9445872497403912167592),(1315,633901773564405263816883191967),(1316,1720444882952659003),(1317,1157565308946219072),(1318,905298849701363728),(1319,1157494381789184064),(1320,9445881522746316783736),(1321,1720444883154198590),(1322,123314603042287727034376258),(1323,9335137992517053161673),(1324,17046683769),(1325,19932323944),(1326,99135754491495030974652441),(1327,1720568580225638479),(1328,1441220604597854239),(1329,869283245479673872),(1330,9408979006508586410104),(1331,99514795982948),(1332,1441214007528095785),(1333,13577348635934729969705),(1334,8523395679379461947524),(1335,1396149973036507155),(1336,16846127300),(1337,1153061709319905485),(1338,7932969245937045520414),(1339,1585336894333083677),(1340,855784545655709831),(1341,869299739899117598),(1342,131957301944492),(1343,9445746396615620960409),(1344,519972560299795235629690440237428496515116),(1345,9408843898520101027960),(1346,14905446628855839596585),(1347,77380587498728999716487330),(1348,153934379556869),(1349,119860593524836),(1350,89464348029139843910148101),(1351,1135006621698670716),(1352,66527433007126),(1353,3837138962656105013265),(1354,153935319130137),(1355,495212287326127234760543903769),(1356,1720444883154100286),(1357,9335137996365679403184),(1358,9445881522748665594029),(1359,7895918079571503816727),(1360,138551350992960),(1361,855784546460033047),(1362,1396151622303997977),(1363,277332120402588641210264829996),(1364,626473528865958842727098843298),(1365,1148557009375109293),(1366,9445602263833748308127),(1367,130305551278212),(1368,12027664488512367419431),(1369,1396172513696210991),(1370,1612345848116158543),(1371,7674638256168252850309),(1372,1585320400517718047),(1373,968389382095954055),(1374,77075773310500540066898082),(1375,77078356138423475190014114),(1376,122060220711062),(1377,1540300898059345942),(1378,4685896368825488072733),(1379,3088737),(1380,1585320401457192977),(1381,9408978976266580131912),(1382,9335178533710866424028),(1383,9408924972108614082722),(1384,436900847076171798),(1385,436900846270357512),(1386,544997683829129289),(1387,1080973873006977129),(1388,1148557009173881022),(1389,14093884491596093440062),(1390,1148557009174143198),(1391,92367097765961),(1392,1585320400987488287),(1393,6752265023136403062824),(1394,12618036868861838041110),(1395,140204712665245),(1396,995365343147573310),(1397,1540353673946128409),(1398,1441221704109490207),(1399,77380144848956865694474416),(1400,7342628397935618048132),(1401,153937466810393),(1402,14765670533),(1403,4685909891719199383574),(1404,11275280424),(1405,9445818456959444811977),(1406,4464580488032411901977),(1407,9408924968811890991249),(1408,76473450434700800018342033),(1409,1148557009174118590),(1410,9445881521099398504670),(1411,8191322758109539254407),(1412,9445881514501254799550),(1413,9445881516150522241214),(1414,9408879933364501004454),(1415,9445881514501254660255),(1417,1697904892972556313),(1418,423386198426460182),(1419,1148544913002610895),(1420,292768064666525718),(1422,1396185707164459033),(1423,14899929286),(1424,122060220809351),(1425,131957301747884),(1426,1441187618577842207),(1427,8523395679382683246727),(1428,1153045214429700177),(1429,9335137999112780685444),(1430,1261048029516054545),(1431,945862962411823154380201713688),(1432,67),(1433,139102650998985),(1434,8560226109435851899015),(1435,138003609215111),(1436,1013428127148531847),(1437,9445881507354093740240),(1438,77380144857966262831538351),(1439,9335178524913699397813),(1440,475426405814287247182757134400),(1441,633901773564549379004891644025),(1442,140754468610253),(1443,5192925808548567145359915553046681),(1444,122060489285767),(1445,111225344864159681416273961),(1446,1720444884026400823),(1447,170434436251703),(1448,77380661380308926490812592),(1449,128108541313065),(1450,8560329696078257004680),(1451,9445881522747994521775),(1452,1585320401323089951),(1453,69521425950599287018160262),(1454,122060489285782),(1455,122060220588185),(1456,9445746397716004733009),(1457,9335065931073785004166),(1458,140204713017569),(1459,108203546837467422882717769),(1460,9408663734191356371094),(1461,1144046262788145329),(1462,72241878047169870420320452),(1463,886453928013460628651850924038),(1464,206716307120201),(1465,981897982155882520),(1466,633901773527655903503534432425),(1467,77380661434355418943291554),(1468,4685981958111478079561),(1469,1860034479021023257),(1470,77380587633858430155210914),(1471,572010484828676118),(1472,31133418915280303409061913),(1473,7121294493398921978018),(1474,292768063391211537),(1475,153934379556881),(1476,626455393059973521956687593608),(1477,1148557009375518910),(1478,1585335794821365789),(1479,574474002033391393988452622470),(1480,8560329705973458739335),(1481,16108069005),(1482,4685909891719199383577),(1483,1153045214430617760),(1484,193529013477473),(1485,633901773896658338972136079520),(1486,89464975227449398050234376),(1487,1616862092798517342),(1488,13208413752811003355174),(1489,9334921796642577686697),(1490,77380587593332631719485585),(1491,77380587498739446620586116),(1492,9445746396615218036881),(1493,12618036865012607426579),(1494,1396149423549374502),(1495,13208364209366677250121),(1496,13208364209916567281737),(1497,1148557008368713906),(1498,9445872508950931742893),(1499,1540282755445891091),(1500,17046683749),(1501,1540287703248609302),(1502,1144031963700273247),(1503,131954818097257),(1504,9798992004),(1505,631425893485965129097560735903),(1506,64684246675860759211917404),(1507,1540300897387798553),(1508,1540300897387995167),(1509,1835104),(1510,138553498476640),(1511,138552827387990),(1512,1080973868241920017),(1514,1720444884026613847),(1515,2576128491667288936085707345477676),(1516,1148557008301383839),(1517,1261055726500126728),(1518,193520556818509),(1519,252559716987521837668862312452),(1520,1035927977974374454),(1521,122113314174702019078856733),(1522,114362699792517),(1523,963883583378350217),(1524,9335047910078071111704),(1525,99135754595085519656919108),(1526,9408979015306289889439),(1527,1860034478551121945),(1528,9445746397716005101769),(1529,14765711493),(1530,139103322169477),(1531,2150158270771006118245676999958572),(1532,104465887043750),(1533,792366256702326462952864448537),(1534,4685864846374794895368),(1535,89464347903039054343864345),(1536,9334921796642577678504),(1537,311994441502579288907440308268),(1538,1265568125979009046),(1539,2693517401725944012825),(1540,77077249176143168443449368),(1541,122414069709922598360596486),(1542,15089828501747556081668),(1543,71952659818478304598019860946489679897),(1544,14905541226988472623148),(1545,1860056472676524126),(1546,1697926886091186270),(1547,1612345848116011055),(1548,111225344837124888237309997),(1549,1261055727171215367),(1550,122106193731489567728967709),(1551,67798375979968114178987276804064550971),(1552,14094852773211955454031),(1553,1157564208629399648),(1554,9408924972110761615519),(1555,9335065932172424028328),(1556,111230030337156604477898832),(1557,869295345343234198),(1558,100617462005910),(1559,42540427911503954324634333193205760162),(1560,9334620009832106082334),(1561,77380661434355418943291456),(1562,19647332181198187853430801),(1563,1157564208629153856),(1564,1148557008100139191),(1565,1157564200911634496),(1566,12752183459),(1567,9445881521099398504638),(1568,9445881521098123124919),(1569,61151627840759837453125275979012874288),(1570,9408979015306290380975),(1571,14905446628856175190060),(1572,140200685887542),(1573,981897982156128310),(1574,1035947774888738918),(1575,5608377720134768689176),(1576,9408979020801700700329),(1577,1085478022457639057),(1578,1148522919883980959),(1579,1585329197751697425),(1580,58337386136381010359820311),(1581,77380587633858429484122274),(1582,77380144857960215047700649),(1583,77380587377136757714043042),(1584,1040432130579177619),(1585,111225344837137533896097839),(1586,1040432131384615062),(1587,2150098845719631791801134055735300),(1588,10847144917140509089798),(1589,869295345544487036),(1590,855784545857036423),(1591,626455392838612595821153370271),(1592,77076068480927015890100386),(1593,77380587588825182794621048),(1594,13208693008427788361832),(1595,8523220018653901873302),(1597,76473450434699699634307231),(1598,77078356133921527312941215),(1599,170437120548886),(1600,62870636594528677679530000),(1601,3023169),(1602,4169428084752130891798),(1603,13208377720715449131055),(1604,1441214007528112175),(1605,72544293708276894958403716),(1606,824258248550875200),(1607,1148541615004549240),(1608,981896882443313287),(1609,9445818456959310471328),(1611,111225344864159682556985361),(1612,1441214007528112145),(1613,4169401061503622692881),(1614,9482765930569507987520),(1615,47832917008409),(1616,3210026236889792905241),(1617,115457101755155197461012511),(1618,77380587332062273231118423),(1619,153937466613785),(1620,860289795288826018),(1621,1153061709319626942),(1622,92369916469353),(1623,8560158547195238596744),(1624,9408979015304142626978),(1625,711634717660880919),(1626,7121267469051774681250),(1627,76473081355682694657548450),(1628,76471679394125893476884642),(1629,14942322109752514502662),(1630,77380587593326033643094178),(1632,42540468506036745069953382132762288280),(1633,572004985794387993),(1634,9445746396615621025951),(1635,3579091732649990234137),(1636,9445872513900076564689),(1637,911162256478245234053829091376),(1638,15237582615368918556697),(1639,391848905400377369),(1640,8560302670631597645960),(1641,633901772974177021198832230500),(1642,1139514621721690279),(1643,76473782525632620562596002),(1644,153936527040529),(1645,633902076238793718618304200857),(1646,76471310414203474672951458),(1647,154485075001366),(1648,15089945617330784911409),(1649,1040432131384614935),(1650,76773541770015293968515198),(1651,1080956277666685031),(1652,1035911485299957784),(1653,983093),(1654,1474680),(1656,1022576859977026962898186412076),(1657,12080578661),(1658,51682885181459),(1659,96723474548182341395161136),(1660,9445872508401176240332),(1661,69822882498108619129757831),(1662,8523301086194899755143),(1663,9445881522746383933623),(1664,23689633814),(1665,436896997979709465),(1666,9408979015305954599074),(1667,77380144830941916288123055),(1668,66525352763417),(1669,180),(1670,51682885230617),(1671,53332152672281),(1672,103367843486942514710650889),(1673,1139548708260094072),(1674,1540300898059345987),(1675,131953475919984),(1676,77380144799410671112675479),(1677,945862662874002731194011623455),(1678,122113314269304002955452476),(1679,14905446628856040898589),(1680,1860056471602651158),(1681,8302039246400342188152),(1682,572010484828921881),(1683,391847256132886550),(1684,1265581320789745686),(1685,53),(1686,1022608598670481769261687382103),(1687,14094024110882264113217),(1688,4706091011659929360579525207965828),(1689,1474612),(1690,12618144956902162227225),(1691,1697926882869567510),(1692,1860091655303389209),(1693,76470314042282625911210012),(1694,3579091732646768853000),(1695,544997683829112905),(1696,1540300897656692758),(1697,3210012722241009295368),(1698,38385170475240106985038178418990391326),(1699,69823804943402543954854023),(1700,139104395993248),(1701,16980336836),(1702,30239120105494),(1703,1139548709535187144),(1704,1481740908562669641),(1705,1139543211976958105),(1706,10604191774),(1707,631425893485829987019784904756),(1708,900799098364567561),(1709,77380661420846272550281435),(1710,84632186611133312842063897),(1711,108202661339699891323461673),(1712,72845455382635813050351751),(1713,886434588742342355112417746968),(1714,139101174407331),(1715,9445872508401511702728),(1716,65894242622850078675615876),(1717,77380587593326032837787810),(1718,17678280272726256659062871672742953437620349178842547730325533),(1719,1585320400517701661),(1720,1585320400316342301),(1721,1441187619047596073),(1722,13423149177),(1723,5192928284428313408957577704431680),(1724,9445872497404247711912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742545,get4 s2742545 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742545 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x664075865d09c9 0x13a44ee8c770ab2 0x1de410c86eb0b5e 0x35ac05a87390f52) (w 0x1d6c40c879f10ba 0x3543f382490172 0x1f442b783670f7e 0x287c1a342198b52)) (q (w 0x2b440fb8551005a 0x13ec46985d312f2 0xec445f86ed0b5e 0x12e454586bf0d82) (w 0x864220845308c6 0x1efc253886708ee 0x35d41b3856f0b4e 0x33d460541a98352))) (q (q (w 0x129e1638d728433 0x27a0d4c1a910f5 0x1782271c90b054e 0x110425c45678ace) (w 0x4e41728d5491eb 0x1b1447a846d08f2 0x281c31585af0de6 0x8bc5798a7a8273)) (q (w 0x313c62b87210286 0x1ebc4438bbd027e 0x95422084230272 0x23d423c86f50c52) (w 0x16ec2d786f30d8a 0x27c503862b1216 0x1d044c187088273 0x138c522890a827f)))) (q (q (q (w 0x1bcc36284b8845f 0x281c11784410b5e 0x6a4271813908ee 0x8be10f8d168273) (w 0x149c04c812f16d1 0x9245bb878f0106 0x311c15d87b10ed2 0x1edc34a8905075e)) (q (w 0xf6c2d888bd088a 0x1d344b0821b0e1a 0x1e243e187c50f92 0x2e40f6820d0f6a) (w 0x245a097c3d50562 0x2f7409782bb843e 0x1bcc36284b9097a 0x1bd433f830305fe))) (q (q (w 0xa044858a070b5e 0x2fda097c1a90272 0x1e3c3db87b10722 0x1f243b4821b0b62) (w 0xaec3da87c30f8a 0x11b423a846f08f2 0x19fc18182ff025e 0x281c09c85af0dea)) (q (w 0x1ec2097c2810352 0xf8c3c789050572 0x1f143e487690436 0x7b60f687b50f86) (w 0x221c43b856712c1 0x7b410f822f0f4e 0xadc236847508de 0xc0c17f84b9097e))))) (q (q (q (q (w 0x2d6414086f50cfe 0x281c2d786f30d8a 0x4bc220845308c6 0x1a52097c1a90272) (w 0xc0c68e857317aa 0x12f45ee8a5f122e 0x1bcc36286f50cfe 0x11dc4fb88a31a2a)) (q (w 0x281c2d786eb117e 0x4e4140812f03db 0x16c452c412f8352 0x12e4220822f8b8a) (w 0xaee2d786f30d8a 0x14d448281f70af1 0xa342d38819075f 0x1bc41578a6b0b76))) (q (q (w 0x11d413d821f0b5e 0x1782271c3e308de 0x138c3b288e71486 0x8bc2208467097e) (w 0xc0415b82bb08da 0x19fc48b821f1252 0xabc37986c50dea 0x2be450385af0de2)) (q (w 0x24ec53b8694845f 0x18ec0ea42bb97ba 0xb40948569052a 0x273c15d8965084e) (w 0x23b417d891715aa 0x129c25e8a5f0ba6 0x191433f85bb03da 0x2be437986c50dea)))) (q (q (q (w 0x29244fb88a31a2a 0x1bac45f822f08ee 0x4e40978a070b5e 0x29c42e2402d8352) (w 0x4be0ce826e8253 0x2f7453b8a5f0d29 0x1bac37988bf0d8a 0x1f7c2d782151822)) (q (w 0x24a209cc4771252 0x21ea0eac21f0a1a 0xadc50e402d805a 0x300411c89a283db) (w 0xbfc10d8c46845f 0x307418042398606 0x344408242bb9252 0x347c35b85c685f7))) (q (q (w 0x119e49483010502 0xa0434a83e311f9 0x35ba233c92908ce 0x193422644e387c6) (w 0xbec5c383ee8a4f 0x29dc5ee84bd14be 0x17cc04f456788ee 0x1f422b4c4b3005a)) (q (w 0x18ae2d385a9016a 0x169c3ff85e910cd 0xcac51f464d88ee 0x159c3a0405580aa) (w 0x14460646b7949e 0x1ade43a86b68e13 0x1f9c48582a7045d 0x1de438b8a6315e6)))))) (q (q (q (q (q (w 0x1ffc39c8d0f1306 0x16ec18e86b70b4e 0x22fc45186f50c52 0x16bc37986c50dd6) (w 0x297a117c64d140e 0x1b14375864d917e 0x2e468546b78de6 0x8bc2d3875b0e1b)) (q (w 0xb457c85690c56 0x27dc43f422f8966 0x1c5e53588748ad3 0x2a0200ec0830039) (w 0x22fc36284a714ee 0x1bcc35b828d0cfe 0x16bc09c86f50dd6 0x18142b3413988ee))) (q (q (w 0x19d433c88a3117e 0x284415e82c703e6 0x29dc25e83ef043a 0x303436d41f388ee) (w 0x2a242e784270aa2 0x18a445188bf094e 0x7cc36486bf0cfe 0x7ce09c84fb08ee)) (q (w 0xecc38086a912c9 0xece23b84bd14be 0x1afc45188bf1841 0x7ca1d9c4770766) (w 0x4e61d9813915be 0x1d6c2d480b90fa1 0x18ac39c813903e7 0x12cc01685e510ce)))) (q (q (q (w 0x8bc42e88190ade 0xc0a09cc5a715f2 0x262c2a8c28d042a 0x22fc37685af09f6) (w 0x1b2435f86c10cfe 0x159e1be847717ba 0x2fc1248aa90219 0x109c3f38779039a)) (q (w 0xacc06a89991316 0x13a44ee8adf09f6 0x1bb42d485af0fa2 0x1afc36088a3117e) (w 0xdf42b3875b17ba 0x179443384770272 0x2be4259802d0ade 0x3562d3879f045e))) (q (q (w 0x19fc220844508cd 0xabc37986c50dea 0xeba086c5af0de2 0xf6c08684b908de) (w 0xa04146828511fa 0x21742dd81d50602 0xbe42fc85b11032 0x218410f84b3005a)) (q (w 0x19fc57c822f0b4e 0xabc37986c50dea 0x35450385af0de2 0x12fa09cc5a703e6) (w 0x4e41f1857f073a 0x1bcc37886c5055e 0x35450388610b5e 0x35657c822f0b4e))))) (q (q (q (q (w 0x12e209cc5fd0d05 0x2eca0f9c46f088a 0x156465e422f8492 0x12e41ea84410b26) (w 0x29521d7c5f3097a 0x119e25e84b9088a 0x32222b3c0b30d39 0x173e11c8d1f057e)) (q (w 0x169c41645fd8d2a 0xc3c15b84de8d07 0x148c5d7886889bf 0x14842918c288d3b) (w 0x8e668f82388a43 0x1dba35bcac70b5d 0x2d52390c76d1872 0x138c2fe476587ea))) (q (q (w 0x1ed60688bba8f1f 0x16bc37a862915e5 0x16ec2d48c4f0f6f 0x3022434c5cb0c56) (w 0x17945398bc30536 0x7cc3c748778e4e 0x2e4391487f9662 0x1d041ed872390fe)) (q (w 0x12f425c844110ee 0x1bcc36286f50cfe 0x1bac51e87250e7a 0x18ac39588690b5e) (w 0xa6c5f448778b52 0x1c9c2f28a731786 0x21fc391874090ff 0x1cac43b846d08ea)))) (q (q (q (w 0x1bd433f873d0e4a 0x1bcc36286eb147a 0x16a431588690b5e 0x1cf62d3885c8e47) (w 0x1c8a3b5c9bd0ed5 0x16bc37a862915e6 0x21a62f98a468e47 0x4fc0a1823f09bd)) (q (w 0x16a439582a710d2 0x1bac37987250d8a 0x1cbc06a85af1182 0x1c8c3a384770e4e) (w 0x18ea09fc7b70c56 0xd1e0c483470d0a 0x1bac45f8723165d 0x4fe315813f0b5e))) (q (q (w 0x228c09f8d3514b1 0x4fe39185af0dd6 0x18ac26fc5a70e71 0xac455e89608e47) (w 0x61c5d0472b8492 0x119c2b982130c7a 0x12e437586cb021a 0x1bcc36284bd07b6)) (q (w 0x199c15d410d8b5e 0x19fc0f981a70d2a 0x228c18e88bf0dea 0x1bcc3628bdd0dd6) (w 0x1fb20c3c3b30b5e 0x2eca0d3c7dd18a2 0x1cac2e2841b099e 0x292c0d38249191a))))))) (q (q (q (q (q (q (w 0xeea0d3c5b10b76 0x179453985e50b4e 0x4fc48584d3034e 0xbc444b41a781aa) (w 0x32c0d387810fda 0x1bac4518427017e 0x1bcc36284b90882 0x1c8c09f890b0b5e)) (q (w 0xa9c052816a834f 0x18ac06a84231892 0x1f9a052c90b027e 0x1d3a086c1a3021a) (w 0x69c2d8810d0172 0x1bac4518427019e 0x4fc052809f0b5e 0x29639180d51216))) (q (q (w 0x283c49e8cdd1435 0x228c21380bf014a 0x4fc48585af0dd6 0x31c44c840a581aa) (w 0x31d4395824904de 0x1b2c05287a30fd6 0x4fc06a85af0dd6 0x314c04240a59216)) (q (w 0x261c10385371896 0x32f45da85c90b66 0x2434120878d1222 0x11045e24085854e) (w 0x54449f83d5010a 0x23e405c84ab135e 0x1fb44c982a710d2 0x16ec3c687f30fba)))) (q (q (q (w 0x18ac06a84b30846 0x2164858723027e 0xa9c65c85f31219 0x16ec646809f021b) (w 0x21448b80d51216 0x4fc0b5408589a6 0x109c4a48866834f 0x64c64541f38b4e)) (q (w 0x2fc50982750b8e 0x2e8c65c80af03e6 0x2ec2b780a5054e 0x12e422080d51216) (w 0x32340528085013e 0x7ce48585bb034e 0x7cc35f8c1314b1 0x9d2042c0a5010a))) (q (q (w 0x1f7c15b892119aa 0x64c34b41f38502 0x16142c585a70372 0x17142e380450bf2) (w 0x2bc0b78a13020a 0x2ec0f989911152 0x1bd431482f90966 0x2fc0d382bb8b5e)) (q (w 0x1b1425c89f50882 0x29404285af0de6 0x216485872301aa 0x2962f48a7b1481) (w 0x2ec17880af1681 0x29639080a50fba 0x2ec2a980af0d41 0x2945de87f3101a))))) (q (q (q (q (w 0xadc61e40a588da 0xc76140872b0fbe 0x22a40b7898d0f95 0xece124831d1322) (w 0x16bc37a8629034e 0x21423b8479014a 0x108c06a813f1216 0x39467244ab8e46)) (q (w 0x154e1738c6c81cb 0x254057816f070e 0x7cc22984631322 0x1fcc05d80e50576) (w 0x2942558bbd0f5e 0x108c042847708f2 0x242c391813f01aa 0xbec0c340859662))) (q (q (w 0x1bac45186f50c52 0x16bc37986c5097a 0xaee042885a830f 0x323415d8cb7013d) (w 0xaee48580d50b76 0x21b463280bf13e9 0xc7618e88ca85f7 0x31943ae818710e5)) (q (w 0xc742b489f5017e 0x110437588bf05f6 0x16bc37986c50972 0x1bd431483b2830f) (w 0x25b42e242fb8b5e 0x2fc63281f310e6 0x15bc17d85f913ea 0x1b1425c8441030e)))) (q (q (q (w 0x16bc37586f3117e 0x1c8c25982bb05f2 0x242c0d380b9010a 0x394632418781aa) (w 0x29417d8bbd10e6 0x2ec0c3847708f2 0x4fc06a8423034e 0x216042890b0e46)) (q (w 0x2042052c4ff0ffd 0x17946bb40e58b52 0x13b405a8738827f 0x21a45024187810a) (w 0x3543ff879f10ce 0x134c09f8be1034f 0x32820f9c08509da 0x2d443bc820d0582))) (q (q (w 0xeec2298a8b0536 0x214274879f09f2 0x134c3f385e514e6 0x7cc0c3808509da) (w 0x13b457b88668537 0x61c0f9808501a2 0x134c5f0890b0536 0x2d439d4187810a)) (q (w 0x228c5e4872c83e7 0x11dc39283af0d7e 0x1cbc62788690482 0x16ec0f980b50e4e) (w 0x95404284e901aa 0x69a0f9c1871216 0x24e41d741a78b4e 0x21a41208477135e)))))) (q (q (q (q (q (w 0x1e343ee87f30fd2 0x35409f81f3034e 0x61c485808509d2 0xa0422085c4827f) (w 0x19d435f82ff0972 0x2c1415b846d16f6 0x69e2d885e51716 0x216c0d38b9514b1)) (q (w 0x61c09f872302d6 0x2960528806827f 0x24d20c3c0b5123d 0x118c292869700ca) (w 0x233447380bb015e 0x169c3ff82a70bd2 0x1ab20d3cbbf09d2 0x169c43084270ae2))) (q (q (w 0x11dc66686bf097a 0x61c06881a7102a 0x21440b80d5010a 0x3fa0c3c13f1216) (w 0xbc1a341a78c42 0x99c1348429057e 0x3540d188a3114a 0x22dc23a81a701a2)) (q (w 0xd9c05a891f01a2 0x21440e8bbf09a6 0x242c09f8187102e 0x13b43ff413f810a) (w 0x14143fc41879002 0x1e7c43441a78ffe 0x1d6a0f9c7790ffe 0x2074042429b8a0a)))) (q (q (q (w 0x61c086890a8577 0x4fc04280d50f42 0x8412081a6830f 0x13a40bc80df064a) (w 0x5e639f8c61032a 0x2d403781750acd 0x1be0ca8c6102f2 0x5d66b5822d1a0d)) (q (w 0x319447580af01e9 0x8b42c58cd682f3 0x163c17a8aa902f2 0x654124826f021a) (w 0x5e40758d3082f3 0xf5425c844102ea 0x141449f86bf0ff2 0x1ffc05f84771a5a))) (q (q (w 0x32340868c65101a 0x16ec0378d0b0176 0x163c04284e90846 0x1be06a813f030e) (w 0x1cac5d9841b0b89 0x5e612485b10bca 0x24840c3cc6d04fd 0x69e5da8d6b05ce)) (q (w 0x9fe05d819314cd 0x1de413f828304e5 0x1ea42d382490176 0x33a448581791396) (w 0x35426787a10c56 0x5e6037813f010a 0x2e2455485830b01 0xcc17a84e50372))))) (q (q (q (q (w 0x163c19280eb007e 0x654124826f18ca 0x342c46280bb015e 0x1bc17c808509d2) (w 0xfe06a813f02f2 0x32dc052406f8576 0x1bc09f80d51a16 0x5e601f80850ac6)) (q (w 0xfc04280b501c9 0x6d40fd896081cb 0x15d43c042839322 0x2ef449f87a91422) (w 0x5bc12782e7102a 0x9bc05f82b70506 0x342c48f824918ca 0x108c2b1817901ca))) (q (q (w 0x65401f808509d2 0xfe06a813f00de 0x137c037cd53013d 0x21601f8c370352) (w 0x24441188a9b1a9d 0x157c3fc40d588b6 0x3543d987dd1002 0x116c042890b1ad6)) (q (w 0x277401f8c370352 0x1f944848c22810b 0xfc427802d0f7a 0x1cec6af8738805b) (w 0x35639987290e5a 0x5ac072c2c30fbd 0xfc522828103ca 0x277401685f108b6)))) (q (q (q (w 0x12c2016c0851216 0x8c40a385b307e6 0x35ac04f8911119a 0x116c47d8afb1216) (w 0xfc2118c370352 0xfc43d4085805a 0x2db420e85a2827f 0x17c457785930b7e)) (q (w 0x125c6694179880a 0x53c2c681a98b4e 0x9640bc823303fa 0x2e46b580b5148a) (w 0x116c2f8840511f6 0x21417c890b027e 0x23142678423005a 0x1be037813e805b))) (q (q (w 0x17c422d8aeb15f5 0x137c0b585af13e6 0xb428f89dd00de 0x3945a1402d827e) (w 0xa040b585f113ba 0xb4485845b148a 0x265a016c13f0be2 0xfc3e7406f8676)) (q (w 0x181c06280fe810b 0x1f7c18182bd150a 0x16bc37a86290cfe 0x7f6600809e82f3) (w 0x242c22d85f1176a 0x307a016c13f005a 0xcac55a895f0c12 0x604489869d02ca)))))))) (q (q (q (q (q (q (q (w 0x33c09c41818726 0x60454481030636 0x2eac0378a5d0726 0x18a4598833b00ba) (w 0x1b2c45186f50c8a 0x1bcc34886eb117e 0x216c34181398b5e 0xfc57c872303ca)) (q (w 0x27f409f85f1005a 0x93e22d8a568463 0x7940d487a91aa9 0x242c05a824f09be) (w 0x17c41188405005a 0xb601f813f08b6 0x30b20d4c6cb1761 0x1f940bb8bbb017e))) (q (q (w 0xcec4268d5f09b6 0x228c3658085109e 0x1ef441585af0dd6 0x2160168ad7007e) (w 0x16bc37585450351 0x30ec40088070ff2 0x116c6bc41a98bea 0x30ca118c90b010a)) (q (w 0x20343ee854311ae 0x1ffc5b38d5f175e 0x1fe42d786eb0d96 0x8c43d98801100e) (w 0x21422d802d15ae 0x2b5c01f81a91216 0x2dda0d4c085005a 0x2d9c2a1874711ae)))) (q (q (q (w 0x1c9c39980d51ac6 0x30c206ac7390e82 0x157c02e8bdb0b4e 0x16bc37a86290272) (w 0x1b2c06a86830273 0x2be405a85af0dd6 0xb456b803f1216 0x3560d4808508b6)) (q (w 0x1d1a118c21f19ed 0x19fc22d80b519ee 0x1f2212cc21f0dea 0xa0e3e287bf0c36) (w 0x174037818114b9 0x221c05a87411756 0x228c37a864510c2 0x2cc43798691117e))) (q (q (w 0x16bc37586cb0506 0x4e43a341818676 0x6a4485803f016a 0x16bc37586cb0506) (w 0x3542f3833b15ae 0x1ce209cc02d010a 0x14d405a81d717fe 0x28545a58bd5072e)) (q (w 0x4e42a28b670782 0xa0c5988181043e 0x191436588bf055e 0x16bc37a86eb0de2) (w 0xb456b85bb0676 0x21406a85e70352 0xc0a042c6831216 0xe5c1da853503b2))))) (q (q (q (q (w 0xabc5ea8a151696 0x1bc433f88a3117e 0x87c2d786f50dd6 0x21442d40d58a8a) (w 0x179c48d82a8810b 0x1a941f681b08273 0xed429a864903ae 0x191450a857d072e)) (q (w 0x1bc415788a30dea 0x1bac45f854517aa 0x17d404f41818b5e 0x3054594857c8353) (w 0x75e2a286f1055e 0x1de451581471751 0xd8c4338bc70302 0x169c40c885d0ffe))) (q (q (w 0xd9c01f85bb122e 0x228c22d8af9010a 0x4fc39185af0dd6 0x4fc0d4802d19ce) (w 0xdec01b83728303 0xfec19783830353 0x1f5444d80af0176 0x21843c085ad198a)) (q (w 0x1e1a141c45b0f4e 0x87c11881d7170e 0xd9c01f8ca70506 0x1bd4314867f08b6) (w 0xb448b41d78b5e 0x206406a88668463 0x75c2f382310b4e 0x16ec28e87230302)))) (q (q (q (w 0x2be40168ce7010a 0x1f6c3a3402d827e 0x3560758276810b 0x1842016c02d10b5) (w 0x4a20c0c5f503c2 0x75e5ba82a7065e 0x219a0f0cd650f15 0x23340f987e70f36)) (q (w 0x7842d387d1021a 0x4fc22d802d0b52 0x2bf43f341f3813e 0x252c19d8485062e) (w 0x169c430882d10ce 0x8c601f813f06c6 0x75e2fa845b03ad 0xb4118813f1216))) (q (q (w 0x27c0f9881d0e46 0x17c4144811083e7 0x1b62118c90b0223 0x6b458942838176) (w 0x1bd430a80d10586 0x31ba0d6c6eb117e 0x2f644e442a985da 0x5743c687af04ee)) (q (w 0x1e7c118415d82be 0x7cc09f82f90b4e 0x33146694231805a 0x17c422d824f080a) (w 0x1e7c05d81a68577 0x169c3bc87e71176 0x17c411887a9035a 0xb42d7813f08b6)))))) (q (q (q (q (q (w 0x33020d3c1f30e46 0x1ea44e582890222 0x2bec47d82bb0ef2 0x13e43d0845b0be2) (w 0xfc0d388f309da 0x3ec0f982f9005a 0x2bcc3f341a78e46 0x23c42d487d1141a)) (q (w 0x1e7c433845b0bce 0x18a401f85a7109a 0x69c40e85af0dea 0x154c35742318e46) (w 0xa044c880af02de 0x1f543c080bb0fbe 0x9d2144c7a70fda 0x2ec13f82a9030e))) (q (q (w 0x1de43f385a90fa2 0x1ea40d685a70f3e 0x69c40e85af0462 0xb601681f30e46) (w 0x216a0c3c8a30f69 0xa143ef402d805a 0xb0c5bd41a7857a 0x167428b8b90835b)) (q (w 0x7f60fe816a83e7 0x4fc2f8803f03c9 0x1f8402e880483cb 0x1322118c72d0f62) (w 0x82c39281330256 0x1f7c15b82c904ee 0x4ae2f885870b12 0x18a426f8af303f9)))) (q (q (q (w 0x2ed431585af0dea 0x4fc22d890b0be2 0xa0407281e48267 0x4fc2f8845b148a) (w 0x13920fec1331216 0x15640ce824913be 0x7b4566427f9ad6 0xa04095812f13be)) (q (w 0x9242d786eb117e 0x9fc6b58559033a 0x2dca095c5f10e4e 0x24942d985370aca) (w 0x35ac09585c50b92 0x4ae2f887270db2 0x664124828117f5 0x139c46f832083db))) (q (q (w 0x172449285b30a6e 0x15640cc81ed0b8a 0x34243ca427f9ad6 0x8c4095827f0f12) (w 0x2ec09981fd03ca 0x116c01685f1015e 0x1bd4314867f1216 0x4ae09f862b0b5e)) (q (w 0x1f22099ca23150d 0x29120f2c76917da 0x7f63f6821f146e 0x181a099c9610265) (w 0x169c3ad42319362 0x1ca412c874084ff 0x7963c481e484b3 0x7945798d09035d))))) (q (q (q (q (w 0x18a40168259194e 0x303a0d7c5af0dea 0x8c41248259833a 0x3fc57980c50f62) (w 0x1ee43e2874d0052 0x2e431487c30ce6 0x116c613809e8553 0x242a15dc90b027e)) (q (w 0xaec09f862b035e 0x3ac08341af8256 0x1a6c124821f033a 0x34243f087731066) (w 0x1ea40d680bb0552 0x1bac0168723035e 0x2bc2d786f50cfe 0x2cc409582bb1216))) (q (q (w 0x4ae22d8c26820f 0x11451485a70d2d 0x18a405780bb020a 0xb439185af0dea) (w 0x6be09f81071216 0x7f206ac19d01a9 0x25820fec7f30bce 0x1e1c478893d03da)) (q (w 0x7b607f80bf08b6 0x179c44382590d41 0x181c0fe824903da 0x2a2408280c500ae) (w 0x34ec38b8c1b01fe 0x116c016803f03ca 0x2e405d80af0cfe 0x796314813f194e)))) (q (q (q (w 0x2b8c13b8d451231 0x1ec43b4819d0492 0x7b605d86730f8a 0x1c2a0bccd1f02f1) (w 0x5c3a7874919f6 0x2fc062860702f2 0x41407f805700a2 0x329c05c867f094e)) (q (w 0x16bc37a86291836 0x2bcc0f281ed0e2e 0x19fc31482af194e 0x137c2d786f50de2) (w 0x18ac485802d035e 0x19ac15d810706ce 0x23243cd872c80a3 0x1c9c3978cb704d6))) (q (q (w 0xfc2dd862b119e 0x242c09f845b005a 0x71c6b5410780a2 0x2f9c65741798392) (w 0x5d40888c2f07ee 0x199428a842309c2 0x2ed4016805102f2 0x4fc2f8845b1216)) (q (w 0x8401b80708223 0x9046578c2f029a 0x199404f81e104d6 0x14542f88bb502f2) (w 0x95409f845b005a 0x41c07d80511216 0x1641f4899a8043 0x2bf43f087ed0e1e))))))) (q (q (q (q (q (q (w 0xc4410384e7066a 0x14f433288f7150e 0x24940a68c590b6a 0x9ac59f8b750b92) (w 0x17d40f08cb7054e 0x4fc22d802d007e 0x27c028890b04aa 0x1e42010c1070042)) (q (w 0x10140ba403f9aca 0x27a038c5170be2 0x8401f807103ae 0x242c09f845b005a) (w 0xfdc0c8402180a2 0x1c9c01fcd6b02ea 0x116c5da8515016a 0x145401f41078be2))) (q (q (w 0x1e3201fc5f1176a 0xfc0078161171e 0x41c2d786eb035a 0xb421185150222) (w 0x144485813f08b6 0x179c5ab41078042 0x5744b08bf90fe6 0x446158829f0cca)) (q (w 0xa0408882b70fbd 0x8c2088c0fb0846 0x3474067815d818a 0x1f843f587ed01fe) (w 0x338c3f941759662 0x18a408888f101fe 0x2fe2088c5af0dea 0x57468f4191832a)))) (q (q (q (w 0x1d3c0ba802901fe 0x2cc43f087eb0d7a 0x57615b82c70322 0x1f843f582310c9d) (w 0xa341098c651662 0xc0405f80cf018a 0x19fc07f81a70fbe 0x5d62d786f50c52)) (q (w 0x1d3c3a480eb18c9 0x5741448175002e 0x2e465387b70222 0x19fc31480af0176) (w 0x41c39185af0dea 0x95409f845b005a 0x41e01080511216 0xfc44bb8b6b11d5))) (q (q (w 0x1940f9837909ca 0x1b640388355032e 0x2d405780bb0e4e 0x31920aec51708b6) (w 0x1c43b3878d1a32 0x21a0bac45b0be2 0x1af407f8065017e 0x172c0168ca70eda)) (q (w 0x21c4c68c64810f 0x329c579811102ea 0x1bd431480af0176 0x84083815d0b5e) (w 0x116c016890b00a2 0x14143ca4021827e 0x1bfc685803f0f3e 0x116c0168423177e))))) (q (q (q (q (w 0x197201fc021027e 0x164c0fc84e506aa 0x17c42028d6b0ab2 0x13a422d8cad140e) (w 0x116c462807080a3 0xfc010890b00a2 0x2052038c02d027e 0x1a5c0d681f312ee)) (q (w 0x2bc57985a70c42 0x1c40eb80a50176 0xfc010805102ba 0x21e016813f1216) (w 0x1940b78cd1048d 0xc940db88eb06aa 0x158c04388170322 0x2bc05d807103ae))) (q (q (w 0x13a401f890b00a2 0x86016813f0042 0x33b2016c5f31011 0x32744a5403f8042) (w 0x236441a886f1106 0x33aa028c02d0b76 0xe0425840718042 0x13342cc81410542)) (q (w 0x359c66d8b470986 0xbac6ab408788b6 0x1d0a052c2550042 0x41e010803f016a) (w 0xf243f78ca51121 0x218c3e384f100ba 0x41c19d802110aa 0x1d0c02e88908223)))) (q (q (q (w 0x1f1c4458477016a 0x44401f85e510aa 0x13442bf413f8042 0x1a4436e81ab06d6) (w 0x1b4c36886cb0c8a 0x87c19d817f1abe 0xbc455141418fde 0x1743c186431336)) (q (w 0x92405a87431702 0x220c2fc83e50282 0xfc42a88630f8e 0x44402882f90676) (w 0x14609f850f0042 0x17f2088c3d71501 0x144437413f8cfa 0x14601088350042))) (q (q (w 0x354452e83d50405 0x5e4278889d017e 0x1e0c12487ab176a 0x17421e888b17fa) (w 0x2eba0a0c0210676 0x19fc36583010b9a 0x26da0aec6930d16 0x1a541bf8d1f181a)) (q (w 0x57403783290656 0x1204580871d043a 0x1e0c0a0846d0906 0x3004445880917fa) (w 0x17454b87ef087a 0x2ed46b581e9020e 0x21e4410805108b6 0x2e43b0851f0f56)))))) (q (q (q (q (q (w 0x1f1c43184f1007e 0x8441a886f0676 0x32c23688b480df 0x2ddc3c18a410a86) (w 0x1eac46b8bd91246 0x29740a28b608283 0x11b40ae87830e3a 0x222c4a58bfd0d1a)) (q (w 0x309c404821f0282 0x1d0c02e8a970fde 0xcec03780b51106 0x218c3e3886f09e2) (w 0x14422d8021106a 0x30442e8406f807e 0xf7c1ec85330d2a 0x1c0c5a5857917aa))) (q (q (w 0x2d9c36586cf0dba 0x220c445821f0a8a 0x1f1c43788090a1e 0x208443c883510c6) (w 0x1bc2fa85f10bce 0x33ca028c02100a2 0x34445c406f8042 0x155c3a187ef00ba)) (q (w 0x222c23b8081016a 0x1f1c3d5842306be 0xda40b240818042 0x22fc31f89651502) (w 0x19d433c83d71146 0x35b453b84bd17ba 0x14246b581e9133e 0x20841618ae908ee)))) (q (q (q (w 0x2e43b087ab10f2 0x22e20a0c4770042 0x34a4081415d8196 0x347c608897282eb) (w 0x1914253821902ca 0x12e4364867f0c52 0x33c63b8d6b0882 0x5743c18175017e)) (q (w 0x92405a874300ba 0x222c23b81410fde 0x20840408809014a 0x218c28487ab10f2) (w 0x8405c87610f8e 0x8441a8051007e 0x42c222843a8103 0x1542bf89850a62))) (q (q (w 0x253c157864b009a 0x153414682851146 0x10ac35f86c10d86 0x11dc1f284bd0dc2) (w 0x136284821f13c6 0x1343b080b919e5 0x220c43188791042 0x24642ee404d8042)) (q (w 0x1b8436485430cfe 0x1b8202ac47915c2 0x1774520854308da 0x11044e240a58b62) (w 0x29415b891b0602 0x1eac2d880550f06 0x13444540558042 0x218c284821f00aa))))) (q (q (q (q (w 0x136010888307ca 0xf9405a8cc70e85 0x11dc01087c71106 0x156010886300de) (w 0x1d0c5bd86bf12e9 0x32ac05a87ef056e 0x294422087d719fe 0x222c6588d050b5a)) (q (w 0x220c026880900aa 0x1eac42a80510102 0x843e38863106a 0x180c1d88348809b) (w 0x7dc32885c70db6 0xa0414682850a5a 0xc04181857f1696 0x1b24361867f055e))) (q (q (w 0x222c2d8821f10f2 0x23744e3874280ab 0x1e3c68f87ef03e2 0x19fc32283010606) (w 0x217c4b088fd0dce 0x11d423787830d2a 0x12f42718ae108da 0x21e441084d300aa)) (q (w 0x16c410f83e50f56 0x2e43b080211116 0x142442a85bb11b2 0x15601087c710c6) (w 0x1be12a80211201 0x294c3f782b7112d 0x34843ce80bf01a2 0xcac35f88a3117e)))) (q (q (q (w 0x254446d84bd0652 0x11dc037874300ba 0x142443c882100aa 0x220c1f287c710c6) (w 0x1f5a02ac02110aa 0x20d4028805500e2 0x33c202ac04d0042 0x12f44aa86bf066e)) (q (w 0x1afa037c4770a12 0x347c17f408199e2 0x442067c4a7014b 0x35c425e8a77041e) (w 0x18fc36281b102ca 0x19d433c867d117e 0x3044067410b8a12 0xf740408a770d2a))) (q (q (w 0x154423b806f07ae 0x22fc0b4834280df 0x19d433e810b1146 0x1bc02e84770a12) (w 0x1d0c02e8175018a 0x134c05c8761016a 0x20d443c882100a2 0x8444587c710c6)) (q (w 0x179401680710fae 0x215402680550ade 0x13440d8402d8042 0xf9410f8a3f0afe) (w 0x136157868f0c82 0x15616180d11339 0x2fc06886f90fdd 0x18146ae81030f06))))))))) (q (q (q (q (q (q (q (q (w 0xac410f83030cf2 0x309c52288090502 0x144685874300ba 0x1f1c41a802d08b6) (w 0x59a037c0211106 0x20242d887d70516 0x1bc0c08087016a 0x218c01684231106)) (q (w 0x33b2037c0210f8e 0x222a038c021016a 0x223c57687ef087a 0x22fc33e8d1b0502) (w 0x2066ae86210c4e 0x11b41818b011441 0x40c31388b90cfa 0x1741248c77017e))) (q (q (w 0x31666187ee810f 0x1eac6b587c7010e 0x222c3a1880908b6 0x1c4685802105d6) (w 0x21c1408a44810f 0x1f1c40480810f06 0x20d40388d0b0e86 0xb422d802100a2)) (q (w 0x116c6858c2700de 0x1543f74051805a 0x15601087431012 0x26643c180bb13cd) (w 0x2fc0818621117e 0x271a037c7431012 0x189c320867d0dbe 0x1bc1e3821f0c4a)))) (q (q (q (w 0x1d0c02e80550492 0x1f1c404821f106a 0x17c44418d0b0042 0x17d401085e71116) (w 0x342c05a802d00a2 0x14616585d2805b 0x148202ac4910f99 0x21e2037c87507ca)) (q (w 0x1bf42e840718e7a 0x87c27b88fe8103 0xb340c18208810f 0x3e414b823a819f) (w 0x332207cca0b13a6 0x11442d9838d080a 0x44622884c30217 0x1fea0a0cc830af5))) (q (q (w 0x23841b7415d8042 0x1bcc31486910206 0x5842d141678dea 0x1224088415f82be) (w 0x31020bac5f502c3 0x244432d41798916 0x17d42d9817508a2 0x1214686874282eb)) (q (w 0x5d40a581470f06 0x5e40ba80211116 0x13320bac5f50b66 0x11442fa81750216) (w 0x1d0c6a98c728217 0x843d541758bea 0x16d447b831082f3 0x2cfc61382a71972))))) (q (q (q (q (w 0x5e42fa845b007e 0x27e433b8aae807f 0x70c155819f0a52 0x17d40748c2b04e6) (w 0x196c128800d000e 0x2f2003c12b007e 0xc4c32d817997ea 0x4ac01f800708b6)) (q (w 0xe9c5cb838e800f 0x5e422d82ad0292 0x17d400987990a52 0xfc09580070293) (w 0x169c42340078216 0x60601f812b907a 0xa9c08683a716e9 0x60e2fa85bb18d6))) (q (q (w 0x123c18383a70029 0x94407485d904e2 0x52414c89e502f2 0x17d40c085290306) (w 0x1e003803f0216 0x1e6201fc48f1329 0x141c41e41498dc6 0x2d8a0bcc7bb108e)) (q (w 0x18c4f5845b172e 0x1c0a5810b0bea 0x286407184b080c7 0x103c5008a2f01b6) (w 0x17d42638b97099a 0x18c0a583050216 0x18e003898f0dde 0x5d403180210291)))) (q (q (q (w 0x1e22d800701f6 0x1752031c59d09cd 0x2faa06dc47b0a96 0xb0c58c410b89ea) (w 0x171c2d885f88293 0x7ac13241758b92 0xc84191842e8303 0x6461f389548307)) (q (w 0x1eea0d3cc050205 0x10440af41ab804a 0x16b437b415f8b62 0x4c0078009016a) (w 0x23420d6c7270f3e 0xe520d7c33b07ca 0x16943d641b18732 0x71e3cc8021036f))) (q (q (w 0x7260c2833f09b9 0x17ea0f2c45913d1 0x4120f5c5e11606 0x2ac426b41ed8c4a) (w 0x7843c841f189b2 0x4c0078bc083e7 0x113c26340098012 0x88c181400f8912)) (q (w 0x7f632f826683f3 0x2c82101c68103e1 0x12245904209891e 0x4462f38110841f) (w 0x262210cc5a50e89 0xf44fd42478192 0x2b6a12cc249144a 0x305c3cb4271917e)))))) (q (q (q (q (q (w 0xa2627883be84ef 0x3fc06182310471 0xa5e22384be8517 0x234214cc05d1a79) (w 0x40a14fc47507ae 0x616025818519be 0x222a154c05d02cd 0x116464942ab94b2)) (q (w 0xaee2448b5c855b 0x16ba165c5eb1081 0xd2c00542eb89fe 0x191c4e742f59352) (w 0x80c32542fb8d02 0xb2404083008407 0x2f7c5d64081843e 0xc1e00280bc860b))) (q (q (w 0xc4e4c483eb12a5 0xd8218bcd01097d 0x261218dc9c11692 0x12fa18ec0530096) (w 0x22cc45043218d6e 0xcae45f8632864b 0x1a8a19fc47f0979 0x29ca1a1c55b0942)) (q (w 0x3a413943478bca 0x17cc65e425184a2 0xc1e00683068697 0x9e2108027087d) (w 0x16ba1afc1d10601 0x191c435436b9a6e 0xdce2db8a3086df 0xe0e2d787530de9)))) (q (q (q (w 0xc0418182c5051d 0x81c4ab428f94c2 0x81e2d885df16fa 0x81a1c6c3d71571) (w 0x1b3430d43938bca 0x77465443959946 0x9f60d981dd84fa 0x21921cbc5110b5d)) (q (w 0x319a1ccc5a70042 0x26121d7c0c1018e 0x29a2060c0c1018e 0x169444240c7936a) (w 0xed624286b08767 0x2c321ddc9b51299 0xa0a0cec19d06b6 0x306c4c24283815e))) (q (q (w 0x57c0db435b9512 0x9a20afc2d9038e 0x1cc20dbc26718d2 0xb8a0e3c44f08b2) (w 0x122c08842698bde 0xa0e05a82828223 0x432171c45917e1 0x56c099410d9aca)) (q (w 0x56e2f28a9c8267 0xc52107c417041d 0x179433143158bd2 0xf1e2f288928783) (w 0x2a9a192c4a10649 0x17dc07c43c98a46 0xa7e19b829e81f3 0x30d219bc21d1525))))) (q (q (q (q (w 0x3446a643dd843a 0x606166818087d3 0x1320c2c0cd0309 0x16dc6ad404d8a12) (w 0x248c51942cd8bd6 0xfce462892287db 0xf4a165cacf0595 0x2c5e043d387ee)) (q (w 0x105e13d8266881f 0x27e220dc4911641 0xb241da441d8be2 0x1b3c3818b4c876b) (w 0x10ae11189668853 0x10ee160805d1a85 0x188431486c90c99 0x10fe10e866e887b))) (q (q (w 0x12262db849f0bbd 0x2bc224bc2c10fbd 0x29e12480b1014e 0x2f8c30380c31521) (w 0x1bd43148a890cfe 0x36c3c744ab8b5e 0x194c402804f044e 0x60468f86010c0e)) (q (w 0x22fc362896714a6 0x334061867f0c2a 0x1bac3798285051a 0x16bc072836b0dea) (w 0x87c48a40db8586 0x2cc42de8bdf0dae 0x18c21b44b1819a 0x12c400c869f06ba)))) (q (q (q (w 0x2a640bb846d0a86 0x2ac5d680510caa 0xb0c5378763052a 0x2fc438887d03a2) (w 0x12ac06d40518fb2 0x3342d4805100c7 0x2cc443e884906d6 0x259c30a818101ca)) (q (w 0x22fc69a86f50cfe 0x1462d786eb1146 0x2cc41b580cd00c5 0x54008897080c7) (w 0x16642d98a1d1286 0xc8422081b10b8a 0x24542b78a550bf2 0x1a1436d8391068a))) (q (q (w 0x18dc31d863d0c92 0x5dc5ef81890032 0xa545d686551532 0x172c17c84b300a2) (w 0x34d437986910502 0x1bac45f8a531146 0xdac06685a903a2 0x19fc4b381811662)) (q (w 0x1bd4161861514de 0x134c03180e50b5e 0x6f438c40db8b4a 0x2454626822306b2) (w 0x1b1c32486db0722 0x62400c86370c7a 0x195454c817717be 0x14414a810f175a))))))) (q (q (q (q (q (q (w 0x1d743e080ab0b4a 0x34d441f877b0fa6 0x1bac45f8a531146 0x16a406480bf03a2) (w 0x604598836b019a 0x1854537867f12ce 0x3942d786f50586 0x41200cc0db00c6)) (q (w 0xa5a028c0ff0e12 0x11d4237837f14aa 0x17ac57d40ab8886 0x15240bd84d881b7) (w 0x19f4362864c81cb 0x18d40b6410f8cea 0x626247843482db 0x6f60e5852b0c15))) (q (q (w 0x280a14bc3d70979 0xd40d041e783ce 0x4060668100868b 0x1baa1acc38906e5) (w 0xe3c17a436b97de 0xa9c498823a86e7 0x44435d438f8482 0x2d942668b970746)) (q (w 0x6fc3ba439188b6 0x2e720dfc2b705ca 0x916106824512f6 0xb2a1d1c40d1a65) (w 0x34ca165c4050a26 0x125435d43d7854e 0x8440f440d8916 0x110e0578a8e886b)))) (q (q (q (w 0x82610782090021 0x24b214cc4790531 0x8441444ab8be2 0x130e30f86928963) (w 0x2f02264c4a11505 0xe3c18c44cd934a 0x126c1ac4319854e 0x1de03b8b1c86b3)) (q (w 0x34ca268c9171105 0x8444240bb8176 0x3c40748bc089b3 0x138624883ec89b7) (w 0x207a273c41111c9 0xcc13a44ed800e 0xaec17a44f1806a 0x4227ac0e913ae))) (q (q (w 0x20da107c20f1186 0x2e469945078b4a 0xb461688d328173 0x143e2f9810d1af1) (w 0x22a28ac0b50e89 0xdd42898061070e 0x2bc42048591174a 0x14e405a80af02a2)) (q (w 0x48420f817305be 0x28e41888843155a 0x247418c838f0a1e 0x7842f9810d054e) (w 0x13446998249103e 0x20ea045c68309da 0x8441e410d8042 0x22e2d4808a8243))))) (q (q (q (q (w 0xd6a0a0c1410605 0xd5c19242a7976e 0x3b44d243038ac2 0x13602681ec864b) (w 0x13320f6c21f180d 0x144055438789b6 0x960128d3280a3 0xa62017c02f0315)) (q (w 0xb7453c40ab8196 0xa4402e80c68317 0xa6611188e2818f 0x2f02266c8bf1699) (w 0x158458444ed81c2 0x2d605a8d328a3f 0x29b2276c4ed14d9 0x22206cc4ed01b2))) (q (q (w 0x34ca044c47f059e 0xad44d940af815e 0x14860688a9e89db 0x103a005c00b1ad1) (w 0x6ac41d440f8022 0x103e00a840e8357 0x14ae2b084a112ad 0x2a29acbd10e35)) (q (w 0x1114568400b8022 0x334118453d88de 0x19c425c45499a3e 0x114c231840e8a9b) (w 0xcfa2abcd050aa7 0xfec2074559856a 0x157e44a8c5687f7 0x9e2d98453004d)))) (q (q (q (w 0x2f92152c2a51a65 0xe1467c436586ca 0x11dc469438588a6 0x22841e589568ac7) (w 0x28e469945658942 0x133626686ea8acf 0x1772255c4010955 0x34ca2b4c55d167a)) (q (w 0x126c18d4571912e 0x934699431b8712 0x15d61788488849b 0x1bd433f8ccb0601) (w 0x34ca2bdc6f1055e 0x974699416f82de 0xa8e1518d3284bb 0x34ca05ec2550179))) (q (q (w 0x5c469940b18162 0x9261248d3282e3 0x34ca125c24b1a65 0xacc699425b84b6) (w 0xac61588d328567 0x34ca2bec8d71a65 0x2584699457f9322 0x160e5068d328b03)) (q (w 0x34ca2c2ca0f1a65 0x29d4699458793fe 0x16365328d328b13 0x34ca2c7c91d1a65) (w 0x2aac699459d957e 0x16fe4668d328b5b 0x34ca2e6c7f51a65 0x24cc6994017802e)))))) (q (q (q (q (q (w 0x17564568d328ba3 0x34ca2ecc9111a65 0x197469945dd976a 0x115e22b8d328bef) (w 0x34ca300ca2d1a65 0x30b469946119426 0x18d65e18d328c3f 0x34ca31bcb831a65)) (q (w 0xa74699463d98ca 0x9ae1358d32853b 0x34ca320cc511a65 0xf0469946438fee) (w 0x191e5438d328783 0x34ca099c1331a65 0x75c69946499ad6 0x3e607c8d3283af))) (q (q (w 0x34ca326cc5b1a65 0x8bc699425984b2 0xa0e1418d32845f 0x34ca12ac255060d) (w 0x145469940a7814e 0xc6618c8d32860f 0x34ca221c4431a65 0x143c699438f871e)) (q (w 0x14564748d328a1f 0x34ca329ca451a65 0x119420741ab8356 0xfc41fd445588aa) (w 0x2154478888a87e3 0x32021fdc479090a 0x60a232c3d507d6 0x10445fa80a11642)))) (q (q (q (w 0x27620c1c0550922 0x26ea32ac3750066 0x1814153465b8822 0xa9e33a86791146) (w 0xa9c17f85511821 0x111423b86950d32 0x33d44c2465d8892 0x2a2415e864b1836)) (q (w 0x10f417f8551094e 0x197623b865d021e 0x1b2453b8bdd1501 0x1884314843d117e) (w 0x21ba21ec4a70aa2 0xfbc15b82891716 0xa041b3820105fe 0x220c4658863005a))) (q (q (w 0xa260d1882110f2 0x14b40fb85030af1 0xa0414285c70ca2 0x87c53484670602) (w 0x2f7422084450512 0x16c42a884b9097a 0x1b2444588a71112 0x18a421e86cb055e)) (q (w 0xa9c1ad86210c4a 0x7de67a882110f2 0xa2645f89e71a5d 0x4e00984e709e9) (w 0x104455d8bf31781 0x151426640138026 0xaec1b98432854f 0x104401f820901e6))))) (q (q (q (q (w 0x52009c4e70026 0x139c05088c30576 0x2862d28442802b 0x25c434b85ab0885) (w 0xfc59c84e70176 0x3ce2498b1f0822 0x4c0798af50179 0x83a009c411002a)) (q (w 0x6b4210831f01c2 0x104407d80b30152 0x137c3a1401589ce 0x2b41048bc08153) (w 0x104400a8013016e 0xfc207401389ce 0x4c22c844f0822 0x5609e845e8027))) (q (q (w 0xfe2ed830b0bc5 0x2b62db849b0bb5 0x10745fa8b2b0a51 0x17b449340b38026) (w 0x95c05a40b78482 0x21143208bce817b 0x6aa070c7fb0b52 0x3ce39a85a90966)) (q (w 0x17842068537103d 0x3cc41d85ed0b22 0x16bc37a8615037e 0x164c27487350fc6) (w 0x18a412340f38bda 0x127c25e87750d92 0x10241fe87150d76 0x2e620d5c46d07aa)))) (q (q (q (w 0x20a41cb86f30d8a 0x10320d5c3c50356 0x17840d5883b0802 0x14840bc83828357) (w 0x17b40d582b705ca 0x6ae3dd87350fc6 0x5e441f8a5b0489 0x1eec3f18799159e)) (q (w 0x6b40d580f2835b 0x15c0b640f38e6a 0xe8c0ab87151512 0x191436584af0b52) (w 0x148406680c30c52 0x16bc33086f50dd6 0x157441f817902fe 0x1eec07985430aaa))) (q (q (w 0x204c3cc87e301c2 0x2f439a88450ff6 0x15542d486008187 0x2b645e740e185be) (w 0x2f3a070c2df01c2 0x3840e1855d1866 0x30c3fd88450bda 0x2dc2d4863681c3)) (q (w 0x1fec3cc80c301c2 0x3e205bc847108a 0xe8423540c3828e 0x3ce1088c6281c3) (w 0x1c4207cc4450679 0x16943f8415787ea 0x26bc29087e282db 0x1054209800a82f3)))))))) (q (q (q (q (q (q (w 0x6ae12685a28017 0x13ec0bf836b0b5d 0x6fe2d28870835b 0x1e0a107c52112b9) (w 0x1840ab42458f52 0x91e26d857082af 0x9362d885d705dd 0x1f1a12bc5eb1615)) (q (w 0xbec19642bb95f2 0xbee1ec857685df 0x222a196c35f0fbd 0xcf6009884b0042) (w 0x95420a83650645 0x9a43988b4511ca 0x16fc6828a2f0222 0x1eac22d892f15ce))) (q (q (w 0xd8c07d85b10bea 0xe42088c013067a 0x12cc0108735121e 0x1d0c12ac5f505f2) (w 0x9a40a58aca84d3 0xd9c259801304aa 0x35241c2809484ab 0x52c4f5845b14fe)) (q (w 0x17d408882550e8e 0x35241c2840e812b 0x52c4f5845b14fe 0x843a141118bea) (w 0x4c088814b8e6a 0x1c1c02b89da8223 0xb3c0a685d30e3a 0x231c0688b97090a)))) (q (q (q (w 0xbe425988470e62 0x16cc0098111012a 0x17641eb8129065e 0x25615d845b0bea) (w 0x4c04a80210efd 0x31741e68010812b 0x75c120831f15f6 0x2ec197809503e6)) (q (w 0x2bc2ec81290b66 0x116c2fa82f907ae 0x2b9442340119a56 0x34ac05a4095906a) (w 0x51c13586528223 0x116c69583d70bea 0x4429b82a0828f 0x17642cc83d713f2))) (q (q (w 0x75e2fa8d2b08b6 0x356407e83fb0c25 0x8410787430f06 0x2efc0bc8a9081fb) (w 0xadc07e88470e6a 0x23dc0a683110556 0x444008825f04d6 0x17642da83d7125e)) (q (w 0x51c2fa8d2b08b6 0x12da07ec1d70012 0x1dd402e8179059e 0x97c41487351096) (w 0xf5c49781110022 0xaec01681471a56 0xc7a008c01101fa 0x2fd41d380af0412))))) (q (q (q (q (w 0x166400480110a52 0xf5c2fa845b0bb2 0x2d40a540119a56 0x222c1618d26805b) (w 0x4ac01080d11012 0xb60168011125e 0x202444582c31289 0x190c44540fd8e86)) (q (w 0xb0c22d87ab0f06 0x1e0a0a3c2ff111e 0x116c45286430e96 0x270c445414b8f56) (w 0x19d444180d10296 0x51e4418281028e 0x21bc213846d1889 0x34433a88a3030e))) (q (q (w 0x1c740a28c7c8297 0x52c44781f90f06 0x15bc008845b01fa 0x1d0c0a380090b02) (w 0x202401682810042 0x2d409580110042 0xb42d48ceb005b 0x17141d38d4e805b)) (q (w 0x186a07ec45b0252 0x29f42e24147973e 0x17c411414b8b86 0x9ba033c2bb00ce) (w 0x16c21f417984fa 0x14c2de836e80b7 0x1b1408280ff1ae2 0x1c3f141058c4e)))) (q (q (q (w 0xdc4ec41878022 0x6ee0dd82ba83af 0xf5c2df83ad0cf5 0x7e6389853483e7) (w 0x1d52104c5f30631 0x38c2c2420f8536 0xe8c2ae854081c7 0x9a64a082ba84ab)) (q (w 0xbd2069c0d30c2d 0xd4c2088b33004e 0x180c68985c4804f 0x9f6282883c84d7) (w 0x7c2c0818d02f1 0x7e0b882490ace 0x1baa0b8c5a5060d 0x4c3b941798656))) (q (q (w 0x7c26d863c8537 0xbd621180250576 0xa6a18cc4230049 0xaec01087751a12) (w 0x1dda14dc7850f06 0x1e0c010829b004a 0x72a14dc2bb0f0a 0x15fc0b784cf04a6)) (q (w 0x10642c2863d0b02 0x241c00f877101d2 0x1e0c01087750536 0x7e12487850ece) (w 0x1f8a074c5b10c31 0x128420742538042 0x17ac59d429b8936 0xc8e2d48024863f)))))) (q (q (q (q (q (w 0x78a195c5190575 0x17a428a41e3816a 0x7860f0838e867b 0x3921afc2491969) (w 0x17ac27040e589ee 0x36600480d886c7 0x3ca1b2c5231805 0x153c06740f389ee)) (q (w 0xa661f58298819f 0xaea040c5450101 0x8dc15d4235846a 0x5be0b782ba846f) (w 0xaea114c2290575 0x90415d423f847e 0xdae28b82ba8483 0xaea121c2430575))) (q (q (w 0x8ac15d422d845a 0x1b603682ba8457 0xaea02fc05f0575 0x63415d406580ca) (w 0x63e0c782ba831b 0xaea0cbc1970575 0x1ac15d4195832a 0x64e0c982ba80d7)) (q (w 0xaea0dac1b50575 0x6e415d41b38366 0x67e0d1819e8373 0x14720b9c1a302e5) (w 0x68c03942bb8346 0x68e12081b880e7 0xdbe11b822d0395 0xdce41480210a0d)))) (q (q (q (w 0x11b424c8cb31139 0xbee2a382fa8707 0xc604e80310131 0x27ba04cc0210e89) (w 0x9d413982b70b3e 0x228c0ca86a7017e 0x2bc374438f917e 0x35c5e043918176)) (q (w 0x65c27240d781be 0xb7c12340df86aa 0x104455d8390848f 0x75e01981d685bf) (w 0xd7a11bc2370375 0xd7e15183a3031a 0x17042c083a10ad1 0x3a62d8853701d2))) (q (q (w 0xd40e5816f0375 0x75c0d94035831e 0x92c5e082d1031e 0x2bc12e80bb0b36) (w 0x972125c24107ae 0x57c01285a102de 0x57e1eb8cab0aca 0x103a168c52b0aad)) (q (w 0x20921c8c45d08a2 0x106c5ad43a1891e 0x106c2fb43a38922 0x12441d3c411163e) (w 0x156c5a98592875b 0xd40da43c587ee 0xf661fb840e806b 0xfbe200853b0b21))))) (q (q (w 0x10042c883a90841 0x103c004823b08b2 0x30fc28f85990b72 0x103a11dc555059a) (w 0x3e4f6800f055a 0x132c263844f07e1 0x1254245840e855b 0x15fa0f2c1e5055a)) (q (w 0xcd40d842ad82de 0xfc603788308753 0x3c60c980f10c3d 0xdfa156c2b10559) (w 0xa3e14782b199c2 0x1fbc1d11831 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,152458630924802334858062705820768063848457),(3,139103321989303),(4,163),(5,14161658060),(7,1153054010859249824),(8,139103321989175),(9,15101255881),(10,77380144799411770892738717),(11,8993013788),(12,21103948867122305497852509274935459865),(13,15200423381303346397189),(14,596749970605233053198351302801),(15,6752219967892031258649),(16,16979533911),(17,108313439338637),(18,436896446344929305),(19,9335052418625299865762),(22,1139534415144755255),(23,262474118556631218402674139167),(24,7674638256168252833927),(26,574460399773021121163970379816),(29,113260906021007),(31,9408965508355497402529),(32,1035941177416278183),(38,279804977834438360323194036232),(40,58491711198744486762382038505126961177),(42,140202833797270),(45,31434764827383183528214545),(47,79723788034088),(49,2576165633193640785307732891901977),(50,110510113611816),(51,657605269384003624),(53,110510113595432),(54,110510650499112),(55,13577884560991651110985),(56,107),(57,7379382251952721133609),(59,572010482681241625),(61,9961593115210722435078),(62,59847953106111429574983815),(64,4685981958109330219039),(66,139646432870424),(67,34156213174254879589802025),(68,572010485164466207),(69,869295341517537352),(73,4868332964281059952614886513688712),(74,103371053684300245210218518),(76,684615321202122776),(79,12885893184),(80,138547458678836),(81,4685864843627626627097),(82,122113314174702019548659741),(83,896316942033559604),(84,1245208),(85,29319661219451688064376857),(86,1153061708313092311),(87,1204276),(88,10268745780),(89,1139543211977138364),(90,1253428),(91,1148535560240545856),(92,1286196),(93,1089588),(94,14362550358),(96,14647012049144898576388),(97,8892344059557907259444),(98,6715186865959489511449),(99,309519164669266573278274854934),(103,572014334193360943),(105,1860034478551121951),(106,8523251546600273862791),(107,100615582834820),(108,1040453574142926980),(109,9408924968812025708745),(110,140202162249881),(111,8781695141206379520040),(112,9298167940976811319452),(113,968374536943902772),(114,1612350795918204969),(116,77380661434357069687046196),(119,123709488029855),(120,968374534258720808),(121,13577312601638340780073),(123,963870386419859607),(124,2150175606465101724096830399414301),(126,1153060607928893628),(128,1261048031529345031),(130,8701468188776658315400228334968857),(131,16979255320),(133,99136086636478846428848196),(134,1139533865389334624),(135,176480139878479),(136,153),(138,1024120),(141,999917328266420359),(142,725166955476254736),(144,139102583201892),(148,1153060607593316540),(149,1753174),(151,1040435979809603719),(153,9445872497402972512308),(154,5172633491494854327299237135769750),(156,77078356066364783519350943),(159,71115989949248703876587916558055432221),(160,34156213174242234870497328),(163,4685981958111746572358),(164,571992890830938134),(165,9445872513900076302508),(171,932355636938809479),(172,16912416869),(173,1148557009375166637),(174,1139528366354800704),(175,348491518001388637289741890895436958826521),(176,1153060607929049303),(178,89464348029149190027550728),(179,7647018130941633363885791708913672),(181,12214804534),(182,138550679904310),(183,95118829191208),(184,138546585698328),(185,94569074032681),(186,76473413590753348012212412),(188,1697926886091186238),(190,2064504),(192,1396185707164606511),(193,1148557008301645986),(194,463910897484767239),(195,1139534415145738326),(196,8302003220901925413017),(197,869295344537821319),(198,100617059360808),(199,96218475716648),(200,31435650401709160040374280),(201,100616522227752),(202,127005875298344),(203,127004801294376),(206,9408879933364500881543),(207,1035923583015108649),(208,1035927981531652230),(209,8892375584755567099944),(210,15975303740284385574934),(211,3800421132485601181704),(212,1044949476249731207),(213,1126024165750628404),(214,4464575984431777783833),(215,34155954870293305093595158),(216,12101532537847171063878),(217,792724804889280552),(218,1044931881714614312),(219,93702598165046503502168070),(220,1044931881714384936),(221,1044931881580167208),(222,77077359874610465344946338),(223,138553901129830),(224,311992928758686608703401328670),(227,123709890871416),(228,108202919607636518232317959),(229,102266259734690),(231,2064508),(233,13577312605488242360365),(234,544997681681367081),(235,14429528199),(238,105016045478050),(240,1139543209829343284),(241,869264005636980760),(242,1153061707440529568),(243,130302598029444),(245,77077876509567861988524222),(246,4169292959169311481881),(248,886463599641382996313480216648),(249,1148557006959288372),(250,67707963033333395198836788),(251,8052413747579061154962553893527577),(252,1080973871396167761),(254,231451358846998),(256,1441187618913329169),(257,487302628465918862921066335602695125450796),(259,9445881522747390787746),(260,9335137974920974434356),(263,900805695502098460),(267,292768063860973576),(268,138548666638360),(272,210015244132399),(276,106114751782952),(277,97318524297256),(278,132503030849576),(279,9408979012556504358964),(280,122414069741461539647537158),(282,106114751766568),(283,8892375573760316604456),(284,1000352269977598010409148071965),(285,77380661380308377942892734),(287,106114751537192),(288,132504104607784),(289,132503030603816),(290,5829743150421431033881),(291,9408807857626910064692),(292,12282388532),(293,5192923329040419631967597077364776),(294,77078356057357582922604706),(295,1139543211977056457),(296,118209782268051),(297,1139528365683712054),(298,348491517981170608123919739125427946668084),(299,1148550411231813822),(300,1148524020133584948),(301,12684927028),(302,103366039732276),(305,31132238211059700178690070),(308,8892235973167118614568),(309,9445872489708203245688),(312,15237582624166085640254),(315,13209309965838314905647),(318,963836847757901897),(319,10469974044),(321,8993013784),(324,1022593786377482731589559050305),(325,3568500366793346710363913095028888925565558790),(327,435582201138410128248309853736813248069663),(329,1585329197751697485),(330,307041168527758110209454997532),(331,1585320401457242185),(332,4169401061503622676497),(333,140202699579596),(334,77075441242078467832651828),(335,436896997912944662),(336,1139534414877393096),(337,106115557072948),(338,106115556941876),(339,13909417050858997686327),(340,7647018130941633363885791709044761),(341,2080894),(342,1139511322648936488),(343,3481969),(344,2292174755704676234238833057022001),(345,139100905775156),(346,194072325898302),(349,131957033582633),(357,77077913371531360362569890),(358,1148550411634614491),(360,77380661434351572800250018),(361,572010485164728342),(362,869299743725289634),(363,869299742987010207),(364,1148524020670759074),(365,15089896044747857125382),(367,8265109729454964080692),(369,1153045214564819145),(371,860288145685758111),(373,206716307120229),(375,34894767842420658075219174058499441811031088185350),(378,626467483277409363427663970329),(379,1144019320927789214),(381,111225344855152483705151561),(385,1153061707843297487),(386,421967083977700032731452289480930111832068),(387,138546787024920),(390,4422080338314117699579800034803847),(393,34155733495824480477560849),(394,9408979020804250935458),(395,436899746758729750),(396,968327249688600601),(397,1148544363515273416),(398,14647043593583743614985),(399,9408924968811891450064),(400,544992736026787920),(401,544988886997475353),(402,1040449725516734599),(405,132506789158952),(406,11806461199907992092717),(409,112163609419908),(411,3837215523849770311697),(412,1612350795918467145),(414,1148557009039663156),(415,1585336894332993567),(417,1148557009375387855),(418,1035927981531652233),(419,140204713058509),(420,13503584176538181550126),(421,9335137989766461898914),(422,8781695141206782714022),(424,67103316034419602213765266),(428,9445881515601102069975),(429,119996218165282677155110930),(431,7121294493397645951016),(432,1035941177416278150),(433,77077913344504263832076450),(434,38085258954455229361668140),(437,128108608430120),(438,5132046386947922168615372374401169),(439,1085469776657268776),(440,99135754491495030840434713),(441,117661166936136),(443,1044947826982305928),(447,15053020595190753755202),(449,631417430340685599752828690440),(450,140754468864219),(451,8523364151434700537988),(453,9408974517204690936015),(454,1585320400450560031),(455,124830114095201073207369768),(456,139103322218702),(457,9408979020803647176866),(458,314470925933374897526839713823),(459,206716306792489),(460,8322490455),(461,111225344864159681416372293),(463,114912388489348),(464,9445818456959310553295),(465,77077507516134644034158792),(466,2555846082063747991168796903096350),(467,9408852909568250101812),(468,12101960385860158988361),(470,1148541614467334196),(471,2150098845719631791801134525636612),(473,138554572218480),(474,4685968438514355142687),(477,38385793065683884760547336),(479,13209454081026391023695),(480,9408979020803848200244),(482,5192928280801130319949738087415849),(483,77078356138415229255475362),(484,33854018585804027250196524),(489,72846562295392469364818062),(491,139101174472756),(492,1085491219885859020),(494,2398355975300804952081),(500,47832447107097),(502,77380661380303427321823394),(503,77380144857960215316136109),(504,13577884612119143186529),(505,1148522920622260345),(507,13577312602188096708653),(519,14631420108),(523,1396149423549374486),(525,1148541614467727495),(530,423386198627786759),(532,1616862092596879415),(533,11806488226453558583313),(538,991319),(541,26296830094017161244958745),(545,138547458703412),(554,14832746653),(555,1153060607525888052),(562,435803256100726314392596783185),(563,1010265461698437987236542169117),(564,9445872508949925167261),(569,127008492937417),(579,105785658223679725256687646),(580,1153061707037786271),(582,1013432525396369528),(587,4464580475937112907807),(595,1441221704109383721),(596,77380661380295180246335647),(597,1139543211977195725),(600,1139528366891671624),(609,2695441),(612,1148540514956050552),(615,1884387),(616,1966192),(620,1080932088410931287),(621,118209782145156),(625,1585329197751574557),(630,38387564236878025916399665),(632,104465886683271),(633,1080990367828877417),(636,126457259958377),(638,3800421132487614603289),(640,131949449257033),(641,7584161833),(643,138551887863880),(647,9335137989766461972532),(658,131957301805228),(659,307041169708493860410606764060),(660,139103322169540),(664,279807395833728110513388732462),(670,436899197472710678),(671,105015844151461),(676,3122248619648405979245350634697130091508588562),(678,4685968444013859799102),(680,1441187617906696221),(681,16980353230),(684,4685909895568496771103),(687,1265573624208392209),(689,572017632325894231),(690,9445881522746920943823),(691,103366039478324),(693,122113314269300151913152556),(694,77380144655278989489987729),(698,1153061707037728927),(701,933445177185382079002013343792),(702,9408979012007419551796),(703,103366375276596),(704,1139514621251829812),(705,77380661434328480908329012),(707,124807187562548),(708,7932969212397511671838),(710,9408979006508585910324),(711,1139516820879081524),(718,77078356138423475189858356),(726,1148557009375043636),(734,14647012062339038109700),(735,1148557007965921332),(742,869298640253255708),(743,122113314206249757130022941),(744,9445872513899069415476),(746,77078356138407532808126516),(748,9445872513898734166068),(750,9445872508950931677236),(763,109412279697460),(766,53171412006152339592386521244270780445),(767,122408425186410819356295234),(769,139103053660280),(770,3449113),(771,1823994134176776196),(772,1842008532686258180),(773,1126024165750956215),(774,262474118076930293647676858374),(775,188574767759422),(776,76473819180403598176731188),(778,3547447),(781,13208440776058035019846),(782,3318031),(785,2629913),(787,3514649),(788,3547417),(789,1253497),(790,3383583),(791,4685896367174139985942),(792,3547423),(793,1720444884228038718),(794,631425893485965129096285642804),(796,3252519),(799,3449129),(803,77380587498725151291490356),(804,77380587593326032367927348),(805,1783483730447679532),(806,77380587633858429014261812),(807,1819512527466643500),(808,1842030525603495980),(810,7933036810931808010375),(812,11252991316006586122306),(813,140202162643145),(814,172881056634404904272801227475779668123673),(820,21542150152),(822,13208337187765825708079),(831,3547457),(833,13422764104),(834,3318087),(835,3318111),(836,30830486416546749686530052),(840,3514697),(842,14942340130748496445506),(844,14610298737421724516418),(851,227055460081686),(852,3449175),(858,4169401061505099178006),(866,3514721),(869,3383655),(871,3481959),(874,8228216240753963761694),(886,3449209),(893,13614165527149926465544),(902,157),(913,991256),(936,3579091739246523285552),(946,8560329695528098078856),(949,86864908501020),(959,14362288214),(967,479170744036687511012086748975743252226077),(969,38387453493357689371549721),(973,69824827285535),(978,1153061709319733421),(980,572004985794191385),(997,9408663734191759048854),(1007,544992733879058492),(1026,66527433007112),(1037,109959283875945),(1039,2064505),(1043,1148550411231920335),(1085,15033376864),(1088,31433842382079911780335624),(1095,1441187618913443871),(1098,2892057),(1100,1720444882952577055),(1103,3579060201952221798408),(1105,3383639),(1106,3383607),(1109,34088551653398),(1111,21542150166),(1112,7379517371482253041727),(1119,3383679),(1130,4685981958111478136912),(1132,1157494381789249600),(1143,7933005284632488460420),(1149,9445818456959310438560),(1150,61151627840759840220177423281523654704),(1153,1153060608666992819),(1154,262470492037476332793191841836),(1169,1148522920622260386),(1173,116010759012502),(1175,140204712927420),(1179,1445725306958438462),(1187,2629929),(1189,4685981958111276752969),(1190,1441221704109391903),(1195,1153061709319880926),(1196,1400689310483095607),(1201,292766964349345814),(1203,1441221704109449264),(1204,572010484359217183),(1205,572010484359241759),(1207,10330568524684251570193),(1210,1585329197751697481),(1211,1148557009308360914),(1215,29058342920),(1216,153941761531912),(1217,1585329197751713809),(1218,1787965337157812228),(1220,1261030437330010129),(1232,1022607990111849779350733053977),(1235,56829324605287432133439569433671221335),(1237,292768063860973590),(1238,1153061709319880894),(1244,1261048030589820950),(1247,137454121574547),(1249,1860056469454905366),(1254,72845455265533977341075592),(1255,1720444884228038750),(1256,8301940165559205372040),(1258,963857191877664901),(1260,14430027926),(1263,109413689344135),(1264,176475777458198),(1265,38387564205347329960124464),(1267,824246153117728888),(1272,8560226109437932347527),(1284,1040432131183132807),(1291,1148555356684542047),(1299,9408924975956904779938),(1300,8892371098750474584199),(1306,1080973869852729385),(1309,77380661434356521609445582),(1312,1153061709319749822),(1318,905298849701363728),(1320,9445881522746316783736),(1321,1720444883154198590),(1324,17046683769),(1328,1441220604597854239),(1332,1441214007528095785),(1333,13577348635934729969705),(1335,1396149973036507155),(1339,1585336894333083677),(1348,153934379556869),(1350,89464348029139843910148101),(1352,66527433007126),(1354,153935319130137),(1356,1720444883154100286),(1357,9335137996365679403184),(1360,138551350992960),(1361,855784546460033047),(1362,1396151622303997977),(1366,9445602263833748308127),(1367,130305551278212),(1369,1396172513696210991),(1371,7674638256168252850309),(1372,1585320400517718047),(1376,122060220711062),(1377,1540300898059345942),(1378,4685896368825488072733),(1380,1585320401457192977),(1382,9335178533710866424028),(1385,436900846270357512),(1386,544997683829129289),(1389,14093884491596093440062),(1390,1148557009174143198),(1401,153937466810393),(1402,14765670533),(1405,9445818456959444811977),(1407,9408924968811890991249),(1410,9445881521099398504670),(1411,8191322758109539254407),(1415,9445881514501254660255),(1418,423386198426460182),(1419,1148544913002610895),(1423,14899929286),(1425,131957301747884),(1426,1441187618577842207),(1427,8523395679382683246727),(1430,1261048029516054545),(1432,67),(1433,139102650998985),(1434,8560226109435851899015),(1435,138003609215111),(1445,111225344864159681416273961),(1447,170434436251703),(1449,128108541313065),(1452,1585320401323089951),(1455,122060220588185),(1458,140204713017569),(1459,108203546837467422882717769),(1460,9408663734191356371094),(1461,1144046262788145329),(1463,886453928013460628651850924038),(1464,206716307120201),(1468,4685981958111478079561),(1471,572010484828676118),(1474,292768063391211537),(1477,1148557009375518910),(1478,1585335794821365789),(1481,16108069005),(1482,4685909891719199383577),(1485,633901773896658338972136079520),(1490,77380587593332631719485585),(1491,77380587498739446620586116),(1494,1396149423549374502),(1500,17046683749),(1503,131954818097257),(1504,9798992004),(1509,1835104),(1510,138553498476640),(1515,2576128491667288936085707345477676),(1517,1261055726500126728),(1518,193520556818509),(1530,139103322169477),(1544,14905541226988472623148),(1545,1860056472676524126),(1554,9408924972110761615519),(1567,9445881521099398504638),(1569,61151627840759837453125275979012874288),(1575,5608377720134768689176),(1578,1148522919883980959),(1579,1585329197751697425),(1583,77380587377136757714043042),(1597,76473450434699699634307231),(1599,170437120548886),(1601,3023169),(1602,4169428084752130891798),(1603,13208377720715449131055),(1607,1148541615004549240),(1608,981896882443313287),(1611,111225344864159682556985361),(1612,1441214007528112145),(1613,4169401061503622692881),(1615,47832917008409),(1619,153937466613785),(1621,1153061709319626942),(1629,14942322109752514502662),(1636,9445872513900076564689),(1639,391848905400377369),(1644,153936527040529),(1647,154485075001366),(1658,51682885181459),(1662,8523301086194899755143),(1664,23689633814),(1665,436896997979709465),(1668,66525352763417),(1673,1139548708260094072),(1678,122113314269304002955452476),(1679,14905446628856040898589),(1681,8302039246400342188152),(1682,572010484828921881),(1685,53),(1692,1860091655303389209),(1695,544997683829112905),(1696,1540300897656692758),(1699,69823804943402543954854023),(1701,16980336836),(1706,10604191774),(1708,900799098364567561),(1712,72845455382635813050351751),(1720,1585320400316342301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742545 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135a1fdc51b0371 0x74c1ce89050772 0xafc2f185430aee 0x11b459882b70572) (w 0x122420743b98872 0x103a1fec5eb04ae 0x108c2f481f302be 0x8d4114829c82bf)) (q (w 0x4ee172813b061e 0x325a14ec3db1571 0x6342c0440d8446 0xfcc26d826f0ace) (w 0x105612482ad0f96 0x174211bc16f046d 0x7740d944198b62 0xa9409d426d84da))) (q (q (w 0xf5c2f682548277 0x2b420742558546 0x2b61a185e501d2 0x65c02f80ed00f9) (w 0x16f407f407d86ba 0x11b409a40e98c96 0x76413b8294826b 0x9ec2f185430af2)) (q (w 0x14345348301056e 0x179c20c41d9843e 0xc041d78a9084ef 0xa8e2d786f50cfe) (w 0x142149c4470525 0x1bcc36286f50c52 0x103a028c50d0b5e 0x17ac12b85df0b6e)))) (q (q (q (w 0x2fc63f42a58922 0xa6c0138b1e86bb 0x2c1a14dc0091666 0xea434c43af81da) (w 0x3fc05f80c1086e 0x1c4598876d071a 0x1a4437a86290872 0x59c02986f30d8a)) (q (w 0x2dc42088ad508da 0x3063f287ed07ca 0x15dc1ce83390749 0x13cc598839d8a86) (w 0x2eb21d4c43907ca 0x149c14a81b109aa 0x14b417d85770f1e 0xc04140821302ea))) (q (q (w 0x10e41dc87df065a 0x16ec56a83210882 0x1bd430a867f0b62 0x1b1434886eb0d96) (w 0x16bc37882af0de6 0x1d0439d81b187ca 0x18e42de81b6852b 0x178c2a181d30c96)) (q (w 0x6de15b82b9057e 0x181c10983050c9d 0x29bc3ef8301065a 0x59c0258053036e) (w 0x16c420883e50362 0xabc37a86150cfe 0xe920dbc5af0de2 0x2e43af8d71077e))))) (q (q (q (q (w 0x172c25e83210872 0x1bac3658b310846 0xabc1f886f30d8a 0x21b427985af0de2) (w 0xda44c08ac085f7 0xbec26b8305866a 0x16c415b85e30a86 0x21b437586cb0c52)) (q (w 0x16bc37a8615154a 0x16400142fb89e6 0xcb433688050007 0x21b417d8a6f0602) (w 0x16a45988295036e 0x185433f85fb02d6 0xfc437586cb0dea 0x18ac2d786f1055e))) (q (q (w 0xee419042fb89e6 0x1b1437586cb097a 0x16bc37882af0de6 0xda41ed81f086d3) (w 0x2e43aa82390d0a 0xadc15f85e30a86 0x16c437586cb0846 0x1bc415783f11066)) (q (w 0x7c62d786f50cfe 0x1a0a1b4c57309ad 0x2a943c042fb85f6 0x2a9439943b98e82) (w 0x12f41dc83e50daa 0x172c17d846d094a 0x1b1437a861502d6 0x13cc31585af0de6)))) (q (q (q (w 0x150c0e980e885f7 0xadc15c82bf0bc6 0x129442988510b62 0x8e405c875883a7) (w 0x29bc18086070426 0x59c025805303a6 0x18a430a867f0822 0x214437882af0dea)) (q (w 0x3fa0e9c4a510a6 0x178c2a184dd04c2 0x3fe25285b1056e 0xc1407f83690601) (w 0x1bac365862903a6 0x2a943bb84a510a6 0x16bc37a867f0c2a 0x213c415873701ff))) (q (q (w 0x13cc3158b3105f6 0x74e2fd816b0b52 0x23f432b866d0449 0x29bc2c081cd063a) (w 0x178c15b82f318aa 0x16454a876f0752 0x2b544ba846d02ce 0x2420884230b96)) (q (w 0x5ac2d485b11662 0xf9440088030bf6 0x18543fe88070ff2 0x1bac36586f50c52) (w 0x1bc415786f30d8a 0x18ac0e9872f0b5e 0x16a40d841cd89e6 0x1bc415783f11662)))))) (q (q (q (q (q (w 0x1cec3a084f30b5e 0x18ac10c862b0e5a 0x1e14225876a8363 0xadc1ce85e083a7) (w 0x86623684390b96 0x121c143837d0899 0x1acc35c864b0472 0xcb418e86070426)) (q (w 0x172c53787df0602 0x14c0258ad50872 0x1bd430a867f154a 0x8640df404b8b5e) (w 0x2a942d481b70096 0x2b54236816702d6 0x10442118d3f07ca 0x1bd430a81cd1662))) (q (q (w 0xabc1f886eb0d96 0x6c427985af0de2 0x8c43368d1e8097 0x29bc3ef83010392) (w 0x2e415b85430ebe 0x185433f8a4112ae 0x1bac36586f50c52 0x12942d483b30b5e)) (q (w 0x12c43687ed0772 0x18540e68b310362 0x1bc415783f10dea 0x12e279862b0b5e) (w 0x7c41e58b4f1581 0x1b544178a3b12ae 0x1bd430a87e1154a 0x141c2e584f30b5e)))) (q (q (q (w 0x73402587330b52 0x3fc5e6404b8c56 0x20ac4278b310b52 0x13cc31587370fca) (w 0x81c550404b8096 0x2b544ba846d0882 0x1fe440381cd0012 0x16bc37986c50ffa)) (q (w 0xdd2025c4f30096 0x3844778bc100ca 0x2ec21080af08aa 0x103c19780090822) (w 0x17ec1ac85a900a7 0x12e025865b0536 0x12c00485a90829 0x16a407880a081ff))) (q (q (w 0xa3a025c04b01fe 0x114c20740ff94c2 0x6c61a383430726 0x6fe020803d086d) (w 0x2b740e4c5a902e1 0x12c1d18b1f0796 0x17a451d41cd8822 0x10401b83fa83e3)) (q (w 0xcc1fd403786c2 0x10601b8437037e 0x16a40dfc5a503c5 0xeb20e6c5cb039a) (w 0x159c12342078012 0x17da10cc24906be 0x89620d8b1f0b52 0x8e600484110096))))) (q (q (q (q (w 0x1fc4123c0c91521 0x73411c84f303e2 0x91c0af87f084c3 0x73427982610712) (w 0x7c20afc2390b52 0x7c620885e90aca 0x81c42b815f0f09 0x169411c85a903e2)) (q (w 0xfec04181a082bf 0x8fc0a180410126 0x1641d2871f0762 0x59c21c8449008a) (w 0xf942d78ad50642 0x108c42b887d0ec6 0x73427984110b96 0x48c59881f1040e))) (q (q (w 0x8e42d4815f0276 0x242fb40418012 0x1062d28040808b 0xeca02cc0090431) (w 0x16a402c81f10082 0x8e40f885070472 0x16dc26781aa8083 0x16a405d805311de)) (q (w 0x4c32d829b085e 0x10600484110082 0x36458b855315e9 0x17a416840538822) (w 0xac16d40598012 0xd2420b8bad0db6 0x5d4296857706ca 0xe3414083f70426)))) (q (q (q (w 0x1cbc3928497164a 0x185433f873707ca 0xabc37986c50dea 0x24e3a08b710de2) (w 0x1cb40498b270505 0x172c02985530e66 0x10423984d30822 0x24e2d481710b52)) (q (w 0x18540f5835d086d 0x24c37a856106ae 0x104405a872d0b5e 0x172c0df85a90082) (w 0x6dc06040938b52 0x104239897507e2 0x1bcc3628b310b52 0x24c2d786f1055e))) (q (q (w 0x1f9455287768183 0x2a943b940d98c2a 0x36430a80c10fc2 0x11cc04985af0dea) (w 0xee43f640c18082 0x185407d80c10277 0x30604985af0dea 0x2bc0a1c0bb1781)) (q (w 0x1044060815f964e 0x1dba060c5a90082 0x3043ee824702be 0x24c2d480410822) (w 0x1fc414980fe8183 0x10e40e98aa5053a 0x19fc598897515aa 0x1bcc36286f50c2a))))))) (q (q (q (q (q (q (w 0xfc4283813b0b5e 0x1bd430a80fb01b2 0x3662d786f1055e 0x11421b80e70285) (w 0x1042088b270b52 0x10423985a901b2 0x1160608aa10126 0x1d22060c5a90171)) (q (w 0xf941238785171a 0x1b14060804100b2 0x11cc28385af0de6 0x5b45e6804100b2) (w 0x11402080590126 0x11402080590766 0x1642d480a08127 0x24c2088041164e))) (q (q (w 0x9440a14045808a 0xe9a02cc19501e2 0x2efc02240938012 0x11cc2d480590126) (w 0x3408940418082 0x6c440f400d826e 0x110a020c0090082 0xf94154404581e2)) (q (w 0x10443f687e10e5a 0x24c14a8c4e8127 0x16a42e58307016a 0xabc288806f1662) (w 0x1be02083970de2 0x16a403783190081 0x23f414081d480df 0x1d0462783e5043e)))) (q (q (q (w 0x172c18385b100a6 0x1bcc36285110b52 0x1041cb86f1055e 0x28668480408127) (w 0xc1a037c06f0126 0x16a403781b10142 0x2fc131406f8012 0x14c4588431105e)) (q (w 0x87c3f0841101ba 0x14e00481b11066 0x1fe402980250e65 0x104211806f106e) (w 0xabc62140538b52 0x1bcc37881d50d8a 0x16c41cb83e5043e 0x172c1838741189e))) (q (q (w 0x2d7c21180250a22 0x94183406f8082 0x108c03781b10127 0x702037c0090082) (w 0x9ec54485510546 0xabc18080e503b2 0x1bc433f86290d96 0x75410f86f50dd6)) (q (w 0x28d4419882f0b5e 0x1ccc2d8859d05ea 0x1bc40788370ff2 0x14c12f8b5f00e2) (w 0x242d480410b96 0x14c01281e280a7 0x16a402085cb0846 0x10bc013809280a7))))) (q (q (q (q (w 0x104208842300a6 0x21ec2d280090b52 0x9c2088224804f 0x240c140278012) (w 0xd1c56a87ec8083 0x124423687e50fe2 0x9c250849b081e 0x1be56a878080a7)) (q (w 0x24e39b8ad50e81 0x28606482c11155 0x11b4050806f0eed 0x103c1a384a50922) (w 0x1be01384a10936 0x1bc0fa8ad5100d 0x118c05a80530126 0x11b42e5834703e6))) (q (q (w 0x128424d840f0922 0x14e2d4881f004e 0x14c02280090829 0x12a022c5a50b52) (w 0x12e013849100b2 0x16a405a80250125 0x9c248846d0846 0xd1c0e44053808a)) (q (w 0x128424d840f00a6 0x1142118323004e 0x14c315873680a7 0x11468480270922) (w 0x23bc0708654808b 0x2bc21080b90506 0x1ccc05d8b33065e 0x124420885a9016a)))) (q (q (q (w 0x9c250849b081e 0x1f82029c009008a 0x16a43fc804b0142 0x172c02286d500a6) (w 0x7cc283404b804e 0x128424d840f0096 0x12e02280270b52 0x103c0258347103d)) (q (w 0x9401384a10936 0x12e02985a90846 0x38447786551781 0xcbc21080af0172) (w 0x16a402580bb1666 0x126c20784910822 0x12e00480270942 0x1144158b331799))) (q (q (w 0x12c250849b081e 0x1032013c0270922 0x1322022cc991906 0x12e0048393068e) (w 0x1c746ac83e715a5 0x7bc1e44053906a 0x14e03e805280b3 0x1be43784eb10c5)) (q (w 0x3a049c49d081d 0x2d605985f1023e 0x12ac0b083a1081d 0xb3418d40c18be2) (w 0x209c2028401081e 0x35640c840d9863e 0x1fba06ec8350e3a 0x80a070c011000e)))))) (q (q (q (q (q (w 0xb5462f40e5990e 0x1b40d18ba5031a 0x24120832b0812 0xd0c301804a81cf) (w 0x3fe00482d88097 0xb5a089c0090395 0x24491411f8012 0x4ee0048580826f)) (q (w 0xdb20a1c0090b05 0x24513415f8012 0x5b600485d482cf 0x18d20b8c0090c21) (w 0x2417341758012 0x64600483148307 0xd2a0d0c0090c8d 0x241e341a38012))) (q (q (w 0x4e600481388357 0x19320d8c0090c91 0x241c941b78012 0x72e00481dc837f) (w 0x6f20e6c00907d9 0x2405341bd8012 0x74e0048208814f 0xb2a0ecc00906c5)) (q (w 0x2406141dd8012 0x78e004824c8187 0x12a20f5c00911dd 0x2412a41f18012) (w 0x80e004826c83eb 0xd2103c00906dd 0x2412540358012 0x866004835e8413)))) (q (q (q (w 0x1e0a004c0090159 0x65c6a340ad81de 0xae015860c844b 0x3cc108817b0df5) (w 0x5ee16188aa81e7 0x6ea108c0770edd 0x5620dac1b5068a 0xd040a341bb81c2)) (q (w 0xe6c085423988ee 0x1b4436586910dba 0x2254564410b87be 0x541fe4247965a) (w 0x2bea00ac5eb05e2 0x2622125c45b0be2 0x2942100c2010c46 0x8d4089424d9956))) (q (q (w 0x176c2ad860284a3 0x6fe2f285b1037e 0x1e94267860b0225 0x26b4301800b0aba) (w 0x17942d88b8b1956 0x6ac3014255868e 0x95409b81e302b6 0x15841a6415b837e)) (q (w 0x5624c80148357 0x22240dfc0e11011 0x2f605e873483c7 0x9566a58157081d) (w 0x2f02130c3f5081d 0x103a035c06b00ca 0x2cc408242638806 0x9b625183ae820b))))) (q (q (q (q (w 0x61e42481870ff5 0x2c3a128c22904a1 0x212a141c5ef05ca 0x9c3f940b7816e) (w 0x16d410342878fc6 0x2abc1cf8acd0b2a 0x17c4294845b17ea 0x81e274836704fa)) (q (w 0x9f644680271091 0xa3e41d802710b1 0x306249845b0181 0x103a149c40107b1) (w 0x8442b429598f6 0x94e12987f08547 0x1a52154c15d1015 0x35c453b85ff052e))) (q (q (w 0x21340038864852f 0x61e0c3883a800f 0xb2e43380271079 0xb464228027110d) (w 0x61a130c3ff04c1 0x128c04942d58042 0xb8c12b840e8127 0x17ac24c857505e2)) (q (w 0xb0c319801885af 0x99c537854885b3 0x185431489670302 0x16bc3ef86f50cfe) (w 0x17cc10442db8586 0xc94153875c8413 0x2e400b875f0e92 0x185403882db154a)))) (q (q (q (w 0x2cc420885af0dea 0x347c68e42a79a56 0x1d3c109829705c7 0xf9425e80b90af6) (w 0x1bd433f87ed1662 0xb9e69586f30d8a 0xa3415f8a8901d1 0x754180875704f6)) (q (w 0x204c0ae821f0172 0x16bc37a86290cfe 0x34ac01087350a1a 0x3a669582088173) (w 0xc5c3138449027d 0x2ba09fc0d115e6 0x229463f40af9a56 0x34ac00982de82bb))) (q (q (w 0x2d6406986be83ab 0x8262af896e81a7 0x1a603080691781 0x2c212ecd2b04b9) (w 0x34ac05d40b19a56 0x92669582488177 0xf5a12dcd2b04b5 0x34ac15942df9a56)) (q (w 0xbce695857c8567 0x4ea17acd2b0afd 0x34ac0a1413b9a56 0xbee69585868287) (w 0x1632182cd2b0b11 0x34ac2c743159a56 0xc6e69585ac8633 0x173218ecd2b0b7d)))))))) (q (q (q (q (q (q (q (w 0x34ac012431f9a56 0xc866958566804b 0x17620b6cd2b02d9 0x34ac2ee43239a56) (w 0xcb66958456864b 0x5d20b8cd2b02e1 0x34ac1e041759a56 0x68669581a08683)) (q (w 0x212099cd2b0265 0x34ac0d840859a56 0x6de69581b68363 0x8ba12ccd2b04b1) (w 0x34ac053422f9a56 0xc1e6958306814f 0x5a0e9cd2b03a5 0x34ac0f040179a56))) (q (q (w 0xd0e695850e83c3 0x30a19ecd2b0679 0x34ac0f940c39a56 0x7e695801e83e7) (w 0x38a0b7cd2b02dd 0x34ac0fa40e39a56 0xab669582ac83eb 0xd211bcd2b046d)) (q (w 0x34ac07840359a56 0x866695821881e3 0x9da004cd2b0011 0x13f441a42779a56) (w 0xa3c42a4345908e 0xd2e10f894c8693 0x98e04b83f904c5 0xd363ff85a71011)))) (q (q (q (w 0x1fc2054c1110151 0x4521abc78500ee 0x1dc0b543598b4a 0x5ea1aecd5500ef) (w 0xd743f787830192 0x5ec10887dc82f7 0x2f020bdcbcb0152 0x1d0a08dc0bb0236)) (q (w 0x24c08d42118222 0x207c049cb33015e 0x1c4031827e8237 0x994015826680c7) (w 0x162015c2c30302 0x18544ac87071532 0xbfc0e882850056 0x169c42e82c312ce))) (q (q (w 0x166082867c8057 0x169c42e882d0056 0x18c27c820f09a6 0x5ac012811b0e1a) (w 0x218c04981588057 0x40c00085bc80c7 0x347c001864b0462 0x18543148a6f0442)) (q (w 0xbfc142896703a2 0x88468f40018586 0x259c00086c9052e 0x1c12000c2c305fe) (w 0x1c343b08001020a 0x6031883510f2 0x414001c70d0ec1 0x18c41a80010cfa))))) (q (q (q (q (w 0x2cc401587ef10f2 0x4ac0bd80a9004a 0x2f02000cbcb069a 0x2f02015c0af0642) (w 0x606057817b8176 0x996012822181e2 0x9943a142678e46 0x600082670222)) (q (w 0x6340c9813b0055 0x924156818304ea 0x2f2c000812a831b 0xb0c0bc80188003) (w 0x1db43be84ff05d6 0x46c34140198ef2 0x6603b80250032 0x22fc03882d905cd))) (q (q (w 0x645b8850b0dd6 0x42b78723004a 0x49c1de80e48033 0x1c1c30a8631082e) (w 0x151456d83950852 0x218c43c886f00de 0x16ac1ab406f8586 0x1bc1b5876504d6)) (q (w 0x944318835149a 0x259c10d842b0e3a 0x270c33a888f0502 0x1e0c3f780c908fe) (w 0x1bc1f2896880df 0x1be3f782c30f06 0x173c1458895052d 0x1b0406681fc80e3)))) (q (q (q (w 0x173c109829700e2 0xc161805912ce 0x8440378063106a 0x17e400c87ef10f2) (w 0x459885cb0ade 0x61a68bcb0256 0x21ea00cc0250e45 0x943a1405984ce)) (q (w 0x884088805910aa 0x1ea000c12b0002 0x11e048808f008e 0x12f4180808d0205) (w 0x270c15a86750c42 0x17cc29240598586 0x18e16f83230b8e 0x2ec05781eb13b1))) (q (q (w 0xf34114820a80df 0x16d459b84ad0226 0x6ca038c0630b66 0xd4203bc23502de) (w 0x24c05784110222 0xf0c20f837480f7 0x24c038855300f6 0xf403b803903d6)) (q (w 0x1ac05d8bc100de 0x17cc188406b815e 0x47a038c2df0482 0x1ee074807102de) (w 0x92407882190055 0x1d8a047c35d011b 0x5bc0da40918e1a 0x146c066c2e1023e)))))) (q (q (q (q (q (w 0x1c2c11f807d061e 0x1d5417c8cd9023a 0x83c2d786f50c52 0x244386807b002e) (w 0xbba00bc08d063e 0x12f2048c61b077e 0x2c9c03e846d03f2 0x2efc0148091105e)) (q (w 0x138c0bd882d1066 0xabc1f881051066 0x1bc436588bf0d8a 0x2efc2d786eb0de6) (w 0x5c40f807b015e 0x23c59884110236 0x2340b580010e46 0x5e43d85a50002))) (q (q (w 0xccc1cf83ab0061 0x6400b407b800a 0x65c134401790f6 0xcac066401980ca) (w 0x97203ec24100e2 0x47c0b785391206 0x23e16f85f300e2 0x5f400bc0170efd)) (q (w 0x21bc13886be8123 0x6e4232836b0976 0x171c18583090882 0x220c15b82df0296) (w 0x684220854c819b 0x6e42c981ff0a86 0xcac036840905ee 0x17cc12085cb01ce)))) (q (q (q (w 0x1b603882b7011e 0x118c22983f90619 0x79c13140e58aa6 0xc8c2e482050b66) (w 0x1402f80e50346 0xb7c046818105ee 0x23c03885f30482 0x172c04781d302a2)) (q (w 0x13c00d405f8222 0xdfc30483270e3a 0x45c45f8375061a 0x58c22284490212) (w 0x174c12883b10786 0x2cdc12e80890c5e 0x166c2d985b51a26 0xf401c8525019a))) (q (q (w 0xd4c035806f05ee 0x20842e58b3300ca 0x11fc02f876110f2 0xb7c0c0802910aa) (w 0xb3c08887430192 0x6e3c1808d0fde 0x6c41a83e50ab1 0x220c04687ef059e)) (q (w 0x21543c1847f00be 0x2354029886e8037 0x604049883507ca 0x9b401b8436807b) (w 0x3b4298827904a2 0x4143724037964e 0x151406780370aee 0x11c423d8b2710de))))) (q (q (q (q (w 0x14041f2803d08da 0x10440c08093106a 0x1d0c43188791042 0x48c18288830222) (w 0x211c42a805f0036 0x1c343b080010122 0x21543a18025002e 0x602000c111002e)) (q (w 0x840e440178326 0xd3c5e0401b90c6 0xf60838306806f 0x6c2d5804f8002) (w 0x2e54154401b8002 0xedc32c40538846 0x12f41138bdd1a82 0x7440f782b50c1e))) (q (q (w 0x1e4c161814900b2 0x11dc43c88090146 0x14a02cc0d11662 0x400d80590b4a) (w 0x1942c581b880a7 0x4ec0d881810b8e 0x1940c040598656 0x16402fc22d0372)) (q (w 0x90c018406b8656 0x13bc5e0802301ba 0x20d405784210676 0x1c34431892b00d6) (w 0x110415681710176 0x32c4b582d307aa 0x11dc0c6878302a6 0x5c386880901f6)))) (q (q (q (w 0x16d402c40238002 0xc6195805f0226 0x18ec367802916dd 0x13bc14b86ab01ea) (w 0x20d404a80af0676 0x1afc25c84410062 0x8c05f828913ce 0x21e441080fb08ee)) (q (w 0x2ec156880910c6 0x108c00b870d0ec2 0x26a011c7ef0002 0x1c7401c80330486) (w 0x20d40578ac901ea 0x12f422083d50062 0x1afc05f82d302a6 0x9bc1c782730306))) (q (q (w 0x1c3400b802310de 0x22243f782ad0492 0x11dc21183991106 0x400d80fb00a6) (w 0x6c08a85a50037 0x2f741ad86988037 0xa3432e87508047 0x192a029c477042a)) (q (w 0x8a02cc2c7057a 0x22fc30286c514a6 0x19d433c867d021e 0x33d4562864b094e) (w 0x14c02c805308ee 0x21e4410847703ee 0x8e0e780210006 0x8440540538002))))))) (q (q (q (q (q (q (w 0x13c02980599012 0x6e1ac801b0002 0x542029c0990e85 0x11dc03e81d300da) (w 0x6407381110002 0x74c047818102a2 0x44438681cf0be6 0x22240d688708033)) (q (w 0x21bc0bf83e880bf 0x444029805f0042 0x1e0c0af871c80bf 0x25bc0e782df0042) (w 0x17c28986a70c42 0x14c23b80d10f36 0x94c3f7405f8222 0x154c20f815680d7))) (q (q (w 0xd0c556802b02a2 0xb7c2f981d303c2 0x924045870d1112 0x134400c805f00d6) (w 0x6c088842306ce 0x2e9c09440198002 0x1e0c06582d30882 0x220c00285f3011e)) (q (w 0x73c16f80210302 0x15b2002c11100a6 0x26e438e86211a72 0x17cc41a8783048e) (w 0x11dc0e782df0042 0x444029879b01a2 0x1b626c888280bf 0x11043c180cb05a5)))) (q (q (q (w 0x17cc1a181e1155a 0x1ac0e782df0042 0x64002806d00be 0x6c088842300a6) (w 0x1e4a002c3590002 0x423b80a309da 0x16402782c3000a 0x48443240198002)) (q (w 0x7a4171401b90c6 0x12e434a84410342 0xf8c33a86bf14ee 0x11dc46a8c130472) (w 0x293404d405f855a 0x7ec1f28205106a 0x1c7422083d50342 0x260c25c84bd02a6))) (q (q (w 0xe3c13786bf0306 0x21e43b0805f10de 0x1c3400b82ad1042 0x13c07d81cf0042) (w 0x142b785f908ee 0x16400d82490b96 0x4211801900d6 0x64011803c8033)) (q (w 0x218a00cc00100b2 0xd6400c40238b4a 0x1c043548ac28033 0x13e0688477139e) (w 0xe042da844100c5 0x150c5b582510ac6 0x19406f81b900ee 0x17e0cb85cb06d6))))) (q (q (q (q (w 0x21bc02f86b51069 0x15bc23b80d1009e 0x2dfa027c0210302 0x5c0c587830196) (w 0x840c0804f00d6 0x42118053039e 0x5e00c8111000a 0x40888d2500a5)) (q (w 0x1c741ea89f0809f 0xcd435f8983097a 0x134c0a38c130576 0x119202fc56f08ee) (w 0x110419f81330616 0x1a9c16987830d7e 0xb7405f80330072 0x92423b812f1412))) (q (q (w 0x17c41a40398632 0x76c01c886f16f2 0xc8401581730386 0x73c16f80210632) (w 0x6c027806b0492 0x6400280010846 0x2152002c359002e 0x16ac00280010546)) (q (w 0xb6a000c005109a 0x1d6c4168d09040e 0x217440c870d0026 0x400887ff107a) (w 0x218443181110e72 0x29c0c48390800b 0x42f880e30362 0x884684882c802f)))) (q (q (q (w 0x43f384b303aa 0x143f380170e72 0x218c4308865107a 0x14211801a800b) (w 0x2262002c8630b4a 0x4c000401788da 0xe62d380048033 0x842027c5ab0009)) (q (w 0x2bc1a8405f8072 0x3bc00f40638822 0x1184196829480df 0x2c9c0c040778be2) (w 0x226208849300fb 0x75c03f823304c5 0x4ec1d58181029e 0x2cc294800f0542))) (q (q (w 0x2d42f881610822 0x3ec17c80131112 0x444480c10002 0xe4444805f037e) (w 0x16ac01c88470002 0xe4441408b800a 0x1da045c08b011b 0x1de2f882b308d2)) (q (w 0x108c25982d5039d 0x2460278888811f 0x6c40c0818f0061 0x632018c5f1064a) (w 0x8c4052409393ce 0x33d421286750c42 0x121406582c90d4e 0x1fbc05d80930f06)))))) (q (q (q (q (q (w 0x1d840188835005a 0x20240d8870d03d2 0x22242f880e108b6 0x208443c84230002) (w 0x22c02f8039009e 0x13e09e80768063 0x12340a780791ac1 0x60412588fb0176)) (q (w 0x1c3441a8405049e 0x116c01681b1064a 0x417c80910be2 0xe43f780fb0846) (w 0x1203bc08b00be 0xe403b88090376 0x91440440778002 0x22c00280010376))) (q (q (w 0x92a03cc05f0072 0x140ac824f091a 0x24601c800100f2 0x92402d8aa307b9) (w 0x3545a9405b85da 0x273455b8a9b00e6 0x5141198083003a 0xbb402782490816)) (q (w 0x26140b48336803b 0x1542039c2bd0c96 0x1ca041c165128e 0x14240458cf5084a) (w 0x130c0234073800a 0xf84194807506e2 0x1874039848317ae 0x16c15e80831822)))) (q (q (q (w 0x1d8400e871d043a 0x116c0d8804f03d2 0x208443c808b0be2 0x30c404812301f6) (w 0x142403b800100f2 0x24441a805d000a 0x564018805f0072 0x2222002c039000a)) (q (w 0x76047805901c2 0x20a2002c0050119 0x16ec40f4031805a 0x206c153882c8073) (w 0x142b787e70032 0x2cda023c0a90b4e 0x3f403d85c70982 0x2fd42948181155e))) (q (q (w 0x259c106828108b6 0x2224215871d05fe 0x1fbc00282c30002 0xb0c0028937009f) (w 0x404145405b8fde 0x11c00c804e80bf 0x18c00b8782809f 0x1fbc07d80010112)) (q (w 0x21bc0278675117e 0x11c054801900b6 0x5c0238114802f 0x8841a5806e802f) (w 0x5c05480050002 0x2dc400986828033 0x400c86790dda 0x2fd41c34019800a))))) (q (q (q (q (w 0x21bc0008411015e 0x11c04080ac808f 0x400c88890442 0x169400bc017000a) (w 0x5e0958017022a 0x1ffc00380110fcd 0x78a003c4b310ca 0x1e00080070b4e)) (q (w 0x4542d28011802e 0x169c00d40118022 0x16941cc8010802f 0x842023c8630033) (w 0x314008404f8032 0x11a027c04f0032 0x13c00380478b56 0x1e0c3d48010800f))) (q (q (w 0x78c00380bb0126 0x4444811100a6 0x6a2027c0110032 0xaec0c084c51a46) (w 0x21bc040801f0ade 0x78c0038005009e 0x222422d811100a6 0x16e00880190002)) (q (w 0x1c74373805712fd 0x15141ea84071696 0x78c002850310de 0x64008811100a6) (w 0x2cd2037c04f0002 0x2e12039c27509e2 0x51438e8073056e 0x7c075806f00b6)))) (q (q (q (w 0x15bc43782bb0102 0x78c0888053000e 0x440c08005009e 0x10b202dc0010032) (w 0x49454681090d12 0x19e431688a30c7e 0xed41a5854b0cea 0x4424282c90196)) (q (w 0x19a2037c005043e 0xadc38e830100ae 0x1bc00f80d519fa 0x1d84014805b09a6) (w 0x9241b3870d0302 0x444029800710c6 0x640f1821f0022 0x1402785030002))) (q (q (w 0x19fc299856a8053 0x1b4c08580870d2a 0x252c5b3833b0902 0x218c41088790a8a) (w 0x87c281883513c6 0x1401481e3009e 0x16e00880010032 0x1be00880cb0775)) (q (w 0x92406a82b7042d 0x1bc00f8181000e 0x17402d886f000e 0x1410f8029106a) (w 0x78c0888053009e 0x11c00c80110002 0x218c21a82ca8003 0x9c3a340058002))))))))) (q (q (q (q (q (q (q (w 0x12c44540078e6a 0x4600080bd1106 0x1a00cc5a70009 0x127c0ba40078002) (w 0xc6c0f88553081e 0x1e0a00fc3470bca 0x12f2014c7ef0142 0x18a43648975090e)) (q (w 0xf9464383390516 0x11e00085cf0d0e 0x18543148ab300bd 0x11e0c280470da6) (w 0x12f427184450749 0x1b2c362833912ea 0x1d8402386750cfa 0xf9401481230e1a))) (q (q (w 0x220c1a4883509d6 0x2cc40258041062a 0x222443c80a9000a 0x6444588470fde) (w 0x333c3c140298002 0x11e000888b003e 0x4fa025c0190005 0x14f445785fd07c6)) (q (w 0x21e45988c850096 0x2224023806d01a2 0xa405480190fde 0x6cc115814e8097) (w 0x1944bb818f0272 0x79417981a104b6 0x24bc2f3818104ee 0x11c025885508b6)))) (q (q (q (w 0x222c05480fb05f2 0x6444480290fde 0x4fc3b040478002 0x6bc1f2846f0e1a) (w 0xa7c3c1801f00da 0x20d40168855199e 0xa421180d1008e 0x21e444587ef1112)) (q (w 0x459880a90032 0x5a002c0050b56 0xa62d280050442 0x4dc0b7820305e9) (w 0x64c139826f0066 0x222c023c2490302 0x1600080050052 0x5f2014c00114b1))) (q (q (w 0x222c42385550012 0x4002801910de 0x11f40d286c88013 0xa6c445404b853a) (w 0x13e0008019108e 0xc5c07c81190095 0x2c9414682850426 0xb0406483e5111e)) (q (w 0x1f2025c0c9115e 0xd240258783094a 0x21e459884110082 0x220c002886f0fde) (w 0x20d4004870d0ec2 0x211c0548889009e 0x45400080191116 0x7c0ac40098032))))) (q (q (q (q (w 0x12e4318ccf0f06 0x2a400c87ef1116 0x3402027c0010012 0xa344b1405381a2) (w 0x119c1ed86510562 0xafc15c8053097a 0x1124068853d193e 0x12d423a813e80b7)) (q (w 0x16e068853d00b6 0x12fa02fc0530971 0x27842fe406d80a6 0x34429e806d07c6) (w 0x258a036c05f08ea 0x138c34a82b11a3e 0x1b415f82b900a6 0x14f402d805f08ea))) (q (q (w 0x34443c870d0ec2 0x24054804f1106 0x1be00c8b310fde 0x1ce41a802d02b1) (w 0x88c29782910281 0x101c4bb871d1112 0xde42a1800b07aa 0x19406f81ab06ee)) (q (w 0x1d840c0819706aa 0x222c431836b0e1a 0x1bc42a800510de 0x400c804f1106) (w 0x2154004842300e6 0x6443187ef00de 0x402388728013 0x80c01981808017)))) (q (q (q (w 0xa41f9816f04ba 0x2c0ca827304de 0x2e0048249000a 0x80a014c0b101ad) (w 0x2bc12e8bc10066 0xa411089d50492 0x9bc09b82f102de 0x222c437819504e6)) (q (w 0x1400482490016 0x404240058002 0x2e00082aa8013 0x2c0138435016d) (w 0x3fa014c001000a 0x6041888065046e 0x17b4120832b03ea 0x13440148809106a))) (q (q (w 0x27a019c00b000a 0x95438a404f800a 0x604220841f18ae 0x9c0e781f3063a) (w 0x1bcc36285ab0016 0xb2c41484ff0b5e 0x13c00580270066 0x542027c4350002)) (q (w 0x107c655825505ca 0xc7452881811736 0x1c3416f85b103e6 0x3ec00588d91112) (w 0x400288090422 0x13c43188350b56 0xce25980330ade 0x220c0be816d00e1)))))) (q (q (q (q (q (w 0x2c00280291012 0xb7c2b28a508053 0x104440488d91112 0x218c00585ab0002) (w 0x19c112404f800a 0xd407b81510a36 0x8d40b782e505f6 0x52c5cd8cab038a)) (q (w 0x16c40f98a510302 0x2c46c888905be 0x3ec05788090e1a 0x16ac00080050422) (w 0x15bc00c8863009e 0x12cc01983670052 0x61a019c87b0053 0x1401985a5003a))) (q (q (w 0x7600580270052 0xa442a85ab03c5 0x1600e8863000a 0x1200ec2590301) (w 0x42002c00b008e 0x2f2008c423004e 0x2c1838011007a 0x1e00387428023)) (q (w 0x1a008c3590021 0x10d401240078222 0xa643d80050022 0x12c019c0250009) (w 0x34a01ac0110016 0x1104437878302fe 0x222418e8191003e 0x2c08a80051012)))) (q (q (q (w 0x1fbc0088033006a 0xa442a80291106 0x220c0ad8888803f 0x7c014800b022a) (w 0x7600e8808803f 0x10d4014c0130255 0x2bc05d80368067 0x95c2ad813107a6)) (q (w 0x79424c80db038e 0x28a44d040358bd6 0x60465380610c42 0xd43c1814f0582) (w 0x1c3401480330fde 0x4407d85eb03ca 0x1417c801f0016 0x337c4c4402989a2))) (q (q (w 0x534437871d02fe 0x1fbc40480d103ba 0x2dc2f581e5086a 0x2c008802909a2) (w 0x4002801f0026 0xce1a0881e8053 0xd6005801f0052 0xcbc20f8c8f01b5)) (q (w 0xdc4ef89d0806f 0x53c01a818100c2 0x17ac0f2870d05ae 0xa4124801101f6) (w 0x134417c801f0016 0x76019801c8023 0x2c014801109a2 0x9c1b94011803e))))) (q (q (q (q (w 0x46008800b106a 0x1782014cd090009 0xa9201ac55502ba 0x3c0318459025a) (w 0x17ac02a849101b2 0x11e07d8847006f 0x12e002843b0f05 0x40c587815d0c41)) (q (w 0x3442f5886f0aaa 0x1402e84fd0096 0x4400c80470fde 0x11e00f800b0152) (w 0x2a025c20d07dd 0xce00f80470066 0x71c11e83030789 0x3bc06c800f029e))) (q (q (w 0x142f5870d03b2 0xec006819e801f 0x54178857516d2 0x1e0c57f81c3038a) (w 0x2fc06581c7039a 0xcec0d3838b0706 0x1741b3886f16a6 0x141a082490bd6)) (q (w 0x220402581bc801b 0x16644d381770332 0x30fc207846d0b2e 0x9242f582570bc2) (w 0x5600282cd0aaa 0xfbc207819d0301 0x1d8414882fd041a 0x17ac58285970e1a)))) (q (q (q (w 0xb342aa83411112 0x14fc0e582f48077 0x4dc01d8c8f07de 0x19f400a82b705d2) (w 0x2f6c31086271146 0x155461287830196 0x14240078847001a 0x3ec1b3803310c6)) (q (w 0xbe400880a900ba 0x11c00f800b0bd6 0xd14437400d800a 0x3e00283670fde) (w 0x2f6c64780350c41 0x1e0c2c880ff0a76 0x59c14980d10476 0xb343f788090506))) (q (q (w 0x2dc21a800f0aaa 0x17ac02e80fb006e 0x440058001000a 0x3e00680a9003e) (w 0x34007801d0015 0x10d4168400d803e 0x36000800d1106 0x3ec01380b9103d)) (q (w 0x1bc41578a6b05f2 0x3e002850d0b5e 0x1f941298051050d 0x1bc41578a6b001e) (w 0x2cc4013850d0b5e 0x17f2007c001000a 0x150c27185791906 0xae42f180530a62))))))) (q (q (q (q (q (w 0x87c03682b7057e 0x11b4068853d10c6 0x9443c805f08ea 0x1c343b0805b000a) (w 0x2cc443c88890b62 0x452008c005004a 0x3c008800d001e 0x3e054800d0016)) (q (w 0x6a2008c5030009 0x16c41798cc91646 0x179c22d8b650302 0x14012828e802b) (w 0x7605484350002 0x20ac41d829b10ad 0x222200fc005004a 0x3c0354033803a))) (q (q (w 0x2c00f84230022 0x7442a800d0152 0xcbc6488bc0801f 0x9841bc837b0662) (w 0x8bc4df841300d2 0x142d884cf0576 0x32c10f89aa806b 0xbc44f4037800a)) (q (w 0x1406580831102 0x347c1ed8cba805f 0x1244b18d03162a 0x134c01b82c5005e) (w 0x32c189871d006a 0x87c008856f08f2 0x1d84431887910aa 0x326a017c0050e1a)))) (q (q (q (w 0xde0088045142e 0x80414c80bf0269 0x3cc01b81c104f6 0x55402b83eb0106) (w 0x15bc26980350e3a 0x97c07d82f90022 0x1d84431887910aa 0x1e0c17885b10e1a)) (q (w 0x602008c001000a 0xbc4008886f01aa 0x3c124802f0f06 0x2c00f801d0066) (w 0x7441a80a9001a 0x2c00e81148017 0x3e00980168017 0x1fc1aa80690085))) (q (q (w 0xaec0a780f70336 0x2bc0f28139036e 0x9dc0c085b1002a 0x22242f3897708b6) (w 0x400280131116 0x3ec17c856f001e 0x10401080308023 0x20e441b87e1106a)) (q (w 0x2a008c0010022 0x50c497400f801e 0x222c44480138bce 0x440078001002b) (w 0x3e00680a90016 0x20dc41a80410961 0x4005800f1072 0xb2c431400b86b2))))) (q (q (q (q (w 0xf4003400f8002 0x460128348800f 0x3200bc0050002 0x14005805d009a) (w 0x215c0868854803f 0x5c211801b003e 0x1aa003c359000e 0x104004401f805a)) (q (w 0x3a010c307003e 0x3a012c0011772 0x8c010400f8b56 0x842d5800b000e) (w 0x9f2010c0070016 0x40138253005a 0x222402088468047 0x8e0128023004f))) (q (q (w 0x8c211801f039d 0xa011c00f003f 0x16943f780d1018e 0x34010801f0046) (w 0xe00280070016 0x241ac8013060d 0x222a004c003000e 0x4e00080051a12)) (q (w 0x3c0098029004d 0x3e00480070016 0x108c00d85a70029 0x3c2d280138002) (w 0x7b200ac0070006 0x5438687610522 0xc004800f0026 0x14003800b001a)))) (q (q (q (w 0x2a41cc80168007 0xf3c1e8803e800f 0x9840348097013a 0x110405782090e3a) (w 0x29440a58b9303be 0xb7c19e831d0b62 0x20d446c8889070a 0x1ac003888b10aa)) (q (w 0x15bc00b842300b2 0x140548003001a 0x4405440078002 0xaa004c0050002) (w 0x73c16f82ab04b2 0x1c124800900b2 0xe4003c0010006 0x932003c007022a))) (q (q (w 0x202446c888905be 0xb942d580011116 0x218c1f280ab0f06 0x74404888b10aa) (w 0x1c0548003002e 0x60008005001a 0x4001811503c5 0x32)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h58 h59 h64 h74 h92 h106 h108 h114 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742545 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4072,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1167 85),Z2051,Z3319⟩,⟨⟨Z333,Z4161,Z333,Z333⟩,Z1500,Z2394,Z3620⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2659,Z3883⟩,⟨Z946,(R u101 Z1889 101),Z2889,Z3977⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4097 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1201,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3432⟩,⟨(R u74 (R u65 Z434 65) 74),Z1536,Z2425,Z3680⟩,⟨(R u74 Z710 74),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3917⟩,⟨Z988,(R u101 Z1933 101),(R u121 Z2944 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4127,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1226,Z2329,Z3512⟩,⟨Z513,Z1559,Z2471,Z3760⟩,⟨Z810,Z1782,(R Z2804 u114 114),Z3936⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1983,(R Z3205 u122 122),Z4027⟩⟩,⟨⟨⟨Z174,(R Z4144 u114 114),Z174,Z174⟩,Z1358,Z2371,Z3577⟩,⟨Z547,Z1587,(R Z2642 u123 123),Z3829⟩,⟨(R u85 (R u65 Z875 65) 85),Z1814,Z2849,(R Z3958 u124 124)⟩,⟨(R u85 Z1108 85),Z2024,(R Z3262 u123 123),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4076 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1171 85),Z2056,Z3327⟩,⟨⟨Z346,(R Z4165 u124 124),Z346,Z346⟩,Z1511,Z2409,Z3651⟩,⟨Z619,Z1641,Z2663,Z3895⟩,⟨Z959,(R u101 Z1895 101),Z2898,Z3982⟩⟩,⟨⟨⟨Z88,Z4104,Z88,Z88⟩,Z1213,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3439⟩,⟨(R u106 (R u74 Z489 74) 106),Z1540,Z2430,Z3719⟩,⟨Z751,Z1724,(R u101 (R u85 Z2745 85) 101),Z3922⟩,⟨Z999,(R u101 Z1937 101),(R u58 (R u57 Z2950 57) 58),(R Z4011 u124 124)⟩⟩,⟨⟨⟨Z149,Z4131,Z149,Z149⟩,(R u121 Z1265 121),Z2344,Z3519⟩,⟨Z518,Z1563,Z2485,Z3764⟩,⟨Z819,Z1791,Z2813,Z3940⟩,⟨(R u85 Z1069 85),(R u101 Z1995 101),(R Z3210 u122 122),Z4033⟩⟩,⟨⟨⟨Z180,Z4148,Z180,Z180⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2375,Z3602⟩,⟨Z554,Z1592,Z2647,Z3854⟩,⟨Z899,Z1825,Z2855,Z3963⟩,⟨Z1129,Z2030,Z3294,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4080,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1189,(R u121 (R u106 Z2093 106) 121),Z3335⟩,⟨(R Z379 u16 16),Z1516,Z2414,Z3658⟩,⟨(R Z665 u69 69),(R Z1654 u92 92),Z2667,Z3903⟩,⟨Z969,Z1905,Z2909,Z3988⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4108,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1217,(R (R Z2219 u108 108) u123 123),Z3467⟩,⟨(R u74 Z499 74),Z1544,Z2434,Z3742⟩,⟨Z758,(R u106 Z1753 106),Z2765,Z3927⟩,⟨(R Z1015 u28 28),Z1958,(R u121 Z3132 121),Z4018⟩⟩,⟨⟨⟨Z155,Z4135,Z155,Z155⟩,(R u121 Z1277 121),Z2358,Z3525⟩,⟨Z522,Z1574,Z2560,Z3791⟩,⟨Z825,Z1799,Z2829,Z3946⟩,⟨(R u21 Z1078 21),(R u101 Z2000 101),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4042 u114 114)⟩⟩,⟨⟨⟨Z189,Z4152,Z189,Z189⟩,(R (R Z1390 u92 92) u123 123),Z2385,Z3612⟩,⟨Z558,Z1598,Z2651,Z3862⟩,⟨Z923,(R Z1844 u44 44),Z2865,Z3968⟩,⟨(R u21 Z1140 21),Z2042,Z3304,Z4063⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4087 u114 114),Z35,Z35⟩,Z1196,(R u121 Z2106 121),Z3378⟩,⟨Z403,Z1529,Z2418,Z3665⟩,⟨Z681,(R Z1658 u92 92),Z2692,Z3911⟩,⟨Z980,(R u37 Z1910 37),(R u121 Z2940 121),Z3998⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4113,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1222,(R u37 Z2278 37),Z3501⟩,⟨(R u106 (R u74 Z504 74) 106),Z1554,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3753⟩,⟨Z805,Z1771,Z2794,(R Z3932 u114 114)⟩,⟨(R Z1040 u92 92),(R u37 Z1969 37),(R u121 Z3144 121),Z4022⟩⟩,⟨⟨⟨Z159,Z4140,Z159,Z159⟩,(R u74 Z1320 74),(R u106 Z2366 106),Z3551⟩,⟨Z542,Z1583,(R (R Z2616 u49 49) u59 59),Z3823⟩,⟨(R u21 (R u1 Z842 1) 21),Z1809,Z2839,Z3952⟩,⟨(R u21 Z1085 21),Z2017,Z3257,Z4048⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4156 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1447,Z2389,Z3616⟩,⟨Z563,Z1606,Z2655,Z3868⟩,⟨Z941,(R Z1869 u108 108),(R Z2881 u64 64),(R Z3973 u114 114)⟩,⟨(R u85 Z1156 85),Z2047,(R Z3315 u124 124),Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4073,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1168 85),Z2053,Z3321⟩,⟨⟨Z334,(R Z4162 u124 124),Z334,Z334⟩,Z1501,Z2399,Z3632⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2660,Z3884⟩,⟨Z954,(R u101 Z1890 101),Z2894,(R Z3978 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4098 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1202,Z2170,Z3434⟩,⟨(R u74 (R u65 Z437 65) 74),Z1537,Z2426,Z3689⟩,⟨Z724,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3918⟩,⟨Z989,(R u101 Z1934 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4007⟩⟩,⟨⟨⟨Z139,Z4128,Z139,Z139⟩,Z1227,Z2332,Z3514⟩,⟨Z515,Z1560,(R Z2482 u108 108),Z3761⟩,⟨Z811,Z1785,Z2806,(R Z3937 u124 124)⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),(R Z3206 u122 122),Z4028⟩⟩,⟨⟨⟨Z176,(R (R Z4145 u114 114) u124 124),Z176,Z176⟩,(R (R Z1362 u25 25) u28 28),(R u106 Z2372 106),Z3578⟩,⟨Z548,Z1588,(R Z2644 u123 123),Z3830⟩,⟨Z883,Z1815,Z2850,Z3959⟩,⟨(R u85 Z1109 85),Z2025,(R Z3263 u123 123),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4077,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1180,Z2057,Z3328⟩,⟨⟨(R Z349 u69 69),(R Z4166 u124 124),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1512,Z2411,Z3652⟩,⟨Z625,Z1642,Z2664,Z3896⟩,⟨Z962,(R u101 Z1896 101),Z2900,Z3984⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4105,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1214,(R (R Z2195 u44 44) u59 59),Z3458⟩,⟨(R u74 Z491 74),Z1541,Z2431,Z3721⟩,⟨Z755,Z1728,(R u101 (R u85 Z2746 85) 101),Z3923⟩,⟨(R Z1011 u28 28),(R u101 Z1938 101),(R u58 (R u57 Z2951 57) 58),(R Z4012 u124 124)⟩⟩,⟨⟨⟨Z150,Z4132,Z150,Z150⟩,(R u121 Z1268 121),Z2345,Z3521⟩,⟨Z519,Z1566,(R Z2486 u108 108),Z3784⟩,⟨Z822,Z1796,Z2814,Z3942⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1996 101),Z3211,Z4037⟩⟩,⟨⟨⟨Z183,Z4149,Z183,Z183⟩,(R (R Z1366 u28 28) u59 59),Z2379,Z3604⟩,⟨Z555,Z1595,Z2648,Z3858⟩,⟨Z906,(R Z1839 u44 44),Z2856,Z3964⟩,⟨(R u21 Z1130 21),Z2031,Z3298,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4083,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1191,(R u121 (R u106 Z2096 106) 121),Z3337⟩,⟨Z400,Z1522,Z2415,Z3660⟩,⟨(R Z669 u69 69),(R Z1655 u92 92),Z2679,Z3906⟩,⟨Z970,(R u37 Z1906 37),Z2910,Z3992⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4110,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1218,(R (R Z2220 u108 108) u123 123),Z3488⟩,⟨(R u106 (R u74 Z500 74) 106),Z1545,Z2435,Z3745⟩,⟨Z768,(R Z1761 u114 114),Z2766,Z3928⟩,⟨(R Z1036 u92 92),(R u37 Z1959 37),(R u121 Z3137 121),Z4019⟩⟩,⟨⟨⟨Z156,Z4137,Z156,Z156⟩,(R u121 Z1280 121),(R u106 Z2361 106),Z3545⟩,⟨Z531,Z1579,Z2594,Z3792⟩,⟨Z826,Z1800,Z2832,Z3948⟩,⟨(R u21 Z1080 21),Z2009,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4043⟩⟩,⟨⟨⟨Z191,Z4153,Z191,Z191⟩,(R (R Z1391 u92 92) u123 123),Z2386,Z3613⟩,⟨Z559,Z1599,Z2652,Z3863⟩,⟨(R Z932 u114 114),(R Z1865 u108 108),Z2869,Z3969⟩,⟨(R u21 Z1142 21),Z2043,Z3305,Z4064⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),(R Z4088 u114 114),(R Z61 u10 10),(R Z61 u10 10)⟩,Z1197,(R u106 (R u74 Z2150 74) 106),Z3380⟩,⟨Z404,Z1530,Z2420,Z3666⟩,⟨(R (R Z692 u10 10) u16 16),(R u37 (R u1 Z1666 1) 37),(R (R Z2694 u114 114) u124 124),Z3914⟩,⟨Z981,(R u37 Z1911 37),(R u121 Z2941 121),Z4000⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4124,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1223,(R (R Z2299 u41 41) u61 61),Z3505⟩,⟨(R u106 (R u74 Z505 74) 106),Z1556,(R (R Z2459 u16 16) u64 64),Z3755⟩,⟨Z806,Z1773,Z2795,Z3933⟩,⟨(R Z1041 u92 92),(R u37 Z1970 37),Z3158,Z4024⟩⟩,⟨⟨⟨Z160,(R Z4141 u114 114),Z160,Z160⟩,(R u74 Z1331 74),(R u106 Z2367 106),Z3564⟩,⟨Z544,Z1584,(R (R Z2618 u49 49) u59 59),Z3825⟩,⟨(R u85 (R u65 Z862 65) 85),Z1810,Z2840,(R Z3953 u114 114)⟩,⟨(R u85 Z1103 85),Z2019,(R Z3258 u123 123),Z4049⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z4157 u124 124),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1449 21),Z2390,Z3617⟩,⟨Z565,Z1608,Z2656,Z3875⟩,⟨Z943,(R Z1870 u108 108),(R Z2883 u64 64),Z3974⟩,⟨(R u85 Z1157 85),Z2048,(R Z3316 u124 124),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4074,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1169 85),Z2054,Z3322⟩,⟨⟨Z336,Z4163,Z336,Z336⟩,Z1503,Z2401,Z3645⟩,⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),Z1634,Z2661,Z3885⟩,⟨Z956,(R u101 Z1891 101),Z2896,Z3979⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4100,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1203,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3436⟩,⟨(R u65 Z443 65),Z1538,Z2427,Z3690⟩,⟨(R Z747 u16 16),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),Z3919⟩,⟨Z995,(R u101 Z1935 101),(R u58 (R u57 Z2947 57) 58),Z4008⟩⟩,⟨⟨⟨Z141,Z4129,Z141,Z141⟩,Z1228,Z2333,Z3515⟩,⟨Z516,Z1561,(R Z2483 u108 108),Z3762⟩,⟨Z812,Z1787,Z2811,Z3938⟩,⟨(R u85 Z1062 85),(R u101 Z1987 101),(R Z3207 u122 122),Z4030⟩⟩,⟨⟨⟨Z177,(R Z4146 u114 114),Z177,Z177⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u106 Z2373 106),Z3579⟩,⟨Z550,Z1589,(R Z2645 u123 123),Z3831⟩,⟨Z896,Z1817,Z2851,Z3960⟩,⟨(R u85 Z1111 85),Z2028,Z3292,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4078,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,Z2058,Z3329⟩,⟨⟨Z372,Z4167,Z372,Z372⟩,Z1514,Z2412,Z3654⟩,⟨Z647,Z1647,Z2665,Z3900⟩,⟨Z967,(R u101 Z1898 101),Z2906,Z3986⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4106 u114 114),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1215,(R (R Z2196 u41 41) u59 59),Z3460⟩,⟨(R u106 (R u74 Z492 74) 106),Z1542,Z2432,Z3722⟩,⟨Z756,(R Z1737 u42 42),Z2753,Z3924⟩,⟨(R Z1013 u28 28),(R u101 Z1939 101),(R u58 (R u57 Z2955 57) 58),Z4014⟩⟩,⟨⟨⟨Z151,(R Z4133 u114 114),Z151,Z151⟩,(R u121 Z1271 121),(R Z2354 u42 42),Z3522⟩,⟨Z520,Z1571,(R Z2487 u108 108),Z3787⟩,⟨Z823,Z1797,Z2815,Z3943⟩,⟨Z1076,(R u101 Z1998 101),Z3231,Z4040⟩⟩,⟨⟨⟨Z186,Z4150,Z186,Z186⟩,Z1384,Z2382,Z3608⟩,⟨Z556,Z1596,Z2649,Z3860⟩,⟨Z908,(R Z1842 u44 44),Z2858,Z3965⟩,⟨(R u21 Z1131 21),Z2033,Z3299,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1193,(R u121 (R u106 Z2100 106) 121),Z3339⟩,⟨Z401,Z1525,Z2416,Z3661⟩,⟨Z671,Z1656,Z2680,Z3908⟩,⟨Z971,(R u37 Z1907 37),Z2911,Z3994⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4111 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1219,(R (R Z2221 u108 108) u123 123),Z3495⟩,⟨(R u106 (R u74 Z501 74) 106),Z1546,Z2437,Z3746⟩,⟨Z775,Z1765,Z2778,Z3930⟩,⟨(R Z1037 u92 92),(R u37 Z1960 37),(R u121 Z3138 121),Z4020⟩⟩,⟨⟨⟨Z157,(R Z4138 u124 124),Z157,Z157⟩,Z1288,(R u106 Z2362 106),Z3546⟩,⟨Z532,Z1580,Z2613,Z3816⟩,⟨Z829,Z1801,Z2837,Z3949⟩,⟨(R u21 Z1081 21),Z2011,(R (R Z3236 u59 59) u64 64),Z4046⟩⟩,⟨⟨⟨Z262,Z4154,Z262,Z262⟩,(R (R Z1392 u92 92) u123 123),Z2387,Z3614⟩,⟨Z560,Z1603,Z2653,Z3864⟩,⟨(R Z934 u114 114),(R Z1866 u108 108),Z2878,Z3971⟩,⟨(R u21 Z1143 21),Z2044,Z3306,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4090,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1199,(R u106 (R u74 Z2152 74) 106),Z3388⟩,⟨Z405,Z1532,Z2421,Z3668⟩,⟨(R (R Z693 u10 10) u16 16),(R u37 (R u1 Z1672 1) 37),(R (R Z2695 u114 114) u124 124),(R Z3915 u124 124)⟩,⟨Z982,(R u37 Z1913 37),(R u121 Z2942 121),(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4125 u114 114),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1224,(R u101 Z2304 101),Z3506⟩,⟨(R u74 Z506 74),Z1557,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3756⟩,⟨Z807,Z1774,Z2799,Z3934⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),Z3187,Z4025⟩⟩,⟨⟨⟨Z161,(R Z4142 u114 114),Z161,Z161⟩,(R (R Z1336 u92 92) u122 122),Z2369,Z3572⟩,⟨Z545,Z1585,(R Z2619 u59 59),Z3826⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,Z2841,Z3954⟩,⟨(R u85 Z1104 85),Z2022,(R Z3259 u123 123),Z4050⟩⟩,⟨⟨⟨Z331,Z4158,Z331,Z331⟩,(R u85 Z1475 85),Z2391,Z3618⟩,⟨(R (R (R Z587 u10 10) u16 16) u44 44),(R (R Z1627 u16 16) u28 28),Z2657,Z3880⟩,⟨Z944,(R u37 Z1873 37),(R Z2884 u64 64),Z3975⟩,⟨(R u85 Z1159 85),Z2049,Z3317,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4075,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1170 85),Z2055,Z3325⟩,⟨⟨Z343,Z4164,Z343,Z343⟩,Z1504,Z2408,Z3649⟩,⟨(R (R Z616 u92 92) u108 108),Z1635,Z2662,Z3886⟩,⟨Z957,(R u101 Z1894 101),Z2897,Z3980⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4102,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1205,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3437⟩,⟨(R u74 Z488 74),Z1539,Z2428,Z3716⟩,⟨(R Z749 u16 16),Z1712,(R u101 (R u85 Z2742 85) 101),Z3921⟩,⟨Z996,(R u101 Z1936 101),(R u58 (R u57 Z2948 57) 58),Z4010⟩⟩,⟨⟨⟨Z146,(R Z4130 u124 124),Z146,Z146⟩,Z1232,Z2343,Z3517⟩,⟨Z517,Z1562,(R Z2484 u108 108),Z3763⟩,⟨Z813,Z1788,Z2812,Z3939⟩,⟨(R u85 Z1066 85),(R u101 Z1988 101),(R Z3209 u122 122),(R Z4031 u124 124)⟩⟩,⟨⟨⟨Z179,(R Z4147 u114 114),Z179,Z179⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u106 Z2374 106),Z3598⟩,⟨Z551,Z1591,(R Z2646 u123 123),Z3832⟩,⟨Z898,Z1818,Z2852,Z3962⟩,⟨(R u85 Z1112 85),Z2029,Z3293,(R Z4057 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4079,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1187,Z2060,Z3333⟩,⟨(R Z377 u16 16),Z1515,Z2413,Z3656⟩,⟨Z648,(R Z1653 u92 92),Z2666,Z3902⟩,⟨Z968,(R u101 (R Z1904 u69 69) 101),Z2907,Z3987⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4107,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1216,(R (R Z2217 u108 108) u123 123),Z3465⟩,⟨(R u106 (R u74 Z495 74) 106),Z1543,Z2433,Z3733⟩,⟨Z757,(R u106 Z1749 106),Z2764,Z3925⟩,⟨(R Z1014 u28 28),(R u101 Z1941 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4016⟩⟩,⟨⟨⟨Z152,Z4134,Z152,Z152⟩,(R u121 Z1274 121),(R u106 Z2356 106),Z3524⟩,⟨Z521,Z1572,(R Z2537 u114 114),Z3789⟩,⟨Z824,Z1798,Z2824,Z3945⟩,⟨(R u21 Z1077 21),(R u101 Z1999 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4041⟩⟩,⟨⟨⟨Z187,(R Z4151 u124 124),Z187,Z187⟩,(R (R Z1389 u92 92) u123 123),Z2383,Z3610⟩,⟨Z557,Z1597,Z2650,Z3861⟩,⟨Z920,(R Z1843 u44 44),Z2859,Z3966⟩,⟨(R u21 Z1133 21),Z2034,Z3300,(R Z4062 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4086,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1195,(R u121 Z2102 121),Z3341⟩,⟨Z402,Z1527,Z2417,Z3663⟩,⟨Z680,(R Z1657 u92 92),Z2683,(R Z3910 u114 114)⟩,⟨Z972,(R u37 Z1908 37),(R u121 Z2939 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4112,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1221,(R Z2222 u123 123),Z3500⟩,⟨(R u106 (R u74 Z503 74) 106),Z1553,(R (R Z2457 u16 16) u44 44),Z3752⟩,⟨Z776,Z1770,Z2793,Z3931⟩,⟨(R Z1039 u92 92),(R u37 Z1961 37),(R u121 Z3143 121),Z4021⟩⟩,⟨⟨⟨Z158,Z4139,Z158,Z158⟩,(R (R (R Z1309 u10 10) u25 25) u28 28),Z2365,Z3547⟩,⟨Z541,Z1582,(R (R Z2615 u49 49) u59 59),Z3821⟩,⟨(R u21 (R u1 Z836 1) 21),Z1808,Z2838,Z3951⟩,⟨(R u21 Z1083 21),Z2016,Z3247,(R Z4047 u124 124)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4155,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1393 u123 123),Z2388,Z3615⟩,⟨Z561,Z1605,Z2654,Z3866⟩,⟨Z936,(R Z1868 u108 108),(R Z2880 u64 64),Z3972⟩,⟨(R u21 Z1144 21),Z2045,Z3310,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4096,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1200,(R u106 (R u74 Z2161 74) 106),Z3399⟩,⟨(R u1 Z417 1),Z1533,Z2424,Z3670⟩,⟨(R u74 Z709 74),(R u101 (R u65 Z1692 65) 101),(R (R Z2697 u114 114) u124 124),Z3916⟩,⟨Z985,(R u101 Z1932 101),(R u121 Z2943 121),(R Z4002 u114 114)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4126,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1225,Z2325,Z3510⟩,⟨Z512,Z1558,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3758⟩,⟨Z809,Z1775,(R Z2802 u114 114),Z3935⟩,⟨(R u21 Z1046 21),(R u37 Z1972 37),Z3193,(R Z4026 u114 114)⟩⟩,⟨⟨⟨Z173,(R Z4143 u114 114),Z173,Z173⟩,Z1341,Z2370,Z3575⟩,⟨Z546,Z1586,Z2632,Z3828⟩,⟨(R u85 (R u65 Z873 65) 85),Z1813,Z2842,Z3957⟩,⟨(R u85 Z1106 85),Z2023,(R Z3260 u123 123),Z4052⟩⟩,⟨⟨⟨Z332,Z4160,Z332,Z332⟩,Z1496,Z2392,Z3619⟩,⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2658,Z3881⟩,⟨Z945,(R u37 (R Z1888 u5 5) 37),(R Z2885 u64 64),Z3976⟩,⟨(R u85 Z1166 85),Z2050,Z3318,(R Z4071 u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
