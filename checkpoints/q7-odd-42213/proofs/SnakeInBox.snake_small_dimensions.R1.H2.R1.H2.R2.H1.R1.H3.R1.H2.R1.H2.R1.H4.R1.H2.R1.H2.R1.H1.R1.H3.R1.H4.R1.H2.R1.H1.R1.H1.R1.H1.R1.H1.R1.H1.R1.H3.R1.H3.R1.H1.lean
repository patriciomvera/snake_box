import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2693899 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156577386536) (lf 57349) (lf 57349)) (lf 12684992653) (lf 1728595) (lf 2007267)) (node (lf 918828891648401540) (lf 33538661834789) (lf 14967087323) (lf 9335178535360133824700)) (node (lf 10330320810210796666888) (lf 105565935583406) (lf 141302345474257) (lf 3227955)) (node (lf 55528894275589) (lf 647245) (lf 68727060930637) (lf 3391845))) (node (node (node (lf 13221601413) (lf 1966192) (lf 13221601413) (lf 13221601413)) (lf 11745419407) (lf 1531274456545771540) (lf 2007253)) (node (lf 10134659219) (lf 106115288703145) (lf 12839492374438441861204) (lf 3195139)) (node (lf 1794203) (lf 9445602264933327044768) (lf 1603336999258325028) (lf 3506497)) (node (lf 1324114368224616454) (lf 14832771277) (lf 1080994217999302828) (lf 3342703))) (node (node (node (lf 13355835527) (lf 125359358771296) (lf 13355835527) (lf 13355835527)) (lf 62126769446957) (lf 1540282755446259734) (lf 1153056760913527000)) (node (lf 10182836929063844724740) (lf 16845856923) (lf 139103053717709) (lf 3326221)) (node (lf 999903581619568782) (lf 1026937276964839556) (lf 13208364209366475784230) (lf 3342667)) (node (lf 101716168335525) (lf 7449862223) (lf 131957436235982) (lf 3219847))) (node (node (lf 10268778631) (lf 106114751766673) (lf 14564384921) (lf 2072701)) (node (lf 117110136283269) (lf 12953559221) (lf 15101321431) (lf 3326247)) (node (lf 15101075617) (lf 14027382981) (lf 15638257833) (lf 3359067)) (node (lf 1532079) (lf 12396644407632502292496) (lf 141303419347121) (lf 105562780467216)))) (node (node (node (node (lf 1204357) (lf 116560312827956) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 6107619411) (lf 2023651)) (node (lf 11745222791) (lf 1387141674136125460) (lf 14967070875) (lf 210014908956734)) (node (lf 1261025489527668744) (lf 35738356162593) (lf 9445746397715736690848) (lf 3391797)) (node (lf 125906229469349) (lf 1695949) (lf 13429734148748914294828) (lf 3539301))) (node (node (node (lf 7231862348606289805445) (lf 123158187999296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452239) (lf 117112149942421) (lf 16980549813)) (node (lf 10403111059) (lf 12416622761) (lf 123709890978005) (lf 3293443)) (node (lf 990879889287708812) (lf 55531042021381) (lf 9003074085041039229124) (lf 3227973)) (node (lf 127004935774343) (lf 13758931085) (lf 7584211047) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 126459138850916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446929) (lf 8191327264458147414166) (lf 1153056760108089528)) (node (lf 12147925139) (lf 68723570860085) (lf 9298167940976811344076) (lf 3277079)) (node (lf 53328528744465) (lf 56630687883271) (lf 9076870068535266394310) (lf 3375445)) (node (lf 101716168319113) (lf 14027448463) (lf 62129856946257) (lf 3441021))) (node (node (lf 92919001325701) (lf 132504104607913) (lf 14564368537) (lf 1711436586065559612)) (node (lf 1252013892092182534) (lf 16980123837) (lf 1008928926708973774) (lf 3457321)) (node (lf 12953329809) (lf 15638077639) (lf 132506789388457) (lf 3277149)) (node (lf 4094042157) (lf 14027448465) (lf 9445818464107209818288) (lf 131951059927056)))) (node (node (node (node (lf 2483101701) (lf 131953475846196) (lf 2483101701) (lf 2483101701)) (lf 4228243495) (lf 14295916691) (lf 2056403)) (node (lf 7674566190327676371080) (lf 103916265447589) (lf 53332555817045) (lf 17249050817)) (node (lf 7969714099905612644488) (lf 1441187618913386528) (lf 15504023779) (lf 3522869)) (node (lf 810742502202318980) (lf 1679437) (lf 132507057823949) (lf 3457383))) (node (node (node (lf 4764803079) (lf 138551351017536) (lf 4764803079) (lf 4764803079)) (lf 26941189333009) (lf 9002984002601856041108) (lf 2023655)) (node (lf 1220629) (lf 12416524441) (lf 14832853205) (lf 3416479)) (node (lf 990895282853150860) (lf 15369609413) (lf 9003074085041038983332) (lf 3227975)) (node (lf 1384489) (lf 8707854109071898083468) (lf 7584210991) (lf 3359091))) (node (node (lf 13745036271621) (lf 97318524493969) (lf 123709622509781) (lf 8389615707)) (node (lf 12147957909) (lf 68723570810925) (lf 53332690001999) (lf 3424537)) (node (lf 1319057) (lf 15503843527) (lf 9076870068535266164902) (lf 3490133)) (node (lf 8560118005452542083208) (lf 16040714383) (lf 1657386792662171728) (lf 3359103))) (node (node (lf 10268844169) (lf 3959857203) (lf 15101272217) (lf 141304224768221)) (node (lf 14429659287) (lf 16980091053) (lf 1585320401457348688) (lf 3195179)) (node (lf 29140078370853) (lf 15637979273) (lf 1974505) (lf 3375457)) (node (lf 7315365933) (lf 16174948557) (lf 1007699) (lf 116558433779736)))) (node (node (node (node (lf 10000343173) (lf 1753174) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 981902380739747986) (lf 1728691)) (node (lf 7674638256168252833928) (lf 9002857885867424759956) (lf 68725987057749) (lf 17248821441)) (node (lf 7969822190145161560200) (lf 7121298999747529801888) (lf 55531981545509) (lf 3375425)) (node (lf 25841275035655) (lf 6241755205) (lf 139104127590605) (lf 3309933))) (node (node (node (lf 10134560903) (lf 126458065109076) (lf 10134560903) (lf 10134560903)) (lf 35737416605737) (lf 52232641372183) (lf 17248985305)) (node (lf 29138736029701) (lf 12819341499) (lf 15101305045) (lf 3383707)) (node (lf 14966546583) (lf 15369543813) (lf 1612349146651181126) (lf 3195211)) (node (lf 1333091880732508196) (lf 7449747535) (lf 132507192058063) (lf 3539315))) (node (node (lf 9740061023700435124228) (lf 132503030849681) (lf 15101272279) (lf 16980599003)) (node (lf 117110136316053) (lf 12953559227) (lf 6376054863) (lf 3293467)) (node (lf 12953329817) (lf 15503777927) (lf 16175145191) (lf 3424599)) (node (lf 483375) (lf 53331750412305) (lf 1657386792527724592) (lf 3473791))) (node (node (lf 1207006484530044932) (lf 12148170899) (lf 6241869907) (lf 9445872513900345131228)) (node (lf 18143619768341) (lf 4362592303) (lf 1585320401323032608) (lf 3522861)) (node (lf 55528088969221) (lf 1044949476048404616) (lf 1941613) (lf 3490145)) (node (lf 15906250925) (lf 16175079633) (lf 679987) (lf 131951596797976))))) (node (node (node (node (node (lf 155653) (lf 138549740404776) (lf 155653) (lf 155653)) (lf 15906349229) (lf 5839167571) (lf 2007251)) (node (lf 1216014783430647814) (lf 33538661834773) (lf 14832853147) (lf 9445872510601273245884)) (node (lf 1261025489527685140) (lf 1581121) (lf 9445746397716005191888) (lf 3277107)) (node (lf 99517413531813) (lf 745549) (lf 68727060930605) (lf 3424613))) (node (node (node (lf 11074183301) (lf 2064508) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 1531270608053633044) (lf 2007221)) (node (lf 10403094675) (lf 106115288703129) (lf 12839492374438441861196) (lf 3227907)) (node (lf 14698111123) (lf 9445602263833815416992) (lf 1603340847750348836) (lf 3522881)) (node (lf 1324114368627269638) (lf 15906513101) (lf 1135039063399170220) (lf 3375473))) (node (node (node (lf 11208417415) (lf 126458870415456) (lf 11208417415) (lf 11208417415)) (lf 35737416572945) (lf 122609976631495) (lf 1153056760913526968)) (node (lf 10182981044251920580612) (lf 1548349) (lf 14832804045) (lf 3211535)) (node (lf 999903581619536014) (lf 1630279) (lf 128108608413863) (lf 3211601)) (node (lf 101716705222823) (lf 14027448519) (lf 131957436039342) (lf 3375485))) (node (node (lf 11342520455) (lf 132504104607917) (lf 15101272277) (lf 68726792364093)) (node (lf 1237015) (lf 139101174472885) (lf 15101321423) (lf 3375401)) (node (lf 10805780625) (lf 15637995717) (lf 15638257833) (lf 3391835)) (node (lf 12483674284) (lf 12396716465226540220432) (lf 9445818464107210014928) (lf 116557896908816)))) (node (node (node (node (lf 9798992004) (lf 117659824472116) (lf 9798992004) (lf 9798992004)) (lf 3288719399) (lf 5839151123) (lf 2023635)) (node (lf 82209907429036952849072136) (lf 1387137825643986964) (lf 14698569883) (lf 210014103650366)) (node (lf 101715631349911) (lf 1441187619047702576) (lf 9445746396616225063072) (lf 3424565)) (node (lf 125905424130181) (lf 1794253) (lf 13429788193594314162220) (lf 3359079))) (node (node (node (lf 1105927) (lf 125357211287616) (lf 1105927) (lf 1105927)) (lf 8781505959783715618958) (lf 9003002018649834406084) (lf 16443547861)) (node (lf 12013756563) (lf 12416622745) (lf 139103322218715) (lf 3318163)) (node (lf 990895282853200020) (lf 1459212463857246212) (lf 9003074085041039229092) (lf 3293509)) (node (lf 127005338427527) (lf 15906611405) (lf 62129856897103) (lf 3482023))) (node (node (node (lf 1122313) (lf 131956697071716) (lf 1122313) (lf 1122313)) (lf 91882494582086001678942224) (lf 9076798002144061571222) (lf 1153055660596461752)) (node (lf 14295408787) (lf 35738221977645) (lf 1826911) (lf 3293463)) (node (lf 53330676293657) (lf 1468220762757849094) (lf 9076870068535266394278) (lf 3391829)) (node (lf 128105521160357) (lf 14966972615) (lf 62129856946225) (lf 3473789))) (node (node (lf 10268778629) (lf 132503030800529) (lf 14564368537) (lf 14020088513050138345532)) (node (lf 1252047976952643590) (lf 12685058221) (lf 1843297) (lf 3506473)) (node (lf 15100813457) (lf 14564335813) (lf 1908965) (lf 3293533)) (node (lf 4094009381) (lf 132506252353743) (lf 9445818464106941382832) (lf 92369177608216)))) (node (node (node (node (lf 4630585349) (lf 138550545711156) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 14698602707) (lf 2056371)) (node (lf 7674638247921714299016) (lf 101716973625493) (lf 68725987057755) (lf 141304224686273)) (node (lf 7969822190145161576596) (lf 106115691389105) (lf 15436906723) (lf 3178813)) (node (lf 1026915284316102788) (lf 5436448837) (lf 132507057823917) (lf 3506535))) (node (node (node (lf 2617434119) (lf 117661971955796) (lf 2617434119) (lf 2617434119)) (lf 62125695688745) (lf 9003002017000365523092) (lf 2023639)) (node (lf 29138736029715) (lf 864792845361676440) (lf 16980353243) (lf 3449251)) (node (lf 10805797015) (lf 13758931077) (lf 1892455) (lf 3293511)) (node (lf 26940786663461) (lf 1695823) (lf 7449927759) (lf 3391859))) (node (node (lf 22541666164741) (lf 132503030849705) (lf 14564384981) (lf 8389615675)) (node (lf 14295441557) (lf 11658630518499585720364) (lf 6510338135) (lf 3473689)) (node (lf 1581217) (lf 13893165191) (lf 15638257893) (lf 3539285)) (node (lf 8560118009301034123400) (lf 8781650092566125265038) (lf 1657386792662171696) (lf 3383707))) (node (node (lf 11342585993) (lf 3557187603) (lf 1777817) (lf 141304224768189)) (node (lf 14429642899) (lf 9298023808194401697964) (lf 1585320401457348640) (lf 3244331)) (node (lf 55528357437477) (lf 14564335753) (lf 16175145129) (lf 3408225)) (node (lf 90673421238059478307602444) (lf 14027432081) (lf 1007667) (lf 123155503644696)))) (node (node (node (node (lf 11074084997) (lf 1835104) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 1744981) (lf 9224480056518695862450)) (node (lf 1204243) (lf 9002839869819446395028) (lf 68725987057741) (lf 1157563658807279808)) (node (lf 155035032051730) (lf 9445602264933595545776) (lf 59930162274341) (lf 3408193)) (node (lf 56628003282983) (lf 7315497029) (lf 139104127590573) (lf 3342701))) (node (node (node (lf 11208302727) (lf 131955623329876) (lf 11208302727) (lf 11208302727)) (lf 26941055115281) (lf 1540282755446358086) (lf 17248985273)) (node (lf 46730922074117) (lf 12685107355) (lf 139103322218701) (lf 3178761)) (node (lf 855771900466610318) (lf 125908377247941) (lf 1612349146651181094) (lf 3244363)) (node (lf 1333088032240467976) (lf 6375989319) (lf 132507192058031) (lf 3252619))) (node (node (lf 84122371432583) (lf 106114751766697) (lf 123709622509721) (lf 16980598971)) (node (lf 12147925125) (lf 12685107381) (lf 123710025195735) (lf 3211559)) (node (lf 15100813465) (lf 127008023109831) (lf 16175145191) (lf 3473751)) (node (lf 163831125229612) (lf 62128917192781) (lf 141303419363565) (lf 3506559))) (node (node (lf 9731940485) (lf 12550824083) (lf 8255152219) (lf 9445872513900345131196)) (node (lf 13745439023113) (lf 1432179870104240174) (lf 141302345490653) (lf 3522863)) (node (lf 29140078338053) (lf 1044953874094915720) (lf 68727060930661) (lf 3514795)) (node (lf 12684992677) (lf 15101206673) (lf 1666398938913718322) (lf 138548666662936))))) (node (node (node (node (node (lf 141838207991812) (lf 1474612) (lf 141838207991812) (lf 141838207991812)) (lf 15906218125) (lf 6107603027) (lf 2007219)) (node (lf 9731956871) (lf 33538661720085) (lf 14967070931) (lf 210014909087838)) (node (lf 1261021641035644936) (lf 35738356260913) (lf 8302034753247350751392) (lf 3309875)) (node (lf 125905692598437) (lf 745551) (lf 68726792429645) (lf 3457381))) (node (node (node (lf 13221666949) (lf 116561118134336) (lf 13221666949) (lf 13221666949)) (lf 12819226767) (lf 12544200348022960848916) (lf 16980549861)) (node (lf 12013707411) (lf 12953526453) (lf 12839492372788973043788) (lf 3252619)) (node (lf 10403094669) (lf 1613893) (lf 130307766132933) (lf 3547567)) (node (lf 96218610196615) (lf 14832738501) (lf 1135037413527748780) (lf 3408241))) (node (node (node (lf 13355901063) (lf 131956428636256) (lf 13355901063) (lf 13355901063)) (lf 62126769446953) (lf 122609976533143) (lf 1153056760913395896)) (node (lf 10268876947) (lf 35738222026805) (lf 16980353237) (lf 3440913)) (node (lf 1318945) (lf 56630687948871) (lf 127008828350631) (lf 3293521)) (node (lf 101716168335497) (lf 14966989007) (lf 131407076245678) (lf 3391869))) (node (node (lf 84122371432581) (lf 132503030833297) (lf 15101272277) (lf 1711436586065690716)) (node (lf 47830433718291) (lf 12953559213) (lf 14967070935) (lf 3408169)) (node (lf 12953329817) (lf 13356277897) (lf 16175145189) (lf 3178845)) (node (lf 1417261) (lf 15101206735) (lf 9445818464107210014896) (lf 125353990062096)))) (node (node (node (node (lf 1089541) (lf 123157382692916) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 14430150867) (lf 2023603)) (node (lf 82209907429036952849055752) (lf 1387141674136010772) (lf 9224371956933029675162) (lf 17249050865)) (node (lf 101715094462601) (lf 1441187619047702560) (lf 1859683) (lf 3473717)) (node (lf 125906229502117) (lf 1794255) (lf 13429788191944442740780) (lf 3408231))) (node (node (node (lf 1543577607) (lf 126456722931776) (lf 1543577607) (lf 1543577607)) (lf 1450033) (lf 8117540287063797563540) (lf 16443547829)) (node (lf 14161240211) (lf 12953526441) (lf 15101305051) (lf 3326211)) (node (lf 990895282853200012) (lf 1459221259950268420) (lf 8707908163813707907236) (lf 3342661)) (node (lf 95668787273862) (lf 14832738445) (lf 62129856897071) (lf 3506545))) (node (node (node (lf 13745036271623) (lf 131956831289446) (lf 13745036271623) (lf 13745036271623)) (lf 91882494649641645491191824) (lf 9076770979996205891734) (lf 2056315)) (node (lf 117110136283283) (lf 68723839311925) (lf 53332690034775) (lf 3375385)) (node (lf 53330676293649) (lf 1468229558850871302) (lf 8781695141208057757862) (lf 3424597)) (node (lf 101716705222793) (lf 16040714439) (lf 62129856716849) (lf 3506557))) (node (node (lf 11342520453) (lf 132504104607889) (lf 1843417) (lf 1711436585126035516)) (node (lf 10268893331) (lf 139100905971885) (lf 53332690051153) (lf 3522857)) (node (lf 15101075617) (lf 15638143173) (lf 15638241449) (lf 3342685)) (node (lf 7315234853) (lf 123709085573265) (lf 9445818463007429755056) (lf 1245208)))) (node (node (node (node (lf 4630683653) (lf 1572928) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 14430134419) (lf 1859795)) (node (lf 7674638256168252850316) (lf 6936804533563976614036) (lf 68725718605909) (lf 17248952545)) (node (lf 7969822186296669536392) (lf 141300197695665) (lf 1876069) (lf 3326271)) (node (lf 1026919682631049348) (lf 6241787981) (lf 139104396091597) (lf 3539303))) (node (node (node (lf 4764917767) (lf 123159530176596) (lf 4764917767) (lf 4764917767)) (lf 35737416622097) (lf 9003002018649834291348) (lf 16577781975)) (node (lf 46730922074131) (lf 4228358203) (lf 123709890928845) (lf 3514795)) (node (lf 14966595735) (lf 15369674949) (lf 61029808365639) (lf 3342663)) (node (lf 22542605918217) (lf 5436465223) (lf 7449927727) (lf 3424627))) (node (node (lf 22541666230281) (lf 106114751783057) (lf 14564384981) (lf 1007707)) (node (lf 99516071190661) (lf 11658900734477227950124) (lf 6510338127) (lf 3490073)) (node (lf 1843361) (lf 15503909063) (lf 15638257893) (lf 3359063)) (node (lf 8560118009301034107016) (lf 1712209) (lf 13577312605488510795824) (lf 3408255))) (node (node (lf 11342651529) (lf 1378133375302656018) (lf 1794139) (lf 141304224653533)) (node (lf 14429642887) (lf 1564735) (lf 12986944728738600452128) (lf 3309867)) (node (lf 29139809902597) (lf 1044953874766020804) (lf 16175145129) (lf 3440993)) (node (lf 11879686309) (lf 132506252353741) (lf 811091) (lf 125354526933016)))) (node (node (node (node (lf 13221568645) (lf 1867876) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 51132995510293) (lf 2072821)) (node (lf 1543675923) (lf 9002857884217955877012) (lf 68725718556749) (lf 3162371)) (node (lf 1269907) (lf 9445602264933595545760) (lf 1603340847750594628) (lf 3440961)) (node (lf 56627600613383) (lf 7315628109) (lf 130307497500845) (lf 3162479))) (node (node (node (lf 13355786375) (lf 138552693194836) (lf 13355786375) (lf 13355786375)) (lf 62125695672361) (lf 1540282755446358038) (lf 17248886969)) (node (lf 46732801155093) (lf 12819325083) (lf 15101305037) (lf 3293449)) (node (lf 999887088542466190) (lf 125907840311429) (lf 1612345298024710182) (lf 3260747)) (node (lf 1333091880732508168) (lf 7449731143) (lf 132507191861423) (lf 3449251))) (node (node (lf 9731907719) (lf 97318390276241) (lf 1777879) (lf 16846119099)) (node (lf 14295408773) (lf 16980091067) (lf 15101321435) (lf 3227943)) (node (lf 12953329809) (lf 127008023044231) (lf 132506789404841) (lf 3490135)) (node (lf 1433773) (lf 53331750395921) (lf 141303419363537) (lf 3539327))) (node (node (lf 11611021453) (lf 102266662445202) (lf 6376087635) (lf 9445872513900345000124)) (node (lf 18143619768329) (lf 12953575611) (lf 141302345490641) (lf 3178801)) (node (lf 55528894341157) (lf 1044953874766020744) (lf 62129722662989) (lf 3539297)) (node (lf 11611185293) (lf 16174948497) (lf 2023669) (lf 1376296))))) (node (node (node (node (node (lf 1106053) (lf 105565196386356) (lf 1106053) (lf 1106053)) (lf 8707709976289488437388) (lf 5704933395) (lf 2056439)) (node (lf 11745239183) (lf 1387141674136125476) (lf 16846151899) (lf 210014909087806)) (node (lf 1261025489527685128) (lf 35738356260897) (lf 9445746397716005191840) (lf 3375413)) (node (lf 99517145063557) (lf 181425459019852) (lf 68726792429613) (lf 3506533))) (node (node (node (lf 13221798021) (lf 117660629778496) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 1531274456545656852) (lf 16980549845)) (node (lf 14161191059) (lf 101716973658265) (lf 12839492374438441812044) (lf 3260675)) (node (lf 846764701211852940) (lf 55531042086981) (lf 130307497435301) (lf 3178821)) (node (lf 127005338443943) (lf 15906480325) (lf 1957999) (lf 3441009))) (node (node (node (lf 13356032135) (lf 138553498501216) (lf 13356032135) (lf 13356032135)) (lf 62125695639569) (lf 9076798002144061571270) (lf 1108019664322756792)) (node (lf 117108257235091) (lf 68723839311931) (lf 16980353229) (lf 3178773)) (node (lf 35736342700049) (lf 47834057990151) (lf 131407143297191) (lf 3342673)) (node (lf 101716705222821) (lf 16040730831) (lf 1974385) (lf 3416479))) (node (node (lf 9731907717) (lf 106114751733905) (lf 1777877) (lf 1711436586065690684)) (node (lf 47830433718279) (lf 139101174472877) (lf 14967038159) (lf 3424553)) (node (lf 15100813465) (lf 14564335815) (lf 16175145189) (lf 3195229)) (node (lf 3288703013) (lf 16174948559) (lf 8892402629997261095088) (lf 126453501706256)))) (node (node (node (node (lf 1409359877) (lf 125356405981236) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 14698586323) (lf 2056419)) (node (lf 6493974569610265067656) (lf 101716973740181) (lf 1810525) (lf 17249050849)) (node (lf 6789122479188201341064) (lf 1441187619047604256) (lf 6913040483) (lf 3506485)) (node (lf 125906229436549) (lf 14631420108) (lf 139104396091621) (lf 3424615))) (node (node (node (lf 2617319431) (lf 131954281152576) (lf 2617319431) (lf 2617319431)) (lf 35737416622121) (lf 9003002018649834406036) (lf 16443416757)) (node (lf 7748434236364146507923) (lf 12953526425) (lf 139103053766869) (lf 3350935)) (node (lf 990895282450497676) (lf 14295867589) (lf 9003056068993060733092) (lf 3211591)) (node (lf 126455515504774) (lf 15906480269) (lf 7584211023) (lf 3539313))) (node (node (node (lf 22541666164743) (lf 138553901154406) (lf 22541666164743) (lf 22541666164743)) (lf 106114751783081) (lf 9076798002144061472918) (lf 1024123)) (node (lf 10268876933) (lf 68723839311917) (lf 6510338139) (lf 3408153)) (node (lf 1319065) (lf 14430101703) (lf 9076843046387410583718) (lf 3473749)) (node (lf 8560081976655523119240) (lf 16040845519) (lf 62129722499121) (lf 3539325))) (node (node (lf 92919001391241) (lf 1466419) (lf 15101272217) (lf 141304224768237)) (node (lf 10268893319) (lf 16980091061) (lf 53332555735073) (lf 3162411)) (node (lf 1351717) (lf 14564237449) (lf 15638241449) (lf 3318163)) (node (lf 4094009357) (lf 15101206733) (lf 1007715) (lf 105563317338136)))) (node (node (node (node (lf 4630814725) (lf 1736788) (lf 4630814725) (lf 4630814725)) (lf 91277957943850287122137102) (lf 14698569875) (lf 1859763)) (node (lf 7674638256168252850312) (lf 9002857885867424759972) (lf 53332555767885) (lf 17248952513)) (node (lf 7969822190145161576584) (lf 141300197695649) (lf 59930162520133) (lf 3350935)) (node (lf 1368103) (lf 7315529805) (lf 139104396091565) (lf 3178861))) (node (node (node (lf 4765048839) (lf 125358553464916) (lf 4765048839) (lf 4765048839)) (lf 62126769446959) (lf 1761367) (lf 16577667257)) (node (lf 46732801122323) (lf 4228341811) (lf 139103322218709) (lf 3547567)) (node (lf 10403111055) (lf 14295801989) (lf 61029808136231) (lf 3162443)) (node (lf 26940786663433) (lf 6376005711) (lf 13503521126143398363182) (lf 3506547))) (node (node (lf 9739988966106397196292) (lf 132504104607919) (lf 15101272279) (lf 1007675)) (node (lf 117108257235077) (lf 106115557187765) (lf 6376087639) (lf 3522841)) (node (lf 10805780625) (lf 14430036103) (lf 128108608659625) (lf 3408215)) (node (lf 385069) (lf 62128917192783) (lf 1657386792661942320) (lf 3441023))) (node (node (lf 1207006482650996740) (lf 12550840499) (lf 6376104027) (lf 141304224653501)) (node (lf 1253401) (lf 4362592315) (lf 1585320401457250336) (lf 3326251)) (node (lf 55528894308389) (lf 972891882010476680) (lf 1908905) (lf 3473761)) (node (lf 12685025453) (lf 123709085556881) (lf 811059) (lf 126454038577176)))) (node (node (node (node (lf 11074117765) (lf 1884262) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 1531274456545771588) (lf 2007269)) (node (lf 5570224147) (lf 9002857885867424645268) (lf 105181121531399715726983244) (lf 3187075)) (node (lf 1532059) (lf 9445602264933595480224) (lf 1603340847750594596) (lf 3473729)) (node (lf 1324083581899038726) (lf 14027432133) (lf 139104127393965) (lf 3285391))) (node (node (node (lf 11208351879) (lf 125358687682646) (lf 11208351879) (lf 11208351879)) (lf 35737416605713) (lf 1540278906820018198) (lf 17248755897)) (node (lf 46732801122309) (lf 12550824091) (lf 16980386013) (lf 3178765)) (node (lf 999903581619568790) (lf 125908377182341) (lf 1612349146650951718) (lf 3293515)) (node (lf 1333091880732491784) (lf 5302181903) (lf 131407143362735) (lf 3187075))) (node (node (lf 92919001325703) (lf 132503030833321) (lf 14564384921) (lf 138555311210682)) (node (lf 14295670933) (lf 106115557138605) (lf 123710025162959) (lf 3309863)) (node (lf 15100813457) (lf 1035945575865442438) (lf 1908967) (lf 3539287)) (node (lf 1532077) (lf 62128917192721) (lf 141303419347153) (lf 1179664))) (node (node (lf 13758505101) (lf 1482805) (lf 104576584825608357357961242) (lf 9445872513899808129212)) (node (lf 18143619751945) (lf 12953575599) (lf 141302345490593) (lf 3211569)) (node (lf 55528357404677) (lf 1044953874766004360) (lf 62129722662957) (lf 3375461)) (node (lf 15906218149) (lf 8855446076609906966672) (lf 2056437) (lf 105564391079976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21461a284d10875 0x1dd2429c4c50d01 0xa7a3bac6d10f7a 0x61c14ac2950c0a) (w 0x193c344460581b6 0x215e201843c90ab 0xde242cc5f10d11 0x1ac005485b8ac6)) (q (w 0x1f1c3c0485d80c2 0x110242fc7a50f03 0x41c36686b90eaa 0x1a0c2ff867e90c3) (w 0x1a0e05e82888cff 0x1f12431c7d30ea9 0x219e3b988658f8e 0x126c434c4f30cca))) (q (q (w 0x1804298486b8b0a 0x16a4343452d8a5a 0x21b643186cc8a63 0x17e421e486f887a) (w 0x21ce065800a90e3 0x21d6215842f004a 0x10b621a86030859 0x19e421ac611085d)) (q (w 0x100c21048778c4e 0x21ee3e987d090f3 0x3bc005487d8f86 0x1ec440c0ed10ff) (w 0x1124305844e9107 0x113e19b84308893 0x21943d2488581c2 0x22262e88665110f)))) (q (q (q (w 0x1a2a3ffc2b10ffd 0x20a2445c6b90fa2 0x20c2446c6910d1e 0x211e44688470d32) (w 0x78a447c15b022d 0x45a17fc2fd05fe 0x143c29c489182b2 0x225623388089127)) (q (w 0x225e23984670fe1 0x2266239846d0fe5 0x226e3aa87d30e91 0x1ffa44ec7c70e35) (w 0x17f432447ff855e 0x1f0439c46498c96 0x404183870d86 0x192e3e987708107))) (q (q (w 0x227e27b86c38fa2 0x1ec635c87b10bf5 0x1902450c61d0c81 0x1f4434448a38c42) (w 0x1c2a452c7190d72 0x1dc427b48a78f7a 0x1e443d5875a9153 0x22b62bb86489157)) (q (w 0x1dcc457c7c70e95 0x22ce2b785289163 0x10ec325c64b0ea9 0x222e4458770916b) (w 0x1c843bcc77b0ef1 0x1c2245cc4f7116f 0xd5422648bb913a 0x1fac15687ee917b))))) (q (q (q (q (w 0x193c34247eb8ffe 0x22fe30e86448fff 0xa2a460c7bd0e99 0x230e3a886b50e1e) (w 0x1a12462c4e10895 0x1efc38948c78be2 0x232e35a87da9193 0xc42466c32f0855)) (q (w 0xd5c22448cf9172 0x234e3e9871891a3 0x1f4435c8719061d 0x235e3e987c291ab) (w 0xa3246cc14f0275 0x192246dc71d114e 0x183414c48dd8ae2 0x238612d81e291bf))) (q (q (w 0xc8a471c32f0859 0x53c09e48e584d2 0x23a61fc850a91cf 0x1e8a475c5f30d09) (w 0x23be3c588ed8fa6 0x204e311861d1025 0x1b2a478c58f0cfd 0x1dbc39f46ab8d56)) (q (w 0x1b2e0ed83870dea 0xa62479c6330c89 0x15dc32348f584f2 0x23e6171867c91ef) (w 0x1bde0ed86af0ded 0x19f247dc5f70a41 0x78a47ec2ef0c52 0x53c08848ff8cb6)))) (q (q (q (w 0x240e2d4868a9203 0x24162628627085d 0x241e25884c3071d 0x24261bd839f06f9) (w 0x1c22485c1f503c5 0x165433f490d8f8e 0x100c211490f898e 0x1d443bd870e9223)) (q (w 0x245646184229227 0x245e3c287ab0e9d 0x113248cc5210846 0x474005491b86ae) (w 0x234e46987d0923b 0xc4248fc8d50d15 0x1dec3a849219176 0x249624c87fa9247))) (q (q (w 0x752493c2a90c85 0x15e433f492984d2 0x24b627084489257 0x1a22497c7d30f15) (w 0x31400549318be6 0x24d6259838e9267 0x76a49bc5f90845 0x23b43e846f58dea)) (q (w 0x1a2c476c5d70fa3 0x120e24185069273 0x74a49dc7d10d0d 0x23f249ec5630352) (w 0xe941c7493f897e 0x142c1e584818902 0x48c24649418a12 0x1e2c29c4123882e)))))) (q (q (q (q (q (w 0x235429844178d72 0x594068811891ab 0x7540ff85e49287 0x9a40e949458aea) (w 0xba419149478aea 0x229c3e4494982ca 0x21d64838874914f 0x19a24a5c7bd0f91)) (q (w 0x253e146894d914e 0x5dc12289210519 0xcbc06e842c9243 0x10441c7800b0986) (w 0x238a43ac875081e 0xe8421649518986 0xe3c42e832f06fe 0x1a6a4a9c40f0822))) (q (q (w 0xe3c25785a50bce 0x10bc197833506c2 0x2a1b0c9530862 0xd844a9c0d7018e) (w 0x24ce067893286c3 0x19a24aac0710221 0x120421749578c9e 0x197a240c9530862)) (q (w 0x112a4a9c1e1090e 0x20124acc40d0902 0x25763f6895b8556 0x1b9244ec89d0f89) (w 0x2586384895f8f8e 0x1c724b1c0cf0231 0x168a4b2c6e70f7a 0x12242744967874e)))) (q (q (q (w 0x25a60a1813b0796 0x150c023835106c1 0xcd429743618a8e 0x25364a6828692d7) (w 0x1d544b6c4d30875 0x119c43a496f8d72 0x21d6310804706a2 0x1f5c4b8c7bd0eb1)) (q (w 0x1a8a4bac43b12e7 0x1437989778f76 0x14bc0ff85a292f3 0x7fc0ea497b8a52) (w 0x1b9a4bec5a303f2 0x25fe3d386e78f7a 0xe1c00289770e75 0x2606433866892ef))) (q (q (w 0x147a4c1c7bb0e75 0x25bc3a449858bde 0x484259848c92df 0x26262cc8528930f) (w 0x78a4c5c5990a55 0x24d24c6c2dd05e2 0x5dc2904935898e 0x4f415e8300931f)) (q (w 0x1abc356413d8286 0x7e42f08966857b 0x62429581d50a5e 0x1de427843018552) (w 0x1f0a356c7db0bc3 0x172434246af90c6 0x1f0c3eb84f10cca 0x1d6435c86b30ee2))))) (q (q (q (q (w 0x1d724b3c43b0eaa 0x32447a49918ef6 0x264e302800b11eb 0x21524cac1770371) (w 0x1f5c2798669060e 0x1ae435987710f86 0x100c21d87550eb2 0x19924cbc4990c9e)) (q (w 0x196430d49998c9e 0xe3c2cf81e29337 0x19fc33e86590cb6 0x148a4cec935131a) (w 0x219c27c499f82ee 0x13cc45b830c90cf 0x22d645a84f29343 0x268e40e857b1041))) (q (q (w 0x269614488bb0619 0x19024c0c98109e5 0x6b24d3c62108aa 0x199a0e1c2190386) (w 0x26a61668311113a 0x199a4d5c467102d 0x26ac32049ad8b06 0x1b5e35b86d69357)) (q (w 0xc8c19082e505fd 0x26524d8c153135f 0x38c08349b3845a 0x26de10c81ac936b) (w 0x20624dcc3df09ed 0x108420189bb86aa 0x26fe3118804937b 0x249a4e0c2a91009)))) (q (q (q (w 0x23043e449278c46 0xc9433284271387 0x2716295852f0af2 0x1d4433485f10841) (w 0x1c3c35986b50f92 0x1a8c00246b58e16 0x1d34210470b8d4a 0x1f242fc87518d66)) (q (w 0x271e35a86690512 0x10824e4c61f0a51 0x1d2a4b7c40312de 0x17e4210495f92be) (w 0x87c10c831e9397 0x17ac1d185a4939b 0x15408349cf8bca 0x274e013819093a3))) (q (q (w 0x275605e82cd138d 0x19923d0c6f70f41 0x1adc37649d78736 0x27660d381e28ddb) (w 0x199235bc6b70e21 0x1d344d186b30f92 0x1d3640a89bd0d2e 0xa224bcc97903b5)) (q (w 0x2f435ac5f30d6a 0x76a4dec9d5059a 0x270c21046f38de6 0x1cec1c349d58cca) (w 0x277616b81e293b7 0xb6e17582db03c5 0x19a2175c89d0cd9 0x1d2c3e2841f0be2))))))) (q (q (q (q (q (q (w 0x1eac3d449df8d62 0x17644f0c7770f53 0xa724f2c4f913c7 0x1b3a4f3c8fd0c26) (w 0x26524f4c7090f8e 0x1e0437249eb848a 0x27be0fd829893db 0x190a4f8c0bd0515)) (q (w 0x27ce30e8691055a 0x19ce14b86730c35 0x4c2055c0ab04f9 0x166c29549f580f6) (w 0x27e645786ce93ef 0x27ee34f869d0009 0x10824c9c2a91325 0x1ba23a5c6b10e96))) (q (q (w 0x27f636986e98f56 0xee43ae88cb0d09 0x27c427b85f312da 0xcb41c3817709a2) (w 0x1a7c35287270e76 0x394002869d0d46 0x40c211804f00a6 0x1c1c3a487710212)) (q (w 0x52c05e84030d9a 0x25b2465c491092e 0x28061a189ff8806 0x280e24c80bd12dd) (w 0x201c4cbc4d3132d 0x281e35b89f0940b 0x27e621089f90205 0x16dc16988c90f39)))) (q (q (q (w 0xad410a83b90b92 0x199442a868503e2 0x1f0c3eb84f10cd2 0x1d6435c86b30ee2) (w 0x134c4cb896d0eaa 0x126429983430c9e 0x20641a18a030806 0x1ace3f683551046)) (q (w 0x20523cec15d0631 0x280e35988c98d22 0x5bc0bb852f1055 0xd0c4b788189413) (w 0xf641c34a0b817a 0x1aec39d88cb00b2 0x1a74351869f0d4a 0x3940738013000a))) (q (q (w 0x40c084842309ee 0x1ae436687490ee2 0x100c269896d0eaa 0x125c05e814b0686) (w 0x1b421ecca0b0922 0x1a7e38e869d8f7a 0xf6440c46a38206 0x25a402589b487b3)) (q (w 0xf7c3ef8151012e 0x1b343b884f707aa 0x25b441087550d72 0x52c275834309a6) (w 0x88410f82190d4b 0x11c1778993035a 0x1a3450183d9100a 0x1fb41aa86b30c3a))))) (q (q (q (q (w 0x134c45a43d98806 0xd541ec88188d73 0x88410f86a487b3 0x20642f58403133a) (w 0x151c2a180470386 0x19041a883670c86 0x18c4359861d07b2 0xd9e3f683550a86)) (q (w 0x6b417481531399 0x11c2a1881513e6 0x1acc1ec83670c62 0x16dc17b87a086cf) (w 0xf663428689042a 0x19022a3c4c50cfd 0x119c32346a588ce 0x1b4619f852e8d67))) (q (q (w 0x4221b3c367102d 0x21d41b3473b8172 0x21d60a887de86cf 0x19a204ac07d0129) (w 0x1f1414488b58be6 0x13da358c6b10e12 0x10b2325c4410c96 0x121c2744709867e)) (q (w 0x188435248cb8796 0x26762f982889327 0x191a4dac95b06cd 0x18c44da89cd88e6) (w 0x204e40983670a86 0x186a4f9c75713fd 0x18843234a038832 0x274c2944a0b88d6)))) (q (q (q (w 0x262e2cc898b141b 0x17aa507c7d30dc5 0x13142174a118d1a 0x1dc44dc87de9427) (w 0x27fc3aa87d302c6 0x20640a284d3102e 0x1c4441808e942b 0x13ac0a687df12d2)) (q (w 0xb0c090812a942f 0x24cc1c78a170622 0x27ac40e898b126a 0x1d543e987190dc6) (w 0x28544dd881713fe 0xd0c3fe8821048a 0x1a341a8827f0a8a 0xabc0e181dd06c2))) (q (q (w 0x6b4110821f09d6 0x190432382b1008e 0xd542a1863108e6 0x20540cb83671026) (w 0x18c42398647055e 0x204e41183670a86 0x208a4c5c4730c81 0x44a409c8130c3a)) (q (w 0x3c44998a15829e 0x20643e389f2942f 0x44c33280f10f8a 0x1a5c0ac80b11346) (w 0x187c1a188150e9a 0x205c24c86390c76 0x20623a6c64f0c42 0x205c3a68997142e)))))) (q (q (q (q (q (w 0x204c1b380470686 0x18e631c863b0c42 0x1d3628f89170841 0x50a3e2c57b0cc9) (w 0x6b4110821f029e 0x11c23986470562 0x150c31884cb13e7 0x236250cc63906ce)) (q (w 0x110c4a9861b0156 0x784110821f13e6 0x118432382b1035a 0x206413f8661008e) (w 0x8543d085b691b3 0x7c42e482c90772 0x19a4278868510aa 0x1f0c3b887d70cca))) (q (q (w 0x1d543ac87d30f7a 0x16de24c864f13fe 0x18c42998a1911b2 0xd9c2a285430686) (w 0x205a3acc8130c72 0x205a3d0c46112b2 0x13a424284730902 0xf2c27580470f42)) (q (w 0x1e861588a0a8903 0x150c318848113e5 0x12063ac863906ce 0x70c0d681dd06c1) (w 0x11ac50582b1055e 0x13ac2a180470c62 0x280a1b0c63906ce 0x50413e81210cbe)))) (q (q (q (w 0x88410f80f101da 0xac408581ad03c2 0x186a085c27f0cc2 0x16da0a0c2c1057e) (w 0x42c4e642c189a6 0x150c023863106c2 0x18e440983670a8a 0x7840d6410b8902)) (q (w 0x186c323827d0562 0x13a4242847301da 0x11c22283cb1196 0x150c31884810216) (w 0x9fc1b384eb0a8a 0xb44333410b8c72 0x254c30d43618b06 0x4ec0a180ab0886))) (q (q (w 0xbca221c1e101e2 0x1d408c42bb8576 0x120623982b1088b 0x191a242c2430621) (w 0x110a2dbc2ab0c46 0x6b4110821f029e 0x198402382b10c76 0x11842db8047142e)) (q (w 0xd9c2a285430c62 0x42c4da44439026 0x204c1a189968a8b 0xd9c2a28a0b1012) (w 0x110c40586310a86 0x134c4b346398216 0x201c34b88110c9e 0x202424c84030c72))))) (q (q (q (q (w 0x42c40983431016 0xd9c2a28a0b0886 0x2772085c6310a86 0x11cc2db444385be) (w 0xd9c2a186310216 0xb6417281e28217 0x1a143e885d285b3 0x15162d8823305cb)) (q (w 0x18e640b846b1145 0xabc4dd82c11409 0x14cc23986490b6e 0xd9c08586390686) (w 0x42e40986310a86 0x10b2160c4e10a09 0x25fc0de4367864a 0x18e635183108a87))) (q (q (w 0x147a351c14f0901 0x201e14587598bee 0x1c943de87110f06 0x1aca388c7cf0f92) (w 0x24ec2e946b38c42 0x20462fa85389017 0x9542214813887e 0x23ca465c321063a)) (q (w 0x7d414b48d988b2 0x23ce0fc867b0c26 0x1a1204bc087012d 0x23b4342493b8b52) (w 0x25663de87d691db 0x259e31084650c89 0x18c42a985110a9d 0x188c34c88d8936b)))) (q (q (q (w 0x252e4a5878291b3 0x137c22349bb8cce 0x104c26d844693bb 0x280e20a844c93e7) (w 0x1d52502c5ef0cc9 0x226c2104755941e 0x1dec3c9489b90ae 0x1e2a29fc75d0a7e)) (q (w 0x15ec29d866711ae 0x15ac323475d8a1e 0x64c14b48d788da 0x170a50bc1df04ee) (w 0x16d43654a19879a 0x23bc29c4a1b8b66 0x157c3234a1d8ba6 0x1e9a510c46d143f))) (q (q (w 0x14ec3c785d30f7a 0x16a43ae47a78af6 0x16a43d3475d8c9e 0x217c2e947a78a1e) (w 0x28962d485389447 0x10ea513c5a90ba5 0x14e229fc5a90a7e 0xfbc2854a298bde)) (q (w 0x270c3354a2b8976 0x19ae1938585084a 0x14723c1c7bd0f05 0x15e433d4917922e) (w 0x25664ac878e945b 0xbfa476c64f11d9 0x28be18e832304c6 0x14223c8c7ab0f21)))))))) (q (q (q (q (q (q (q (w 0x12f42854a3189c2 0x136c25685069467 0x1e2e507878a946b 0x199a507c06b12c5) (w 0x1eac3c24a378af6 0x1eae30f86468f0b 0xc8251cc6310aa6 0xb7c22182ff0432)) (q (w 0xc8c13082fe9477 0x21c1154a3d863a 0x110c51d82ff04aa 0x19f2115ca3d05be) (w 0x6c14a4a3b897e 0x163c33d4a3f8032 0x242e10d890a9483 0x242a521c03d0a9d))) (q (q (w 0xc8c14c829f04ee 0x242e2658142853f 0x291633288870bb1 0x291e3008617052d) (w 0x292630086170535 0x12525c3a30a15 0x193c52242bd857a 0xb0c17a831c948b)) (q (w 0x293e287853a949b 0xa6a528c35906f9 0x90c3f449ef93de 0x1c943914a53848a) (w 0x1e3e3de878e8e47 0x20ba44dc4031135 0x237252ac7e1048e 0x260c3944a5788da)))) (q (q (q (w 0x16044c1c32d070e 0x98c1914a598af6 0xa7c18e42df85be 0x7f40c9429f85c6) (w 0x18cc4d34a5b803e 0x2ae15f80aa934f 0x250a15fc69514ad 0x18c49e49438546)) (q (w 0x25ae315896a927b 0x1b424fbc62513ed 0x18c451046d18c56 0xbb617688f29443) (w 0x28f2479c25f1289 0x1274335494582ba 0x19ce31486728cd7 0xc02115c15d0455))) (q (q (w 0x1aa400243018c46 0x1a8635080048d53 0x76a002c6a70009 0x1bc40ed46a78dde) (w 0x7ce37c81f283b7 0x9d210bc6fb042d 0x1c0c13a46ef8e02 0x9d638282748de3)) (q (w 0xe1a37cc737070d 0x1cf41c346fb8e72 0x1c0e39f83868e03 0x11fa1c3c741070d) (w 0x1d8c23f47058ec2 0x1cde3d985fa88ff 0x17ea39cc7b50bf5 0x1edc2fd473d8f72))))) (q (q (q (q (w 0x1c163e987048bf7 0x1cda23fc7c708fd 0x1ef439c47378f8e 0x1b563bd86d48e73) (w 0x85a0f9c72503e5 0x1efc35342178e4a 0x1be63df86f88d4f 0x1a82392c7c10ecd)) (q (w 0x1f040ed46a18f82 0x1bee3e086fa83b7 0x1ca236ec7bb0db9 0x1eec39847298f76) (w 0x1bbe3dd86ee8e63 0x1c02002c79f0009 0x1dbc35e47018f3e 0x1b663b786d88d7b))) (q (q (w 0x1cca395c76f0e55 0x1dbc3a247338ede 0x1d063b7876a8e7f 0x1c0a354c76f0d51) (w 0x1c5c38a47038ede 0x1b8638b86e08e2b 0xbb2360c7170d81 0x15b418042ed8c52)) (q (w 0x1c5e0bb88068603 0x1d160bb88fb050d 0x10443b0c3370015 0x9cc13889788ec7) (w 0xa3414481750ecf 0x27bc00d81928ed7 0x1e043a2476f8536 0x1d641434745921a)))) (q (q (q (w 0x1f3c3e486b70f06 0x1dee0bb857b0cce 0x1e7e2d082030cf9 0x10bc21683a70c22) (w 0x1ece25b88770c4e 0x1ed60c482790535 0x15d61fc857506f9 0x17623cfc79f0cf1)) (q (w 0x1541ef81bf12fe 0x1e1428f47b7848e 0xa1c2f787b98e1a 0x17cc2bd81770ef6) (w 0x894047477b8ef6 0x8c14b47bb8436 0x1efe50b82770f7b 0xc74176821b03c6))) (q (q (w 0xcaa14fc29f0646 0x1be40bc82ed8e4e 0x126c1eb851f0a3a 0x17642f786510932) (w 0x21943d48a370cda 0xc4438d871f0f02 0x147a3e0c2450af6 0x1f1e3c08865140a)) (q (w 0x1f4e203840512ed 0x201e2be83db13c9 0x5cc10882b50d95 0x6f4188830f080a) (w 0x1ba438e8421037e 0x1b3c369869d115e 0x7fc2d048fb8212 0x19f414b83ab12ff)))))) (q (q (q (q (q (w 0x2816303860d0cf6 0x243445789370511 0x19f40fc88fe926f 0x1ad44e348ff8cfe) (w 0x66c0ce89788d6b 0xb8c314829e938f 0x8c0ff8192853f 0x19f430982970532)) (q (w 0x1efc14c4a178cfe 0x9540f147bf84ee 0xf6c1c3426184c2 0x3240054a3d87ae) (w 0x1684309868094af 0x296c03e807f053a 0x174252ec6290262 0x1c4c16a4a5f8afa))) (q (q (w 0x91418842d58d4e 0x1394209898694c3 0x1b5c3d749878cb2 0x105407980ae94c7) (w 0x2be064811d04f2 0x1b22532c2610fbd 0xcc533c0eb000a 0x6f405d8a69816a)) (q (w 0x1bb436b8109020e 0x1c0c3cc858c94d7 0x125c26a83868f33 0x29b651e84f909ee) (w 0x13ca537c6c309e5 0x24aa538c491099e 0x21642104a73891e 0x1dcc3b888af10f6)))) (q (q (q (w 0x5bc14e4a7589e6 0x52c40a4a778162 0x29ee2bf85d294f3 0x201a536ca7114d9) (w 0x29dc0df4807892e 0x1b9e373869d0212 0x2a53bc453085d 0x1d942524a7d81ea)) (q (w 0xd4c1bb47658df2 0x2a0606f842e94ff 0x2332541c629098a 0x13941c744c18982) (w 0x2892543c4e7150b 0x146c2ec4a258a1e 0x1ec03380989513 0x2a361f480989517))) (q (q (w 0x2342547c3db09f1 0x12644cc48d181ea 0x2a4640b88231346 0x28da549c57b0a39) (w 0x1c4c1694a958c9e 0x12643e342d38d4e 0xf0427b47138af6 0x2a5e51e83870bae)) (q (w 0x2c48dc0f51235 0x2bc21883371533 0x139c2244a9b81be 0x3d41ab838f153b) (w 0x2a863298668953f 0x2662442c62f1109 0x3cc53e49998af6 0x834107868694fb))))) (q (q (q (q (w 0x50c03e82fe9547 0x2a9e2cb82fe954b 0x162a554c6fb0e85 0xc7a2c5c6f90f2e) (w 0x1a9c37e4aab85fe 0xf8a556c24d0dfb 0xd5422343e39552 0xd3c1c74aa98c6a)) (q (w 0xcac15e872c955f 0x1bbc3794ab1802a 0xb1c55046ef856e 0x2ace01a853c9543) (w 0x83e107820b149d 0x2ad602980bb0211 0xeec55bc3c10a71 0x2ace0198ab29573))) (q (q (w 0x14721c9c3930655 0x2d42524abb8a1e 0x276c380870b0ed2 0xbdc32b8688957b) (w 0x2b061ce851c957f 0x15224f3c62913cd 0x143428f4ac386aa 0x13dc1dc8684958b)) (q (w 0xbdc1864ac789aa 0x2b2e013800a9593 0x1082566c5970325 0x6fa04fc0b5013e) (w 0x22f2567c17900a6 0x40a568c40d08a6 0x27f40df4ad38daa 0x17bc5634ad58212)))) (q (q (q (w 0x2b6612b81e295af 0x1f7a291c16f0a45 0x1a1a56dc82104da 0xb3c4bc4add8cae) (w 0x13cc3ba810692f3 0x111c22684cb01c6 0xc7c55385ec95bf 0x2b261638ac8954f)) (q (w 0x2b8611782390de9 0x2b8e550889d1591 0x66418789650379 0x1c2c16786cb05f2) (w 0x1f3c05a80bb12ae 0xf8c02a8a6b11f6 0xc321f1cae313b6 0x2afc36548a5914a))) (q (q (w 0x7bc041807891f7 0xc44046808b05f2 0x1e638e86c5061e 0x1084081840714cd) (w 0x1dcc457877d0dae 0x196c340408389e6 0x2364f681ba8117 0x14720f7c659071d)) (q (w 0x57455346c59296 0x9b6349826d07fa 0x1a4e229840d1551 0x78a4a5c5a70d09) (w 0x196c2a785490446 0x19fc33e85970c1e 0x156c1aa837c93db 0xf9c1f8838e954f))))))) (q (q (q (q (q (q (w 0x2afe32d867a9553 0x23f2537ca6f10a9 0x16ec2a84ae3891e 0x2b9e327898095cb) (w 0x2ba626a84cf0e05 0x2bae26a84cf13b5 0x13ca576c40d14ed 0xbbc48748b7916e)) (q (w 0x27f4083490f8d1a 0x89c22149fd837a 0x5744a2822b1196 0x8ae24c84f282bb) (w 0x208a221c26315b1 0x2a0c34d48cb8932 0x2b66066800a928b 0xc42577c40d1109))) (q (q (w 0x227418842eb85d6 0xd3c273844695e3 0x2a6e2068a9a95e7 0x78c16d82770539) (w 0xdfc13282591596 0x2c03380db1516 0x1741be425987fa 0x96457ac35704cb)) (q (w 0xfa41be425987fa 0x2974263838f069e 0x2976177806701b6 0x2bde484834106f5) (w 0x2974005835700ba 0x2bc12c869b130e 0x13ac3ef8a9b02a2 0x117431986230362)))) (q (q (q (w 0x3cc00542598c7a 0x2bc577800a8c7b 0x1174206891b08ba 0x88c0d64a5d8c66) (w 0xdf2577c54f0a92 0xffa57cc05d07fa 0xdf21ffc37d1212 0xffe1ff8afb878a)) (q (w 0x2bf61be801d06e9 0xf8a57fc34106e9 0x29c427c8ac707ba 0x193c535877d0fba) (w 0x171c34688230932 0x205c121881d00aa 0x1e430986e687c7 0x2a5c17786c10d02))) (q (q (w 0x12441e085791046 0x175c2ec848f0932 0x1df43d784f709f2 0x20841ef8a6b100e) (w 0x207440b824307c6 0x96402a8623102a 0x334218407994ba 0x15c42758944819b)) (q (w 0x103431986230c8e 0x1082121c07908ba 0xa6212cc4f31162 0x186417783c18f7a) (w 0x1b062b8882087c7 0x18cc31180790c8e 0xec455746e788ba 0x19bc52d836306d2))))) (q (q (q (q (w 0x19cc22686710cb2 0x2c13c80f30c36 0x7fc34043639236 0xbbc14b8193098e) (w 0x3d422484e7071e 0x1054209800b06ae 0xd8e1b186110c32 0x184c1d183a10d01)) (q (w 0xccc51f83c106ee 0x111c272838f05de 0x15fc37b43b195e6 0x29b42e982f705f2) (w 0x1c8c3bc87a3061e 0x19c63ca8793125e 0x14e41a183e30761 0x16a428783630ce2))) (q (q (w 0x6c42898817103e 0x90c275869b0abe 0x188c03c86470ae2 0x1b9c122845d0c66) (w 0xcaa03cc815103a 0x2a4433283990836 0x1e044328acf0a3a 0x1ebc3d2872b0dda)) (q (w 0xb1c2e9819b0dea 0x268c32787a7059e 0x1f0412285a90a1e 0x2074410881f1046) (w 0x193c46a4243902a 0x157c2b8824286c7 0x188c31980790c82 0x1cc41a5424388ba)))) (q (q (q (w 0x271a1d8c4d515d6 0x1ddc05a87a914f6 0x3457184f30106 0x184420a80f50016) (w 0x28941a184470892 0xbdc3388a4f033a 0x20e12285a9123e 0x123c17780db0255)) (q (w 0xddc1f987de87c7 0xf8c56f804b00aa 0x3cc005838f0666 0x246c22681350272) (w 0x28b209ac4e709ca 0xc440da851f0586 0x1dcc3918a6b0f02 0x184457184f30efa))) (q (q (w 0x6741d88083026a 0x201c5128a4f0686 0x143c54d88170ce2 0x208440f82450b52) (w 0x157c2b88815103a 0x188c31980790c82 0x174a03cc24308ba 0x1ea428f8a4f0366)) (q (w 0x4d620a800a8107 0x4e627986c30d09 0x2894527819d0761 0x19941ed87c3125e) (w 0x1264327888910d2 0x208c40b85a91346 0x2a6c40e8821103e 0x157c32286910d2e)))))) (q (q (q (q (q (w 0x188c03c82a50c8e 0x2a2a03cc45d0c66 0x48426483f304c2 0x36c03d8131024e) (w 0x7d404741b585c2 0x21402e8a5b0326 0x2a6430c800b052e 0xb843df80af036a)) (q (w 0x5140d884eb0fbe 0x19143488a5d0292 0x117403c8a79054a 0xa6203cc6230c66) (w 0x20620dac0df05b6 0x2b3414b407980f2 0x181c306867b0782 0xcce1e385c28487))) (q (q (w 0x13da1d8c20f061d 0xdc1a543c19572 0xee41da853887c7 0x8fc18843b98782) (w 0x19c616686668783 0x1622339c21d063d 0x3a22c4c6a70f2e 0x2372361c0050d92)) (q (w 0xf7427a46c988ce 0x1b9e068829887bb 0x1e9e27183e50a11 0x1ef62d4864f1111) (w 0x1efe2d4864f05c9 0x462403c68f117d 0xf2c1af48b180e2 0x22fe31084308797)))) (q (q (q (w 0x202e2bd864f1015 0x46246ac0610015 0x19e206ac06b01aa 0x14943cf48dd8b1e) (w 0x28b63ed868a928b 0x231251fc7a90bad 0x290a462c45b01e2 0x16442964a438076)) (q (w 0x1dc4431843c94bb 0x15ec362866c94d7 0x29ac27946c5859a 0x1874348864494d7) (w 0x29e6077811694db 0x281253dc0ed0015 0xe408c42438486 0x3c40894a918226))) (q (q (w 0x2a6e524852e952f 0x1c9e4fd87270659 0x1b2a433c8670cd9 0x1a241de85b10cae) (w 0x218c43d843b0d16 0x2b3631886429573 0x2b7e2a4810b0a95 0x2722516c9911459)) (q (w 0x1132580c5530a22 0x38456c4b03881a 0x15e41ea85e881c3 0x154c2888ade8bd3) (w 0x16bc3424ad98c62 0x11044558538960b 0x2a4e2878a929157 0x2c1e22e835506e9))))) (q (q (q (q (w 0x16a449d87d10ba1 0x2c26206842a8fa3 0x2c2e2b5845d0c8d 0x10aa50fc45d143d) (w 0x24bc4094b0d866a 0x245c211481390c6 0x2c46287851e961f 0x29aa589c0db14ad)) (q (w 0x2c5624984cd0812 0x11f623b847d0841 0x186a472c2a111c9 0x2b4c3874b178a22) (w 0x2c66166877a95a7 0x2c6e2158025085d 0x1a44b14b1d8c42 0xa6413c8aca92c7))) (q (q (w 0x23e2565c433052a 0x244c14448f98d22 0xfe422b8502963f 0x37419b842c9643) (w 0x14241e481429647 0x1ed631687b4964b 0x2c9e31583350861 0x44a594c1ff0321)) (q (w 0x18d445e4b2b82b2 0x2cb62938432917b 0x2bfa429c62710a5 0xac447b4aff95fa) (w 0x24fe347893e965f 0x112a598c6b70f11 0x2552599c63308aa 0xaac14c415782ae)))) (q (q (q (w 0x1ec4383828892ab 0x2cde1528298966b 0x157c59cc6310c81 0x2cf637281be9677) (w 0x10c259fc9370ead 0x73a5a0c42f074a 0x2caa5a1c16f045a 0x188c4aa4b2b855e)) (q (w 0x2d164ac853892ab 0x2d1e31885590c81 0x10b25a4c5531671 0x1142254b4b896a) (w 0xe9c2d04b4d888e 0x103422a8b4c969f 0xf3c2e14b518c66 0x6ae2a785490356))) (q (q (w 0x11241e28413071d 0x11741be8909089a 0x242601d80430c66 0x18cc22c86950c81) (w 0x2426484854e96a7 0x147628e885f0ba1 0x141a2cec59d0321 0x181c49f485f82aa)) (q (w 0x2cde3118b36927f 0x2d563c9899112d9 0x1302597c473165d 0x103422984c18c4e) (w 0x2d660a489b896af 0x2d6e31380d31425 0xd045aec3e706fd 0x2d8627388d096bf))))))))) (q (q (q (q (q (q (q (q (w 0x19fa46ec62511b9 0x115c4684a4b9496 0x12242414b6389c2 0x12261f785048907) (w 0x10ba5b2c1670a15 0x163c55f4b678822 0x2da610285a2957f 0x2c9a5b5c4ab0919)) (q (w 0x138c2824b6d8822 0x29063128a4096df 0xa2258fcb1f0845 0xb3c4d64b71921a) (w 0x2dce10185a2935b 0x191a5bac4ad0919 0x11743224b778ac2 0x9142eb4b798c66))) (q (q (w 0x2df63d485d496f7 0xd54319890915dd 0x227c34549098abe 0x2e060e4837a96ff) (w 0x1dba5c1c5111211 0x18dc14c476f80ea 0x34c57646378c1a 0xa943214b858c42)) (q (w 0xf1c2f24b878c46 0x5bc2964b898bda 0x2e362de85e49717 0x112a584c3351611) (w 0x2ca42944b8f8826 0x180c30a8b298a5e 0x31e0638b6c9723 0x2e4e30e868d0c85)))) (q (q (q (w 0x2e5606c862f0535 0x45a46bc61f11ad 0x1dbc08a4b9780ea 0x1dbe0fe8190822b) (w 0x4d25ccc2cd0619 0x18d4224844b06ba 0x12f403f8128826b 0x2e7610e85c29737)) (q (w 0x2e7e0c48277052d 0x23825d0c34513fd 0x94c2f248e1849e 0x2e8e33f898d0b76) (w 0x18c4239861d0c8d 0xf3401e835e974b 0x2b425d3c37506fe 0x11944514ad18c6a))) (q (q (w 0x126432788689147 0x27240fd89d29753 0x19e43078bab8a56 0x2eb6346858f11e2) (w 0x14e429e8213033d 0x126432781388a7b 0x78c4c6808a975f 0x2dc05f82bc8117)) (q (w 0x277e24c89de9763 0x2ece1f283ef071d 0x9f25dac2b903c5 0xa22147c0a5051e) (w 0x18ac58447678ece 0x183c174867a9613 0x12d44664bb78c02 0x2ee630a8601119b))))) (q (q (q (q (w 0xbce0ee81e105e5 0x4425ddc3b50699 0x1f5c3444bbd828a 0x119c21747398e72) (w 0x2f062bd851e977f 0x422463c8c70879 0x11b43244bc380aa 0x2f1e2398648978b)) (q (w 0x6344fb4bc98aee 0x10342298b26831b 0x2f3616186809797 0x2712561c5111585) (w 0x132c49d49c58162 0x193c269893a979f 0x282c3068b9497a3 0x2f4e2698684972b))) (q (q (w 0x126443c4bd58c9e 0x69e0d38ae490f3 0x14ac29783a712f9 0x18b416b8b9e92fb) (w 0x3e42204ae58542 0x2f662d38bd497af 0x2f6e0d483590a9d 0x19025eec3a30a51)) (q (w 0x11bc4744bdf88da 0xb0c4954be182ce 0xebc10285a097c7 0x1116237844497cb) (w 0x13c2547c497151d 0x131433e4be789a6 0xd9e058836697d3 0x129204bc251012d)))) (q (q (q (w 0xe542ec44a5872a 0x52c1884beb873a 0x2fbe489842097db 0x1ad2509c0b11425) (w 0xfd42f64bf18932 0x189c53b4bf38b2a 0x12ec5254a77881a 0x48432f861a8977)) (q (w 0x24ea0a0c1410156 0x189c509495992b2 0x292e1d78b689427 0x2cca576c62115d9) (w 0x114c5844b33881a 0x31e23480c688a7 0x2b7a584c4631771 0x18c450f4adf8c62))) (q (q (w 0x2afe3128abe943f 0x2e6a47cc62311f1 0x157c5d24b6982d6 0x2e7e3168b9e9737) (w 0x2e5231bc5fd0c6d 0x15740d34b958556 0x28162fe8a04834f 0x90a0dac62f0369)) (q (w 0x18a450b42438bfa 0x2b2e3178aca942f 0x2e8a5d2c61f1759 0x18242a8455d8aba) (w 0x15945d2454d8a9a 0xdec0128af68aa3 0x2e96031800a9747 0xe1a501c0a11405)))))) (q (q (q (q (q (w 0x263a5d6c491092e 0xb44556498f8a1e 0x18445964bb98592 0x131433e867f13ce) (w 0xe3a596c0df05de 0x71c1b585eb0b7a 0xe9c0c985a10396 0x10cc14c81e3004e)) (q (w 0x196c32c81ff085e 0x279c33f86110c26 0x131406f82ef11fa 0x60414541c78c4e) (w 0x67402781ba8397 0x1084489828c97eb 0x19e433d848f0586 0x296c0aa81309227))) (q (q (w 0x196425988fc94b7 0x2fde2b98b9291fb 0x142a5fcc3a70cfd 0x2cc42904bfb87f6) (w 0x21b442b4bfd8516 0xa9c373486d8206 0x41c04e8ab0854f 0x39421e46e78212)) (q (w 0x30061a2897697ff 0x300e42b843b01ca 0x22bc24e89d7083d 0x544bc4c0590ca) (w 0x22bc210841f0cd2 0x1b1c060497990ca 0x84c2eb40c193f6 0x17c458242138416)))) (q (q (q (w 0x301e3c08716960b 0x51c1e04c098d6e 0x8941008bb48783 0x4fc47381290256) (w 0x13840798134827f 0x15fc36540098012 0x806290851f0736 0x89631a835513e5)) (q (w 0x2ed632a84d70d09 0x1b2a605c7350699 0xc2a606c4d709b2 0x1a0a607c7cf0e46) (w 0xfb41c74c1184e2 0xe5427943ed87ee 0x1a3445043f789ee 0x18c440f48a18c66))) (q (q (w 0x213260ac6471827 0x1da260bc5af0b66 0x12962528c198e02 0x67a561c5551585) (w 0x1d40ea4c1b8dbe 0x17142f34c1d8aee 0x7fc0fa85e6983f 0x1aee4fd86ba9843)) (q (w 0x308e37986dd033d 0x201a612c4d90d15 0x134c53a4c2788b2 0x1334248825894eb) (w 0x1cdc14180c09853 0x5428b809d006a 0x19a4332843b10ae 0x21944b88421083e))))) (q (q (q (q (w 0x2f543ea87d7115e 0x30626984030c9e 0xa2a141c3a517f1 0x80c098451782ee) (w 0xd742a74205840a 0x276a5fcc6350352 0x10b2615c4d1099a 0x35e19b80d708d2)) (q (w 0x141a616c55f0c91 0x1cc41a64c2f8972 0x28408c4c3193b6 0x193c2984c33822e) (w 0x202a61bc87b186b 0x159c2944c398b52 0x30f636b81049877 0x2c2e319861f1615))) (q (q (w 0x2f122c1c5830d95 0x17843d64bc58ad6 0x1eb647582888bc3 0x30fe4c180170519) (w 0x302a0dec0550379 0x15ec2e94c0b857a 0x2836506852a9883 0x4f2621c0430359)) (q (w 0x2a622c0450082 0x1bda051c0250146 0xc2a623c2c50596 0x9cc4e348bb9176) (w 0x12644de4c4984e2 0x15e35d80569897 0xa5a35dc14b061d 0x1b0a14bc5fd0c1a)))) (q (q (q (w 0x11c0d74c4d816e 0x31462d686ca989f 0x293a142c2850621 0x2d6a3c5c9950f16) (w 0xca46014b5b8c16 0x24ea62ac42318a7 0x17cc5034c578be6 0x281e27981390efa)) (q (w 0x14ea62cc4931435 0x1e043c78b110366 0x24bc3c180828367 0x143c3e187c90f96) (w 0x174c18285308107 0x21943d187d9146e 0x15ec3c6892f0f22 0xc4262dc64f0b52))) (q (q (w 0x15f436548b7916e 0x20c3324c5d8afe 0x25d64ba893a98bf 0xa1a630cc5b1449) (w 0x234c1854c6382ee 0x5dc5e04c65986a 0x9c41434bc18a1e 0x2ee65dc8aad18cf)) (q (w 0x31a626a85b30d09 0x12e427084510a09 0x5cc11c81be98d7 0x5e4194852098db) (w 0x2b7617b8adc98df 0x10ea160c4570581 0x299a582c3b5160a 0x18d45614a67813e))))))) (q (q (q (q (q (q (w 0xedc2d785d69587 0x31c61fd8504876f 0x123c2294c7388c6 0x13dc2498a3c98eb) (w 0x39c15e4c7789e6 0xb243334c7981ca 0x31f63658c7b8ca6 0x31fe24983d70d95)) (q (w 0x24ea640c3fb0131 0x28f427b4c838c9e 0x2e660a58b98990b 0x1c0638087690945) (w 0xbdc37a47698732 0x100c6024c8785f2 0x1c2606e87089913 0x24ec645c5ef0a75))) (q (q (w 0xf5c5d64c8d8b52 0x84410a853a991f 0x324e05f870a9923 0x10fa64ac6a9190d) (w 0x325e63c82bd0692 0x107a64ccc871849 0x2ada560c3271582 0x325c1c38c03068a)) (q (w 0x2ade49788630806 0x1ffa64dc4e3071d 0x327626c843b077a 0x199a3b6c76d0945) (w 0x82c0d14c9f8b0e 0xe3a650c1bb037e 0x32962568ca3897a 0x2eb2653c055037d)))) (q (q (q (w 0xdc0dd4ca998f2 0x32b6269881a9957 0x1a120cbc1970a9d 0x32c63408caf8c9a) (w 0x6fa659c6530ccd 0xe643934cb583d6 0x32e60098726996f 0x4141dd80131305)) (q (w 0x47c09d43bb887e 0x215c23e83ba8277 0x100c21084230732 0x9d635482748777) (w 0x11f6165817d0519 0xbea65dc3071261 0x31b464342fb8e2a 0x327e1678c9e8e2b))) (q (q (w 0x2ed41a685350f61 0xd3643d838508f6 0x11ee1a2819b0d95 0x19fc4f385790a45) (w 0xed41de85d08a47 0x8c611886f2997b 0x32fe0b882cb0519 0xe1a626c0bf1899)) (q (w 0x1a2c34483bd0caa 0x330e01a86c29983 0x2052662c3b509ed 0x8cc3794cc785d2) (w 0xe742c6423d847a 0x127424a89da9993 0x8c611d82309997 0x206a11dc4bf1081))))) (q (q (q (q (w 0x15c0dd4ccd897e 0x1c2c37982310416 0x319e1648c668417 0x6e64e3820b0371) (w 0x82e2108cb70845 0x32aa65bc4bf17c1 0xb40dd40318062 0xc6018843f0066)) (q (w 0x1dba5f5cbeb0e01 0x11dc5f5476f803e 0xa043d843b7876e 0x2fae00a89828503) (w 0x642655c60f0a51 0x2743614ccf8b36 0x2a4453d8112813b 0x334e12285d899a3))) (q (q (w 0x9d436f81d9033d 0x224c29d83490d52 0x143c49787b10a1e 0x6142c9852a83b3) (w 0x238418c42758ad2 0x1b7e3d485d28b27 0x1fb246fc5fd11bd 0x335e4028cd5817a)) (q (w 0x19b266cc07b0051 0x17cc143466d859a 0x2a6e2b78a9a99b7 0x337616282cb0de9) (w 0x2032222c1670889 0x19a266fc7f3017a 0x2f43fa4cdb99b6 0x944047480f901e)))) (q (q (q (w 0x4a40988137131a 0x97c0f1407b80f6 0x47c0f1413784a6 0x2634098812b00fa) (w 0x164e08f859284bf 0x122670c0e31135 0x4fa044c1a50112 0x62454d413f823a)) (q (w 0x11fe328847e9537 0x82a237c46f111d 0xca44bb488f802e 0x338e2d685d692ef) (w 0xe1a53dca9114f5 0x29c41fb8c79076a 0x134c07c80bb09ee 0x3396629881c9523))) (q (q (w 0x4ac2c9c2ff0b25 0xeb4133808099cf 0xbfc67381270632 0xa540c181870b26) (w 0x49e0b0881a8103 0x1d3218cc2f50285 0x7521d6c48f0af2 0x624572856f11c2)) (q (w 0x4fe076813e8b27 0xaf23a6c25b05fd 0x11ba470c0b50176 0x143c560446f80ea) (w 0x1c02572c781115e 0x339e1a2893b0caa 0x321c34385cb0615 0x193c166866706c2)))))) (q (q (q (q (q (w 0x33a6551830a8b97 0x67a675c5b10ba5 0xf9c2e24ced8422 0x33c626e838e99df) (w 0xe6400b85190e4d 0x111228cc4230516 0x11b4323444581a2 0x28642a547278aee)) (q (w 0x33d623688ac99e7 0x33de0b384710225 0xa62968a4b0051 0x10ea67cc9e10bad) (w 0x26443bc88571522 0x5942404a918806 0x8540f882d299f7 0x1ffc3348665056a))) (q (q (w 0xb4e327849910aa 0x2e5a51dc68f1475 0x1f341694b9788e6 0x10843a4892310f6) (w 0x158456642d38932 0x33fe0c289f699fb 0x202443c887146d 0x16ec2a5408185c2)) (q (w 0x94c0d281d28b77 0x1c0619387009a03 0x14aa514c5a91451 0x78a681c58f0ad2) (w 0xbbc5cf8a4713ee 0x27de0e881d50432 0x2e7e034805f0015 0xdfa61bcc370f85)))) (q (q (q (w 0xe245af4d058682 0x2bdc0e9804706be 0x1a6c16d818704a6 0x3444a182a70536) (w 0x2e8a153c075088a 0x74414d8219189e 0x11cc03a8577183a 0x188c59786310c1a)) (q (w 0xe241e18d04888b 0xc04153494395ee 0x182430686310c92 0x15dc597807508e6) (w 0xa9e31184370836 0x237a5afc471100d 0x27da60ec0d105de 0x34408a49f78312))) (q (q (w 0x2bdc4a1835f008a 0x18344fb8445030e 0x2cbc03a84731736 0x10dc20d82a70aee) (w 0x318441041158c46 0x61e411881f102a 0x2dda153cc3d0ebd 0x1dfc58844458c62)) (q (w 0x2ec14d81d902de 0x76620180b1016a 0x18c036809b0015 0xc94194837b0e16) (w 0x7644ea8b0f1996 0x16a41a18349068a 0x268c0c3850f0c9e 0x6c4411881d1042))))) (q (q (q (q (w 0x4542bb87ed103e 0x33d434c868f0806 0xafc23687270c1a 0x216a04dc6231442) (w 0x2e7419983890682 0x24f41ac854d043a 0x1fb20c3c0630352 0x2a443e641d9822a)) (q (w 0x268c3e2885b93aa 0x126440e84031042 0x215249ec4d30c9e 0xb1c43d897905f2) (w 0x1dcc3b880e701ca 0x52c1158a6b1302 0x134c32784990806 0x2c417088de9287))) (q (q (w 0x205434b8b8705a6 0x206c269893d1286 0x78a169c4031046 0xa6414a82770306) (w 0x15dc169418385b6 0x192a169c1d90136 0xb6e26883d7068a 0x1aa440f8c1b1919)) (q (w 0x2fdc01581871042 0x60c46f800b0412 0x106c177860511ea 0x188c05885770362) (w 0x60e54887db0f26 0x2d405d881b09a6 0x18c45fb81868c97 0xd0c29e41878aee)))) (q (q (q (w 0xf545d683790dc2 0x108c27b83b9064a 0x218c45787910ee2 0x2ae229ec7570eb6) (w 0x1d240bf858b190e 0xca42118919161e 0x14f45d08c030e06 0x100c61484d3092e)) (q (w 0x9640bfc50f0296 0xac0318187103e 0xbbc30288f50016 0x6c4201841b103a) (w 0x134c33085770c46 0x61e325881b0296 0x23e40b780b10759 0xa5c46f850f0cf6))) (q (q (w 0x190c17188430c0e 0x2104446882919fa 0x2ec0c1453d8c46 0x29d20c1c4d3016a) (w 0x123c18d814505ea 0x281433e826911ca 0xb8c34886430c0e 0x15dc0c18623102a)) (q (w 0x76416981870a7a 0x26e2bb84030136 0x60e295833116e5 0xafc30482970a5e) (w 0x6242bb86230e4e 0x29241b78300830f 0x188c32381891536 0x160a0ecc577124e)))))))) (q (q (q (q (q (q (q (w 0x18340ec42d38b02 0x7660c486230536 0x61c40d89431045 0x1b452b429b8fda) (w 0x1fbc180c59300c6 0xc04414431b83b2 0x181447a8ba48603 0x126441882e10b26)) (q (w 0x1dcc0a4822a8a7b 0x1cc45787df09a6 0x208c40a85930842 0xc0429e80b10806) (w 0xc6c311818703b2 0x45604d81150536 0x1b40058b130f69 0x26c08a89f700c6))) (q (q (w 0x245c20f409b8aee 0xaa404d8804822b 0x61e25f885e8137 0x14b204dc09b1009) (w 0x16ea0ecc5910662 0x33a214dc1e313b2 0x6043b3830185f2 0x1d4c35b828d08fa)) (q (w 0x108c49b871b0faa 0x11c453d8cf68637 0x2c02f8a788a7b 0x53c4b1853d018a) (w 0x8dc675453d88e2 0x1b2c1a3843a8b07 0x9c42c18767181a 0x1a5441043478512)))) (q (q (q (w 0x16ee66a809a8b27 0x11f424a8329068d 0x16ec4ea866b0846 0x1adc43188c10f52) (w 0x1f3c3e187c90f96 0x15ec1668403146e 0x164c1a3c64f0136 0xd1c41045938a7a)) (q (w 0x1a542c982b1068f 0xdfc1e1835e8b27 0xa043a4435f86f6 0x22aa140c4231232) (w 0xe1a2ddc4d9068a 0x164c411460598f2 0x1140054593903a 0x1b5449183ba808b))) (q (q (w 0xeee383870f10c6 0x3bc07689630015 0x192e0aa82b108e2 0x15e421189c30ce1) (w 0x19ae297852b064a 0x4449b86cf0209 0x260c59f4105802e 0x16ec1c38105192e)) (q (w 0x19ac288881f0b52 0xa342fb827302de 0xeec24e84950512 0x4163f68cd7137a) (w 0x100c32788210c96 0x187c2b6851504fe 0x16ee071809b059a 0x412237c2b108dd))))) (q (q (q (q (w 0xb3428a827f0806 0x242c21d41058c9e 0xd0c43182270452 0x152c2a787071432) (w 0x19ac0b781c1051a 0x100c31885111442 0x192e166861f0ada 0x320c2e584d90e05)) (q (w 0x1adc43d871b0f9e 0x24da2e5c707121a 0x1e34335c70b002e 0x10e426c85391996) (w 0x1f543358cca8873 0x10e44ba8c83068a 0x172c144828d0bee 0x554325881f0b52))) (q (q (w 0x394073849d092a 0x41466a87ed137a 0x100c327846f1042 0x26c166861f0ada) (w 0x1a542c981058b76 0x182429744399046 0x1abc42b446f8bfa 0x164e24c84d312ae)) (q (w 0xd43e48c4d0ea1 0xb34201899712ae 0x164e16685930932 0x10e440d80f70136) (w 0x10e621c881a8b77 0x26c2e5cc4b0fd9 0x2e5a21cc5bb0872 0x10e441145bb829e)))) (q (q (q (w 0x2e8c06780448873 0x11cc2bb86a30142 0x218c62a464b80ea 0x42436786cd115e) (w 0x6c424b817f0096 0x21b407384031852 0x52c04d80bd09a6 0x8640d7417f84b2)) (q (w 0x25f20d7c1d503a2 0x16bc36541d58a22 0x127424a86ca8433 0x10e434c88148cd7) (w 0x1d462b687aa8e4f 0x2052393c7271035 0x7540d744398872 0x33ea0d7c61f0316))) (q (q (w 0x17244ea41d58162 0x1264201864f17aa 0x22bc43d877309e2 0x22422e4c4210e92) (w 0x120406780c510fe 0x1fe40b2847300ea 0x15b40d74481855a 0x126420185c8835f)) (q (w 0x75626981d50b93 0x12043f687270872 0x2a3d5c4390d2e 0x3bc0768b9f035e) (w 0x1a5c156841b0c96 0x6be3d587fb0872 0x1fec0d78165172d 0x6be21c82ad0f56)))))) (q (q (q (q (q (w 0x13e22e4c4d30b91 0x2082325c14907be 0x208c3d5c0bd0b92 0x26c21c8697035e) (w 0xfd428541af8e4e 0x13c42d385e88873 0x193c2698bd50cca 0x142c26e8ca28bd3)) (q (w 0x1c9e1fc87a70a12 0x23a23dac4eb1132 0x20544de848f08da 0x5540d7809b0f6a) (w 0x158432447b59046 0x1fb4158853c90ff 0xd1e07b83468a7b 0x2072446c1210251))) (q (q (w 0x1ed440a8347020a 0x2f22082c8230a7a 0x1ed63f683478562 0x6bc2c983470fe5) (w 0x312c40d45938136 0x41404d85931123 0x164e269889a820b 0x5fa082c1051029)) (q (w 0x26c05e840309a6 0x414411417f8296 0x6bc44c88ac820b 0x17a2472c105055a) (w 0x158442645e984d2 0x126406048f58ae6 0x2b7c47cc5a70183 0xd1c3fb8cfd0c02)))) (q (q (q (w 0x302485c2ad0aee 0xdcc47940c18b52 0x9a447c85eb139e 0x239445685770a2a) (w 0x23ce0d78105055a 0xd1c47980c10ff1 0x4140d788e51216 0xab413489b08183)) (q (w 0x206a472c105035e 0xab40d788f399ea 0x6bc2f448f9820a 0x1dcc3a4887b020a) (w 0x108449187cd115e 0x30405e88f90932 0x23e2485c09b0806 0x242c04d80c10f56))) (q (q (w 0x242e1a387f48183 0x2264485856d0c91 0x30408282ad035e 0x12040ea87ec8183) (w 0x30606088e5020a 0x1d2443d85e90f55 0x248c3e688af0ee6 0x100c05e84990842)) (q (w 0x6bc04d80c111f2 0x3002060c823020a 0xf7c2eb41058692 0x82c00b8422835f) (w 0x75648688af0516 0x12060a68249061d 0x22bc21187010841 0x1c0619389768bd3))))) (q (q (q (q (w 0x94612e825103c5 0xf7c0a688b90901 0x1bdc6148c8484bb 0x120620182cb060e) (w 0x17dc2f982810635 0xc6e13987010503 0xe1c379857d0b05 0x1adc0e582bd0e16)) (q (w 0x2c7c3a982cb058a 0x32a22c1c7010846 0x100c21184210652 0x1eae11b85d88e03) (w 0x128c2d787411931 0xf8454444a38ed2 0xc1c184873f051a 0xe1432a8689190e))) (q (q (w 0x11f421183270946 0x1adc45787a90fb6 0x1d5c3ad8991028e 0x215c44d886d0ebe) (w 0x2f406086610806 0x1e942c143098136 0x1db22c1c31b0bd2 0x108c210832918f2)) (q (w 0x175a2f4c0bd0806 0xa245828c25060a 0x1adc431887b0f52 0x17a43a987490e9e) (w 0x39c2c185af0702 0x198405e830901ca 0xc16201809b0182 0xefc0d08237042d)))) (q (q (q (w 0x10ec60186f5190e 0x1adc4b886db08fa 0x1f743eb86a10d52 0x9c414086850652) (w 0xe042d783050be6 0x19840d884030b06 0x39404d80bd0182 0x1ce20d0c30901ce)) (q (w 0x108423e8519190e 0x85e21183290d52 0x1c1c431834d0875 0xca463c8735042e) (w 0x2f420184230842 0x85e32a80e701ca 0x11f40e58c950d11 0x1d4c3a486b710f6))) (q (q (w 0x39c07280bd042e 0x51c1f042178caa 0x8dc2d8891f1272 0x1ee2182c6f5190e) (w 0xc1423e817d0afe 0xca463c86a90e8e 0x85c2fb82710502 0x39c0d083850706)) (q (w 0x2f4201830901ca 0xb2c3d641a18136 0xe643b484a30b5e 0x264445787db0846) (w 0x215c44d83bb0eae 0x13ca10bc0bd0806 0x1adc3b981cb1952 0x2f43808753115e))))))) (q (q (q (q (q (q (w 0x8d448f42818296 0x146c3d586f4846b 0x27c421186a9058a 0x1ea423e81cb0512) (w 0x1dcc3bb86b7115e 0xa041eb84f70efa 0x3940a580bd0806 0x39465c428181ce)) (q (w 0x4dc5c6430581ce 0x2e2216ec2dd131a 0x163c16e8abf026e 0x227c34241378ad2) (w 0x17cc18d85af07ae 0x39c2018c290502 0x2f40a584d310da 0x24dc447828c8503))) (q (q (w 0x1c6c16ec90d115e 0x32ac33c43098622 0xc6e31285990662 0x206a1a6c48f04b1) (w 0xeee06083818d1e 0x5344dc43bf89a6 0x335c05886a28947 0x208228cc09b04fe)) (q (w 0x1ea28dc0c10d1a 0x2e5c0378881019e 0x1fb43ef82b1029e 0x123c060851b0946) (w 0x218c3b883bb1136 0x205428c83bf10ae 0x128a037c0c10d22 0x1ee1ef824919f2)))) (q (q (q (w 0x38c3f682b10b75 0x33b4481406f80de 0xf5c3708c31191a 0x27fc27b83f7147a) (w 0x218c497887b0ee6 0x12022b4c749115e 0x1df4162893105f2 0x1b5c16e81d510f6)) (q (w 0x4c08486cf0d9a 0xa042b484230416 0x146c2018c290362 0x52c43680e501ce) (w 0xeec1df806f017a 0x2324060406f8136 0x26344f6406f80de 0x1bc3da41a7834e))) (q (q (w 0x340c5f983408777 0x2bf41ba81c9039a 0x206a1dfc3f90aea 0x207c318851b97be) (w 0x61a2ddc8f50aeb 0x28422f4c46d0996 0xc941bf8ba7039a 0x10ec3ab88af0846)) (q (w 0x18241df83430bd2 0x15cc1fc846d0c82 0x14cc410881b11e6 0x100c21b841b0b76) (w 0x30428c806f0c3a 0x2b1c161899c839b 0x1dc43ed867d0e02 0x264432c86b7115e))))) (q (q (q (q (w 0xe3c3af875710c6 0x69c1a1835112da 0x15742c78595103a 0x123c436861d0c62) (w 0x15cc20184d304b2 0xc6c0f788dc834f 0x207c0bf881d026e 0x123c3308573034e)) (q (w 0x1bc3da814b04b2 0x14640e684d30182 0x4de41084030136 0x61a0bfc5770ae9) (w 0x1bc265881b08da 0x1f6c5da41a78182 0x73642b82171322 0x2c7a0f7cb8108dd))) (q (q (w 0xbe42f98c230596 0x3234481893b05ee 0x108c3a4892f10f6 0x17cc0ea8756842f) (w 0x7bc1a189750876 0x3940738217064a 0x15dc40e8641039a 0x206c47981a108da)) (q (w 0x1ed40bf85a9034e 0x198404d81b10806 0x146403780c10c3a 0x218c500417f826e) (w 0x4240e086cd136a 0x144419283050a5e 0x15a467e881d0846 0x6c42bb881f0502)))) (q (q (q (w 0x30a403780c10c3a 0x96424b886d01ce 0x134c09b83bb0296 0x5fc201809b0a32) (w 0x75443d8c568183 0xc1408486cf0d9a 0x125c06082170502 0x21b412c80e501ce)) (q (w 0x5fc26983bb0296 0x146404d81b10806 0x263433e409b826e 0x17444f084f68183) (w 0x5fe17f831c826f 0x54c4d8874d0639 0x2b7a0d0c81505d2 0xab440a41a79296))) (q (q (w 0x10ea0d0c06f0342 0x230c21041cd9322 0x267a0f7c17703ab 0x123c20e867f0af2) (w 0x18c42af898a842f 0xf3c1e8813c8777 0x25a44da413d8b7e 0x170c11182270452)) (q (w 0x1cdc32a81048453 0x215c455875715ca 0x25d21dfc50f0806 0x14662f98273020a) (w 0x207a2aecacd103d 0x283c44045698776 0x5942398b2b0aeb 0x2c43f68595855e)))))) (q (q (q (q (q (w 0x206c6638a3a8b77 0x206a2f4c61d0c0e 0x3382351c5e916be 0x18447f8117091e) (w 0xc74239800b0436 0x25240b280cf018a 0x1654157861d198e 0x195c23d416589a6)) (q (w 0x16562b5881c88f7 0x1a8c2dd81650fd9 0x59640a87ed055e 0x16ee4b68bb50209) (w 0x592114c13d0451 0xaac5cd41659192 0x9c436e82308d47 0x1ba44f88ca1037e))) (q (q (w 0x39c36786d3121a 0x52402a886d0212 0x5244e84231817a 0x274c13185ec8dc3) (w 0x14444e4852b06d6 0x157c348861d0b1e 0x5dc11887de84c7 0x2014663881d04da)) (q (w 0x157c29984d302ca 0x20840d087fd04c6 0x1f6c657867c8463 0x215c44d8991091e) (w 0x1c5c2e784f084c7 0x1adc3c28773037e 0x1d4c3a788af0dda 0x2f4503842101fa)))) (q (q (q (w 0x30243ea436b82ee 0x19342bc86850fba 0xdac247867d0cfe 0x2f4269840304c6) (w 0x2edc1d6867c86d7 0x169c56f860f0a1a 0x1874201817706d6 0xc621d6c0bd0d22)) (q (w 0x2bbc34581ab007e 0x1d241a1887b136a 0x134c201842112de 0x6ae56c85a70a22) (w 0x166c17f867303c5 0x123c33e867f0cb6 0x169c13180e30356 0x331c1d6881d15b2))) (q (q (w 0x18743fe84d3017a 0x171c0d081650d22 0x18743208231100a 0x54c348855f170e) (w 0x8c60a48bc28357 0x108a131c3fd0bd9 0x22bc431855119ca 0x1b34247849701ce)) (q (w 0x30a412c886d0d9e 0x9b43ef81490462 0x8c2136c7fd0806 0xc660a489b90eea) (w 0x66c32b82fb1479 0x24ec4818bb509e2 0x24bc43d8773191a 0x100c2108749115e))))) (q (q (q (q (w 0x2aaa17dc5a909a6 0x19fc32d859b14ca 0xc6417d848f0cfa 0x331c2d4836b103a) (w 0xbee26980bd02a6 0xbec410857104d9 0x68440f87fd198e 0x6ac05e827f09a6)) (q (w 0xdae30e81650d22 0xeb64028571170d 0x143c6378ac10b75 0x1e04431887b0b52) (w 0x207c4108595115e 0x13cc07287730ee2 0x285c0a2848f14d6 0xb8c5c3856b053e))) (q (q (w 0xeb42018805054a 0xdac3fe869109a6 0x6ae0b281a10356 0x206a1b5c5f71231) (w 0xa9c42b43ad88da 0x6fc36e823c854f 0x187428d45519942 0x2f7a28dc55f0d22)) (q (w 0xfec3ef459b8abe 0x12c02a834306ee 0x14221bbc2a71156 0x1543ef83fb19e2) (w 0x9c411e45098f4e 0x1bb435b81bf13e2 0x300c23a838e8b77 0x1e9c28485bb0ebe)))) (q (q (q (w 0x39438581271456 0xc9c194837701ce 0x143c2d48919064a 0x207c2ca882102ee) (w 0x11b405e86910806 0xe3a1bbc5711036 0x142628387a70956 0xddc26581271456)) (q (w 0x1a4430e846d0c82 0xdde3fe851b1036 0x2e1c2b58153053d 0xa7e348880d054a) (w 0x29b428dc2a51009 0x6ac1bb829f08da 0x20820d5c1650342 0x134c17d8cc704da))) (q (q (w 0x1ff440f80bd04fe 0x18740b286910c62 0x2082136c1a10356 0x15c4136429f85f6) (w 0x18c440f87fd053e 0x59434881ab0342 0x5743ef426d8c3a 0x2c452088210632)) (q (w 0xa941718b370486 0x18343038691100a 0x6ac0b281a109a6 0x5760d087fd04da) (w 0x5760ae85e90355 0x1d3c35b87850e2d 0x15e438b41658ea6 0x1d5c33f86b70f02)))))))))) (q (q (q (w 0x226c21e848f0ebe 0x59421041a18806 0x5760ae88148357 0xb0c3af86b70519) (w 0x6860bb81a110ae 0x15fc5278271138d 0x1d240b2892f0f62 0x2f8c38b42438a1e)) (q (w 0x15ac5ef426d851a 0x13c1eb8abc853f 0x29ac27b8a8f14e2 0x1b5c05d8403020e) (w 0x215c43187710ebe 0x120c5b542e389a6 0x16e42a642fb89ba 0x120e039809686ef))) (q (q (w 0x72a2ddc5b90bd5 0x4c22f4c0bf17de 0x14bc294801f0cea 0x196e65e8c30803f) (w 0x2fc194836b0bd1 0xce4067801e8bd3 0x184087401f8c4a 0x14a4667852e821f)) (q (w 0x63c29746738c4a 0x10c2a7468b8672 0x24bc43d8c8c8087 0x108453987168e73) (w 0x1c5e48688af0f02 0x3a3c9e90519 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(4,1040455223477985427),(15,5213205735924504865724674262376581),(20,5111761501465224958596606862622853),(24,103374078441400680801665031),(33,74357498236005667501695111),(34,109411541598340),(43,885524789128048197636),(55,141298586280021),(60,8412530502476195242009),(61,4169459609949992132625),(64,7121271974300468117652),(65,115154353777909426801123369),(68,7305698876042572267655),(69,9335151509363248971948),(70,1607807609510068232),(74,7674638263316085088398),(75,7674633757517434462344),(77,92914571714625),(78,108099036849946628),(79,12544200348019135275027),(81,108312298430598),(85,12081062043),(87,14429888659),(96,9445872513900345000110),(99,125908376821907),(102,73752444949314404689027219),(106,7969822201690503454853),(107,120960574496901),(112,117110136283270),(130,31133160660864922755940356),(133,127006949040225),(135,6789122479188201341063),(138,32644723813301223768604740),(145,1126021967399051411),(147,12953329760),(154,8523395679932774531204),(155,34156213174251582665654304),(156,4501501003276764282912),(157,855786744276238478),(158,8818584112559427944598),(159,8191345248616261517459),(160,76171403532808471092560027),(171,972861642219094161),(174,139094060081216),(178,12581165902558564524052),(191,9445602263833815384224),(193,5111771407403501709985382514794660),(195,1153060607929073880),(198,9335097462319832539309),(203,9076843046387410583591),(208,42540427564839332708063147832373329940),(211,115460976102903054340989022),(213,267425577257171169379289997332),(215,13577312605487772336145),(217,8539926918379562255679575762018345),(218,959367887847833774),(220,49183525075845407673409557432591499268),(222,10920688686960707051537),(225,101716705206406),(227,1153060608130326709),(229,11363649242107861958661),(230,1932095923027591238),(234,27808430166953311500271636),(236,1085495068914720932),(237,216057927548972),(247,250091696365813768841123405844),(249,130870204740245898366582796),(256,7220817623877866079342033702862884),(258,1067474069577007252),(261,841829452995864751357164568580),(263,1612345298225864751),(265,1657386790648406055),(267,59155838735741774290433435736448770069),(268,34156249986663389503799340),(274,1040455223679320279),(276,4868370110039095013973313065320598),(277,12987070831177568526368),(280,10330613552982870097937),(282,33248928320056223494045713),(285,1139536064882180192),(286,1783487578738401321),(289,3802443132922105424166524976046228689586896900),(296,102266461036689),(300,29319919527918515347783700),(302,4169401061503622692881),(303,9335043388883304874129),(304,106115355779217),(305,9445818463007429492881),(306,8560262142083242008711),(310,59156893428488453847937601113900220436),(314,9003096601389706879145),(320,279804977834501421714704343065),(321,1153060606586691772),(322,96716463884617087231197205),(327,102266997989525),(330,846777897163456660),(331,1112492474403037348),(333,609139345669368582630597296297),(335,1153056760913502433),(339,28412966877232324765974536),(349,9298023808193998979227),(350,224851335888900),(351,16175079608),(352,1013430876867526816),(361,37783101318059662709833774),(362,4575067281746565644332),(364,12953559214),(365,34155954870289456265691158),(366,8458012418423302845925057982775302),(367,77380144655275690485457056),(369,20605326087138073562838464697930530837),(370,4501514521223411515440),(373,37782916774043986845630496),(374,1747442840008957956),(377,1135012671898681519),(381,633901773896590793225606414496),(383,12953575596),(384,14094753691269427855407),(386,30226355566146061338861577),(388,136127071479149137956886385403760730062854),(396,34155733495824480477544465),(397,9445872504003733717197),(409,131957436063918),(419,17181253785),(422,66796730625443661275725844),(431,70126184012817578937352326),(432,14020088513050473570349),(433,37783101291024319976439840),(435,990910679572062229),(437,30528513261094473547677716),(443,8892375605649039999142),(448,17249050720),(451,224306412503116),(457,1459212464192790532),(470,1777760),(472,886461785994385625646570528800),(475,111225750706035704868872240),(476,108211847827261846859669536),(477,140753864810649),(479,18278974280324070277005075244021596164),(480,11806208974138261053457),(485,1035950524204638342),(492,945823066384058867567972327468),(494,106389051217826614702506001),(497,1468220762757849127),(502,123709689569425),(507,1585320401457225760),(511,594281344819665946943039864968),(523,1860047126156558406),(534,990910679573102740),(538,9261364524272049627284),(540,77380144799410672119685280),(545,132504104681649),(546,1099005317168431273),(548,999917878962077846),(551,9002984002601855647877),(553,125908847091925),(567,1112516666678870180),(573,2494991424101289267592730316709927),(574,11363649248705133256724),(575,126035128804232467466305562),(576,32154296145428759739743264644879573253961833365524),(577,936844941103202449),(578,11806208974137992675345),(580,8302034753247350726816),(593,12987016787982039916561),(594,37480131907821365780660300),(605,77380587521266241387331744),(608,1139529467276443853),(644,77380587521269540660543648),(651,11363649242107862130708),(652,18777434761411044253515567910713974788),(653,12953526324),(654,34156213174253781957345348),(657,7221171720672784290419942993207364),(662,1062977070777794724),(664,1720442135448969278),(670,15100878872),(671,34155954856778657585217574),(673,1661854653530554376),(674,4501514520122959978537),(675,1153060608667197628),(678,1071984270166769830),(680,732894659174746258372007362566),(686,1153055660596199526),(692,140753864171622),(698,972878685320454295),(705,11327897818908243393921951372497924862412704595974),(708,33853944789819433645621292),(709,37480832969667857997201452),(713,3579082729299831341076),(714,1908836),(717,1153056760913518817),(718,71637304344289428509073540),(731,1108013066178961561),(733,77380144830941916288377008),(740,4612194978517433884692),(741,5608373201693143736373),(752,1661881595122647120),(756,30528771529030001079123973),(765,1927607717301207090),(770,27204041026120535947534340),(795,1112508417590075540),(796,19647258394216945212899348),(798,118207634522244),(804,140753059381432),(805,12987016787981905371153),(813,911158025053400132166319923206),(821,37782363340203724858834988),(822,14020088505352482988085),(824,14020088513050138124341),(825,626467786025566774630070681732),(831,1153060608667254972),(833,11363577188362316300313),(837,9003056068993060610181),(841,127008492937429),(846,3449113),(847,2629913),(848,216055242866692),(849,139103724544153),(850,1153056760913526997),(851,213858904293420),(852,222652312633348),(853,3318039),(854,1724931989905834064),(855,3121495),(856,15385147558008749203476),(857,135255501217976),(858,4612100396326377136148),(859,3547445),(860,3579082729299630407712),(861,11806353092076257017881),(862,3318025),(864,1908848),(865,108099036648620036),(866,309519165702432888233877053493),(868,140753663336632),(869,3320765255823988736044),(872,8560320698775009263749),(874,3514649),(875,3547417),(876,3318043),(878,3252519),(879,1914091971422289968),(880,10330613552982870114321),(883,693271812246240726328182636550),(884,3481897),(886,3547433),(887,2324523968508660645906),(888,1801471740275482642),(889,217707194990636),(890,222105241501740),(891,224854020571180),(892,213861052039244),(893,216060075294796),(894,167679415926828),(896,6896269358449164832930028966830100),(897,222657145061452),(898,124826092304153396034289690),(900,1031445275444158597),(901,218254266122244),(904,14056905428455328612372),(905,126035128889805808591347748),(906,122112428708468483420397576),(907,69291202203601757821288934124799991828),(913,3547457),(914,3219805),(915,1153054010859258016),(916,3252549),(917,3318085),(920,3252551),(921,3318087),(923,1878068121400131634),(924,1860048775423967270),(925,10330415389651463372805),(926,1945622115810689074),(927,3318097),(928,3318109),(930,15385039458423552778281),(931,1265544484197007380),(933,1878051627853299732),(936,1108011416911544489),(938,2810153),(940,1603340847750209572),(942,4612194981816908087334),(944,117111210000518),(945,117112149942406),(946,4575211414528975290444),(947,762589200042650530362150666244),(949,762589200042650530363560067078),(951,98967322140813),(954,2892057),(956,3514721),(957,4612194980714644938793),(960,3416421),(961,3449189),(962,3481957),(965,33249260523574189116170278),(967,3449191),(968,3481959),(972,37480722248671019093557292),(974,7121298999747529801873),(975,633901773896676373164203933900),(976,1108013065977536665),(979,1153045214162182304),(980,3481969),(984,1860053722890649650),(985,633901773527669425848832401556),(987,34156139337704901708029969),(988,1391671665264181284),(989,7047444454062500708488),(990,4612194984565821636688),(991,4612194984565821653040),(992,309519165702428369790305640480),(994,14020088513050473963612),(995,15385147566807594008612),(1000,4501514520123564343376),(1001,3136320334185749331972),(1013,101709120864280),(1023,210015110414430),(1027,1139545960756215992),(1029,4612194985665198800944),(1031,8412526029114077519893),(1032,1612349146651058246),(1033,15237506057473788264470),(1059,141295566454848),(1064,12618036870511105556559),(1065,1139548160517644476),(1066,210015110283326),(1067,1540282755446382614),(1068,210013029818430),(1069,518611098849665753642605985491889563516953),(1070,10268852361),(1071,1153045214564942040),(1072,28412966809682178847457288),(1073,3383639),(1074,3416445),(1075,37782916796576829731733536),(1076,37783433354953239219109920),(1077,37783433323428041827393568),(1078,28412966877236173258014740),(1079,1265563178176757782),(1080,1540282755446104086),(1081,117107988676740),(1082,1318928),(1083,77380587570808037050065044),(1084,12544348973408069525524),(1085,3383679),(1086,3137917),(1087,1153048512696877225),(1088,10268893316),(1089,84122774151309),(1090,972894631594729605),(1091,13614260143428863828028),(1092,37783433377478385121067088),(1093,194071185047614),(1094,990912325283381388),(1096,8264704341708907126809),(1097,1612349146651205702),(1098,119309091897396),(1099,14563311640),(1100,14563409944),(1101,3468402264857574031380),(1102,3121473),(1104,1139543212446908631),(1105,1153056760108163285),(1106,4501428928088392564768),(1107,3121461),(1108,1855536379099480096),(1110,140751985377449),(1111,3416405),(1112,7969822190145161560209),(1113,9003074083391570215081),(1114,1711436584052031539),(1115,29319919527907518755242016),(1117,1391648023146627120),(1118,1040450275608510614),(1119,972894631594852500),(1120,3449173),(1122,1108009217821393049),(1123,14094852763866106617878),(1125,138544975421525),(1126,9003024536647971258573),(1127,29319919473864323226796064),(1128,122060287959175),(1129,3137857),(1130,84122438541444),(1131,135255299989688),(1132,1013428126611865781),(1133,1445688469291827220),(1135,1112492474403037332),(1136,1842018978516606982),(1137,990910679573176468),(1139,999883789940473998),(1140,9445818456959310561440),(1141,210014103650355),(1142,4612194985664729186352),(1143,3023207),(1144,9445872508951536042172),(1147,1108019663248752809),(1149,945814603091556729632995000364),(1150,140754468692149),(1151,77380587606836832189685934),(1152,972861642219094152),(1153,1720437186975481918),(1154,1139529467276443796),(1155,14832804046),(1156,127008761372840),(1158,3416373),(1159,139104395829429),(1160,1531271707766587412),(1161,42540427933790804630471768255534235668),(1162,25692699239112873404039188),(1164,30528992889958886600376340),(1165,1108004270019068039),(1166,10402971780),(1167,4058707070319363227680),(1168,279804976653788186213557207060),(1169,3514709),(1170,9297843613625530097688),(1171,1153056760107802793),(1172,72846340790327503502999688),(1173,1153060607593250925),(1174,1013428677844189334),(1175,3383655),(1176,210013029646387),(1177,10268876934),(1178,16980353230),(1179,15384967400829514850324),(1180,4169459608299785142320),(1181,1720442135448969310),(1183,139104798646453),(1184,77379554463061318557016224),(1186,42540427933790804778730351012907417797),(1187,8892199939422498898056),(1190,37783433282875301464260644),(1191,37783433282875301464145940),(1192,118761551667348),(1193,138555311251631),(1194,846776247694598292),(1195,208915598639164),(1196,1616859344019447902),(1197,12416393268),(1198,12415565848),(1199,2793769),(1200,2531625),(1202,2629929),(1203,1153056759638302904),(1205,1044961022799683748),(1206,1540284404713799750),(1207,3579082729299831734292),(1208,3449175),(1209,3137879),(1210,36876406926329292692013126),(1213,623995533130310267332200071364),(1215,1080994217999302821),(1216,37783433305411993916112928),(1217,3689754181594427990020),(1218,1603349094557589540),(1219,16980336855),(1220,76473561146694288360972484),(1222,16980091054),(1223,13134545706772720951337),(1224,3514711),(1225,140753999036629),(1226,10920927384338698674214),(1227,4612122915425703477313),(1228,1711436585461653596),(1229,76473634987712128990462130),(1231,13134568224770857803817),(1232,29319919527907518889558048),(1233,131956697178221),(1234,19647332235247982129446932),(1235,140753059373269),(1236,37783433354935644281241632),(1237,1153056760913526868),(1238,14020088513050473668653),(1239,1153027619828400288),(1240,140750441873584),(1241,10921269684298993442854),(1242,127008962560166),(1243,97318054715526),(1244,12987016787982039646225),(1245,1607853794636169276),(1246,4612100396326712680473),(1247,2007092),(1248,12416524340),(1250,40546159957512829663820024801894563925),(1251,31131979875570177766735876),(1252,1062977070778040516),(1253,1531274456545517588),(1254,1108019664322494617),(1258,37783433354950489835978772),(1259,14020088513049064480837),(1261,217709342736460),(1262,74357239914028594649227462),(1263,15385147560759206117436),(1265,1589832798117167152),(1266,34156139337732942207516704),(1267,77380587498732848476881044),(1269,89464680070542517336350758),(1271,9002839869819446468756),(1272,11363577184513824161817),(1273,9076811514592278274246),(1274,8117414157133011886213),(1276,27808430166941764950343700),(1277,213856219611140),(1278,14508622639543973983731720),(1279,1540284404713824326),(1281,9076770979995400183955),(1284,4949482415780776796520441406890021),(1285,1108013065977659545),(1286,604186074354943536044875022504),(1287,972878685320454277),(1289,1139529467276443669),(1290,972878684850667668),(1292,131957435981998),(1293,4095641104608263618604),(1294,34156213174254881468891184),(1295,134155922497720),(1296,134155922579640),(1297,1607847196761096240),(1298,1612350795918647366),(1299,1657386792527913008),(1300,1612356294147891270),(1301,9445872500154570481824),(1302,188573626908734),(1303,9445818439364976771232),(1304,9445746394417134698656),(1305,9445746394416664912032),(1306,9445746396066469306528),(1307,14020088513050473963580),(1308,127008962707640),(1310,1837530776884428881),(1311,1914091971422060592),(1312,9445872513900143747260),(1313,9076843046387410083975),(1314,4612194984565083340848),(1315,1022420481855627428),(1317,138554573168781),(1318,9445602261633180622909),(1319,1612349146651205670),(1320,8560329700476370092167),(1321,1080943079768596521),(1322,8855301925678172479529),(1324,37783101318059662709923844),(1325,68917073743762315646640276),(1326,8892375604549394137252),(1327,13577312605488041033805),(1328,11806425149670160670752),(1329,3023129),(1331,841827035181132523794230984708),(1332,25995041243861188786429956),(1333,29319919527919614859411478),(1334,1139545960152047800),(1335,4612122919274463871008),(1336,1585320401255964704),(1339,1139531666433941652),(1340,7969822190145161461895),(1342,14429642884),(1343,7969930302377627287687),(1344,9003002018649834406069),(1345,1139529467276443829),(1346,122609976590540),(1347,14967038156),(1349,936845490254913669),(1350,7637744768020833730696),(1351,12987016787981436035104),(1352,129660873245405478073344021),(1353,13134644792563942072388),(1354,1711436585461653564),(1355,7969961814928219381908),(1356,9076770979996205465732),(1358,972895730905170070),(1359,981903480452644999),(1360,1711436584052072507),(1361,210014908588079),(1362,67102504152482784566427789),(1363,8892371093803612373128),(1364,16175022289),(1366,33852284393686771224117264),(1367,119861197504711),(1368,3099395315889445421062),(1369,1612345298024325127),(1370,10330559509787811454981),(1371,562163585951735069095566423387526620299268),(1372,8376914969170095947767647966838828),(1373,1603340847884836932),(1375,9445872508951535780027),(1377,130857387729111),(1378,1603406269162233892),(1380,1441220604597854240),(1381,544758000333941088814342766726),(1382,1153055660596584632),(1383,10920927381589449711621),(1384,127008023158934),(1385,1391629878721429524),(1386,14508622630536774728974344),(1387,14094897793815267631136),(1388,130857387728993),(1389,106114751266832),(1390,210014103412795),(1391,1071984270166999137),(1392,1819489987478298665),(1393,1153060609606459485),(1394,15385048483766427336781),(1395,4612122919274463854624),(1396,222657614962764),(1397,217709812637772),(1398,120960709206164),(1399,74357498236005667501834374),(1400,1715907196182986784),(1401,1108004270019068111),(1402,8560262145932203794567),(1404,8892375597402098376839),(1405,8560293671679284527240),(1406,1044953874766020741),(1407,70126110225840185393381574),(1408,129757876101316),(1409,9076770979996407218326),(1411,1044962121573073092),(1412,124809670992077),(1413,15369691320),(1414,9003042553245705347282),(1416,1603340847884836900),(1417,12147925126),(1418,4612122917624860639254),(1419,75566940623003906559590578),(1420,4612194980714980483113),(1421,9003002018649834406021),(1422,990910679573217413),(1423,25692699239116721896177684),(1424,9445818456959444811991),(1425,120960776315013),(1426,633893310382795283698187239574),(1427,1031443076219551892),(1428,604184865318429929681886445700),(1430,9445872510600803426485),(1431,135256306163865),(1432,2924853),(1433,122060220833942),(1434,36875853429412795251048468),(1436,1153055660596584664),(1437,140753864810712),(1438,1873523836016951304),(1440,9002984002601856114836),(1441,8560050449806849876005),(1442,1724939137335443526),(1443,1153055661200564440),(1444,1153055660529459416),(1445,8302007727800557535380),(1446,9076798002144061571207),(1447,1080994217999245484),(1448,122060220833927),(1449,1099010815800647895),(1450,1616845598379098182),(1451,139102651064525),(1452,12987016787982039588881),(1453,1139546509908025497),(1454,8892375597402702774408),(1456,118761685901447),(1457,15101255815),(1458,9445746396616225063065),(1459,9003002018649833898131),(1460,1013422626436186257),(1462,1031443076219043987),(1463,8302025743848535875744),(1464,1878034033519509524),(1466,9224385468831423414426),(1468,140753864679608),(1469,13577312605486631624745),(1470,15680241429891399680048),(1471,4058720597062372016160),(1473,127008962699432),(1474,120960709206169),(1477,1062977070777794597),(1479,9076798003793396162710),(1480,70126147096801536703266948),(1481,1139545961830088888),(1482,1044952223686361241),(1484,96718677692073663508422681),(1488,12618036870511105581135),(1489,70126110225840184721842312),(1492,4612172460519766794272),(1493,604186074354943536045479067816),(1494,1837521980522930254),(1495,4612181467719021535264),(1496,1842018980395655174),(1497,15101280465),(1498,210014103625815),(1500,51177813416237631134214154358077292560),(1501,1468229559052197894),(1502,7969682573058819293217),(1503,1098999269653364884),(1504,107599010140683813456879657),(1505,10330361346455935025169),(1506,140752858128568),(1507,140753059119257),(1509,125908511531156),(1510,9335178535360133824573),(1511,1720497661390233703),(1512,14093875484396838723671),(1513,1720442135247593559),(1514,1720443784515035223),(1515,103366625956788304536084501),(1516,1720506457684451415),(1517,9076843046387410346119),(1518,73753035317191154398240964),(1520,1153054010859290777),(1522,131957302001805),(1523,1585320401323090000),(1524,9445872513900344942780),(1525,3689754181594427990037),(1526,11806353092076122800153),(1528,4612122914324513988628),(1530,10920936384940078211079),(1532,8560329705974398263431),(1533,9445746396616224669841),(1534,30528992813381748808515604),(1535,12617996332616565071891),(1537,465523393665058907057361380230751223595012),(1538,15385147574503101579341),(1539,126041880375618785197236244),(1541,3763487110841554223108),(1542,3505273228957730586668),(1543,1715907196317302832),(1544,11363577188362718978073),(1545,2023526),(1546,1099005866924245094),(1547,131956831281231),(1548,191870819483724),(1550,1139546507760279705),(1551,596758434119235748101247860910),(1552,8892402627796626940069),(1553,2140029502325107515398),(1555,1139545960756207800),(1556,29319808824936074953621524),(1557,1783478785128718412),(1558,140752992272568),(1559,9445746397715736731808),(1560,3763541157889266212870),(1561,7969822190145161552008),(1562,1720443784716410942),(1563,1715940185089040446),(1564,4612194981816908103728),(1565,9003096605238199337156),(1567,6247229773136280542346897200160788),(1568,13577366650333441073200),(1569,95668787273879),(1570,8191250690617682165895),(1571,1842007985816510510),(1572,31131795439656287464644612),(1573,4612122914324849532953),(1574,3136185196506557620230),(1576,279808000370424894123485380652),(1577,3813567642067318199992365231652444036218953734),(1580,309518561313305554164793163820),(1581,13245325257006199382081),(1582,34156176249234388490338350),(1583,2535603291982257610035363467460649),(1584,4612194981816908169281),(1585,11363649245956354228265),(1586,37783101291024319976538160),(1587,1387177408666705956),(1588,1720442134777831503),(1589,1013428127954239648),(1590,10920927390935567114248),(1592,8302034753247350358161),(1593,8302034753247149031569),(1594,125908511531101),(1595,123323420671532149682978848),(1596,1842020078028251140),(1597,1711436585125765173),(1598,7707625167041774001019491640000556),(1599,2535581004225219883821356227608620),(1600,8301827554674377588872),(1601,1720443784716410974),(1603,222105711403052),(1604,15385147574503235821645),(1605,1612356293946564646),(1607,15053052124237442752593),(1608,1612345298024652847),(1609,14647097629632178044934),(1610,2398360480549229871108),(1611,1012738319093439253095324467204),(1613,123710025187532),(1614,14094852772111974023247),(1615,14020088513049668362285),(1618,15101305038),(1619,10920688686960572833809),(1622,15033163863),(1624,945862663575195233759448121438),(1625,1711436585125773371),(1626,10920747237604623458312),(1627,1153060609002840217),(1629,14093735846417292222497),(1631,11363487112520941248532),(1632,15054263590886797008958),(1633,319768769226489860),(1634,12986944728737727963168),(1636,13429788191944442880044),(1637,1783494178157273166),(1638,16980353120),(1640,7969822190145161560196),(1641,13577312604387119996969),(1642,83568588398613),(1643,98966247743509),(1644,7231862348606625349765),(1645,114859316620739711664037924),(1646,1819489987679658030),(1647,8264952076524132671509),(1649,13577312601638340788271),(1651,63473152097326167998838627066333200455),(1655,1085498917272559790),(1656,123710025089228),(1657,609139043437913678974176051366),(1660,1589832798251384880),(1662,1153055660529090729),(1663,9335097462319832473769),(1664,72846340749790159054110855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693899,get4 s2693899 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693899 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdda3a6c4e31649 0xcc44c4437786a2 0x16ee1f385ba8e9f 0x1da61dd82b31599) (w 0x1da23b6c4b30cf9 0x1c023d5c15d0606 0x248c3bc896d198a 0x21b4383870f10c6)) (q (w 0x100c0bb80bd051a 0x156c3d5470189a6 0x1c060a587008f57 0x1eae30e868d0f55) (w 0x9623d6c4730565 0x10823dac0bd0296 0x248c0188857013a 0x1dfc3c386ed10c6))) (q (q (w 0x100c26987b50f12 0x207c287851f111f 0x100c0bb81ab017e 0x19f42bc848f103a) (w 0x574346861d0cf6 0x190c3d68640913f 0xc0c44f86070c87 0x1eb6346861d02ba)) (q (w 0x2f43f68cb71035 0x15e424781ab113f 0x1a3430e867b0cfa 0x190c303867d0476) (w 0xc0c20185710f5a 0x1a3430e87ab02ba 0x21ec38a8cc08477 0x31e407d86a90dda)))) (q (q (q (w 0x1df43b880b501ce 0x29ac35c8329064e 0x123c08a84f304b2 0x100c33d867d0af2) (w 0x4560ae814b09a6 0x1466082b70de1 0x31e4572873710f6 0x1dc405a80bb01ce)) (q (w 0x96453586b90ee6 0x134c287840309e6 0x8ee11d8804800b 0x1c342bc87851621) (w 0xade0bb828d1226 0x125c248810512d9 0x100c3bf888f10c6 0x178a378c0b7017e))) (q (q (w 0x1b0a38ac3e70b7a 0x9cc43186e90062 0x2cd4383870d0652 0x100c14681a11232) (w 0x574380817709a6 0x12cc38a838e8f5b 0x2c442bc8679098e 0xadc0bb86f1131a)) (q (w 0x207c20182c302ba 0x1fb423986410c0e 0xb0c346861d0e02 0x1bc640e857102ba) (w 0x100c40f889f056d 0x1bc43218607103a 0x1eac0ae83030ae2 0x8ec161868d0c3a))))) (q (q (q (q (w 0x1d6c3c883b88477 0x2adc60189db0ee2 0x246215bc4030e16 0x125c15b81790652) (w 0x30a412c80e701ca 0xade287840310da 0x2012378c8d31261 0x1d5c629423b8476)) (q (w 0x246461480e7092e 0x52c43687b50e2e 0x5dc0ae8403017a 0x162c58847018a1e) (w 0x75438684910f0a 0xb140dc82730516 0x246419383290596 0x2c420dcc50f02ee))) (q (q (w 0x7543c2848f1256 0x1eb414685f30e1a 0x1e3455988510372 0x1c5c0d086e50eae) (w 0x143c0bb86610806 0x686269815d0e02 0x27401a8b551565 0x18245d58a40813b)) (q (w 0x1a342c786250c0e 0xc0c32141b98aca 0x189434681b902ba 0x6e63fe823b0aca) (w 0x1a2434282f71435 0x1adc65f876a8477 0xbc07285828b17 0x27ac0bb81bf0fe6)))) (q (q (q (w 0x211442082450776 0x10fc26984d909ae 0x57433084030876 0x218c3a986ed0c3a) (w 0x1ed43fa443f8e92 0x6ae20181aa8b07 0x21ec2698cbb04b1 0x1c0620184210e92)) (q (w 0x21144f5855f032d 0x15e433d860f0e02 0x5dc14681d50356 0x1adc37686310c3a) (w 0xd0c20184210ea6 0x134c2c1419782ba 0x10fc0cb88410776 0x18740ae84030842))) (q (q (w 0x10fe1dd880e832f 0x27ac0df802f00ad 0x1ae43af814d0dda 0x91426981770876) (w 0x26543aa843c8b07 0x160c6058037006a 0x1fe235cc4d3048a 0xeec66f47158776)) (q (w 0x10fc38a86b90f23 0x2fc05b838f0766 0x18740ae8403017a 0x2fb43fa47ab8a66) (w 0x212c42083bb048a 0x1c8c35b828d02ee 0x10840cb87530586 0x18740ae84030f56)))))) (q (q (q (q (q (w 0xa3438081d4832f 0x100c21087530d6e 0x1ce45da847a8777 0x21242d483db1276) (w 0x13c41dd81771096 0x1d2443d896f09a6 0x1adc65f88af0ee6 0x57420184210ea6)) (q (w 0x17cc139824288f7 0x5dc2f481d50b52 0x11ec42288411086 0x6fa0eac4030842) (w 0x27402b88570eaa 0x16a42c1807b0692 0x207c2878821048a 0x2dc05f840309a6))) (q (q (w 0x27640d8177017a 0x65c0ea881d02ba 0x6e424784b3098e 0xc0c2af8642832f) (w 0x7560ae86310c3a 0x1b5c4578ab50415 0x69a121c7dd0faa 0x21320d3c60f0c9a)) (q (w 0x24ec32d41a18342 0x1e943ea803112da 0x68438b86e50eae 0x100c26984970922) (w 0x1e942e941a182ee 0x210c12285a90e2e 0x19340d581a1108a 0x100c33f867d0af2)))) (q (q (q (w 0x305c62e41a182ba 0xbdc17c8cd30bae 0x914490830b09de 0x1c343d484911042) (w 0x248c210890d0e36 0x100c0bb828d0e1e 0x28941db8ce68357 0x6ac4228843048a)) (q (w 0x248c2108423064e 0x1c3c497887b0f52 0xb0c14687070e1a 0x198420181770342) (w 0xb920d0c15d0c3a 0x19fc33e85790c9a 0xd435b876a8357 0x25bc44d875302e2))) (q (q (w 0x134c20184210776 0x5c5d0898285cb 0x1bb449b8863037e 0x1ebc3d287a30096) (w 0xebc1d185d30122 0x91433c879f0af2 0x5742d4807b0fca 0x162a1dbc84b09a6)) (q (w 0x1a144ba87dd0692 0x125c24883b70c9a 0x2634104808705ca 0x1f940a881ab0586) (w 0x91426985a900f6 0x68442588411092 0x18740dc840303aa 0xc2043c19702ba))))) (q (q (q (q (w 0x1dfc5d886ed10c6 0x1ae410b8bad0f12 0x100c26981ab0b5e 0x5dc05e80b7017e) (w 0x175a0d0c15d048a 0x1ae41eb85af0bc2 0x215a0eac4d3048a 0x1b943ab8031189a)) (q (w 0xb0c0ea841d0e8a 0x5dc3c884d30342 0x100c299843f0e2a 0x2fc05e861d02ba) (w 0x16a40d54209816e 0x134c0ae82450342 0x6fc25180568343 0x1b943ab87730062))) (q (q (w 0x134c0d082c30e8a 0x2f405b80bf0806 0x206c0ae824502ee 0x187404e841d1042) (w 0x21c104881d02ba 0x166a02bc1b9032e 0x28ac67840878c62 0x2760aa81870f4e)) (q (w 0x2c4202bc05708da 0x138c28141879446 0x1ff20d0c3e5032f 0xa0440e405780ae) (w 0x8620d5c15d1042 0x82612e807b05f2 0xc42eb85af1861 0x218c37487a912da)))) (q (q (q (w 0x2a10bc7070e1a 0x33c0628ba306b2 0x44444181308503 0x8243ef80710502) (w 0x53c16182cb058a 0xa3427782168413 0x85e0bb82451242 0x157c3f684730411)) (q (w 0x14cc10b848f0836 0xeec26984970922 0x100c0ae882102ee 0xbdc10041ab8356) (w 0x218c55c87851742 0x146414587070e1a 0x61c194819b0afe 0x143c2d489190f16))) (q (q (w 0x125c26982450806 0x207c0bb83bb0922 0x20740ae88210356 0x2b3c4af84228357) (w 0x6ac40d42098652 0x6ae02b81b90d1e 0x10f42d78a3f0eb5 0x2ec46268bad147a)) (q (w 0x124426980bd0806 0x1b943ab8030842f 0x1bb44b880308503 0x862018c7dd0fae) (w 0xc434282198b62 0x148416582c50bde 0x85c14087810e8a 0x100c20e84970922))))))) (q (q (q (q (q (q (w 0xc62698177048a 0x15fc1df82710de9 0x61c3548c4d0336 0x160c2d483490f16) (w 0x100c269803103aa 0x5dc05e80b7017e 0x5744108381048a 0x15c0dc81ab103a)) (q (w 0x15e0b188b08063 0x244a018c0310ff9 0xc6c2cc83a51716 0x39c07283088357) (w 0x19e20eac4030c72 0x213210bc599098e 0x19f432681a70476 0xc6e30e82c30596))) (q (q (w 0x1dcc47d8cc512d9 0xb7411782390eae 0x30a4121831b03aa 0x100c3da8497091e) (w 0x52c43680e501ce 0x321a18dc4d302ba 0x1a143448c170e06 0x19340a58243034e)) (q (w 0x75416182cb0cfa 0x125c07380e5048a 0x21b418d8c29091e 0x1874201814b0f6a) (w 0x330a121c15d09a6 0x1e942ea431b82ea 0xe0618482dd09de 0x1ea418884ef0ba9)))) (q (q (q (w 0x25b43af875b0e46 0xe062018381006a 0xeec4b7831b1135 0xb0c33e848f0637) (w 0xc6a1dbc15d09a6 0x16a440f431b89a6 0x16a436f43818702 0xe0421e85690eb6)) (q (w 0xc6c24786790af2 0x134c30e8403076e 0x15a218dc15d048a 0x1d24183887b1206) (w 0x19f4247842104b2 0x134c30e84030586 0x38c480438182ba 0x19cc42b806b0046))) (q (q (w 0x1c1c192886308de 0x9cc1c08289163e 0x190430386090636 0x20843b487ed08e6) (w 0x187418184030486 0x15ac0ae84d30a2a 0x2ad464a42438ffa 0x1b5c3918245061e)) (q (w 0x39c02782a68637 0x181c666867c854f 0xacc5e243818c3a 0x574181881b076f) (w 0xe021ddc0f70486 0xbec1c743818586 0x38c40d874d05f7 0x514185885705ea))))) (q (q (q (q (w 0xb74184871b0eae 0x14fa0a2c15d0806 0x207c16ec19d0692 0x8c0718bbc8613) (w 0x19cc42b83110036 0xc94431871b08de 0xa2458f8707121a 0x914184814504e6)) (q (w 0x6ac30586091042 0xc0c15984030c0e 0x2ce41c0864902ba 0x90c30e856b0c82) (w 0x56c28441458a2a 0xacc0a284cb1036 0x190432486070356 0x187418184030ad6))) (q (q (w 0xeec44c824302ba 0x5160dc80310486 0x6ac0ad87a705f5 0xa7c1db86070c16) (w 0x514400856b08da 0x6e418184030486 0x516018815d0c3a 0x1aa421e8c871459)) (q (w 0x2dc05f8403189a 0xb740d5c4d3017a 0x100c3f685690b52 0x187416584d3017a) (w 0x23ac143424382ba 0x1d7c4c886b70fb6 0x31340d5843d02e2 0xbee26980bd0806)))) (q (q (q (w 0x1fb42b485a905ba 0x90c26980bd0806 0x1ff40ae861d1042 0x68467885068487) (w 0x206c25f8167042e 0x192415986070c3a 0x18742b586410606 0x90c44c824302ba)) (q (w 0xc40dc8145017a 0xc140ba8ad4828b 0xc6c3a984230416 0x75424b80e50596) (w 0x52c3da82a710da 0x75612284d30806 0x28f43bb8cc916f9 0x120461482590f2e))) (q (q (w 0xbe418386a70dee 0xb2c26986610806 0x2b62105c15d058a 0x13bc3a542178452) (w 0x240c49c891f0faa 0x85a114c2450b52 0xc1600f82439102 0x58c114881f0a22)) (q (w 0x100c21b825d0fbe 0x15ac269868f0606 0x2eb412c425d82ba 0x82c18386f70b5e) (w 0xb2c162825d05f2 0x134c28a84030586 0x2832105c15d048a 0x207c33b82f10a22)))))) (q (q (q (q (q (w 0x574201822904ba 0x8a62b584d30c3a 0xc943ef807106f5 0x25b421184a30686) (w 0x1c3c43189230ef2 0x97626984030e0e 0xcb447589370fa9 0x1b2c000872b0b5e)) (q (w 0x32fc144876b190e 0xb9424b849104ba 0x82c11482f705f2 0x15ac26987ed08e6) (w 0x57428a882103aa 0x6347881b0ffa 0x1aa466e85b10355 0x6ae16580b7017e))) (q (q (w 0x15ac347814f0609 0x10dc16e881f0a22 0xb0c0d584d30606 0x2f43f6815d0806) (w 0x16a456c881e8357 0x19dc4e441d58b4e 0x1444121801f0672 0x75417d82dd103e)) (q (w 0x15ac3f6814f0356 0x1a3c1818403086e 0x1ff40ae84d3017a 0x1a3c40d80011042) (w 0x60dc8031028a 0x13cc27b8c79191d 0x1a743bc8103156a 0x41a00fc71d0e42)))) (q (q (q (w 0x32d46434031809e 0x3ec18783110d52 0xb8c39086eb01ce 0x52c54880b50176) (w 0x134c0ae82450cc2 0x60008804828b 0x33720d5c47116c9 0x16ac62841b9846e)) (q (w 0x8a60a688ce8417 0x27d2121c171050d 0x1bc44d2425d819e 0x2b4245841885bb) (w 0x89622b8224815b 0x762171c633184d 0x156c1bb41d98ace 0xbc630f8b4885cb))) (q (q (w 0x31aa17dc62d1659 0x187c14f430582aa 0xc1e316868a853f 0x30a2040c2a10101) (w 0x34042d042a18812 0x10bc1d3836f06da 0x7fc0c9827703c6 0x10cc2938acb000e)) (q (w 0xa6430986810c32 0x37c14a8629098a 0x1b242d0427785de 0x1924292867d0406) (w 0x1194305842b074e 0x259c30384b70cf2 0x71a184c68f0c3a 0x31409f41c785f6))))) (q (q (q (q (w 0x2060a98080818b 0x21a09fc4031805 0x2e4a17dc61d0d1e 0xed4605431b8ae2) (w 0x1de455a89ff09ee 0x1f5c3ed86d712e2 0x13da1b6c4d30fba 0x82463c8a3d13c6)) (q (w 0x1a044108579048a 0x123c57182ef0d1a 0x187420182590542 0x574269814b10da) (w 0x85c18c88748413 0x964571868d1042 0xdb40d38209103a 0xa9c43680e301ca))) (q (q (w 0x206c3f684d30296 0x14cc2af82fb0d46 0x5741818403086e 0x1a341a688f0834f) (w 0x218c09f420985de 0x174c56a87a300a6 0xbe416a81f103d6 0xc4424b849105ee)) (q (w 0x16a400f8259123e 0x19841048821048a 0xadc40e82a70806 0x9fc0ae84d30296) (w 0x1f7a00fc1a7103e 0x20842d4807b00ae 0x34460e831b00af 0x257423984d302ba)))) (q (q (q (w 0x207c13f801f0fda 0x12ec1c7401f834e 0x12fc0aa88fd0342 0x206c1d6868f05de) (w 0x8740f1401f803e 0xa7a03dc5ed0bc6 0x2f1a09fc68f127e 0x63403d41a18556)) (q (w 0x203dc60f07ce 0x15c40d0401f803e 0x7c3fe418d8d1a 0x7c04d815c803f) (w 0x68615887ec803f 0x170a0d3c60f0d01 0x2241be854d0792 0x1261ac81a90092))) (q (q (w 0xa2a044c06106f9 0x26dc2dd41f182ea 0xc32104c55b05ca 0x8241c7421785ba) (w 0xec1bc421d800e 0xd041a882e50412 0x452104c3e7043a 0x2eb428780050c9a)) (q (w 0x31e43fe881d103e 0x160ae814b0176 0x1e1c247841d0a45 0x20742698a9114d6) (w 0x5740a580b10806 0xe3c1d98209000a 0x106c177890f11fa 0x15c4346827f0c3a)))))))) (q (q (q (q (q (q (q (w 0x163c55f807a800b 0x23f4002838f1482 0x15c434682ef121e 0x161d6827f12ba) (w 0x2c418d82ef0c6d 0x5144104005800a 0x1fb4002807b8ffa 0x1600f8001075a)) (q (w 0x64c00d802706fd 0x290433d829d0b2e 0xe3c303860d07ce 0x15c448788fd0c82) (w 0xbbc30e80b10d1a 0x440d87ed00f6 0x207a002c01f000a 0x11cc05884d300ae))) (q (q (w 0x5740c686a30556 0x1400f80011036 0x9e0328110800b 0x12fc1778a5b13cd) (w 0x1400f80b10d1e 0x4fc002401f8002 0x247a000c01f0002 0x322c29840058b62)) (q (w 0x15e3468b46803f 0x60ae809b0001 0x22a032c3490d85 0x8dc37b407b8b42) (w 0x134c548408b8482 0x4fe1f28b6e822b 0x5dc486878104d9 0x5764378102828b)))) (q (q (q (w 0x9cc0728ad30515 0x321c00286f4831b 0x102c072815c800b 0xb14165800482bb) (w 0xa340c087668413 0x11e421d421d88fa 0x9b639987031776 0x10f2104c1b90411)) (q (w 0x1c0c136847901ce 0xa7e4868c0684db 0x228a153cc870619 0xbc0d142b78d1e) (w 0xb2c10881db0db6 0x19643cf402f858a 0x76e67c84f68347 0x84606584111209))) (q (q (w 0x1a9435986910565 0x430e855f102e 0x8c21642d58c62 0x23fa16ec33f0da2) (w 0x302a12ac31f04aa 0x5546394319877a 0xc340dc830e8637 0x86c0f141b9990e)) (q (w 0x18c400089aa8437 0x844005433f8ac2 0xdec1b6c337069b 0x119c0d4810b038a) (w 0xdbe2b086310d66 0x1cc024836d06fd 0x13dc4dc83d50fbe 0x34005436d9042))))) (q (q (q (q (w 0x3610486a90422 0x341888b430519 0x1adc084804b0092 0xdb43be87230dae) (w 0x38c073846706de 0x20842b08001102e 0x36269814b02ba 0xa2415a81eb0009)) (q (w 0x216414585cd04da 0xfdc27b84f3077a 0x231c21e88710882 0x2434431887b0efa) (w 0x40c36786cd0dae 0x1a3441084d3001a 0x206c40a814b067e 0x187416a8533100a))) (q (q (w 0x18c42b082b6800b 0xb540008005102e 0xab43488cfc800b 0xb5430e8005001b) (w 0x1261208c86800b 0x7ae288818b0da1 0xc42136c1fb03c5 0x3372024c30d0092)) (q (w 0x1260dc804903ae 0x143f641b98d52 0x75e1fd837e800b 0x26d215ac631056d) (w 0x79c18842b799e6 0x1aca16ac2cb051a 0x157c352433f8abe 0xdbe348836d8c62)))) (q (q (q (w 0x30631384c50181 0x6e21bbc33b071d 0x2cc05c80e701f2 0xc607380308373) (w 0xe062b082b51035 0x134c21e8401177d 0xed6431861d0702 0xf540a8848304bd)) (q (w 0x1de425184f70fbe 0x20840dc84d30e42 0xed407c88151036 0xad430e800d0162) (w 0x1d8421641b98ac2 0x1aa401584670422 0x2054410814b0092 0x2c40dc87190702))) (q (q (w 0x3400280b30172 0x119c02b41b98c3a 0x205c30e84c50372 0xbc43d941b98002) (w 0x6fa12fc68f08ca 0xd643b14285850a 0x119c1be837f085e 0x290c00542b58abe)) (q (w 0x7430a84110703 0x119c15a842f085a 0xcfa00ec6310abe 0x6e60dc86310566) (w 0x205c0dc861d06dd 0x15c12f41b98002 0xe3a12fc61d08ca 0x103c1978adf078e)))))) (q (q (q (q (q (w 0x10b42af801d0c2a 0x203430e8895120a 0x440484c504be 0x160dc80050162) (w 0xc4418682f715c1 0x48e091838e8373 0x97e39186ed0509 0xa1626b84090879)) (q (w 0x30e4fd86c70185 0x1fb215ac3d70e05 0x2140484005800a 0x1d141b3828c8123) (w 0x6fc4b0828c86cf 0xed6158844486df 0x318a1dbc001102d 0x103c21543bb9176))) (q (q (w 0x24121dec627095e 0x2fa21dfc0b10802 0x1a921e4c62705d2 0x1d1c08443e58ae2) (w 0x107648681ca8833 0x10aa219c325133d 0x2cc4146443f8c22 0x65e1f5819688f7)) (q (w 0x5dc12380551679 0x8bc1874145828a 0x44420888d4845f 0x220423480d7085e) (w 0x71c40240d781ae 0x34c26280d68903 0x8be17c822e81af 0x19f2241c0b10519)))) (q (q (q (w 0x2c9a21fc627087e 0x14c63c448b88d2 0x12ce029873a8947 0x12de2d583451125) (w 0x10ec21e80351861 0x189c0a780d68977 0x131e2d48bb481af 0x135e05c80b30579)) (q (w 0xde2040c0df0101 0x1aa21bcc56f066a 0x15bc4b544e38e76 0xdfc01e83748a13) (w 0x1102291c00b0a33 0x2ffa292c0e70692 0x5ac638440b8816 0x39c1a488128a7f))) (q (q (w 0x15be1238ca68ad3 0x1854305856317b5 0x1a044bf829c8b07 0x149e293829c8b17) (w 0x2182125c6fd0495 0x163e073804f0692 0x162a100c6570401 0x184430c8853074e)) (q (w 0xbbc31f8a83085a 0x189c26280df04ee 0xd542b1854e8b17 0x166e30184468ac7) (w 0x40a2d0c2451439 0x157c2a445bb817a 0xfc42e28c208b9b 0x30a2e2c1dd0712))))) (q (q (q (q (w 0x6b2061c70b1996 0x17562a58549008e 0x217a16bc2d70885 0xb9c33f44438956) (w 0x12ae1a7844685cf 0x28322f1c7811575 0x145a2f4c52b03fa 0x115c25545ef8f72)) (q (w 0x136c22144ab89be 0x166e2fe859a8887 0x40a314c0f1022d 0x3032007c107001e) (w 0x1f5a083c2cf058e 0x16a43df87d50366 0x6ce2bd850f1906 0xe1a121c2d10485))) (q (q (w 0x186422346378926 0xedc40c46398c1a 0x1bdc3cd858c876f 0x18fe1ed8a5e8b1b) (w 0x3192321c5530a5d 0x51c242464d848a 0xe241cf8c1e8caf 0x196e2b98928873f)) (q (w 0x19ce2b2861f1651 0xada33cc571178d 0x12f424442b78aa6 0x19ee05b8c928913) (w 0x19e615786970cf1 0xa0e34882e90505 0xf8e29d83e30a71 0x24343c087590395)))) (q (q (q (w 0x91456a41cb8302 0x58451846818296 0xade31882b68d13 0x16a432788870ba5) (w 0x12a4283468b8af6 0x9240a383108d3b 0x1a960a38bc28d47 0x24b22b1c6350ac5)) (q (w 0x1aa222dc45b01e2 0x170a353c0b50176 0x1ae62a785490446 0x2bba361c45d11ed) (w 0x187c4bd46c78abe 0x18c436346db8ad6 0x1b7e233842a8d8f 0x2d32375c4df1699))) (q (q (w 0x2f744bd46f189b6 0x1a8605986a08dfb 0xec62878c910761 0x2982048c05d0121) (w 0xd4457f4701913a 0x22d463147158abe 0x121238bc90d10ca 0x219466d4485829a)) (q (w 0x2514320471d921a 0x21dc3058611074e 0x1cce313842f085a 0x13e219fc631067d) (w 0xcd45c844f98936 0x5a60b48a8c8e73 0x2e3a39cc739164d 0x17cc51b474589ca))))))) (q (q (q (q (q (q (w 0x1e1435b87cb050e 0x1d1e2bd8b110f12 0x18d42a483cf088d 0xf341e784488e97) (w 0x10e0218aee879f 0x1d3631a835b13b9 0x3323aac50f17f9 0x12d421c40cd8c5e)) (q (w 0x33620880cc8873 0x4c2062c14f0189 0x1d5215dc1290576 0x1a54281475582ee) (w 0x144432143eb87d6 0x13941bb45038c3e 0x1d66258842e8c87 0x1d6e22e85711141))) (q (q (w 0x79e0f481e70519 0x1c523b0c4d315cd 0x173435c8389078e 0x1d8e19d8b4a8b9b) (w 0x1da63458a4d1871 0xb0c17a8c370ccd 0x1da411683230642 0x1b6a17ac64f0af6)) (q (w 0x182430f88cd066a 0x89c0f146db8c16 0x2bac32a893a83c7 0x1bee39787310df6) (w 0x2b5209aca7d0269 0x21fa0bcc1790176 0x80c0f1472f855a 0x78e15c85ed0bd6)))) (q (q (q (w 0x80e24c840304b1 0xdb212cc62107c9 0x91c0de436d8c42 0x1a5c2b28640837b) (w 0x1cc6300890887cb 0x18c456f86010c8d 0xf8e37d83e28ed3 0xb6237dc92f10f6)) (q (w 0x70a12bca2f04ae 0x15262a4854b008e 0x1dde34c846d1859 0x186a056c0ad0281) (w 0x284052844b090e 0x11840788b8e8283 0x103422344878c66 0x1b2a3c8c63308aa))) (q (q (w 0x1e44264479790a2 0xe361d0838d0786 0x14e20abc0f102ad 0x10042fa84470686) (w 0x1554111854e8743 0x170c31a83550a22 0x1f4c20f42238b82 0x2a9404744018176)) (q (w 0x18c1a98378811f 0x13262f187a486f3 0x21ca2e0c8ef0ba1 0x28400545d181ba) (w 0x1232050cb511666 0x2232051c42b0146 0x188436f45e38962 0x2c740508aec8dbf))))) (q (q (q (q (w 0x174a050c40d08aa 0x4a2264c5a90992 0x1054501844d0152 0x200c15887fa8153) (w 0x153c1b285028f23 0x14442b581c50392 0xe7438141c98c62 0x199c33484d9190e)) (q (w 0x1f3c5da87ff0d0e 0x193c38386b710f6 0x153e05c86a086cb 0x7de15c81f70435) (w 0x4ea048c3f30121 0x4ee0a8826105fa 0x128210dc0130655 0x2a130c4a70706))) (q (q (w 0x63c00542fd8da2 0x104c4cd42fd85fa 0xe0e5298a548657 0xfce31583770a51) (w 0xddc1f9859d0a05 0x2c02250c5530a22 0x11fa1d7c3af0752 0xdfa202c405092a)) (q (w 0x129e197847f87e2 0x13a2173c59f05cd 0x2c5a294c3890716 0x1004213459d8c56) (w 0x215410a87fe8803 0x88611081ac842b 0xfe2a683d3007e 0x15a006c61d0019)))) (q (q (q (w 0x155c0f540578c3a 0x109e15288d883d7 0x972243c4e5090d 0x18943a7425d82c6) (w 0x167e156865a8aaf 0xf92312c4130de1 0x188400e43e58c3e 0x196e1ad874a803b)) (q (w 0xe320f1c1f703c5 0x144415b41f7878a 0xe361d3839e856f 0x1b6a1cfc3890e29) (w 0x2cc0c6468788ce 0x12961ca84a4831b 0x17320bcc05302f1 0x7ec09845cd8c62))) (q (q (w 0xaea350c76f0576 0x1082102ca4b040a 0xf0215dc41f17d6 0x322415d43c1859e) (w 0xaa431186c28577 0x25c421e46c38c66 0x24ec09c87d701f2 0xdd2368c4d30b52)) (q (w 0x2b7c1a885bf0666 0xce429745bf8abe 0x24603f80908db7 0x2d4a378c0cb16cd) (w 0x318440e47158aca 0xfb23a5c823102a 0x12fc1f6c50b146a 0x554285474f82d6)))))) (q (q (q (q (q (w 0x1dbe27085068a17 0x19123cdc4db071d 0x137434e42ab8556 0x1a762b88b528c8b) (w 0x154c28882dd0941 0x1286021813c85bb 0xe961ba83a515fd 0x2aba1b5c36b1229)) (q (w 0x4845ba47ab8912 0x1ece29b88c68f5b 0x27320abc45f02ad 0xaf23dac6310abe) (w 0x138409a47b982ea 0x71e2c581c6826b 0x128e08184a30211 0x8e4167858705d5))) (q (q (w 0xe1c51e84f885d7 0x13e663b84d1099a 0x1ffa3e9c7c50659 0x301443d8c9f181a) (w 0x1e8c17c82f710ca 0x193c620880b0f4a 0x303c65947e58806 0xbb23f9c2c705ee)) (q (w 0xd6413242ed8df2 0x6660cc89fc84cb 0x86a400c55f160d 0x2ac437384a30e5a) (w 0x30cc02246e78062 0x14ea022c117141e 0x28ca401c5ad0336 0x187c38a480982aa)))) (q (q (q (w 0x2e4400d896a8e2b 0x2bc464f480b8c2a 0x8ba406c2cf0472 0x8c0ca480f91a6) (w 0x42c0e981d103ea 0xbc2085c5771746 0x100c20f41d18d36 0x327c1ec41d38932)) (q (w 0x9e067802683eb 0x126c27883970cc9 0x47608e8128819f 0x17fc32e82750535) (w 0x115c3d543978a22 0xc7416b832087b3 0xe644eb42d78d2e 0x147c1cd86e6863b))) (q (q (w 0x1bac1c744f18a42 0x5417645218c4a 0x18963108bbe802b 0x24232ec05b0015) (w 0x28a449d415182a2 0x12ee64e84ba8dcf 0x29e233cc6791041 0xb84402406180c2)) (q (w 0xb7c17f82d685c3 0x201441082a50d2e 0x187c2b5864085af 0x113e06e844e85bf) (w 0x21ac09c82d11435 0x134c3278981162a 0x167c10f826c8dd7 0xae40f18373128e))))) (q (q (q (q (w 0x9a445683210646 0x78e2b88697055a 0x2fc210fc697135d 0x95c10f4269817a) (w 0x2f642f5421f8d2e 0x8c43ef8adb07fa 0x1d2436b887b0ffa 0x206405e88790ea6)) (q (w 0x95e0f185710d2e 0x95c136c3b71045 0x8c3394257902e 0x15c419a8b2712d6) (w 0x1824305881d08ce 0x8e13f869704b2 0x6ec06780530209 0x1f3c220840b0812))) (q (q (w 0x218c3d886e90ef2 0x1c1c386870f0d6e 0x263c07f808c8573 0x10c424783250dd6) (w 0x145c63380b1085e 0x143c0bb84d30572 0x90c5dc408d8c9e 0x1bb435b86e1037e)) (q (w 0x1ecc22040ff8dae 0x271a15cc75f0fba 0x90c63380530166 0xae435b80ff0a2e) (w 0xf24411808d0336 0x2360bb84d30606 0x1f7c56d857904c5 0x1b5c3c086e11622)))) (q (q (q (w 0x234438875f0eae 0x98a046c17709a6 0x15e40a487df15b6 0x3fe2878b1109e2) (w 0x3ec02a81e71559 0x14dc2da81bb132a 0x218c43d896d17a6 0x1bb435b80ff0efe)) (q (w 0x3940bb83030dae 0x6ee13885f90be6 0x14dc2f286e91365 0x2f4c2bc86d30b4e) (w 0x1f744b68b1101fe 0x17e40dd875f0f12 0x6ee07281770be6 0x1b3c1768ab10839))) (q (q (w 0x263c07f84090736 0x5dc3c4873d1622 0xf741c341e78a1e 0x102424781e9049a) (w 0x10bc15e86ff037e 0x153c07d87b10ef2 0x1e1c05880b901f2 0x3fc63185170efe)) (q (w 0x79c36b86ed0d6e 0x143c0bb841b0606 0x3fa0f3c0e501ce 0x1c3438787850daa) (w 0x79c43d821481ff 0x208c1d9877f0c9e 0xc941e4838f131e 0x10bc2188b410962))))))))) (q (q (q (q (q (q (q (q (w 0x6ec07f85170162 0x188420d808d01ca 0x134c305860708ce 0x1a5c12c802302ee) (w 0x20840f182570ae2 0x1a5c12c8c1305ae 0x1ff416b882104ae 0x8e40c882103c6)) (q (w 0x33ba046c7110cc9 0xc4c2f285ed044e 0x52402a8ad481ff 0x3fc18f822d15b6) (w 0x1ad4161808d0af2 0x2f40bb84990c9e 0x1d6c40b881d1046 0x180448483e5134e))) (q (q (w 0x15c434b845d0c82 0x1ff40f1821f0c66 0x208416b81e30046 0x1c9a011c6790fda) (w 0x1a5c40d8055875a 0x8e0a988210046 0x2a046c4d30405 0x13743d640ff96c6)) (q (w 0x78e0b68c2e8377 0x123c33184330859 0x7a625a88e283cf 0x1692101c35306e9) (w 0xd5457e421f8756 0x7742d242278ab6 0x93626d8b208487 0xa320f4c46303d1)))) (q (q (q (w 0x126c62c41ed83da 0x98e22e881884af 0x1a8c3ef815f1901 0x19c40e287cf0e46) (w 0xbc434d864f056e 0x292c41081dd0342 0x14ac0fc857904ea 0x208c166861f030a)) (q (w 0x20142a9851119fe 0x28e415688150552 0x14ac19d85a284eb 0x154c288861f0a06) (w 0x26b41b288188573 0x1adc4a987cf0142 0x2c4147828d0b3a 0x187c254840f085e))) (q (q (w 0x7842d3816f1042 0x18c42a9854b1432 0x1a6c0e089b50a22 0xaa440282cd05e2) (w 0x193c51c82ad102a 0x229c146428f9046 0x1d8c2bc80b10ce2 0x193c147838f07e6)) (q (w 0xbc4411869b059a 0xab440a82a9100a 0x152c4da83cd02de 0x18c42a98a390382) (w 0x2fe41a6428f8a22 0x144414780051032 0x28e415482b10aa6 0x29430d428f83d6))))) (q (q (q (q (w 0x2fe42068aed0016 0x19bc33a80051032 0x7ac147852b0572 0x154c288861f0c62) (w 0x28e415482b105e2 0x2bec22340a584ea 0x7241aa8223082a 0x2fe451c86310016)) (q (w 0xf3a0e4c5530a22 0x2ac195838f0266 0x94010812f0262 0x19d440d8adf0392) (w 0x168c34783b70cee 0x18c4281852b074e 0xbc42a985110c3e 0x28e415480a504ea))) (q (q (w 0x2942b183b6804b 0x144451c80250382 0xd9409a88188157 0xa3435b87cf135a) (w 0x208c34d82cd0c9e 0x7042a585a70156 0x335c012816f0316 0x18c441080a5102e)) (q (w 0xac417885530a22 0xab440a82a9100a 0x2f5440c40259472 0x2c383835d10f6) (w 0x186c137827b050e 0x7041cb840f136a 0x14ac1f981eb02de 0x169c2ed85b9102e)))) (q (q (q (w 0x206c1668adf1896 0x1a3434a829b1046 0x201440a8275004a 0x18c415482ad0342) (w 0xbc42a985110c3e 0xf4404a40259472 0x2560ee83330b86 0xeac24c82dd102d)) (q (w 0x168c33283890716 0x1f7c04a8a0d0af2 0x1f6c432877916b2 0x193c2698bd50faa) (w 0x1a5c18a83171042 0x28e430f80f70566 0x169c411802505e2 0x2562a9851115be))) (q (q (w 0x2543f682af03a1 0x29651c88191036 0x205c0a785e307e5 0xa3438e80b10932) (w 0x7940b787d506ca 0x17a4506852b17aa 0xb3405285db0b72 0x2543f682af102a)) (q (w 0x187c40d8adf0b4e 0x28e417885530a22 0x208c4028819004a 0x814350852a812b) (w 0x2960b384b901a6 0x286419980890359 0x144431885d5056e 0x22617886950aa6)))))) (q (q (q (q (q (w 0x168c1d580ad0259 0x7741798a0d1496 0xacc0b380a50112 0x18c404a86950d32) (w 0xbc42a985110c3e 0x4c2044c0251472 0xe9c28182930522 0x25652585a30756)) (q (w 0x484052c13f071d 0x554098812b075e 0xd44250803e8157 0x12f42568501071e) (w 0xa4c14880ab09f6 0x144430f86310a56 0xa9401282f10aa6 0x4f201fc1551472))) (q (q (w 0x175415b85c31886 0x55401f809503ba 0x942a985110c62 0x1a6c0448a39054a) (w 0x28e404482a505e2 0x10bc20783f2807f 0x14ac24788170526 0x176c2dc8139175e)) (q (w 0x134c56f814b0b4e 0xfc34a881b0c9e 0x9fc152895d102a 0x144430f88190112) (w 0x208c1788a390aa6 0xeda01fc0251706 0xfc012841b1706 0x16fc1de838e804b)))) (q (q (q (w 0x1a3428883350aae 0xfc347881b0aa6 0x96012881705e2 0xfe233845d076d) (w 0xeb40124089804a 0x2ae22e8024812b 0x1fb440b8a9110f1 0x1f6c457847308ce)) (q (w 0x20645ea84d30faa 0x22441180250156 0x144404a8adf0b4e 0xb1460840258aa6) (w 0x8bc66e81b88113 0x2ae3ea8bd4812b 0x2b6279871d0ee5 0x21e2095c64f1351))) (q (q (w 0x1164221412d817a 0xcf41c7412f8d1e 0x1c6c2f98b708263 0x17cc33841339352) (w 0x4f644584f2826b 0x20640378081102d 0x18c4493869b0d86 0xd1c66b40818ac2)) (q (w 0x205c24c859300de 0x204411881b08ce 0x26c40c406f84c6 0x2ea407c89d48103) (w 0x100c26984990c9e 0x119c22e88171032 0x15ec03784730fda 0x2084012881d1046))))) (q (q (q (q (w 0x2ba4024406f9036 0x1be01f806e8137 0x1be03784eb0759 0x206432d83550d71) (w 0x26643e1887b17aa 0x2b7c40b84990b4e 0x180430186211036 0x1cbc60a88230d32)) (q (w 0x18c429982ad001a 0x2084012881d0ac2 0x53c08c400d80de 0x312c3f680750216) (w 0x14cc60a8623100a 0x42e012841b0ac2 0xaa40d08c4b1009 0x205403788230216))) (q (q (w 0x13da085c00d1036 0x1245478a71056a 0x1b5436b87210efa 0x111c07184cb0206) (w 0x17340a58615117a 0xd540d08cd7100a 0xedc2228b2f0d86 0x94318810b0c3a)) (q (w 0x205403788210ac2 0x42e20d800d1036 0xf7c1be80730fbd 0x280c54c41b987aa) (w 0x13d42478a771636 0x132c20686d70efa 0x6e61aa81b90d26 0x12c1be83c51509)))) (q (q (q (w 0x38c50981b90202 0xd542068b570d26 0x2084002881915a2 0x15843d087ed0296) (w 0x3440a881b0c62 0x205c31084450552 0x2ce434d806f0216 0x158408588170c42)) (q (w 0xd02002c00d00de 0x841d4800b0822 0x1cc1fd837f0132 0x28642a440218b06) (w 0xfec010809706fa 0x1a8c3ef815f00e6 0xb3433887cf0e46 0x2014411864f0af6))) (q (q (w 0x2ce415481a10d1e 0x18c43018615088a 0x2084012881d0ac2 0x14006881500de) (w 0x329437883408043 0x2a2c04c800b0752 0x2c4488409987f6 0xe3c5848b69102e)) (q (w 0x152408f860f0376 0x9940af809904a2 0x20641bf832506a2 0x1cc1fd837d06aa) (w 0xdfc50c89410c76 0x1cc1fd809706fa 0x230435187df02be 0x2a543e787c90e46))))))) (q (q (q (q (q (q (w 0x8403785610c62 0xb344108025103a 0x3440a82a9100a 0x8600282fb1046) (w 0x205c2e683550101 0x8460a833f0c02 0x9403785610a66 0x112006c00d102a)) (q (w 0x1d430085cd02b6 0x1fb40d083b50f42 0x942b08631001a 0x79a002c00500de) (w 0x1e043e3829f0162 0x1bc4005400d82ee 0x2b1436340219646 0xe3c3e483510f06))) (q (q (w 0x123c26184b10f8a 0x20742bd86210042 0x145a022c467004a 0x1c2c35b82730166) (w 0x17644cf823d0f12 0xdec1ea8053064a 0xd6402e82650aa2 0x1b943d280450056)) (q (w 0x1edc164800d0fbe 0x1ff429981770ef6 0x157c012881d0af6 0x146c34d400d88ce) (w 0x20843308005001a 0x3632784eb06da 0x10bc00e840f1765 0x119c31080df0972)))) (q (q (q (w 0x3440d86990566 0x3607b800506da 0xdb434881c70565 0x208c07b8025000a) (w 0x35c411400d801a 0x1ff441088151632 0xabc012881d000a 0x3600687ed12ba)) (q (w 0xd540388ba302ad 0xffa00ec02508c2 0x1854223844d021a 0x1184318890906aa) (w 0x157c59c868f003a 0x205458c88230c3a 0x3dc23082af12ba 0x207441080050ffa))) (q (q (w 0x10a00ec00d004a 0x137c3a684490c2a 0x2a4005404586b6 0x200457e80390752) (w 0x13ec27e838f06fa 0x157c112804509fe 0x18c41aa844d088e 0x24243008b3b0c2a)) (q (w 0x1c443e2404588ba 0x208c2bd84990c9e 0xacc66b81770d22 0x11440d8079100a) (w 0x117448486011676 0x1ff440c801d0fda 0x9440e8821000a 0x4b200ec00d102e))))) (q (q (q (q (w 0xa9428d8cd702ca 0x1163f680011046 0x100c4fc82a10c09 0x1be00088230932) (w 0x1c632884cd10d1 0x31e4470804f0331 0x1bc0388a3d0d96 0x279416383db07ae)) (q (w 0x52c17587c102f2 0x11440a824500df 0x208c24c857b0fda 0x2c6440a40458002) (w 0x1c607b82af12ba 0x15bc2478bfb0fbd 0x1b9434c842102da 0xa7c15983ad02ca))) (q (q (w 0x15ec13f8177017a 0x206c3fe80710fda 0x7cc56780768103 0x5cc3e781470dda) (w 0x1afc16789ad101a 0x16bc2d886f90d96 0x91432787e50fe6 0x208c24a849d0af6)) (q (w 0x303421d40778002 0xdd4025834318da 0x107c192832706fe 0x1f2437688631182) (w 0x16c41ea87cf0f86 0x1f9452289990fe6 0x15ec20183ad0abe 0x208c1228025103a)))) (q (q (q (w 0x146c40a80770002 0x1c43f680450102 0x7400088230806 0x9440e800d102e) (w 0x3600287fd1042 0x206c40c849900dd 0x20143118a21143e 0x9440e857b1632)) (q (w 0x287c1db401d848a 0x7441180458c3a 0x7620d87fd102a 0x287a022c41b0089) (w 0x134c42d404b8e62 0x2064201864f1332 0x1ddc40d84990096 0x7402288230af6))) (q (q (w 0x9440e8821000a 0x1c4c055401d801a 0x1da440285a702ee 0x157c3da84730c46) (w 0x9440e80011046 0x2c643bb8814808b 0x20740008823100a 0x116022881b004a)) (q (w 0x3402286230f69 0x1fb441080050ffa 0x12c40c401d803a 0x160068005003a) (w 0x34002833f102d 0x3616786f6800b 0xd9a00ec1350511 0x1c5a022c177121a)))))) (q (q (q (q (q (w 0x13e2025c045091e 0xbc0df406f857a 0x1b94530830f13d6 0xbe12281770e36) (w 0x2012038c4c515d9 0xbdc1dd407780f2 0x195a03cc271058a 0x142a040c0bd11b6)) (q (w 0x205440289bd091e 0x21c01188230c46 0x171c1fc82fb08da 0x156434a88a3102e) (w 0x21e318881b000a 0xfe41cf8ca50355 0x156434a88a3004a 0x21c3f684710c62))) (q (q (w 0x18f2043c81b000a 0x10541c040978072 0x89c04b844d0c2a 0x18c42728aa9154e) (w 0x206422e83550ab2 0x7145534097800a 0x104c02185631552 0x166c22386470c2a)) (q (w 0x11741aa80970892 0x142ac86311032 0xe3c19788168087 0xdf41a18351132e) (w 0x32740fa409786fe 0x248c431887b0f9a 0x1264201841f0e92 0x88204cc4d30c9e)))) (q (q (q (w 0xb941e981c50076 0x1acc197838f0b72 0xdd41928099102e 0x9440e86310a66) (w 0x20540218aa9012e 0x156404385c70046 0x6443940a9800a 0x265c1c7881712a2)) (q (w 0x2a41a1803d06a2 0x8c40a8559012e 0x2aa404380430b8e 0x39c18c40a9800a) (w 0x29ac1948baf01ca 0x100c4cb80990296 0x11cc40b87ed0932 0x134c011881508ce))) (q (q (w 0x218c43d84ba8157 0x2bfc1ea8be70ee2 0x265c04c8343064e 0x207440b84990806) (w 0x17742a6409989a6 0xacc03181a906fa 0x2c06f80d306b2 0x12c422786f10c4a)) (q (w 0x1acc31085c70046 0x1431882590ab2 0xe2c04c810b881e 0x14cc05580a908ea) (w 0x2054012881d0ab2 0x21c00285c70046 0x119c08540a98086 0x6b412185e68217))))) (q (q (q (q (w 0x25c01d81c50386 0x13a455485b905ca 0x1acc23385290216 0x13ac2ac80250c62) (w 0x8c40a8661010e 0x10c21b80050b8e 0xe7c274403b8152 0x2ac04384eb004a)) (q (w 0x9440e85331552 0x10dc04380050b8e 0x25e01d80a90086 0x9440e85330155) (w 0x10c04380050b8e 0x25c23a838b0132 0x8c40a80430076 0x15642e380250a66))) (q (q (w 0x15a012c087000a 0x140128823007e 0x2e644698854800b 0x444013865c804b) (w 0x103422a842a8077 0x92411440438c42 0x84406e800a80af 0xd8463e407180e2)) (q (w 0x25e1658218810f 0x2a7204cc6230555 0x103c3ac40a981e2 0x3765218a508157) (w 0x2012085c9551009 0x261433840d181a2 0x18642148526821b 0x47e0b583ec8223)))) (q (q (q (w 0x4b6233845d1065 0x43209ac2c51349 0x1c3435b87850f9e 0x192a086c2cd050e) (w 0x2a520afc2310eea 0x5ce641816b90fa 0x82a0bcc4e1107d 0x6662e985d9072a)) (q (w 0x112a052c4890149 0x19020d0c41501e6 0x1bea0d4c61d0d1e 0x1f1444487c307b6) (w 0x193c28785a90af6 0x6e6002881e835b 0x126c27685c107c5 0x143c6418c69035a))) (q (q (w 0x17220d6c57b0c9e 0x193c24c84030da2 0x6b62d481ac8383 0x9042bf817d030d) (w 0xd7c00387388387 0x22fc305885d0b6e 0xcd42b58473000a 0x18cc4f941c5818e)) (q (w 0x7262628b22838f 0x12bc31380a3085d 0x171c01140a38cb2 0x7961bb842a83a3) (w 0x11b43d38ca50a0d 0x20220f3c69902c2 0x79c26e838f07de 0x1a640b0846d0f4e)))))))) (q (q (q (q (q (q (w 0x68e1c581a283cf 0x26620f5c6ad1905 0x1e7a0d6c1ad10fa 0x117c05441f3961a) (w 0x37c40240a9869e 0x7d626f83ea81bf 0x17e4138820d0f2d 0xb542498b990622)) (q (w 0x1ac443187210512 0x1b3c36686d5121a 0x1ad2102c14b059a 0x16044334219859a) (w 0x9e4402422187b6 0x52c1028108844b 0x19442498980840b 0x8a61518804844f))) (q (q (w 0x2012117c27f04f9 0x364402423d8532 0x90614e880481b3 0x2012121c2951009) (w 0x32440240db81b6 0x94631788048193 0x2012131c62d1009 0x63c40241898312)) (q (w 0x99613f82b2831f 0x6520c8c27f0321 0xbbc402419584fe 0x9e62db880484eb) (w 0x201213dc9ef1009 0x2a0c402427d948e 0x2be0578804850f 0x2012147c8851009)))) (q (q (q (w 0x35440241b5836a 0xa46589880481ab 0x2012149c27f1721 0x3844024295972a) (w 0xa5e14b880481c3 0x201214cc8df1009 0xc1c402427784ee 0xa762c588048537)) (q (w 0x201214fc4271009 0xbf440240cd819a 0x9fe13f880a8543 0x201204cc0991009) (w 0x2a0440241118222 0x108c2fc89f08547 0x7c2008c0130022 0x1c8c04d40138172))) (q (q (w 0x92409986a283e3 0x3fa099c2cd028e 0x18ac0f24249815e 0x2c9a0f2c451081a) (w 0xf407082a10c2a 0xf6066837506fe 0x1d1a006c2c70019 0x882070c2d102fa)) (q (w 0x219400e42218936 0xfbc182401d921a 0x115c59180fe8543 0x1e6c09140ff8196) (w 0x17fc21683370016 0x10bc2fe85210956 0x115c150840d01fe 0x441140ff8972))))) (q (q (q (q (w 0xcc42c88c3a8003 0x159c554837e8247 0x5ae0b58c348543 0xdfa152c0d30915) (w 0x31c42e83350ad6 0xe8c2d142a988d2 0x142445981851552 0x103c30a83350c56)) (q (w 0x34c0e242ab8552 0xe3a0e2c2ab081a 0x8cc67142ab8786 0xdec2ab82aa8567) (w 0xcd40e2856b0c2a 0x103c154885d08d2 0xfa453f40c7818e 0x31e06382a4838b))) (q (q (w 0x1b400c827f164d 0x2d741c74019866a 0xa4c005812300c6 0x1c243788615081e) (w 0x159c19a862b0856 0x2c1f3837884ff 0xcd4208838f0526 0xf9c10142938ace)) (q (w 0x21cc5934203871e 0x130c25882030526 0xa4e19a856704fe 0x12c414980190541) (w 0x662b3833504fe 0x1854101829b0015 0x37c4a88b270156 0x6406685670c56)))) (q (q (q (w 0x103c1c74019866a 0x662338018819b 0x2db2101c5bd0bcd 0x1740e2427f8196) (w 0x218c43d88c680bb 0x17645318230838b 0x1762123c24707be 0xc426b42938f32)) (q (w 0x10ea150c4f90946 0xd14431892f1022 0x1ba152c4d10b56 0x149436a8779001e) (w 0x16a4463400f9322 0x1be431887b09a6 0x1d92154c1030d9a 0x26441fb87db176a))) (q (q (w 0x71421e8a6b0ee2 0x71616d84d30b52 0x246c54380a3071d 0x115420684c115e6) (w 0x1f3c1b040a38c66 0xaae32786b706ca 0x9d201bc0371845 0x32c42f982c30d06)) (q (w 0x2f3c1d042b58d0a 0xaea15bc5a90be2 0xae60008403115e 0x115c2b586330351) (w 0xaf65d982c08577 0x25216bc9591449 0x7a16ec4b30d52 0x7e2d4892f10f6)))))) (q (q (q (q (q (w 0x31ec2a283db18fd 0xb9632787d10cca 0x2972175c8cb102d 0x1062098c38f0262) (w 0xb72177c0b900a6 0x1c8c36b86ed17ea 0x286c527832c85e3 0x6dc3958497122a)) (q (w 0x27c20382f70472 0xc4404a8a7104e6 0x13c17782dd061a 0x248c383892f0832) (w 0x40c486871b0ef2 0x52c146870f0daa 0x76c0f887ae812b 0x2520dbc24516f6))) (q (q (w 0x247c643820902e2 0x6dc1eb84ed0e06 0x52c12284970922 0xb5a04ac0bd0b52) (w 0x6243fe41f18696 0x3be077810e8313 0x2a087c7510ff9 0x894077847301aa)) (q (w 0xb8411481590216 0x56403040d581a2 0x17e02f87fc81df 0x219439687d303a5) (w 0x1f541ed8bb1115e 0x25d449d81eb0692 0x134c32784990806 0x3342085c5c9017e)))) (q (q (q (w 0x3bc0e9ca0f1266 0x3be0ac82af08e6 0x1ff2063c0c71039 0x1ef20acc53d0ef6) (w 0x23a112c5810936 0x2c02d80850276 0x3140b182e904ba 0x50c09287ba810b)) (q (w 0x10401d805b11ce 0x1124013800b188a 0x314078816308c2 0x24201dc0f1010a) (w 0x261c273838f02c6 0x58c230802680b7 0x24cc094891d01e2 0xe3c03f816300b6))) (q (q (w 0x9e01d898709ce 0x9e01380d7076d 0x11640e3403b926a 0x1fe4cb800080b7) (w 0xa8a042c08d0001 0x12e418d408d84a2 0x2461158000811f 0x1a1a062c29d0901)) (q (w 0x94408841258032 0x29e05381408223 0xc0200ec2cd0039 0xf7c02b41298c9e) (w 0x4605d801080af 0x1ff205dc2b10ff9 0x96c3fe413b8ae6 0x50e12787fc8283))))) (q (q (q (q (w 0x1ff20b1c2670ff9 0x15dc3fe41c78ada 0x8ae15687fc8453 0x1ff2127c26b0ff9) (w 0x1cc3fe425384a6 0x1d603a87fc80e7 0x1ff2034c0690ff9 0x6943fe406380c6)) (q (w 0x6160c287fc834b 0x1ff20c5c18b0ff9 0x27043fe406d80da 0x73e0e787fc84b7) (w 0x6420c9c1b10325 0x6c413241918362 0x71600081c48363 0x97622b8bb306e9))) (q (q (w 0x272429781ff0321 0x191a132c61f03ff 0xf0415342678176 0x2a8c125426b828e) (w 0xa7612882408497 0x8c418875b104d 0xba43b642a39042 0x17d42f742a78cb2)) (q (w 0x5dc0b284210bf2 0x1fdc077882c82cb 0x1e4c37342ad800a 0x126433642af8fb6) (w 0x62c19c80288563 0x7d622c81f48053 0xf1c06e8afd0015 0x2b0c2aa85110446)))) (q (q (q (w 0xa2a06ec3550c6a 0x2c0a111c0b304e6 0x191a01cc3570072 0x6ca177c22904b6) (w 0x8ac32342f38996 0x17140c842fb8452 0xcc42b3847e8323 0xbbe4df82ee85fb)) (q (w 0x11443d82c31961 0x7fa180c6e50dc6 0x7f40ca43058c2a 0x10402381cf0126) (w 0x1c1fe8af9049e 0x45c02f8932800f 0x16a415540418226 0x319c3dc8386808f))) (w 0x1622049c2d30b02 0x8a43594113873a 0x14c0ba836e822f 0x3fb)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8322211925),(2,231),(3,4888635187575022353189268057661480),(4,1040455223477985427),(6,1842040971433844782),(7,583945313115931872794315999952276073660434),(8,102770058244427991996243973),(9,11363433067675876794373),(10,3320792278522472734741),(12,16175112405),(14,15385147566805177770004),(15,1860048775423705126),(16,1098999269854716038),(17,1581168),(18,37782510954681564624494617),(19,139102986117265),(20,623994323909329192188529123368),(23,1030000268603431192327054762016),(24,10330568516987066195975),(27,2619698892536864374823),(28,9076770979996406718599),(29,139102046593169),(30,70126147119328882568233012),(31,2072793),(32,7969822190145161576488),(33,120960709206212),(34,1032508491654038715962998825001),(35,765084727379656046302464540725),(36,14906410425564845744160),(37,1032507282617142320124358205481),(42,1153054010858799200),(43,4169401061503622676497),(45,123709756727494),(46,972891332120027271),(47,84121834545192),(48,972878685320454279),(49,9195020328),(50,31133049908314295937155076),(52,84121834528808),(54,9195003944),(55,15237519568273341603862),(56,1139529467410686086),(57,9731907624),(58,10268778536),(59,8412152194057900466201),(60,3726535069304258691113),(61,626471413208863008534209872044),(63,436896998315573313),(64,210469453936931386624741416977),(65,115154353777909426801123369),(66,436896998315261972),(67,63140865403075486146672815893079564334),(68,11363577191111498047513),(69,1842034374364053553),(70,990910679573217332),(71,123709958037649),(72,12986944728738264948768),(73,419248647526212509642303481267949611925510),(74,2292167330180614149136842089635865),(75,279807999890746490664421638197),(76,1153056759033831476),(77,792315780876143723259682529312),(78,140754468741336),(79,12544200348019135275027),(80,122060556394709),(81,16980304085),(82,8302034753247485034656),(83,609140252142318316026823090323),(84,14430101657),(85,1098998720098902164),(86,309514329740872973494287368224),(87,14429610036),(93,12416393256),(96,1153060609606721710),(97,309513120224451282288920018948),(98,1139542662422634548),(99,14295441508),(100,10000425012),(102,117112150016204),(103,114860939934234693262360653),(104,10268876852),(106,12953264180),(107,16980287641),(108,117108257234996),(109,10000310324),(110,8855477612803086016658),(111,14295408692),(112,4612194981816908029997),(119,1581209),(127,15101255893),(130,31133160660864922755940356),(131,37782437136186119910039598),(133,37783101291041913840508981),(134,37782916814576383022219300),(135,1108011416911544360),(136,71637304380335269904613428),(137,33853944789828779494457388),(138,15827743312241110491157),(139,135254225911848),(142,990879888885047436),(143,9445746396616225120401),(145,1099010815599329485),(146,1135042911153168597),(147,12953329760),(148,14094753692918695297071),(149,4612172442924828983328),(150,14563328084),(151,139103322202327),(152,72846340952475784269037701),(153,309519165960538665034744758289),(154,19647332230744382502076436),(155,34156213174251582665654304),(156,4501501003276764282912),(157,16175145000),(158,4058720597063177322528),(159,1013430876934627488),(160,106114751766568),(161,106114751782952),(162,42540427859474804971991535024592814097),(168,13758505095),(171,118207768854673),(172,68006689548303605722161176),(174,3468379716618840866835),(175,34155733486817281222803473),(177,106114751537192),(178,32644723786275775565864980),(180,7637821338010592051336),(181,4612194981816908103740),(185,4612194981816908365884),(188,1026944425064693846),(191,9445602263833815384224),(193,5111771407403501709985382514794660),(194,125905692565544),(195,34156213174254881670037540),(196,125905154768936),(197,125905155432488),(198,3209972179399069605907),(199,125905155432500),(200,596757225119516543542083625001),(201,1026915284114505769),(202,1026915284114505781),(203,9445818456959310561487),(204,7464206541237490789713134821441580),(208,1108007568621101203),(209,77380587606847829990670555),(210,96218475716648),(211,9335151509363719110844),(212,1139545961226051800),(213,1153045214430625945),(214,37783101291044113534910550),(215,13577312605487772336145),(216,864792843481686057),(217,4612194981816908365865),(218,959367887646474292),(219,2292184661340684488582377582698528),(220,102),(221,137454054760658),(222,10920981420936486133777),(224,37783101291041913840508953),(225,34156213151735781605679149),(226,307043285697644597631449825302),(227,15638241320),(228,139102718173317),(229,15385071001762416197637),(230,1932095923027591238),(231,8560081975006121230376),(232,1974465),(233,972878685320454278),(234,125901665591393),(235,8560302678877800636552),(236,132506520756388),(237,34156213124710336557350944),(241,9445746397715736731841),(242,69219305198682468769243342),(243,1843393),(244,123709353992340),(245,37783101291041914310328400),(246,11363685274753373151252),(247,250091696365813768841123405844),(248,6612367622315985079301582841561094),(249,42540427933790804778653780472923570380),(250,1085491220020125903),(251,9298167940976609992911),(254,18135842865286574613102597),(255,604184865318429929678664278057),(256,7220842386305539962291256897683492),(257,72846488539933675336630447),(258,20771276762515151198313905717109751816),(260,122105677168612308198793248),(261,34156250045217882449068076),(263,1612345298225864751),(264,139102718173331),(265,1657386790648406055),(266,210015110283311),(267,28412155116929533650141204),(268,4612100396326712680468),(269,1459212463857246217),(270,762601591975086493424551100422),(271,1135037413527888044),(272,4612194978516762591264),(273,1387137824704372755),(274,4612194981816639815757),(275,4612122919274396745760),(276,1908776),(277,12953526312),(279,102266595065909),(280,10330613552982870097937),(282,33248928320056223494045713),(285,945823066051981443245023961132),(286,9002857885867223187508),(288,9002857882567748780084),(289,846777896022474804),(291,34156139337704900969791505),(292,123709487611956),(293,945823066383860684443074494480),(294,9445818456959310586071),(296,16443416628),(297,132503030849576),(298,5192923329947298464133601450786961),(299,37783027504065619404734508),(300,140753999110357),(301,12415565864),(302,8560302679978587766980),(303,1072075721021279122924192833544),(304,1567320846489067604),(305,16443547700),(306,70126147164355527891656745),(307,9076897090132023386152),(308,4612122914324513988633),(309,122113314260270412334309393),(310,14363033724),(314,16980090932),(315,139102516609076),(316,1108013066178732084),(317,9002839868169843277876),(318,1022420481855488052),(319,125908578640019),(320,15348082927576656674823),(321,139101979844801),(322,188022595969046),(323,1139529467276443700),(327,972894631594336308),(328,10000318516),(329,61147003104701658305468266212588126252),(330,1044952222545420340),(331,1112492474402897972),(332,1112492474402766900),(333,1044961022799028276),(334,7859159749997756579892),(335,123709488111668),(336,58491711198744486430295590488705859609),(337,68177237819456),(338,15237519568273341603919),(339,1153060609204117697),(340,279805582297411199889548951572),(342,6845628440),(343,1927602769834524742),(344,114852565035850290759737397),(345,13577312601638340780073),(346,63476884407359070706900329548774809625),(347,945894397951657019323762663507),(348,1032478868691268590847188967502),(349,139103590686935),(350,1013430877068910752),(351,16175079608),(352,1013430876867526816),(361,37783101318059662709833774),(362,96725429056282854917668884),(363,4501514517374651056198),(364,12953559214),(365,34155954870289456265691158),(366,6491064339237534456891779808641030),(367,140753999012056),(368,12953559092),(369,139103322169528),(370,63140865380791054097825545913272467497),(371,9445872497405053116589),(373,138552692973661),(374,3320792278522472734724),(375,135254426157096),(376,8782538393676266190182704407060498),(377,8227810868957201342505),(378,633883637574033570398586331237),(381,1108019663248826408),(382,1085493418774864008),(383,12953575596),(384,3312005068283362591108382155012107344896499753),(386,604184865318362375684253720617),(388,139103322153144),(398,1711436586065436741),(405,76473634987712128990503090),(431,70126184012817578937352326),(432,14020088513050473570349),(433,37783101291024319976439840),(437,30528513261094473681895444),(449,1080969473349263401),(451,224306412503116),(454,72846340956972236466946222),(457,1459212464192790532),(466,70126110248360382821957830),(470,1777760),(472,108210667235642776568061984),(475,16980295892),(476,108211847827261846859669536),(478,1139531116745236676),(479,1139529467275403285),(485,1035950524204638342),(492,8302034752147771941024),(512,841827035144207538489986850822),(514,15385147559110341468186),(517,1540282755445891091),(523,1860047126156558406),(534,990910679573102740),(538,9261364524272049627284),(540,77380144799408472895103136),(543,77380587498748243787415740),(545,9445872500154771898583),(548,999917878962077846),(553,125908847091925),(557,123709488152729),(567,1112516666678870180),(573,1607818055877165076),(574,11363649248705133256724),(577,1387190602873348132),(578,11806353092076122742801),(579,14698602649),(594,4575211414528975315022),(595,8892375597403105501320),(603,13208377720165559361615),(608,1139529467276443853),(611,1720437186975457367),(612,4169450606049742061616),(619,1842001386330562566),(625,1002816058584030047456911753222),(651,11363649242107862130708),(652,1044953874766004359),(653,12953526324),(654,34156213174253781957345348),(657,8560262142083107799172),(658,12618036868861837647879),(662,1062977070777794724),(664,1720442135448969278),(671,1013431976714764433),(673,1661854653530554376),(675,1153060608667197628),(683,1139538264443338957),(686,1153055660596199526),(692,15237506057473787895815),(695,10920981420936351916049),(698,972878685320454295),(708,33853944789819433645621292),(710,37480722248663321169739820),(711,31133308234798268361678855),(714,1908836),(720,279807698323495988993156718633),(733,10330559516384881221654),(741,5608373201693143736373),(744,14295408774),(752,1661881595122647120),(765,1927607717301207090),(770,27204041026120535947534340),(788,7969961814928219381896),(795,15053106167432971141196),(796,999917878962077875),(799,13577312605488041173069),(801,8449613206687674122437),(802,9445746396066469290144),(804,140753059381432),(805,12987016787981905371153),(806,37783101291024319976538153),(811,11806208974137992618001),(821,37782363340203724858834988),(829,1787975784867209222),(831,1153060608667254972),(832,279803767727882993844539785224),(836,9445746394417134698689),(837,4612194981816908087344),(846,134156593668311),(847,2629913),(849,11806425149670160539665),(850,10330469437794794242065),(851,1824004580007124998),(852,222652312633348),(853,3318039),(855,3121495),(856,15385147558008749203476),(857,135255501217976),(859,3547445),(861,11806353092076257017881),(862,3318025),(864,1908848),(866,309519165702432888233877053493),(868,140753663336632),(869,3320765255823988736044),(874,3514649),(875,3547417),(876,3318043),(877,9003056068993060470917),(878,3252519),(879,120960574963908),(880,10330613552982870114321),(884,3481897),(886,3547433),(887,2324523968508660645906),(888,1098999269854716051),(889,217707194990636),(890,222105241501740),(891,224854020571180),(894,623995533130310267332200112324),(896,14056927926662725967904),(897,222657145061452),(898,124826092304153396034289690),(901,218254266122244),(906,132506520920279),(907,126035128835757662777286697),(913,3547457),(914,3219805),(915,1153054010859258016),(916,3252549),(921,77380587588822435559547028),(923,1878068121400131634),(925,10330415389651463372805),(927,3318097),(928,3318109),(930,1108005919353659542),(931,37783101291044111051563044),(933,9298185939425354899526),(935,9445872500154570563729),(938,31133566403653505653219348),(941,16980517079),(942,4612194981816908087334),(944,4612122918174616682528),(946,4575211414528975290444),(947,762589200042650530362150666244),(949,762589200042650530363560067078),(951,9445746396616225120416),(956,3514721),(960,3416421),(962,3481957),(965,33249260523574189116170278),(967,3449191),(968,1135008819244761112),(974,7121298999747529801873),(979,1153045214162182304),(980,3481969),(990,4612194984565821636688),(991,4612194984565821653040),(1013,101709120864280),(1023,210015110414430),(1025,13208377720165357707305),(1027,1139545960756215992),(1028,1153045214162190541),(1030,37783433323410446352719904),(1031,1724914394565255200),(1059,141295566454848),(1065,1139548160517644476),(1066,210015110283326),(1073,3383639),(1074,3416445),(1077,37783433323428041827393568),(1080,1540282755446104086),(1085,3383679),(1088,10268893316),(1096,8264704341708907126809),(1099,14563311640),(1105,1153056760108163285),(1106,4501428928088392564768),(1108,1855536379099480096),(1111,3416405),(1115,29319919527907518755242016),(1120,3449173),(1122,1108009217821393049),(1128,122060287959175),(1131,135255299989688),(1140,9445818456959310561440),(1141,210014103650355),(1142,4612194985664729186352),(1149,945814603091556729632995000364),(1154,1139529467276443796),(1155,14832804046),(1158,3416373),(1165,1108004270019068039),(1167,4058707070319363227680),(1170,9297843613625530097688),(1175,3383655),(1178,16980353230),(1179,15384967400829514850324),(1181,1720442135448969310),(1190,37783433282875301464260644),(1191,37783433282875301464145940),(1192,118761551667348),(1193,138555311251631),(1195,208915598639164),(1197,12416393268),(1198,12415565848),(1202,2629929),(1206,1540284404713799750),(1208,3449175),(1209,3137879),(1210,36876406926329292692013126),(1217,3689754181594427990020),(1219,16980336855),(1223,13134545706772720951337),(1225,140753999036629),(1228,1711436585461653596),(1232,29319919527907518889558048),(1233,131956697178221),(1235,140753059373269),(1238,14020088513050473668653),(1240,140750441873584),(1245,1607853794636169276),(1246,4612100396326712680473),(1247,2007092),(1250,40546159957512829663820024801894563925),(1251,31131979875570177766735876),(1253,1531274456545517588),(1261,217709342736460),(1263,15385147560759206117436),(1281,9076770979995400183955),(1284,4949482415780776796520441406890021),(1285,1108013065977659545),(1290,972878684850667668),(1293,4095641104608263618604),(1294,34156213174254881468891184),(1298,1612350795918647366),(1299,1657386792527913008),(1310,1837530776884428881),(1311,1914091971422060592),(1319,1612349146651205670),(1324,37783101318059662709923844),(1328,11806425149670160670752),(1331,841827035181132523794230984708),(1332,25995041243861188786429956),(1334,1139545960152047800),(1335,4612122919274463871008),(1346,122609976590540),(1349,936845490254913669),(1351,12987016787981436035104),(1353,13134644792563942072388),(1355,7969961814928219381908),(1356,9076770979996205465732),(1359,981903480452644999),(1360,1711436584052072507),(1367,119861197504711),(1368,3099395315889445421062),(1370,10330559509787811454981),(1373,1603340847884836932),(1380,1441220604597854240),(1383,10920927381589449711621),(1387,14094897793815267631136),(1390,210014103412795),(1396,222657614962764),(1398,120960709206164),(1401,1108004270019068111),(1402,8560262145932203794567),(1406,1044953874766020741),(1407,70126110225840185393381574),(1409,9076770979996407218326),(1413,15369691320),(1420,4612194980714980483113),(1422,990910679573217413),(1425,120960776315013),(1433,122060220833942),(1442,1724939137335443526),(1447,1080994217999245484),(1449,1099010815800647895),(1451,139102651064525),(1452,12987016787982039588881),(1453,1139546509908025497),(1456,118761685901447),(1457,15101255815),(1468,140753864679608),(1469,13577312605486631624745),(1471,4058720597062372016160),(1474,120960709206169),(1484,96718677692073663508422681),(1494,1837521980522930254),(1495,4612181467719021535264),(1497,15101280465),(1504,107599010140683813456879657),(1506,140752858128568),(1509,125908511531156),(1510,9335178535360133824573),(1512,14093875484396838723671),(1514,1720443784515035223),(1515,103366625956788304536084501),(1520,1153054010859290777),(1522,131957302001805),(1542,3505273228957730586668),(1545,2023526),(1548,191870819483724),(1553,2140029502325107515398),(1557,1783478785128718412),(1567,6247229773136280542346897200160788),(1571,1842007985816510510),(1572,31131795439656287464644612),(1573,4612122914324849532953),(1581,13245325257006199382081),(1582,34156176249234388490338350),(1583,2535603291982257610035363467460649),(1584,4612194981816908169281),(1585,11363649245956354228265),(1586,37783101291024319976538160),(1588,1720442134777831503),(1594,125908511531101),(1601,1720443784716410974),(1603,222105711403052),(1611,1012738319093439253095324467204),(1613,123710025187532),(1618,15101305038),(1622,15033163863),(1631,11363487112520941248532),(1642,83568588398613),(1644,7231862348606625349765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693899 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x21ec00f8add138d 0x914643830b0e32 0x3f416e401f8b52 0x1ba436a871b037e) (w 0x32fc386870f121a 0x7f4354801f02e2 0xc1436f401f848a 0x3f6310856b066a)) (q (w 0x2c50180a7155d 0x103448d8b5715da 0x1428984670c42 0x161c0be851e814f) (w 0x6fe16885871376 0x326a0fec439071d 0x2a127c4390c8a 0xe1a02fc05f00d2))) (q (q (w 0xec3ef40698116 0x22e19c8cd88077 0x662014c1c70051 0x1e720ccc4950cc6) (w 0x172c40d42ab82c6 0x464076805e85bb 0x63c033808a80bf 0x3b61cd85888117)) (q (w 0x3b206ac0d50fe9 0x126415889df1542 0x20aa076c2cd10ca 0xb344a640d581aa) (w 0xac628685388233 0x9e41180270fbd 0x1a209ac2710269 0xc165bf891f07ae)))) (q (q (q (w 0x26c0348a3f0e3d 0xc1204dc4d509da 0x25e09a8217012e 0x25a10bc14f0c51) (w 0x125c24881350136 0x1adc43d82b4812f 0x4dc3be87710af2 0x16a426a83d709ee)) (q (w 0x5e00b89828137 0x1c6c4868c3f126d 0x1b2c62380490386 0xbe404d8bad0e06) (w 0x207c2d4809705ee 0x2f424b8491091e 0x25e30e80050296 0x1fb401f822904cd))) (q (q (w 0x25c319809b8c3a 0x5a04bc75b1042 0x243449b828d08fa 0x1f7456b83b8802f) (w 0x155a09ac77d0f2a 0x190209bc599034e 0x10dc346813b025a 0x4b631980970c3a)) (q (w 0x1ea04bc097102d 0xcac11781df03c2 0x144c1be83c5071e 0x2d5c229822906ae) (w 0x115403886f10072 0x1430e80970142 0xe6247812d0c66 0x117431980cb1531))))) (q (q (q (q (w 0x10345768b1d081a 0x85a03dc45d00e3 0x205a03ac0bb00ea 0x25e247849900f6) (w 0x263a01cc0391046 0x1fda065c17708f6 0x34c3fa412d81a6 0x7862738642834f)) (q (w 0x24343d48cbf0525 0x85e122871b0e3e 0x85c3d485ab16f5 0x271c3c542178e3e) (w 0x16a412280790386 0x205c247807a845f 0x5341ef81b680f7 0x123c2d48cd5004e))) (q (q (w 0x145a0dbc821092e 0x1e8c35b887b11d6 0x2ba451e8b7b0f5e 0x1e2c0cd86f50dee) (w 0x9142d480790386 0x25604a87ec84cf 0x85c3078bcd14c1 0x5341ef85990aae)) (q (w 0x2a44c38027071e 0x123c04a881d0b2a 0x124424b81b704ce 0x1ec41088230c3a) (w 0x9e0dc80970072 0x9c01cc75b1045 0x2e1440b4027812e 0xc0c0d88b0a80f7)))) (q (q (q (w 0x1d542fc836a812b 0x784420409782ee 0x18cc22980a6829b 0x29e22a840d163a) (w 0x29c41a82bb106d 0x15bc4b28048836f 0x1a3c3a787e3028e 0x20ec41a87f108b2)) (q (w 0x1ec0db8177014e 0x29e07f881a80f7 0x20d422c82290351 0x1d6c03d8633014e) (w 0x123c33082610e82 0x1c540bc407b804e 0x210a053c437029a 0x2c405380cb0d3a))) (q (q (w 0x10c5768621064a 0x29e16680050142 0x2022065c6950499 0x1a54065838f07ea) (w 0x5e622c80cb83ea 0x29e05381b7906a 0x4ec3108b531035 0x29e05381b703c3)) (q (w 0x210c42281730299 0x132c41182cd000a 0x205c050804309c2 0x123c03d8823014e) (w 0x117416f407b804e 0x9c40d40a78c66 0xb8c18181b0804f 0x5345d981aa829b)))))) (q (q (q (q (q (w 0x8a4097c68f025e 0x123c01384590352 0x1a7c32b414d8c66 0x3c402041ab8d4a) (w 0x116424780ca836f 0xc0c0d888d683eb 0x14fc3f442178c66 0x5dc58c87f90102)) (q (w 0x85c40e4081859a 0x7d422c84e10102 0x1ec0a68823091e 0x121c1ec4081804e) (w 0x7d60b384e108b6 0x1b6a040c0270102 0x268c30f81c70316 0x104c0dd81330c1e))) (q (q (w 0x2d8c5d987df0016 0x20843f68cd50a7e 0x141431981a102f2 0x4ce0aa845909c2) (w 0x4cc0b380bb036d 0x208c01384590102 0x9e247807b029a 0x13840aa89870149)) (q (w 0x9c33082a280f7 0x1c2040c5c7086e 0x7444124071891e 0x20c2038c02700e2) (w 0x1922052c8290932 0x8c05241338456 0x171c013808100e2 0x294412407188ba)))) (q (q (q (w 0x1a4431982de8103 0x9c052c81508ba 0xbfc12a87de829b 0x2bcc123838f05ce) (w 0x19f433f86110af2 0x187405e82e902a6 0x10dc15186330d22 0x1a4430e81a30cc2)) (q (w 0x9c247881708ba 0x5e41158b7882f3 0x2054348861d029a 0x1fb401380710146) (w 0x114c415414d9036 0x24ec3ea87811526 0x28402184cb064a 0x20bc41680810c9e))) (q (q (w 0x14013848f1062 0x2060d9881c8087 0x208440f81799046 0x284265800518ea) (w 0xbec038814d091e 0x10c31984550c42 0x1fc2021c071029a 0xbac40d4071924a)) (q (w 0x1922021c14d0086 0x62e22e814d8452 0x68e26d84df03c9 0x6de34c822b0315) (w 0x74601388150086 0x116434c816d0edd 0x5120b6c043091e 0xaec412882b017a))))) (q (q (q (q (w 0x211c08f87e101fe 0x1fbc22c84eb1046 0x6cc415411f905e 0x20b405084cb0346) (w 0x6c432340a1800a 0x104c24683690bfe 0xaf4160812100b6 0x48622c863302aa)) (q (w 0x14bc2bc850d1439 0xdfc1a1801b0a5a 0x105a00dc33915fa 0x16c28687a30686) (w 0xf545d986fd0bae 0x187c2b583390036 0x2824145405b88b2 0xd0c29c85f70a1a))) (q (q (w 0x1e3c30f856b04ba 0x1f5c41583310d6e 0x320c0d9838f0fba 0x48426584df09b6) (w 0x47c0508825017a 0x1fbc416882f0b52 0x1401381d102da 0x1164065848f0086)) (q (w 0x2052021c48f0086 0x9c02180a181de 0x2a3c57484f2804f 0x1b5c390877d0092) (w 0x1dcc32540438daa 0xc04f8059115e 0xb435e86ab01d6 0x22bc0088a668007)))) (q (q (q (w 0xc024871b121a 0x10c08485bb005a 0x145a001c0bd0296 0x4648688af1396) (w 0xb603e8185040d 0x1ea014c06d0051 0x642021c457097e 0x159c17e81d900d6)) (q (w 0x1664c7858c8093 0x26c40a9814102fd 0xaac01682fe80d7 0x268c3ef822b02c6) (w 0x150a016c579102a 0x1ee15982330336 0x14c4578a590801 0xacc03d87a5009e))) (q (q (w 0x1ef426a84cf0d96 0x29b2027c1eb044a 0x1c044ab407b8456 0x4ba03ec14b059a) (w 0xbec34d409f897e 0x11743198621134e 0x1ec40a40cb8452 0x207203dc45d0c66)) (q (w 0x208c21b80eb835a 0x1ec1158b0b0372 0x205203dc8151036 0x205a03dc07b036e) (w 0x206c05180038006 0x10dc31980270136 0x1fb4001881a823f 0x1ec21b811f0196))))))) (q (q (q (q (q (q (w 0x1cc0eb4003804e 0x17e421283250fbe 0x1c8c35180bd0512 0x1f2446087cf0d6e) (w 0x6a441182cd12ae 0x3fc3f688170452 0x18cc013807b0006 0x1462001c82108ba)) (q (w 0x1ee48385d103ee 0x2c2c16f86990361 0x208a065c45d0c66 0x29441140ff8146) (w 0xadc62481ee814b 0x1f542bf8329149e 0x440b280970f1a 0x18cc008c5a9102e))) (q (q (w 0x25e22e881d0372 0x29404b80bd102d 0x1ea04bc82101fe 0xcd45e5856b08ba) (w 0x3ac33084eb08a6 0x1ee41081b9086e 0xcc43c782b103fd 0x320c1c783430fae)) (q (w 0x3cc26584e5089a 0x246c579800b0342 0xcc454f40a58b52 0x104c20a82650016) (w 0xf5454580a50c2a 0xb2416887df009e 0x205c66a826902be 0x187c34d8317062a)))) (q (q (q (w 0x18cc58582df0ad6 0x3ac33084eb08ba 0x1ec41081b9086e 0x1a22027c7ed012e) (w 0x205440d84431766 0x13c423882308ba 0x268c62f881c80f7 0x6e42d4881b0196)) (q (w 0x13c03d864f1042 0x208a027c003004e 0x4203dc8071632 0x2074051881719aa) (w 0x6c403e8b0b1046 0x143f68821103e 0x46181845d0c66 0x99c1c2865503e1))) (q (q (w 0x4203ec67b15d2 0x460278003004e 0x6c440d807b1039 0x117431980950606) (w 0x208402780110006 0x3bc462869a8007 0x191c30e86030316 0x18cc05d845d0452)) (q (w 0x1f841c181ae8023 0x1c8c242803a809f 0x11341a185390f2a 0xe3c2ab86150a1a) (w 0x75407880a9090e 0xee319845d0ad6 0x121c1c78935026d 0x1a6c01d82c30152))))) (q (q (q (q (w 0x117416f80ef09d6 0xee30f856b0c66 0xec41182bb1035 0x7d434d403b9042) (w 0xb7c01d866101de 0x440dc863308ba 0x1f201dc0030142 0x1bd437988170e6a)) (q (w 0x66c0ce8b570dee 0x70c03c878b1046 0x91440e85a901d6 0x121c1c78391086e) (w 0x28400881b90152 0x2c6404f882280f7 0x44050881d1036 0x9c001803b00f6))) (q (q (w 0xb7441140039042 0x26f440b4011902e 0x171c01188148077 0x1aca03ec00300f7) (w 0x8c2b886330362 0x87c36f40958b8e 0xe341f881df0bce 0x254c557865f0b4e)) (q (w 0x2ccc58187450a82 0x40407180350066 0x1d9c137804d0c36 0x5f435b824b0512) (w 0x253c3e7850f0302 0x193c4ab8ac9103a 0x2e64188820d045a 0x1c6c367878d0faa)))) (q (q (q (w 0x52c2b885c70d62 0x1d6c40f80190a26 0xe416680050c42 0xce319840d08ba) (w 0xcc058890715d9 0x103422e863315e6 0xce3ad84eb0022 0xcc41181e10075)) (q (w 0xd604a80338eb6 0x13ac01a875b0021 0xd64de88348023 0x25401a81b1057d) (w 0x1f401980111046 0x171c011875b004e 0x1d2008c7ed0006 0x5dc241403388c2))) (q (q (w 0x1243ef881d02ae 0x1c8c35b838f090a 0x19a43e780a9090e 0x284411864f059a) (w 0x1d6c23080050066 0x1a7430188c48067 0x4431980331036 0x1472001c0270006)) (q (w 0x1d94252839d0732 0x14ea013c0010023 0x1f0c4978569033e 0xce4ed86dd010e) (w 0xd61a284d912e9 0xe61cc83950a39 0x193c1a284d905ad 0x1f5c3c7820e8077)))))) (q (q (q (q (q (w 0x134c5ea80330f7e 0x143c2bd85a90c9e 0x306424f40338076 0xe61ce80388077) (w 0x423b84d30075 0x98439287428077 0x84c35d814707c2 0x308c17c82370762)) (q (w 0x1e3c3d48271149e 0x1f641a487230e6e 0xb5c3ee87d50fae 0x4432a8479098e) (w 0xe40e180010076 0x732008c5a90a1e 0x136416b82af0be2 0x1d5c64b4039868a))) (q (q (w 0x3194643801702f6 0xa24146806904e6 0x2f416680470112 0x5e1c387030806) (w 0xee1ed85e10c7d 0x2a4a024c5ff0869 0x1b3c3c081cb05da 0x21a034c57b0206)) (q (w 0x16b410587cb0ca6 0x15ec55d851d0f0a 0x1b3c39d40758a1e 0x54176821b0396) (w 0x1d62bd80e100ea 0x2aea034c2db00d1 0x2cc00a800f0f0e 0x3e16d857b00d2)))) (q (q (q (w 0x5615283d71151 0x44a034c9730509 0x7439082d5043a 0x1b3c36a890d0d62) (w 0x8d200ec2cd0212 0x1aa43798c870b6a 0x7b203ec0510e16 0x8fc38d812b121a)) (q (w 0x1c2c35486f304d6 0x1f2028c2cd00a2 0x1a7c370404d809a 0x50c16c407d8cae) (w 0x3b2035c9b100d6 0x1dcc106823902ee 0x2444d088b7015a 0x21e00082cd0932))) (q (q (w 0x181c30584c103e5 0x1fb2044c61d1326 0x80449d409181de 0x1e1425b8803098e) (w 0x1c1c386892f10f6 0x8a409940958a1e 0x14c0ba8680812f 0x39c00f82090d52)) (q (w 0x7e26982a902ba 0xb4a04fc12705e9 0x1a6404b40a389b2 0xc40c40a588da) (w 0x207409288a28153 0x1a4441140ad8b2a 0xe3a04bc467012e 0x205202ec3bd00ba))))) (q (q (q (q (w 0x8ac0354097812e 0x25c41e88250d22 0x1ae00188190002 0x5a440d82470fbd) (w 0x2c45f2838f03f2 0x15e41418371169e 0x10fc399808901fa 0x1a4415381c90a8e)) (q (w 0x119c31082e9098a 0x3bc3f6806b1046 0xc940a8805c8113 0x1dfc3d1898f009e) (w 0xec0098104809f 0x131c49d80270be6 0x13c497887b144a 0x134c01c80950446))) (q (q (w 0x5dc28788310b52 0x1441688291032 0x20ac31080210006 0x1ac23381c901fa) (w 0x4e0448831098a 0x20c400980d70fdd 0xedc41e40138112 0x20640008013004f)) (q (w 0x712009c8210006 0x138a027c2a9077e 0xb1410486d7009a 0x2d6402b877d0596) (w 0x1954381404d8296 0x70c09e8139190e 0x207401c80110076 0x1f7c0a8805d066a)))) (q (q (q (w 0x134c02780e5009a 0x840a5802b0b52 0x206c2338621098a 0x1bf2008c0031032) (w 0xcd41bf86df0c2a 0x208a01dc4670c42 0x4600981b90022 0x225c3f68b5b0135)) (q (w 0xc00888190002 0x53c02f8040809b 0x1e44069846b009f 0x46008804d0ff6) (w 0x1aa405c80530d01 0xbc02284d30412 0xac4248177031a 0x119c0e4802101fa))) (q (q (w 0x13140a58621000a 0x2ac416580588043 0xbdc5308031144e 0x1e8c05983db05f2) (w 0x247c38c86cd0efe 0x134c03782a903b6 0x52c12280010b52 0x131a018c021005f)) (q (w 0x135c12f8a3d0fba 0x76c073801f01f6 0x914269814b0b52 0x20640108031003f) (w 0x8600980110006 0x2064002802f109d 0x2c8c07e402f8006 0x213c00f802e8063)))))))) (q (q (q (q (q (q (q (w 0xc40c80050042 0x131a00fc0130022 0x61c0cd8c5d00d2 0x5dc03c80390f16) (w 0x119c01888410b52 0x144218819048a 0x8641184c50006 0x15e42be8c0d0601)) (q (w 0x8bc0c3819b159e 0x5dc03c81c30f16 0x119c01888410b52 0x208c262802101ca) (w 0x2064002801f1086 0x4412286210006 0x35c3f640118026 0x401388230022))) (q (q (w 0x4641080031032 0x208c34784650139 0x20640008011102e 0xcc40e40118006) (w 0x198424784930076 0x1f5443280cf0452 0x2d643ef80730c9e 0x16a45ea87db0ef2)) (q (w 0xb0c016401389a6 0x2d6400986650cd2 0x1f543ed88650ef2 0x16a432784d317aa) (w 0x2a400881b91036 0x1b4031800a8027 0xd7c1a98906803f 0x9fc00f803b06f6)))) (q (q (q (w 0x119c1148005066a 0x13b41c986c48043 0x143c3a380750302 0x8846158729103a) (w 0x134426682cd0296 0x3c0c08604804f 0x89c40e8747002a 0x2a4110881f004e)) (q (w 0x14001814b0042 0x4c166841b0cc2 0x3e410881b0022 0x24c3b5834517ad) (w 0xa8424984ef0566 0x199c334840b0a4a 0x25c43d4877906c2 0x1f6c36b86b710ca))) (q (q (w 0x1f743ea87d70fb2 0x2a2009c64f1906 0x9fc291401589a6 0x16540bc801b066a) (w 0x173c2d484670c42 0xb9433181eb07aa 0x4c3ea82d110ca 0x6e43308c830366)) (q (w 0x4400780a9002a 0x13a007c8211036 0x1fdc096846b0176 0x32b440c4013800a) (w 0x69c02740158006 0x2ec3fa40278fea 0x24434d4027804e 0x8a400787eb0c92))))) (q (q (q (q (w 0xb6008866108ce 0xb340098173004d 0x119c0108015005a 0xc00780110cc2) (w 0x5605087ec8027 0x31c3f64027801e 0x4c0138b19005b 0x3e410800f0022)) (q (w 0x38417c82f7006d 0x20743a5816b0eba 0x29440a82cd103e 0x198400280030042) (w 0x2b2009c00f0022 0x198434c81e305e6 0xbcc047402188ca 0x1e24376856f0fc2))) (q (q (w 0x8441581771782 0x4c01880110372 0x8600784650972 0xc40108b191039) (w 0x12e423280110026 0x5600a8021801e 0x56400980311039 0x440108015059a)) (q (w 0x208400784b908ca 0x30341a28974801f 0x193c201849d0cd6 0x5600788168027) (w 0x100c3278035002d 0x5e4de8495093a 0x8605d85750081 0x42c0dc4027829e)))) (q (q (q (w 0xc40d8819002a 0x19421d40158022 0x54410402f887a 0xc63d38ca4802b) (w 0xce00a81e71029 0x1fb423881670041 0x205c00b81b88043 0x5400780a90042)) (q (w 0xdd2010c0110066 0xe3c19881510796 0x1f9c1fd853f09ba 0x55424781ab027e) (w 0x21244de80bd0ad6 0x3c00280031072 0x542368b19059a 0x5600880330042))) (q (q (w 0x2a400a8017102d 0x560198011001e 0x8ec0ba81051689 0xa342fb8273181a) (w 0x193c0238289197e 0x319417b82f90b52 0x101200bc2cd048a 0x16043c68017181a)) (q (w 0x1b642d085390236 0x9cc3b58c870692 0x16a41448cbf0bee 0x91463282f705f2) (w 0xa0200bc2cd008e 0x30c0b889ad10ca 0x100c32780350026 0x91463282f705f2)))))) (q (q (q (q (q (w 0x4e05f80b7059a 0x320c26380a3144d 0x1f0c3e5887b0f52 0x255c0098016806f) (w 0x319417c82f7006e 0x91416688170372 0xcc01080151032 0x208400780110006)) (q (w 0x141a008c07b001f 0x1c9a009c4b9049e 0x73a00ac15508da 0x77412981a5032a) (w 0x844060801f0016 0x96430380190392 0x208c007813b08ce 0x5740284017902e))) (q (q (w 0x2c43ef801d0043 0x2c217802b000e 0x2c8c378860b003e 0xbdc233801904b2) (w 0x1d84012848f05f2 0x3c09d85c709a6 0xb34310814b0152 0x206c40b80170022)) (q (w 0x6ec0cb81fc802f 0x181c30584b902aa 0x5c40b84651146 0x200bc00f0276) (w 0x7605480111122 0x123c0aa83ad11d1 0x4625800f137a 0x5c00e80110152)))) (q (q (q (w 0x126c0108204802f 0xbdc17c82cd0ec2 0x332010c4d3004a 0x135c21783870766) (w 0x1c3ef80210162 0x7c00584a70056 0x119c00c8b230de2 0x1d84113848f0936)) (q (w 0x205c40d862109a6 0x208c166801d0276 0x3c00b868d0d2a 0x1e0dc80110152) (w 0x44003814b1035 0x1e00780170d2a 0x205a009c4650025 0x206c00088230612))) (q (q (w 0x89c17c88fa802f 0x21ac0df87dd026a 0xbc4166864f004a 0x5dc2878823031a) (w 0x64364881d0d1a 0x52c2698087102e 0x6e4054800f0b8e 0x4407b83030362)) (q (w 0xafc40d401d800e 0x4418181b1003a 0x1e00780f7000e 0x23ea00ec0d3009d) (w 0x1614383849310f6 0x134c0868c630232 0x193c16680031032 0x1c5c3ab402182ee))))) (q (q (q (q (w 0x17e4138896d04ae 0x206428781bf0042 0x16d432782cd0006 0x2ec00e40258b66) (w 0x7600388970fda 0x225c00e80270fe1 0x6c4324401d800e 0x1c3fd85710d1a)) (q (w 0x35c00785c70046 0x208c0038897003a 0x9cc0748870804f 0x321c01083490d56) (w 0x1ffc42a8c69004a 0x134c32781bf0252 0xc0038819059a 0x1c6c3ab87d50a1e))) (q (q (w 0xb340dc802d0096 0x225c007802700f6 0x7640b801d000e 0x1fb434a815b0025) (w 0x3c003801d1036 0x1c3f64013902e 0x255c357802e803b 0x2dc166840309a6)) (q (w 0x424c8219017e 0x4c00180071032 0xe40d80110372 0x1a540b3803117c1) (w 0xc007801d08e2 0x1e24d86368007 0x1944382840b0235 0x3e43184cd0812)))) (q (q (q (w 0xe3a004c00901b9 0x4fc02480cd0376 0x55425c846303d2 0x2622b80088023) (w 0x4e001827510a5 0x9d414386190539 0x4a00ec00301be 0x43a010c4c50092)) (q (w 0x82012c00304b6 0x10b2010c00301be 0x9d448280130222 0x12400184c501be) (w 0x4e00184c501be 0x1bf430a80df0861 0x9e19a856b007a 0x4e41184670025))) (q (q (w 0x9a006c00d000d 0x64009866104c6 0x2852009c4670006 0x2ad4534401981a2) (w 0x5240de82310dc2 0x90c13e89c4804f 0x62015c00304c6 0x9e4304829b1102)) (q (w 0xc2b5847312b6 0x23445b08a848033 0x98c091829b0016 0x643f6402d8006) (w 0x208c3ad83b68033 0xb0c015402f8026 0x2c2c40c864f0ec2 0xbac2b2818904b6))))))) (q (q (q (q (q (q (w 0xc00988170cc2 0xdfc03387de8057 0xb0c2ef80e300fa 0x4c4120852d0e8a) (w 0x2c0c780db0672 0x185c30a891b15e6 0x159413180af005a 0xc22e80a70c66)) (q (w 0xbc40a814b0056 0x17ea015c0190046 0xb3c29a82f90dde 0x29bc5d780b5022a) (w 0x134c042876100fe 0xc201814b0c9e 0x20540158819005b 0x8c40b881f05d6))) (q (q (w 0x198400c80050026 0x2a5a015c821005e 0xc045402f88c2 0xce00088188063) (w 0x2c2c01cc8190382 0x1440f802b04b6 0xc00c8013102e 0x2c01887de8077)) (q (w 0x1bb446880270522 0x76c3d784cb0dae 0x754000814b16f6 0x4c40b8033015e) (w 0xec1228823007e 0x9e001802b0032 0x6c3ef8af50015 0x2bc01383d507be)))) (q (q (q (w 0x4c40b803304c6 0xac0ea803b048a 0x207c2b58823007e 0x2a00dc003000a) (w 0x29c40c400b8342 0x171c275869b0382 0x205c18180190056 0x1984002881f0026)) (q (w 0xc170401b8036 0x1401c881e804f 0xac00988171616 0x6400d88150a36) (w 0xc11e401b8006 0xc6001851a8057 0x37a01cc0030481 0xc4df403b8006))) (q (q (w 0xfe0018250807b 0x63a020c00304c5 0xc4ae40458006 0x126001827a808f) (w 0x1da025c003051d 0xc0da404d8006 0x1460018294809f 0xa62029c003052d)) (q (w 0xc06240578006 0x176001829e80b3 0x9da02fc0030119 0xc06440638006) (w 0x19e001809880cb 0x342034c00312b5 0xc06c406b8006 0x1be001829080db))))) (q (q (q (q (w 0x96a039c0030491 0xc0c440758006 0x1e600182ee80ef 0x11ba001c00301a9) (w 0x14e30480530306 0x152030c06103a5 0x208440d81550d2a 0xae013802a80ab)) (q (w 0xf6202ac01b00a9 0x184c30c86390376 0x1cc03780450072 0x13840b08041004e) (w 0x92013c45716c6 0x1dc020807500a6 0xa2012c46d038e 0x2d8c039806f0086))) (q (q (w 0x6c40d80550b8e 0xaec02d800a8053 0x9142708b630c66 0x207c2d4802908ae) (w 0x171c00d881b0012 0x9c40a400980aa 0x2600d881b0012 0x206c02a85c70049)) (q (w 0x6c0098009076e 0x1a9c36b86a48017 0x3034263858f0fba 0x19ac332858105a6) (w 0xbdc01b89ad190e 0x9140a3836305f2 0x96201864f006a 0xae421080f90509)))) (q (q (q (w 0x22bc4b887a90332 0x1f5c3ec82cf058e 0xd8c298864d0faa 0x100c3278035048a) (w 0x30341f088ec804f 0x19ac39f86650b02 0xbdc01b89ad190e 0xd4012802705f2)) (q (w 0x100c28a85a90c9e 0x64002881f0066 0x4c00488171032 0x2c02a82450036) (w 0x1a640188bc48013 0x6c40d8009102a 0x2e0a780608013 0x4e01f803b0055))) (q (q (w 0x66319845d00f1 0x1834009401b9032 0x1ac0a7802e8027 0x3d40378038804b) (w 0x1fb2013c4490c72 0x6c0268047004a 0x6e40c881b0012 0x208a012c0091039)) (q (w 0xcc40b807500c6 0x80a014c01b086e 0x94c483821f07ce 0xec027805f0092) (w 0x45c305860d0012 0x4ec03a803d08ce 0xae01488210cc2 0x2e3f684730015)))))) (q (q (q (q (q (w 0x205c40f82eb0059 0x2c002802d8cc2 0xac40a801b00ea 0x165c0c940298052) (w 0x240e48021003a 0x13cc0078770803b 0x3e2698a1b04ae 0x162010c80f0429)) (q (w 0x208c2338009003a 0x15c505401d8052 0x12c0c9402b80d2 0x144015860b03f6) (w 0x1b403484671416 0xa436087ed0012 0x29bc00688a48057 0x3c09c400d8c9e))) (q (q (w 0x321c37b86d9000e 0xe3c1d9800d05ee 0x2544055886b101a 0x193c40e881f0076) (w 0x24269814b0042 0x6c01e800508ce 0x74014802b000f 0x10dc136400d902a)) (q (w 0x76023800a801f 0x86002802d0035 0x3400d800f003a 0x3c00d400d902a) (w 0x36011800c801f 0x342e380591045 0x225c0a6401d8012 0x1efa011c0750836)))) (q (q (q (w 0x8c122881f1346 0x142e384d3102a 0x1d40a640238012 0x1c40a402988ce) (w 0x198434d80230052 0x6c006801d0b8e 0x2a011c00f000f 0x70440b400b80ea)) (q (w 0x2c114855d0053 0x1c01e801b00ea 0x171c01186610d36 0x134c040400b801a) (w 0x11cc033402b8012 0x140158c130fee 0x20ac0d9882c8057 0x1a6c005802b0042))) (q (q (w 0x1400380230cc2 0x342e3801b09a6 0x4c08b40078012 0x6cc40f400b8062) (w 0x74002800b004a 0x1c006801b09a6 0xab2007c00f0017 0x26643e1887b17a2)) (q (w 0x3bc181800300e2 0x3c01480090cc2 0x6c00680070016 0xe40d8005103e) (w 0x52003c03b0021 0x2e41080030d2a 0xa003c0070005 0x9a006c8230086))))) (q (q (q (w 0x61c1a182c302de 0x16a4630868b09c2 0x914012857b103e 0xf4002800b0032) (w 0x2064006800308b2 0xc02e8814801b 0x41a006c819001a 0x1a2c0418803063a)) (q (w 0x143c62d84c90366 0x532007c81f0b52 0xc411868f08da 0x19408e401180ea) (w 0xe9457f801f0752 0x6ec5d9837506fa 0x8a403c86070c16 0x31841a18155075a))) (q (q (w 0xc275881d103e 0x1c00880050016 0x91400740118012 0x205c000857b0c9e) (w 0x94005800d000e 0x5a000c0050022 0xc434c881f013e 0x440a881d000a)) (w 0x34005800309d6 0x12 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h14 h15 h27 h28 h44 h52 h58 h59 h63 h64 h78 h91 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3965 u15 15) u27 27) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u124 := (R (R (R Z4062 u27 27) u60 60) u91 91)
  have good : Claims4 f s2693899 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4025,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1110 85),Z2064,(R u121 Z2932 121)⟩,⟨(R Z296 u69 69),Z1293,(R u101 Z2304 101),Z3209⟩,⟨(R Z586 u28 28),(R (R Z1601 u91 91) u127 127),Z2475,Z3557⟩,⟨Z903,(R u37 Z1873 37),Z2767,Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4061 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1167 85),(R (R Z2140 u44 44) u58 58),(R u124 (R u121 Z2975 121) 124)⟩,⟨(R u65 Z434 65),Z1431,(R Z2352 u14 14),Z3319⟩,⟨(R u79 (R u78 Z648 78) 79),Z1657,(R (R Z2565 u52 52) u58 58),Z3618⟩,⟨(R (R Z960 u17 17) u27 27),(R u101 Z1933 101),(R Z2802 u117 117),Z3825⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4133,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1197,(R (R Z2195 u44 44) u59 59),(R u124 Z3099 124)⟩,⟨(R Z480 u14 14),(R u85 Z1493 85),Z2372,Z3380⟩,⟨(R u79 Z774 79),(R Z1763 u97 97),(R Z2620 u59 59),Z3670⟩,⟨Z1017,(R u37 Z1972 37),(R (R Z2853 u117 117) u127 127),Z3868⟩⟩,⟨⟨(R u100 Z176 100),Z1222,(R u124 Z2259 124),Z3158⟩,⟨Z505,(R u78 Z1538 78),(R u79 Z2415 79),Z3506⟩,⟨(R u79 Z813 79),(R u100 Z1845 100),(R u124 Z2682 124),Z3733⟩,⟨(R u85 Z1066 85),(R Z2033 u36 36),Z2900,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4039,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1129,(R u57 Z2076 57),(R u121 Z2936 121)⟩,⟨(R u79 Z343 79),(R (R Z1311 u28 28) u58 58),(R u101 Z2317 101),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R (R Z591 u28 28) u44 44),Z1614,Z2486,Z3564⟩,⟨Z924,(R u101 Z1889 101),(R Z2776 u53 53),Z3783⟩⟩,⟨⟨⟨Z87,Z4070,Z87,Z87⟩,(R u85 Z1171 85),Z2152,(R u121 Z2979 121)⟩,⟨(R u65 Z443 65),(R u124 Z1435 124),Z2356,Z3325⟩,⟨(R u78 Z719 78),Z1732,Z2588,Z3635⟩,⟨Z972,(R u101 Z1938 101),(R u63 Z2811 63),Z3829⟩⟩,⟨⟨⟨Z139,Z4141,Z139,Z139⟩,Z1202,Z2218,(R u124 Z3103 124)⟩,⟨(R u78 Z491 78),Z1507,Z2376,Z3427⟩,⟨Z795,Z1785,Z2641,Z3707⟩,⟨Z1029,(R u101 Z1988 101),Z2862,Z3876⟩⟩,⟨⟨Z181,Z1226,(R u100 Z2264 100),(R (R Z3181 u58 58) u64 64)⟩,⟨(R (R Z533 u15 15) u27 27),(R u78 Z1542 78),(R Z2429 u127 127),Z3512⟩,⟨(R u78 Z817 78),(R u100 Z1850 100),Z2686,Z3746⟩,⟨(R u21 Z1078 21),(R u100 Z2044 100),Z2909,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4046,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1140 21),(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨Z401,Z1325,Z2330,(R u124 Z3303 124)⟩,⟨Z613,(R (R Z1632 u28 28) u64 64),(R u121 Z2516 121),Z3570⟩,⟨(R Z930 u81 81),Z1905,Z2791,Z3789⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4077,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1188,Z2167,(R u124 (R u121 Z3027 121) 124)⟩,⟨Z459,(R u124 Z1440 124),(R u78 Z2362 78),Z3331⟩,⟨(R u78 Z723 78),(R u100 Z1750 100),Z2593,Z3645⟩,⟨Z989,Z1957,(R u63 Z2815 63),Z3833⟩⟩,⟨⟨Z152,Z1214,Z2250,(R u57 Z3111 57)⟩,⟨(R u78 Z497 78),Z1518,Z2387,Z3434⟩,⟨(R u79 (R u78 Z805 78) 79),(R u100 Z1797 100),Z2645,Z3713⟩,⟨Z1039,(R u101 Z2000 101),(R (R Z2880 u52 52) u64 64),Z3880⟩⟩,⟨⟨(R u100 Z185 100),(R u57 Z1242 57),(R u124 Z2268 124),Z3187⟩,⟨(R u79 Z545 79),(R u78 Z1546 78),(R (R Z2456 u44 44) u64 64),Z3519⟩,⟨Z894,(R u100 Z1860 100),(R u124 (R u100 Z2690 100) 124),Z3758⟩,⟨(R u21 Z1085 21),(R u100 Z2049 100),(R u57 Z2924 57),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z4055 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1156 85),(R Z2112 u97 97),(R u121 Z2944 121)⟩,⟨Z405,Z1337,Z2341,(R u124 Z3309 124)⟩,⟨Z617,Z1653,Z2551,Z3614⟩,⟨Z942,(R u37 Z1910 37),Z2796,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4117,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1193,Z2188,(R u124 Z3090 124)⟩,⟨Z473,(R u85 Z1475 85),(R u78 Z2368 78),Z3341⟩,⟨(R u79 Z763 79),(R u100 Z1754 100),(R (R Z2615 u52 52) u59 59),Z3663⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1961 37),Z2838,Z3841⟩⟩,⟨⟨(R Z164 u36 36),Z1218,(R u124 Z2255 124),(R u121 Z3137 121)⟩,⟨Z501,(R u78 Z1529 78),(R u63 Z2399 63),Z3447⟩,⟨(R u79 Z809 79),(R u100 Z1801 100),(R u124 Z2678 124),Z3719⟩,⟨(R u21 Z1050 21),Z2020,(R (R Z2885 u52 52) u64 64),Z3884⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u121 Z1271 121),(R u37 Z2281 37),Z3205⟩,⟨Z566,(R u63 Z1562 63),(R (R Z2461 u44 44) u64 64),Z3534⟩,⟨Z899,(R u100 Z1867 100),Z2753,Z3762⟩,⟨(R u85 Z1106 85),(R u100 Z2054 100),(R u57 Z2928 57),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4032,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1111 85),(R u57 Z2067 57),(R u121 Z2933 121)⟩,⟨(R (R Z326 u5 5) u15 15),Z1294,(R u101 Z2311 101),Z3210⟩,⟨(R (R Z588 u28 28) u44 44),Z1606,Z2482,Z3559⟩,⟨Z920,(R u37 Z1875 37),Z2768,Z3778⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4063 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1168 85),(R (R Z2141 u44 44) u58 58),(R u124 (R u121 Z2976 121) 124)⟩,⟨(R u65 Z437 65),Z1432,(R Z2353 u14 14),Z3321⟩,⟨(R u78 Z651 78),Z1658,(R (R Z2567 u52 52) u58 58),Z3619⟩,⟨(R (R Z962 u17 17) u27 27),(R u101 Z1934 101),(R Z2803 u117 117),Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4134,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1199,Z2207,(R u124 Z3100 124)⟩,⟨(R Z481 u14 14),Z1500,(R u78 Z2373 78),Z3384⟩,⟨(R u79 Z775 79),Z1765,Z2630,Z3690⟩,⟨Z1020,(R u101 Z1985 101),(R (R Z2856 u117 117) u127 127),Z3873⟩⟩,⟨⟨(R u100 Z177 100),Z1223,(R u100 Z2260 100),Z3178⟩,⟨Z512,Z1539,(R u79 Z2417 79),Z3508⟩,⟨(R u78 Z814 78),(R u100 Z1847 100),(R u100 Z2683 100),Z3735⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2034 u36 36),Z2906,Z3907⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4040,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1130 21),(R u57 Z2080 57),(R u121 Z2937 121)⟩,⟨Z378,(R (R Z1312 u28 28) u58 58),(R u101 Z2320 101),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z597,(R (R Z1628 u28 28) u64 64),Z2487,Z3566⟩,⟨Z925,(R u101 Z1891 101),(R Z2777 u53 53),Z3784⟩⟩,⟨⟨⟨Z88,Z4071,Z88,Z88⟩,Z1180,Z2164,(R u121 Z2980 121)⟩,⟨(R u65 Z449 65),(R u124 Z1436 124),Z2358,Z3326⟩,⟨(R u78 Z720 78),(R (R Z1734 u33 33) u36 36),Z2589,Z3639⟩,⟨Z981,(R u101 Z1939 101),Z2812,Z3830⟩⟩,⟨⟨⟨Z141,Z4144,Z141,Z141⟩,Z1205,Z2219,(R u124 Z3104 124)⟩,⟨(R u78 Z492 78),Z1511,Z2382,Z3428⟩,⟨Z796,(R (R Z1787 u33 33) u36 36),Z2642,Z3708⟩,⟨Z1030,(R u101 Z1995 101),Z2863,Z3877⟩⟩,⟨⟨(R u100 Z182 100),Z1227,(R u124 Z2265 124),(R Z3183 u58 58)⟩,⟨(R (R Z538 u15 15) u27 27),(R u78 Z1543 78),Z2435,Z3514⟩,⟨(R u78 Z818 78),(R u100 Z1855 100),(R u124 (R u100 Z2687 100) 124),Z3747⟩,⟨(R u21 Z1081 21),Z2045,Z2910,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4048,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),(R u121 Z2102 121),(R u121 Z2941 121)⟩,⟨Z402,Z1328,Z2332,Z3305⟩,⟨Z614,Z1637,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3598⟩,⟨(R Z932 u81 81),(R u37 Z1906 37),Z2792,Z3791⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4114,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1189,Z2168,(R u124 (R u121 Z3028 121) 124)⟩,⟨Z462,(R Z1441 u91 91),(R u78 Z2365 78),Z3333⟩,⟨(R u79 Z751 79),(R u100 Z1751 100),Z2594,Z3649⟩,⟨Z990,Z1958,(R u63 Z2823 63),Z3835⟩⟩,⟨⟨Z155,Z1215,(R u100 Z2251 100),(R u57 Z3112 57)⟩,⟨(R u78 Z498 78),(R Z1521 u14 14),(R u63 Z2388 63),Z3436⟩,⟨(R u79 (R u78 Z806 78) 79),(R u100 Z1798 100),(R u124 Z2675 124),Z3715⟩,⟨Z1040,Z2009,(R (R Z2881 u52 52) u64 64),Z3881⟩⟩,⟨⟨(R u100 Z186 100),(R u57 Z1245 57),(R u124 (R u100 Z2269 100) 124),Z3188⟩,⟨(R u79 Z551 79),Z1548,(R (R Z2458 u44 44) u64 64),Z3521⟩,⟨Z896,(R u100 Z1862 100),(R u124 Z2691 124),Z3759⟩,⟨Z1102,(R u100 Z2050 100),(R u57 Z2925 57),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4056 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),Z2117,(R u121 Z2945 121)⟩,⟨Z406,Z1338,Z2343,(R Z3314 u127 127)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1654,Z2560,Z3615⟩,⟨Z943,(R u37 Z1911 37),Z2797,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4120,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1194,(R (R Z2191 u44 44) u59 59),(R u124 Z3091 124)⟩,⟨Z474,(R u85 Z1481 85),Z2369,Z3351⟩,⟨(R u79 Z771 79),Z1755,(R (R Z2616 u52 52) u59 59),Z3665⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1969 37),Z2839,Z3854⟩⟩,⟨⟨Z172,Z1219,Z2256,(R u121 Z3138 121)⟩,⟨(R u78 Z502 78),(R u78 Z1532 78),Z2409,Z3500⟩,⟨(R u79 Z810 79),Z1808,(R u100 Z2679 100),Z3721⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2025,Z2887,Z3885⟩⟩,⟨⟨(R u78 Z284 78),(R u121 Z1280 121),(R u37 Z2284 37),Z3206⟩,⟨Z567,(R (R Z1574 u15 15) u27 27),Z2464,Z3543⟩,⟨Z900,(R u100 Z1868 100),Z2764,Z3763⟩,⟨(R u85 Z1107 85),(R u100 Z2055 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z4034 u27 27) u91 91),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1112 85),(R u57 Z2070 57),(R u121 Z2934 121)⟩,⟨(R u79 Z331 79),Z1305,(R u101 Z2313 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R (R Z589 u28 28) u44 44),Z1608,Z2483,Z3560⟩,⟨Z922,(R u37 Z1879 37),Z2770,Z3780⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4068,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1169 85),(R Z2142 u58 58),(R u121 Z2977 121)⟩,⟨(R u65 Z440 65),(R u124 Z1433 124),(R Z2354 u14 14),Z3322⟩,⟨(R u78 Z702 78),Z1712,Z2579,Z3620⟩,⟨Z968,(R u101 Z1936 101),(R Z2804 u117 117),Z3827⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4137,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1200,Z2214,(R u124 Z3101 124)⟩,⟨(R u78 Z486 78),Z1501,(R u78 Z2374 78),Z3394⟩,⟨Z777,Z1782,Z2636,Z3694⟩,⟨Z1023,(R u101 Z1986 101),(R (R Z2858 u117 117) u127 127),Z3874⟩⟩,⟨⟨Z178,Z1224,(R u124 Z2261 124),(R (R Z3179 u58 58) u64 64)⟩,⟨Z516,(R u78 Z1540 78),(R u79 Z2421 79),Z3509⟩,⟨(R u78 Z815 78),(R u100 Z1848 100),(R u124 Z2684 124),Z3742⟩,⟨Z1076,(R u100 Z2042 100),Z2907,Z3910⟩⟩⟩,⟨⟨⟨⟨Z35,Z4041,Z35,Z35⟩,(R u21 Z1131 21),(R u121 Z2093 121),(R u121 Z2938 121)⟩,⟨Z379,(R (R Z1314 u28 28) u58 58),Z2325,(R u124 Z3301 124)⟩,⟨Z599,(R (R Z1629 u28 28) u64 64),Z2488,Z3568⟩,⟨Z927,(R u101 Z1895 101),(R Z2778 u53 53),Z3786⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4072,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1182,Z2165,(R u121 Z2981 121)⟩,⟨(R u65 Z450 65),(R u124 Z1438 124),(R u78 Z2359 78),Z3327⟩,⟨(R u78 Z721 78),(R (R Z1735 u33 33) u36 36),Z2590,Z3641⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1940 101),Z2813,Z3831⟩⟩,⟨⟨⟨Z146,Z4150,Z146,Z146⟩,Z1206,Z2220,Z3105⟩,⟨Z495,Z1513,Z2383,Z3432⟩,⟨Z797,(R (R Z1788 u33 33) u36 36),Z2643,Z3710⟩,⟨Z1032,(R u101 Z1996 101),Z2869,Z3878⟩⟩,⟨⟨(R u100 Z183 100),Z1228,(R u124 (R u100 Z2266 100) 124),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u79 Z539 79),Z1544,Z2437,Z3515⟩,⟨(R u78 Z819 78),(R u100 Z1858 100),(R u124 Z2688 124),Z3749⟩,⟨(R u21 Z1083 21),Z2046,Z2911,(R (R Z3924 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4050 u27 27) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1144 21),(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨Z403,Z1335,Z2335,(R u124 Z3307 124)⟩,⟨Z615,Z1650,Z2541,Z3612⟩,⟨(R Z934 u81 81),(R u37 Z1907 37),Z2793,Z3792⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4115,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1190,Z2169,(R u121 Z3039 121)⟩,⟨Z463,(R u21 Z1449 21),Z2366,Z3337⟩,⟨(R u79 Z757 79),(R u100 Z1752 100),Z2606,Z3651⟩,⟨Z992,(R u37 Z1959 37),(R u63 Z2824 63),Z3837⟩⟩,⟨⟨Z158,Z1216,(R u124 Z2252 124),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z499,(R Z1525 u14 14),(R u63 Z2390 63),Z3437⟩,⟨(R u79 (R u78 Z807 78) 79),(R u100 Z1799 100),(R u100 Z2676 100),Z3716⟩,⟨Z1041,Z2011,(R Z2883 u64 64),Z3882⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z1256 u17 17) u27 27),Z2276,Z3198⟩,⟨(R u79 Z556 79),Z1553,(R Z2459 u64 64),Z3524⟩,⟨Z897,(R u100 Z1865 100),(R u100 Z2692 100),Z3760⟩,⟨(R u85 Z1103 85),Z2051,(R u57 Z2926 57),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z4057 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1159 85),Z2135,(R u124 (R u121 Z2973 121) 124)⟩,⟨(R u1 Z408 1),Z1339,Z2346,Z3317⟩,⟨(R u79 (R u78 Z645 78) 79),Z1655,(R (R Z2562 u52 52) u58 58),Z3616⟩,⟨Z946,(R u37 Z1913 37),Z2798,Z3818⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4122,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1195,(R (R Z2193 u44 44) u59 59),(R u124 Z3096 124)⟩,⟨Z475,(R u85 Z1487 85),(R u78 Z2370 78),Z3357⟩,⟨(R u79 Z772 79),Z1757,(R (R Z2618 u52 52) u59 59),Z3666⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1970 37),Z2842,Z3861⟩⟩,⟨⟨(R u100 Z174 100),Z1220,(R u124 (R u100 Z2257 100) 124),(R u121 Z3150 121)⟩,⟨(R u78 Z503 78),(R u78 Z1536 78),(R u79 Z2412 79),Z3501⟩,⟨(R u79 Z811 79),Z1811,Z2680,Z3722⟩,⟨(R u85 Z1060 85),Z2026,Z2893,Z3886⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z1282 u81 81) u91 91),(R u37 Z2287 37),Z3207⟩,⟨Z570,(R u79 Z1582 79),Z2469,Z3545⟩,⟨Z901,(R u100 Z1869 100),Z2765,Z3764⟩,⟨(R u85 Z1108 85),(R u100 Z2056 100),(R u121 Z2930 121),(R (R Z4018 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4035,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1128,(R u57 Z2074 57),(R u121 Z2935 121)⟩,⟨(R u79 Z334 79),(R (R Z1310 u28 28) u58 58),(R u101 Z2316 101),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R (R Z590 u28 28) u44 44),Z1609,Z2484,Z3563⟩,⟨Z923,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2771,Z3782⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4069,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1170 85),(R (R Z2143 u44 44) u58 58),(R u121 Z2978 121)⟩,⟨(R u65 Z441 65),Z1434,(R Z2355 u14 14),Z3323⟩,⟨(R u78 Z718 78),Z1729,Z2586,Z3632⟩,⟨Z969,(R u101 Z1937 101),Z2806,Z3828⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4139,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1201,Z2217,(R u124 Z3102 124)⟩,⟨Z489,Z1504,(R u78 Z2375 78),Z3412⟩,⟨Z794,Z1783,Z2639,Z3696⟩,⟨Z1026,(R u101 Z1987 101),Z2859,Z3875⟩⟩,⟨⟨(R u100 Z180 100),Z1225,(R u124 (R u100 Z2263 100) 124),(R (R Z3180 u58 58) u64 64)⟩,⟨Z521,Z1541,(R u79 Z2426 79),Z3510⟩,⟨(R u78 Z816 78),(R u100 Z1849 100),(R u100 Z2685 100),Z3743⟩,⟨(R u21 Z1077 21),(R u100 Z2043 100),Z2908,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4042,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1133 21),(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨Z400,Z1317,Z2329,(R u124 Z3302 124)⟩,⟨Z612,(R (R Z1631 u28 28) u64 64),(R u57 Z2490 57),Z3569⟩,⟨Z929,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2790,Z3787⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4075,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1187,Z2166,(R u121 Z2982 121)⟩,⟨Z455,(R u124 Z1439 124),Z2361,Z3328⟩,⟨(R u78 Z722 78),(R u100 Z1749 100),Z2591,Z3644⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1941 101),(R u63 Z2814 63),Z3832⟩⟩,⟨⟨⟨Z149,Z4152,Z149,Z149⟩,Z1213,Z2221,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u78 Z496 78),Z1515,(R u63 Z2385 63),Z3433⟩,⟨(R u79 (R u78 Z804 78) 79),(R u100 Z1796 100),Z2644,Z3712⟩,⟨Z1038,(R u101 Z1998 101),Z2875,Z3879⟩⟩,⟨⟨Z184,Z1235,(R u100 Z2267 100),Z3186⟩,⟨(R u79 Z543 79),(R u78 Z1545 78),Z2450,Z3517⟩,⟨Z883,(R u100 Z1859 100),(R u100 Z2689 100),Z3756⟩,⟨(R u21 Z1084 21),(R u100 Z2048 100),(R u57 Z2923 57),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4054 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1154,(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨Z404,Z1336,Z2340,(R u124 Z3308 124)⟩,⟨Z616,Z1651,Z2547,Z3613⟩,⟨Z936,(R u37 Z1908 37),Z2794,Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4116,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1191,Z2170,(R u124 Z3088 124)⟩,⟨Z469,(R u21 Z1458 21),Z2367,Z3339⟩,⟨(R u79 Z761 79),(R u100 Z1753 100),Z2613,Z3661⟩,⟨Z995,(R u37 Z1960 37),(R Z2829 u53 53),Z3840⟩⟩,⟨⟨(R Z163 u36 36),Z1217,(R u100 Z2254 100),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z500,Z1527,(R u63 Z2394 63),Z3439⟩,⟨(R u79 Z808 79),(R u100 Z1800 100),Z2677,Z3718⟩,⟨(R u21 Z1044 21),Z2019,(R (R Z2884 u52 52) u64 64),Z3883⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u121 Z1268 121),(R u37 Z2278 37),Z3199⟩,⟨Z565,(R u63 Z1557 63),(R (R Z2460 u44 44) u64 64),Z3525⟩,⟨Z898,(R u100 Z1866 100),(R u124 (R u100 Z2693 100) 124),Z3761⟩,⟨(R u85 Z1104 85),Z2052,(R u57 Z2927 57),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z4058 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1166 85),(R (R Z2138 u44 44) u58 58),(R u124 (R u121 Z2974 121) 124)⟩,⟨(R u1 Z421 1),Z1340,Z2350,Z3318⟩,⟨(R u79 (R u78 Z647 78) 79),Z1656,(R (R Z2563 u52 52) u58 58),Z3617⟩,⟨(R (R Z957 u17 17) u27 27),(R u101 Z1932 101),Z2799,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4125,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1196,(R (R Z2194 u44 44) u59 59),(R u124 Z3097 124)⟩,⟨Z479,(R u85 Z1490 85),(R u78 Z2371 78),Z3372⟩,⟨(R u79 Z773 79),Z1758,(R (R Z2619 u52 52) u59 59),Z3668⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1971 37),Z2851,Z3866⟩⟩,⟨⟨Z175,Z1221,(R u100 Z2258 100),(R (R Z3155 u117 117) u127 127)⟩,⟨(R u78 Z504 78),Z1537,Z2413,Z3505⟩,⟨(R u79 Z812 79),(R Z1817 u97 97),(R u124 (R u100 Z2681 100) 124),Z3724⟩,⟨(R u85 Z1062 85),Z2031,Z2899,(R (R Z3902 u27 27) u91 91)⟩⟩,⟨⟨(R u78 Z288 78),Z1288,Z2299,Z3208⟩,⟨Z576,(R u79 Z1587 79),Z2471,Z3546⟩,⟨Z902,(R u100 Z1870 100),Z2766,Z3775⟩,⟨(R u85 Z1109 85),Z2061,(R u121 Z2931 121),Z4019⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
