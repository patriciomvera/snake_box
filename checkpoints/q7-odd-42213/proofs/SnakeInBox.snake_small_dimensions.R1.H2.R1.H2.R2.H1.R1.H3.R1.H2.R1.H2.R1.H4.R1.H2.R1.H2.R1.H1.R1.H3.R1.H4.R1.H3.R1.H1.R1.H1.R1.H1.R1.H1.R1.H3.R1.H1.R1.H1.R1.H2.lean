import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2753000 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 57349) (lf 57349)) (lf 30239321546759) (lf 7449731087) (lf 62129722662957)) (node (node (lf 9731956871) (lf 3416479) (lf 9731956871) (lf 9731956871)) (lf 7449468967) (lf 1761367) (lf 141303419347153)) (node (node (lf 6641530511650192507012) (lf 131953475846196) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1396149973036711974) (lf 105181121531399715324264476) (lf 141304358985967)) (node (lf 121506840682637) (lf 175926021586976) (lf 123709622460577) (lf 3391773))) (node (node (node (lf 4630683653) (lf 3293533) (lf 4630683653) (lf 4630683653)) (lf 1035923583082487942) (lf 53331750395921) (lf 130307497500845)) (node (node (lf 7674638247921714299016) (lf 100065222246416) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288703017) (lf 999917878962077846) (lf 2056403)) (node (node (lf 118207768879239) (lf 1884262) (lf 118207768879239) (lf 118207768879239)) (lf 1384601) (lf 139103053652125) (lf 141304358904033)) (node (lf 855771900466610318) (lf 56630687948871) (lf 13134568226422340206628) (lf 3195179))) (node (node (node (lf 4764917767) (lf 3424613) (lf 4764917767) (lf 4764917767)) (lf 11879653543) (lf 6107603027) (lf 132507192058063)) (node (node (lf 15944596496403) (lf 123155503644696) (lf 15944596496403) (lf 15944596496403)) (lf 1080961229026295952) (lf 6376087579) (lf 8255135803)) (node (node (lf 1261021641035644936) (lf 139652339056726) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103916399665309) (lf 140202833862875) (lf 3350935)) (node (lf 10805813393) (lf 1695949) (lf 13208364209916567371846) (lf 3506487))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315234829) (lf 1531274456545771588) (lf 62129856716849)) (node (node (lf 83417800140907063963435012) (lf 138548935098396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 29140480991253) (lf 68725718605909) (lf 141304224768221)) (node (lf 120407060603027) (lf 8523341879) (lf 1843297) (lf 3391763)) (node (lf 55528894341157) (lf 15906513101) (lf 57731273498665) (lf 3260741)))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 14027448463) (lf 68726792429613)) (node (node (lf 113811198713999) (lf 3539325) (lf 113811198713999) (lf 113811198713999)) (lf 12819243183) (lf 1540278906820018198) (lf 8892402629997261095088)) (node (node (lf 30238247673863) (lf 116560447045686) (lf 30238247673863) (lf 30238247673863)) (lf 12819292339) (lf 139103053766869) (lf 140204578824415)) (node (lf 8117414157133615939732) (lf 55531042086981) (lf 9445746397716005126304) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3342687) (lf 11074084997) (lf 11074084997)) (lf 22542605918217) (lf 132506252353743) (lf 1135037413527748780)) (node (node (lf 1543675923) (lf 123154966773776) (lf 1543675923) (lf 1543675923)) (lf 7583703081) (lf 119311441764505) (lf 1728691)) (node (node (lf 12282159239) (lf 117661971955796) (lf 12282159239) (lf 12282159239)) (lf 4228341787) (lf 1826911) (lf 17248952545)) (node (lf 999903581619536014) (lf 1468220762757849094) (lf 128108474179749) (lf 3211569))) (node (node (node (lf 11208302727) (lf 3359079) (lf 11208302727) (lf 11208302727)) (lf 385069) (lf 6107586579) (lf 132507191861423)) (node (node (lf 46731190509587) (lf 138548666662936) (lf 46731190509587) (lf 46731190509587)) (lf 3959857203) (lf 16846135515) (lf 17114816731)) (node (node (lf 10805780631) (lf 138553498501216) (lf 10805780631) (lf 10805780631)) (lf 139100905971885) (lf 15101321431) (lf 3514795)) (node (lf 15100813457) (lf 1679437) (lf 131407277777095) (lf 3211583))) (node (node (node (lf 756688309476966532) (lf 3482023) (lf 756688309476966532) (lf 756688309476966532)) (lf 12684992677) (lf 1531274456545656852) (lf 13577312605488510795824)) (node (node (lf 117108257235091) (lf 116559507521576) (lf 117108257235091) (lf 117108257235091)) (lf 1387137825643986964) (lf 68725987057749) (lf 1153060609606910172)) (node (lf 51129237069845) (lf 11732696719070832541742) (lf 1585320401457348688) (lf 3277079)) (node (lf 125906229469349) (lf 13758931085) (lf 15638257893) (lf 3211591)))) (node (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 16040845519) (lf 139104396091621)) (node (node (lf 927837190414786694) (lf 3441023) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452263) (lf 122610110881991) (lf 1007715)) (node (node (lf 47832446984199) (lf 126456051843126) (lf 47832446984199) (lf 47832446984199)) (lf 12819292311) (lf 139103322218709) (lf 1153061709118423230)) (node (lf 12819112091) (lf 125908377247941) (lf 194620404039779) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3473761) (lf 11074183301) (lf 11074183301)) (lf 26940786647049) (lf 123709085556881) (lf 62129856897071)) (node (node (lf 10134659219) (lf 139647641436176) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 15101272277) (lf 1908953)) (node (node (lf 7896026202252887867526) (lf 131955623329876) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12685107355) (lf 69825498701911) (lf 3195139)) (node (lf 53328528777241) (lf 127007486173319) (lf 1044961022799544484) (lf 3424565))) (node (node (node (lf 11208417415) (lf 3539303) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 14698602707) (lf 140203773255855)) (node (node (lf 46731190542357) (lf 100066027552796) (lf 46731190542357) (lf 46731190542357)) (lf 11289668611578937106450) (lf 14967070875) (lf 2072701)) (node (node (lf 7969714099905612644488) (lf 138553766936676) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1135011022429913260) (lf 140202699612375) (lf 3178761)) (node (lf 123705863905425) (lf 5436448781) (lf 131407143297191) (lf 3440961))) (node (node (node (lf 86321394720901) (lf 3391859) (lf 86321394720901) (lf 86321394720901)) (lf 15906349229) (lf 117112149942421) (lf 141303419363565)) (node (node (lf 86321931657349) (lf 131952670539816) (lf 86321931657349) (lf 86321931657349)) (lf 12148170901) (lf 68725987057693) (lf 1153060608667254972)) (node (lf 10478164982626875768844) (lf 12819292335) (lf 1585320401323032608) (lf 3424537)) (node (lf 125906229436549) (lf 8707854109071898083468) (lf 15638257833) (lf 3162443)))) (node (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (lf 127005875364007) (lf 1712209) (lf 139104396091565)) (node (node (lf 114910844559503) (lf 83572547584016) (lf 114910844559503) (lf 114910844559503)) (lf 3288719401) (lf 122609976533143) (lf 811059)) (node (node (lf 10268893331) (lf 1736788) (lf 10268893331) (lf 10268893331)) (lf 1499305) (lf 139103322218653) (lf 141304359002353)) (node (lf 14966595727) (lf 116561924366468) (lf 59930162520101) (lf 3424553))) (node (node (node (lf 1543577607) (lf 3309923) (lf 1543577607) (lf 1543577607)) (lf 10920940888539839889416) (lf 1008921229322190992) (lf 69826438291503)) (node (node (lf 12013756563) (lf 100065759117336) (lf 12013756563) (lf 12013756563)) (lf 132503030833297) (lf 1008925627905638552) (lf 8389615707)) (node (node (lf 18143619768329) (lf 125358687682646) (lf 18143619768329) (lf 18143619768329)) (lf 16845889723) (lf 12913153249393756520526) (lf 3260675)) (node (lf 53328528744465) (lf 647245) (lf 61029942616135) (lf 3359031))) (node (node (node (lf 13745036271623) (lf 3211631) (lf 13745036271623) (lf 13745036271623)) (lf 1417261) (lf 1744981) (lf 1974385)) (node (node (lf 29139004465157) (lf 123155772080156) (lf 29139004465157) (lf 29139004465157)) (lf 12282388627) (lf 1810525) (lf 208915598884956)) (node (node (lf 1270064576834265106) (lf 139653412798566) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 1564735) (lf 14967038159) (lf 3244301)) (node (lf 29139809902597) (lf 7315628109) (lf 1071984270166769830) (lf 3547567))) (node (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 990910679573217428) (lf 141303419363537)) (node (node (lf 117108257235077) (lf 1474612) (lf 117108257235077) (lf 117108257235077)) (lf 846776247694688404) (lf 105180088500219139439820828) (lf 1720444884832075870)) (node (lf 121506572230797) (lf 1144019321196298414) (lf 123709890961569) (lf 3195163)) (node (lf 1026919682362613892) (lf 7449747535) (lf 1080992019110461608) (lf 3293515))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (lf 56628540153895) (lf 14027448519) (lf 68727060930637)) (node (node (lf 113809185431687) (lf 3441021) (lf 113809185431687) (lf 113809185431687)) (lf 4228243471) (lf 52232641372183) (lf 141303419347121)) (node (node (lf 1237015) (lf 138550545711156) (lf 1237015) (lf 1237015)) (lf 1396149973036711958) (lf 123709890978005) (lf 141304358985951)) (node (lf 121508719763613) (lf 175926021586976) (lf 9445746397716005191888) (lf 3440925))) (node (node (node (lf 4630814725) (lf 3342685) (lf 4630814725) (lf 4630814725)) (lf 1035927981531652230) (lf 62128917192721) (lf 139104127393965)) (node (node (lf 7674638256168252850316) (lf 1179664) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288702993) (lf 999917328870719638) (lf 2056371)) (node (node (lf 12282159251) (lf 1966192) (lf 12282159251) (lf 12282159251)) (lf 100067639099544) (lf 8265136760400524181660) (lf 17249050865)) (node (lf 999887088542466190) (lf 47834057990151) (lf 13134550210374361710628) (lf 3244331))) (node (node (node (lf 4765048839) (lf 3457381) (lf 4765048839) (lf 4765048839)) (lf 11342766217) (lf 5704933395) (lf 132507192058031)) (node (node (lf 29138736029715) (lf 125354526933016) (lf 29138736029715) (lf 29138736029715)) (lf 1080961228892078224) (lf 8255135771) (lf 17114833147)) (node (node (lf 1261025489527685128) (lf 125359358771296) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 139100906021045) (lf 15101321435) (lf 3416479)) (node (lf 15100813469) (lf 1794253) (lf 13208364209916567371814) (lf 3522871))) (node (node (node (lf 9740061023700435124228) (lf 3408241) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879686309) (lf 1531274456545771540) (lf 62129722695729)) (node (node (lf 83418980732527781374738436) (lf 139648446742556) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387137825643986964) (lf 51133398294557) (lf 141304224768189)) (node (lf 12550627475) (lf 8523341871) (lf 53332690051153) (lf 3178773)) (node (lf 55528894275589) (lf 14027432077) (lf 62129454243881) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (lf 56628540137479) (lf 14966972615) (lf 13429734148748914294828)) (node (node (lf 11745222791) (lf 3359103) (lf 11745222791) (lf 11745222791)) (lf 16040468655) (lf 1540282755446259734) (lf 9445818464107209818288)) (node (node (lf 47830433718279) (lf 117659958689846) (lf 47830433718279) (lf 47830433718279)) (lf 12282388647) (lf 121510733455517) (lf 140204578824383)) (node (lf 8117414157133615939724) (lf 55531042021381) (lf 9445746397715736690848) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (lf 26940786663433) (lf 123709085573265) (lf 1957999)) (node (node (lf 1812127763) (lf 125353990062096) (lf 1812127763) (lf 1812127763)) (lf 7583703057) (lf 15101272279) (lf 137454121795762)) (node (node (lf 14429642887) (lf 123159530176596) (lf 14429642887) (lf 14429642887)) (lf 8254873627) (lf 53332690034775) (lf 1157564759124345056)) (node (lf 999903581216882830) (lf 1468229558850871302) (lf 130307497435301) (lf 3277107))) (node (node (node (lf 13355786375) (lf 3408231) (lf 13355786375) (lf 13355786375)) (lf 483373) (lf 14430150867) (lf 140203773452495)) (node (node (lf 46732801122323) (lf 139648178307096) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 14832853147) (lf 17114816699)) (node (node (lf 10268893321) (lf 139653010145376) (lf 10268893321) (lf 10268893321)) (lf 139100905971869) (lf 140202833862863) (lf 3547567)) (node (lf 88521223381137) (lf 5436448837) (lf 128108608413863) (lf 3350935))) (node (node (node (lf 1155085) (lf 3506545) (lf 1155085) (lf 1155085)) (lf 11611185293) (lf 121510599237843) (lf 13577312605488242360368)) (node (node (lf 99516339626131) (lf 117659019165736) (lf 99516339626131) (lf 99516339626131)) (lf 1387137825643986964) (lf 53332555767837) (lf 1153060609606910140)) (node (lf 51129505521685) (lf 12819325111) (lf 12986944728738600452128) (lf 3293463)) (node (lf 125905424130181) (lf 15906611405) (lf 128108608659625) (lf 3227975)))) (node (node (node (node (lf 872488965) (lf 3408215) (lf 872488965) (lf 872488965)) (lf 127005875314855) (lf 14966972559) (lf 132507057823949)) (node (node (lf 44532435656713) (lf 3473791) (lf 44532435656713) (lf 44532435656713)) (lf 16040583343) (lf 119311441649815) (lf 1007699)) (node (node (lf 10256632912558071889926) (lf 131953610063926) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12282290327) (lf 123709890928797) (lf 1153061708313116862)) (node (lf 14966595739) (lf 117111747289221) (lf 15504023779) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (lf 57727649128457) (lf 132505178579089) (lf 69826572574799)) (node (node (lf 10403094675) (lf 85772107743256) (lf 10403094675) (lf 10403094675)) (lf 132503030849681) (lf 123709622493337) (lf 17181769944)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (lf 16845873339) (lf 69825498701903) (lf 3219847)) (node (lf 2214830097) (lf 127008023044231) (lf 1062975421309026468) (lf 3473717))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (lf 1532077) (lf 14430134419) (lf 1080995317645164718)) (node (node (lf 29138736029701) (lf 1277980) (lf 29138736029701) (lf 29138736029701)) (lf 12550840499) (lf 14698569883) (lf 68727732019293)) (node (node (lf 1269787) (lf 139653278580836) (lf 1269787) (lf 1269787)) (lf 1135011022429913244) (lf 14967070935) (lf 3211529)) (node (lf 1351717) (lf 6241755205) (lf 1071984270166999238) (lf 3473729))) (node (node (node (lf 112709673787525) (lf 3539315) (lf 112709673787525) (lf 112709673787525)) (lf 15906218125) (lf 121510599237829) (lf 132507192107217)) (node (node (lf 99516339658901) (lf 138549740404776) (lf 99516339658901) (lf 99516339658901)) (lf 12685058213) (lf 68725718556749) (lf 2089087)) (node (lf 88521223397525) (lf 140200551833775) (lf 123710025212121) (lf 3473689)) (node (lf 810742502202318980) (lf 1695823) (lf 16175145189) (lf 3195211)))) (node (node (node (node (lf 2483134469) (lf 3539287) (lf 2483134469) (lf 2483134469)) (lf 127005338427527) (lf 62128917192783) (lf 132507057627309)) (node (node (lf 97317584773261) (lf 85771570872336) (lf 97317584773261) (lf 97317584773261)) (lf 62125695688745) (lf 999917878962176198) (lf 679987)) (node (node (lf 118207768879251) (lf 1753174) (lf 118207768879251) (lf 118207768879251)) (lf 1499289) (lf 139103053717709) (lf 141304359002337)) (node (lf 14966841505) (lf 125358017388676) (lf 59930430971973) (lf 3457321))) (node (node (node (lf 2617319431) (lf 3342691) (lf 2617319431) (lf 2617319431)) (lf 10920940892388331929608) (lf 1080978823360118928) (lf 13503521126143398363182)) (node (node (lf 14161240211) (lf 1245208) (lf 14161240211) (lf 14161240211)) (lf 132503030800529) (lf 1794139) (lf 8389615675)) (node (node (lf 18143619751945) (lf 126458199326806) (lf 18143619751945) (lf 18143619751945)) (lf 12550824091) (lf 12913288357932669026382) (lf 3293443)) (node (lf 6509830169) (lf 745549) (lf 61029942616103) (lf 3408183))) (node (node (node (lf 22541666164743) (lf 3285391) (lf 22541666164743) (lf 22541666164743)) (lf 3288703013) (lf 51132995624981) (lf 62129856946281)) (node (node (lf 46731190509573) (lf 125354795368476) (lf 46731190509573) (lf 46731190509573)) (lf 12550824083) (lf 53332555817045) (lf 1711436586065690716)) (node (node (lf 10537361555) (lf 138554572243056) (lf 10537361555) (lf 10537361555)) (lf 4228341815) (lf 17114587351) (lf 3293453)) (node (lf 55528894308389) (lf 7315496973) (lf 1071983720075411622) (lf 3178821))) (node (node (node (lf 918828891648401540) (lf 3219847) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228259887) (lf 972894631594852500) (lf 141303419363505)) (node (node (lf 117108525670533) (lf 117659824472116) (lf 117108525670533) (lf 117108525670533)) (lf 1499191) (lf 105181121531399715726983196) (lf 1720444884832075838)) (node (lf 121508719730843) (lf 175926021586976) (lf 141302345474257) (lf 3244315)) (node (lf 1368103) (lf 6375989319) (lf 1941613) (lf 3342667))))) (node (node (node (node (node (lf 155655) (lf 3375445) (lf 155655) (lf 155655)) (lf 56627600613383) (lf 14966989007) (lf 68727060930605)) (node (node (lf 11745239183) (lf 3473789) (lf 11745239183) (lf 11745239183)) (lf 7449600047) (lf 1540282755446358086) (lf 9445818464107210014928)) (node (node (lf 30238247673875) (lf 139650057355316) (lf 30238247673875) (lf 30238247673875)) (lf 1396146124410372118) (lf 139103322218715) (lf 141304358887647)) (node (lf 6936696433977169445004) (lf 21475229728) (lf 8302034753247350751392) (lf 3490077))) (node (node (node (lf 78582687194285503361908741) (lf 3211615) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1384489) (lf 12396644407632502292496) (lf 1080994217999302828)) (node (node (lf 7674638256168252850312) (lf 116557896908816) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7583703085) (lf 123709622509781) (lf 1859795)) (node (node (lf 14429642899) (lf 2064508) (lf 14429642899) (lf 14429642899)) (lf 1531963) (lf 9298167940976811278492) (lf 17249050849)) (node (lf 999903581619568790) (lf 56630151012359) (lf 13134568226422339960868) (lf 3309867))) (node (node (node (lf 79187223900077411688054791) (lf 3506533) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15637815465) (lf 6107619411) (lf 140203907735759)) (node (node (lf 46730922074131) (lf 126454038577176) (lf 46730922074131) (lf 46730922074131)) (lf 1466419) (lf 14967087323) (lf 16980599003)) (node (node (lf 1261025489527668744) (lf 126458870415456) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 139100906021021) (lf 123710025162959) (lf 3449251)) (node (lf 10805780625) (lf 1794255) (lf 13208337187768711561254) (lf 3359035))) (node (node (node (lf 84122371432583) (lf 3441009) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 1531270608053633044) (lf 13577312605488510992464)) (node (node (lf 83418980840616371454885892) (lf 100066832859176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 169328347856932) (lf 68725718605853) (lf 139105067180253)) (node (lf 981886983818403986) (lf 69823216705591) (lf 53332690051105) (lf 3277077)) (node (lf 10773348923201055662084) (lf 14832738501) (lf 62129454227497) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (lf 10846928735012546469894) (lf 16040714439) (lf 13429788193594314162220)) (node (node (lf 13892706439) (lf 3383707) (lf 13892706439) (lf 13892706439)) (lf 12819226791) (lf 122610110882003) (lf 9445818464106941382832)) (node (node (lf 47832447000599) (lf 123157516910646) (lf 47832447000599) (lf 47832447000599)) (lf 12282388631) (lf 139103053766813) (lf 1153061709118554334)) (node (lf 8117414155484147122316) (lf 1459212463857246212) (lf 9445746396616225063072) (lf 3211559))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (lf 57727649128487) (lf 132505178595473) (lf 69826572574823)) (node (node (lf 5570224147) (lf 131951059927056) (lf 5570224147) (lf 5570224147)) (lf 91882494582086001678942224) (lf 123709622509721) (lf 2105577)) (node (node (lf 14429905047) (lf 125358553464916) (lf 14429905047) (lf 14429905047)) (lf 11585104751532957909018) (lf 69825498701915) (lf 3162371)) (node (lf 1318945) (lf 127008023109831) (lf 1062977070778040516) (lf 3375413))) (node (node (node (lf 11208351879) (lf 3424615) (lf 11208351879) (lf 11208351879)) (lf 483375) (lf 14698586323) (lf 140203773452463)) (node (node (lf 15944596496389) (lf 92369446043676) (lf 15944596496389) (lf 15944596496389)) (lf 3959873587) (lf 14967070931) (lf 16846119099)) (node (node (lf 10805780629) (lf 126459138850916) (lf 10805780629) (lf 10805780629)) (lf 139100905906333) (lf 15101321423) (lf 3383707)) (node (lf 123705863938201) (lf 6241787981) (lf 131407143526599) (lf 3375425))) (node (node (node (lf 9887797121270329483268) (lf 3539313) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906218149) (lf 119311307530437) (lf 13577312604388730732592)) (node (node (lf 117108525670547) (lf 123156577386536) (lf 117108525670547) (lf 117108525670547)) (lf 169328347742228) (lf 68725987057741) (lf 1153060609606779068)) (node (lf 10477894764999764770828) (lf 140200551866551) (lf 1585320401457348640) (lf 3375385)) (node (lf 125906229502117) (lf 14832738445) (lf 16175145191) (lf 3293511)))) (node (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (lf 127004935774343) (lf 16040714383) (lf 132507057823917)) (node (node (lf 44533509398537) (lf 3506559) (lf 44533509398537) (lf 44533509398537)) (lf 16040452239) (lf 122609976631495) (lf 1007667)) (node (node (lf 10256777027746147745798) (lf 138550679928886) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 855784546461073558) (lf 139103322218701) (lf 1148555359906676926)) (node (lf 10805764239) (lf 125907840311429) (lf 15436906723) (lf 3375401))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (lf 10920688686960707141640) (lf 132506252353681) (lf 69826572574767)) (node (node (lf 12013707411) (lf 92369177608216) (lf 12013707411) (lf 12013707411)) (lf 97318390276241) (lf 14564368537) (lf 2056315)) (node (node (lf 18143619768341) (lf 139652204838996) (lf 18143619768341) (lf 18143619768341)) (lf 12819325107) (lf 69825364451415) (lf 3227907)) (node (lf 6509830173) (lf 117661570228358) (lf 1062977070777794724) (lf 3506485))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 14698569875) (lf 1144046262788145326)) (node (node (lf 46730922074117) (lf 116558702215196) (lf 46730922074117) (lf 46730922074117)) (lf 12148170899) (lf 16846119067) (lf 1711436586065690716)) (node (node (lf 1270064574820999186) (lf 131956831289446) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 1135011022429847708) (lf 17114587355) (lf 3293449)) (node (lf 29140078370853) (lf 7315497029) (lf 1071984270166999206) (lf 3506497))) (node (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488437388) (lf 119311307415701) (lf 132507192107185)) (node (node (lf 117108525703317) (lf 139649252048936) (lf 117108525703317) (lf 117108525703317)) (lf 12685058197) (lf 68725718556701) (lf 69827243532351)) (node (lf 121506840682651) (lf 17114325175) (lf 141302345490653) (lf 3490073)) (node (lf 1026919682631073957) (lf 5436465223) (lf 15638241449) (lf 3244363)))) (node (node (node (node (lf 4630618117) (lf 3178845) (lf 4630618117) (lf 4630618117)) (lf 127005875298439) (lf 53331750412305) (lf 139104127590605)) (node (node (lf 6493974569610265067656) (lf 92368640737296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719377) (lf 999917878962176150) (lf 1666398938913718322)) (node (node (lf 10268893319) (lf 1835104) (lf 10268893319) (lf 10268893319)) (lf 1482921) (lf 121510330736797) (lf 17249067249)) (node (lf 14966546575) (lf 125358554259588) (lf 59930162274341) (lf 3522857))) (node (node (node (lf 4764803079) (lf 3375461) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331913224) (lf 1728595) (lf 13503584176538181550126)) (node (node (lf 7748434236364146507923) (lf 116558433779736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 797232803100295312) (lf 6376104027) (lf 8523833435)) (node (node (lf 10330320810210796666888) (lf 131955757547606) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16845856923) (lf 12913288357382577635406) (lf 3318163)) (node (lf 6509830161) (lf 745551) (lf 57731273252903) (lf 3424567))) (node (node (node (lf 22541666164741) (lf 3309935) (lf 22541666164741) (lf 22541666164741)) (lf 7315267629) (lf 46734814781461) (lf 62129856946257)) (node (node (lf 46732801187861) (lf 126454307012636) (lf 46732801187861) (lf 46732801187861)) (lf 837769598330101906) (lf 68725987057755) (lf 208915598770268)) (node (node (lf 12550643867) (lf 139654083887216) (lf 12550643867) (lf 12550643867)) (lf 8523341883) (lf 17114587343) (lf 3211535)) (node (lf 55528088969221) (lf 14027432133) (lf 1908841) (lf 3195205))) (node (node (node (lf 918828892453707908) (lf 3375485) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 990909030104334484) (lf 132507057856721)) (node (node (lf 117110136348821) (lf 123157382692916) (lf 117110136348821) (lf 117110136348821)) (lf 34638307680295) (lf 105181121531399715726917660) (lf 1720444884831944766)) (node (lf 88521223348365) (lf 21475344432) (lf 123709890896033) (lf 3277083)) (node (lf 30239724216359) (lf 7449731143) (lf 68727060930661) (lf 3178833))))) (node (node (node (node (node (lf 141838207991812) (lf 3391829) (lf 141838207991812) (lf 141838207991812)) (lf 30239724199943) (lf 16040730831) (lf 68726792429645)) (node (node (lf 13892722831) (lf 3506557) (lf 13892722831) (lf 13892722831)) (lf 11879702695) (lf 1540282755446358038) (lf 9445818464107210014896)) (node (node (lf 47830433718291) (lf 1490998) (lf 47830433718291) (lf 47830433718291)) (lf 1396149973036613654) (lf 123709890977949) (lf 141304358887615)) (node (lf 8117288054694580748428) (lf 1613893) (lf 9445746397716005191840) (lf 3522845))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (lf 26940786663461) (lf 12396716465226540220432) (lf 1135039063399170220)) (node (node (lf 7674638256168252833928) (lf 117657408552976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288670225) (lf 14564384981) (lf 1859763)) (node (node (lf 118209782145171) (lf 2080894) (lf 118209782145171) (lf 118209782145171)) (lf 4228341811) (lf 9298154428528259072156) (lf 141304224686305)) (node (lf 999903581619568782) (lf 56630687883271) (lf 130307766132933) (lf 3326251))) (node (node (node (lf 10134560903) (lf 3539301) (lf 10134560903) (lf 10134560903)) (lf 8560081976655523119240) (lf 5839151123) (lf 140203907735727)) (node (node (lf 29139004465171) (lf 131951596797976) (lf 29139004465171) (lf 29139004465171)) (lf 3691421747) (lf 14832853203) (lf 16980598971)) (node (node (lf 10268893333) (lf 131956428636256) (lf 10268893333) (lf 10268893333)) (lf 103915996946589) (lf 140202833862871) (lf 3457285)) (node (lf 15100813465) (lf 14631420108) (lf 13208364209916567142438) (lf 3391803))) (node (node (node (lf 84122371432581) (lf 3457393) (lf 84122371432581) (lf 84122371432581)) (lf 15906250925) (lf 12544200348022960848916) (lf 13577312605488510992432)) (node (node (lf 86321931657363) (lf 1376296) (lf 86321931657363) (lf 86321931657363)) (lf 169328347856916) (lf 53332555767885) (lf 141304224653533)) (node (lf 1286173) (lf 69823216672815) (lf 53332555735073) (lf 3211543)) (node (lf 125905692598437) (lf 15906480325) (lf 132506789404901) (lf 3162439)))) (node (node (node (node (lf 9798992004) (lf 3539285) (lf 9798992004) (lf 9798992004)) (lf 10847144907794660253702) (lf 13893165199) (lf 13429788191944442740780)) (node (node (lf 13892968591) (lf 3408255) (lf 13892968591) (lf 13892968591)) (lf 11745419407) (lf 119311441748167) (lf 9445818463007429755056)) (node (node (lf 47832446984211) (lf 125356540198966) (lf 47832446984211) (lf 47832446984211)) (lf 12819292327) (lf 123709890928845) (lf 1153061709118554302)) (node (lf 8117414157133615890572) (lf 1459221259950268420) (lf 6913040483) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (lf 57727112241161) (lf 132506252353741) (lf 62129856897103)) (node (node (lf 82814444134824463330082835) (lf 138548129792016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318524493969) (lf 14564384921) (lf 2105561)) (node (node (lf 118209782145159) (lf 126458065109076) (lf 118209782145159) (lf 118209782145159)) (lf 12819341499) (lf 53332690001999) (lf 3187075)) (node (lf 2214830105) (lf 118211393151111) (lf 1062977070778040484) (lf 3391797))) (node (node (node (lf 13355835527) (lf 3457383) (lf 13355835527) (lf 13355835527)) (lf 163831125229612) (lf 14295916691) (lf 131407143362735)) (node (node (lf 29139004497941) (lf 98966515908636) (lf 29139004497941) (lf 29139004497941)) (lf 3691405331) (lf 16846151899) (lf 1144052860663316666)) (node (node (lf 10268876937) (lf 131956697071716) (lf 10268876937) (lf 10268876937)) (lf 851282596235411612) (lf 17114603743) (lf 3408135)) (node (lf 123705863938193) (lf 7315529805) (lf 127008828350631) (lf 3408193))) (node (node (node (lf 9887797121271134814221) (lf 3359091) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12684992653) (lf 121510330785989) (lf 132507192107241)) (node (node (lf 117110136283283) (lf 125355600674856) (lf 117110136283283) (lf 117110136283283)) (lf 12148170917) (lf 53332555702301) (lf 1139548160517701820)) (node (lf 10478164982626875818004) (lf 17114325179) (lf 1585320401457250336) (lf 3408153)) (node (lf 125905692565637) (lf 15906480269) (lf 132506789404841) (lf 3342663)))) (node (node (node (node (lf 2483101701) (lf 3473751) (lf 2483101701) (lf 2483101701)) (lf 100617059360903) (lf 8781650092566125265038) (lf 139104396091597)) (node (node (lf 82209907429036952849072136) (lf 3539327) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1450033) (lf 118211661586583) (lf 811091)) (node (node (lf 10256777044238822162438) (lf 139650191573046) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1499317) (lf 123709890863261) (lf 17249067261)) (node (lf 12819112087) (lf 125908377182341) (lf 1876069) (lf 3408169))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (lf 10920940892388331929636) (lf 1080987069898670284) (lf 69826438291535)) (node (node (lf 12013723795) (lf 98966247473176) (lf 12013723795) (lf 12013723795)) (lf 132503030833321) (lf 15101272217) (lf 8523849851)) (node (node (lf 13745439023113) (lf 123159664394326) (lf 13745439023113) (lf 13745439023113)) (lf 12819325083) (lf 69825364418639) (lf 3252619)) (node (lf 2214797329) (lf 126457663250566) (lf 1892455) (lf 3522869))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (lf 12483674284) (lf 981902380739747986) (lf 1144045712428351662)) (node (node (lf 46732801155093) (lf 117658213859356) (lf 46732801155093) (lf 46732801155093)) (lf 12550856883) (lf 9224371956933029675162) (lf 208915598884972)) (node (node (lf 1270064576834273307) (lf 138553901154406) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 1135011022027194524) (lf 140202699579599) (lf 3178765)) (node (lf 55528357437477) (lf 5167947789) (lf 1044962122311188646) (lf 3522881))) (node (node (node (lf 112710479126669) (lf 3449251) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 990910679573217476) (lf 132507192074417)) (node (node (lf 99516071190661) (lf 100067638165556) (lf 99516071190661) (lf 99516071190661)) (lf 12148056213) (lf 68725718491165) (lf 69826438225983)) (node (lf 103914386186381) (lf 17114325167) (lf 123709890961617) (lf 3522841)) (node (lf 1026915284316102788) (lf 6376005711) (lf 16175145129) (lf 3260747)))) (node (node (node (node (lf 2483200005) (lf 3277149) (lf 2483200005) (lf 2483200005)) (lf 819750800968704134) (lf 62128917192781) (lf 139104127590573)) (node (node (lf 7674566190327676371080) (lf 98965710602256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7583703087) (lf 972895731106496662) (lf 2056419)) (node (node (lf 14429659287) (lf 1867876) (lf 14429659287) (lf 14429659287)) (lf 1482905) (lf 139103053717661) (lf 17249067233)) (node (lf 14966841499) (lf 1630279) (lf 13134568226422340206660) (lf 3162411))) (node (node (node (lf 2617434119) (lf 3391845) (lf 2617434119) (lf 2617434119)) (lf 11342766245) (lf 5839167571) (lf 140203907735783)) (node (node (lf 1220629) (lf 117657945423896) (lf 1220629) (lf 1220629)) (lf 1080961229026328744) (lf 6376087635) (lf 8523833403)) (node (node (lf 1261025489527685140) (lf 138552827412566) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 9224227824150620029082) (lf 123710025195735) (lf 3326211)) (node (lf 10805813401) (lf 181425459019852) (lf 61029808136231) (lf 3473719))) (node (node (node (lf 22541666230281) (lf 3342703) (lf 22541666230281) (lf 22541666230281)) (lf 7315234853) (lf 51132995510293) (lf 62129856946225)) (node (node (lf 46732801122309) (lf 131951865233436) (lf 46732801122309) (lf 46732801122309)) (lf 1482805) (lf 53332555816989) (lf 141304224768237)) (node (node (lf 14698127515) (lf 139654889193596) (lf 14698127515) (lf 14698127515)) (lf 4228309039) (lf 9371954918371161194702) (lf 3457297)) (node (lf 29140078338053) (lf 14832771277) (lf 62129454243941) (lf 3227973))) (node (node (node (lf 1216014783430656015) (lf 3391869) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 4228243495) (lf 990910679573102740) (lf 132507057856689)) (node (node (lf 117110136283269) (lf 125356405981236) (lf 117110136283269) (lf 117110136283269)) (lf 34638307581975) (lf 105181121517887267174711324) (lf 1720444884026638398)) (node (lf 103914654638229) (lf 21475344416) (lf 141302345474209) (lf 3326235)) (node (lf 56628003282983) (lf 7449862223) (lf 62129722662989) (lf 3211601))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25861d0852f0909 0x1dc44b1c877105d 0x259e35b86fc92cb 0x11824b4c43f090d) (w 0x1bf24b5c6d50d26 0x220441f496d8d26 0x122a4b8c86312df 0x25ce3b6874d1022)) (q (w 0x35c17349758286 0x126a4bcc2c712ef 0x2234408497b8aae 0x25fe44687b892fb) (w 0x4fc18189818eda 0x261606b8983858e 0x20b44c3c88110fd 0x15b44c5c6d51313))) (q (q (w 0x263e30384ed131b 0x26461f483e50319 0x264e02d805d000d 0x17524cac2950121) (w 0x43409f49978d4e 0x266e31686fa9333 0xf1c03e80830141 0x2676350870c8107)) (q (w 0x11e430880330735 0x113436286e908ee 0x26864be876c933f 0x1a5418149a3890e) (w 0x22443e089a58dfa 0x205440c87450e92 0x26a62a183c6934f 0x1a6c24349ab8a9a)))) (q (q (q (w 0x26be076800e935b 0x26c623b84790066 0x26ce37486a108f1 0x118a4dac6c30dd1) (w 0x47c24e49b7887e 0x26ee446888a9373 0x47400749bd90fa 0x269c243411d8232)) (q (w 0x6bc068813c937f 0x27064c38862827b 0xb9a4e1c6650daa 0xc3c11149c5819e) (w 0x1c5c4da4223851a 0x24cc308892c938f 0x163c2e049c99262 0x273625a89189397))) (q (q (w 0x12dc48e49cf9176 0x1e024e9c8bb13a3 0x275641687819102 0x275e408888d1009) (w 0x27663d888770f05 0x1f3a171c2e302e2 0x21ec3f949db9102 0x277e36186ec93bb)) (q (w 0x222c4f0c88d1055 0x1a724f2c56f13c7 0x95a437c74d10de 0x1c5c35949e786ee) (w 0x27ae43b87b093d3 0x27b64278869102d 0x201a4f7c97f0f59 0x27ce41689f19102))))) (q (q (q (q (w 0x1eb24f0c9e11021 0x20d441949f58e9a 0x15bc4fcc7d513ef 0x27f64ed87ae93f7) (w 0xcae261832b02b1 0x1e0c261c8771011 0x1272233c17108ce 0x1a4c37c49ff8a92)) (q (w 0x280e3a488949403 0x1bf2502c6c30dd5 0x22343e64a0786c2 0x1de643d87789413) (w 0x1f32089c7670225 0xe0c180876792fe 0x28360df81a09417 0x283e3e889eb05d9))) (q (q (w 0x1ee41804a1186f6 0x285616382e89427 0x249450bc717124d 0x286e44688609433) (w 0x18443784a1d9092 0x1cf639e876a943f 0x1e123b5c7670705 0x20ac2b747858e92)) (q (w 0x1e9441387f89443 0x3a511c24f077e 0x1d043d34a2581de 0x25b424247a7849e) (w 0x28a634c85a2944f 0x95a515c34b0dd9 0x156c4dc4a2d8d8e 0x28c628f8478945f)))) (q (q (q (w 0x28ce285851d078d 0x1bc251ac8810f5d 0x28e62908a378c2e 0x1ed251dc32111cd) (w 0x28fe4068a3d906a 0x290e2328a4185d2 0x12bc48d4a45858e 0x210c434880a948f)) (q (w 0x292e2d184651493 0x95a526c9f30ae1 0x2824445436d86da 0x293e4fe83849413) (w 0x2032526ca4d08d1 0x17ec3784a51906a 0x29562a484a094a7 0x1bf252bc88d1091))) (q (q (w 0x14542c14a598d7a 0x297628683c694b7 0x93a52fc69b08c9 0x153c2c547a58f4a) (w 0x286c4454a61838e 0x298e28c8a2a9437 0x1314532c3e5078d 0x162c2c6840b14cf)) (q (w 0x11540b084d694d3 0x29ae504899a82c3 0x3a536c96d090d 0x5c2537c1210236) (w 0xeb448d4a7189e2 0x1ee41b0830694e7 0x1eb438a874d124e 0xb7406782e7066a)))))) (q (q (q (q (q (w 0x29d6162890711f2 0xc1453bc76706fd 0xa3438a892706c2 0x2dc53a831d043e) (w 0x234c35581b1058a 0xf941e3850b0992 0x40c0fd847908f6 0xc1253ac313120e)) (q (w 0x1eb453cc74d0f72 0x3fc47c82c705ce 0x29d405f80b1001e 0x12740818313120e) (w 0x220a53ac44b03f6 0x29f61738a7b93d6 0x29fe06784f10db2 0x249a540ca331361))) (q (q (w 0x29fc35b8a838ab6 0x21dc4414a85858e 0x2a2653d86d8950f 0x76c35a8a8b85da) (w 0xc6418588e70d56 0x2892542ca85120e 0x2a1447c8a2581fe 0x16b423d891f017e)) (q (w 0x146c1f583e5124a 0x234c26c84c5078e 0x2a12546c44b1502 0x293c1764a8589e2) (w 0x95a547c1db0552 0x844120823f04ea 0x1b8c4918a8f11ce 0x2a1449287230d8e)))) (q (q (q (w 0xe441f383e9123e 0x23e435584cf078e 0xcc00780ef016a 0x2a3423c8477017e) (w 0x29d454088d30362 0xed448c844b0d66 0x173c2e885cb00aa 0x13c42fe86dc8dc7)) (q (w 0x1c5c38e893f127a 0x220c1bf83611282 0x1ec43a187450f9e 0x242c16382e70f5e) (w 0x13c436c4a758426 0x1c8c4a0893f0d6e 0x2a3c49e4a858e3a 0x1ec43a28883150a))) (q (q (w 0x29d447581db05da 0x18a4344872a94eb 0x2a36074800e950b 0x6d453a4a9181f2) (w 0x3c42d888d71272 0xc7c47d80330062 0x27f41734a75817e 0x3c05981a09527)) (q (w 0xa3c0a3814d14ea 0xc8418d821f051a 0x24f438e894094eb 0xdfc1548361152b) (w 0xaa45054a97870a 0x1c8c4a0893d06c2 0x16bc49c4a998e2e 0x1adc2fe8a949537))))) (q (q (q (q (w 0x6a254ac6d90dba 0x6f445380a50296 0x1324292414b835a 0x11ec23c8a810726) (w 0x46c53782dd0d56 0x299c23c4a9d828e 0x1b3a533ca9108f6 0x2a4612a84cf0e06)) (q (w 0x1b5a54fc5af1259 0x25fc43e4aa1937a 0x112c533849c9547 0x28bc350871494cf) (w 0x2a8c1804aa58ab6 0x2a9e35b83610db2 0x2aa645e831b1211 0x11e416e86e10d55))) (q (q (w 0x112c53381470236 0x12742948a069557 0xc1c18081030d2a 0x1f343a687b91116) (w 0xc02556c3610706 0x29dc1804aaf86c2 0x276c43f4ab186c2 0x1e5a559c37f13b7)) (q (w 0x8dc55ac7af1102 0x76c15485e505ca 0x1e6443b87d0956f 0x1346268855e9573) (w 0x2aee0d481a10816 0x2af635586e108f1 0x1aaa55fca930709 0x1d2c4444ac18d9a)))) (q (q (q (w 0x13c454482e49587 0x2b1e0da8ab0958b 0x3a564c69b05cd 0xc2c1914acb8162) (w 0x2b3e0d681a8959b 0x18ec1df89dd10b1 0x8da569c36315a3 0x112c5404ad583a6)) (q (w 0x289a56bc055076a 0x1d143a488911032 0x14c418087bd0f82 0x21dc40a4ad986c2) (w 0x2b6e2428891102b 0x2b6434a869b140e 0x2b0c36b4ad98a62 0x1b0c3864ac38f86))) (q (q (w 0x1ef643b87bc95bb 0x1bf41808adf9122 0x2b8e43a873495c3 0x189a572c0070f46) (w 0x2b9e2d685b104da 0x1e62574c34904ad 0xd0c5744aeb90ee 0x1c57187f495d3)) (q (w 0xd8c31d4ae3877e 0x2bb635b89670df2 0x44a577c0230471 0x44e00387310e66) (w 0x180c276898b0ad1 0x1d0c43f86d89317 0x2bce4c486d895e3 0x3a57ac39715cd))))))) (q (q (q (q (q (q (w 0xb1c1724af78246 0x2bee43a87f495f3 0x6aa57ec5310909 0x284a57fc33b066a) (w 0xd845054a138e9a 0x57c28684d69417 0x2c0e16982569603 0x16ba582c3610705)) (q (w 0x1a641804b078c3a 0x2c2e16383009613 0x95a586c077013d 0x2972587c345069a) (w 0xcc1f84a5d8a42 0xf1c12b800f0c46 0x62c0af815d0166 0x2c4652e8b0f031e))) (q (q (w 0xf1c00786c502c1 0x2974588807700e2 0x3c018827482c3 0x62c36380b304ae) (w 0xf8c04c86ef031e 0x2c3c0b0843707c2 0x26652e828f0122 0x1bf20b0c1db0b45)) (q (w 0xcdc1bc418b93c6 0x1cfa1bcc1a90346 0x1a6c180473f8e82 0x1a5c2cf474188c2) (w 0x1d0c403883f08c2 0x2c4616b86aa907f 0x16b2589c9f70ad1 0x15b258ac461070e)))) (q (q (q (w 0x20d440c4b17905a 0x2b3258dc7c11633 0x76c11b4acd85de 0x1aaa58fc5e5163b) (w 0x21f436c4b2189a6 0x1214408874d1647 0x2c9627486b7087e 0x2b82593c3611615)) (q (w 0x1b143554b2986c2 0x13362af84cd1657 0x2cb627580dd08c5 0x15c2597c4b90d65) (w 0x27e41bf49899312 0x17f44894b318ada 0x10fc2424b33921e 0x1acc24884b8966b))) (q (q (w 0x2cde22c85cb0ac2 0x6ec59ccab30db1 0x27f41bf4b3b89d2 0x6ec59fc2e7167b) (w 0x2d0647f80d7058e 0x21f43a687b91615 0x16bc5a04b4391f2 0x2d0c36a85fb0bfa)) (q (w 0x186c1e34b4189d2 0x2d0e34686870806 0x1c4c35a83591675 0x22ec2e88b370e1a) (w 0x2bce579856c966f 0x2cee34682670d09 0x1c325a2c9e10ad9 0x12443594b478922))))) (q (q (q (q (w 0x129c3594b498e26 0x17ec2fe8a9e9697 0x1d0c35a887f0dae 0xdfc2ad87cf0e1a) (w 0x87c11f8b4b0376 0x2d241ac828d061e 0x17f454d4b4d80aa 0x1d0c43f86d70bf6)) (q (w 0x8fc0dd837f0f9e 0xd64146830f043e 0x102c38687130d6a 0x2a6e02a8b4d076a) (w 0x17ec2d78b0b1665 0x1d0c3dc887f0dae 0xdfc3e687cf0e9a 0x6ec5a7c8f9169b))) (q (q (w 0xc3c10f831d047e 0x1c4c35a8359051a 0x7ec1da840b0e1a 0x2a6c240865900aa) (w 0x2a6e2e585d10b9e 0x2d325a8c2a90705 0x9045a189010376 0x1b2412b831d047e)) (q (w 0x15410f81fb0d6a 0x2d4e5a18256969b 0x1c345aac40b0769 0xd64146836f169a) (w 0x87a5a6c48100aa 0x1c4a5abc2870482 0x1545a68b5996aa 0xc3c5ac4b4d8902)))) (q (q (q (w 0x172c02a8481169a 0x2cdc54d85cf0ba2 0x9045a94b4d9176 0x1c3410f86c90d96) (w 0x1244146830f1262 0x2d4e02a8b491696 0xa1c5adc6cb04ad 0x102c3468b3b0e1a)) (q (w 0x2d4c49e83b50806 0x2cdc54d8b4d0d66 0x22ec2e885cb00aa 0x2cde4ed86d69537) (w 0x6ec5584b4d870a 0xc125aec2c716a7 0xb1c2458b5f9636 0x2d8e2988b61821a))) (q (q (w 0xe7c5b2cad9120d 0x19742b74b6783f6 0x21fc41986f90dae 0x1d343a187491116) (w 0x1adc3e687cf0faa 0x2da615488e68cbb 0x197632e8b6b870a 0x19725b6c6050dad)) (q (w 0x2d3232ec5310376 0x1a3434282970bf6 0x17442e584031246 0x19740dd8055076a) (w 0x1976493891b0d6e 0x249a5b7c65f0dad 0x19741098b6596ca 0x19760fd839f1236)))))) (q (q (q (q (q (w 0xb940e981db153d 0x17ec3e787430f5e 0x1dda54fcb4d070a 0x2d2c48c47778e96) (w 0x19762e5865d16e3 0x22ea5b9c5530939 0x50a32eca9b0cba 0x108c2b74b758206)) (q (w 0x17f4343890096ef 0x3444674b798bf6 0x20b420c8570919f 0x21fc48087430d1a) (w 0xd845a0c6d51682 0x24145bc86b70376 0xc7411f824111ee 0x173c2e885cb03f6))) (q (q (w 0x2d025bcc21309d2 0x16bc0dd83610bf6 0x23fc35b823f0482 0x172c0fd88f7120a) (w 0x84c27485cf0ba2 0x130c44148f796f2 0xe1c36a84691683 0x2de62d785b10bf6)) (q (w 0x203436c869308c5 0x1ed43a287491106 0x13a44bc8b7b8f62 0x241c18e88f701ae) (w 0x1cd400348f78426 0x2de44a94b7d8e6e 0xbb434a81d303b6 0x2de62748b7b05ce)))) (q (q (q (w 0x1a6c3a2880908c5 0x2dec36c82e71106 0x2e063b7814496ff 0x173c2e58b7911e9) (w 0x22ec06b8a9b11ee 0x275c57e4b798cba 0x118a5c1c43f08c6 0x1ebc40382e90d36)) (q (w 0x35c2748b7e970b 0x2de435b865d1176 0x2e1e26a80bc96f3 0x7c4355800f0d9e) (w 0x2e2612a82ef05ee 0x2e2e368821f0646 0x1a1c34683e10c51 0x2e3e12986ce971b))) (q (q (w 0xe6435581f30786 0x2e2c01a830b062e 0x1b542fd85af0b5a 0x25aa5c5c6d10d6e) (w 0x16bc2d885fb070e 0x241418b821f1712 0x1b44403887f1716 0x6924b5c4e908b2)) (q (w 0x14c45924b9182ba 0x11642b084b8964b 0x247c2fe89229727 0x9441438b8d172b) (w 0x2de447c8317043e 0x22ec54d865d11ee 0x172c2e886d100aa 0x6ec1b08b50972f))))) (q (q (q (q (w 0x2e6647389071246 0x2b641b08b5111d5 0x1f3c5cc4b518376 0x2e5c36a887f0e86) (w 0x87c1288287171a 0x15435b88f9062e 0x2de427486d10ba2 0x22ec54d865d11ee)) (q (w 0x2e3654d89270b96 0xe1c3a0c8090e81 0x1d0c2d887450f76 0x25ac5c483611106) (w 0x124c24789071716 0x23e418b821f1726 0x2de43598b8d124e 0x197422c84e911ee))) (q (q (w 0x172c02a81fb1536 0x197636888bb0b9e 0x1d343a287b90e81 0x2b023a0c87d1106) (w 0xd40f948f788a2 0x2a6e06b8b7e92d7 0x217a5bcc4e911f2 0x17ec3444b898f4e)) (q (w 0x1b545c6c4191717 0x20b44418b978ae2 0x201c40487430e8a 0x2ac44834b9b89d2) (w 0x2e6c27484610d36 0x4fa5cec6b70376 0x1d3424e876d0206 0xc0457087b90a52)))) (q (q (q (w 0x1a6c22e890706c2 0x21f45cb445d887a 0x1cc25cbc4e91056 0x18ec003885910f6) (w 0x281c37d81090a66 0x222c4838361060e 0x3545cb874d0f72 0x2e7422e8463018a)) (q (w 0x87c13b82871736 0x7ec2db8b79062e 0x1adc2e885cb00aa 0x196445d81bb09d2) (w 0x158437986d10e56 0x23e222ec65d0d5e 0x2a6c22e8b79863a 0x117645d84e90d6e))) (q (q (w 0x1f3a5cdc3d50da9 0xe0a5cec38315e2 0x2e5e3e68b97052e 0x2e7e483821311cd) (w 0x1e621cec0350739 0x23e24b1c57112c6 0x1d2c3ce4ba181ae 0x1f0e3a587c28f3b)) (q (w 0x28525d1c21104ad 0x57412b4a1581ae 0x1ede3a587b6974b 0x93a5d3c38b123d) (w 0xf9c1cc4ae595ca 0x2eae18b821e9753 0xf0c35586cf04aa 0x3c1cc845305aa)))))))) (q (q (q (q (q (q (q (w 0x1542d685af006a 0x108c4b18234975b 0x248c45182a900be 0x28447389638376) (w 0x95c5d7c28f050e 0x1aac5d686cb0e3a 0x114c16a83dd07d2 0x7b4007839900d2)) (q (w 0x16bc01a81d303d2 0x7a602a81fb0b5a 0x95c1f783e1175d 0x7ec38e86cb0c4e) (w 0x114c16a86ab124e 0x7b40f8800f00d2 0x2eb6368805503a6 0x189c5d7c71d124d))) (q (q (w 0xf9c18b821f04a2 0x7a418e8bad0b62 0x2e120f4c6d100aa 0xe1c2d84bad81ae) (w 0x201c5d6846903a6 0x2dec1734bad81ae 0x35c5d8c69516f7 0x13a447c8bb39536)) (q (w 0x2ede2748bb2976b 0x172c22e81e91769 0x13a422c88bb0b9e 0x2ecc45d41e98cba) (w 0x1e8c1274bb589d2 0xc041ac87149773 0x2ef65a084629777 0x1a4c36a4bbf8daa)))) (q (q (q (w 0x2f06402887d08c6 0x2f0e34a869b177d 0x20243a288830db9 0xe420d8ae29013) (w 0x20b40a2813f0ae2 0x1b5443f87430ede 0xe2434984410886 0x20242348463174e)) (q (w 0x247c2fe81bb09d2 0x1a442cf48099246 0x20265d78808978b 0x20225e3c7f5077d) (w 0x7a432e88bb08ba 0xd1c1a082569013 0x2f2e4ed86dc9793 0x21fc23086930db1))) (q (q (w 0x248a5e6c743100e 0xa1431e4b6996d2 0x1f3c43183830cce 0x1ae436a887f0e86) (w 0x216420d841f077e 0x1cdc3fa87310e66 0x21a443347338e6a 0x19b45e7c83110cf)) (q (w 0x14a438a4bd18ae2 0x15b435a835917a7 0x1f4441786d50706 0x1e643a1874510fe) (w 0x1ccc4c9823b0f2e 0x6ec2f282a917a2 0x247c49188e7172a 0x13a40fd85b70e3a))))) (q (q (q (q (w 0x3142e8831d124e 0x2ed4404845d11f2 0x7a645d865d03d2 0x11764a8871712a5) (w 0x1cce38b871d12b5 0x1ccc4af872312b9 0x1b0c5a386b28e67 0x2d1e49389251013)) (q (w 0x95c10f86c71621 0x1a3459d82870482 0x15540af84d68483 0x172c5a344d78d92) (w 0x16ba50cca190ba2 0x8fc1e382570c42 0x1c3410f86c90d96 0x2d24248828d061e))) (q (q (w 0x1dba5a3c0550d66 0xe625eac7af1102 0x9a40f94bd7806a 0xe641f286f105e6) (w 0x2b325ecc5ad006a 0x18745ec4acd847e 0xbcc13481f497b7 0x8dc55c8b9897bb)) (q (w 0x247c49185e50552 0x95c5ed86170432 0x1aac36286c7078e 0x74c0fd826d159a) (w 0x2e625edc23f11ce 0x2e143e888f9062e 0x1e5c3cc87430e8a 0x248c2f282a9046e)))) (q (q (q (w 0xf7c469868501a2 0x1b1426c8a5d0a46 0x2f7448f86eb0de2 0x8fc4738bdb17b2) (w 0x7ec2b086b3091e 0x11642e785d10b96 0x22ec0f48a19075a 0xaa458f4bd983a6)) (q (w 0x248c47c891f17b7 0x1d143cc8bdf91ce 0x10640dd856f105e 0xe7622c839d07e2) (w 0x1ebc4038a5f05d1 0x2f8e0e080a697c3 0x1d0c5f2c7cf0709 0xaa406b8be117cf))) (q (q (w 0xe1c473892311f2 0x9ac294839d0b5a 0xc5c1898257093a 0x6ec2e785cb0432) (w 0x22ec0fd81d3047e 0x2ab21cec3ad078e 0x239c49189070552 0x1b14363839d155b)) (q (w 0x28642e786ab0dc2 0x6ec56686af03d2 0x7ec5ec8723047e 0x344469439d9176) (w 0x201c52e846317c3 0x179411b87971102 0x136447382a9123e 0x16b45ee86ef1246)))))) (q (q (q (q (q (w 0x1a84229800f006a 0x172c02a839d087a 0x1c8c11f83ad0b9e 0x7ec45d81d317b2) (w 0x2f764b78796873b 0x1f5c336874b10d9 0xaa42f284230e97 0x239c48f88a31732)) (q (w 0xa3c14380a11246 0xf840fa8317043e 0xf1c014802d0c3a 0x1aac2298451001e) (w 0xe742fd86df04da 0x173c02a823f159a 0x22ec0f48a19075a 0x2aba0facbd90e46))) (q (q (w 0x241c5cc87d10f7a 0x1a60148068873b 0xba23dec9ef155d 0x1c8c4914acd81ae) (w 0x2fa61638ab097b3 0x8940fd8b5d173d 0x23e445d81e91432 0x35c4674b9f863a)) (q (w 0x1b1c57f86aa919f 0x2e605c82dc95ff 0x1cb4397875100c5 0x1a545034beb800e) (w 0x2fb63dc888b155e 0x6ec2b7882b0e9a 0x2fc621188a297df 0x22725f9c553078d)))) (q (q (q (w 0xe0a5fac1a90382 0x57419f4bf78fa2 0x2fee4b2857097f3 0x8ec39b87351325) (w 0x247c1df85e50fea 0xf24583852d0a66 0x222c3cc83c70dfa 0x1aac3a687450d8a)) (q (w 0x1a5416787cd0fa2 0xe745cc8361058a 0x239c1548659120e 0x2ff630f85ae873b) (w 0x35c5ffca8f123d 0xc5c47c8bfd1803 0x2bfc1ce821904ae 0xe7647381bb03f6))) (q (q (w 0xc5c47c80d7151d 0x239c0dd8055043e 0x5cc17c4c03923e 0x8640b283230696) (w 0xf1c5838c0304aa 0xe74354845308a2 0xeb42e781a90356 0x7a450c8b9f03ea)) (q (w 0x2621cec5cb1176 0x26614780910382 0x247c3e788811759 0x234c2758a8f070a) (w 0xc5c47c80d70132 0x15841ce828f043e 0x19641d685cf00aa 0x172c45d82a90376))))) (q (q (q (q (w 0x2ab204ccb9f11ce 0x7ec2498497025a 0xa34187821e873b 0x300447c4c0380aa) (w 0x2ab41e38317160e 0x26424884950aa6 0x173c0fd839d1806 0x6ec32c81f5075a)) (q (w 0x172c45d81e91432 0x2ac204ccb9f11ce 0xf1c36286ab058a 0xa1c56786870c2e) (w 0x87c483828f051a 0x1bc20fac72303f6 0x185c1ef8b4304ca 0x1b1436383c704ae))) (q (q (w 0x7d410c830b0d56 0x1244249848f0482 0x15449187230d66 0xeb42e785d10b96) (w 0xe7634a86fc83eb 0x26040a1448f955e 0x2640fa4aad860e 0x2660f48a19173e)) (q (w 0x1a0fac9f10edd 0x249250cc72f0e5a 0x118a04cc1e90132 0x1eb20f4c743100e) (w 0x21a43cd4acf92fa 0x8d4600c773173f 0x1cdc39a8993028a 0x1222601c3bf0fea)))) (q (q (q (w 0x10fc08689991342 0x206450186f8980b 0x15bc34a8afd07f2 0x2f6c2978acd0e66) (w 0x1fd41c783bf03b6 0x1cd439787370fb6 0x17408380070e5a 0x51409f846500b6)) (q (w 0x1e543d688051056 0x6ec06b843f0eda 0x15b2501c4db09ce 0x6c42b64c0789d6) (w 0x302e5af84889813 0x122a606c10d058e 0xdd438a4c0f8206 0x304e34a86d89823))) (q (q (w 0x1d2443e87c1060a 0x122440888190e9a 0x241c21f84e9021a 0x2f4a40cc39f03f6) (w 0x20cc36c856d0d6a 0x1f543a1874910fe 0x23e23a4c3850f9e 0x206640c8bd3862e)) (q (w 0x4fa60ac317122d 0x206260bc46303ea 0x25fc5cb4819976e 0x25043958361155e) (w 0x4144c94b978ac2 0x2c5a60cc13f028a 0x87a58bc7430a52 0x1a4c58a4c1b863a))))))) (q (q (q (q (q (q (w 0x1b7436c89390bf6 0x13a443f8807152a 0x2c560848142952b 0x2a543a187cf152d) (w 0x306c10888eb0376 0x2ed447d83171216 0x173c2e580551032 0x249432e80991176)) (q (w 0x2e140ed89389033 0xaa45f380d7175a 0x173c2e5821311d6 0x2a56391893d0376) (w 0x2e0c54a8be91215 0x35c0dd81fb073e 0x2f9254ac717124e 0x117254bc2a90376))) (q (q (w 0x1b440e981db0b62 0x12142978c0288bb 0xe1c22e8acd0596 0x1d0c3d7880708ca) (w 0x280c3a68811152e 0x245c10988f50552 0x173c2e581fb0e66 0x136c27387170da2)) (q (w 0x6ec602843f152a 0xefa22ec39f01ae 0x1fd45018063083a 0x1cd439787370ea2) (w 0x42c00c80070e5a 0x514232856f020e 0x1db4402882b027e 0x14c457e88110e9a)))) (q (q (q (w 0x7ec1cf843f08ba 0x139c06b81bb0da2 0xf1a22eca9509b6 0x21dc3b8472d82be) (w 0x4fc501c7d10ee3 0x117622e891a952b 0x2a5e08180bf027d 0x2e164688ad911c5)) (q (w 0x29455d805716e9 0x106421188a10382 0x1d343b6882b0ade 0x2b6457e89131022) (w 0x6ec2b0839f0a62 0xa3c1468287124e 0xc5c5c2831d043e 0x23e402a81fb073e))) (q (q (w 0x206438b872308ba 0x2dd621f88bb0132 0x2d162988b4515f9 0x30525c2c43f182d) (w 0x13ac0688c05168a 0x6ec1cf843f16ea 0x206438b845d11f2 0x1f3a5bac8bb0132)) (q (w 0x2f4a5d6c38303d2 0x22ec40c809908ba 0xe0c3308570976b 0x201c3a187cf105a) (w 0x2abc34a84630df6 0x7ec5da890b06c2 0x24f438b89410376 0x2064391809916ea))))) (q (q (q (q (w 0x1ee445d80d109d6 0xc5c48548079116 0x7ec403869b155e 0x250445d845d11f2) (w 0x206404c8b750e2e 0x74c11a48078f72 0x2f9e18b8906976b 0x1d4439a80631832)) (q (w 0x1fc43fa872f0e6e 0x14b420f8423077e 0x15c401c80190a66 0x4fc0a284690ada) (w 0x1d343b688051056 0x6ec27580d1100e 0x250445d845d11f2 0x2645ba893d0e2e))) (q (q (w 0x2ed2397c8190e46 0x5cc45382f900be 0x40c0d481ab0382 0x13343dc8799060e) (w 0x29cc162874d0e8a 0xa3c14687cd0fa2 0x87c5a882a91532 0x242c18e836111d6)) (q (w 0x1cbc46b83170696 0x23e45ba8941127a 0x1c5c39181bb08ba 0x1540fd8561073e) (w 0x22ec04c88190b9e 0x1336361870e88bb 0xc1a397c43f15f9 0x1174597479986b2)))) (q (q (q (w 0x158422c80990b96 0x29cc5b883b48133 0x11762e5809900aa 0x11743facb67124d) (w 0x17441468219099a 0x201e138834e88bb 0x1bb43748b0f0662 0x2e22235c6ab08d6)) (q (w 0x1bf4142863b06ba 0xaa41c248198df2 0x2d463e68b6a9533 0x7640a28bd505d1) (w 0x1cd4003899301a6 0x23e412787a30e6e 0x95c12c88e70376 0x1aac1ae83630d8e))) (q (q (w 0x1a6c223896d0216 0x222c242848b087a 0x14c45a8874d1022 0xc2c18b85cf073e) (w 0x22ec0dd8055043e 0x87c18784cd124e 0x1cd62e8805508ba 0x904350846b0355)) (q (w 0xc3c18583131246 0x103c201840b043e 0x12042b084b9076a 0xc5c35985cf00aa) (w 0x172c02a845d043e 0x2d92120c7350ba2 0xe7c1da840b15ba 0x7ec12082130902)))))) (q (q (q (q (q (w 0x246a120c5d100aa 0x11ae48c845d894e 0x172c35980990482 0x1cd616383048483) (w 0x246a39bc0991231 0x136423c47a38a62 0x14241e34993817e 0x11ec23c83e516cb)) (q (w 0x2dae28d8b6496cf 0x2c4007803308ee 0x129c225849d16ce 0x14a43d18055075a) (w 0x2dd6225849c96e3 0x9025dac3131236 0x2cc0b24c038d5e 0x6ac57f8abd02e6))) (q (q (w 0x204457e843d0352 0xf141cf8b510e9a 0xed40dd840b081e 0x1b8a0b9c9230902) (w 0x1540b98bb50816 0x1cdc39180990b9e 0xc4c10988bb0482 0x5ce601830b061e)) (q (w 0xdfa330c6610add 0x2fb43a68abd8f9a 0x6ec4838aff86c2 0x5cc39b81fb16e2) (w 0x2b6448d41739176 0x285a5a8c39f120e 0x2d9a0b9c24102e6 0x9061da84a70896)))) (q (q (q (w 0x15b25b3c31d11cd 0x1a6c1824b719056 0x5ec0d34bb58912 0x1c4c35784790306) (w 0x5cc2e886a10d9e 0x1541da840b078a 0x300e1cb85b097db 0x2fb438a87f51235)) (q (w 0x5cc51285d106aa 0xa34147825504a2 0x1541da840b0432 0x3c6018a8497db) (w 0x1222542c2d50e2a 0x20445da4c158d36 0x2a041aa4bb58f72 0x2fb41d684a70896))) (q (q (w 0x954128817300aa 0x1b8e25386e297db 0x26445d8c19875a 0x1c4c3fa8a729837) (w 0xed420585d10d5e 0xd400747f580aa 0x1aa422782f9183b 0x1fd4512847908fe)) (q (w 0x2fb410c828d00aa 0xbbc5424c1f9836 0x1c543954a858d46 0x11ec31486a10d12) (w 0x282610c03503e2 0x1a244b180a50302 0x7dc227847b0b56 0x74c0348c21001e))))) (q (q (q (q (w 0x1fd43598a8505f2 0x7ec60f84d90a4a 0x22ec2e785d10b96 0x15840b9831d144a) (w 0xa34147825116ce 0xf045f68219050e 0xed42058403078a 0x50a034c0551836)) (q (w 0x8d20c0c3851406 0x1a45d547f59572 0x2ed2034c055063a 0xd8459c4963821a) (w 0x2640348918944b 0x289635b8a2480d3 0x2e32542c0d30289 0xe142b786d7052e))) (q (q (w 0x2e363e6882b10fa 0x12725d5ca771615 0x2fb62b681030a52 0x1d0c3b7882d027e) (w 0x33c27886d910fe 0x112c48a8a8111a2 0x7ec0dd8be90376 0x2452540c4a700aa)) (q (w 0x2a0434a86b716a6 0x5cc45d81fb075a 0x2d8c48a4a818e6e 0x2d7445d4b53927e) (w 0x1541da4b5d83f6 0x158432c872a96c7 0x1aaa60dc1730de6 0x6ac0ae86cf0172)))) (q (q (q (w 0x2d8c1e2840f0816 0x40c1ac8a7f11a2 0x122c4b3843d0d36 0x1d34408888b15fa) (w 0x306c48981bb171a 0x1adc5ae890b0a62 0xe7c3798a8116a6 0x173c2e885cb03f6)) (q (w 0x2a0603481731176 0xb9a5a9c0750145 0x1ebc43f8b5d9826 0x1f3c1bf4c1b8e86) (w 0x1ebc38a874306b2 0x6ec53f82e70d6a 0x2c5c3d74c1f819e 0x33c0dd82e7183e))) (q (q (w 0x129c56b4b1789e2 0x258c5394ad796c6 0xe7c36c887d0e9a 0x136435789b092c7) (w 0x1c5435086b512c6 0x1540fd8bab06b2 0x22ec0dd87370ba2 0xa5c5c549638816)) (q (w 0x1f3443e83850dae 0x4343498bb50e9a 0x258c4a0872b181a 0xe7c56b8403075a) (w 0x17442e581fb0ac2 0x241c540873702e6 0x258e46988bb0376 0x129c2258bed0609))))))))) (q (q (q (q (q (q (q (q (w 0x1d0c4a087b9105a 0x1eb43d78c0d0e9a 0x2c5c53f82e70d26 0xe7c4b180cf09e2) (w 0x2a0439b85d103f6 0x22ec0dd8907058e 0x1dd451e82e68f5f 0x24924d8c13f12c7)) (q (w 0x1ebc4924a3d82e6 0x27842b747af82e6 0xae40514a818916 0x2c5e1cb847e95af) (w 0x22ec39b80991831 0x1c0c267855e9717 0x2cc0d547038816 0x15423c8033001e))) (q (q (w 0x2541188bf48167 0x5141c2857105da 0x1dbc3e7882d0f62 0x21fc44187430e8a) (w 0x158426c85250db2 0x2cc23b4bab8376 0x1abc189830f1756 0x158438186b50d42)) (q (w 0x2d8c20783c50782 0x1ebc1098a3d1716 0x2ce45d81730e6e 0x11f45ca839715ed) (w 0x26c0c44af78d42 0xccc15e88d3031a 0x1a243678253067a 0x13642fd8af70e3a)))) (q (q (q (w 0x26e35a86d90dae 0x1a2436782530c51 0xe5c5ef8af78e3a 0x2f7e57a8bde9757) (w 0x28434d8489114d 0x16c40e9802d05ca 0x15c404a8bdf15ee 0x3c5d5847d09b2)) (q (w 0xe1402b82970246 0x1f3c41687b10286 0x1d14408876f0f2e 0x21fc441874d0e86) (w 0xe7c081809b10fa 0x6a204dc6a10376 0x11e429281ab02ea 0x2fc04d86af061e))) (q (q (w 0xf1420784030166 0x1a843818b630782 0x172c02a81fb0ac2 0x1a40b985cf0ba2) (w 0x1ebc10c82130e6e 0x26e5c58a3d1176 0x2ce2b08c110e55 0x23d20bac71d16d1)) (q (w 0x249a381c8eb0a62 0x5d43a1ca730a62 0x1f3c41683850ada 0x2ca0bac8bb0376) (w 0x1b6435a86b7175e 0x17440ba888110fe 0x28f43d7840b02e6 0x113c16c86aa82eb))))) (q (q (q (q (w 0x21644458aec8e8b 0x1fcc5c6887b111a 0x249c3a183bf0d6e 0x1c7432c83f30b6e) (w 0x13b426e809b0166 0x1ebc51e817509e2 0x102c0b985d10b96 0x2f204dc8bb0376)) (q (w 0x23e2059c0ed02b6 0x1c5204dc0690136 0x1ebc47c417586de 0x1a6034809b0426) (w 0x5cc034865d1249 0x26e5a583b480d3 0x26445d86e30769 0x1a602a873700d2))) (q (q (w 0x26644387b516b9 0x23e20b9c9f90ae1 0x1b8e034865d863e 0x27a39bc0bb08ad) (w 0x115c355474380ce 0x1ebe18d80688e9b 0xb7c35580b90341 0x21661638b288f63)) (q (w 0x7ec3d886b5120e 0x25ac2d647b18a52 0x229e30e8b0710ff 0x2c0f983990b61) (w 0xf1c36286ab05ba 0x12643d84a3d914e 0xa341478255092a 0xf1a3d8c055043e)))) (q (q (q (w 0x229e4538a3d08a2 0x21a43df8b27120d 0x6a23cdcbdb0f36 0xa343d889b9092e) (w 0x249c02a821f051e 0x12bc19086b30e2e 0x1e6c5f489128f63 0xaa43b5479b835a)) (q (w 0x243c4a78361164e 0x1ec449381ad0f36 0x229c38b872303f6 0x94412a86b31556) (w 0x12bc1908055043e 0x22343ca476b85be 0x28ea3d8c7b90f37 0x173c2e583ad0ed6))) (q (q (w 0x1dae3d786e300d2 0x2d423dcc7230d19 0x229e3b587af03f6 0x229c50b8add124d) (w 0x1543b583b50816 0x1aaa3b5c9250ba2 0x2dea453c1650176 0x7ec56c49b981ba)) (q (w 0x2fc2314a3d873e 0x2bb659e82e49557 0x1aaa57bc5fd0da9 0xcdc05c86cf0e6e) (w 0x2e5a39bcabb0346 0xf142078737035a 0x12bc48583b5058e 0x1b442b0805503f6)))))) (q (q (q (q (q (w 0x2e5a594c45905be 0x2cf6368890b058e 0x1274228845302c9 0x6ac0d681bf167a) (w 0x954147828d0352 0x7ec5948321043e 0x14c43d78b2980aa 0x17442e785cb0a52)) (q (w 0x2cf63b586b700d2 0x26e4506885911a1 0x2a4435582c50172 0xa3c1468b29092a) (w 0x7ec190821f04aa 0x1adc16f86d100aa 0x2164485449589d2 0x125635b81fb092a))) (q (q (w 0x1252506cb890c75 0xe7c59e8b250636 0x1a42e885cf0b96 0x6d457944958ed6) (w 0x1b3c4534a9189e2 0x229c26a8b20914f 0x2e605c81bf114f 0xa3c14681ab0352)) (q (w 0x154190821f04aa 0x21644844b2185be 0xed40fd84af14ce 0x1ebc590840b00aa) (w 0x1adc36880690b9e 0x299a42cc4950ed6 0x2e40d54a67875a 0xa3c1468a671576)))) (q (q (q (w 0xc6c190821f04aa 0x15842e78055096a 0x2e63b586d100d2 0xa340d481ad1561) (w 0x2aa410f82c7051e 0x14a405c831b0642 0x1540fd849510b2 0x2e616f80690266)) (q (w 0x21f423f84d90da9 0x204408e888d072e 0x1adc1cf85310916 0x52c5f444958206) (w 0x17ec31484951216 0xed41e084030d12 0x1545ab86d103f6 0x112c54e4495828e))) (q (q (w 0xa3c1468495075a 0x87c395825104aa 0x15425a831b0642 0x15842e885cf0b96) (w 0xb7c3b586d100d2 0x1b3c3a644958172 0x69c16e88a702be 0xa3c146811f0232)) (q (w 0xc840a4821f04aa 0x46616f86d10636 0xcee19e833b0d55 0x173c02a84950231) (w 0x46605c876b00d2 0x46402a849916a9 0x1cda05cc9270172 0x26e408188e3037e))))) (q (q (q (q (w 0x1b441cf81fb1816 0x24d44a0843f05be 0x26208cc917058e 0x2cb406e880d106a) (w 0xefc4ee8824867b 0x1d0a24cc53d092b 0xcc41a8453d80e2 0x5d6365817486a3)) (q (w 0x228a048c28f0121 0x56c0d14629837a 0x103c29e800f023a 0x234c08ec40b0806) (w 0x1a402a8629076a 0xcf229ec1b5035a 0x47219ec43f09d2 0x71419e88d300aa))) (q (q (w 0x1a448d8055076a 0xaac1c0433d8ed6 0x1a263ea83848c53 0x108c2b88833106a) (w 0x1dac27488a30556 0xa9c1c246cb9246 0x14f419e86ca8e6f 0x122219ec0b90e3a)) (q (w 0x149423c453d9636 0x235408e88a48d97 0xed40d681b5037a 0x24c447482a9153e) (w 0x1b2a08ec055058e 0x2c8a365c1bf029a 0x2ed423c888d09b2 0x6a23a1c103028e)))) (q (q (q (w 0x1d0c1da83c10d96 0x1a8435a86c9023a 0x87c147828d0e2a 0xe7c0fd83210d5e) (w 0x17442e785cb00aa 0x1c7436880690ac2 0xbec3b5833d0172 0x1b2e18d8906823b)) (q (w 0x1d2208ec069023a 0x11e420184d90296 0xa3438a86a1076a 0x23ac10f82a9051e) (w 0xc6c1908b5714ea 0x474494893d096a 0x17442e785cb00aa 0xcf405c871d00d2))) (q (q (w 0x47602a8b550ed6 0xc8410f828d1549 0x47402a84af0636 0x1b8c03485d10172) (w 0xd4c12983568173 0x52e190821e823b 0x199a19ec06900aa 0x281a1a9c6f91436)) (q (w 0x1b8e29883578d6e 0x24223a1c4b50d65 0x1aca3a4c743147a 0x1d0c3a48929095e) (w 0x1d365a48b588e93 0x1d263a187491269 0x1acc1cf8b25148d 0x154146874d0e92))))))) (q (q (q (q (q (q (w 0x1a405c87af067a 0x20363b585cb0ba2 0x102c18f81191209 0x1acc25783b5078a) (w 0x1d343a484e9101a 0xcf4147828d0e86 0x1a43b580b90f5e 0x173c2e580550ac2)) (q (w 0x12dc35940698ba2 0xc6c0a540b99296 0x15405c874d051a 0x87c146874c8173) (w 0x16bc4a1411980aa 0x21f436b85fb0bfa 0x24dc0868bb5111a 0x30320a5c8c1121a))) (q (q (w 0x24b448788ff087e 0x227a19ec8c31272 0x29426c88a51536 0x2d3c0d681b70b12) (w 0x22dc5618b0a8e93 0x1d2445c476b8e92 0x1dae2fe87498ed6 0xcf42d785fb0e91)) (q (w 0x103c38983590ed6 0x12c41da840b0806 0x52e359839f0296 0x12c4606843f1261) (w 0x251c4808913127a 0x10fc499433d918e 0x245449f84b1181a 0x52c46489491206)))) (q (q (q (w 0x2d6c3598b43067a 0x7ec35a86c90d86 0xb9a0a5c055073e 0x1d9c183433d93de) (w 0x153c38647498706 0x844121823f0296 0x1a45ab8119063a 0x1542e885cb0b9e)) (q (w 0x24dc5b088fc8ed7 0x14a43b588c1121a 0xe7c0fd814b0e1a 0x84418e805516ae) (w 0x1a408c823f0486 0x52e2e585cf0ba2 0xb1c06b8a7d0dad 0x24ac4a489430bfa))) (q (q (w 0x12ac4a3890d11fa 0x2d6c5a386b31686 0x156c38686b50d92 0x1aca11fc8091696) (w 0xeb411f88c10956 0x46418e82110296 0x173c2e5805516ae 0x1d3208cc0690ba2)) (q (w 0x172c02a8119061e 0x1a405c89270ba2 0x1cb205cc5cb0ba2 0x26ac0d481a5081e) (w 0x52e1f385ae8233 0x189c573896b0b5d 0x90e1c3847e847f 0x8da2e5c4030b09))))) (q (q (q (q (w 0x1c7c48e45cf8f3a 0x1a405c89270e9b 0x1dae54a83848173 0xe123d7c44b08f5) (w 0x1a642d04809835e 0x1702419c2e9101b 0x34446848598d2e 0x229e04781a6913f)) (q (w 0x1be2481c0850149 0x13d4231490b8c5a 0x26e650d866a9293 0x175a4eec8771121) (w 0x95a51ec5e90b26 0x2a1c4204a678c9a 0x126a53ec6d714eb 0x14fc24d4a878a8a))) (q (q (w 0x49c0074a9588a2 0x20463cd8810824f 0x275e4b489d708c5 0x1c4254dc05f1145) (w 0x21ec3ee4a9d8a9e 0x2a7e5de86d88fbb 0x160a552c6b709ea 0x103432a4b1b8a4e)) (q (w 0x2c8e135818e9643 0x2ca631b86391445 0x175259ec6970b89 0x21dc4324b478b26) (w 0x21962e1884d0cce 0x17025a4c9710ccd 0x2d0436d4b4f8d22 0x210643b88409683)))) (q (q (q (w 0x222a524ca490b3d 0x2774426488b93ea 0x213e434884e93bb 0x162a4fac4290b15) (w 0x15142c54b518a92 0x145c2c64b558852 0x14fc283858696b3 0x1e6e3cd884896bb)) (q (w 0x210a424c5fd0dad 0x2cf4244484390d2 0x2d8e1cf85c4967b 0x1baa5b4c4a516e9) (w 0x18b44974b758c22 0x12c2eb4b7b9262 0x2e2e5a084609713 0x16325c6c69f0e1d))) (q (q (w 0x1cfc0034b9787c2 0x2eae2a384a08e7f 0xdb25d7c0850351 0x9541aa436d86e6) (w 0xe0450486fe86ab 0xe062c785c286e7 0x199a5dac5470939 0xa9c4564bbd8c5a)) (q (w 0x1f643eb4bdf8552 0x2fa613182be8faf 0x1bfa5f6c6b70db1 0x21dc4264bf593ba) (w 0x21de2888478909b 0x174a606c0dd1291 0x10fc4eb4c118b26 0x2a86550896693af)))))) (q (q (q (q (q (w 0x1bea60cc5a70dd1 0x191c5ad4c1f8d6e 0x1c42610c7130e22 0x1a5435a830306b2) (w 0xefc57d87de9847 0x17f43018afb871e 0x5d44f38c20984b 0x1a7c2d941758c7e)) (q (w 0x95c1b787108b67 0x28b43764c2796b6 0xb413581f69853 0x265620a89949857) (w 0x462048c04d0121 0x1cec00341198386 0x1cc639880068e77 0x92003c739000d))) (q (q (w 0x1d3c02240258e8e 0x2be3b080ae808b 0x93a39cc79f049d 0x1eac168424f8f42) (w 0x1d1e3e2832c85a3 0xefa196c7c70659 0x1fcc1df474f8fe2 0x1e7e3fb83be8ec3)) (q (w 0xefa3d0c7f9077d 0x20ec2c843bf8ff6 0x164641c85908f57 0x1a723e2c8710d39) (w 0x22343a3469d90e6 0x2be44080ae8e8f 0x1f12196c8810659 0x21a43af47c59102)))) (q (q (q (w 0x9643480248ebf 0x1e1a3bac8350ee9 0x21e43f347878fb2 0x1ce643c87388f8f) (w 0x1cc23a7c8790e9d 0x21ec127473190f6 0x1d8643d8760849f 0x1e3a3c4c8750f11)) (q (w 0x21d43ef478f90ea 0x1f7e43a87ea8fb3 0x1a3f0c85b0fc1 0x216c3cf400790b6) (w 0x1d5641387548f3f 0x1f8a3adc8270eb5 0x209c3f647e3904e 0x1fae41388208fcf))) (q (q (w 0x1e8239dc8270e75 0x1f2c3bf47a1904e 0x1e4e3e587928eff 0x20a3e5c3c3133d) (w 0x76c41940838012 0x76c51482e48fdb 0x1fce2a583c68fe3 0x1fde16582c915c9)) (q (w 0x1fe617682e703b2 0x1fc651a896f0fe1 0xb923fdcc1b0f9d 0x220c3db8841101a) (w 0x17942fe86d71112 0x1f0c181482183b6 0x1fca419c897104f 0x9c437647f38a82))))) (q (q (q (q (w 0x1a8441cc625106b 0x11e423f883b87ce 0x288a42dc5111366 0x16842d1825d07aa) (w 0x20e641c86e890d3 0x20e2438c4290b05 0x25a2439c47707ce 0x210c2d04875934e)) (q (w 0x1a4443dc7b310f3 0x76c2f2882105ca 0x147c37848818bfa 0x267e1c3847c911b) (w 0x208641086951101 0xe32440c6bf140d 0x1d3c0ee8a298fb6 0x13b420d85a10b3e))) (q (q (w 0x19b434886b909d2 0x261c43388490dba 0xe143e787d312de 0x30b615485fd0bca) (w 0x261c2d086910da9 0x11045714c2f92de 0x7d42344c318886 0x13ac0688c33828a)) (q (w 0x30de3ce823c986b 0x30e62ff841f17a1 0x148461dc26d0c49 0x30fe0dd8c2c987b) (w 0xb9a620c05b1861 0x297e51a89f114be 0x1bc437682671459 0x2dfe5d88b7e9887)))) (q (q (q (w 0x2ec60ff820515c9 0x199a622c6c30e21 0x4145be4c478c56 0x312e0eb87a49893) (w 0xd9c17f8365046e 0x29662968a58989b 0x313e20d841f077d 0x19b429985ff077d)) (q (w 0x313452c8c4f0ade 0x16c082873f0e76 0x31360a2813f00ba 0xc1a628c6a1093d) (w 0x3340a24c538456 0x315e101838098ab 0x31660038769022d 0xda612787c906d1))) (q (q (w 0x2b923e4c2d317f1 0x8e418081dd059a 0x154c2288b0098b7 0x49405e4b018d8a) (w 0x56c16a80bd88a6 0x17462040eb81d6 0x13ac068814508c6 0x1e8442a860e82b7)) (q (w 0x80461884609883 0x8f411d81dd0b3a 0x314084873e98bb 0x317e0a2814301aa) (w 0x318608280c5027d 0x318e02e805b0e7d 0xefa630cc6118be 0x15c42b784e70a66)))))))) (q (q (q (q (q (q (q (w 0x15b2632cc61189e 0x14b452c8c6793c6 0x18cc1df4c6989b6 0x219c336866b0bfe) (w 0x31846328c4f1062 0xb34082830298cb 0x8040fe87a70e7e 0x8f411d81dd03ae)) (q (w 0x31b6167830298d7 0x318c6354c6f820a 0x136c2304c6398de 0x31c6296856c98d7) (w 0x156c6224c7389b6 0x294e26c8a5298eb 0x27c44dd896d08c5 0x31de2b6882d1056))) (q (q (w 0xc0a63cc551078d 0x74c17c4c7b8d36 0x1dc46324c7d817e 0x28a632cc690fa2) (w 0x139c61c4c7f810e 0x51463e823c9873 0x1d9263ecaeb0ee2 0x137c6384765800e)) (q (w 0x30439f8c4f18e3 0x320602d805d189a 0x4fa641c0350735 0xe12642c1050182) (w 0xf9c6414c878fae 0x322610185c49907 0x1e746314c8b8b1e 0x4245be4c8d8f86)))) (q (q (q (w 0x313464080cd0286 0x318c3e08775190a 0x225c20f841b178e 0x32066388c4f191a) (w 0x127c29481031349 0x3f423c4c858936 0x1bb2648c51f191f 0x3fc23c4c9387d6)) (q (w 0x2fce2ac8bf2992b 0x170264bc0c10e75 0x15c264cc58f0c5a 0x30e4275815b0836) (w 0x326e34a830082b7 0x15c264ec2010609 0x4246244c9f883e 0x328662981429893))) (q (q (w 0x14a423c8a970939 0x112c2b8856f09b2 0x26964dd89a4952f 0x2122651c4e90ae1) (w 0x24cc4968ca58d6e 0x17f42748c2e994f 0x19ac1ff856e985f 0x1282654cc4f077e)) (q (w 0x1aec36c4cab8ab2 0x494095800e995b 0x49e0978126995f 0x32c613d827d0df5) (w 0x1ffe21387610ffd 0x32ce3a788530c19 0x9ec13c8c9b1961 0x32d601085a49937))))) (q (q (q (q (w 0x1f9265bc25d0c19 0x32e6010838d0e7e 0x311265dc71915b9 0xeb41e34cbd86ea) (w 0x77411c4cbf8d8a 0x181c1c4883e9983 0xf2c5e286d49987 0x1d940724cc58c0e)) (q (w 0x1d9602085c481cb 0x331e13e82790701 0x332602e80d50289 0x118c23483891861) (w 0xfec1ff85c09997 0x50c054873e999b 0x8c611881dd028a 0x1c423b2c03f0ec9))) (q (q (w 0x333e36183750ab6 0x167a668c55b12bd 0x77465a4cd38b1e 0xef41dd8426996b) (w 0xf4c1ec85a499ab 0x31406084fe99af 0x2f1c3cf8b7d103e 0xbe435186ec99b3)) (q (w 0xd7435f86fc99b7 0x337e1ec859e99bb 0x1ba2670c6c3124d 0xfe437c4ce38bf6) (w 0xdfa672c5330ade 0x2f1436b4ce786ba 0x33ae2ad891699d3 0x2c52676c0a901c9)))) (q (q (q (w 0x7c11c4b1580b6 0x314056846299df 0x33c612e86dc815b 0x33ce0ee805d0479) (w 0x8ea67ac775027d 0x8f267bc773173e 0xc5267cc1451802 0x14a42504cfb825a)) (q (w 0x16960e985a499fb 0x33fe1e583cf107d 0x1bea67ec39f19f9 0xf942924d018d7e) (w 0x191456e4d0388f6 0x341e30c8a049a0b 0x5e405143498692 0xf1c2ac842d0346))) (q (q (w 0x28a0bcc12b0102 0x1c41e38087085a 0x105a0bcc179001e 0x21c2168641075a) (w 0x1c644ef4d098ab2 0x1e8442a860a9a17 0x343e1e78a229a1b 0x344614c82a10f49)) (q (w 0x344e32182190ba9 0x1bf268ac7190691 0x174a68bc7cd1376 0x339a68cc4a30d4a) (w 0x8ea68dccad13b6 0x2df255cc3831572 0x41417f8bb91982 0xdfc58a814306b6)))))) (q (q (q (q (q (w 0x22243eb87770f3a 0xd7c55c4cc18db2 0x32d40124d1d83fa 0xf2c1e881dd00ba) (w 0x31bc58a857116fa 0x1f0c3bb884113ee 0x22244418885110e 0x2ee451186070daa)) (q (w 0xefa65ac2990542 0x2bac36a8c630c0e 0x1f3c3e8897f130e 0x14b465a83830f9a) (w 0x346c1b086b70a66 0x32d63eb837e98c7 0x288a68bcd1706fd 0x11042304cdd99ba))) (q (q (w 0x347e50181449a37 0x203a690c73b1a21 0x17402d8ccb196a 0x2fd462b4d2381a2) (w 0x26964bf89a497eb 0x8e2692c3830f9a 0x163c10185a317ba 0x349e3cd823897bb)) (q (w 0x1712694c6c5078d 0x1cfc1d481dd1a4e 0x80c2c781050212 0xc1c37b8c569a4f) (w 0x50c3b6897f14ae 0x1f7c6934d2b8406 0x316a693cbc7077e 0x315c64d825b0dee)))) (q (q (q (w 0x295c4dd8c7d0472 0x20ac41787c30f3a 0x4141018571106e 0x171237bcd2b0212) (w 0x163c2f08c5707fa 0x18ac37c4c7d8406 0x17143f783a89937 0x1ddc52b8c6118fa)) (q (w 0x80c2c788371056 0x33fc42585c49a57 0x1fbc2c787ff0752 0x332a66ac80319aa) (w 0x3184062876f13e2 0x28266accd50e7e 0x12820cac0a7032a 0x95a67fc103073e))) (q (q (w 0x1b1c2eb85d30522 0x1bc437686190d3e 0x34be3bb8b149a5b 0x11e423d83e50735) (w 0x34ce00580ef1a63 0x10b429281c1013d 0x2fb269ac3c5010e 0x28944934ab39566)) (q (w 0x17b45a5871d1a6f 0x15843688d35076e 0x1b1c3754d3589b2 0xacc33f825715d2) (w 0x21c21680a10572 0x249439182411696 0x11ec1f2802f1a6a 0x34cc00780ff08f2))))) (q (q (q (q (w 0x129c24e849b00a6 0x32fa69ac9070896 0x1bc43768d2d0c2e 0x11842cd86d4997f) (w 0x1f3c34d89f1130e 0x8cc11783831416 0x259a2cdc6b706c2 0xd842cd8c6318ce)) (q (w 0x2d0c2e9459b89d2 0xae4386869f0d92 0x1c742f681750c7e 0x80c2f08cd482eb) (w 0x319e1fb856c9687 0x178469585711686 0x166c49381751242 0x16c02e865909d2))) (q (q (w 0x309a0baca9b00be 0xd246228add0526 0x166e4c08c6e8693 0x2f1c1df8b7d18c2) (w 0x34e658083c699ab 0x17846958b430ae1 0x234c69c8d091242 0x33541e484e71a46)) (q (w 0x17432c85330a5a 0xd8454d805f00b6 0x1bc430b8d389a47 0x234c66a834b07e6) (w 0x17426c84eb09ce 0x314c1c14d3b80b6 0x4dc41b87d70f86 0x31a469d8c770ada)))) (q (q (q (w 0x249c1b08d2318a7 0x5d449287230692 0x2a6c02b8d351232 0x34820bac907123e) (w 0x1f0c673838318de 0xd844b388970fae 0x137c27787fe9a47 0x26ec5b18c849a6b)) (q (w 0x20dc41587c314ae 0x2fbc31b8d350ada 0x24842c7820317ea 0x2d2c46985dd0bda) (w 0x196422584a71922 0x2494391836100be 0x2d8e02e805b1a46 0x1c8c5b18c531231))) (q (q (w 0x249c1b08d23124a 0x241c0ba85290ab6 0x247c02d805d062e 0x2d8e32185d882eb) (w 0x2bca5facd1f0705 0x299423d4c538d6e 0x80c4904a6588f2 0x19143898359060e)) (q (w 0x1c745a585ed076e 0x1db44bf812b0936 0x129c24e81030286 0x33944344c858896) (w 0xb340fe822d044e 0x29641c186950d32 0x249c1b08303060e 0x26ec4bf876f12de))))))) (q (q (q (q (q (w 0x1dc441787d10eda 0x129c24e81030286 0x20be642891f0896 0x18fc386869f0ba9) (w 0x174a642c5ed0e3a 0x18fc034870d0d3e 0x321638e85ed190a 0x308268fc7c310a1)) (q (w 0xd1c5e48d3586ee 0x34f62788b389a77 0x1e8259bcb3706fd 0x8e269fc5330a5a) (w 0x1e746468b150462 0xa6468e42318eee 0x14cc2968bc6991b 0x18ec44b86fa9a3b))) (q (q (w 0x34fc1df885d0462 0x316a118c52d0a66 0x1e744b785a303ae 0x225c44786990f86) (w 0x50a296c6fd15c2 0x166e6248b7d0b36 0x2f9c0ba882f1231 0x9642748cc08c77)) (q (w 0x1c4461089250d6a 0x17841ac835f188a 0x7741c58bdc905f 0xfdc55c82a71686) (w 0x2494274856d0ae2 0x2ab40848d2b0692 0x24842f08203105e 0xd2632c871d190a)))) (q (q (q (w 0x2ee435f82cd15c1 0xe2c1c4859b1a3a 0x318a2cdcaad0212 0x1afc118482f89d2) (w 0x14cc5568a231a4e 0x24845a186f68463 0x1bb468480d50d46 0x139c0bc8d391866)) (q (w 0x2c041a582310792 0x14cc41789250e46 0x2ab40848c690cb2 0x234c0e080eb052e) (w 0x3234150859b186a 0xd8455c82a71146 0x14b434a8ab082f3 0x2ae4150859b02f2))) (q (q (w 0x2ab40848105191a 0xe2466a417986c2 0x181c66a42318716 0x30cc3a086d501aa) (w 0x42411884e90d6e 0x30ca296cc69155a 0x166e06a8cbf09b2 0x1bde3208a731a31)) (q (w 0x34e42cd83c919a9 0x234c391859b8696 0x8c42968c35124a 0x14b6556810918d2) (w 0x1bfc3a0ccb5112d 0x14b42998bef07f2 0x17742f089210dee 0xd84556810302f2))))) (q (q (w 0x17620bcc349124e 0x348a296c64114e6 0x20bc37bcc7701aa 0x234a417c36109d2) (w 0x14cc1188c350b36 0xd2c51c8d388463 0x13ac0688c768b37 0x29cc2cd88d294e7)) (w 0xd8463487230462 0x2318bda 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(18,128450877253388956818538501),(34,125730867955240634914242567),(52,127006949040225),(65,4422080338314117699579800034803847),(72,113260906021007),(76,1927609366165757972),(77,9445777917964654796934),(86,12544200348019135275027),(87,126033542186047456325828627),(89,7859258829189088985235),(92,127006949040254),(94,968371786755506323),(114,25389360799403214108672004),(117,118209647976595),(137,1992356458997280194564),(140,8301953676907440742550),(142,138551150149788),(147,118209782145156),(158,10330559503190271901704),(165,8560320698774472663204),(173,32156827529098642812927360394845562500849506426905),(176,107598235323386771133603881),(185,1445708812874547232),(186,40047618294779147617190610250760396809),(188,180357890766329229220142955635714297834183774152368136),(192,216190375977730056),(197,1589840495638200382),(202,7674638251220450508936),(244,1878051627853299732),(250,2793753),(273,126456656355462),(280,12706331410998399458738420174704203941498116954347147823742982),(287,5111761501465225093726588064071848),(288,9335011881280716570758),(289,990910679572709445),(295,216057927548972),(360,14757656497436332810258),(369,227796987340456418969676578828),(405,155039394127890),(406,15385134030717125541914),(413,124258908332187),(414,170977615298580),(420,23295369886958505856921327684050107307059241492488),(424,1135011022027194523),(425,314473646385444452012183502896),(426,1135011021691650204),(427,1720444885033271351),(436,4648863265240792809516),(438,140200551833772),(441,4685968442362444513312),(444,76774980719648480066453646),(448,13208364209916567396390),(462,1720444882952634419),(479,224306412503116),(558,14564368470),(563,227806659927749071908561387532),(565,14563328084),(583,115463853326531619990200358),(586,192970331111500),(588,4649007398023202455628),(609,3449173),(614,1153061709319880894),(616,9371954918370892693659),(619,1148538865957093533),(662,8892375605649039736918),(670,1400667318371532822),(712,222108194734179),(717,77380587593323285736497309),(722,13134824933800324931652),(729,1130533264211607716),(741,68010268698602297288614048),(743,15975348768584749072420),(788,1441214007326539793),(797,328070089212891849816106820967958956998681),(814,1253428),(816,106389641590200916993515552),(836,28722987040),(846,1945622115810689074),(869,1253430),(881,14093884498192760496183),(891,1416267477408951261920757203416165600282746886),(897,9371909852130196578344),(918,113263389155483),(919,12618144956902162473030),(920,216055242866692),(921,141295700902000),(922,1396146124611698710),(923,175924612169745),(924,213858904293420),(925,222652312633348),(926,3318039),(927,224851335888900),(928,25703202848),(929,140753059356825),(930,1126024165952250003),(931,15237560078127449128986),(932,2287643989510319243286),(933,11843318661460032880688),(934,17249067104),(935,213861052039244),(938,3318025),(941,3318029),(943,3481873),(944,216060075294796),(946,13208337187768711176199),(947,2629943),(949,216190375977730068),(952,3449113),(954,3514649),(955,3547417),(956,3219739),(959,3350811),(960,3416349),(962,3514653),(963,3547421),(964,3252517),(967,3252519),(969,3350823),(972,1396220891536605206),(973,2941225),(974,3547433),(975,220458121805900),(976,222657145061452),(977,117656267792479),(978,222105241501740),(979,224854020571180),(981,224307217989731),(983,972895731307806868),(984,2548009),(987,3547445),(988,9335137999664684073136),(990,1391682107537244198),(993,3547447),(994,1878068121400131634),(995,3187015),(996,9224227824150620053661),(997,77380587593326035388268757),(1003,3547457),(1004,3252549),(1006,3219781),(1007,3252551),(1008,3285317),(1009,3318085),(1011,3318087),(1013,3318109),(1014,881506399244266231986032812052),(1016,15385052987364913618985),(1017,140202833862860),(1018,11843025890646184722440),(1019,1955584580685928644612),(1020,93089243672388034531328006),(1021,1445724206037114900),(1023,4132476041012858945552),(1027,1067457028019355804),(1028,175925081907225),(1030,13134568226422339821604),(1032,2810153),(1034,3449175),(1036,945824577910313307724025806892),(1040,563012082606710825),(1043,1950092727203282966),(1047,172884213692891570737205113334508640477190),(1049,1724912745834758166),(1050,9445872513899875238061),(1052,77380587633869427754893516),(1053,633901773527709959895014596805),(1055,126034501659974905484714052),(1056,3449189),(1057,3481957),(1060,1711436586065731685),(1062,3449191),(1063,3481959),(1068,13208364209916567248966),(1069,633901773527669425848832401556),(1074,279807698323500495343442067494),(1075,3481969),(1076,59152755433121046056936124568792580132),(1079,1860053722890649650),(1080,77380144799411771899838671),(1081,42540427933789595742189732397735125202),(1082,38386863152510234679238678),(1083,9335065929974743187604),(1084,15680218908594258329636),(1085,11400574283493642354724),(1087,584377824689863836486870565029),(1088,1720444882952609847),(1093,3137845),(1094,9445872506201682968733),(1103,6715317451105014849557),(1107,8191286718315256610970),(1127,810733700538114069),(1147,1017933926738911410),(1153,7674638264415596716168),(1157,14093884496544566927454),(1188,12544348966810663755796),(1200,12618036870511105556559),(1201,154484940881940),(1202,2892057),(1203,1720444885033271358),(1204,1540282755446382614),(1205,887308094182588581),(1206,1720444882952806462),(1207,3416421),(1208,3023205),(1209,1265563178176659478),(1210,28412966809682178847457288),(1211,1387155418031472665),(1212,1387155418165714969),(1213,9408812373322977894598),(1214,3383639),(1215,3383607),(1216,2547993),(1217,18740379584583234373206036),(1218,25691961310803128658108438),(1219,3416445),(1220,1715924790516776992),(1221,37783433377471237355864141),(1222,37783433354953239219109920),(1223,37783433323428041827393568),(1224,7564052382712138514580),(1225,972894631594008597),(1226,131401304367238),(1227,1071984270166614182),(1228,10330568524683647590420),(1229,14093884496544566927422),(1230,1153061708313116883),(1231,990909030103941189),(1232,2810137),(1233,1265563178176757782),(1234,15237582613717973393430),(1235,12655038443398636167190),(1236,123710025089228),(1237,15101321420),(1238,1540282755446104086),(1239,959353042293014660),(1240,1955580069388444942356),(1241,77380587570808037050065044),(1242,1153061709319864540),(1243,1531274456680013844),(1244,14130714927699528908848),(1245,3383679),(1246,3137917),(1247,38386863152508585411797014),(1248,3121521),(1249,309521886228302930912586989648),(1250,1387137825643929625),(1251,140204713017564),(1252,8744711522236567945300),(1253,13208364209916567396422),(1254,14563876948),(1255,14563311640),(1256,14563876960),(1257,14563409944),(1258,2892061),(1259,3468402264857574031380),(1260,2531613),(1261,3121473),(1262,3137895),(1263,1153061709319733436),(1264,2892119),(1265,3137889),(1266,1724931989905735712),(1267,140200551858348),(1268,140204712984792),(1269,3449141),(1270,2941271),(1271,2548021),(1272,3416405),(1273,2892117),(1274,77380144799411771631329440),(1275,3514721),(1276,2892097),(1277,1445708813008764960),(1278,2629941),(1279,1013428677844287638),(1280,1720444884026638419),(1281,2629913),(1282,1153061709319864508),(1283,1720444884831944759),(1284,3137857),(1285,4685720720192743718944),(1286,33854018585804027250196524),(1287,176475173322772),(1288,2287634982310930284564),(1289,1860020734655873062),(1290,11363577185613537116185),(1291,17249050750),(1292,213856219611140),(1293,3137905),(1294,3023207),(1295,9445872508951536042172),(1296,1855536379099480096),(1297,3320765255823988736044),(1298,572025878327255072),(1299,115465033918152339079348286),(1300,1747442840008957956),(1301,9445872513898734067869),(1302,139105066664108),(1303,1148536666665402521),(1304,9335025395928627650708),(1305,121510330744989),(1306,3416373),(1307,9445872508950931939516),(1308,9445872508949925167261),(1309,1253416),(1310,127008962560166),(1311,2793781),(1312,1535756613347213332),(1313,25692699239112873404039188),(1314,25692699239113973116993556),(1315,14563876950),(1316,12581165904211053658180),(1317,257522057164249056065618214932),(1318,29319845709414273399390228),(1319,20737032224),(1320,3514709),(1321,1153060605445120093),(1322,1013428677844189334),(1323,3383655),(1324,1720444883154198590),(1325,77380587521269540660576461),(1326,139103053660317),(1327,1878047778421514260),(1328,9445881507353825247385),(1329,9445872513899069612189),(1330,8043753310768959438996),(1331,1148549312122667180),(1332,77379554463061318557016224),(1333,11843381719552001630270),(1334,115465033918152339079282710),(1335,118207768879236),(1336,85838345315523856779345932),(1337,314466089897982970494594555929),(1338,3121509),(1339,20871364640),(1340,1860016886029533206),(1341,3121461),(1342,196271215165548),(1343,37783433305389451108917273),(1344,29319919505397767626555414),(1345,14967038078),(1346,10330415389651463372805),(1347,8302007728900404797638),(1348,169882936098908),(1349,4612235508163019046932),(1350,959350843269759108),(1351,4169419053360532946964),(1352,563017030140936221),(1353,176475173437460),(1354,1013430327178879174),(1355,7140101492197315120645098816405529),(1356,175929444081696),(1357,79167588868105),(1358,1153061709118447806),(1359,4612235508165166907412),(1360,4686036011753105244222),(1361,3121463),(1362,4686035991410394767380),(1363,4686035995256873697318),(1364,116553870131224),(1365,1531305793096949842),(1367,1396185707164614694),(1368,571987392601571360),(1369,572025878327312416),(1370,2531625),(1371,4169419053361137000486),(1372,31434358922440823179313160),(1373,628941247698974383220416757902),(1374,27649359904),(1375,238718271262818324),(1376,1017933926403367090),(1377,170982447726700),(1378,37783433305389451108974621),(1379,4685909874126006566941),(1380,169330361147412),(1381,83023128215684),(1382,11363577184513824161817),(1383,2810165),(1384,33854018585810625662386222),(1385,314470623997072400450039939135),(1386,10921215642752396894246),(1387,72845455256526777146785932),(1388,4685909891719534927910),(1389,1724930340168548422),(1390,1153061709319880926),(1391,3137847),(1392,38387896201690914952200230),(1393,3320765255821304053764),(1394,2140029502323630850052),(1395,76171182117838041390874820),(1396,139100905971886),(1397,3449129),(1398,279252317310844960),(1399,89464347885020807342129157),(1400,229256563998812),(1401,4612235510914550038560),(1402,623994323909329235074650570885),(1403,14020088513050473963612),(1404,169328482099236),(1405,3689754181594427990020),(1406,12618144956902162448454),(1407,572008833413857312),(1408,139102919516317),(1409,99517816225964),(1410,1441221703438303264),(1411,9335097462319832735908),(1412,1396170314471628838),(1413,1396149973036736550),(1414,62871706505693199774892168),(1415,139100905914525),(1416,1126024165750956215),(1417,1932097572764876880),(1418,10330424401798990340103),(1419,8449599696438547349637),(1420,3514711),(1421,42540407589477549259031706479166587036),(1422,89464348029142593159110694),(1423,89464680070535919931039782),(1424,1144046262788087982),(1425,66497856833789775383339156),(1426,4686035998007800537158),(1427,1396185707164639270),(1428,38387490413869084560539692),(1429,1139534965237235890),(1430,12544222866021097578525),(1431,9445777924012505727128),(1432,436900847075967008),(1433,8855464076159572877366),(1434,1540282755446382662),(1435,563017030878871584),(1436,563017029805129760),(1437,9445818464106941382829),(1438,886468435123296013548869959702),(1439,279252317310812180),(1440,1535796200598241372),(1442,38386973855493775927328800),(1443,1071984270167023782),(1444,13171484235866900856880),(1445,140753059373269),(1446,563017030878756896),(1447,13208422760010325221446),(1448,9445746394417134698656),(1449,62870636653085369849487502),(1450,77380144799408473029337248),(1451,100067437764742),(1452,77379554463061318959366301),(1453,140204578291884),(1454,77379554476576516559077533),(1455,1544764912113598486),(1456,28412966809694825110355993),(1457,8892375605648435830950),(1458,1139532216055480524),(1459,1482792),(1460,1013431976379195542),(1461,139103053717710),(1462,1711436586065731629),(1463,14020088513050474045489),(1464,1855536379099578400),(1465,986407080080064662),(1466,9445872513900143747260),(1467,12987016787982039646225),(1468,1384500),(1469,8855473099851636269140),(1470,218254266122244),(1471,563000536660877332),(1472,1873515038850056200),(1473,38386973855493776128655380),(1474,27808503967428858670661652),(1475,75868175800576053846638739),(1476,8560329705971109666951),(1477,37783433354950489835978820),(1478,1153061708313157822),(1479,1144052860663316653),(1480,8191210155471317213334),(1481,977398777084911701),(1482,131956697178221),(1483,77379997225458082443272352),(1484,96722920826073214243053593),(1485,14020088513049064480837),(1486,4612235508163623125024),(1487,3481897),(1488,98961750958101),(1489,1040433780048076967),(1490,95669055627419),(1491,125350030385157),(1492,130306356584580),(1493,9408852906269715513494),(1494,27808430166958259168346132),(1495,8191210148874247389329),(1496,31131979875570177766735876),(1497,563000536660877337),(1498,9408852906269715611798),(1499,563003285439946777),(1500,217707194990636),(1501,767599902602380218662916603942),(1502,111225861386506744800010288),(1503,37783433354950489835978772),(1504,15200680126069894455316),(1505,4612172457770383466516),(1506,13134635782615975370820),(1507,217709342736460),(1508,103915996954781),(1509,176480005750876),(1510,1878069770264944708),(1511,3023201),(1512,279807093712985204193264795680),(1513,1499188),(1514,2531609),(1515,116561924366501),(1516,17249050736),(1517,10920981453922841731110),(1519,131951059410985),(1520,85767611424789),(1521,7674638254518985392264),(1522,27917680672),(1523,1482806),(1524,1080961229026295973),(1525,1475820599486753849348),(1526,208915733127260),(1528,79172421296209),(1529,14967038156),(1530,2287612455515962114056),(1531,230901602975776),(1532,9224227824150620029085),(1533,1265564827779727392),(1534,9335097462319832473764),(1535,8412224233509258264596),(1536,2433305),(1537,8560320698775009263749),(1538,26297272838392927807021076),(1539,12986944728738130296861),(1540,12986944728738600034329),(1541,26297162157928486757777430),(1542,12544348966810663952413),(1543,1540314091997552710),(1544,1071984270167023814),(1545,208915598639155),(1546,1540278906014556182),(1547,27808430166941764950343700),(1548,77380587633865579531305157),(1549,1878069770264682516),(1550,108312969494662),(1551,1720444885033402430),(1552,9445881516150320775340),(1553,93701196901639459355156502),(1554,37783101318059662709923844),(1555,1153061707238981804),(1556,9445872497403912110252),(1557,125355601207437),(1558,4612194980717127868448),(1559,1032479775865302696979031826468),(1560,3136320334185749331972),(1561,27808430103891370167140360),(1563,15975348768584749056008),(1564,279805884676485121273340756000),(1565,1080994217999302821),(1566,76473413595259146729726109),(1567,4612194980717127868441),(1568,37480722248671019093557292),(1569,9445872497403912134830),(1570,1153061709319749822),(1571,13577880060690827116592),(1572,1787959290313760772),(1573,14905424107008606674981),(1574,19185079000202562991574155212612394991954574284829274203693076),(1575,1837530776884428881),(1576,1130522268155822230),(1577,4686035998008270356512),(1578,10330320812410021150725),(1579,108202919607636520111366185),(1580,3173083187703512612868),(1582,31060210451951463534278800586503368436659979100168),(1583,123622995615113317506555912),(1584,123622995615113318110593049),(1586,29322792850096258352003859894675200696128945520665),(1587,12986944727638350618656),(1588,4685909893919564873760),(1589,12544222869319834026052),(1590,1396149973036482579),(1591,1396149973036507155),(1592,12987079838376621506589),(1593,12987079838376621940768),(1594,1153061709319692478),(1595,314466089898014508338383159316),(1596,1148540514956067020),(1597,1396161518378606614),(1598,13208332683068297371689),(1599,7674777876553801015436),(1600,18481945484205025410398123681146042059226376781236338080063513),(1601,130307430326437),(1602,1148550411634589793),(1603,29058531360),(1604,108202698242201285109932073),(1605,108202698242202934377373737),(1606,3837170491152367091720),(1607,8117540287063797440669),(1608,9335025395928627847325),(1609,9445872513899875115196),(1610,8117540287063797440645),(1611,14941993317839235235844),(1612,108203546837467972772864070),(1613,1720506457818873950),(1614,11437229051169969717255),(1615,12987016787981905797152),(1616,6288240242294397210951375544066070),(1617,12987070831176964505632),(1618,1711437685778686053),(1619,114857251049340193007870036),(1620,67798092583308796981481665444505321504),(1621,972895730905170070),(1622,208915598639163),(1623,14429642884),(1624,1720444884831576111),(1625,37480832969667857997201452),(1627,13429788193594314162225),(1628,3099395315889445421062),(1629,1148557009375576286),(1630,1153061709319749815),(1633,126035128849273411609469005),(1634,940942028866989159240029577293),(1635,13208337187768912715823),(1636,10330559509787811454981),(1637,841829755485587614731245502468),(1638,13208337187768711766095),(1639,1153061709319692471),(1640,1135029716073300092),(1641,13134568226422474448964),(1643,13134550210374026240036),(1644,2515249074903823188992562502352900),(1645,77380587498732848476881044),(1646,945824576877196547209141010476),(1647,107598235323386772811522116),(1648,16980598910),(1649,1153060609606778989),(1650,115465402853049207104331808),(1651,175930383753248),(1652,114861087508179586827198532),(1653,1004420926618452022),(1654,25389360799404313821626372),(1655,89464347758918367367462917),(1656,1711436584051941421),(1657,89464348029139843910148101),(1658,1932061834005889044),(1659,10367538570177045381128),(1660,257506036793989633953746812936),(1661,968378385771675814),(1662,972895727079120967),(1663,999917878961037335),(1664,1720444884026376251),(1665,5111721884059016084216892993274004),(1666,9445881522748665872591),(1667,9445881522748665594029),(1669,1148557009375428796),(1670,33853944789827131569438764),(1671,32946549363266367393218604),(1672,222105241526313),(1673,8892375605650314944687),(1674,1148557009375109293),(1675,572024229194088480),(1677,1531274456948449348),(1678,1783495277937418316),(1679,2941239),(1680,2140043011473245519876),(1682,38386863039903750380847126),(1684,139105066926284),(1686,633901773564580931693564182716),(1687,15975128088354113134599),(1688,8412688192243149996164),(1689,8412688192243150266515),(1690,9445881516150320652460),(1691,1143983031003308064),(1692,1139528917050818717),(1693,77380661380303427724550301),(1694,4612235510912402063389),(1695,1824027674583752780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753000,get4 s2753000 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753000 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1adc417822d1739 0x14b4118892509d2 0x80c10089210bda 0x249c1b0817903f6) (w 0x110463541798692 0x8c65098794845b 0x5d431d8179123d 0x156c49a417997ce)) (q (w 0x18ee1b08a828693 0x123e4bf89bb091d 0x20be22584a708f1 0x2ab605f84d91232) (w 0x1db441581450ada 0x14a431d8a83091e 0x2e7638e8b4a9687 0x249446986b71a79))) (q (q (w 0x2d2c532872301fa 0x24842f685530ab2 0x1bfa5eec4a70896 0x2f7448c4bef8c56) (w 0x2d0c101863b1506 0x18ee0bc8be702ea 0x166a4fcc9f90ad9 0x249446985590e46)) (q (w 0x15b406884e90b37 0x123c3b6882b028a 0x1bda247c52906c2 0xd84539859b09d2) (w 0x2a0c24782010a52 0x1c8c1a58a38891f 0x5e4247863a8b37 0x28120bac17517ce)))) (q (q (q (w 0x30040a141798e2e 0x1c5c622448f8476 0x1bde61f89248c77 0x163c10188510b89) (w 0x9041d68921190e 0x14c00780ff0dee 0xaa424d849d073e 0x112c699891f0bca)) (q (w 0x27dc6264241894e 0x26ec3b88aeb10ce 0x1f443e987d5017e 0x15645cc8a650f9a) (w 0xbec1128a830aa6 0x247c49185e50552 0x246425382410896 0x18ec37b42419246))) (q (q (w 0xd2c0bc46f786b2 0x30bc33389250bf6 0x80c0fe82290c7a 0x136c6658137060e) (w 0x217c65488d3077a 0x219c4fb8c6102b6 0x1f544bf89f10ee2 0x1f343e787d10fa6)) (q (w 0x17449386f70706 0xaa42f28c3900b6 0xd846328b9882b7 0x179415482fb044a) (w 0x2a0c0ad4a739246 0x247c491824114e6 0x1274081818082b7 0x199a120c44b094e))))) (q (q (q (q (w 0xef426d8c5d0c7a 0x27dc62f885f1952 0x27c43b88aeb10ce 0x1f443e987d50406) (w 0x1bdc1c18ab90f9e 0x246461c8a73124e 0x179464682a90482 0x9060ad8923123e)) (q (w 0x129c54b8c8119d9 0x29cc2f28cf31232 0x219c4fb8143028a 0x1f54100877115d6) (w 0x2e6455c87d10fa6 0x17941208a8306c2 0xb7c48f89230552 0x56e0ad82fb044a))) (q (q (w 0x1bb42fd84d9107d 0x19b2120c6c302f2 0x56c5f346f78bfa 0x13a42b6415b82ea) (w 0x1086210857082eb 0x56a41fc4f10ad9 0x25fc181415b8376 0x2f2c1c2485f8f9a)) (q (w 0xe1254bc60514e7 0xd844d24ab993b6 0x174c148821e934b 0x1dc45fb4b438bae) (w 0x2f2e1b08d249733 0x2f762748bfb0285 0x118a5fbc2030e91 0x2fee2b689f393e6)))) (q (q (q (w 0x2b74617c2930ca5 0x324c0bc4c35988a 0x30fe4fb856c9873 0x29ae35b8a6b0705) (w 0x3a626c4c90d9d 0x278c37c4c5b88a6 0x1adc37c49e38ada 0x95c1b7870e98bb)) (q (w 0x318615c82b316b6 0x318e30b851b1369 0x319615980850145 0x31ae32383770e1d) (w 0x1a320adc15b1235 0x1c743594c6198c2 0x323620386549903 0xe6a649c0d11291))) (q (q (w 0x33342b74ca987ce 0x32fe02183a8996b 0x182c1c787e310a9 0x319e63385709983) (w 0x33361af82090601 0x312466ac20b0609 0x33b63d28bb90e76 0x34261fc83f50b81)) (q (w 0x9c0514cb5996a 0x154424d4027814a 0xe2c06a84689a33 0x349605c85d49a47) (w 0xeda693c6f30ba6 0x35062e48d2b881a 0x143c6a1c503078d 0x1ce4429860a9a8b)))))) (q (q (q (q (q (w 0x301e0da8c069a8f 0xd4a6a4c7c5111d 0x1ba26a5c62d0d6e 0x144423f4d4d8e4e) (w 0x354630886e89a9f 0x19aa6a9c5a71071 0x225437d4d5590ce 0x35043864d579632)) (q (w 0x12b408f89fe9ab3 0x2e260248b889ab7 0x121a6aec693090d 0x223a4f0c56d13c2) (w 0x882578c6b715e2 0x174602a82910ba2 0x194a6afc065001d 0x2f426b0c40d0b92))) (q (q (w 0x27826b1c2ab0846 0x102c1db4d65887e 0x35a624f8d67893a 0x18b437f4d6b88a6) (w 0x19ac5e785709adb 0xd42d481f69adf 0x2bcc34989e09ae3 0x28643ed838e9ae7)) (q (w 0x26264c486dc9aeb 0x288a6bbc075014d 0x1bf41fe86350d7e 0x25f44dd84850dfe) (w 0x18540f685ae9af3 0x174c03485d49af7 0x35fe2c985ae9afb 0x36062f485930b59)))) (q (q (q (w 0x112c24f4d838bf6 0x361e10e8a3c9b0b 0x35f20c5c18b0ad9 0x17026c4c5e90b26) (w 0x17126c5c48b13da 0xf042914d8d93da 0x242c50d86649b1f 0x14443784a1b8c5a)) (q (w 0x364e52484649b23 0x16826cac12f1b09 0x27826cbc58f0bbe 0x13742958d99888a) (w 0x33c667883849b37 0x12fe25e84bf08c5 0x1aaa6cec10d0911 0xb1c1734d9f8b26))) (q (q (w 0x33d667a87b49b43 0x368e23b803308f1 0x15c26d2c1af1449 0x33c09f4da78362) (w 0x36ae0dd813e9b53 0x36b606884eb08d1 0x36be2988361134d 0x301a5b7cb6f0df5)) (q (w 0x28fc1734c078a62 0x36ce32387129b63 0x36d638982950351 0x1c9c6dbc4350b11) (w 0x36ee31f870c9b73 0x36f622584a9145d 0x1c4a2e5c5450b95 0x10240d44dbf8a96))))) (q (q (q (q (w 0x370e06e82e69b83 0x11f26e2c26d03e5 0x153c3894dc78b56 0x19142ae87129b93) (w 0x373628f86ee9b97 0x211a6e7c8271035 0x1b0c63545cf8b9e 0x1b0c1bb8a9c9ba3)) (q (w 0x1c945314dd38e4a 0x3756215858a94c7 0x127a6ebc7b7108d 0x12726ecc49d0816) (w 0x3446024ddb894e 0x21bc3d682e69bbb 0x378625589fe9bbf 0x36b26f1c7970479))) (q (q (w 0x11ea6f2c7cf13e2 0x11e26f3c47907ca 0xeb44bd4d039a06 0x37ae2ab8dda9bd3) (w 0xe0a6f6c85f06fd 0x17b43594def854e 0x37ce1b086fa9be3 0xba26fac5e90d65)) (q (w 0x7242c54df78f6e 0x126c029849c9bf3 0x4ac1d784a09bf7 0x112c2538dfa875f) (w 0x86c20886549bfb 0x1aca6ffc5d70ba6 0x380e2558e018e52 0x12ac5d584a11bfe)))) (q (q (q (w 0x38161d985d700a2 0x127a703c6110b5d 0x7342c34e0980a2 0x167c4b886649c17) (w 0x25c60e185868b3f 0x383616383610605 0x160a707c2f30b5d 0x169c3594e118a9a)) (q (w 0xe6a709c9b31a9e 0x1c4270ac6110c2e 0x2aba70bc70d185e 0x386e4288e198f86) (w 0x28c256cc20315b1 0x12a622584a901ea 0x387626984cb08f1 0x1bc270fc6a11bf5))) (q (q (w 0x6bc1bf4e21972e 0x38962a785889c47 0x160a713c1c70b19 0x113c23c4e298a8e) (w 0x38b6144868a9c57 0x16c2717c2730c4d 0x6bc09f4e318b26 0x36c66d884649c67)) (q (w 0x1ba271ac7c50f75 0xf8423b8e378d42 0x70c2c24e3987ba 0x4347064e3b8a2e) (w 0x37e62a78df89c7b 0x19aa71fc4511bf5 0x219c3344e418552 0x39164f286fe9c87))))))) (q (q (q (q (q (q (w 0x29a723c0f5105d 0x3742724c43300ee 0x6d41bf4dd18e32 0x39361db849a9c97) (w 0xc525b9c45116e5 0x114424e4e4f86b2 0x16c46e285ac9ca3 0x184438c86e89ca7)) (q (w 0x1541db4e558d86 0x396628884769caf 0x7ca682c54b1a09 0x35c4cc4e5b84d6) (w 0x397e4d683049cbb 0x2d6c5e4836f0f91 0xae415987c984ae 0x12741d98c5a9cc3))) (q (q (w 0x2a45724c5b8942 0xc04666830506b6 0x2a9c2b28ae09cc7 0x39961b086b71562) (w 0x1cba145c28b0ca9 0xac43434e678742 0x39a63788b0f0c86 0x39ae1ec84bd077d)) (q (w 0x1aca736c63f0bb1 0x9a44b54e6f8962 0x1a7c2d7896b8b5a 0x1c8c3088a1f0dd2) (w 0x13a435b89e29ce3 0x32c06f873e9ce7 0x39de2748bcc9ceb 0x133219bc33702c9)))) (q (q (q (w 0x26b41814e7986da 0x39ee4be897f021a 0x1ba4138832f04ad 0x1cfc7354e7d8dda) (w 0x1b6417386d7003e 0x1fdc1734e7f85ca 0x34662288d189d03 0x1e240888c9d03c9)) (q (w 0x1e263d28bb90e76 0x194a741c25f0db9 0xb92742c295082a 0x3a0e4c38a351d06) (w 0x29b2743c3f50755 0xdf2744c3610a62 0x2bca745c97f0f9a 0xa9c5fa4e8d89e2))) (q (q (w 0x5f40504bf580be 0x8645a3417d814a 0x3a3e2fd85a0968f 0x512500ca01090d) (w 0x7c41cc4e9180be 0x3a560f68bfc9d27 0x128a74bc63f0999 0x1bea2e6c6ab0b9a)) (q (w 0x128a74cc36115be 0x1be274dc7150d42 0x26da74ec6b70a62 0x184c1cc49b789d2) (w 0x2d8e1088b629d3f 0x349a750c40d0769 0x1edc1724ea38c7e 0xfbc13986249d4b))))) (q (q (q (q (w 0x3aa62738c9e9d4f 0x90a755c4731b01 0x153c2c34243817e 0x3abe202858c9d5b) (w 0x2bf227fc3cd09fd 0x3ac667283f50d26 0x118a5fcc2d717f1 0x17b47514eb3947e)) (q (w 0x1adc44486d89d47 0x2e7c3d982e49d6b 0x3ae621a8b509d6f 0x388275dc6190de1) (w 0x129443b4e218a2a 0x27744854ebd8896 0x38be1f78e2e9d7f 0x3a5a6edc44b1bb5))) (q (q (w 0x112c6f54e978e32 0x38e61ef8e389bd7 0x1f2a5b1c5ef16c5 0x177c64c47cb8a12) (w 0x35ae0068d6a9933 0x34f261cc6c31871 0x6dc5fa4d3d836a 0x2a5e1528a9697eb)) (q (w 0x902734c5ef1cd1 0x94416142418e2e 0x178462b42c18582 0x315e2278d328587) (w 0x330a699c7171871 0x17cc7384cc389e6 0x33161e68cc49ce3 0x3b0626d84e7077d)))) (q (q (q (w 0x325a0b0c58f02c1 0x1a846e34c97819a 0x147c37686f119b6 0x11f26e3c0fd0696) (w 0x336c37886a11906 0x147c07e834b1456 0x3b0e54d88ba9907 0x3a92762c3ef0c49)) (q (w 0x8c411b4ec7858e 0x80c2f08cc7050a 0x2a439d42318586 0x168c18280210eca) (w 0x28d44b7897f05d2 0x163c16387970f2a 0xa1610185e103b6 0xe3435c84430d39))) (q (q (w 0xf5432f8cb70e76 0x168c2d088690032 0x8dc01e8ec7108e 0x1f8c42982850472) (w 0x171463e87a50e72 0x8c42c782030bc2 0x8c616181db058e 0xa1636084490d39)) (q (w 0x1aec1c68c310d39 0xf545e38cb30fb2 0x28642208a288893 0x112436082850d3a) (w 0xf5432f825d0462 0x3b1c42385a30b42 0xf411b82c318fa 0x80c2f085c50472)))))) (q (q (q (q (q (w 0x1eac43742318b1e 0x11260f182e8850b 0x1a76102805b0471 0x36da3ecc71b15b9) (w 0xae434748538e42 0xbb263ec61910d3 0x32de2318cb3947e 0x36de3748cc789b2)) (q (w 0x30ae61581c3031d 0x3b1e362850d1455 0x397a764c3e70de1 0x2f5a72fc97f12fa) (w 0x3b362d78ecb87ca 0x3b3e1748dd70b45 0x268609f89a112d1 0xe6a584cb090b85))) (q (q (w 0x23b22d4c0350b52 0x3b4648689450586 0x1414769c515078d 0x3b5e08384869dab) (w 0x14ea76cc3a115c5 0x128a412c761104a 0x6fc0b24edb88a2 0x118276ec1a90356)) (q (w 0x1cfc6ba83bf09c2 0x43c16783049dbf 0x13cc5cd84609dc3 0x3825cdc98713e2) (w 0x1aaa070ca190ec6 0x13c44574ee38e02 0x299c2ed4ee59136 0x3b9e211892294cf)))) (q (q (q (w 0x161a732c2c71cc9 0x1c5c56e4eaf9d5e 0x43c08880e09dd3 0x145c2c440e1821a) (w 0xa043354eeb885e 0x129472c4eed84f2 0x229e1bb88a69ddf 0xb1c42fc85f06f9)) (q (w 0xfc08a4ef186c2 0x128208ac3030602 0x316a779c0470096 0x3bd60058549024a) (w 0x288a4dcc9b90dfd 0x168c2d083d50c02 0x1af429a86f89def 0x3bee0e481a29df3))) (q (q (w 0x288a77ec7ef0755 0xdf277fc5350a6e 0x25da780c8890fae 0x10ac1e349778592) (w 0x32f2782c4311e07 0x1a9423e4f078e36 0x15bc1e6856c88fb 0x3c2e39186b29e13)) (q (w 0x3c3625384b5117d 0x3c3e49484af1179 0x3c46319863712a9 0x3c4e39d8791041d) (w 0x13fe27f879f103d 0x288a78ac9fd05c9 0x3c3a151c7ff0546 0x35c59f4f0d9e1a))))) (q (q (q (q (w 0x84c2f585d49e1f 0xf5430642138b26 0x76c2c781610b42 0x1d4650c87508c1b) (w 0x7960f2873b0f15 0x2fea3c5c5370dfd 0x1bfa78bc52b09b6 0x4344d04f198a62)) (q (w 0x2b8a78ec0d11e37 0xe24054804107ea 0x12144b485690042 0x20544fb846308c2) (w 0x223c448889513e2 0x344278fc531087e 0x3c861bf838506b6 0x170a41fc1b5107d))) (q (q (w 0x295c1828f238d32 0x63a793c7c31e4b 0x3b220c9c18d0326 0x76c1744ec987ca) (w 0x3cae35186e89e53 0x35c796c0cf11a9 0x9cc138818e9e5f 0x48477981509e63)) (q (w 0x1d3c40e84f89de7 0xb9c00f81e489f3 0x9541a741e585ca 0xecc2eb481d84a2) (w 0x14ac5e34215842a 0x4341814f338a5e 0x12c1da4f35858e 0x175402a85d29e6f)))) (q (q (q (w 0x2f1c3ef83aa9e73 0x3cf61018b0a9e77 0x50279fc6b71335 0x112c7264f418eee) (w 0x18145114f439bfa 0x21ae589886a9e8b 0x76c3cb8a3515f1 0x173e2e785a09627)) (q (w 0x76c1638eb70479 0x3d1e0868e5e9d6f 0x3bf27a4c10d0915 0xe7c6074efd8e7e) (w 0xcc1cc4c0f862a 0xc1434d8d9c9e97 0x21fe43f85ae9e9b 0x34029804f1db9))) (q (q (w 0x1440268edc9e9f 0x112c6ad4edd801a 0x3d4e21a86849ea3 0x14c40dd810d1795) (w 0x14c46d7848a9797 0x3d5e25583b49eab 0x368a777c44b1ddd 0x289a7acc5110896)) (q (w 0x288a513c97d1376 0x27f41be4f5b86be 0x18dc73a8e6a9ebb 0xb9c36b8bed0416) (w 0x261c58586fb140e 0x1f3c4bf89bb146a 0xd84163837d0f9a 0xb2c5d84f5f8d6e)))))))) (q (q (q (q (q (q (q (w 0x1d440304f618592 0xe9c0888b3c8ea3 0x3d8e0dd8382967b 0x3d9635c84e10da9) (w 0x225a7b3c3751539 0x47c2504f699d4a 0x3db606581129ed7 0x288a704c0551c11)) (q (w 0x1e6c1c04f6f8c62 0x29dc79a479b963a 0x26b441986fe94ef 0x14c408683611b5e) (w 0x3dc62ff8bd0963b 0xb9c18180a903c9 0x212410582c71e7a 0x1f0c35b8b2716da))) (q (q (w 0x223c4c388970f6e 0x2b827b9c3611e7e 0x36bc7aa89ad0b7e 0x4341b08b1d0a62) (w 0x3dde1638aec9eeb 0x21227bcc43f08c1 0x3dee35b884b130e 0x288a4fcc9f90709)) (q (w 0x20ca2ffc6010bfe 0x20ce1ab89a7135a 0x3df61b089a7821a 0xb927bfcadb1215) (w 0x3c044244f8183b6 0x3cfc504837c9f07 0x3e1e02783b69f0b 0x33b27c4c4a10352)))) (q (q (q (w 0x14c47a44f8b8186 0x3e3616482e49e93 0x1be27c7c2cd0601 0xe127c8c5330c6e) (w 0xa8411e4f939a22 0x48c0594f9583ae 0x168a059c44f05b2 0x4fa2d1c1dd0716)) (q (w 0xd746804f979892 0x3e6e0568c589f33 0x2df27cec6330cd5 0x19b27cfcbb90402) (w 0xaa41be4fa18552 0x15bc26e8c4e9f47 0x42c39f4fa58ada 0x1aec36b4fa7820e))) (q (q (w 0x3eae02983b49f53 0x15ba7d6c6b71215 0x6ec1bf4faf989e 0x3ece08689d69f63) (w 0x2df2604c4f11811 0xec7a64fb5807a 0x19b27a6c10d007a 0x4b45b44fb7879a)) (q (w 0xd8c1ae87a49f73 0x3ef65a7899a9f77 0x1fe25cdc43f1735 0x2c5a7dfc2ed03aa) (w 0x7ec2e34b1781f6 0x3f0e34885c29f83 0x10827e2c62d1216 0x4445be442189da))))) (q (q (q (q (w 0xdf41138b0a9f8f 0x2cf61058b3c844f 0x45608a80070ed1 0x2cb23b4c1bd1bdd) (w 0x1edc4f88dc30d36 0x3f2606f8b7c9bdf 0x502625c7a11895 0x8ea7e5c05b0216)) (q (w 0x3f361d5803d0086 0x3f3e1ff83f70cd5 0x1222783c54f1e0d 0x3f467d3873f074e) (w 0x118268dc4bd1a35 0x317266fc38919be 0x3f4e29b848507fa 0x13f27eac54d078d))) (q (q (w 0x12127ebc79f103e 0x153c4294e879d0e 0x3f6e30486d69fb3 0x8e27eecfa71d81) (w 0xf4c6ba4fdf8086 0x3f8e00c8d749fc3 0x5041fd801915f5 0xf4c4b484bf0912)) (q (w 0x3f9621f846308ca 0x1bfa7f3c1db05d9 0x6bc0a24fe98b7e 0x1adc5cd83be9fd7) (w 0xbb27f6c5350a6e 0x3e547dd4fef83c2 0x19341bb84cc9fe3 0x241c78389269fe7)))) (q (q (q (w 0x3fde2a083c69feb 0x3f8c1018aef1ae9 0x3f8e1fe8f3a95df 0x16927fcc21d0bad) (w 0x16963788cdb0bf6 0xbb2677c01519dd 0x37c7b64ffb83aa 0xff435e83be9edb)) (q (w 0x1bfa7fec6ff0dfa 0xff477e4fff8c6a 0x40061fa856e87fb 0x243c4a18f0712a5) (w 0x207c3f0838e9e0f 0x2f1a3f0c3d309fa 0x234a40fc4f309c2 0x44a801c91d0a32))) (q (q (w 0x1b0443741138152 0x3f8423246c19772 0xbfc1be4fe188c6 0x35d41e5856885ff) (w 0x401e04383c6a00b 0x3f7a804ccbd1219 0xe411c4fdf807a 0x3f7e7ef8489007e)) (q (w 0x3ede7eb83d91f6d 0x396a804d0091295 0x12f47db402d805a 0x2ec42e14e5b9f9e) (w 0x3ede34c82cb0592 0xc0c10186f50509 0x12f427e4285860a 0x80c2e344fd99ae)))))) (q (q (q (q (q (w 0x335e0108afa8deb 0x16b2805c64d0fb1 0x43c636500d8bce 0x403e30f81f298db) (w 0xf1a0b5c16b06fd 0x164c80650118c96 0x404e166886ea01b 0x404a80ac3fb1e75)) (q (w 0xd7c3d250138d76 0x118c66b8460a02f 0x4066101901499af 0x14ea80dc69f0e19) (w 0x309a29dc3b90776 0xddc6d9501d98d6 0x168280fcae91b67 0x35c45c50218b1e))) (q (q (w 0x409601e8488a047 0x38c2813c69505c9 0x96c1be4e318bd6 0x23f20f2c2e503ca) (w 0x14ea814c8c101ae 0x409c36c453b9052 0x409e30e83c69053 0x1baa6dac3771b69)) (q (w 0x37445b502b8c3e 0x162245bc8cf1166 0xddc587502d8386 0x40c606e88d2a05f) (w 0x40ce0df81c711b1 0x146481acb0f13bd 0x407c68550378e36 0x13cc4124d0b8e32)))) (q (q (q (w 0x40d280fc4bd09d2 0x1640a150358e36 0x62403a8ba480b3 0x95a5d2cb0f031e) (w 0xf1a1b5c37106d6 0x2dda81cc5550aba 0x9a43784b77837a 0x227e44f88b8a077)) (q (w 0x2f2281ecae90dd9 0x8c7f0503f86ee 0x410e0f082e4a083 0x153c28c8db52069) (w 0xe2c57150358e36 0x411e318866aa08b 0x31b4824c27f041d 0xfd41df504b9dc2))) (q (q (w 0x15bc6398f091f4e 0x4136298813501aa 0x1cfa107c281041d 0x1bea827c0c501aa) (w 0x163c66f50518c6a 0x3f5a66fc96f13e2 0x414e1d0890b0d7a 0x22ea12fc25f05c9)) (q (w 0x10a42c4505581ae 0x2e4412b50578e4e 0x32c41be505986d6 0x83613f820c9963) (w 0x83e585820f0dfd 0x2d0660684f51681 0x23025e7cbcf0cd5 0x121282dc8d901a2))))) (q (q (q (q (w 0x2c644fb8969209a 0xf4c7eb504d887e 0x301c27589f2a0bb 0x1c5c4ef49f3887e) (w 0x301e12c8a2293bf 0x17524e0c9c11091 0x7d44cc505f8c86 0x36720fac43f08ca)) (q (w 0xe247eb50619b1a 0x415e2a690569faf 0xf1a831c1af182d 0x36bc4b450658aaa) (w 0x2c647f250678a62 0x1eec3e089f10eea 0x2d3e3168b4ea0d3 0x1cfa5e2cbc515ed))) (q (q (w 0x41ae4b083bf167a 0x389a836cb7d1e65 0x389e41c86e907c2 0x5e2837c7d710d9) (w 0x209a312cd330c4a 0x10c77e48278d32 0x41ce3dd8302a0e3 0x7d27a0cf411035)) (q (w 0x20920fac0d1035e 0x301460b83a109c6 0x43421f81af1e36 0x16bc0198ba889c7) (w 0x15c0a04ba98b62 0xb346a48d00980b 0x1a5437d4d498d7e 0xd8c4b350758606)))) (q (q (q (w 0x41e67a68142a0ef 0x363283dc8131fa1 0x36367e883a70416 0x14bc20d83a11501) (w 0x41fe2748c16a0fb 0x364a840c10d20cd 0x170a6c9c38907b2 0x3d12841c6310412)) (q (w 0x145c1e34f458c06 0x292423050858a0e 0x36362c78d8c9493 0x50203dc42b00f5) (w 0x2e640a150879e9a 0x422e3288714a113 0x2b9a846c71f0d65 0x374c613508f8732))) (q (q (w 0x25c2848c61f0a9e 0x34d461350938a32 0x1f6632587d89a6b 0x148a84acae916e9) (w 0x37445875097898a 0x426e0f18a44a133 0x78c74083631961 0x203c3db82ed1fde)) (q (w 0x119452f87cf111e 0x25e44f78f349963 0x18ac2ec509d86c2 0x14dc1d08d8aa13f) (w 0x6a47428714a143 0x3a167e788248e2b 0x7924d6c9ad05cd 0x39d20f2c7d70f6e))))))) (q (q (q (q (q (q (w 0x1e841738591167a 0x1f145cd884f1632 0x14dc29a8a351fda 0x21d43dd87bf0f82) (w 0x10fc35b83610606 0x29447f24591858e 0x1eb43da897d0eea 0x3f963b78140967b)) (q (w 0x25a418283fb20e1 0x1b5a7f6c43f0912 0x261c3e282e50b32 0x6f46b14599946a) (w 0x41c667a82ec9ac7 0x27ca80fc3fb203d 0x28fc6e149f381ba 0x428e1638b2d147f))) (q (q (w 0x189a852cb3d05cd 0x115c6cf50a784ce 0x42ae19088baa153 0x288a856c02315f5) (w 0x360a857c4f309c2 0x108c2b84d83870e 0x16643dd50b18372 0x1adc21f85910606)) (q (w 0xe622c8c361058e 0x28fc6064599885e 0x2e461b78b90947f 0x30365f689bd0dc5) (w 0xc52743ce870ad1 0x10bc2c650b386e2 0x16460868590a16b 0xc845bc88bb120e)))) (q (q (q (w 0x12fc41250b78632 0x29446ce896907f6 0x1ed459e838912fa 0x4344bc8db10f5a) (w 0x232c48b80d7058e 0x2de421f8319216e 0x118a85bc3210ac2 0x29446ce8969203e)) (q (w 0x407e3d687b512fa 0x10fc483810d12f2 0x2de406b83190de6 0x7a285bd0b72156) (w 0x24920f4c7bb09b2 0x153c4b850b7a16e 0x42e6086890692e3 0x25e4086843f203d))) (q (q (w 0x35c5db890d0b22 0xc6485b8b792156 0xe9c76c4591924a 0x27764ee8d6c9db3) (w 0x3bda80fc39f213d 0x1afc84187a503c2 0x25bc3e2884f0f42 0x204c40b84e709b6)) (q (w 0x10fc4b489d72142 0x18b42c782c70a62 0x112435e906a8d7f 0x337c3e28815109a) (w 0x225c44788910f6e 0xb1c298843f1ada 0x1afe35f810f0b1e 0xba47f0802308c9))))) (q (q (q (q (w 0x18a2835ca3513e2 0x28d41734629837a 0x219c7765083858e 0x2c9c1078f131126) (w 0x3bb6398878d06c2 0x370c2328fd708c5 0x41127ebca3513e2 0x8c3f050458712)) (q (w 0x370c174846508c6 0xc0c3dd8a3513e2 0x426a3f0c2c7087e 0x139c7fe509b8716) (w 0x2c6444b84610e5e 0x1eec3e087c313e2 0x373c4b4509f887e 0x6f44fd86289b9f))) (q (q (w 0x163c10486c0a143 0x20b418090431d0e 0x27c43e187b712fa 0x1b06163880f100a) (w 0x83a743c4232141 0x26ec39786ff0b7e 0x1cc4593878d12fa 0x203c40281e30f86)) (q (w 0xd8421f8465148a 0x16fe833810f0222 0x32c2360c6c108c5 0x1e3616590450d2a) (w 0x1dbc40990250281 0x41742314a458216 0x3aa48364cb188ca 0x118c1c58fdca04b)))) (q (q (q (w 0xb9a822c43f08ca 0x3f742b6506d8f6e 0x27c43db882d0892 0x6ec06b9045101e) (w 0x15bc83688369fbb 0x6ec06b8fdd0836 0xd847eb90729fbb 0xb1c21f85370a6a)) (q (w 0x82c1d38c0a9faf 0xd6c1af8ae4a0db 0x42861da85da95cb 0x18cc3c58adf1dd9) (w 0x89426d8ec1189e 0x1e2e39f836116f2 0x1f82776c35b202d 0x28123f0c53506c2))) (q (q (w 0x2c3c12b90178c3e 0x1be25c8cdb51722 0x1e34319841b13ca 0x10fc78b8fdd0d2a) (w 0x6ec29889a10216 0x417c12b478d81ae 0xdac18a86a705ae 0x36d621783c693cb)) (q (w 0x41041764fdd8852 0x410651a89f114be 0x417285bc3850f9e 0x1edc4bc505d87f6) (w 0x42ee08689691036 0x6bc6e18bd51cb9 0x28d44bc4e5d858e 0x42fe6d5876f217b)))))) (q (q (q (q (q (w 0x1644860c7251239 0x3f5e7eb87e0a187 0x14c450b50c5821a 0x1642863d0c30b22) (w 0xc644834bd997b2 0xaac5e78b76a193 0x1f0c70650cb8846 0x1afc835888ea19b)) (q (w 0xd84163843f1ada 0x36244478bee8d7f 0x35b25f7c8c320d6 0x1e4c79d8fc5041a) (w 0x15bc7848c4f0836 0x295c4dd882d0e5e 0x83640289f112fa 0x640a290410edd))) (q (q (w 0x1e3410684651fc2 0x10fc78b90bb044a 0x2684083810b17b2 0x431c85580d70376) (w 0x1c5c4938b792186 0x2c3c696420d8b22 0xc6c488472f96c6 0x1e4e25b858a8f1b)) (q (w 0x2d8e5bc80d72155 0x42ac86490c52175 0x16445b186d116f2 0x34b619088c697b3) (w 0x1cbc1de84d91e3d 0x14c41cf8efd1ffa 0x225410750c38e7e 0x2bf440d8b190f86)))) (q (q (q (w 0x1cec1c487912186 0x22cc5f7909b0b7e 0x89421f89210642 0x14c485d82c713e6) (w 0x419c087811106c2 0x1b041df420f8bee 0x2df41c487e91d82 0x426c2df87310e7e)) (q (w 0x4441b08531087e 0x2cd2360d067021e 0x204c4478b271fd2 0x14c45b190830f76) (w 0x43245bc8bd906c2 0x27cc1078d2c93e7 0x2f6429890c92176 0x2d8c106859116f2))) (q (q (w 0x27ce78f8ffc841f 0x1cfc1c483bd1706 0x426c2df86c10f16 0x1afc490832117de) (w 0x419c85d8111021e 0xb1c1b08bd90a62 0x10fc5b1820f2192 0x1bb2107cb79044a)) (q (w 0x37447145bf961e 0x15743258ee88d7f 0x2c3c3768a5d0d83 0x35c85f478b9fe6) (w 0x41746ce4b63821a 0x2c642328463097e 0x3cd43dd87c113e2 0x2d8c4938c4506b2))))) (q (q (q (q (w 0x35c85d8e5d0a52 0x10fc10790c92156 0x8342c886d116f2 0x83e64d8d7c841b) (w 0x7a679a81e91cf9 0xe2c2c8ca570461 0x2c4c1748ecf0f5a 0x2c4e16381db0b1e)) (q (w 0x2bbc52884e708c5 0x10fc1738db10f6a 0x2d7c2434aef858e 0x2f66088906c96bf) (w 0x1622520ca4108c5 0x3cf25f7c40b0806 0xde264dc7c306c2 0x34b63278411082a))) (q (q (w 0xa4c14a8abb1479 0x3b626d8c6550522 0x204c66f87c50d7a 0x163c21f89691b16) (w 0xb2c76c8f7e9b17 0x17cc4894f1f8d2a 0x1e742c84fe9921e 0x76c2d08847107a)) (q (w 0x17ec2c8c2c70b1e 0x1c3c2088c44a0bb 0x34b46d8506d8d86 0x3a867508b429b63) (w 0x292a0dcc1b91d21 0x76c50a50838d32 0x426e3dd9069146a 0x42fe06b810d1e6a)))) (q (q (q (w 0x28543bb82290281 0x25a459e8b5f1036 0x35c21f810d058e 0x3d067a08968a187) (w 0x43161cf81fb1479 0x1e9c0a082850ed9 0xc1450a81d50452 0x41a459e836506ce)) (q (w 0x10fc08682c7217e 0xf1a142d0c301ae 0x426c1824367898a 0xbb259ec10d058e) (w 0x76c4b4881b0f6e 0x2ba480b8c26a137 0x2cf280bcc4506ee 0x3acc2244b3d81ae))) (q (q (w 0xa5455d4eb381be 0x4441008b5ea17f 0xe2c8418eb2a187 0xef44f94eb381be) (w 0x37c73a8efd0772 0x16b480785b08773 0x403e02885d693e7 0x8c2841c64d0ba9)) (q (w 0x25bc5cf884f0b46 0x76c2c787bb0f7e 0x26ec7e245a3858e 0x294c3f64fc594ae) (w 0x28d44f8896f08c6 0x95c85f85d68fdb 0x294e16b830b132e 0x201259ec2031679))))))))) (q (q (q (q (q (q (q (q (w 0x42fe231880f1e4e 0x2244835884d1e45 0xc5437c81fb111e 0xbb2791c6a30d6a) (w 0x2e8c84150c797aa 0x190c12b4ba384ae 0x186434f86c71afa 0x433e30c8256a107)) (q (w 0x1a7c3638d130de2 0xc8c66390d18dda 0x23e421f813301ae 0x43561b78256a1a7) (w 0x5e474b8ff30c32 0x2bf4752881aa1af 0xd840ed8a410772 0x10fc16385312186))) (q (q (w 0x1bb21dcd067021e 0xee426c86f12106 0xc6c48390d7124e 0x76c86988bb13a6) (w 0x3a962db88f90d66 0x27dc57e90012089 0x1eb43da897d14a2 0x76c06b82ed1342)) (q (w 0x41160dd8531087e 0x420e30c82650d0d 0x279a481c2b31205 0x18fc74b9083065e) (w 0x26a40d250d38bda 0x185c54d81030392 0x6bc6a68145027e 0x95c46986c70662)))) (q (q (q (w 0xcc63218641161e 0x17644f281290769 0x2c3c0e1821920ae 0x36e482b89a8a1b3) (w 0x353454d86170392 0xd3c0d786c7028a 0xdac19890d911a6 0x10d476181448663)) (q (w 0x994469868f035e 0x1dd41988619069a 0x35c66382ed0f6a 0x116418d84b91176) (w 0x23e4359843f0902 0x2bf47f186fe8663 0x139c26d897d1376 0x14c41dc87ad2186))) (q (q (w 0xb1c1b089d105ca 0x249c19889070646 0x1acc0ed8ea521a6 0x16dc21f88f9123e) (w 0x1a1a198c7230bda 0xe741744287850e 0x109c295856a8773 0x3e9c4018ec1077e)) (q (w 0xe240dc813f12c2 0x1dbc409882d0716 0x17842c787ed1496 0x256406b81bb03b6) (w 0x109e21f88cb12a6 0x3744401cbf904ad 0x5e430c86c306ea 0x18ec18486aa97f3))))) (q (q (q (q (w 0x34cc29184c5098e 0x109c36186ed17f2 0x165432c84590636 0x1642213c5610e46) (w 0x241c0ed85e11d66 0x17ec26c891f1242 0x249c36181790dda 0x109e391843f084e)) (q (w 0x39e47598591120d 0x17ec30c866f09b2 0x76c36181790dda 0x177448f8921124e) (w 0x76c6634bf98e46 0x249c36186ed1e0e 0xbec35989d301ae 0x185c1e34db9887e))) (q (q (w 0x3ace4e883229d4b 0x36e4783c9271902 0xcc421f8bf9084e 0x2fea213c8f90e46) (w 0x2e4a5fcc0d70376 0xc6c5c9c6b30902 0x1edc7f34db98e46 0x415e2318fe3901e)) (q (w 0x436606b90d3887e 0x1edc4378ffb0fed 0x95c423883d04ee 0x186435a86c70b42) (w 0x1bb4522838b0bf6 0x331c3f68a4b0de2 0x76c2f0858f0fdb 0x274c06b891f1242)))) (q (q (q (w 0x1c8c21f86b31b72 0x21be18d88ba8fef 0xc6c45d80d70fd9 0x247c49081db0b1e) (w 0xcc421f87f70bba 0x168c79e47ed8e46 0x241c3fbc3610bc2 0x436e48f89211b73)) (q (w 0x3cf2759ceb30d65 0xd846e189ef93de 0x1fb486d50dd858e 0x3ff2213c4270662) (w 0x1cec3ce89bb1fe2 0x3140858fa7026e 0xe2c1c488371056 0x15b45fd89e1168a))) (q (q (w 0x1bb42fd84d91492 0x6ec298843f0dd6 0x3ff419382d08fdb 0x337c3e289bb000e) (w 0x31406a810b1f4e 0x27845a2882d1056 0x163c21f856d17f6 0x109c47c42d18a62)) (q (w 0xd343238e78864f 0x17848104427961e 0x1ecc2fd88430f8b 0x29260ed82ed1b6e) (w 0x249c06b8ff18d86 0xc6c45d891f1242 0x3ff63918331087e 0x21ba143c291050d)))))) (q (q (q (q (q (w 0x2842810c91f208a 0x40c09c831506b2 0xd3c0b384fd2136 0x8f411b825903f6) (w 0x208c42b8d110c1a 0xb2486c8fd10e76 0x2e7c4218a450596 0x28d41c58ddf12fa)) (q (w 0x1ad436387ad0f66 0x29241768a4b0d46 0x10fc0ed85e10b1e 0x248445d80d70da2) (w 0x3ff4810831b123e 0xc9c39183310cb2 0x428c84c88d289fb 0x208e21f8927120e))) (q (q (w 0x40c46990332069 0x292445d830501ba 0x2cf416382030b46 0x249c483891d0d86) (w 0x3c1c2ee891f1242 0x436c391843f1046 0xc9e193833109fa 0x23e2198ca090739)) (q (w 0xd9c3884327864e 0x185c73c836d0c8a 0x1b0c50286ed0c32 0x27b457e44fd8e32) (w 0x44e08980410eca 0x36022d1c2630d1d 0x1d962f985931d9a 0xc6c2f987231725)))) (q (q (q (w 0x3fd484b90089047 0x74c2da83e5084e 0x249c3618a051b6e 0x17cc391861108b2) (w 0x6bc46c49ed85f6 0x40c77d8a9a9423 0x54c13b8657082a 0x3efc342813f028a)) (q (w 0x15dc2b981af02de 0x27b4379891d2006 0x1e1c41189d31f96 0x118c40787770f6e) (w 0x39c43b284d9087e 0x1c8c35984590c22 0xc6c82a83270be6 0x3b841ad87889047))) (q (q (w 0x7643e18f3d199a 0x118c520880f03aa 0x27b610182c7087e 0x1b0c5028c6b161d) (w 0x27dc8024b3d8c22 0x2c9c29887c1213e 0x39d459e892706c2 0x234c4f680df0196)) (q (w 0xb1c10190a317b2 0x208c7598921120e 0x1d9426c8597087e 0x1c8c22c86111ce2) (w 0xc9e47c83270be6 0x168e43f85a30b5d 0x1d9643f82630b5d 0x239a411c1fb203d))))) (q (q (q (q (w 0xd745944327864e 0x279a37ec6fd0df2 0x26ec503436f86de 0x2cf6819858c93cf) (w 0x245c4ac82c70461 0x3b245eb4b9383b6 0x2dd434f85ad0b5e 0x2f5e2f986110e46)) (q (w 0x35fa759c7b71f7d 0x434c48f4d7f8bce 0x3c1e36089269d9b 0x2f6c11e803b0ea1) (w 0x2d1440d81bd0f3a 0xaa429881db090a 0x20442434b458bca 0x3bf40218041163e))) (q (q (w 0x2c7e29882a9168a 0x3c1c48f8923123a 0x37c06583c707e6 0x3b342db843f01ae) (w 0x32de21f8cb69e0f 0x211c1028751186d 0x17ec3e285cf1ac6 0x248c154892702f2)) (q (w 0x37c49085e10b1e 0x30de0ed80d70196 0xc6c0bc905d1219 0x2514814894b0bc6) (w 0x30de06f8c37128e 0x1d444b488110479 0x2d1486583a70226 0x1fdc49182a90c5a)))) (q (q (q (w 0x14c449085e10b1e 0x35c06580df087e 0xc6c486411383b6 0x1fde4a290290fee) (w 0x204661b81138226 0x30de64d88971ad9 0x247a64dc53106c2 0x40bc83648119022)) (q (w 0x3b344088927078e 0x136428685211e0e 0x44c48f4811864e 0x14847838ecd1022) (w 0x204619384d90a1a 0x311a783c64d161d 0x33843764c4790c6 0x3f467f98b0e99c3))) (q (q (w 0x179454785671f41 0x33847e889269ffb 0x3cec2b38f9c99c3 0x10415485e5151e) (w 0x136c57e89691246 0x24742db843f0a62 0x219c52884650712 0x1eb43d987b512fa)) (q (w 0x3e7621f81db05da 0x1ddc4f88cc91fc1 0x83a7e8c897111e 0x247a107c69f0d6a) (w 0xc9c7668ce11f3a 0x6ec4654ce19022 0x25745c98a8f0636 0x1ecc5cf87ad14ae))))))) (q (q (q (q (q (q (w 0x25525c9c1db05da 0x1ba452485fb1ffa 0x219c82b8b930d86 0x2944232838b0f66) (w 0x29260ed82ed0f6a 0x29244a28ff11295 0x1044b44a49887e 0x25f47fd87f9090a)) (q (w 0x199c43688610f6e 0x14a41bb84cd0c56 0x17ec1e082771c2e 0x1bb43748839161e) (w 0x254c15485e30d86 0x10fc524894f129a 0x2c4e2f08b129493 0x3e843358f110bfd))) (q (q (w 0xdf42b3835d06c6 0x248c15485e5151e 0x1f3c3d9886709b6 0x1ed45288463146a) (w 0x2e4e21f81db05da 0x179464c8e5b20a5 0x2e4c4a389450552 0x294423184650712)) (q (w 0x1ed452b89bb10ce 0x76c17687ad0f66 0xd4a5c9c6d1087e 0x1bc437685fb0d6a) (w 0x1043db87f886a7 0x2e0c4eb880f03aa 0x14c421f8463196e 0x8c7338afa9707)))) (q (q (q (w 0x1e7452f897d047a 0x21b4431886100ae 0xfbc1f08667013e 0xaa437488390bf6) (w 0x178c31690cb1156 0x3aca57dc94f0a62 0x1be47bf8897074e 0x139c26d8afb0d6a)) (q (w 0x2c3c13b80851706 0x432c45581c106a6 0xaa429885e30c5a 0x2e4c4a78943129a) (w 0xc9c21f8ce11492 0x61a1a9c81102ce 0x1334774819f0336 0x20e41f78f070337))) (q (q (w 0x249c36186ed0dd2 0x21ac335419f817e 0xaa458f841b0c66 0x3db2435c5310bca) (w 0xdf47ef896906c2 0x1fc43e787971026 0x2474298886b08be 0x76c15485e5033e)) (q (w 0x10fc2db891f1246 0x67e06580df01ae 0x1f140cd896f188d 0x1ba441c85fb07de) (w 0x2fc49089270d86 0x248c2f282a903b6 0xc9c4088353033e 0x2ddc3a8419b923e))))) (q (q (q (q (w 0x204c4168fdf047a 0x10fc29887f10f2e 0x76c06b80cb01be 0x248c3fb85e50552) (w 0x66c48f811308be 0xc9c4088353033e 0x17ec43d82e48227 0xaa40da83848337)) (q (w 0x3f8c4a7894311b6 0x234a0cfc80f0fae 0x10fc0cf891d165a 0x44c8188113064e) (w 0x67e6e990368227 0x396c84d4353924e 0x294411e84630272 0x1ecc3da8b9f10ce))) (q (q (w 0x1b4421f8a8f05da 0x1d460ed85e50552 0xb1c503888b05d1 0x161c48386b50a52) (w 0x22ec0e6831b1c4e 0x247c0ed875113a6 0x14640b385611246 0xd4e089832706a6)) (q (w 0x26a2329c6530999 0x3abc2c3858d0862 0x6bc0d989d31146 0x76c5478cc7035a) (w 0x1584491891f11a6 0x44c193843f06a6 0x1ba45cb883886a7 0x249c45d86c3039a)))) (q (q (q (w 0x35c4e983270a32 0x1d46089856106a6 0x14a41638f69140d 0x389c2c389070d6a) (w 0x22ec0ed81cd0636 0x1fde28c80d7123e 0x1d42408cb491b2d 0x35c4e983270fee)) (q (w 0x234c089856106a6 0x44e473835301ba 0xd4e1b586a714a5 0x3f7c33586331e75) (w 0x25f45cf886715fa 0xbb42b387ad0f66 0x17940ed82a9151e 0x32dc27384db0b6e))) (q (q (w 0x1d4621f892303b6 0x210c733835d1ded 0x1eb43d9897d1af2 0x7fc3008f1f05d2) (w 0x292c3cd88110716 0xaa421f858f0c5a 0x136c27385310bca 0x1d4449081db196e)) (q (w 0x33e23a8c91f1246 0x24723fbc05f036e 0xc9c3928a170ea2 0x1ec458547518226) (w 0x21ee1af81fd17b6 0x25f43e782ff12d1 0xb9455b87ad146a 0xbfe16381db0552)))))) (q (q (q (q (q (w 0x121c3198d55102d 0x39d47b68ec1189e 0x136c29880d7087e 0x1e5c4098fde9117) (w 0x10fc22f888b0fe2 0x17940ed82ff0552 0xb243d2488b8a62 0x3db40ff86011b16)) (q (w 0xe9c3cd88110e76 0x222c4358b450c5a 0x37c21f853105fe 0xaa40ed80d70196) (w 0x1f3c1be42ff8bca 0x4302445c7f110d7 0x285c48f892305fe 0x239c08983270ea2))) (q (q (w 0x41c2cb90b68227 0x6ec3b5843f0216 0x20b4664902485ff 0x27c408581070eee) (w 0x10fc2318c17101e 0xbfe15482fe8ea3 0x290408781d91df9 0x27b459a89d72186)) (q (w 0x106c18d8907058e 0x27c44be882d0ad2 0x165c21f8463100a 0x178c0878aee9353) (w 0x25f45cf892112d2 0xb9c3d687b31fe6 0xc6c48382c72186 0x13ac37688d3161e)))) (q (q (q (w 0x22ec36189a909b2 0xbfc2cb843f124e 0x2c3c0bc49a99246 0x309c851861f11a6) (w 0x18ec18d8377120e 0x26a429489271176 0xbfe491843f05fe 0x234c31d8377206d)) (q (w 0x3974294891d124e 0x3fd448e49a9a176 0x424437449a99352 0x17a449089ed09b2) (w 0xc6c361908d120e 0x274c48e89271176 0x165c19382ff1352 0x41c85b42ff8226))) (q (q (w 0x26a621f876b0216 0x1bbc30f836b1005 0x275e1638abe9007 0x22ea17fca1705fd) (w 0x148437449ed8d96 0x40c6e745218c3a 0x40e431d8b9106b2 0x22ec46981bf0a42)) (q (w 0x37406b89ed058e 0x40ac6134a418d86 0x18ec14988d3161e 0x1b0c52085291dd2) (w 0x161a520c0dd124e 0x29040894a499fee 0xbfe4738a1705fe 0x20b466e900115f9))))) (q (q (q (q (w 0x410414c82a11026 0x139c78b8fd11352 0x41c085843f17f2 0x165c29881bb1342) (w 0x43c835886a9343 0x419c50bc11110d7 0x1b2c21f82c706c2 0x248c15489a11176)) (q (w 0x3d024d0c59711ce 0x4292520c10b00b6 0x1fe2529c2cb020e 0x29141be8ffb06c6) (w 0x203c4f887d70f6e 0x1fe64d481af1962 0x414c4f985931241 0x3f841c383d30022))) (q (q (w 0x1ed4528846308ca 0xdf424283631f7e 0x41043e78813111e 0xaa42cb86d1087e) (w 0x199c7918ce2957f 0x24841ac81030c5a 0x17742f4837d12d2 0x2afc3e7881310c6)) (q (w 0x6bc8018a532082 0xaa421f8a411352 0xa162cb8285120e 0xa1429b85350ff1) (w 0x1b4421f89230552 0x21aa142c9a10b2e 0xb1c21f88752186 0x285c3f047f986c2)))) (q (q (q (w 0x241c16383610ff2 0x248c45d82a90636 0x165c368843f050a 0xc9c08982ff1342) (w 0x18cc1d5428591ce 0x26ec79e8afd0dfe 0x1f343f7897f12fa 0xd84861837d1cea)) (q (w 0x35c43747e1858e 0x1fe43f089068ff3 0x14c421f89230552 0x14a44dc47e191ce) (w 0x241c2c3841906c2 0x7342c685e30c5a 0x400c49082a90636 0x248c48e88bb11a6))) (q (q (w 0x1f844e98df511ce 0xc9c14280d701ba 0x26a2142c2ff0226 0x36223f0c2a90376) (w 0x1e9c7d7486b9b62 0x248c3f0886e9343 0x21ac49047e18b2e 0x275c61b8103035a)) (q (w 0x1f84483836120ce 0x14c447389230552 0x1f8639286f30902 0x24721e7c3cf1881) (w 0x21aa3f0c7250fc2 0x30dc0818921037e 0x22ec483836120ce 0x1bcc24087f911a6)))))))) (q (q (q (q (q (q (q (w 0x14c406e80d70e4a 0x24743f0892311ce 0x44c17f82850e4a 0x6ec78d4113864e) (w 0x34cc1b386ec850b 0xc9e02d814285ff 0xaa40dd904d0d11 0x44c47c43678a62)) (q (w 0x1a260048ea08227 0x16323f0c3e11071 0x194a3fcc4b7039a 0xcbc1a74653a0da) (w 0x1f863f086e890d7 0x42ca1e7c3cf1c81 0xe644f949a98432 0x2ff24ebc00b1373))) (q (q (w 0x370a50bc61f2076 0x19345a34a41858e 0x2afe3178f6e94a7 0x27ee0de89fb0709) (w 0x2a3a577c1d505c9 0xcc459f4afb835e 0x2c7e325899c8663 0x2ee05d84d308ad)) (q (w 0x26ec51a839d05cd 0x134e1be87cd0f9e 0xb5c58880bb067d 0xd847ae82e6968b) (w 0xa548504b49858e 0x3b6a045c08f0116 0x12947ac4b778aa2 0x2e4638d8d049707)))) (q (q (q (w 0x229a0b0c5e102c1 0x7247ec48a78aba 0x2e5e2538f429727 0x34b2213c719084d) (w 0x1c5c86b4bf98c96 0x22e147808a986f 0x1e6a147c5e10c19 0x14825460d8bc2)) (q (w 0x16462f085908f37 0x2042623c3651a91 0x76c11848118bbe 0x17be2f7872e8463) (w 0x320a397cc311dbd 0x2c3c4014c839b8e 0x1d463a88bfa9007 0x305a658c3170225))) (q (q (w 0x30dc4914cb789b2 0x14a478e4c378696 0x241c45d8dbb035e 0xc7c61b892311a6) (w 0x1d4261bc7170d86 0x157456e4751887e 0x34cc38b83c70c96 0x331e38b834b1d8e)) (q (w 0x2eb23a8c1bb0ea1 0x10fc3a888b3036a 0x43483147518552 0x243446c88c1175b) (w 0x131462283590ea2 0x34cc37684d90a46 0x1c5c361843f08b2 0x1d447f98ae88ea3))))) (q (q (q (q (w 0x1d4638b831f198e 0x1364622900b1cf9 0x6bc78e8c170a52 0x331e361843f021a) (w 0x331c670c31f1175 0x1d44531890711a6 0x249c3618717186e 0x30de65b8e7c8ea3)) (q (w 0x44c658875111cd 0x32de81c901c8ea3 0x3ba46228293186d 0x251414281bb0a52) (w 0x43438b86c3087e 0x31144bf8798986f 0x36ac3ccc5290eda 0x3ba2142c10d050a))) (q (q (w 0x3ecc85f85290c56 0x331e101810d087e 0x364c51584e311b1 0x163c2f08cc709b2) (w 0x80c14286c3087e 0x191c84a44e38e2e 0x14a42f18ee9128e 0xa143618fb3198e)) (q (w 0x405a663c7170406 0x6bc78d8cf98a52 0x331c26c8a2b11b2 0x80c14284e31286) (w 0xa1638b86c3186e 0x6bc4cc87991e35 0x298c490820311a6 0x1c5c361810d050a)))) (q (q (q (w 0x28ac4594285920e 0x22ea271c4d909d6 0x32c449388e7050a 0x30fa142c1130ea2) (w 0x1d4680b87d50a52 0xa16089831f0509 0x2dd23ccc54f202d 0x68a61bc6111c1e)) (q (w 0xf8478141a380a2 0x21d445185290b12 0x3b1c0e186f117ea 0xd8446990030696) (w 0x434833891d0e4a 0x8041e98f3a90eb 0xc1c0fa8c170406 0xfec3b6853512fe))) (q (q (w 0x6bc6ee89991e36 0xd8421f810d10ea 0xa146588ce1120e 0x8320fac8e70226) (w 0x43240fa42858bba 0x24145b1894a90eb 0x2d8c5bc4c3f8e2e 0xd641bb81e896c7)) (q (w 0x42ec3618529188a 0x10fc5b188fd1296 0x7d419088bb187e 0x67c46941e990ea) (w 0x42ac49388f91cba 0x67e43a81f503d2 0x1bb437886c7219d 0x3f5c85d41e9961e)))))) (q (q (q (q (q (w 0x1b4447c810d20ce 0x7d40cf88752156 0x8c20cfc1f5063a 0x17120faca57173e) (w 0xf9437448759db2 0x2d8e351831491fb 0x3bf261fc40d1f55 0x4162658c6330c5a)) (q (w 0x17125d7c36b175e 0x178c11b45c59a3e 0x26ec51a83b8846f 0xdfa1dcc7cd0f9e) (w 0x6ec45943318662 0x3848334cc7836a 0xb4435a87ec9a0b 0x244476085e10b1e))) (q (q (w 0x3e9c48b88e5121e 0x3440dd80d501c2 0x136422f85a485a3 0x41342f089e1108a) (w 0x239448789110a62 0x6ec05f843f122e 0x234468288e28b4b 0x244a3f6c0d101aa)) (q (w 0xd9e48b88e506ce 0x3fb411d82fd0705 0x25fc4be8b9f0faa 0x50c3b687730eea) (w 0x3dc41df4845821a 0x2112682cec1189e 0x21168278d8d00b6 0x43483086991815)))) (q (q (q (w 0x136c4158fae9a5b 0x10fc24389e112fa 0x14bc2958d049a93 0x17944228d059a92) (w 0x3140dd80d5087e 0x413a422c2a9021a 0x121c6a4881b1a5e 0x4222697c10d087e)) (q (w 0x249a6a4c05f036e 0xb442d28d55a0ce 0x3b1c1e383f31be2 0x1164391859b17ae) (w 0xb4616f87ed0696 0xb441b3810d1aa9 0x116425c83171176 0x67c089891d0902))) (q (q (w 0xb4418f811285a3 0x34546e887c885a3 0x16965f088ba86cf 0x70463f47ed86ce) (w 0x2f446b184191142 0xf1c0dd82a90bca 0xc5c45c890f1226 0x13642fd826704e6)) (q (w 0x28ac5028d330c4a 0x1c5c361834b1d8e 0x9cc18b889e84e7 0x17941208de284e7) (w 0x8400f80150552 0x43407088c3118e 0x14a48088adc81c3 0x22ec38b81bb1aca))))) (q (q (q (q (w 0x38425c86b30bf2 0x3b1c5158d3309b2 0x116424081670696 0x9cc38b82df0d86) (w 0x12ec62740e18fda 0x1bb42fd852317a2 0x1c5c3618a051a66 0x295c31582c28483)) (q (w 0x3fcc3e6870f118a 0x9045748f2106ee 0xaa42f2873b0e7e 0x22cc46380db036a) (w 0x43408884e31186 0x1c5c36184590152 0x236c42288de8483 0x3a2c183462581a2))) (q (q (w 0x1cfc31d820106b2 0x17944f08d050a52 0x36c06481b50552 0x138c46188b3118e) (w 0x189438b86c3087e 0x1fb413980e10482 0x11642f98b2e8193 0x1d441c140db8e2e)) (q (w 0xf1c154906d06b2 0x13642908ec71226 0x6ec38b86c31456 0x67c44f83171172) (w 0x157480b40e18226 0x1b0c7638521078e 0x1c5c67c42418e2e 0x34469788de84e7)))) (q (q (q (w 0x90413988bb0376 0x32406d831701c2 0xb44089819f0902 0x3264738113063e) (w 0x1b0c5158c3d1409 0x5cc31440e18696 0x422a0b9c1bd0846 0x542120c55d06ee)) (q (w 0x2b5417c437780ce 0x2d7c72f82c50f2a 0xc7c1b3905a89c7 0x18ac3258ed086cf) (w 0x15743df8ee9109e 0x41b416283590606 0x38469983c705f2 0x416c086834b1d8e))) (q (q (w 0x250c38b80bf1182 0xd9c18f8317121a 0xb4408980c9033e 0x36e18f80da81c3) (w 0x164c2f4864b1a4d 0x178c13984e286cf 0xf1c1b389450406 0x4341a58ec70a42)) (q (w 0x2fc21f88c120b6 0xaa448687170d86 0xc7c24080db128e 0x67c08980e1062e) (w 0x32616880c911da 0x14641a58c2b19b5 0xc7c2d240db8e4a 0x3240cf80bf01b6))))))) (q (q (q (q (q (q (w 0x10ac2c440db8226 0x63c03d858881c3 0x18741e381c30a9a 0x336c37881ed03e2) (w 0x1c9428c834b1d8e 0x3240cf80bf0b4a 0x44c18f80db0226 0x32606e88dc80f7)) (q (w 0x36e47f80dd11b5 0x1f32089cfc31335 0x41e2139cf631cf6 0x1f444bf897d0ee2) (w 0x2e8445d42d18f9a 0x1c8c6f8419f833e 0x1ec190819e89c7 0x1e9a03dc07b063a))) (q (q (w 0x161a0cfc2a5053e 0x35fa312c5050a86 0x3cea314c59312d6 0xd6437f475187ea) (w 0x1764353862b062a 0x121c1cf81030bae 0x14c44be89bb15fa 0x21165748c288fdb)) (q (w 0x383244fc0d71189 0x76c6fb48ff8206 0x1ffc2b7496b906e 0x27dc67281b91e12) (w 0x1eb43da89bb0eea 0x420c27e41b985d2 0x1c6474b863f06da 0xbb43f687ac89fb)))) (q (q (q (w 0x266e28f81e90432 0x3c242b78c710ea1 0x25f44fb8a4515fa 0xbb43d687b5146a) (w 0x6ec2db899b11a6 0x1d4603d89190a62 0x1a6c34984450371 0x239c48f81db0ea2)) (q (w 0x14c40dd865911f2 0x1be46728ad28373 0x20dc44b8f0912da 0x6e449347518d26) (w 0x24720dcc72309fa 0x1ec27ec9191cde 0xbb20dcc1b90e46 0x6e24cdc1db146a))) (q (q (w 0x6e619188bb0bda 0x3d8a4d1c9a3027d 0x33d417443b98772 0x2062174c2cb020e) (w 0x293c7fd481999ca 0xba41dc873b1f76 0x17402d85310376 0x111c08389a28773)) (q (w 0x1cec7dd84d29347 0x16c02e83b903aa 0x6ec29889a30552 0x25ce4b9813e89a7) (w 0x3fbc17681e31d01 0x29167dd83309457 0xdcc3e68cb1144d 0x289e29881bb1ec6))))) (q (q (q (q (w 0x248c527c1bb17fd 0x39ba569c8f911ce 0x1c9427e4ad58e4a 0x2a3c4914b2f923a) (w 0x2f4669488389743 0x14442c68eaf1c72 0x2474258872517c3 0x1ec48c8ba1035a)) (q (w 0xf1a569cad3123e 0x16347578e390c4a 0x23e456988e68c4b 0x26820dcc8bb0372) (w 0x26ec41b8ffb1df2 0x1dbc3b68777146a 0xdcc0a2835d06c6 0x12e2269c53109a6))) (q (q (w 0x138c3088e711d56 0xaa40dd84d29343 0x40e40e98b0689a7 0x1f3c51a8cbd05da) (w 0x134c4938717070a 0x268449182a9120e 0x15840dd8d890c56 0x2cbc2f485930902)) (q (w 0x239c0dc85e900f6 0x15ba0dcc8bb11f2 0x113c51849a1979e 0x266c5c04ad381da) (w 0x25964b2813e979f 0x300c5ffc03108fd 0x20d44da4c29872e 0x1ec48c48358d86)))) (q (q (q (w 0x153404381a89857 0x6a420280a4987b 0xc640dc4c71810e 0xa2614482568373) (w 0x241a63fc5f1165d 0x100c2ed41b98372 0xa947dd4c8d991a 0x164c0f58c029963)) (q (w 0x17644cb8c0e997b 0x25b437c83590c56 0x25f429887ed0d26 0xf477e47ed9376) (w 0xdfc6588384807b 0x303e1ee839a92db 0xc52658c73b12d9 0xb9a66dc36d05ae))) (q (q (w 0x208c5004cf58592 0xe12411cf491cbe 0x31fa67cc2ed04b6 0x6e40868dab00f6) (w 0x258e0dc82c712c6 0x4344be89bb1045 0x258c47c48238a62 0x31fe17d832292c7)) (q (w 0x288a0dcc9630372 0x6e445d49638792 0x1cec3c7879a8373 0x17c4191478f9772) (w 0x16fe28f85be8f37 0x28c423f883b1365 0x33c469483b8a3e 0x34be1c883c69a0b)))))) (q (q (q (q (w 0x32c26aac21903d1 0x30c069813b00b6 0x42c09a8cb09ac7 0x2792658c0c301a6) (w 0x16c1fe4d65869a 0xff60a1848b1402 0x3a22193c10b064d 0x7543c44d79821a)) (q (w 0x14c45b8478983b6 0xe6c004809a96e3 0x18443dc847d0806 0x1ee6158905f0c2e) (w 0x1c942588df510b5 0x6e405f891d1b17 0x364e258891c9b1b 0x6026d8cd8d09c6))) (q (q (w 0x1d446b18dc78552 0xff43ba87770faa 0x26ec06180d30376 0x25f42988487088a) (w 0x1d462f2891e87fb 0xff44734dcf9246 0x2bac7ca43fd8b6e 0x1cec7dd87d11ba7)) (q (w 0x17a4513891f1962 0x42c06180d30bba 0x247a6eec2a9026e 0x3eec3e88dcf1ba6) (w 0x32c439d851f1006 0x83c10c88d3144e 0x33c1548ddd0fda 0x14c44dd80c301a6)))) (w 0x239c49181370216 0x13787fa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(18,128450877253388956818538501),(19,7674638256168252850309),(22,98967322140813),(30,3763487110841554247684),(34,125730867955240634914242567),(44,10330320810210796642311),(52,127006949040225),(61,16979255381),(65,4422080338314117699579800034803847),(69,1040455773099253903),(72,113260906021007),(76,1927609366165757972),(77,9445777917964654796934),(86,12544200348019135275027),(87,126033542186047456325828627),(89,117110270566547),(92,127006949040254),(93,117661972979867),(94,968371786755506323),(100,8486204891529061244949),(109,8412526031313100775445),(112,77379554490089513927573649),(114,25389360799403214108672004),(117,118209647976595),(137,7748766872050630666602952947908646),(138,6287759921559154487898967522721796),(140,8301953676907440742550),(142,138551150149788),(147,118209782145156),(155,37727832384581003723045615795274849213483678113813),(158,10330559503190271901704),(165,8560320698774472663204),(173,8412530502476195242009),(176,13134545706772720951337),(181,1441203012210237461),(185,508960090381336593),(186,12987070831177568526368),(188,140204713017532),(190,62870636581021727692275848),(192,216190375977730056),(197,38387896215219308503482400),(201,8228238752157111845004),(202,7674638251220450508936),(205,71632692189851552179437604),(207,224857711657009),(209,8191106557836077940871),(220,9335092931777203462164),(242,1072086299454264667202719465478),(244,9445872508950931685533),(250,8621046651157975999391358970568708),(262,92915712581717),(263,115461677083684204045934686),(265,1071983720276615337),(266,8560329705974398263431),(273,126456656355462),(275,96725502829749450922336293),(278,1531277205727518788),(280,7261835529744121302002566739337220),(283,89464680079540369936924708),(287,5111761501465225093726588064071848),(288,140204511453359),(289,990910679572062229),(295,216057927548972),(303,1387168612171005997),(313,29319919505387871015403545),(322,128104446746709),(323,9445818463007429484711),(324,105015844151468),(325,1144046262788145329),(327,7383678546518012167724833513504809),(337,277325772619590373231051546670),(352,131953274978448),(353,13208364209366676987945),(360,97019507005258390101475335),(369,227796987340456418969676578828),(372,26296092093637178211598355),(383,77380661434362018697691324),(403,10330568516987066195975),(405,155039394127890),(406,15385134030717125541914),(408,4685896367175616430100),(411,981889732597473426),(413,124258908332187),(414,170977615298580),(420,1004420928631717972),(424,1135011022027194523),(425,42207694957195132044009056860709847190),(426,1135011021691650204),(427,1720444885033271351),(435,140203236565199),(436,4648863265240792809516),(437,12819292332),(438,140200551833772),(439,17114325164),(441,4685968442362444513312),(443,65287897906426778783719557),(444,76774980719648480066453646),(448,13208364209916567396390),(462,1720444882952634419),(471,999917878962151559),(476,21103462042234680568217220088064016393),(479,224306412503116),(487,500916249433740749382464930390936947884073),(528,12987070831176427241489),(531,9408979020801432281245),(548,11363649242107861958661),(558,14564368470),(563,227806659927749071908561387532),(565,14563328084),(574,1022438075987951764),(583,257506036793998641153001570312),(586,192970331111500),(588,4649007398023202455628),(596,1139528917520195737),(607,1531276106215890964),(609,3449173),(614,1153061709319880894),(616,9371954918370892693659),(617,2576145827361679739378337463869460),(619,1148538865957093533),(625,139104396042456),(636,29017651170518961356374044),(638,140753058398292),(639,307037240588872628475169177628),(656,9445872513899338244253),(662,8892375605649039736918),(669,1837537923642941517),(670,1400667318371532822),(712,32644797613767974375989252),(716,8892344070006422151300),(717,1139543210634682525),(719,279807698323500494243930701892),(721,5192893616968946859784893688610984),(722,85772108210197),(724,128106796458149),(729,1130533264211607716),(735,9445872513898264248477),(738,11474343244840013709350),(741,68010194893611054185111712),(742,619042261483807790925434208406),(743,267426484283635801780595769380),(744,131404995559591),(759,633901773564576422045146226845),(767,34156176249234388490338350),(774,33249260523574189116170278),(786,77380587521268441148989600),(788,596758434119240263244606505128),(797,140204712902846),(809,77380661434356521609183406),(814,1253428),(816,106389641590200916993515552),(836,591805464999363113123472277637),(846,89464348038143194538647559),(863,9371648620261259255829),(864,140204712976591),(869,1253430),(881,14093884498192760496183),(890,108202919607636518030991401),(891,111225787599528250737033264),(894,945824577910272770929064509484),(897,9371909852130196578344),(906,631424986754742959875395158166),(918,113263389155483),(919,6896328780477671077391603794493444),(920,216055242866692),(921,141295700902000),(922,1396146124611698710),(923,175924612169745),(924,213858904293420),(925,222652312633348),(926,3318039),(927,224851335888900),(928,25703202848),(929,140753059356825),(930,1126024165952250003),(931,15237560078127449128986),(932,2287643989510319243286),(933,11843318661460032880688),(934,17249067104),(935,213861052039244),(936,125351909728297),(938,3318025),(941,3318029),(943,3481873),(944,216060075294796),(946,71335183677961894102442152),(947,2629943),(948,1441205211233591313),(949,216190375977730068),(952,3449113),(954,3514649),(955,3547417),(956,3219739),(959,3350811),(960,3416349),(962,3514653),(963,3547421),(964,421964591512933802090932610025685459812356),(965,9445881522749269926045),(966,126454105686070),(967,551308944065778174971501659423508327874564),(969,9445746397715199426713),(972,9445881522747860590773),(973,1049465718985621656),(974,3547433),(975,220458121805900),(976,222657145061452),(977,117656267792479),(978,222105241501740),(979,224854020571180),(981,224307217989731),(983,972895731307806868),(984,2548009),(987,3547445),(988,191585055290440186816521762283454010105412780347932820),(990,1391682107537244198),(993,3547447),(994,13134568225872583925796),(995,3187015),(996,1148517422460141725),(997,9445872508950864920789),(1003,3547457),(1004,9408979015306290381007),(1006,3219781),(1007,3252551),(1008,77380587633869427754893521),(1009,3318085),(1011,3318087),(1013,3318109),(1014,1022608598670481767612419940439),(1016,15385052987364913618985),(1017,140202833862860),(1018,11843025890646184722440),(1019,31433842382078812268691473),(1020,9445746396615687774361),(1021,1445724206037114900),(1023,4132476041012858945552),(1027,1067457028019355804),(1028,175925081907225),(1030,13134568226422339821604),(1032,34156213174254881670037540),(1034,3449175),(1036,63477776521383864667660945580599115808),(1038,103915929854108),(1039,1783494178157273166),(1040,563012082606710825),(1041,1022608598670229528097451335705),(1042,4649011904371877331020),(1043,1950113068638199830),(1044,14020912673430140526628),(1047,120960709206164),(1049,38388006882169101574660118),(1050,1153061709319733421),(1052,77380587633869427754893516),(1053,633901773527669420900828291220),(1055,1585335794821480477),(1056,3449189),(1057,3481957),(1058,9445872497403442348204),(1060,1711436586065731685),(1062,3449191),(1063,3481959),(1065,77077913344508114605703313),(1068,13208364209916567248966),(1069,633901773527669425848832401556),(1071,279253416822571030),(1074,279807698323500495343442067494),(1075,3481969),(1076,77380144848956864553394321),(1077,860291444757594268),(1079,1499160),(1080,77380144799411771899838671),(1081,42540427933789595742189732397735125202),(1082,59485062437019035182344139724971720708),(1083,9335065929974743187604),(1084,15680218908594258329636),(1085,4169419054460850004009),(1087,71335183677961894102401192),(1088,1720444882952609847),(1093,31435797858562110950604841),(1094,9445872506201682968733),(1103,8486186877130551762965),(1107,1148531716178313370),(1115,810733705034899477),(1127,810733700538114069),(1147,1017933926738911410),(1150,9445872513899808006341),(1151,1396198906136027189),(1153,8892267488468502978696),(1157,14093884496544566927454),(1188,12544348966810663755796),(1200,12618036870511105556559),(1201,7563570437072225681452),(1202,1589788262325731348),(1203,1720444885033271358),(1204,1540282755446382614),(1205,13023856208741721776148),(1206,1819630179841876000),(1207,3416421),(1208,9445881507354093748381),(1209,28412966809682178847457300),(1210,28412966809682178847457288),(1211,1387155418434150425),(1212,1387155418165714969),(1213,9408812373322977894598),(1214,3383639),(1215,3383607),(1216,2547993),(1217,18740379584583234373206036),(1218,25691961310803128658108438),(1219,3416445),(1220,4612172460519632535584),(1221,37783433377471237355864141),(1222,37783433354953239219109920),(1223,37783433323428041827393568),(1224,7564052382712138514580),(1225,972894631594008597),(1226,131401304367238),(1227,1071984270166614182),(1228,10330568524683647590420),(1229,1878056573507805204),(1230,1153061708313116883),(1231,990909030103941189),(1232,279807698175895012607363776544),(1233,3468379716618840866835),(1234,1860056471401062422),(1235,38388006882169101574660121),(1236,1040432131183337622),(1237,15101321420),(1238,103374521194786396806758420),(1239,959353042293014660),(1240,1955580069388444942356),(1241,77380587570808037050065044),(1242,1153061709319864540),(1243,12544348973408069525524),(1244,5132024103121443089840328007811204),(1245,3383679),(1246,3137917),(1247,38386863152508585411797014),(1248,1661896990164656229),(1249,309521886228302930912586989648),(1250,1387137825643929625),(1251,140204713017564),(1252,8744711522236567945300),(1253,13208364209916567396422),(1254,14563876948),(1255,14563311640),(1256,14563876960),(1257,14563409944),(1258,2892061),(1259,5132024103121443089840328007811219),(1260,2531613),(1261,3121473),(1262,13245334264205454065726),(1263,140204712886460),(1264,29319919527919614859411478),(1265,38387896273767753061204000),(1266,72846340961463739788607638),(1267,1860056473280430135),(1268,140204712984792),(1269,3449141),(1270,442392),(1271,11400551742402673942569),(1272,3416405),(1273,626467786025566774630070681732),(1274,77380144799411771631329440),(1275,3514721),(1276,436900847075852320),(1277,436900846270545937),(1278,2629941),(1279,1013428677844287638),(1280,115465033918161135642271766),(1281,2629913),(1282,1153061709319864508),(1283,1720444884831944759),(1284,3137857),(1285,4685720720192743718944),(1286,33854018585804027250196524),(1287,176475173322772),(1288,1008892084880678937),(1289,1860020734655873062),(1290,11363577185613537116185),(1291,77380587552798587014054061),(1292,213856219611140),(1293,314473646385435442613838397520),(1294,3023207),(1295,9445872508951536042172),(1296,1855536379099480096),(1297,3320765255823988736044),(1298,572025878327255072),(1300,1747442840008957956),(1301,11363649242107593523206),(1302,139105066664108),(1303,1148536666665402521),(1304,9335025395928627650708),(1305,121510330744989),(1306,3416373),(1307,9445872508950931939516),(1308,9445872508949925167261),(1309,1253416),(1310,127008962560166),(1311,4612068869479248314397),(1312,1387155418165714973),(1313,25692699239112873404039188),(1314,122106193677439773855449108),(1315,14563876950),(1316,633902377437140877206640754848),(1317,257522057164249056065618214932),(1318,29319845709414273399390228),(1319,68912941119072824981659668),(1320,3514709),(1321,9408884439714383716527),(1322,1013428677844189334),(1323,3383655),(1324,1720444883154198590),(1325,77380587521269540660576461),(1326,139103053660317),(1327,1878047778421514260),(1328,9445881507353825247385),(1329,1139548159779184797),(1330,8043753310768959438996),(1331,77077544414117043620905126),(1332,77379554463061318557016224),(1333,38388006967746290587664416),(1334,115465033918152339079282710),(1335,118207768879236),(1336,85838345315523856779345932),(1337,563009333223620640),(1338,3121509),(1339,3210012722242485747737),(1340,1860016886029533206),(1341,3121461),(1342,196271215165548),(1343,37783433305389451108917273),(1344,29319919505397767626555414),(1345,14967038078),(1346,10330415389651463372805),(1347,8302007728900404797638),(1348,169882936098908),(1349,4612235508163019046932),(1350,959350843269759108),(1351,4169419053360532946964),(1352,563017030140936221),(1353,176475173437460),(1354,1013430327178879174),(1355,563012082002665504),(1356,175929444081696),(1357,79167588868105),(1358,1153061709118447806),(1359,4612235508165166907412),(1360,4686036011753105244222),(1361,3121463),(1362,4686035991410394767380),(1363,4686035995256873697318),(1364,116553870131224),(1365,1531305793096949842),(1366,118203741798421),(1367,1396185707164614694),(1368,571987392601571360),(1369,572025878327312416),(1370,2531625),(1371,4169419053361137000486),(1372,25568870432),(1373,628941247698974383220416757902),(1374,27649359904),(1375,34156250045217882449068076),(1376,1017933926403367090),(1377,170982447726700),(1378,37783433305389451108974621),(1379,4685909874126006566941),(1380,169330361147412),(1381,83023128215684),(1382,11363577184513824161817),(1383,2810165),(1384,33854018585810625662386222),(1385,1139529467276009619),(1386,139103792013525),(1387,72845455256526777146785932),(1388,38387195238940657773371433),(1389,1724930340168548422),(1390,1153061709319880926),(1391,3137847),(1392,38387896201690914952200230),(1393,3320765255821304053764),(1394,2324537475457372700676),(1395,76171182117838041390874820),(1396,139100905971886),(1397,3449129),(1398,279252317310844960),(1399,1387137825644060713),(1400,210565000568924),(1401,4612235510914550038560),(1402,623994323909329235074650570885),(1403,14020088513050473963612),(1404,169328482099236),(1405,34155880885129485700243476),(1406,12618144956902162448454),(1407,572008833413857312),(1408,139102919516317),(1409,99517816225964),(1410,1441221703438303264),(1411,9335097462319832735908),(1412,886458763938104537795170590758),(1413,1396149973036736550),(1414,62871706505693199774892168),(1415,139100905914525),(1416,1126024165750956215),(1417,31133566480215799031472148),(1418,10330424401798990340103),(1419,8449599696438547423365),(1420,3514711),(1421,42540407589477549259031706479166587036),(1422,4685968444013389733913),(1423,9445881510652762808527),(1424,1144046262788087982),(1425,66497856833789775383339156),(1426,4686035998007800537158),(1427,1396185707164639270),(1428,38387490413869084560539692),(1429,1139534965237235890),(1430,12544222866021097578525),(1431,139103790956628),(1432,436900847075967008),(1433,8855464076159572877366),(1434,1540282755446382662),(1435,563017030878871584),(1436,563017029805129760),(1437,9445818464106941382829),(1438,633893310309008307950621294620),(1439,279252317310812180),(1440,37783433354946641343717405),(1441,70126220951332925597876358),(1442,619038331847659695132846284983),(1443,8781695141208258961583),(1444,571987392802979860),(1445,140753059373269),(1446,563017030878756896),(1447,108203546882508916916019270),(1448,9445746394417134698656),(1449,62870636653085369849487502),(1450,77380144799408473029337248),(1451,100067437764742),(1452,77379554463061318959366301),(1453,140204578291884),(1454,77379554476576516559077533),(1455,28412966863738020437475350),(1456,28412966809694825110355993),(1457,1130507972356915350),(1458,1139532216055480524),(1459,1482792),(1460,1013431976379195542),(1461,139103053717710),(1462,1711436586065731629),(1463,945901042652929931547968520241),(1464,15200689127221835259936),(1465,120411020517526),(1466,9445872513900143747260),(1467,1148538315932745878),(1468,1384500),(1469,8855473099851636269140),(1470,218254266122244),(1471,563000536660877332),(1472,1873515038850056200),(1473,1139534415213011077),(1474,27808503967428858670661652),(1475,75868175800576053846638739),(1476,1044962122310688903),(1477,37783433354950489835978820),(1478,1153061708313157822),(1479,1144052860663316653),(1480,1148557009375469775),(1481,1148550411231920273),(1482,131956697178221),(1483,1035949974516048078),(1484,154485544845344),(1485,15385147574503235821645),(1486,1148550411701641429),(1487,3481897),(1488,8854892048082759057428),(1489,77077581330138582339649705),(1490,76472675441732034132869265),(1491,125350030385157),(1492,8560320698774942154901),(1493,9408852906269715513494),(1494,227807264501402406704572997652),(1495,67102135271650004267352209),(1496,31131979875570177766735876),(1497,563000536660877337),(1498,9408852906269715611798),(1499,563003285439946777),(1500,217707194990636),(1501,767599902602380218662916603942),(1502,111225861386506744800010288),(1503,37783433354950489835978772),(1504,15200680126069894455316),(1505,4612172457770383466516),(1506,7708197100478707265419444872773700),(1507,217709342736460),(1508,103915996954781),(1509,4685909891718528237593),(1510,1878069770264944708),(1511,30527332484806378459922440),(1512,77380587588826833874436300),(1513,1499188),(1514,2531609),(1515,1139543212245549244),(1516,3800421137435417001991),(1517,10920981453922841731110),(1518,309514329408777521576945041416),(1519,131951059410985),(1520,633901773527669425848832401568),(1521,7674638254518985392264),(1522,27917680672),(1523,1482806),(1524,1080961229026295973),(1525,1475820599486753849348),(1526,208915733127260),(1527,9445746396615621009568),(1528,79172421296209),(1529,14967038156),(1530,279245718563225617),(1531,31132127499066211769253910),(1532,8818584112558756855958),(1533,29319919527918515347783700),(1534,9335097462319832473764),(1535,8117540287062857785477),(1536,2433305),(1537,8560320698775009263749),(1538,1261083213888143380),(1539,6382978816356022435886),(1540,12987070831177568067609),(1541,26297162157928486757777430),(1542,4686035998008136097847),(1543,125358352932996),(1544,1071984270167023814),(1545,208915598639155),(1546,1540278906014556182),(1547,27808430166941764950343700),(1548,77380587633865579531305157),(1549,1878069770264682516),(1550,108312969494662),(1551,1720444885033402430),(1552,9445881516150320775340),(1553,93701196901639459355156502),(1554,37783101318059662709923844),(1555,1153061707238981804),(1556,70126147164368727669645445),(1557,16980279383),(1558,4612194980717127868448),(1559,1080995317645164735),(1560,3136320334185749331972),(1561,27808430103891370167140360),(1562,77380661434356521609445582),(1563,633901773896662857967342469301),(1564,1153061709319610556),(1565,1080994217999302821),(1566,8301967182756507205777),(1567,131406002446487),(1568,37480722248671019093557292),(1569,9445872497403912134830),(1570,1153061709319749822),(1571,4685968444562810036279),(1572,1787959290313760772),(1573,250091091644622525645348741157),(1574,1144052860663341242),(1575,1837530776884428881),(1576,1130522268155822230),(1577,4686035998008270356512),(1578,10330320812410021150725),(1579,1026939476591943827),(1580,3173083187703512612868),(1581,8523395679932774531204),(1582,1720444885033402462),(1583,123622995615113317506555912),(1584,77380661380312226703474833),(1585,9445881522748665798861),(1586,8892267488468502978700),(1587,1585320401323024416),(1588,4685909893919564873760),(1589,1153061709118578863),(1590,1396163717401862163),(1591,1396149973036507155),(1592,62568921720526574835605640),(1593,12987079838376621940768),(1594,1153061709319692478),(1595,314466089898014508338383159316),(1596,1148540514956067020),(1597,1396161518378606614),(1598,77380587593332631719485585),(1599,98967322034231),(1600,140203907678424),(1601,1153060607123431581),(1602,1148550411634589793),(1603,29058531360),(1604,108202698242201285109932073),(1605,108202698242202934377373737),(1606,628946084029563747881694118054),(1607,8117540287063797440669),(1608,9335025395928627847325),(1609,12544348966810663755801),(1610,8117540287063797440645),(1611,1823973793681547270),(1612,13208440776058035019846),(1613,314470925933356879279032803369),(1614,11437229051169969717255),(1615,12987016787981905797152),(1616,6288240242294397210951375544066070),(1617,12987070831176964505632),(1618,1711437685778686053),(1619,114857251049340193007870036),(1620,130307430326404),(1621,972895730905170070),(1622,208915598639163),(1623,14429642884),(1624,792320012706772143376412368917),(1625,187470289600532),(1626,886471457437845056170932953120),(1627,9445881521099398283436),(1628,3099395315889445421062),(1629,1148557009375576286),(1630,8560329707623531487365),(1631,1468220762757849127),(1632,33853944789819434383802372),(1633,15385147564608570695757),(1634,114861087508177387602452557),(1635,85772108308513),(1636,10330559509787811454981),(1637,841829755485587614731245502468),(1638,1396172513025081391),(1639,1153061709319692471),(1640,1135029716073300092),(1641,13134568226422474448964),(1642,11437445226701466550279),(1643,841829453254155232924540715084),(1644,2515249074903823188992562502352900),(1645,9408681751339047633046),(1646,945824576877196547209141010476),(1647,126034354081518715711144013),(1648,1482776),(1649,1153060609606778989),(1650,115465402853049207104331808),(1651,175930383753248),(1652,114861087508179586827198532),(1653,1004420926618452022),(1654,51509674068472335329081600336944316420),(1655,10920940888539839766533),(1656,14020966716625668907040),(1657,89464348029139843910148101),(1658,169328750534676),(1659,10367538570177045381128),(1660,11807303344999421444116),(1661,968378385771675814),(1662,972895727079120967),(1663,999917878961037335),(1664,1720444884026376251),(1665,623989487689483388551901184148),(1666,85765463941141),(1667,9445881522748665594029),(1668,13208337187768711651407),(1669,9408979020803647176885),(1670,33853944789827131569438764),(1671,32946549363266367393218604),(1672,222105241526313),(1673,8892375605650314944687),(1674,1148557009375109293),(1675,572024229194088480),(1676,1148538315999994054),(1677,1531276106215891012),(1678,1783495277937418316),(1679,2941239),(1680,2140043011473245519876),(1681,12544240884268098854917),(1682,8781695141208057766014),(1683,1148548762434330850),(1684,139105066926284),(1685,131407076188294),(1686,257522661221316976361771155481),(1687,1031444175731146949),(1688,8412688192243149996164),(1689,140204712763580),(1690,1153061708514443436),(1691,1143983031003308064),(1692,1139528917050818717),(1693,77380661380303427724550301),(1694,563017030140674077),(1695,1824027674583752780),(1696,131407277514886),(1697,1013431426489106636),(1698,123709890928846),(1699,33853944789819433645621292),(1700,2287612460463764455441),(1701,314474553079800153585719427120),(1702,9335178533710866424028),(1703,9335065929974743072916),(1704,9445872513900143747292),(1705,5192923331761425261500518847054021),(1706,633901773564576422044139577501),(1707,1544804499364626494),(1708,77380661420841873899577478),(1709,123709488251033),(1710,1540298698834763798),(1711,689131017068421252),(1712,1080995317846433966),(1713,792320012706619014392011989001),(1714,5132046386949028955242647927365782),(1715,69521204589670402033369222),(1716,8486475169637499846790),(1717,1035946675980648595),(1718,14093884491596093440062),(1719,279807698175895011507852148768),(1720,1049447026616762533),(1721,37782510954696409709019158),(1722,3689691126247949647876),(1723,62870636653085369849487496),(1724,115465033918153988346667033),(1725,8892375604550803300525),(1726,1071984270166999137),(1727,1085497268072390820),(1728,129757876101316),(1729,127008961830981),(1730,972895731307823254),(1731,1040457421293019271),(1732,130857387728993),(1733,9335133492216296284308),(1734,626470203950934424590129823831),(1735,8265136760400524206236),(1736,9445872506202488479932),(1737,14564368480),(1738,7969961830873688367239),(1739,13134590746619634556964),(1740,29319919527921814218211350),(1741,4612122917624860639254),(1742,12617964804669589348377),(1743,1126026915805282482),(1744,169328482099220),(1745,990910679573217413),(1746,4686035995256873525273),(1747,12986944727638283100185),(1748,10330415389651731947542),(1749,1261061223655587860),(1750,12544222866020157857817),(1751,12655038445049581330454),(1752,76473081445753035990761559),(1753,1153061708514443439),(1754,1085491219885859022),(1755,5192923331761277002917761473871892),(1756,55010810729386642336292905),(1757,9445881521099398504670),(1758,140202162692249),(1759,9445881514501254799550),(1760,8191295734861366821014),(1761,1387155418031472669),(1762,1067452079008948356),(1763,4169148825836944801800),(1764,1153061708313141438),(1765,1153061708514320574),(1766,9335178530960543547549),(1767,131956697014313),(1768,140204713058479),(1770,77379554490087314904318097),(1771,2924853),(1772,972895731106570390),(1773,122060220833942),(1775,4501446951832146821140),(1776,123709488251030),(1778,11843246591219194896409),(1779,972894631594926228),(1780,9408879927867479834831),(1781,1148536116775346326),(1782,279253416822439958),(1783,15976758422209103831069),(1784,140753663484120),(1785,1720444884832075831),(1786,140752992379096),(1788,9445881507353825247377),(1789,999917878962176135),(1790,122060220833927),(1791,628946084066479763374172848263),(1792,132506722246872),(1793,132506722246871),(1794,8560329705975069728903),(1795,9335137996365948010660),(1796,972895731106242695),(1797,77379554490089514531528857),(1798,1396185707164639254),(1799,8707908163813707849909),(1800,9445746396616225063119),(1801,633901773121827542679561085076),(1802,1139543212782297220),(1803,77380661420845722727334094),(1804,1950128461331185702),(1805,1616862088905768998),(1806,986407079945396372),(1807,1130525566757953671),(1808,77380587521266241387331744),(1809,175926021431321),(1810,9445881507354093682848),(1811,5192923331761425220963724154306713),(1812,77380661308244735987212496),(1813,990910679572709523),(1814,77380144857966262831538351),(1815,138554573168781),(1816,1040457421158686884),(1817,1261023840260243476),(1818,1400686560898859058),(1819,1153060608667254995),(1820,9445872495206566863053),(1821,8302034751047790600349),(1822,11437553330685045284889),(1823,999919528296767623),(1824,13577312605488242360361),(1825,15680241429891399680048),(1826,38387453493361538668937248),(1827,990910129816969369),(1828,72845344589573134576918664),(1829,175928370511901),(1830,69521425955105635693084806),(1831,824256599484973119),(1832,999919528296767638),(1833,70126147164355531113824388),(1834,1148557009375502556),(1835,126457663250599),(1836,9335065929974743187652),(1839,15237433991081509568534),(1840,9408924944619749482641),(1841,6287802009404685512048074960191492),(1842,4686035998005652791334),(1844,633901773564598946092073427101),(1845,1837528577726980174),(1846,9408924972660920205478),(1847,140753059455189),(1848,9335137994716076212392),(1849,38388006954232195318456352),(1851,1878069770600489028),(1852,9445881522748464226476),(1853,15237433991081979469849),(1854,9445872513898734149806),(1855,63144577091463314241497409947485487110),(1856,93089243672388033121927172),(1857,15385147558008279416877),(1858,7464238729189706391120265895051312),(1859,508960090515554321),(1862,4612235510914549547037),(1863,13135149190774271000612),(1864,10330361346455935025169),(1865,8449563661043385147557),(1866,9335097462319832539309),(1868,1400689311288770615),(1869,77077802650529023699435670),(1870,14093884498193632993367),(1871,8892398122548000759940),(1872,591805464999363113123472277638),(1873,140203907670242),(1874,1139543212782469326),(1875,131957302001805),(1876,12987016787981436035104),(1878,9445881507354093748384),(1879,9445746396616225054880),(1880,7748752081750438496603893685411872),(1882,237503035449436),(1883,31435797800010367656861704),(1884,77380144799408473028952209),(1885,9445872508950931800237),(1886,1139534415213011092),(1887,13245334269153927553118),(1888,1837521980522930254),(1889,83572547723273),(1890,1080994217999040653),(1892,1153060606586691772),(1893,121510263562405),(1895,257522057164172478927826354196),(1897,1139534415615705294),(1898,139103322218702),(1899,12617996332616565071891),(1900,31133160660864922755940356),(1902,67103426624814251550908551),(1904,1396163716931960851),(1905,9482775003198496850098),(1906,9297861653862831333392),(1907,131947905556497),(1908,140204713033950),(1909,77380144799411770892746909),(1910,222105577119788),(1911,1139534415213011140),(1912,571987392802979862),(1913,67103352950413652806238343),(1914,1040455223477985427),(1915,59152937982236026147248892085931458596),(1916,1720444884026613847),(1917,8302034716959037333646),(1918,3763487110841554223108),(1919,38386900045993434027507756),(1920,25568985136),(1922,123709689569425),(1924,1585320401457225760),(1925,139104396050648),(1926,119302783664152),(1927,3136225744847934586905),(1929,30829305680793252013326340),(1930,176475173437476),(1932,14093884489946423287870),(1936,1819630175009447968),(1938,1022632168259496368033604354070),(1939,1072180899670766655730818007062),(1940,11363649242107862130708),(1941,1153060608667254963),(1942,7822122094977765023765),(1943,954848886466486293),(1944,8744747577974843482260),(1945,1783478785128718412),(1946,11437373172956055117849),(1947,117661570228361),(1948,1071984270166999175),(1949,3763541157889266212870),(1950,11437445230550093045801),(1951,14093884498193834369086),(1954,37783101318059662709833774),(1955,15237433991081509568537),(1957,116561924366485),(1958,103374594950219900188172295),(1959,67103426665348848495566983),(1960,123709488275609),(1961,77380144857966264442429585),(1962,4685909891719534927894),(1963,1013429226996031622),(1965,27203708975712865310138412),(1966,20737146928),(1967,38388006922700398239588400),(1968,31131795439656287464644612),(1969,1441205211233648665),(1970,1711436585126027349),(1971,1153061709118447799),(1973,999917878962077849),(1977,4686036006804967055413),(1978,38387896242242555199545369),(1979,279253417023799328),(1980,1531274456680013892),(1981,1616862093603905637),(1982,4686035996358532849689),(1983,314473646385412919117069566022),(1984,1387164214124494889),(1985,4612235519711112577072),(1986,4686036006804967112752),(1987,126457663250575),(1988,569519521424225365397653946518),(1989,421967249968925371922678417641454482661380),(1990,169328750534692),(1991,1396149973305188390),(1992,14093884496543895789647),(1993,1819630175210774560),(1994,10920940921525658525704),(1995,119996218021148796307800068),(1996,210015244632123),(1997,6896247072203837765527830072967172),(1999,143617668984422448746939432964),(2000,13577312604388730732585),(2001,175929444253737),(2002,123323420671532149682978848),(2003,1842020078028251140),(2004,208915598770235),(2006,14093884498193834369118),(2008,175928370511897),(2010,1787968085936906244),(2011,7261375016351812373411957227986948),(2012,1013431976379195575),(2013,222109872152620),(2014,7748766872050630666602952947974206),(2016,13208620918393929523270),(2017,13208422760010325221414),(2018,124826276857169123925016614),(2019,14647106637931078631428),(2020,14647097629632178044934),(2021,10330568516986596392967),(2022,807226369962101599172454383657),(2023,13577312602189103489072),(2025,115465033918169381509677135),(2026,123710025187532),(2029,1711436586065633325),(2030,132506252427473),(2032,841829452995864751357164568580),(2034,1873511190358032392),(2035,1387164214124421140),(2036,1049438776252465206),(2037,1261023840260227080),(2038,56830784619348350871457587738250985476),(2039,1387164214124453908),(2041,1153061709319823535),(2044,8560329705973257527431),(2045,1387137825308483604),(2047,14093884491595489198127),(2049,139103052759068),(2051,119860458823823),(2054,1085497268072390852),(2055,8560329705973257265287),(2057,15237573608719084118071),(2058,3763563682484472832006),(2060,235235811099388466403981189126),(2061,1153061708313157854),(2065,6715299436706505596949),(2067,1139541013222342862),(2068,8264952076524132671509),(2070,9445746397716005126301),(2072,85767611654165),(2076,17114587340),(2078,9445872513898734067886),(2079,1148522921024987293),(2081,1387164214124494893),(2083,111225344837137533896097839),(2084,10847144917140509089798),(2087,1842018978516606982),(2088,14093884496544566591535),(2090,83568588398613),(2092,67102135280663800793243798),(2095,8892375605650314879142),(2098,140202699505868),(2100,93997672215712058747043860),(2102,1153061709319626942),(2103,3023169),(2104,1955517018993661755412),(2105,1873531533537984534),(2106,115463853326540416083222550),(2107,1720444885033271343),(2108,6937351691901245574968838457573383),(2109,1030089729150913121982588534788),(2110,34155954870289456265691158),(2111,309514329408786528776199782420),(2112,4685909891720541560857),(2113,77380587593335931865112749),(2114,123709890871453),(2115,6937351691901245574964989965533191),(2118,140203303641304),(2119,623994323909329235074583462020),(2121,9445872500154973225117),(2126,4685864854622742945817),(2131,1135039063399170225),(2132,619039843558363570424115511442),(2133,1384472),(2134,3689754181594427990053),(2135,37782363340203724858834988),(2136,12987016787981905371153),(2137,824256600089084054),(2138,77380144799410672119685280),(2140,100061396803607),(2142,1878047777549099033),(2144,17249050720),(2145,28412966863738020437499911),(2146,127008961519655),(2147,154484940767252),(2148,1384502),(2150,1950128461331210262),(2152,633901773564580931693564100791),(2154,140200551760044),(2158,38387195184879868917915677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753000 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50c4918d6311cd 0x4dc3b687cd0376 0xd4c3588a3087fb 0x2e9412889a90d52) (w 0x32c446f88ad0382 0x15b42b784d91dce 0x20ac1fe8103026a 0x2fc24081370f9a)) (q (w 0x14c42b080cf0de6 0x36c486481b9120e 0x8642df88d2826f 0x33c4dd87ed041e) (w 0xacc346420f8a62 0x234c54d81e90c86 0x50c26c841911ce 0x14c4067856d0ade))) (q (q (w 0x43446aa8d6486a7 0xd4c26c810311a6 0x1db441581bb0ada 0x1c8c2f68323041e) (w 0x33c6d88531026e 0x8d209bd0c90372 0x4dc615420f83aa 0x36bc56f8a6c826f)) (q (w 0xd4e29883611c1a 0xff609b810d1b1a 0x39a42f782110f71 0x147c0f486430bda) (w 0x12c446c83230e46 0x2fc1fe835309c6 0x43417d81b9019e 0x362a09bcc2b026e)))) (q (q (q (w 0x3442108c4b109c6 0xff61c2837f06ba 0x1e2209bc13711f1 0x4dc49345ef858e) (w 0x1b0c7f985be8f13 0x1fb62138a388f73 0x121c244852f0079 0x200e2ae8ee8807b)) (q (w 0x1e2438b87b91a09 0x1b0c3c547898372 0x1e2449a88d50e2e 0x6e4067813700f6) (w 0x27a0dcc8f9026f 0xe6c3c4c02f0056 0x1ee622284868f17 0x38a0dcc1b91175))) (q (q (w 0x2272513ca190ec6 0x23c2518c2a90556 0x2d8a51cca3117be 0xb5c4034a6d86e2) (w 0x2d8c18a86ed0dd2 0x2e96040809e900f 0x32c61ee8407078d 0x36d264ec1111939)) (q (w 0x14442c68eaf0f96 0x358e0e387270966 0x35960ed880d1f01 0x266c3f880bf133d) (w 0x1fc412182ec933f 0x362e1cd8e588487 0x16347138e390d42 0x1c9407c814d0bd2))))) (q (q (q (q (w 0x138c1088ad50a22 0x2ad41764d8d896a 0xb6418a4ab5847a 0x374e7ae8f809b63) (w 0x32e26eec2c71f01 0x11da6f1c2ed0596 0x389e2848df7889a 0x4fc72dcbd51b41)) (q (w 0x6c406789b09cbb 0x39a6163810d1ccf 0x1db451a897d1359 0x18a24d6c13f0ede) (w 0x39d630886298bce 0x31c40d084d10351 0x113435544d1810a 0x1864132868a98e3))) (q (q (w 0x18ec6e590649d13 0x374463186c31cfa 0x200e32288029d17 0x3ca2745ce8b16d6) (w 0x211c3ce87b719de 0x17840ed85910f8a 0x26b22c8c203058e 0x1a6c57e49ad819e)) (q (w 0xb140cd8f2a99df 0x431c0a2419b862a 0x16b2755c0cf1d2f 0xb1c7334eb388e6) (w 0x34bc3628d509ccf 0x36246c0864108e6 0x1712763c4e30c22 0x171660583050d2e)))) (q (q (q (w 0x318c68a86c3196d 0x34b434d85c48d2f 0x20e41f3847e8b8b 0xb0a41cc6c3136a) (w 0xd6431583071a3e 0xb0e101863b1dd2 0x1a8434c8e8f1a99 0x25bc288899f1f02)) (q (w 0x1a8423b4c0b83b6 0x34b66eb82ec996f 0x36ca605ca351815 0x15340d54dd78aba) (w 0x43472e408f811e 0x1f2c75289b29cbb 0xf1c63189269d1f 0x368c6c54ecd8f96))) (q (q (w 0x4342e24d8b8a22 0xec42ed45c58406 0x402768c64f0436 0xcf479a4edb8162) (w 0x3b7e7f98844867b 0x3aae0d781db1d55 0xc843a186c10bf1 0x39c434f8e0e8d83)) (q (w 0x17cc3088d51143e 0x362e3508d8a943f 0x32a4707c6a11cb1 0x3fc781cd910dda) (w 0x210c0b04f0785ea 0x3c4623b87b3070e 0xb947ca8f610471 0x211c05087b71d86)))))) (q (q (q (q (q (w 0x44015802f0826 0x19fc65485830f8a 0x26cc6a784290bf6 0x12c428886b31d1e) (w 0x104e605879703b6 0x17ec33fcd2d0f89 0x3c441764c0b83b6 0x2fc6058d4d0d42)) (q (w 0x144447381db0826 0x138c49084b10266 0x3b0c11e44138962 0x10a47084c0b97be) (w 0x3c1a6a7c5111d1e 0x38e46c54e118a22 0x384a747c5110fc2 0x389a709c4b10a22))) (q (q (w 0x383a60cc6c51832 0x14446c886ed0b4e 0x409c71b8e588b4f 0x2b52707c5111a5e) (w 0x24822d3c4b10b4e 0x1f62713c9230bc6 0x23420b47d98a96 0x27be4f78ddc811b)) (q (w 0x375e6e58dd721a9 0x38de1b182990705 0x336272cc2b304ad 0x6c44cc40cd819a) (w 0x32de65b86ec99b3 0x338a788c35920d9 0x25bc4cf8d650d42 0xdfc1528eec933f)))) (q (q (q (w 0x378c3f84ce3870a 0x3e9a6b2c1db1f02 0x17462a4de380ba 0x3c5e02e8a8498ab) (w 0x3c6e31783a11395 0x26ec4be8eb10add 0x3c7621683c69d63 0x3e9c39f84470911)) (q (w 0x224440a8afc9e3f 0xe1257ecce507ea 0x9bc12b4ce58542 0x3c8e3168ef884df) (w 0x338a7a0c01f144d 0x43c7e34f438f42 0x3d666e583c69e93 0x1cfa6d4c10d1b51))) (q (q (w 0x1e427aec0d30186 0xf742d647918fce 0x3db621b8f6987c2 0x135a7b7c35d1761) (w 0x3d2466a44d7889a 0xd6c7768bb90e76 0x3dc61b0892699ab 0x3e7608583a70915)) (q (w 0x338a76bc4471dad 0x3eae0d78e33192e 0x30ec17c4fafa0f2 0x2a45134c3b8dde) (w 0x16ae2d582f89f67 0x27ba7dfc1af1331 0x23e44938fc786c2 0x3f46490891f11ce))))) (q (q (q (q (w 0x23e44938c9b1245 0x1c8c490891d11ce 0x326e36587430e2e 0x23e47668f1113dd) (w 0x1bcc490891f11ce 0x326c2fc8723096a 0x326e18d89071fa2 0x28d44cf4ecd98fe)) (q (w 0xa3a788c797133f 0x50c150876f12de 0x3c4411c428f8302 0xa3c081819b03f6) (w 0x34c39f885706e2 0x76c2c786d10186 0x234c28f81bb0bc2 0x147c0f48bcf1d56))) (q (q (w 0x19640dd8eab11a6 0x4a4038800e8337 0x214268809d0246 0x7a415983710382) (w 0x1c606788d30a3e 0xba4150873b1489 0x17476180710772 0x76c240819b00ae)) (q (w 0x249c29888bb0376 0xe9c4ba4071923a 0x1c40cdc10b00b6 0x6ec74589270a62) (w 0x267a038c91d1176 0xe1446987cf0a3e 0x6ec48f8a4f019e 0x18047b7428f8552)))) (q (q (q (w 0xdcc30680c301a6 0x248a159c4d31022 0x3b344838071051e 0x247c47389210bc2) (w 0x1c648e8c9b1176 0x14c431682a90565 0x1c5c39189271246 0x22ec0ed81bb00e2)) (q (w 0x248448e891f11ce 0x22ea038c8f91936 0x2b542fc8d630826 0x247c47387250bc2) (w 0x1c647c80711242 0x3d0a147c10d1ea9 0x36bc6ae42b38faa 0xee6298810d1eea))) (q (q (w 0x2f9a209c35d1f25 0x22ec34b89270772 0x3eaa268c91d063e 0x14a472f87cd0eda) (w 0xee41d389270586 0x241c101810d0b8a 0x22ec2688923062e 0x1c4641831f11a6)) (q (w 0x248448f85e1123a 0x2f2c5f344d191ce 0x248c18f82a91176 0x134438b8723124e) (w 0x1346038891d11ce 0x12c47088d4f10b5 0x134439284d100e2 0x208c3e68e4a80e3))))))) (q (q (q (q (q (q (w 0x234c45d890706c2 0x1d0c0dc83171906 0x247439180710bda 0x134434b892689a3) (w 0x1c8c2f687430372 0x20d476f44d180e2 0xd64294827289a7 0xf1c325906d15ba)) (q (w 0x241c26985090a36 0x249c49183170552 0x6e426888e71176 0x226a139c91d00e2) (w 0x23e2306c1b5037a 0x183448f88e71742 0x5340a7800f174a 0x2fc07480f901ea))) (q (q (w 0x20d43f088391d8a 0x12d418f84d1136a 0xf1a07cc91d0d86 0x3e4284851b0d82) (w 0x27f47c040f989a2 0x20ea0a7c1b5070a 0x53c471869781ea 0x245c4ae82c70552)) (q (w 0x252c482895311ea 0xc7c18d84b501f2 0x1a5a07cc4d104e6 0x9ce64181b9096a) (w 0x234c0a782c7120d 0x1a5e48f88f90552 0x76c0da83611eed 0x253c48088df1226)))) (q (q (q (w 0x6e418d88e70d2e 0x3e403884d104e6 0x22ec5e5890684e7 0x239c34bc9230552) (w 0x3e4139831f062e 0x239207cc91d09a2 0x30ea139c8f506c2 0x1a843548dcd07ce)) (q (w 0xd2c3578c9108fe 0x249a360c51f01fa 0x6e418b88e70d2e 0x2f9234bc71700e2) (w 0xd8444548398fe2 0x373c48f831b120e 0x248c1548717124e 0x3d428f847f070e))) (q (q (w 0xb1c365483b896a 0xaa441d88d3029e 0x247c47388f91246 0x3e448e8697063e) (w 0x36340dc40f989a2 0x1c9425882111c22 0xb92038c0f900e2 0xc0c0888f1303c6)) (q (w 0x1f0c3db8b0b18da 0x73c2c440f9858e 0x1346255908c8423 0x128a34bc6411821) (w 0x2b24231483b876e 0x23963918ec69117 0x3a32480c0d7027d 0x3d1436b49058362))))) (q (q (q (q (w 0x7f47cf499f859a 0x207c2728a2693fb 0x2dba513cb7d178e 0x1eb43db89bb1112) (w 0x1adc16382e71692 0x15346e08584948b 0xf6e1ed806c949f 0x2dbe2fe85e50ccd)) (q (w 0x17542e98055043d 0xb9c53d86da9743 0x3c2a06ec0dd09ea 0xf0c1e2843b0cfa) (w 0x19f636285050dd2 0x160a36dd06f0cd1 0x14142c381c90cfa 0x2f3e02a83148cfb))) (q (q (w 0x2f962d7826b10fd 0xf1a608cec311cd 0x15146ea4c3b8806 0x326e29f867c9923) (w 0x353e29986330dfd 0x3540a2801908d1 0x20b44f888370eee 0x135e28584d69abb)) (q (w 0x560a18015027d 0x25fc3b88c6f0e7e 0x2b8a6b1c7cd0fa2 0x540a184210076) (w 0x27dc63783070a5e 0x1f544bf8e7b0ee2 0x366c1bf87cd0fa2 0x3bb442f4421821a)))) (q (q (q (w 0x51401c8cca90bf 0x174a6c6cd23027e 0x379a6e0c5930bd2 0x646184dcd8d52) (w 0x51423484630072 0xa7c3ff4dd5827e 0x72475c429d853a 0xd8435b8f829c23)) (q (w 0x1e9c42b860e9cbf 0x215e2f485b08c1f 0x3a2e35d86b91e89 0x1cda746c2a91f09) (w 0x14a462e4eb9836e 0xcf6163833c9d8b 0x23aa5c2c4f51709 0x155c63c4ec782b6))) (q (q (w 0x3b363948df098f3 0x194a729c5f31ca5 0x18446bf4edf8e2e 0x38ee2188e3a9e23) (w 0x14e227cc3d909f1 0xaa472f4495892a 0x1b0c38c8b748a73 0x3d5631b849496eb)) (q (w 0xb1c06580df0229 0x103c20a8e9a822b 0x3dbe1db8b769d37 0x3f2274dce9b0351) (w 0x191441d4f758196 0x20ee38887130d42 0x34027bbc403076d 0x32fc2e0436586ca)))))) (q (q (q (q (q (w 0x1a4443c4cbf8b86 0x1eb40fa87b290f3 0x2b3c6ce41f5858e 0x3406289847e959f) (w 0x2c825b4c54716d1 0x17a451e85d5211a 0x3e4e1ef85869f07 0x18b435b89c10ccd)) (q (w 0x3c0a4e0c5fd0bbe 0x3a3c080858d02fe 0x161a747c51110b6 0x3e7e29f8f038a06) (w 0x3eae15581b70709 0xed2748c1b71d21 0x12947474bef97de 0x2ebe0968bae9d1f))) (q (q (w 0x29527e4c4ab0935 0x1b6252ac4ad023e 0x1c5c5a54fd189c2 0x3f661638dec9faf) (w 0x3f7e06280d50e75 0x175c2e982910ca9 0x3f8e253847a8523 0x202a7e4c5471f91)) (q (w 0x21e62318bbf10f2 0x13b426e852f1445 0x25c638f8970977f 0x3402591c2691645) (w 0x14fc6fd44b38966 0x37ee34984889a03 0x19f2638c6c918e1 0x3bb41c14ff18e36)))) (q (q (q (w 0x31b479a80e49feb 0x10fc56789789e6b 0x3fde4ed8a98959f 0x40060d78ffd8dba) (w 0x16a66f385a908f5 0x1edc414c9871051 0x3e02802c837105a 0x304e51a89871826)) (q (w 0x20a239bc1bd0e6d 0xd6c5df4829946a 0xdfc2b8856f04f6 0x178465a4bbf870a) (w 0x76c1744cb58b1e 0x384c42d50098186 0x354c359485b8962 0x11fc4d986a107ce))) (q (q (w 0x13b42b84d5388f2 0x40461d68696a017 0x173e101858f0b9d 0x2ffa39ac2030e69) (w 0x2f540a14bff806a 0x16b25eac10d15f2 0x2be280bc5f30c26 0xaa411b501d83a6)) (q (w 0xd40188fe2846f 0x94432a4fe38896 0x140c2878c3aa03f 0x34ba810c5870b16) (w 0x316c24f84c50816 0x104424d44c58896 0x104425050258ba6 0x403c5a15027881a))))) (q (q (q (q (w 0x2a1e1d68a86a01f 0x29a815c39b08ed 0x3b3a817c0a10332 0x143c85a4ecf8b1e) (w 0x40d606782eca067 0x19ac3018f330849 0x2174400863d0cce 0xfec7e687e70fbe)) (q (w 0x9fc24482030456 0x3cd476b84471dc2 0x17402d810d01ca 0x12247e78fcc8c7b) (w 0x1641564489890e 0x93c39d87a90216 0xe141bf827b0f4a 0x61c1a8818e80b3))) (q (q (w 0x20060d9838486a3 0x27fa42ec1db1d9d 0x14fc72849ff8896 0x10a439485829d9f) (w 0x215e2c988569e67 0x12ca79ac50b08f1 0x3bc23c44b381ea 0x1a6c5a040ef889e)) (q (w 0x37bc416444f8d2a 0xf5c6ba4b41906e 0x5c423480ad00b6 0x294409f8c55028a) (w 0x37be06887750f0a 0x34962c98d251b81 0xb1c0d780cf167d 0xd5c1ff86fa9f9b)))) (q (q (q (w 0x31c01f89bb144e 0x37b427b87cd003e 0x28941bf8aed167e 0x3f3435b82c71562) (w 0xa647b140c786c2 0x38dc69f87a49563 0xf041e285249f9f 0x314e2988c528a4b)) (q (w 0x350a81bc3611f09 0x26ac3c985870852 0x1ca40e384b72066 0x350e57883569357) (w 0x160c0a484030941 0x2d0a81dc5451d5e 0x1a846ad5041876a 0x2c7e38f8b1ea08b))) (q (q (w 0x176a825cf7b1931 0x111c71a501ba036 0xc8a71ac2cf1dc2 0x41bc333504d895e) (w 0x1af448550539532 0x1fa43ef87611a3a 0x1d862198c648d7b 0x4023f4ccaf18b5)) (q (w 0x21345844caf8012 0x4b4191484d8f86 0x3b476d4b09823e 0x2e0c4ff885b1d1e) (w 0x161a4ffc4ab0e4a 0x73c2c64e8f8a92 0x416e27a9000a0af 0x1a8470f8d411f91)))))))) (q (q (q (q (q (q (q (w 0x3f261d98d949a83 0x41762fe85df19a5 0x21f2830cb8d1af9 0xcea793c8891e4e) (w 0xb344fe50638176 0x1acc6b0849aa0cb 0x1bd26b0c7110d42 0x21344485067873e)) (q (w 0x32fa426c6fb112e 0x295c4dd86bd8d7a 0x41be21983c6a0d7 0x2fba4d3c531134d) (w 0x164c6e085d500aa 0x1545ab50798bd2 0x1aaa5abc5d30baa 0x2c405a849d099e))) (q (q (w 0x131405b86aa8163 0x2c423c847b0992 0x15c2058c5930896 0x38fc1db40b592ca) (w 0x4b425140b79a32 0x132608f8e50898b 0x100c4b2c99d12f5 0x6ec2104e3f880e)) (q (w 0x132625784c88843 0x4226253844b0935 0x3ef24b0c9611445 0x3ef63168a571376) (w 0x32ee32285571975 0x2e92808c5e72021 0x7045d7406580ca 0x164c2f58214974b)))) (q (q (q (w 0x2ebe1d9849e842b 0x272a332ca1d0cc9 0x26ba4e5cf7b0bbe 0x2b2c6ed49af81f6) (w 0xe445f94a1d9bfa 0x422e0958bae9597 0x143c1e350918896 0x58e0b180bca12b)) (q (w 0x385a657c00d195d 0x184c1f850978d92 0x1c6463150999a5e 0x39f41498adc98c7) (w 0x20ba84dc6c30e22 0x112c2538da3143a 0x42860e78584a13f 0x2cb23b4c3610ed1))) (q (q (w 0x72c03e4ac99592 0x33a203ec0a1014a 0x1952674c96f130e 0xfa41cc50a38526) (w 0x1f1c3fe50a5805e 0xfd415584250752 0x272c50d8d4b0086 0x18b42ef8f7b0b86)) (q (w 0xea62fe86b70b1e 0x109647983211191 0x17541238671214d 0x3eec1ec87a08f8f) (w 0x1bec36b86d90a6e 0x26ec4448ef918ba 0x1ff635b87ad0f6e 0xa224e5c5311d61))))) (q (q (q (q (w 0x502144c32f04ca 0x3f0467d432f9822 0x127425086a9073e 0x1cc1f84a1b825a) (w 0xeec27d40738726 0x115456044fb8a02 0x2d1c149831488ab 0xbdc5d445018432)) (q (w 0x16bc13882f89583 0x6ec739427183da 0x2ea6601800e968f 0x2ea65d481f1001d) (w 0x2caa601c3b31ff1 0x150c77d4b2b88a2 0x3ae44564c1182be 0xf1432a4c5d91e2))) (q (q (w 0x31c41e34cfb8d9e 0x1ec48d4c718c96 0x23aa739c9191a97 0x8ea758c8e900f6) (w 0xc5277ccec317be 0x3a77dc6ab0e16 0x34bc2d64fc19b0e 0x79c66d82569ff3)) (q (w 0x336e2f58e3114a6 0x237c49e843f147d 0x2a72718c93112b6 0x115c77d86a30612) (w 0x12c438f85e91a4e 0x14c1d9821d0b26 0x3602184c00f1f82 0x34bc6e2c8571b8a)))) (q (q (q (w 0xc2425c8319214f 0x3c7e083b3062e 0x37127e0c31b0613 0x41545214dc5862e) (w 0x42d648c843f11f2 0x22fc49f8bb7126d 0x74c85a892911f6 0x1c5c77185af058a)) (q (w 0x37d42f48d27211a 0xe1c18b84570b26 0x3f041e38dc507ce 0x23ee18d800f0766) (w 0x373423b851d195d 0x18846c04dc58d52 0x34bc6e2831506da 0xf1c10e831711f6))) (q (q (w 0xc6c00780531f82 0x37366978cda91f7 0xb5c2d781e71745 0x164c66d8efb07ce) (w 0x373422b82130bd6 0x8741d9805311f6 0x3602109c00f078e 0x1b3a1f7c3ef07d2)) (q (w 0x200247dcb2104aa 0x9ec6874801854e 0x32b41c2837f0dba 0x1e448244ba399e2) (w 0xf0c2af47918756 0xc9c5be455f8782 0x3b2c7884cdb98aa 0x3492687c611201a)))))) (q (q (q (q (q (w 0x10d41084d258bd2 0x73c429421189b2 0xdf412e86d690a7 0x32ce65984649b9b) (w 0xd841be89db17d9 0x43429e83069d97 0x5740d3453d887e 0x69e2f58cbc82bb)) (q (w 0x37c2130c26107b5 0x15247dc43db8e3a 0x32f62a08ff08bd7 0x58a264c5530991) (w 0x72461e416385b6 0x30f63928e1285b7 0x341a2d3c7250b4d 0x179c34b4d078e32))) (q (q (w 0x34062288d008d2f 0x2c7a42dc72510b5 0x155c71f4b1f8a96 0x30662848c189c27) (w 0x409271fc55d1d35 0x12b481d4e9b875a 0x25962ab8964895b 0x8c23c8c0430f21)) (q (w 0x164c7c14231858e 0x21762f0885c9e23 0x35223fbc2a70fed 0x30c1744d49854e) (w 0xf361e684fe85d3 0xcba27fc5e10b9d 0x3445c2432f8266 0x2e1651a8d648b9f)))) (q (q (q (w 0x63a14ec29d0545 0xa8e016835104d2 0x35967178f3106a1 0x3cc628385432059) (w 0x423a7c1c36d1841 0x1ec4924fb98012 0xd5612883549f83 0x3fc635c84bd0db1)) (q (w 0x403649c807b1259 0x40960dd810d13c1 0x3a816c6b715ed 0xec434b503b8242) (w 0x41262c99017078e 0x42d628984b112e1 0x2132705c5071c15 0x1c9c6c850b786c2))) (q (q (w 0xd843a08df29b23 0x3b47154741835e 0x38ae2f98e0281db 0x121c27984e12031) (w 0x118c64e83051b3a 0x1db44f8897f12fa 0xb1c086843f0ede 0x207c665501981ae)) (q (w 0x1ed43ef891f14a2 0x248450a83ab147a 0x80c114839f07f6 0xc146ce848703f6) (w 0xb1c21f897f12fa 0x40640a0805d1f96 0x35c086807b124a 0x8a48348ee08757))))) (q (q (q (q (w 0x201450a8f291fc2 0x50402e83ab0f5a 0xb1c06b90191f96 0x1ec492810d087e) (w 0x367480a84868757 0x19343e44805821a 0x9642a7871f0e26 0x3f7c1b08eed124e)) (q (w 0x3c127e5c3590282 0x1c7c54e85890d92 0x73c1b089270a9e 0xeac47c8fcb1d86) (w 0x2014469881b0eee 0x13cc27084f5123a 0x249421f84d909d2 0xd64086813300f6))) (q (q (w 0x3f7c54f4fcb9242 0x19345ad82591dda 0x1c7c3898a9d1846 0x10fc1b089270a9e) (w 0xd64086807b124a 0x24841818c9d1f96 0x2a7e08683050406 0x3144918a9713f9)) (q (w 0x249c83f83db01aa 0x12e4840835b0376 0x120422c8a9f123a 0x4cc03d8925087e) (w 0xc141018fcb1242 0x2a7e0868303193a 0x3674243852f0f21 0x35c5bc4791821a)))) (q (q (q (w 0x1e4440989f108c6 0x247427488e7087e 0x33523c8c07b124a 0x35406281bb19e2) (w 0x1f5c4f8898708c6 0x9fc21f881b1026 0xc1454f879109d2 0x1ec492810d0606)) (q (w 0x16f4106427f923a 0x10fc13f8d9d19ab 0xc1454f879111ce 0x248213fc10d0606) (w 0x2b3c1cf85bd0bae 0x1c4418e869f11f2 0x249c2a785dd0e3e 0x7ec1ac8361041a))) (q (q (w 0xc1454f88e704fe 0x367213fc10d0606 0x16ee2de85bb1aae 0x9fe13f82c716f1) (w 0x2e6c02e80d51fc9 0x288a2decf3b1dfa 0x1f5c4c38b9b1b9a 0x16f46ce881b1026)) (q (w 0x14d40fe82030402 0xd847be83070a6e 0x3c822dec10d087e 0x1f5c19389991fbe) (w 0x3540a047918eee 0x37344fe4a9f80ba 0xb3c166869505fa 0x62405f832e85fb))))))) (q (q (q (q (q (q (w 0x141c0af8775086a 0xc1c1e387c11e62 0x24841ac86450406 0x239c6dd8a9d0e1a) (w 0x1c842a781c31dd6 0x162c3588b3a82bf 0x1b241e386450852 0x34ec6138eeb02be)) (q (w 0x1c842a78db30386 0xeac47c810d124e 0x3d620afc90711ce 0x3d9c1ba8eeb0d92) (w 0x57c2a7832f8386 0x16ba0afc9270e42 0x3f9c0e9891f0be6 0x186c18b88f9206a))) (q (q (w 0x1a7c3648dcb078e 0x153c7b383751f06 0x241a1d5c72111ce 0x1ddc3db83ab1f7e) (w 0x234c2d28949101e 0x10fc493813302be 0x2d420afc07b124a 0x3a3a1d5c5491f26)) (q (w 0x1c944a4c5190386 0x70c7104d3b8956 0xf0470f8e4c9aaf 0xbf41834dbb8d42) (w 0x3c0a17ec3610606 0x384c2c54e218a86 0x161c1ef858a9c9b 0x1f0c44990749d1f)))) (q (q (q (w 0x224e1b08851109e 0x2c12781c5f71c05 0x37ca7acc1b70556 0x2d6a7dfc5d50c56) (w 0x30ec5a84fcb8c9a 0x403c5fc4b518756 0x17c0db848e9fc3 0x3ca406982309fcb)) (q (w 0x213c5cf87bb146a 0xed414850158f7e 0x2ef62f18bbca033 0x89e3e187d7044d) (w 0x40d635285e91685 0x1db43bb88371395 0xed40298abaa0eb 0x2c84206808b0526))) (q (q (w 0x2d0c1e08fb88117 0xf2149c5930522 0x2a7c6d58143018a 0xf60dd810d087e) (w 0x2aee38e863f20c1 0x3ee636485550e21 0x154c25184c5201d 0x378c0a2506188a2)) (q (w 0x18245394de3827e 0x313c8054a738542 0x3e94297852b077e 0x402e29890769f4b) (w 0x3c061ae8f011f51 0x328a3a7c74f1451 0x7fc2e14a298376 0x14c47be41ff8c62))))) (q (q (q (q (w 0x41de1668dec8b87 0x81c4fb8d631f49 0xa7c7b187490faa 0xb42103c1bb021a) (w 0x305418142d1821a 0x3df260ac97f12fa 0xe4c23f4d638a52 0x16e444b8df2a177)) (q (w 0x16ec183853d0f86 0x16e61b0810d087e 0x2d6215cc2b91cb1 0x15242c145bb8386) (w 0x396627a8eca96b3 0x346236ad0af0da9 0x34661e283db076e 0x34c26acc6ad1ab1))) (q (q (w 0x337285fc44b143a 0x26ec71b8fdb1fa6 0x20ac3eb898712fa 0x337635b8837105a) (w 0x2bf62988afd0add 0x2ae61508ab91fb5 0x3f6e71b8a092015 0x1f343ea89f71395)) (q (w 0x402e2f98c809397 0x3cde79b8b891685 0x392a7bcc4e91ef1 0x29d466950c786c2) (w 0x21a630a886894eb 0x369a03ac07515ad 0x2d6c5884ad789e2 0x3c41bb4cd384ae)))) (q (q (q (w 0x13c45d1857086ef 0x13845684da7836a 0x432e1268cad09e6 0x3e1a84bc3c5212d) (w 0x1adc5624f87881e 0x433e2a589f4958b 0x1d3a676c10519d9 0x179c6bd50d18042)) (q (w 0x12947cf45e78b26 0x434e36487109f3f 0x2be252dc72714b5 0x4212113c7b7044e) (w 0x41dc0ac50d58856 0xefc24a877f021a 0xd5c2608a2509ee 0x1f344bf89bb18de))) (q (q (w 0x3a3bfc36106fe 0x2d3c48550d7975e 0x21dc5c18a8c9217 0x143c85d48778896) (w 0x2d3e1679064951b 0x118a832c551212d 0x1adc55050bb89d2 0x436606b8b129543)) (q (w 0x405616390151e79 0x349233ac6750ec9 0x1a4c0c547658c7e 0x3302692c53113c2) (w 0x15447284cc187aa 0x31ee3e18c7aa1b7 0x3e0a633cc671b19 0x233c79650df8a8e)))))) (q (q (q (q (q (w 0x13c446a48cf91f2 0x35c4974f2d89d2 0xb7c4679070a1c3 0x16bc1c88626a0e3) (w 0x438e2f4859310ae 0x29ee36b8a7b05d9 0x1f52872c1f321c5 0x35d26f7ca991bde)) (q (w 0xc9c6648ea9018a 0x1dc44fb89b708c2 0x1f3c3e887d513e2 0x2eba4dbc4e9087e) (w 0x21fa873c3b3201e 0x287a874c65504a2 0x2d5c3464d0f9a1e 0x166601a8598a1d7))) (q (q (w 0x21fa876c58121d5 0x189c1cc85af03e2 0x86c1da83c115ce 0x2e842ea85d304a2) (w 0x1b6c1c246278b26 0x205467782e48db7 0x3a7444b88910f6e 0x43be4728d0e99df)) (q (w 0x11d42368b870e89 0xf740918399078e 0x16bc3478035183a 0xc5c18c86750c82) (w 0x48e2f485931afa 0x12e222ac455078d 0x3c1cb83c711ee 0x1854309825708aa)))) (q (q (q (w 0x190468985610246 0x4cc2f485931afa 0x63467788d68247 0x18a45f281d3124e) (w 0x2cdc69e85fb0b5e 0x34bc6cf86b509aa 0xd6423a847308da 0x14c18a84b9073e)) (q (w 0x48c10e8c031b0e 0x1904751862b0ac2 0x17a42c98d7d0632 0xc5c47c81bb0266) (w 0x3a7449441238d5e 0x1aac43e844d1376 0x1adc47b86cd0dae 0x185449383c704ae))) (q (q (w 0x48c6c090170bf6 0x19046898ea30c56 0x2edc2f485931afa 0x235a091c31711f2) (w 0x33bc562809d0382 0x10e46018b89009e 0x30740e9892707ba 0x16b42d7868f17ca)) (q (w 0x95c51e8615073e 0xb1416c82d70616 0x18ac2b086af0246 0x19d43208d131d46) (w 0x17a42c98d7d0632 0xa8a04ec31711f2 0x7042d685af08ea 0x1b6444c85fb09b2))))) (q (q (q (q (w 0x261c45987370dae 0x225c4478a910fae 0x232c35b8e9d0a62 0x3c3448c84b5116a) (w 0x232c5788e9c8247 0x17a46be862b0636 0xa8e27485931d46 0x291c492809d1175)) (q (w 0xc6404e81230546 0x3a8c2f48d7d0c56 0x27618b89250b26 0x3a7445f8ec50fd1) (w 0xbb2091c829111e 0x300c05f88bf0ffa 0x2cc2268c1d08f2 0x13c445e88b31ff2))) (q (q (w 0x232c09184d909d2 0xd40e9831711f2 0x3432059c5930b5e 0x27dc36b856f07ea) (w 0x225426e84ed130e 0x14c46778c53111e 0x1b3a091c6b71d3a 0x114c6cf849d099e)) (q (w 0x300c0938c1d05b2 0x6ec49381231236 0xd412982590166 0x16b42d7887f03a6) (w 0xc6418d8df50ce2 0x3a8c3208925013a 0xc5c47c85970cb2 0x17a42c98d7d0c56)))) (q (q (q (w 0x2ce1cb8918813b 0x2bd41cb83eb1b01 0x48e2f485931852 0x23e45db809d1232) (w 0x2edc48c42a3862e 0x10e618b88f907eb 0x135c0d58caf1c39 0x361c02780530426)) (q (w 0xa8c21c8745001e 0x1c1c38283170636 0x17a42c98d7d0e02 0x2746fa872b06ce) (w 0x48c00742a38ac2 0x249221cc5930e8a 0xa8e18d88bb0546 0xa8c22ac459139d))) (q (q (w 0x11cc18d84b888e7 0x429a239c2a30ac2 0x1d1467d86c906ce 0x439412982510b26) (w 0x1abc8694475862e 0xc24267c3750aaa 0x3c6c383b11642 0x12e4872825108ea)) (q (w 0xc5c18c84730266 0x17a42c98d7d0ac2 0x15b2184c2a3013a 0x1a42514473a00a) (w 0xf0432a8efb0e12 0x114c28086ab211e 0x300c093800f05b2 0x164c6be8309094e))))))))) (q (q (q (q (q (q (q (q (w 0xc26151809d0bd2 0x123423ac6af0e21 0x294c6698b5b06da 0x24c2246c5e90b26) (w 0x24d226ac95b176e 0x6ec5db8b4d0d6e 0x22ec26a8a31124a 0x195414582950142)) (q (w 0x35f425784a7091a 0xf047b683ef0546 0x2742c985e90ac2 0xa46c086210bf6) (w 0xc241ca885703d6 0x3c5226ac31711f2 0x24945a683850d2a 0x17ec51888bb0376))) (q (q (w 0x23e442b81eb03a6 0x334c22b84b5062e 0xe546c086210522 0xf041da85d70432) (w 0x2742c985e90012 0xc2400584d50786 0x1fd439b45018546 0x23c44568ec317be)) (q (w 0x215c0f581d30a02 0x334c22b84b503f6 0xe546c086210522 0xf041da85d70432) (w 0x2742c985e90012 0xc2400584d50786 0x66423a45018546 0x2fa428080a70142)))) (q (q (q (w 0xa4410c8b5b06da 0xa426a83b50bae 0x360442b862103d6 0xf041f783951eda) (w 0x2742b085e90b26 0x29e18480090546 0x10541e384cf0ca9 0x6662f485931afa)) (q (w 0x2821f7c407086d 0x164c6be83ef0332 0x2ca0ccc5610bd2 0x2b9c45d8925176e) (w 0x2742f48593014e 0x2ce18b88f90612 0x130c230843f1235 0x246427486dd1106))) (q (q (w 0x17ec05984af124a 0x2bd41c38c1d0b5e 0x17a42c980a715ce 0x2400582a3013a) (w 0x294c669409d8612 0x6b482c8cc6814f 0x6645188bf10db6 0xb40148be90167)) (q (w 0x360442b85fb0c3e 0xc5c4dc8d7d0c56 0x164c2f4809d0632 0x17ec15f80b28333) (w 0xac01785af17fa 0x26e42298199183a 0xf0481384110946 0x175c14882190626))))) (q (q (q (q (w 0xc6404e8d7d0c56 0x17a42c98c03062e 0x2c042658806805f 0x2dcc35784910356) (w 0x18741e38b2b061a 0x428c128829510fe 0xbc1d685d11642 0x2742f485931afa)) (q (w 0x5e2017c3170632 0x12345fe861f04d2 0x164c48d802f13d2 0xc5c04e81b90bd2) (w 0x2ce1899026805f 0xc6c483802f1245 0x30a4007402f920e 0x21fc36f86e70e8a))) (q (q (w 0x112c74d865504a2 0xc642538b4b1806 0x5e62c985e9062e 0x2740ccc1b91235) (w 0x3f5c0bc4269862e 0x35f4017831b04d2 0x241c04e85e90b26 0x1c8c18c90ee805f)) (q (w 0xbe483809d005e 0xc5c18c8e7517ad 0xb642298d9e813b 0x17a42c98c03183a) (w 0x9a6189849e82f3 0x7cc1e080092031 0x360442b8ae704da 0x247214ac5e90b26)))) (q (q (q (w 0x1adc53d42a38956 0x246449380d70613 0x22ec47c8925061b 0x74c13681f31fc6) (w 0xc6c6c085fb10ae 0x12ac64d4437862e 0xf1c48e84758e4a 0x12461d68d810c3a)) (q (w 0x2e435484970629 0x1bcc5298cd306da 0x17a42c98491086e 0x2e66c0885704da) (w 0x37d438283130941 0x17a42e985d7091a 0xa8c05944378b26 0x175c2e984370522))) (q (q (w 0x360442b826d0172 0x1caa059c5e90b26 0xf1a05ccb2b1d9e 0x43043674437872a) (w 0xf9c355887f04a6 0x10dc007839908a6 0x37d418580b91a5e 0x4b405983171806)) (q (w 0x174c1d68d270baa 0x2e615185930bd2 0x94462887011641 0x164c2d7887f02f2) (w 0x5e66fa83170bd2 0x5e41f38b73078d 0x4b405c82a3204e 0x2ce483802f0166)))))) (q (q (q (q (q (w 0x10e435580bb0355 0xc2c1878411082a 0x3c4432a8cfb1b0e 0x2e612882531642) (w 0x17a42c98725047e 0x1caa05dcdf5062e 0x2ea0bcc9370372 0x2e443f40bb87ce)) (q (w 0x164c0bc87250176 0xc5c2f4831b1bea 0x17ec34a86d68173 0x1edc44385af05ce) (w 0x32cc4078a5103a6 0x2ee06b843f08ca 0x2e66fa874d0171 0x2e41898c3f1479))) (q (q (w 0x115c05382948173 0x164c57381230786 0x9b40f9800b0bd2 0x29e42b83171b02) (w 0x5e60dc8725126d 0x10e422b800b211d 0x8fc12986cf0d56 0xc2c1da83c1078a)) (q (w 0x17542e98d27043a 0x37d40bc80a70172 0xc5c2f485930636 0x1b3c18586aa814f) (w 0x8fc005825308ae 0xa541e083c50732 0x174c18b84b11eae 0x164c2f485d5043a)))) (q (q (q (w 0x5e65c78d9e8173 0xf041e2846d047e 0x17a42c9809b052a 0x2e4395830b0972) (w 0x8742e98317014e 0x26e2c985e90baa 0x367a05cc40d1ead 0x2c67d84570616)) (q (w 0xf1411f908f04a6 0x175c14882190782 0x12c418b85e90b26 0x21fc1f3823e843b) (w 0xa5410e8b2104a2 0x87618b85e90b26 0x21fc11f83e70529 0x17a42c98b2104a2))) (q (q (w 0x24ac23686aa852b 0xe1c12980bb19f6 0xc2c1e08ae7047e 0xa542eb82910432) (w 0x164c04d821d1182 0x23e449280a70bd2 0xf0c109409b862e 0x2e40068009211e)) (q (w 0x17a42c98d2706ce 0x150486940b98962 0x23e405d89188427 0x18842d6838713a6) (w 0x1c7c258871116b6 0xc3c10983c70a9e 0x247438f80b90bae 0x164c04d836714a6))))) (q (q (q (q (w 0x249405980a70bd2 0x246c4838317005e 0x2cc05389d10166 0x24da04dc907005e) (w 0x662053c91900f6 0xc5c059809b0636 0x3acc04e409b920e 0x1c8c30884e3143e)) (q (w 0x40a204ec5e90b26 0x22243db82ed0636 0x252c49586b70dae 0x103c34b40b391f2) (w 0x2e6283815d078e 0x149c05dc6cd1689 0x15e42b980b9023a 0xc2205cc3170b26))) (q (q (w 0x57647c88e3116e 0x37210cc1c306a1 0x246447c815d089e 0x86408e8b450d6a) (w 0x12dc255836b0172 0xb401882570166 0x405c2fd861503a6 0xc5c6c088571ca6)) (q (w 0x164c2f48d131d46 0x2ce6c9809d124a 0x2e62d785990b45 0x15dc2c0867320f1) (w 0x2ea0aec7290956 0x10442eb83c7061e 0x162483c8bef023a 0xc5c2f4859306a2)))) (q (q (q (w 0x70c08e40bb8012 0x1a3414b8b4c8433 0x1ad436684370c82 0x3d5c51e421d8bd2) (w 0xcfc22b830f078a 0x6b410c821d1b3e 0x17ec852809d0176 0x2400582d71e96)) (q (w 0x418c0ae86130732 0x1ca405c861504ae 0x12ac2f48d13062e 0x131c6cf40bb8b26) (w 0xccc0c2415d8d9a 0x57422b85271622 0x2c83180bb0af2 0x95c7a5839905ae))) (q (q (w 0x429405c86150c26 0x344c18b84ab0e52 0x247404e85930bd2 0x2744928d930166) (w 0x276766891c8017 0xbc483809b0016 0x25b2005c9070632 0x3b5c66d402f9a7e)) (q (w 0x192c1d689648137 0x1284352900e8167 0x2e61d68545150e 0x2ee35c852b1319) (w 0x239a0c2c2df0645 0x432447342199042 0x2c10c891e843b 0x8664838bd32192))))))) (q (q (q (q (q (q (w 0x2e5448c905b11a5 0xa56410891e847f 0x163216bc82111b5 0x1e5c60581cf1e0a) (w 0x246c4cd84ab08ea 0x1c942b0900311a6 0x35c48c430983b6 0x6e447c83090617)) (q (w 0x2522184cdcf0636 0xc2446d89390956 0x239c18d81b90e4a 0xc6c864800b1176) (w 0xc2610c8925120e 0xc3e46a807b11ad 0xc2648383170611 0x233c4738afb123d))) (q (q (w 0xf1a199c8f902ce 0x6cc44c83ab1922 0x246445b8a8f035a 0x59c19988b51186) (w 0x246c23a84ab11f2 0x2c18483170372 0x1c94483831b2192 0x27fa0d9c219124a)) (q (w 0x1c448d83170636 0x2c10c89250366 0x90a0d9d0c9120e 0x304a0dcc1db146a) (w 0x248a10cc1b909b2 0x49c86b41b38366 0x90e28f8ad31b46 0x664184c2951249)))) (q (q (q (w 0xc5c18d892311f2 0x4324473800b120e 0xcfe39f8fa48667 0x128a1a8c51f105d) (w 0x6ec547436b8ab2 0xc5c54788f88757 0x27b40dd8923120e 0x239c21cc00b123e)) (q (w 0xc5c47c830b2192 0x10e2185c9ed120e 0x241c18b88f91a0a 0x129c121443993da) (w 0x36c400742438896 0x2dac1988da306b2 0x37645d7852900d2 0x33c5848ddb093e))) (q (q (w 0x432421c88cd11ea 0x112c253831711f2 0xccc18582430376 0x26d2121c90713da) (w 0x2dac6d184771952 0x112c12187171bd2 0xccc005830b094e 0x90c18488e68487)) (q (w 0x241c491831711f2 0x23e2121c00b2192 0xd746e9430982b6 0x30b4492430b8592) (w 0x234c27890008667 0x247c45d85fd0873 0x90c0d9891c889f 0x90e0678afa8367))))) (q (q (q (q (w 0x11b606b8a0f1d71 0x1236751863f1719 0x247a248c15f0365 0x18ac7a944c78016) (w 0x17ec30487fd1146 0x76c18682ed08da 0x246c24886f3098e 0x66406b892511ce)) (q (w 0x23e4737831b1232 0x17b448e8729062e 0x247470183190366 0xc6c45d81b30bda) (w 0x337457e430d920e 0xc34034826888db 0x124c4d44269920e 0x344c32186a70bb2))) (q (q (w 0xdaa248cd5503d2 0x14b46be83130d4a 0x241c2408641075a 0xc4e18681b30bda) (w 0x2fec2b6869b12d5 0x1bac2e6908286d7 0x131403489e50c32 0x17b434f86a70d4a)) (q (w 0x241c096830d0366 0x1dd45288c668927 0xbb446987b51682 0x228a263c0d7161e) (w 0xd641ef8bf518fa 0x1bac3628b63078e 0x76c4f28619098e 0x4b406b81bb09b2)))) (q (q (q (w 0xf1c30b8db6898f 0x131483086a1087a 0x124c68984c700d2 0x35c26c836b0a52) (w 0x239c0ed88bb0376 0x37c42538919123e 0xc5c47c831b2192 0x2c0d985ed120e)) (q (w 0x2b2034c313061a 0x1743da8c5914a2 0x13ac7f390710072 0x246406b88d31d56) (w 0x1a424881db0376 0x249445d88e7123e 0xc340058481094e 0x43242f6831711f2))) (q (q (w 0x241c0d9831b1be2 0xc4e0cc892480d3 0xc4a1b5c3751575 0x241c18d831700d2) (w 0x246c25383f480d3 0x23e40348df1061a 0x22ec0d98907062e 0xdaa1fac9070636)) (q (w 0x241c18681b30bda 0x121c0208efc86d7 0x249c2988b251fa6 0x37c409888f06d6) (w 0x10fc5bf88290196 0x230c0ed89cf09d2 0xc3400585b7116a 0x37c4864831711f2)))))) (q (q (q (q (q (w 0x1a448381b30636 0x223c40c404187ea 0xe8c39d4491905a 0xbb43d28a2301a6) (w 0x13742488a351f1a 0x2bcc55c8fdb131e 0x14c435b81bb2012 0x11b21d1c8f903b6)) (q (w 0x3e347c08a0d0d36 0x2ae44c78491146a 0x3f6c0ed83a319de 0x1adc0dd8af309ba) (w 0x247c1d1c53111f2 0x10432c800b0b6e 0x241c18b806907ea 0x249c10e81b3061a))) (q (q (w 0x28cc6d1404186d6 0x19041d685d880d3 0x239c5db830886d7 0x2c36590c91176) (w 0x19e403943f5861a 0x265c45184d9001e 0xc5475c8bed05b2 0x1edc1ac87cf1112)) (q (w 0x2fc1768331146a 0xf1c53285290c36 0x4b44f28b731bb6 0x23e4473852d03b6) (w 0xc5c18c82691f92 0x24640dd844b094e 0x2c45d891f1236 0x241c18681b30bda)))) (q (q (q (w 0x241c18d83f50082 0x104391892480e7 0x1ce03982698366 0x27b486483a311cd) (w 0x2c2db82df123e 0x1cc0d9830d0cb2 0x2f9c47c400b84d2 0x28244b3400b8016)) (q (w 0x2c49340739f62 0x2e0d980410e3a 0x2012020cbb71249 0x25fc4be8775210e) (w 0x1eb43da84f309c2 0x43406b89791766 0x6ce03d8925087e 0x16bc83189911d25))) (q (q (w 0x19c412b8bc90b5a 0x9a62c98d7b0c86 0x423a16cc2a916dd 0x1aca186c3991ca6) (w 0x146482b43178e4a 0x5441bb8d5e8663 0xfd629587b88747 0x11b62818a8714c9)) (q (w 0x12461d685592111 0x17f44b789871789 0x13167768dec8927 0x131e22584a708ed) (w 0x34c2265ca6f21ad 0x3e9402c44cf80d2 0xb941c2825b0f4e 0x28d43ba89f70f9a))))) (q (q (q (q (w 0x6ec3dd87c112fe 0x1b6202cc0d30186 0x37ec3d386d71cd6 0x96c297898712fa) (w 0x6044ba876f0eda 0xec021814317aa 0xd6c02c83051e26 0x6ec0868a7706be)) (q (w 0x249406980c3058e 0xb7c09b85b7044a 0x63201dc00b0266 0x147403c818f0322) (w 0xec72d8daa8087 0x81a01dc00b021a 0x6ec7d287a706be 0x261c3ea8cf080b3))) (q (q (w 0x41da03cc76f0eea 0x31b45f5418186b6 0x50c7a680150842 0x25f441b87c30eee) (w 0x6ec0c080591056 0x1e3c776418d821a 0x547a6818d06be 0x1f0c3bb897d0286)) (q (w 0x60402c88371056 0x2de200ac10d0376 0xaac4fd403b8076 0xdf413c80f8831b) (w 0x2b4c07d800e81f3 0x156c3f4419186a2 0x7ec4dd8fbe840f 0x1adc5f68aa710fa)))) (q (q (q (w 0x44400f873a8557 0xb9417390431dda 0x1edc58583051dc2 0xaaa088c2c70f86) (w 0xd84522442189b2 0xfe01f811489ab 0x21f43e1897d1fd9 0x2b7c70641159112)) (q (w 0x127c29481030dfe 0x249a280c3610936 0xfc706452d92e2 0x39945f688890f86) (w 0xfc180457386c2 0x18ea01fc2c70606 0xcd62a88b2b066a 0xbec875857720f1))) (q (q (w 0x37d42f485930016 0x37d478383228aef 0xbec392851110b6 0x15e62588ecd0016) (w 0x261c5e68d830db9 0xc0c5a783068b03 0x168e7b8800a8b33 0x173625b8f930f25)) (q (w 0xf1a2e8c64b1b7d 0x17442a781c70b9a 0x84e1ac871f0426 0x18a67a78edd1479) (w 0x6a400483771329 0x2472339c11f040e 0x84e45d85a30426 0x92414c8dd30c15)))))))) (q (q (q (q (q (q (w 0xffc3d08ad110aa 0xd5c37d84bd07b2 0x222444b8bed0dae 0x1f842c14249844e) (w 0xeb435083c70a2a 0x237a1ecc4a1093a 0x24c428c8a351b86 0x383443b85870f76)) (q (w 0xf6408181210292 0x2f7c1bd4149858e 0x2f7a1bdc1ad03a2 0x14542c68dd30862) (w 0x168e7578bd0897b 0x1ec49e85450291 0x141428883c71262 0x253c16384bd0b46))) (q (q (w 0x5240d68aec8293 0xb1c478894f03b6 0x12f61638dd28293 0x168e4968dc311b5) (w 0x12f44748dc31199 0xe0c3e78a350b46 0x7340a68a3110b6 0x74616381ad03a2)) (q (w 0x225a25eca3106f9 0x1f8435a8a07044e 0x182e2c3858d0a52 0x14646e980db1691) (w 0x36e15482c70c16 0xaa406d8dd31259 0x5240e88be111ce 0x37d4271831f124e)))) (q (q (q (w 0x12dc392865d058e 0x153c84d40db8016 0x32f43ec87251da6 0x3ab206dc0db096e) (w 0x377451a87cf06f6 0x2c38f83db129e 0x1adc1244149896e 0x13043a341d1858e)) (q (w 0x9261ff8a0d15a2 0x130632584032035 0x382c2818ecf1c61 0x1e4c2e684c1078e) (w 0xc0c0fd81030a9e 0x25fc3e7837b1616 0x253c6ee87ad146a 0xf6c38f82c70292))) (q (q (w 0x36c49281d1124e 0x16dc00582132156 0x37d445d891d096e 0x16dc0e889270e3e) (w 0x36c49284b70016 0x42ac45d8213123a 0x52476688f08293 0x42ac45d891d096e)) (q (w 0xdee81d8c5a8293 0x52645d81490cb9 0x2c9c31982011cfd 0x25fc51a83571be6) (w 0x1f3c44488970152 0x3e8c1138ef10f9a 0x291416386b70552 0xc0c05489fc8c17))))) (q (q (q (q (w 0x19d616386bb1616 0x404c0b4845b01c5 0x28643d5832d0ec6 0x804054873f13fa) (w 0x76433a8b0b0606 0x28d457782e705ca 0x19d436c897f058e 0x2bbc17282e703b2)) (q (w 0x1f3c4bf8a35130e 0x239c7d188210f9a 0x52418f88f9058e 0x2c2db80db124a) (w 0x22ec48e90ab0426 0x216c0a68be081b7 0x3a426540e3896e 0x526225882f1b46))) (q (q (w 0x316a0b4c25305b9 0x32aa109c37b0236 0x113479a437b823e 0x132e1208bc888b7) (w 0x1aa4693864b099d 0x2cec1b744cf8d4e 0x1960e280648ceb 0x31c2346c36103a1)) (q (w 0x19c439590e502d2 0x16bc1cc831f0e86 0x42ac00582fb10ae 0x36242f485930ac2) (w 0x1b8a0b4c00d01b6 0xb9449387ad1376 0x23e41868c71058e 0xbec12981ed05ba)))) (q (q (q (w 0x164c36890ab0016 0x3406d8d890bd2 0xc7c0f9430d83a6 0x42ac0b4830d0d2f) (w 0x2c0c771430d8da2 0x42ac34b46cd8c9a 0x1c2c38486288d2f 0x3fe422b8d9f0d9e)) (q (w 0x94c31081ed05ba 0x164c00582fb0d2e 0x3406d8d890bd2 0x215a314c3c30782) (w 0xc34314814b8296 0x42ac00582fb1d42 0x17a42c988bb0da2 0x362434480db1b12))) (q (q (w 0x2c17d85930bd2 0x349a186c0db2156 0x18a600582fb1d42 0x2b92186c30d123d) (w 0xb1c3e18227193a 0x1c062aa8c848d2f 0x1f3c2d78a352039 0x2fc433483850bf6)) (q (w 0xc3448d46699462 0xd8455d8926861b 0x17b406d800b06b2 0x1c2e41089228e13) (w 0x20843a1d0ab11cd 0x22ec18f88f9061a 0x24623a3c9230e8b 0x2cd4474474d89d2)))))) (q (q (q (q (q (w 0x32141cf84b50a52 0x7ec4938e6d07b6 0x25f44dd8b0b0dc6 0xdfc0ed87cd12fe) (w 0x338447c82c715da 0x42ac3a385ed0e12 0x246c18688bb01b6 0x41bc63047638016)) (q (w 0x6f445287010aba 0x36c642871d0bda 0x89c41b47018c7e 0x19d22b4c56911ce) (w 0x1c0427485690832 0x321455d863f0a52 0x2c06d90ab0e3a 0x12d438485ed0ec6))) (q (q (w 0x13a447445699176 0x15a449381d1181a 0x42ac00585b7096a 0x1d1448d88bb01b6) (w 0x1f5c07c45698e12 0x1b8c73281d1112e 0x249c2b483da81f3 0x36c00585b701f2)) (q (w 0x1c243a2891b061a 0x3e63a388bb0cba 0x182c186c5fd11dd 0x1cac1b08aa11bea) (w 0x84c1038529124e 0x2c85580db0ac2 0x15a607c84af0da2 0xcc018885705ad)))) (q (q (q (w 0x19c1bb8151119a 0x36c0da81ad2156 0x215a019c0f9095e 0x22ac0a8802b0052) (w 0x2274306882101e2 0x12bc08f85690066 0x6f40d680f92156 0x338447c88bb01b6)) (q (w 0xc7c0e888f88067 0xddc103892706c2 0x237c45684af023e 0x6f401988c711e2) (w 0x2c2db81ad036a 0xce07c80db2156 0x1f3c2fe8a350b45 0x28c45f883850db6))) (q (q (w 0x233216bc1c5037e 0x1e143e7816f1532 0x2fc1738099146a 0x3cb40a9806702a2) (w 0x6a433981a5132a 0x349c315870705ae 0x47c06d90ab0d5a 0x36f4004800b058e)) (q (w 0x12bc51786a50ab6 0x3564359406781f2 0x1a8400488f900ce 0x12bc2ad84a1145e) (w 0x19a2033c0f9023e 0x5443d981c510ce 0x74c018802905ca 0x362421b862b10ae))))) (q (q (q (q (w 0x12841d680670bd2 0x42ac517855b0d4a 0x47c26484af01b6 0x23e400582c701f2) (w 0x182c1868b368053 0x1cac1b086b71bea 0x248c2b48029124e 0x42ac2b0831f11f2)) (q (w 0x12bc06d86d10016 0xa645d803301f2 0x2f40c386a70841 0x28c007819d01ce) (w 0x10cc03b8c5b00ca 0x132408f83c706ee 0x2274466836b095e 0x39940e881fb116a))) (q (q (w 0x17b432c80f90b6e 0x6f40d68e4b058e 0x36c1be829706fe 0xa43848ce111f2) (w 0xf6a018c00b2156 0x42ac00582fb209a 0x922019c02901f2 0x1bec82183c90502)) (q (w 0x26ec51a83c712ce 0x1f343e7836b0992 0x74401881fb116a 0xcc49386b71cca) (w 0x16dc67088f9058e 0x3e406d800b2156 0xa438485ed0cb2 0x13a47fc88e88063)))) (q (q (q (w 0x37d426482ab0ce2 0x23bc1b585931b12 0xb1c73281d103f6 0x16dc257831f11f2) (w 0x3e406d800b2156 0xa438485ed0cb2 0x230a019c8bb0062 0x249c3b283db095e)) (q (w 0x3e401480310066 0xc64f489248053 0xa4257891f0bd2 0x17a401480308067) (w 0x27cc30e88fc8063 0x1b0c38b831f1372 0x12d431489250012 0x42ac2c985e90062))) (q (q (w 0x1c449640318052 0x2f649c806780f6 0x42ac019803112a2 0x5741e340318052) (w 0x40f412b8d3305a6 0x19341918e9515d2 0x36241b386c30e2e 0x230c46485930bd2)) (w 0x42ac00582fb0062 0x18c02901b6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,220453289377796),(5,1892406),(10,2535581005736524759302284324962329),(18,128450877253388956818538501),(19,7674638256168252850309),(20,15503171608),(22,98967322140813),(23,96718751551125146785382432),(24,140203235508248),(29,1040424429165404185),(30,6937277361702058558327147574140953),(31,767548819398283230912360677397),(32,1134960438115999769),(33,64382863919840119001161876),(34,125730867955240634914242567),(44,7139717699650942798606788181983257),(50,936832844864520327),(51,1139536061325410391),(52,7969952822025702842501),(56,1139536064345866327),(57,4686035998008270110745),(58,72845455256526777952116878),(60,1265580220942229536),(61,16979255381),(62,4219246330294658315468693994274948),(65,4422080338314117699579800034803847),(69,5152326322788222405887375858786464),(70,8781650092566125265031),(71,8301967182757513871510),(72,113260906021007),(76,1927609366165757972),(77,8052963448264860111160699103977497),(78,132506655064160),(83,1139533865390080096),(86,12544200348019135275027),(87,126033542186047456325828627),(88,571997517233665424539738333316),(89,9445881510652360188111),(90,29319845686869884097708052),(91,77077507502626044578029774),(92,574474001996506921288236187816),(93,37782916796576830470152224),(94,1139536064412975204),(99,4686035974915774218269),(100,8486204891529061244949),(102,2515249074903823188994761794166790),(109,15502934040),(110,37783433354946639397535773),(112,77379554490089513927573649),(113,77380587588826834210037913),(114,25389360799403214108672004),(117,118209647976595),(118,990910679572783251),(119,990910679572979859),(136,15975335279227283349542),(137,7748766872050630666602952947908646),(138,7727850625056573419936166107561988),(140,8301953676907440742550),(142,138551150149788),(145,76171182113334441092489349),(147,118209782145156),(155,76473081297118850762317849),(158,10330559503190271901704),(164,8523386672733520306329),(165,8560329707624404197540),(167,30528955852337957577236509),(173,8412530502476195242009),(174,8523427207879213932722),(175,72846082423288589544235033),(176,13134545706772720951337),(177,118210050556051),(180,5111739217636900975715765057519640),(181,1441203012210237461),(185,508960090381336593),(186,12987070831177568526368),(188,628949710807036107516104032429),(190,62870636581021727692275848),(192,32439284269078),(194,100066833662005),(197,38387896215219308503482400),(198,508960090515701777),(200,9335025397028340605062),(201,8228238752157111845004),(202,7674638251220450508936),(204,1139537713680515224),(205,31133308234798268361678855),(207,224857711657009),(209,8191106557836077940871),(211,1040457422299537541),(217,3763527650937265365017),(220,1032508491654038717615017730089),(242,1072086299454264667202719465478),(244,9445872508950931685533),(250,93393320049403090404974596),(255,108203030288100962167283753),(259,1148544913069760644),(262,92915712581717),(263,89462466222551896017911816),(264,77380144799411767671398493),(265,8523395679932774555780),(266,1040457422433755271),(268,1032507282617142321776377110569),(270,442408),(273,126456656355462),(275,1950092727203307561),(278,1531277205727518788),(280,886454532439467932373360123908),(283,10920981455021548027940),(287,594280135450822683336317935641),(288,140204511453359),(289,4169419053360532922393),(295,216057927548972),(303,1387168612171005997),(304,1207024624592855044),(308,349850321036168130305913626815969369497748),(311,103916332499085),(312,70126147164347284642439316),(313,1144014372185038888),(319,11437742481871408128025),(322,128104446746709),(323,9445818463007429484711),(324,12819341489),(325,1144046262788145329),(327,4685909891719534927897),(328,76775645027646455489872070),(329,42208100627672544263590092244939882664),(330,1026889442100944937),(334,33853243727977340482306097),(337,14564384864),(345,129359232068292832569778208),(348,132503634845841),(352,131953274978448),(353,631425892784452860511542124566),(360,11843201538727830822919),(364,13577366650333441073193),(365,1013423728363749521),(369,227796987340456418969676578828),(372,3209972179399069605907),(382,7708108024709214460584566936748036),(383,77380661434362018697691324),(388,8412152194057900466201),(389,4685927890723740713001),(391,1139528367697264668),(393,1040449173747597436),(395,139103792013528),(403,10330568516987066195975),(405,155039394127890),(406,15385134030717125541914),(407,77380661380305079206600861),(408,77380587521266241588404369),(409,9297667975439353978912),(410,9408979012557108601019),(411,981889732597473426),(413,124258908332187),(414,3210012722242485690388),(415,7139717699650942798592492047482884),(420,1004420928631717972),(424,1139528917520195732),(425,4685909891718528278550),(426,138551150108828),(427,1720444885033271351),(434,1720444884026351671),(435,140203236565199),(436,4648863265240792809516),(438,140200551833772),(439,17114325164),(441,4685968442362444513312),(444,76774980719648480066453646),(445,972895730905170073),(448,13208364209916567396390),(462,1720444882952634419),(465,534838459797035636284502196369),(468,2576175538829538377218829278953548),(469,34155881083294467179618324),(471,999917878962151559),(476,4685936918815998140441),(479,224306412503116),(486,37480131907821365780660252),(487,500916249433740749382464930390936947884073),(492,348491185430757986642600681128766515896470),(493,140203907670232),(503,1080995317242536140),(506,1540284404982276118),(510,1819630179841286176),(521,14906410433261292822560),(530,138546786926616),(531,9408979020801432281245),(539,1031444175261311109),(540,47152719159955103232106521),(548,11363649242107861958661),(551,68914527786800730759503913),(554,14564368408),(557,986407079945412756),(558,14564368470),(563,227806659927749071908561387532),(565,14563328084),(566,571996308381632786205402349716),(569,37782510954696407427350560),(570,139103322202327),(574,1022438075987951764),(580,4103802676979627203144477487239463042090868758),(582,1153061708514517182),(583,257506036793998641153001570312),(584,127008023158991),(585,126035128889807458127282244),(586,3542202753600629358668),(588,4649007398023202455628),(596,1139528917520195737),(598,9445746396616157946009),(601,1013427027301343385),(606,1441244249399894078),(607,1531276106215890964),(608,77380661335267432793235622),(609,3449173),(610,14905216937027566829590),(611,120960709206212),(612,14698602649),(613,9408965491310852481181),(614,1153061709319880894),(615,5172588922933283145491178180550804),(616,140203303641303),(617,9445881522747994767541),(618,4686036006801745813524),(619,140202431127709),(625,139104396042456),(636,32946770778245046251143196),(637,12839492374438441811996),(638,140753058398292),(639,32644797613767974040444964),(640,534855084482612858585163948085),(656,9445872513899338244253),(658,1135030266232430748),(662,1013430876934217854),(668,4686036006804832837673),(669,1837537923642941517),(670,26297272838396777641328665),(687,1144037465621446861),(697,21104029974474172029588657176305664021),(699,633898146676437118664979431584),(700,9335092956520309391512),(704,15385625014890159374421),(712,3984960646211910934569),(716,93694038664121072536961028),(717,1139543210634682525),(719,279807698323500494243930701892),(721,93095700780472947628744754),(722,85772108210197),(723,1139536614907355324),(724,8597155632980245651604),(725,71637304308265030409142420),(729,1130533264211607716),(732,314473646090265010089291603993),(733,9445746394416664912029),(734,421971239012000064357384081282689212293138),(735,9445872513898264248477),(737,4686035998007800291353),(738,31435871731111196889522201),(741,68010194893611054185111712),(742,9445746397714998100121),(743,37782141979249549630447638),(744,9445881510652964102334),(755,1085494519158710445),(757,123709488275639),(759,51509349549918677013035279974718914564),(767,34156176249234388490338350),(775,37480722248663321169739820),(786,77380587521268441148989600),(787,41875550234859311318177533113709019304),(797,140204712902846),(798,1240298252897607266446453319755598093772856215666644411521523089801225),(809,77380661434356521609183406),(814,1253428),(816,106389641590200916993515552),(818,13245271212161739063376),(830,9445872500154973249752),(831,32644797613766874059014164),(836,591805464999363113123472277637),(838,38388006963242140734758953),(843,1072082370187096499327500173316),(846,89464348038143194538647559),(862,4259929638372566421661998378183848577152434252),(863,9371648620261259255829),(864,77682819043730490698145949),(869,1253430),(870,636378258032270016914033909932),(874,7707625171273678483983644534095916),(890,108202919607636518030991401),(891,111225787599528250737033264),(894,945824577910272770929064509484),(897,9371909852130196578344),(901,1080932636824084521),(906,631424986754742959875395158166),(918,113263389155483),(919,6896328780477671077391603794493444),(920,216055242866692),(921,141295700902000),(922,11437445226701668032534),(923,175928370339857),(924,213858904293420),(925,222652312633348),(926,3318039),(927,224851335888900),(928,4686022494353596063769),(929,327704),(932,2287643989510319243286),(933,11843318661460032880688),(934,116556621946973),(935,3320792278522472734724),(936,125351909728297),(938,3318025),(941,3318029),(943,3481873),(944,8892253977669620867212),(947,2629943),(948,11806488217656794357777),(949,216190375977730068),(952,3449113),(954,3514649),(955,3547417),(956,3219739),(959,2576175533690681099452198215180313),(960,3416349),(962,3514653),(963,3547421),(964,7674732831760427630725),(965,68916446482411162749247630),(966,126454105686070),(968,130869430089588641271906329),(969,9445746397715199426713),(972,9445881522747860590773),(973,1049465718985621656),(974,3547433),(975,220458121805900),(976,222657145061452),(977,117656267792479),(978,222105241501740),(979,224854020571180),(983,972895731307806868),(984,2548009),(987,3547445),(990,1391682107537244198),(993,3547447),(994,13134568225872583925796),(995,349852148684097515357824803178703714812040),(996,1148517422460141725),(997,9445872508950864920789),(1003,3547457),(1004,1148557008704381135),(1006,3219781),(1007,3252551),(1008,77380587633869427754893521),(1009,3318085),(1011,3318087),(1012,1040453574210543748),(1013,3318109),(1014,77380661434357069687218333),(1016,15385052987364913618985),(1017,140202833862860),(1019,3837107434709196111889),(1020,9445746396615687774361),(1021,1445724206037114900),(1022,11400659863432038375468),(1023,4132476041012858945552),(1024,175924612145169),(1025,140204713058511),(1026,6936836651420926546700975831457798),(1028,175925081907225),(1030,13134568226422339821604),(1032,34156213174254881670037540),(1034,3449175),(1038,103915929854108),(1039,1783494178157273166),(1040,563012082606710825),(1041,1022608598670229528097451335705),(1042,4649011904371877331020),(1043,1950113068638199830),(1044,1878069770264682532),(1047,120960709206164),(1049,38388006882169101574660118),(1050,1153061709319733421),(1052,31435797858557162812678176),(1053,5192928280801130306443336580513926),(1055,1585335794821480477),(1056,3449189),(1057,3481957),(1058,9445872497403442348204),(1060,1711436586065731685),(1062,314473646274736963220564008998),(1063,3481959),(1065,77077913344508114605678737),(1067,127008962543780),(1068,13208364209916567248966),(1069,1139542662221308052),(1070,31133566403653505653219348),(1071,14905216937027835363350),(1074,279807698323500495343442067494),(1075,3481969),(1076,77380144830940816776470673),(1077,860291444757594268),(1079,1499160),(1080,77380144799411771899838671),(1081,42540427933789595742189732397735125202),(1082,59485062437019035182344139724971720708),(1084,2535568626940742411793932958859284),(1085,4169419054460850004009),(1087,71335183677961894102401192),(1088,1720444882952609847),(1093,12545173129390964776980),(1094,9445872506201682968733),(1097,1616862092596797462),(1103,8486186877130551762965),(1107,1148531716178313370),(1115,810733705034899477),(1138,9335137995816192090209),(1149,76776087835077566113988807),(1151,1396198906136027189),(1152,10330559516384881221654),(1153,8892267488468502978696),(1154,4612235510914549522457),(1157,945894393560867997995703713862),(1200,56826586148181901351099326660969087020),(1201,7563570437072225681452),(1203,1720444885033271358),(1204,1540282755446382614),(1206,1819630179841876000),(1207,3416421),(1208,1148541614803320989),(1209,28412966809682178847457300),(1210,28412966809682178847457288),(1211,1387155418434150425),(1212,1387155418165714969),(1213,9408812373322977894598),(1214,3383639),(1215,3383607),(1216,2547993),(1217,18740379584583234373206036),(1218,25691961310803128658108438),(1219,3416445),(1220,4612172460519632535584),(1221,37783433377471237355864141),(1225,972894631594008597),(1227,1071984270166614182),(1228,10330568524683647590420),(1229,1878056573507805204),(1230,1153061708313116883),(1231,7707625171273862973942379565178926),(1232,279807698175895012607363776544),(1233,3468379716618840866835),(1234,1860056471401062422),(1235,38388006895679900456771609),(1237,132506252386457),(1238,28412966733120985450618902),(1239,117108525670534),(1240,1955580069388444942356),(1241,77380587570808037050065044),(1243,53337808911874881462114769755959459865),(1244,5132024103121443089840328007811204),(1245,3383679),(1246,3137917),(1247,38386863152508585411797014),(1248,4686036006804967432240),(1249,309521886228302930912586989648),(1250,1387137825643929625),(1251,140204713017564),(1252,8744711522236567945300),(1253,11843381705806361255968),(1254,14563876948),(1255,14563311640),(1257,14563409944),(1258,2892061),(1259,5132024103121443089840328007811219),(1260,2531613),(1261,3121473),(1262,13245334264205454065726),(1263,140204712886460),(1264,29319919527919614859411478),(1265,38387896273767753061204000),(1267,1860056473280430135),(1268,140204712984792),(1269,3449141),(1270,442392),(1271,3800484176835083935785),(1272,3416405),(1274,77380144799411771631329440),(1275,3514721),(1276,436900847075852320),(1278,17531453724441157293981700),(1279,626470203840308022588948775064),(1280,115465033918161135642271766),(1281,2629913),(1282,1153061709319864508),(1283,1720444884831944759),(1285,4685720720192743718944),(1288,1008892084880678937),(1289,1860020734655873062),(1290,11363577185613537116185),(1291,77380587552798587014054061),(1292,213856219611140),(1293,7261652348774667935541383610040423),(1294,999917329071644804),(1296,1855536379099480096),(1297,3320765255823988736044),(1298,572025878327255072),(1299,2535531480880623379406947543465988),(1300,12987070831176964505625),(1301,11363649242107593523206),(1302,139105066664108),(1303,1148536666665402521),(1304,92368641335345),(1305,121510330744989),(1306,3416373),(1307,9445872508950931939516),(1308,131952670801969),(1309,1253416),(1310,127008962560166),(1311,4612068869479248314397),(1312,1387155418165714973),(1313,25692699239112873404039188),(1314,38388006967723750129573908),(1315,14563876950),(1316,633902377437140877206640754848),(1317,257522057164249056065618214932),(1318,29319845709414273399390228),(1319,68010194893606654997430422),(1320,3514709),(1322,123709488152729),(1323,3383655),(1324,1720444883154198590),(1325,76473450434700799750308045),(1326,139103053660317),(1327,1878047778421514260),(1328,9445881507353825247385),(1329,1139548159779184797),(1331,77077544414117043620905126),(1332,77379554463061318557016224),(1333,38388006967746290587664416),(1334,1130504123529347222),(1336,85838345315523856779345932),(1337,4612140932570307436576),(1338,14056905430107952029764),(1339,3210012722242485747737),(1340,1860016886029533206),(1342,196271215165548),(1343,37783433305389451108917273),(1344,29319919505397767626555414),(1345,14967038078),(1346,10330415389651463372805),(1347,8523409190731657134287),(1348,169882936098908),(1349,4612235508163019046932),(1350,8302007727800557142149),(1351,4169419053360532946964),(1352,563017030140936221),(1353,176475173437460),(1354,1013430327178879174),(1355,563012082002665504),(1356,175929444081696),(1357,79167588868105),(1358,1153061709118447806),(1359,10330559509787341668357),(1361,3121463),(1362,4686035991410394767380),(1364,116553870131224),(1365,1531305793096949842),(1366,118203741798421),(1367,1396185707164614694),(1368,11806353090425982885913),(1369,572025878327312416),(1370,31434026881047496273068040),(1371,4169419053361137000486),(1372,4612235513110284541984),(1373,9408924972660920139873),(1374,27649359904),(1375,34156250045217882449068076),(1376,8560320698774942294165),(1377,170982447726700),(1379,4685909874126006566941),(1380,102770058298488781589946388),(1381,1031446924644491461),(1382,11363577184513824161817),(1383,3210116313280386867225),(1385,1139529467276009619),(1386,139103792013525),(1387,12987070831176628543513),(1388,38387195238940657773371433),(1389,1724930340168548422),(1390,1153061709319880926),(1392,38387896201690914952200230),(1393,3320765255821304053764),(1395,76171182117838041390874820),(1396,139100905971886),(1397,3449129),(1399,1387137825644060713),(1401,4612235510914550038560),(1403,14020088513050473963612),(1404,169328482099236),(1407,572008833413857312),(1408,139102919516317),(1410,1441221703438303264),(1411,9335097462319832735908),(1413,1396149973036736550),(1414,62871706505693199774892168),(1415,139100905914525),(1417,31133566480215799031472148),(1418,10330424401798990340103),(1419,8449599696438547423365),(1420,3514711),(1421,42540407589477549259031706479166587036),(1422,4685968444013389733913),(1423,1148544913673707727),(1425,8117346605888185802900),(1427,1396185707164639270),(1428,38387490413869084560539692),(1429,1139534965237276850),(1430,12544222866021097578525),(1431,139103790956628),(1432,436900847075967008),(1433,8855464076159572877366),(1435,563017030878871584),(1436,563017029805129760),(1438,633893310309008307950621294620),(1439,279252317310812180),(1440,1589824000480419869),(1441,70126220951332925597876358),(1443,38388006954232195318456345),(1444,571987392802979860),(1445,140753059373269),(1446,563017030878756896),(1447,2029371555881054167044),(1448,77379554472072916932026528),(1449,62870636653085369849487502),(1450,77380144799408473029337248),(1451,8781695141208057626801),(1452,9445746396616225120464),(1454,77379554476576516559077533),(1455,28412966863738020437475350),(1456,28412966809694825110355993),(1457,1130507972356915350),(1458,1139532216055480524),(1459,1482792),(1460,1148541614467752086),(1461,139103053717710),(1462,1711436586065731629),(1464,15200689127221835259936),(1465,120411020517526),(1466,1148557009375502524),(1467,1148538315932745878),(1468,1384500),(1469,8855473099851636269140),(1470,218254266122244),(1471,563000536660877332),(1472,1873515038850056200),(1473,1139534415213011077),(1474,1032473428561937776667439472646),(1476,1044962122310688903),(1477,37783433354950489835978820),(1480,1148557009375469775),(1481,1148550411231920273),(1482,131956697178221),(1483,1035949974516048078),(1484,154485544845344),(1485,15385147574503235821645),(1486,1148550411701641429),(1487,3481897),(1488,71939646596776408078729384),(1489,940931148534558578333876600864),(1490,8191322743263783526545),(1491,125350030385157),(1492,70126147164364877029589126),(1493,9408852906269715513494),(1494,227807264501402406704572997652),(1495,8523368657784918950023),(1496,31131979875570177766735876),(1497,563000536660877337),(1498,9408852906269715611798),(1499,563003285439946777),(1500,217707194990636),(1501,767599902602380218662916603942),(1502,111225861386506744732450857),(1503,7140200499893041555769980992454688),(1504,15200680126069894455316),(1505,4612172457770383466516),(1507,217709342736460),(1508,103915996954781),(1509,4685909891718528237593),(1510,1878069770264944708),(1511,7342659925882862485639),(1513,1499188),(1515,1139543212245549244),(1516,3800421137435417001991),(1517,10920981453922841731110),(1518,309514329408777521576945041416),(1519,131951059410985),(1520,633901773527669425848832401568),(1521,7674638254518985392264),(1525,1475820599486753849348),(1526,208915733127260),(1528,79172421296209),(1529,14967038156),(1531,31132127499066211769253910),(1532,8818584112558756855958),(1533,29319919527918515347783700),(1534,9335097462319832473764),(1535,990910679572848773),(1536,2433305),(1538,1261083213888143380),(1539,6382978816356022435886),(1540,12987070831177568067609),(1543,125358352932996),(1544,8302021207809422663822),(1546,15237402456538739040278),(1547,27808430166941764950343700),(1548,77380587557302186171629781),(1549,1878069770264682516),(1550,108312969494662),(1551,1720444885033402430),(1552,9445881516150320775340),(1553,93701196901639459355156502),(1554,37783101318059662709923844),(1555,1153061707238981804),(1557,16980279383),(1559,1080995317645164735),(1560,3136320334185749331972),(1561,27808430103891370167140360),(1562,77380661434356521609445582),(1563,633901773896662857967342469301),(1564,1153061709319610556),(1565,119860794851527),(1566,1139536614907355284),(1568,37480722248671019093557292),(1569,9445872497403912134830),(1570,1153061709319749822),(1571,4685968444562810036279),(1572,1787959290313760772),(1573,250091091644622525645348741157),(1574,1144052860663341242),(1575,1837530776884428881),(1577,4686035998008136097824),(1578,10330361346456203501573),(1579,1026939476591943827),(1580,3173083187703512612868),(1581,8523395679932774531204),(1582,11806997163453323280409),(1583,123622995615113317506555912),(1585,1148557009375371469),(1586,8892267488468502978700),(1587,58492928527078490931552604244706271252),(1588,4685909893919564873760),(1589,1153061709118578863),(1591,1396149973036507155),(1592,77077839584555616085573810),(1593,12987079838376621940768),(1594,1153061709319692478),(1595,314466089898014508338383159316),(1596,140202699579596),(1597,1950104272545177622),(1599,98967322034231),(1600,140203907678424),(1601,1153060607123431581),(1602,1148550411634589793),(1603,29058531360),(1604,108202698242201285109932073),(1605,108202698242202934377373737),(1606,628946084029563747881694118054),(1607,8117540287063797440669),(1609,12544348966810663755801),(1610,8117540287063797440645),(1611,1823973793681547270),(1612,13208440776058035019846),(1613,9445872500154771898583),(1614,11437373169107428777991),(1615,12987016787981905797152),(1616,6288240242294397210951375544066070),(1617,12987070831176964505632),(1618,1711437685778686053),(1619,114857251049340193007870036),(1622,208915598639163),(1623,810733705035423879),(1624,131406270963909),(1626,886471457400942560273295024160),(1627,77380587498748243787415740),(1628,3099395315889445421062),(1629,1148557009375387855),(1631,886463599641382996314285588558),(1632,4132561619850535206916),(1633,15385147564608570695757),(1634,114861087508177387602452557),(1635,85772108308513),(1636,10330559509787811454981),(1637,841829755485587614731245502468),(1638,1396172513025081391),(1639,1153061709319692471),(1640,1135029716073300092),(1642,6235463415509908250663),(1643,841829453254155232924540715084),(1644,84628386433217747979804692),(1645,983009019209883096316450643986),(1647,126034354081518715711144013),(1649,1819630178901876768),(1650,175924880678944),(1651,175930383753248),(1652,15385147566807795408964),(1653,1004420926618452022),(1654,51509674068472335329081600336944357380),(1655,314474552969070140199497277476),(1656,14020966716625668907040),(1657,89464348029139843910148101),(1658,169328750534676),(1659,10367538570177045381128),(1660,11807303344999421444116),(1662,972895727079120967),(1663,999917878961037335),(1664,1013430327178879111),(1665,623989487689483388551901184148),(1667,1148557009375166637),(1668,13208337187768711651407),(1669,9408979020803647176885),(1671,77380587593332083373277352),(1672,222105241526313),(1674,1148557009375109293),(1675,572024229194088480),(1676,9408924965513088131206),(1677,1531276106215891012),(1678,1783495277937418316),(1679,2941239),(1680,2140043011473245519876),(1681,12544240884268098854917),(1682,38386973855493774584840214),(1683,1148548762434330850),(1684,139105066926284),(1685,131407076188294),(1686,196266382622740),(1687,1031444175731146949),(1688,8412688192243149996164),(1689,140204712763580),(1690,1153061708514443436),(1691,1143983031003308064),(1692,1139528917050818717),(1693,139103322169501),(1694,563017030140674077),(1695,1824027674583752780),(1696,631425288949317887835567227095),(1697,572025878461775927),(1698,123709890928846),(1699,33853944789819433645621292),(1700,279245718563242001),(1701,16980295765),(1702,9335178533710866424028),(1703,14093884491595690663998),(1704,9445872513900143747292),(1705,77380587588822435559547028),(1707,77380587521266241387331741),(1708,9408965505606718382214),(1709,123709488251033),(1710,13023815693936053395461),(1712,5192928280499230892933557492629678),(1713,8227819882752451731481),(1714,623994324093756118122775158932),(1715,69521204589670402033369222),(1716,8486475169637499846790),(1717,1035946675980648595),(1718,14093884491596093440062),(1719,279807698175895011507852148768),(1720,1049447026616762533),(1721,37782510954696409709019158),(1722,3689691126247949647876),(1723,62870636653085369849487496),(1724,115465033918153988346667033),(1725,8892375604550803300525),(1726,1071984270166999137),(1727,1085497268072390820),(1728,129757876101316),(1729,127008961830981),(1730,972895731307823254),(1732,130857387728993),(1733,76473819383094722090934476),(1734,6896712542192339286123809593303060),(1735,8265136760400524206236),(1736,9335137998564702724284),(1737,14564368480),(1738,7969961830873688367239),(1739,13134590746619634556964),(1740,29319919527921814218211350),(1741,4612122917624860639254),(1742,12617964804669589348377),(1743,1126026915805282482),(1744,169328482099220),(1745,990910679573217413),(1746,4686035995256873525273),(1747,940940827135494306750597283869),(1748,84628017354219986402648089),(1749,1261061223655587860),(1750,12544222866020157857817),(1751,12655038445049581330454),(1753,1153061708514443439),(1754,1085491219885859022),(1756,55010810729386642336292905),(1757,9261301474976778084557),(1760,130857387729094),(1761,1387155418031472669),(1762,534854479835226632475915780231),(1763,4169148825836944801800),(1764,1153061708313141438),(1765,1153061708514320574),(1766,14020966716627682312237),(1767,131956697014313),(1768,140204713058479),(1770,6896712539471997906047565113270292),(1771,1153061708514320556),(1772,972895731106570390),(1773,122060220833942),(1774,1387164214258737193),(1775,4501446951832146821140),(1776,123709488251030),(1777,123622995624112820179902484),(1778,11843246591219194896409),(1779,972894631594926228),(1781,1148536116775346326),(1782,279253416822439958),(1783,279804675418570045929589809177),(1784,140753663484120),(1785,1720444884832075831),(1786,140752992379096),(1787,990912329042010308),(1788,9445881507353825247377),(1790,122060220833927),(1791,628946084066479763374172848263),(1792,132506722246872),(1793,132506722246871),(1794,8560329705975069728903),(1795,9335137996365948010660),(1796,972895731106242695),(1798,1396185707164639254),(1799,633901773121827541580049457358),(1800,9445818456959042117777),(1801,9445881502405955821775),(1802,1139543212782297220),(1803,77380661420845722727334094),(1804,1950128461331185702),(1805,1616862088905768998),(1807,1130525566757953671),(1808,9445746396066469290144),(1809,175926021431321),(1810,9445881507354093682848),(1811,131956831232041),(1812,77380661308244735987212496),(1813,132506520920279),(1814,77380144857966262831538351),(1815,138554573168781),(1817,1261023840260243476),(1818,4501446954581060010003),(1819,1441221702901375008),(1820,9445872495206566863053),(1821,8302034751047588880529),(1822,11437553330685045284889),(1823,9408807865323961450646),(1824,13577312605488242360361),(1825,15680241429891399680048),(1826,38387453493361538668937248),(1827,990910129816969369),(1828,72845344589573134576918664),(1829,175928370511901),(1830,633902377437149884406499500192),(1831,824256599484973119),(1832,999919528296767638),(1834,1148557009375502556),(1835,126457663250599),(1836,4686035991408582983709),(1838,3209981195944173182996),(1839,4686036006804832837680),(1840,9408924944619749482641),(1841,6287802009404685512048074960191492),(1842,4686035998005652791334),(1843,3578916077418162888726),(1844,3579060193707361017881),(1845,1837528577726980174),(1847,140753059455189),(1848,9335137994716076212392),(1849,16980295892),(1851,1878069770600489028),(1852,9445881522748464226476),(1853,15237433991081979469849),(1854,9445872513898734149806),(1856,93089243672388033121927172),(1857,15385147558008279416877),(1858,7464238729189706391120265895051312),(1859,508960090515554321),(1860,77380587593335930254500013),(1861,4612240023311276949550),(1862,4686036006804967112745),(1863,9445746397715736666272),(1864,1261030437329993745),(1866,9335097462319832539309),(1867,1955517018993661739016),(1868,1400689311288770615),(1869,70126220951342823417462991),(1871,8892398122548000759940),(1872,591805464999363113123472277638),(1873,140203907670242),(1874,1139543212782469326),(1875,131957302001805),(1876,12987016787981436035104),(1877,3726481016211514793992),(1879,9445746396616225054880),(1880,1139528367697362984),(1882,237503035449436),(1883,31435797800010367656861704),(1884,175924612112401),(1885,9445872508950931800237),(1886,1139534415213011092),(1887,13245334269153927553118),(1888,1837521980522930254),(1889,83572547723273),(1891,68916667739741308687400985),(1892,1153060606586691772),(1893,572025878327255088),(1894,132506655138008),(1895,1013430327178879126),(1896,1040455772629491847),(1897,1139534415615705294),(1898,139103322218702),(1900,31133160660864922755940356),(1901,6641530511650326749316),(1903,9408979020254427988142),(1904,1396163716931960851),(1905,9482775003198496850098),(1906,9297861653862831333392),(1907,131947905556497),(1908,140204713033950),(1909,77380144799411770892746909),(1910,222105577119788),(1911,1139534415213011140),(1912,571987392802979862),(1913,67103352950413652806238343),(1914,1040455223477985427),(1915,59152937982236026147248892085931458596),(1916,89469365773264254690205734),(1919,38386900045993434027507756),(1920,572025879401029680),(1921,132506252402857),(1922,123709689569425),(1924,1585320401457225760),(1925,139104396050648),(1926,119302783664152),(1927,3136225744847934586905),(1928,72544072604087828518125734),(1929,30829305680793252013326340),(1931,10330415394599735599109),(1932,14093884489946423287870),(1933,108203030288100962368938063),(1934,1085487370991141009),(1935,123625283020393902612987908),(1936,1819630175009447968),(1937,14093884491596093415511),(1938,1022632168259496368033604354070),(1939,115154243070420634778779670),(1940,11363649242107862130708),(1941,1153060608667254963),(1942,954848891298914397),(1943,954848886466486293),(1944,1153045214363517085),(1945,8892344075504718643407),(1947,574474002033391397286920388745),(1948,1071984270166999175),(1949,3763541157889266212870),(1950,11437445230550093045801),(1951,14093884498193834369086),(1952,25388807397082652290990086),(1953,96718234938697844852711456),(1954,37783101318059662709833774),(1955,15237433991081509568537),(1956,1787976884513071108),(1957,116561924366485),(1960,123709488275609),(1962,314470321470442572765213671500),(1964,11806488226452887248913),(1965,27203708975712865310138412),(1966,1842001386330562566),(1967,38388006922700398239588400),(1968,31131795439656287464644612),(1969,1441205211233648665),(1970,1711436585126027349),(1971,1153061709118447799),(1972,1044961022799651021),(1973,999917878962077849),(1974,72544109497576526230200526),(1975,77077507489113046001041542),(1977,4686036006804967055413),(1978,1787975784867209222),(1979,126457864577158),(1980,12544348973408069525572),(1981,1616862093603905637),(1982,4686035996358532849689),(1983,314473646385412919117069566022),(1985,9445881516150320717996),(1986,4686036006804967112752),(1987,15436669071),(1988,569519521424225365397653946518),(1989,421967249968925371922678417641454482661380),(1991,1396149973305188390),(1992,14093884496543895789647),(1994,10920940921525658525704),(1995,119996218021148796307800068),(1996,210015244632123),(1997,6896247072203837765527830072967172),(1998,12618036868861837647879),(1999,9445746396066402181280),(2000,13577312604388730732585),(2001,175929444253737),(2002,123323420671532149682921504),(2003,1842020078028251140),(2004,208915598770235),(2005,175929443950609),(2006,14093884498193834369118),(2007,465559453355915472362194644924334820499478),(2008,175928370511897),(2009,25388475337674377253666820),(2010,1787968085936906244),(2011,7261375016351812373411957227986948),(2012,140754602909886),(2013,222109872152620),(2014,124826276857169123924820030),(2016,8322211925),(2017,13208422760010325221414),(2018,124826276857169123925016614),(2019,4685936921012873895977),(2021,1148555909729673388),(2022,279253417023741977),(2023,6490685539258469371587167560998944),(2024,1711436586065551445),(2026,123710025187532),(2028,279253417023766550),(2030,132506252427473),(2031,1824004580007124998),(2032,4848070369274782591191084539642016),(2034,31433842382079911780335633),(2036,1049438776252465206),(2037,1261023840260227080),(2039,1387164214124453908),(2040,208915598663771),(2041,1153061709319823535),(2042,14906410393677867614240),(2043,209464548728864),(2044,71335183677961896652873934),(2045,1387137825308483604),(2046,4612194984565083021344),(2047,14093884491595489198127),(2051,119860458823823),(2053,140203907653848),(2054,1139536064413335652),(2055,70126220951332925597876375),(2056,1085494519158989007),(2057,15237573608719084118071),(2058,31133566376633007601950745),(2059,1085493419445952708),(2063,1144046262788145325),(2064,77379554490087315307290784),(2065,6715299436706505596949),(2066,29319919527919614859599897),(2067,1076479072627450006),(2069,68916889258320926755881092),(2070,14020097521898996146268),(2071,8228184702363708260488),(2072,85767611654165),(2073,77380144799408472895103136),(2074,69823915641898979055435910),(2075,4686036006804967055408),(2076,17114587340),(2078,9445872513898734067886),(2079,1148522921024987293),(2080,574474002033391397286920388742),(2082,138003810541721),(2083,111225344837137533896097839),(2084,8892371100950639181959),(2085,4686036006804967432262),(2087,1842018978516606982),(2088,14093884496544566591535),(2089,34156213174255427869024288),(2090,83568588398613),(2093,37783101313553311820128281),(2094,13134644792563942072388),(2095,8892375605650314879142),(2097,1017931177758515355),(2098,9445881515601102069975),(2099,108206203155103788065808425),(2100,93997672215712058747043860),(2101,562167573940008090638130521646518516695116),(2102,1153061709319626942),(2105,1873531533537984534),(2106,10367642179909597126688),(2109,1030089729150913121982588534788),(2110,34155954870289456265691158),(2111,309514329408786528776199782420),(2112,4685909891720541560857),(2114,123709890871453),(2116,122060220833990),(2117,1040450275608510599),(2118,140203303641304),(2119,623994323909329235074583462020),(2120,1040450275608535175),(2121,9445872500154973225117),(2122,1013431426824708302),(2123,9445881515601102094555),(2124,4888627757517009094939016997478540),(2125,1153061709319749852),(2126,4685864854622742945817),(2127,122060556394709),(2128,68010268698602297355378833),(2130,14228693133),(2132,619039843558363570424115511442),(2133,1384472),(2134,3689754181594427990053),(2135,37782363340203724858834988),(2136,12987016787981905371153),(2137,824256600089084054),(2138,140202833780893),(2139,38387896273771601955577894),(2140,100061396803607),(2141,12544348973407935283220),(2142,1878047777549099033),(2143,8412715215490517737604),(2144,17249050720),(2145,28412966863738020437499911),(2146,127008961519655),(2147,1441221706256932893),(2149,940872212921322594235419574331),(2150,1950128461331210262),(2151,77380661380305078804144288),(2152,3320792278522472734741),(2154,1013431426220269713),(2156,31133566480215799031472153),(2157,1148538315999994006),(2158,38387195184879868917915677),(2159,77380661380305078736838828),(2160,8486457093106046279701),(2161,76171182113334440890826916),(2163,4706091024657616154098537411707015),(2164,42207857236282629327687354801838260392),(2166,42540184515161372906286355839867863201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753000 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c452387e91235 0x2fe400481ad06e6 0x164c2f4900f1686 0x42ac17d82a9123e) (w 0xc4493800b06c2 0x104431588bb01b6 0x12bc1bd4033881a 0x28c41b9870301f3)) (q (w 0xd845fc81ad038a 0x22ec06d8031124e 0xbec2c9900f0c56 0x23bc2f4840d0016) (w 0x2ff2019c0332156 0x2f7c050807d04d6 0x3e449e407d852e 0x2fe40d683730a62))) (q (q (w 0x2d0c024800900fa 0x164c2f48a3d201e 0xcc4ad88f1129e 0x190420a840d080e) (w 0xa485582fb0c56 0xc4493800b06c2 0xce1e088bb01b6 0x12625784b52019)) (q (w 0x19c49c83ad06f5 0xcc6c489510092 0x22ec06d80292156 0xc7c27190e88067) (w 0x407a024c5e90b26 0xf9418f887f1ce2 0x24941e3861d1b02 0x22ec01880292156)))) (q (q (q (w 0x36242f485930066 0x1324019c0db123e 0x42ac4a880bd1176 0xb746cf40678052) (w 0x26e432a844d04aa 0x2c17d84e30d8a 0x17a42c983c3078a 0x1da403288ae817b)) (q (w 0x19e401688970fae 0x23cc39581691e32 0x37d418f80bd127e 0x249c1b080290ac2) (w 0x18ac1e188bb0062 0x2400680db1b12 0x19c2c985e92082 0xbec8558033078a))) (q (q (w 0x1e8c1b9402d8016 0x2f40d6808a817b 0xa441f7804f00fa 0x3ac41cc8d810c22) (w 0x2401684b5124a 0x158417d90411e6e 0x249c1b080292156 0xf1445d800b0062)) (q (w 0x17a42c980330786 0x36c0338d890c56 0x5244eb82dc805b 0x2cac32a86e704aa) (w 0xf1401884e30092 0x36242c980330786 0x42ac00582fb01b6 0x12bc6fa85e9063e))))) (q (q (q (q (w 0x12603388bb005a 0xd460e80b10731 0x1cac33885af1b02 0x11446fa90e70092) (w 0x17a46c4802d095e 0xcc1e180670b26 0x2c17d80311176 0xb606d85612156)) (q (w 0x299a018c0291249 0xd341a280338436 0xf1c3528d33161e 0x12686d83b3175e) (w 0x248a033c7172135 0x3ada03ec03109c6 0x1f44738dcf0552 0xc7c0a888f900ae))) (q (q (w 0x2c855811f037e 0xc4271802d0b2e 0xb40a7865c8117 0x1f485588e70552) (w 0x22e06d808b11a6 0x2c04582c70cb9 0x168420f8c4a8117 0x22042ff86910cda)) (q (w 0x25bc4338a59140e 0x1f4c31a86331376 0xe0c1b987cd0f9e 0x234a05ec3610552) (w 0x373c06d80bd036a 0xc4271802d0b2e 0x234a05ec00b00fa 0x3dc47c82c7029e)))) (q (q (q (w 0x2c05e85290426 0xaa401680db0116 0x1a4477b40bd80fa 0x210c52c8d4f140e) (w 0x14a43d687b31376 0x76c185887b1e52 0x3c447c8213058e 0x2c1b080bd01e6)) (q (w 0x373c06d808b017e 0xc4271802d0b2e 0x3a05ec07d0552 0x51c07380f10092) (w 0x53c46987170166 0x2f4493865d058e 0xc4016800b0552 0x239c06d807d0116))) (q (q (w 0x30ac0184049a156 0x246a03ec0491236 0xc4024807d00e2 0xb601685972156) (w 0x12d44928c2b148e 0x2492014c029005a 0xa445d402d9856 0xc624883c68053)) (q (w 0x1f34276897d1009 0x1cfc54c8ffd088e 0x60402c8fa50c0a 0x17408681bb1b36) (w 0x8bc770404980b6 0x20246d580e50c7a 0x1ddc3ce897d10ce 0x20ac41887d70f86)))))) (q (q (q (q (q (w 0x16c02f8049106e 0x126154810d00ba 0x371a02cc83700b1 0x267a024c1bb0092) (w 0x26ec4c3830320a2 0xdf43e687cf12fe 0xbf203ec3610d6e 0x21f43b687c3153e)) (q (w 0x367460a881b0f9a 0x22e21f8361021a 0x1d2205ec1af0b9d 0x23ba06dc3611472) (w 0x1f5c4c3902d1f46 0x87a072c897111e 0x2262ec84170112 0x37cc072874111bd))) (q (q (w 0x144c072c6b706c2 0x2362073c62b09b2 0x3492078c9251b4a 0x208c5b840f386c2) (w 0x3e60dd802881ef 0x1a942268cb10ba5 0x3b1a0a3c47908fe 0x35f46ac8927051e)) (q (w 0xe5c205840d123a 0x1a94225847f076a 0x3c64a80ff0d42 0xc74014800b073e) (w 0xa3410f414981de 0x53e325870f0bb6 0x4342988daf090d 0x54e473815182b6)))) (q (q (q (w 0x250c4a385391249 0x53c493815311da 0x17b435683c71aa6 0x40d423f8b430726) (w 0x1a8421e86a5089a 0x2c17d8c9501fe 0x3c0a4831d0052 0x4344df414981de)) (q (w 0x54447582730e06 0xbec21e844b123a 0x249c2f4831d0052 0x157c0d5414f8016) (w 0x176c7048051009a 0x95419d83390caa 0xf041e18ec90d9e 0xbc417a839b0d56))) (q (q (w 0x240a78d3108ee 0x5462f485ed0292 0x239c099844f1245 0x5a648e8153924a) (w 0xbd407e839b1a66 0xc740148d3108ee 0x17a42f681490012 0xd04019418782a2)) (q (w 0x1c42019cbc9068e 0xbe46b880430326 0x11fc1cd83e90066 0x23ca019c00901fa) (w 0x5647588f1002a 0x10e0a980711d8d 0x1aa4225891d0066 0xa40a881870d42))))) (q (q (q (q (w 0x17a42f68149063a 0xc7402180288067 0x54648e85e90bda 0x542019c6ad0065) (w 0x1a9469880fd2116 0x17a40a480090066 0x5462e189248067 0x54449383db0085)) (q (w 0xc740058ec700e2 0x2e7c77c41538052 0x50c1ed87731b9e 0x239c0a88a9b124e) (w 0x6b40fb82630142 0x1345e4818f05f2 0x175c5c481fb0436 0x1aa4352839b07d2))) (q (q (w 0x3f4698847f028e 0x3b1c038810d02a6 0xa4099800b123a 0xcc0a48009063a) (w 0x1caa026c1492122 0x367c2d786df0ce2 0x11e417882f71dc6 0x41220a3c5930d66)) (q (w 0x16aa0c3c6411a5e 0x215a0cec6a908e2 0x1bba0d5c47f05ee 0x95c3958343033a) (w 0x11c41c8827118e2 0x1aa422681870356 0x28f410d81470d42 0x1acc02685931b82)))) (q (q (q (w 0x6aa019c1490066 0x2a6c473404d9a5e 0x98c0d680a10286 0x43417c818f03ee) (w 0x417c326872a830f 0x17540a981871792 0x154025804f0d66 0xf1c1f483dd0d4a)) (q (w 0x1c400486a908e2 0x3b1c6ce881b0eee 0xec4226804d123a 0xcc1cf81490766) (w 0xa4005831d087a 0x61c81f870e831f 0x17243568043029e 0x206c3bb818f0bda))) (q (q (w 0xfa448e8ec71b3a 0xa4005847107ba 0x13c1cf8009063a 0x1aa435083b30096) (w 0x113402683c7087a 0x10e0a480330762 0x3f40a7c1531239 0x1134026804308fe)) (q (w 0x52401983b30762 0xcc1d9814e8087 0x10c23c80fd0292 0x17a40a385d4809b) (w 0x154021804d0b26 0x438a019c1490066 0x1134128847905ee 0xec402a8d2f1e22))))))) (q (q (q (q (q (q (w 0x3b3407785931752 0x10e2f483170356 0xbdc178817921c5 0x1d0446b404d88f2) (w 0x43406d41478d6e 0xafc0e18083028e 0x134354847104e2 0x18ac0fd8585035a)) (q (w 0x37fc1e28ed1080e 0x10c1488dc1147a 0xc5c8468925124e 0x6ac1c88e051712) (w 0x2c2c985e91752 0x3b3418e80ef0052 0x12f462e40438066 0x37cc1b088970fae))) (q (q (w 0x1754315828b0142 0x2e24148804f00aa 0x249c014800b0d5a 0xf041ee83e90b76) (w 0x34c423f86a50736 0x1adc0218ecd01fa 0x4cc2bc8925124e 0x24019831d0052)) (q (w 0x1f5c71188d2809b 0xd5c027c361112e 0x2494041c52900ab 0x249c01481330af2) (w 0x2e5467440a18016 0x5246e788f08293 0x1f3c4c3891f1092 0x5261b086b706fe)))) (q (q (q (w 0x2840a7c585035a 0x24940218ecd0016 0xc7401481330af2 0x23e402689270066) (w 0x53e0a7800a8143 0x3ce20a9c2a91011 0x14a431585830d5a 0x1a9402783571be6)) (q (w 0x2c050838708ee 0x15e449289270d6e 0xcc18e80290266 0x2b8a050c8f9009a) (w 0x5bc0b684e5003a 0x1f3c4bf878118de 0xd843bf837f0f9a 0x226c0868d48803b))) (q (q (w 0x10c400e88cd11ae 0x6b41b085610792 0x36c086891a803b 0x3b44646842b03f6) (w 0x161c0d6801d078e 0x1a9405f8f390d5a 0xe1c23b8df708fe 0x37cc1ff862b006e)) (q (w 0xd5c29490bf0d6e 0x15e44928927009e 0x2400580290266 0x6bc0a4401d9d9a) (w 0x4cc2bc8925124e 0x74766800b0052 0x10c02680a111a6 0x7647c8033063a))))) (q (q (q (q (w 0x87c2c381c306a9 0x101c2e985db0d5a 0xc7417d8403080a 0x53a026c00b11f2) (w 0xc74014800b1ac6 0x24f2027c9251d9a 0x23ac050c9390a72 0x3b3418e800b009e)) (q (w 0xf1c0268927124a 0x11fc54682f9070e 0x1aa4352844d0896 0x3c64a80ff17fe) (w 0x15e402180ef003a 0xcc18e80290266 0x368c815401d91f2 0x10c01983c1163e))) (q (q (w 0xb0413a8c26809b 0x193421883e307c2 0x26741e382f705ea 0x303c23b8df708fe) (w 0x1c7c021831d0b06 0x153c0198ecd009a 0x2a341e340438066 0x10c64a80ff089a)) (q (w 0x23e4019801d009a 0x17f40d78b36803b 0x23bc13988f1119a 0x10e154807c8067) (w 0x7ec18287b11df1 0x1ab417c82c5132e 0x4cc0058c1d0f16 0x23a026cdcf0052)))) (q (q (q (w 0x175412a828d02ca 0x11ec35286ad1742 0xc7417d840f009a 0x4347668c57078e) (w 0x174a026c00b0052 0x11b2027c6a50d5a 0x39c046408f8896 0x143c28183c70762)) (q (w 0x1c7c49385750af6 0xa418e8511124a 0x237a06dcecd0016 0x289429a81af00fa) (w 0x1f60868f7d17be 0xbec20786ad0111 0x1f43c4831d0016 0x3fc014800b08f6))) (q (q (w 0x1f61f98c57001e 0x103c026835506f1 0x4c4073807d009e 0x3fc1e3808f0142) (w 0x315c01980db001e 0xa4099800b05f6 0x140c766831d09b2 0x15fc2bd85130a1e)) (q (w 0x1c7c49386b70aea 0x3132026c511124a 0xb545d08d9f04aa 0x2c17d800f1d42) (w 0x3f82027c5e90b26 0x2a1c0278f390762 0x48c573846f1a5e 0x15fc02685930bd2)))))) (q (q (q (q (q (w 0xc7400582fb0e3e 0x144428785031d9a 0x192c0728926809b 0x2494014800b0c56) (w 0x2f7c765404f9bea 0x232044c42b00fb 0x1adc01980890106 0xa400582fb124e)) (q (w 0xec40278df5124a 0x130420481a28107 0x174404683370afa 0x13c1d880830fe6) (w 0x6b459c408389b2 0x87c26085db14d2 0x1a8c35a82f906aa 0x11ec2d483590d3e))) (q (q (w 0xbec58f85d10e1a 0x13c35989250016 0x315c00780ff063a 0x1f2027cecd1bea) (w 0xcc044858b0392 0xbec02789270d6e 0x3b3418e80290016 0x249a019cdf5124a)) (q (w 0xcc294854b00aa 0x1364014800b0106 0x143c2818ecd063a 0x315c28889250a26) (w 0x140c1e3804d1bea 0x3b1c49b40338a1e 0x13e0b48028809b 0x142428d80310099)))) (q (q (q (w 0xa4019804f00e2 0xcc48e4031863a 0x11bc1778d9e809f 0x1b843738d810b5e) (w 0x3fe202ac5e90b26 0x1b34638844d07d6 0x1f62c981ed05de 0x20e01484391249)) (q (w 0x1f42d785fb1246 0x362402a85e90b26 0xcc3958525009e 0x239c0188df500aa) (w 0xbbc0ae4031863a 0x19c46bf8ff904ae 0x179c2c985ed0c86 0x13c6c480f0809f))) (q (q (w 0x149426c80290016 0x2a02ac71d124e 0x23ca03ec02901e2 0x6ec07b815b144a) (w 0x1c74493805500fa 0xc42f684e31be2 0xa400e803309b2 0xc600588f9063a)) (q (w 0xeb40c585292111 0x56c47983c70d6e 0x6ec1b080f7009a 0x17b418e800b0052) (w 0x1566f8871d124e 0x2d5c79c8027001d 0x21c3c5847b0d4a 0x6b40db88a9085a))))) (q (q (q (q (w 0xf1c512864105f6 0x136462b8055124a 0x17b400580290066 0x9e6f8871d124e) (w 0x24746c48641009d 0x9e0198df1004e 0x2b9c39583671a5d 0x13e2c985e91bea)) (q (w 0x11ec01a84cb05f1 0x349c34f86a51a62 0x1acc39584cf0c96 0xf1c356805581fa) (w 0x142c28e8027009e 0x1f6019851f01fa 0xbe40bd8183114d 0x90435086a30b52))) (q (q (w 0x9c02783c700aa 0x147c285851d01fa 0x16a417c40898066 0x1574386899d0d46) (w 0x192c02a80891792 0x9c02783c700fa 0x147c285851d01fa 0x6ec07940558066)) (q (w 0x13448e807d821a 0x249c24880290016 0x9c02783c700aa 0x147c07e850b0a3a) (w 0x7426c80330062 0x239a00ec8f9063a 0x2474240802782b6 0x23e4013891c8063)))) (q (q (q (w 0x23e418e85e90902 0x1e4402c40338052 0x6ec03d8332809f 0x15648f89231232) (w 0xcc02688e7123a 0x7447c831d0052 0x300467940338bd2 0x3a144b44059953e)) (q (w 0x25f443685391eca 0x1e543ce89871986 0x226154810d0f2e 0x2d3c4fe81151f51) (w 0x25f47b28804811b 0x1dbc3b689871986 0x80404680c50282 0x16421f8f950476))) (q (q (w 0x43546fc408d821a 0x249a047c71f12e2 0x23454d808f1cbe 0x249411f8b950112) (w 0x248c48c82a900f6 0xa400e85b7123e 0x15842f485dd0016 0x3c142c5408f8066)) (q (w 0x25c2050c1cf16ba 0x160a06dc43b0a2e 0x151c05080db210a 0x249a06dc71f0166) (w 0x2c11f80db0a72 0x36e491891f0052 0x1a845438d57078d 0x11d4392834b14c6)))))))) (q (q (q (q (q (q (q (w 0x8a4300880c81cb 0x1d242cc813d0606 0x33cc2a483d90206 0x25fc4b78aeb0ee2) (w 0x2c143e687cf0fa2 0xd8407288d3035e 0x247c014800b124e 0x11d439289230552)) (q (w 0x151c769909a81cb 0x1c9423a80e50fb2 0x246c48c80db124a 0x1c4c3268d6081b7) (w 0x39e21890a081cb 0x23c2f485dd01b5 0x239c01988f9003a 0x423a019c8f9063a))) (q (q (w 0x23e2c986270d12 0xe0c1e4852f1eb5 0x26dc0c089e1152e 0x10fc2cb808f1b36) (w 0x6ec27482a9021a 0x248c48d891900aa 0xbec0148925123a 0x7401988e70016)) (q (w 0x246202ac8f9063a 0x27a4493891b2102 0x2c0148055014e 0x10a02ac01d0066) (w 0x43441985370a6a 0x249c491891b06c2 0x15418b908d124a 0x2c18e802911ce)))) (q (q (q (w 0x2472021c8f90066 0xa46e7815b01b6 0x128202ac31d11ce 0x2f8c04140a7a01e) (w 0x17ec71782670056 0xb542d78857001e 0x125c3668ee303da 0x164c693892311ce)) (q (w 0x10dc42b40838766 0x436c62d80db83e2 0x2fc4053808301df 0x3db431587051ade) (w 0xd9c69384e90376 0xbec014872b123a 0xaa449286b30016 0x164c18e88e71246))) (q (q (w 0x249c1b08fa281e3 0x39c08c40f38016 0xa341838ef90206 0x18ac2ea8ba103f6) (w 0x26ec57585490df6 0x3cc3e687d112fe 0xd8472c88d3210a 0x2e449382930d6e)) (q (w 0x246409980f1211a 0x239c49182a9124a 0xa424080550b26 0x2e600582fb063a) (w 0x18cc32d8f010da9 0x261c37d905116da 0x3cc3e687cf1376 0x2c49386b706c2))))) (q (q (q (q (w 0x246447389230552 0xd9c07740e7924a 0x2a6c5f88bdc81df 0x29c07781030106) (w 0x24747b687050376 0x39c38f83671a4e 0x249402a85930172 0xa447389231232)) (q (w 0x1acc00582fb063a 0x23e4019801d0902 0x18cc72240838086 0x152053cd1d178e) (w 0x23e40218481003a 0x2c547548ae28087 0x27dc2998c6f1992 0x1f541b9897f0ee2))) (q (q (w 0x3d8c31587cd0fa2 0x6ec1548d8918d2 0x248c48c891d06c2 0x156005802911ce) (w 0x1bfc7b182a11f9d 0x1dd44dd87d506ca 0x2e60dd83610eda 0x27a449380550085)) (q (w 0xcc35980830e4a 0xce47c831d003a 0x249402685c31239 0xffc24a404391f2) (w 0x3b340188042809b 0x249c18e802909c6 0x23e40198df10e3a 0x7c43f440318016)))) (q (q (q (w 0x37c46c486711afe 0x352445440438a52 0x42940158103032a 0x215c72886810d06) (w 0x1fa40f880db0b5e 0x23b429490110b26 0xa4766804306c2 0x249c005831d0bda)) (q (w 0x40ba021cdf10e3a 0x64c0078ee51712 0x40c650408382c6 0x27dc2b6808318b6) (w 0x225415387c30eee 0x6ec37f8373112e 0xe641f290a506c2 0x23a45a388f28107))) (q (q (w 0xbdc17982570106 0x19c46c08d7f03e2 0x18ac33d86430cf2 0x138c021809d1b12) (w 0x249c18e80290bda 0x164c0058df10e3a 0xbdc13440438bce 0x18ac33881471afe)) (q (w 0x2c01485c31b12 0x17b46f8871d124e 0x23e40188043124a 0x20e01984e3003a) (w 0x23646e08ac104d1 0x43404580bd073e 0x20c49b892b11da 0xc42c98043124a)))))) (q (q (q (q (q (w 0x138c6f8871d124e 0x7401985ed1d9a 0x23e4014800b063a 0xc1c8628d9c803b) (w 0x225c44887c3102a 0xa408683611be6 0x31ec44b40318016 0x4341b08df30062)) (q (w 0x622018c00b0052 0x51a019c1c3210a 0x95c83180330062 0x2c31586410c86) (w 0x3a8c49386b70bce 0xa409984b91582 0x23e42c985e9003a 0xbec87685768063))) (q (q (w 0x1ca42f485930016 0x16bc74f88568067 0x3a84018800905e6 0xc7468789250066) (w 0x23e400582fb0e52 0x4cc25c85e90b26 0x52a018c01d0052 0xa4a019c5e90b26)) (q (w 0xbbc6cf8fcb11f6 0xf0c22b803303da 0xc74750800d011e 0x2c17d85e90b26) (w 0x145417986f08087 0x34a2041cb070c3a 0x23e42286ed0c9e 0x23c28286e52151)))) (q (q (q (w 0x215c6c082ef05e6 0x10c74a80830732 0xbec750800d0012 0xc742f485930016) (w 0x10c73986268087 0x2c17d831d0d5e 0x4cc25c85e911f2 0xa8c018801d0052)) (q (w 0xa8c00e4031803a 0x206c43684888087 0x413c09d87ef0f22 0x16c154843f021a) (w 0xb3c0ab80ae8107 0x20145be877d1026 0x13cc270881f0f3e 0x29e2047c43f021a))) (q (q (w 0x21e45e08bc30452 0xfe47d4808e813b 0x261c43382d91f42 0x13844028813102e) (w 0x16c041809d09e6 0xaa40448059011a 0x10fc08685fd0bca 0x1f0c63785bc80b3)) (q (w 0x10fc6f98c47112e 0x87a041c3610d6e 0x3cec77f803704ee 0x2e6c3e690cb1b9a) (w 0xc1c3dd897f130e 0x16dc31585d903f6 0x14dc1b086b705f6 0x225a044c39f0a6a))))) (q (q (q (q (w 0x2246f98083104e 0x4cc25c40838116 0x226021801d0052 0x239c0af80591245) (w 0x1f0c4f8827f1926 0x3df44b4881b1026 0x162045c43f021a 0x248c5ca8b6720b6)) (q (w 0x16dc005802911f2 0x1adc1b0808280b3 0x17b418e88e702be 0x16dc04580590cb2) (w 0xa4005810d11f2 0x352c49240599236 0x22448f80590107 0x249a018c0430062))) (q (q (w 0x2c1ac8361091a 0x364c01889188087 0x3b9c4564031803a 0x14ac26f8d9880b3) (w 0x1db40b5813e8113 0x2394038408b8f9a 0x14a473d8abc811b 0x249c55d8c8506b2)) (q (w 0x129c48d808d02a2 0xc40dd800b1232 0x248c5bc85ed0052 0x9c014408d803a) (w 0x28b2013c03111f2 0x36242f38c370c86 0x1c8c18e80270b26 0x23e403d89230bda)))) (q (q (q (w 0x1662047c08d0062 0x1e43d0897f1dda 0xf42b883cb0eda 0x203c40d883708c2) (w 0x14bc64288f10f22 0x249c01d80d50a52 0x42046cd8c17204a 0x13a42db810d087e)) (q (w 0x249401481bb0016 0xf6018808d011e 0x9c2c98ea31a6d 0xa40dd800b09d2) (w 0xc4046808f124a 0x23e418e803d1246 0x2a5c0278014807b 0x16dc27481bb0302))) (q (q (w 0xc401e86d10cb2 0x2c014810d0902 0x5402488e8802b 0x434018803d0b6e) (w 0x239a00ac00b0052 0x16dc00a84590092 0xa40868031007a 0xa401885c30016)) (q (w 0x5647c831d0016 0x234c48c81b11bdd 0x165c014803d11ce 0x11747968b79004e) (w 0x126018801d002a 0x335c58a8cc91861 0x3bb47b187d10ee2 0x20c2027c1bb0f42))))))) (q (q (q (q (q (q (w 0x3aa420f86031c86 0x203c3eb8f6280f3 0x1e43d0804f1dda 0x239c0dd82a9152e) (w 0x165c0058029007a 0x2de40138d890c56 0x3e5a027c0150062 0x1e658a8cc9209e)) (q (w 0x1f74331838f1715 0x74c3ae82350472 0xf1c141803300fe 0xc1c1cf840d008a) (w 0x42402d82011686 0x2c17d80370002 0x36242f485930b2e 0x545bc88e7004e))) (q (q (w 0x1ae422084bb0776 0x42c43cb87bb009e 0xc401e8029105a 0x31406a872e8003) (w 0x2ac2022d0bb006f 0x36aa03fc7a506be 0x1fc39d808d820a 0x95c3268926811f)) (q (w 0x18ac005832506ca 0x23c02e8024813b 0x42c403f875b00de 0x1fc7ef81d30776) (w 0x16bc1c381ed013a 0x3d942fd86051b02 0x1144058a51110e 0x1dbc416888f0002)))) (q (q (q (w 0xa401e88f90f9e 0x17a42c985970016 0x59c01880271b12 0x545bc88e70092) (w 0x602784410776 0x261c1168d831ec9 0xc4027800113e2 0x600a8b79004e)) (q (w 0x545bc8581004d 0x944168a28804b 0xf401480010836 0x5423584e90062) (w 0x9a000c031003a 0xf1a00ac5f10bd2 0x2ba412b8d33066a 0x15449383670c9a))) (q (q (w 0x9c2c98d891d2a 0x1964018856111f2 0x249403d8015007a 0x23e418e800108b2) (w 0x4492807b1236 0x40f46998b64802b 0x1c47f9836715d2 0x23e409986c30972)) (q (w 0xec49384810ac2 0x7400a846b0062 0x249449387170052 0x54235807d0002) (w 0xc400e80290016 0x2f2c4158660802b 0x14c458e89a50376 0x1e47604025821a))))) (q (q (q (q (w 0x2e41b985331a3a 0x18ac0dd83610552 0x9c47384e71b12 0xa4005802508d6) (w 0xc401e8015003a 0x134a00ec8f9063a 0x249400e89270e2e 0x23e4000801509b2)) (q (w 0x561ac8f0e8003 0xb1c014801d8c76 0xbfa012c00b0002 0x15b2013c6c30e2e) (w 0x2c3c18784eb1682 0x192c0128529004e 0xa40dd80010c9a 0x9400a84cc804b))) (q (q (w 0x400582c70376 0x7200ac7170052 0xb1c00a81bb0ab6 0x4dc235845d0016) (w 0xa4099800105be 0xb7c0cc401d924e 0xa8c01481330002 0xd84787401d803a)) (q (w 0xc616380258376 0x416f813708d6 0x7400580290266 0x2cfa00ec4ab123a) (w 0x74189403d86c2 0xb7c01481330da2 0x42f43dd401d8002 0x11601480010016)))) (q (q (q (w 0x1dc44fb8ec118cd 0x1f443ea853313e2 0xa0458283730f9e 0x424789873f04f2) (w 0xd847068aaf18de 0x16dc79484490376 0x24e400580d7058e 0x4cc00082df026e)) (q (w 0xd841bf40498052 0x422c007404f8376 0x246c00e844b1b46 0x4cc00082df026e) (w 0x147c00e8ad30052 0xbec3cd86b280ab 0xb7c01481330016 0x2462037c01d0002))) (q (q (w 0x3f34469405580aa 0x1bc38b892706c2 0x2c014800100aa 0xd847e6800080ab) (w 0x249a038c0290016 0xb1c2f489e9004a 0x154000801d0016 0x1f3c02740258052)) (q (w 0x1540228049146a 0x249c014800b004a 0x5602a8459002a 0x312439f8c4f014d) (w 0x4146348ba70712 0x1a4c4f340458212 0x1fa452187ad0a52 0xb1c00881e30892)))))) (q (q (q (q (q (w 0x29c2738a4c8023 0x44624873f189e 0x31a406b891f008a 0xd844c28109020a) (w 0x1c5c49389230376 0x138c000800b00de 0x940148055003a 0x43040374011802a)) (q (w 0x6bc06340118022 0x1adc74c8e0c802b 0x1df41958a7e803b 0x4140848013000e) (w 0x51409f8a7102de 0x13c43da87750f0a 0x33c00582c7138a 0x9601481b10002))) (q (q (w 0x3faa022c0111249 0x27143da8775019e 0xa40058001058e 0x17c7898b0a8093) (w 0x564130824d0652 0x5bc0b887590ef6 0x33c08481391892 0x1ed43c287ad12fe)) (q (w 0x37471982c7138a 0x1a4c22084430032 0x16dc27a8a3f08d2 0x1ed45288775019e) (w 0x2c00082c7138a 0x249402489190052 0x351484f40498022 0x13e2a4844b150e)))) (q (q (q (w 0x401480150015 0x249c3cd908c802b 0xb7c09982fb002a 0x2474014800b0002) (w 0x24da00ac011124a 0x12400a84b1094e 0x44012893e802b 0x33446ed4055802a)) (q (w 0x40058e670206 0x1c40148011004a 0x56024801500aa 0x112c253849100d1) (w 0x45db8028804b 0xfac2634049808a 0x2c469783c71ff2 0x112c0d38e9b001e))) (q (q (w 0x8542f48593094e 0xbec19180491232 0x2c00082df0266 0x9410340558052) (w 0x2c1b0892711a6 0x346446f4069894e 0x236c68189270bfa 0x240128a250dba)) (q (w 0x261c4178d3109b2 0x3ec459f87cf017e 0x2464253844b00d2 0xb1c02481bb00aa) (w 0x158400880290016 0x960008015008a 0x248a024c4ab1d99 0x1561b080d7148a))))) (q (q (q (q (w 0x2cdc44481352199 0x24c42fe8a45194e 0x1241b08055125a 0x2494014800b0d6e) (w 0x2462024c0010022 0xd640d680559e1e 0xf6c84280e50b0e 0x249c38f85470166)) (q (w 0x2c00082c70092 0x13c46984ab0052 0x3a024c91d0956 0x12ac2c98e051dea) (w 0x3864444404f8bd2 0x17ec3e386d703f6 0x215c01985af0056 0x2c163804f03d6))) (q (q (w 0x37d42c980010022 0x134449386b70956 0x12448e83230bd2 0x2c17d8025124a) (w 0x416f80290266 0x5648d80150022 0x423449383611bd9 0x43400082c70962)) (q (w 0x17c40058029002a 0x26644c0827e804b 0x4012891901ae 0x9600a80290016) (w 0xa40998c7f0015 0xae112800105be 0x239c012803b1239 0x9601480150056)))) (q (q (q (w 0x38f400e865f1585 0xae35b810d1de2 0x234c019d0b5124d 0x6cc0d7802b1232) (w 0x2c2db80f9123a 0x9400a80010052 0x1b5a008c011124a 0x170c005402584be)) (q (w 0xae02280150052 0x1ca473781b31231 0xac491891d0bda 0x4014800b0b6e) (w 0xae4938011002a 0xcf401d80d709f9 0x17b438e80430646 0x54008802b1246))) (q (q (w 0xa4099800105be 0x2462000c00b05f6 0xc12005c71f1cde 0x1eb44bf81b319aa) (w 0x4341638979159e 0xc7447c800b0023 0x2c268891a8017 0xc8445d8319120e)) (q (w 0x308c42489248017 0x153c4bf88890c76 0xb9c1ac87ad0f6e 0x42d446980cf067a) (w 0xc7408688f9058e 0xa1448c83211176 0x247c2fb89230e3e 0x2c18c89070bea))))))))) (q (q (q (q (q (q (q (q (w 0x1c446a08712802b 0xa62a384ab0e3e 0x28445181b700a9 0x1c7c7e688d3216a) (w 0x42ac16385470956 0xa41ac8319120e 0x2c00a891b16f2 0xf042038b1a8017)) (q (w 0x5684b8e170e1a 0x3292015c0230e9d 0x10e7d6803b937a 0x246a022c5491271) (w 0x1f0c71e80498a92 0x23e41b086ff112e 0xc8418e89071176 0x248c493862d0632))) (q (q (w 0x14a400580011242 0x15635b8b4c809f 0x13c39485f71cdd 0x23e40088048809f) (w 0x22ec18c831d120e 0x12602789190642 0x83418c85b9120d 0x15844e980011242)) (q (w 0x246c03d89250d6e 0x249c25889190956 0x4447c404f8016 0x4618c831d120e) (w 0x96c7dd40699232 0x3cfc6cb86670fce 0x26ec4208867197e 0x21f444188851a12)))) (q (q (q (w 0x3dec2c7902d1386 0x1adc2ef85fd0c5a 0x32fc3ef881e80df 0x1bc27983a907f6) (w 0x3dec825862d0bbe 0x1ca43928923124a 0x4490858f0ac2 0x10c1fd849480e3)) (q (w 0x1bc82584e109e6 0x424c469406f9246 0xc6448383611f9a 0x1242b0806f124a) (w 0x1c45bc80011242 0x1a4027800b124e 0x1a448d8f031232 0x3dcc4924069a156))) (q (q (w 0x38ac35989230e4a 0xc7400888f91236 0xc6448383211176 0x2464034891f0bea) (w 0x2c49380011242 0x17dc7004011809e 0x44908f731246 0x241c18e88f9009e)) (q (w 0x1a600589270632 0x25fc49187cd1eb1 0xf1c4518e3d0852 0x427c71c8f051236) (w 0x1c94288867d0b06 0x241c47c8069124a 0x249c0248319063a 0x2e008804f0016))))) (q (q (q (q (w 0x42aa008c5eb120d 0x144c076400b8016 0x114c092849c8093 0x1a61b08fd8809f) (w 0x167a01ec2c70079 0x2ccc2ef862d0b1e 0x1be4898911121e 0x270c43e841f20d5)) (q (w 0x18b42fe85df15ee 0x1af2038c6b70b1e 0x1c427685630cca 0x177c2c78fad1f22) (w 0x1c631685fd0d6e 0xa9430081e11021 0x1f6101823680f3 0x4222047cd2f08ed))) (q (q (w 0x425a04ec4ab2042 0x40b2050c0010a82 0x131a038c071137a 0x278a053cb6b1a5e) (w 0x103456e40af8d26 0x3512058c55712f6 0x2ce2c5858d0a96 0x2cc2148d451491)) (q (w 0x3fc45d140b3a066 0x2f607e88f88173 0x296a06dc5451e65 0x38b438740dd885e) (w 0x156c69a40e58c8e 0xb2413d896081cf 0x13747d883850d36 0x25f43ea82e719f2)))) (q (q (q (w 0x1db43ba8a351836 0x306a077c1bb0ede 0x3c63b780ef09da 0x3ce20f86031311) (w 0x2de1e28551016d 0x3be0dd80ef0289 0x3de35c84dd15e5 0x1cb207cc71d1b95)) (q (w 0x3f616d81a51c76 0x1cea08ac3751f71 0x5c408481050026 0x1e1c671813f028a) (w 0x4660d787d70eee 0xdfc14f832906d1 0x1f5c54b81191012 0x4660d7878702de))) (q (q (w 0xb72091c34711f1 0xbe447c413185be 0x40616f8100826f 0x23e209dc2f511f1) (w 0xb7c1a740ff81fe 0x5060f688f8827b 0x7e20a3c2df03e5 0xb7c08e414985be)) (q (w 0x52e17988f8823b 0x23e20a7c34b11f1 0x3ac47c415195d2 0x55e68a88f881d7) (w 0x23e20adc59b11f1 0x320c47c415d9cc2 0x58e16f881c82bf 0x22da0b2cd0b11f1)))))) (q (q (q (q (q (w 0x1f2447c416985be 0x5b63cc88f882d7 0x3b6a0bcc2df10d5 0x1b0447c417b85be) (w 0x61e16f89fe8307 0x23e20c4c2df1b89 0xb7c657418b9af6 0x64e16f8d64831f)) (q (w 0x2b320cacc8f11f1 0x6400b84650d36 0x676000892e8333 0x1adc37d804d12cd) (w 0x1a3c1ee85b4809b 0x41439d41a38c26 0x6963eb802e820b 0x24ea0d3c2a917ed))) (q (q (w 0x2a620d5c19d00f6 0xe2424941bf8ff6 0x261c7b290af1446 0x112c04741c58bfa) (w 0x156c7b541d1894a 0x3ce27680f283a7 0x78e2a0850710a5 0x1f444be87710135)) (q (w 0x104c725409b8f9a 0x6d43d08bc70136 0x26e27784df0a62 0xc9c5be8c971345) (w 0x31541ae8fbb1772 0x41d47258ce51c6e 0x14c40da809b1396 0x7ae06089a28137)))) (q (q (q (w 0xe320f6c6931521 0x13947aa41f187a6 0x7de0e18eea83e7 0x7e636485510e19) (w 0x36445c18e151ddd 0x81e2a38e4c8403 0x222a106ca5108d1 0x3aba109ca3513e2)) (q (w 0x8561e083c50a4e 0x58210dc2031cc9 0x3cfa10fc2390032 0x386c7e1403b8076) (w 0xd84114c84d0d2a 0x21344278fc2845b 0xd84593862d0f7e 0x8d610190b6845f))) (q (q (w 0x8de274857316fd 0x1bac52e8241161d 0x1a1a11cc6c30dd2 0x8c211fc4cd0512) (w 0xb1c79481610042 0x8c614d90468043 0xf1a120c4f11835 0x14c5e74249889a)) (q (w 0x18540a085b4849b 0x25f44dd8a0084b7 0x986620866c84bf 0x1dc466d80c11bc5) (w 0x378c1938f5c8183 0x295c42c848484c7 0x14bc31783a112fa 0x15b44ea816e84cf))))) (q (q (q (q (w 0x14c4316825e84d3 0x9ae81983c684bf 0x29a138c141026d 0x65c04e42738162) (w 0x1ff44448b6c813b 0x3ffa13bc6b70f6e 0x35c01f427986c6 0x2a5468083b6807f)) (q (w 0x36ec61d427f8956 0xa06350849b0b06 0x9fe00083c504fd 0x2e2141cde5218d) (w 0x167441440b987ee 0x261c27486dd1cee 0x4de05f8136850b 0x37440738b0f1a0d))) (q (q (w 0x24c04a83848513 0x10fc0688bac8127 0x19a04acfc109ea 0x1c5c8328c351b1e) (w 0x145451b40d18002 0x3862a680e08517 0x2482146ccff0b8d 0x246400588e721b2)) (q (w 0x5a445e400b8002 0x3b246c5428f9e5e 0xa462888cb70dda 0x1b0c32981630dd9) (w 0xa5e75f8c988527 0xdb4328864b0ca5 0x1cec1fe429b9cf2 0x85c85942ab9e2e)))) (q (q (q (w 0x26ec0894217825e 0x1b62089c62d14ae 0x1ae47e842bf9326 0xc444ce849c8583) (w 0xb3e38f84ab0a8e 0xb3c1889027185d 0x1e52167c0010956 0x4e444942d38226)) (q (w 0x34c02e8e9685ab 0x1e7434e82aa85af 0xe3a16cc7d70eee 0x139c5218b290702) (w 0xa84119822b0fc6 0xb2c056844306ba 0xdfc1c283fd18e6 0x3a5c02d82d70556))) (q (q (w 0x27dc52887ad14ae 0x1dd409f8a350f9e 0x8ae0dd82ed0f6a 0xa0a0a5c14b17ad) (w 0x6944364233870e 0x6961548e411342 0xdcc7dd81d50455 0x69420d85630f42)) (q (w 0xaa42f184e709b6 0x69606b862d0376 0x3752057c0af17f5 0x1f3c3e889f10ee2) (w 0x107c20d80af005e 0x148409e402f9ade 0x94412a8027078e 0x3b7c836863b1f72))))))) (q (q (q (q (q (q (w 0x9e38b86c30002 0x25e41c3820d0f69 0x35c4d840af8b6a 0x1665f88058827b) (w 0x83648c84eb11a5 0x3f0212acd1f1911 0x35dc0b542839ef2 0x35aa16dc90302ba)) (q (w 0x46e25780010236 0x368216ec8730dd1 0xafe51a8987057e 0xe141ae82a10f4d) (w 0x3eca16fce3706fe 0x26ec02642e5803e 0x331c50888c0809b 0x22640dd88a885df))) (q (q (w 0x6dc0de88c085e3 0xa2e393828a837b 0x402179c7211c51 0x40623d84770a3e) (w 0xeba050c71f0141 0x6f417842f58ab2 0xbc60008b96837b 0x3c6a17bc0010f19)) (q (w 0x72407042f98bbe 0xbf60008e1681c3 0x3f0217fc1751f81 0x60c0af43039736) (w 0x7fe2f181fe8307 0x8c2185c72121bd 0x1c6c0b642318bc6 0x2ee26e80ba82db)))) (q (q (q (w 0x6320e5c1cb0745 0x1c6411f418d8846 0xc360ec85ee847f 0x217a0ccc0d50331) (w 0x17dc473430f858e 0xad615a88e68627 0x239a15bc2b711cd 0xc64473431d8bea)) (q (w 0xaee15d88e68633 0x239a158c2b111cd 0x91447342af855e 0x79e0f388e6848b) (w 0x239a18fcb7911cd 0x8941104247848e 0x51e11281468443 0xaf20a4c2250291))) (q (q (w 0x8942fc42bd844a 0x61611281848643 0x16b42d8826d028d 0xaaa112c65d1476) (w 0x9b63e7876f064e 0x367465183cb1db1 0x203c40d88370506 0x41fc3c880c501aa)) (q (w 0x6ec0868d9b087e 0xadc0f382468507 0xd7c5cc8c5e848f 0xef46658d748647) (w 0xe4003877d02b2 0x107403643258156 0xc9468e824b0ad6 0x36b459683d71862))))) (q (q (q (q (w 0x25e43ab87b514a2 0xe462c8a1916fa 0x2d04109876f028a 0x25e2036c0ab01ae) (w 0x1b462c817113b2 0x84c3b781450072 0x119a036c0ab01ae 0x6400982e30d36)) (q (w 0x27ac5644013802e 0x1b40b787830986 0x84c3b781450026 0x13a436e401781ae) (w 0x1b65498ce28033 0x380a055c7190fd9 0x9fc1e3416f8626 0x12ac3948e8f16aa))) (q (q (w 0x36e25580da8497 0x882171c5491251 0xd8480a42218102 0x1acc1908a3a864b) (w 0x3ec50e43298002 0x1e847a4830e81f7 0x1ae4301830f978e 0xc32195c6d90dba)) (q (w 0xe4423f430d86b6 0xc3403e43338a3a 0x2e7c1808ee1199a 0xb1c3d687b312fe) (w 0x112c139407d8406 0x18ac34c8bba84e7 0x25fc52b86f51912 0x359c6c243018406)))) (q (q (q (w 0x379c0c783b6861b 0xe5c3d743358782 0xce612a8f3c866f 0x26ec6b68cfd1f79) (w 0xd063ca823a8677 0xe7c29489dd1931 0xc4a1a1cd851bb6 0x85a1a2cf0b030a)) (q (w 0xf9c0c781e91e56 0x404698839b07ca 0x17cc225800d0012 0xc32080c7231e16) (w 0x1404486430d8896 0x12c6c2405380a6 0x42258d690097 0x11e023804a868f))) (q (q (w 0x12e2f18fc50681 0xaa42f182d30475 0x9de316827685a7 0xa846888eed1f1d) (w 0xd8c31c8c1e8683 0x140618e808697 0xb2c7b08874800b 0x182427086d31bbe)) (q (w 0x210c52887c508c6 0x1eb43d987b514ae 0x292c17683890716 0x10fc2c785e103b6) (w 0x76455a434f9f82 0x3e645d8405d80ba 0xdf43e689bb0226 0x18b42f182a91f76)))))) (q (q (q (q (q (w 0x8f409c82aa8227 0x28d45cf87750f9e 0x7547fd87b30f6a 0x178c02e873b0226) (w 0x80c11741138552 0x7842d041398bc6 0x7863048a7d0c12 0x3921aac5311f39)) (q (w 0x30e4374815107be 0x21c2072c6c30c2e 0xaf434543578a8a 0x3e0a15ec6571d12) (w 0xd40a343659d76 0x7bc1ca85b2806b 0x186c34541ef8c42 0x2141104367885e))) (q (q (w 0x2d547cf826a8443 0x38847ea426b894a 0x187c0f385ae86d3 0x156c1ba871486d7) (w 0x67e0cf83be86db 0x1a8470f8d2b0935 0x241a1b9c7110e26 0x33e46764377999e)) (q (w 0x47608e827486f3 0xf1a13ac3a50b81 0x401c03a437b81ba 0x1aec166832c80eb) (w 0x1ea43bc824f02aa 0x14341b24155855a 0x2ac21383c70aa2 0x9d2055c7191976)))) (q (q (q (w 0x30943488d750c5e 0xb0436e86d90c06 0x93e4c384e91cee 0x1c6407281f9078d) (w 0x88404840e59976 0xdb471f81a916c6 0xe7c1804091825a 0x6a624e84a10d42)) (q (w 0x1c52048c3750121 0x2a647d181ad06b2 0x48e091827083f3 0x327a048c1c10121) (w 0x3cec78f422189da 0x9c620d841f189e 0x9d67418cc10031 0x351a0f7c1ef001d))) (q (q (w 0xb1c57742ad87aa 0x2e4433e837a8583 0xab2166c5470e42 0x13a400c8e77195a) (w 0x2ac46d4019930e 0x191c0a840ab92a2 0x232072cb7501ca 0x3fd2046c73b1fbe)) (q (w 0xde46d541518682 0xab60dd82c7199a 0x101c1b782b516a5 0x385c388870d010e) (w 0x395c02884a2810f 0x392480380a480a3 0xaec7248f1d0382 0xb14727839c814b))))) (q (q (q (q (w 0x5dc3b083c6856b 0x2145d281a10ab2 0x4b4587834d06e2 0x2cfa0bbcb010382) (w 0x33ac03341a18592 0x33e477642bb922e 0x1f5c3bb87b7011a 0xb262ad8066858b)) (q (w 0xc064938a8300cd 0xfa052c1c10149 0xf41b0837f0ece 0xbb47f790ac807f) (w 0xf1a196ca3514be 0x1a1c34f86491ed2 0xfc48343658d1e 0xc04018874286db))) (q (q (w 0xc0618c890709b2 0x1c8c189846b0d65 0x19a1b8c3010902 0x24621a4c9350692) (w 0x271c49343018602 0x31e4493437987ce 0xde684f84c706f2 0x8721bdc2c91195)) (q (w 0x248448f834306c2 0x129c00083910256 0x14042058d3886fb 0xc6449089070c5a) (w 0x129c225800106fa 0x129c0c8892306f2 0xdc4180909f098e 0x1544752437189b2)))) (q (q (q (w 0xde665d89c700ce 0x31e4149862302f1 0x271c03389df0e2e 0x3c2a0bcc3790002) (w 0x63c186437d8626 0xf4483417b82f6 0x368c51d817a831f 0xc0422584a7105e)) (q (w 0xc0626c83710002 0x6f4541803d00dd 0x91418c817d00b2 0x36145a58c0f1f0e) (w 0x154c095872b1a5e 0x26bc023855b0ab2 0x427c000856101ea 0xe1c253844b1b46))) (q (q (w 0x11e41780bf098e 0x238c697804311b5 0x237c2ad85590aa6 0x131c000804711ba) (w 0x1364278909f0a52 0x7c7c54043924a 0x2be46d0835b054a 0x1edc7d88385199a)) (q (w 0x7e16387d70f86 0x10e18080430e99 0xb1c09e810500d9 0x10c492404781ae) (w 0x42402340438602 0x249a023c2c7027a 0x13a448c8313173a 0x6ec0c740438086)))))))) (q (q (q (q (q (w 0x223a02cc319017e 0x22e4036ca07057e 0x14a418c8a3b00b2 0x112c84f84a7105e) (w 0x136402189190d6e 0x10e180892509d2 0x1660ed8d2d02c1 0x223c37e406f923e)) (q (w 0x17842c7821903c2 0x2484493891f0d6e 0x156c2ac85531a5e 0x427c26384a70a52) (w 0x1445b141058002 0x3e4388883b0d42 0x1c740008375025a 0x13740828918827b))) (q (q (w 0x136402184e909da 0x237407a88c4820b 0x219c7fd826082fb 0xaa43e787d3146a) (w 0x178c1548838848b 0x219c3178e4084c3 0x9162f187d3048a 0x19c38b852118f1)) (q (w 0x449042a58d86 0x1c5c15282dc8603 0xdc6253844b0d86 0xa5a1a4c349124e) (w 0x247c14bc85d0d2a 0x129c0c28d95073e 0xe061c385291596 0x20bc25489af1246)))) (q (q (q (w 0x24941a4909f098e 0x243a1a4c91909b2 0xa5c56583838636 0xe1c84f85290272) (w 0x4846c2839f098e 0x368c41780e9001e 0x3a625384d90896 0x3a402c8acb129d)) (q (w 0x20bc6d1838702f6 0x112c84f84c7094e 0x13640bc89270002 0x3e647fd8a2281d3) (w 0x28d420d856304f2 0x1f343e782451376 0x137c0da8385151e 0x2dec46a82a909de))) (q (q (w 0x5e449380e91262 0x13645568349124a 0xc0400081050086 0x2f1c317866a81d3) (w 0x8141308f750ace 0x25bc3ce886317b6 0x139c26d8161108e 0x4862f182a908be)) (q (w 0x249a102c2c912a5 0x484102c205054a 0x244a090c92509b2 0xc6c2fd894f0b22) (w 0x257446389c7054a 0x249406b84d90242 0x4e436590548243 0x13ac46989230242))))) (q (q (q (q (w 0x22bc66880908243 0x257c0ed85e30fee 0x2322048cb13122a 0x448a80910636) (w 0xdea048c1211626 0xc6c15d42458756 0x13645898091048a 0x81449240918242)) (q (w 0x19fa048c4d90122 0xa942fd894f03b6 0x2444ad895d138e 0x22ea048c12109b2) (w 0x4e43658091034a 0x76c11540918122 0x234c04889228243 0x41402180e909d6))) (q (q (w 0xde449a40918602 0x2ac4a940e99266 0x3d42f9818500b2 0x20bc5a58387017e) (w 0x196439980e9098e 0xd42d640ab82ce 0xd66a8869f1c0e 0x382441e89bb0569)) (q (w 0x245442e8161025e 0xc942948387001e 0x131c2538da301da 0x24cc464844b213e) (w 0x644080834481d3 0xb2c0f8885c81db 0xb7c3f282ab1e2e 0x1f3c0ed81bb0d3a)))) (q (q (q (w 0x17844cd87970ede 0xc0404880ab155a 0x4be26c8043020a 0x22f20d2c1010321) (w 0x4bc2408f0d01da 0x2ab426c80ab01d2 0xc0402181050122 0x3a672389188157)) (q (w 0x131a055c4d90156 0x24cc4a8909f1596 0x692097c4d901db 0x4b453641a5894e) (w 0x27242f98d51050e 0x7a40c281a5125a 0x24432c812f0e46 0x2ac26c8043020a))) (w 0x6962f98f0a825f 0x12bc7238933125a 0x41426c80ab025e 0xab8122))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,231),(2,93089243672388033457577988),(3,220453289377796),(5,8301989651819329396761),(8,123709488275510),(9,227806658857675784396950544389),(10,348491517981192893463843736415967293112476),(11,21103462054624055964195945979027070999),(12,1032479775828391192233274359852),(14,4686036005152478371862),(15,1072090229976009589924976394265),(16,7261984144513478249273217291558953),(18,114859316620756203868667949),(19,9408979020254360879157),(20,1148546013185368254),(21,3320792278522472734757),(22,14228095063),(23,172882219972599778625799881978120167956500),(24,4685909890619016650777),(25,123709353599102),(26,42540427911505465924770335679953936425),(27,6896328780477671077391604264378374),(29,4686036006804967432254),(30,571987392802848788),(31,4685860351023115575328),(32,1134960438115999769),(33,968327252440162344),(34,1026944425064693846),(35,34155290598332923520425988),(36,1013428677709635731),(37,314470925933343347038734303240),(38,1022576860456615285018384236606),(39,122060287959187),(40,69521425950599287017889927),(41,304928894278285110605057369145272345296949),(42,572025879400939552),(44,3800484180133484503060),(46,31434026881047495534870533),(50,936832844864520327),(51,140204712902876),(52,571987392802848790),(54,4381527900318787949349497142173749),(55,8412179205760127148052),(56,314474553079777633937912463446),(57,4686035998008270110745),(58,596752993067486653897050923153),(60,4169459613248996679725),(61,16979255381),(62,93393688993309356171108393),(63,1000352269387086021770032259097),(65,14362312789),(67,42540468498608802787249108673230938152),(68,3579078225696647258134),(69,124522790793945286000713750),(70,1002816060207582233216747094020),(71,69219120722233432773116110),(72,1080982114579226677),(73,175927296401417),(74,391859900516638745),(76,1927609366165757972),(77,38386973859997372802899993),(78,77379554490086765551411351),(80,140203840512219),(82,8892312514568165326888),(83,9335083945472898539726),(85,7932807070169160122421),(86,12544200348019135275027),(87,39216931961709172784092775511541096468),(88,77380661434343326463181007),(89,77380661380305078804193440),(90,29319845686869884097708052),(91,1148544363515281623),(92,114859759342599132108431392),(93,4612172460519565484064),(94,117108525670452),(96,1042469140390452417533277610009),(99,4686035974915774218269),(100,8486204891529061244949),(102,2515249074903823188994761794166790),(104,631425893449080649251190112412),(109,1085491220020125903),(110,9335137992517187469517),(112,1153045214430617745),(113,77380587588826834210037913),(114,9408979020804116897844),(115,1153061708514386092),(116,990910126058840148),(117,118208037281844),(118,9298149923273457827924),(119,2535556245424212792756328995127304),(120,695760084810712847835352735764),(121,563012082338471968),(123,563003286044237856),(124,140203907473598),(125,999917329071710357),(126,557140121031258947366996328593),(127,117107988668468),(128,5132046382112735489060162640076853),(130,968342645871714357),(136,15975335279227283349542),(137,21103786600402419993749690267723776006),(138,140754602909879),(140,1072094159796652154646406832148),(141,14429659283),(142,623993112917222048522187145269),(144,2576121065840810928632724583555092),(145,8449410521610939695156),(147,118209782145156),(152,837769598262722613),(155,846774597486805013),(156,4685981958108659228713),(157,12684795956),(158,1148550411030552759),(160,125905692565556),(163,774709854475821097),(164,1026911433608568873),(165,9335137994715539218484),(167,139100905775156),(168,1000352277245385480323903832096),(169,1441214005917229081),(170,38091780371973020922808477511985705710570046636048),(171,1148557009375043636),(173,1139543210634485812),(174,9408924942419383951412),(175,1153060607123234868),(176,13134545706772720951337),(177,103915594154037),(178,9408979020803647176756),(180,702645110458195989),(181,1148513574035103796),(182,1148557008570163252),(183,132506252402728),(185,508960090381336593),(186,12987070831177568526368),(187,76473450389646659319734417),(188,9408979009258304798773),(189,4665489063924477301693457380704309),(190,8486461622547485261848),(192,32439284269078),(193,9335133490566223077428),(194,100065759109161),(195,626470203840308022588948545589),(196,534854479835226631924347887669),(197,8892375604550803234868),(198,62128917299217),(199,819724954726826004),(200,9335025397028340605062),(201,623994324093756107127457480757),(202,8117540287063797243956),(204,102770058244427991996243973),(205,31133308234798268361678855),(206,14227914836),(207,4169369527510876241969),(208,279255616047022100),(209,77380144830940816575168676),(210,139104396026072),(211,34155954712645874571542550),(212,68626567846555880484360726887426089001),(213,1139537163924963430),(217,3763527650937265365017),(220,1032508491654038717615017730089),(222,123155504037921),(223,37783101241478125596180500),(226,69288544861295081010345010651770241068),(229,65287787225962336526418065),(232,69219305198682468769243342),(233,1148536666665304217),(240,37783433336941040000999469),(241,9408924968811823866001),(242,1072086299454264667202719465478),(243,125905692565544),(244,9445872508950931685533),(245,3468379716619109343251),(246,563003286044172317),(247,9261296962028415631494),(249,21104030009139818044563183467112267805),(250,93393320049403090404974596),(251,9445818456959444689053),(252,6491002498155289278622993121943593),(255,13208377720165357707305),(256,9335137992516717682876),(259,77380661308242536896782496),(262,116558702321757),(263,89462466222551896017911816),(264,77380144799411767671398493),(265,1878051627853062164),(266,633901470742758149637293736092),(267,968374537145409671),(268,1032507282617142321776377110569),(269,38388006922706995309355049),(270,442408),(271,59156649663194098976360092661241380869),(272,12987070839973862809632),(273,126456656355462),(274,8560320698773868322948),(275,1950092727203307561),(276,38387453524891682654838822),(278,4685968447862754172966),(279,38387564205356124442370086),(280,13577312601638340780073),(281,59544282525911105870733337),(282,38387896273771601955577897),(283,314474552489405253586629599256),(284,1153061709319864477),(287,77078356138432274840223933),(288,15385147560757058314260),(289,4169419053360532922393),(291,72846340952451042572828712),(292,117112150016204),(293,1085491220154343584),(294,896320791733747847),(295,567650473512517738383430379170508000346116),(298,93997819861729392307134505),(301,8892375604548789968948),(303,124826276857168573766492182),(305,123622995624119417853706265),(307,124825760307802113252712527),(308,29319919527889374732828692),(309,9445818456958974992544),(310,1030004499290181335340216950802),(311,103916332499085),(312,56826788984659453991544679670487236612),(313,633902378470199078831204786389),(314,4650222623862814063106908793245410275606544388),(315,11400659863432239833175),(319,15101288663),(320,5192918373956085552022920720220375),(321,309516143240260355626199490585),(322,15385147562959034818613),(324,9445881522748665815197),(325,1139543211977056444),(326,7261652348774667575209982240800791),(327,954848893110493205),(328,77380587534781988810170556),(329,5192928284428276736200244093747253),(330,1026889442100944937),(333,77380661434356520065622188),(334,33853243727977340482306097),(337,14564384864),(341,6491064357975884660918532016586758),(342,3568541233080838833793659766636261339948023812),(343,97318524297256),(344,132503030849576),(345,129359232068292832569778208),(347,132503030833192),(348,132503634845841),(350,2854841154338435447385114712755921550065139753),(351,1032507282617525139290984996917),(352,1387138925357015081),(353,631425892784452860511542124566),(354,589385178120675124203551241384479768494084),(358,9408979020803848470743),(359,9408920465211928338615),(360,11843201538727830822919),(361,38387564200829983886983176),(362,108505778278833888451305481),(363,1955539539191291650053),(364,71947041395400895349816111510145146898),(365,631422265490741918531276832820),(366,5192923331761425220960975106777298),(369,1013432525932642388),(370,25388807397082652425232390),(372,3209972179399069605907),(375,123155772538913),(376,122060220833998),(377,77077913344507014826090704),(378,118761685901447),(379,10268491830),(380,13208377720165559361615),(382,9445881521099331322062),(383,12986944728738264948768),(384,102),(385,1878068120661958733),(388,8412152194057900466201),(389,9408924968811555643564),(390,8486475169637701173382),(391,1825632289472343629634677607071748),(393,16175145000),(395,139103792013528),(396,1499176),(398,15638241320),(399,426024),(400,1080992019110461481),(401,1012660643838465922468281524232),(403,10330568516987066195975),(404,1153053461304770713),(405,517249969199400696251725309579028420984836),(406,1032469196731246293508858159124),(407,77380661380305079206600861),(408,77380587521266241588404369),(409,8449581680390233628820),(410,4665489063319903932123921270374453),(411,8449581681490282053765),(412,257522661627091298389806456873),(413,8377170021390408568896684271919166),(414,3210012722242485690388),(415,7139717699650942798592492047482884),(416,14906365357681660993574),(417,4381532852986488014811211315847230),(418,9335137987566700265525),(419,972895731307430025),(421,1720444885033345071),(423,31133566489239490960629780),(424,1139528917520195732),(425,4685909891718528278550),(426,103367843513969610435272711),(427,77380144799410672119767247),(434,5192918377281037429373716636500143),(435,77380144857960215316136109),(436,77379554494590914934702240),(437,9335097462319832473640),(438,6715186847267657523232),(439,17114325164),(440,77078356133918778198761629),(441,77380661330763833635692734),(443,1153061709319692342),(444,1148557009375428823),(446,139104395919400),(448,2486825767866407886199693459849619629551198228),(449,125354594041910),(476,4685936918815998140441),(479,224306412503116),(486,37480131907821365780660252),(487,500916249433740749382464930390936947884073),(506,1540284404982276118),(530,138546786926616),(548,11363649242107861958661),(554,14564368408),(557,986407079945412756),(569,37782510954696407427350560),(570,139103322202327),(574,1022438075987951764),(583,257506036793998641153001570312),(588,4649007398023202455628),(598,9445746396616157946009),(601,1013427027301343385),(607,1531276106215890964),(610,14905216937027566829590),(611,120960709206212),(612,14698602649),(614,1153061709319880894),(616,140203303641303),(618,4686036006801745813524),(619,140202431127709),(636,32946770778245046251143196),(637,12839492374438441811996),(639,32644797613767974040444964),(662,1013430876934217854),(668,4686036006804832837673),(669,1837537923642941517),(670,26297272838396777641328665),(721,93095700780472947628744754),(722,85772108210197),(723,1139536614907355324),(733,9445746394416664912029),(735,9445872513898264248477),(738,31435871731111196889522201),(741,68010194893611054185111712),(742,9445746397714998100121),(757,123709488275639),(775,37480722248663321169739820),(786,77380587521268441148989600),(797,140204712902846),(814,1253428),(838,38388006963242140734758953),(843,1072082370187096499327500173316),(846,89464348038143194538647559),(863,9371648620261259255829),(869,1253430),(891,111225787599528250737033264),(901,1080932636824084521),(919,6896328780477671077391603794493444),(920,216055242866692),(922,11437445226701668032534),(923,175928370339857),(924,213858904293420),(925,222652312633348),(926,3318039),(929,327704),(933,11843318661460032880688),(936,125351909728297),(938,3318025),(943,3481873),(947,2629943),(948,11806488217656794357777),(949,216190375977730068),(952,3449113),(954,3514649),(955,3547417),(960,3416349),(962,3514653),(963,3547421),(966,126454105686070),(969,9445746397715199426713),(976,222657145061452),(978,222105241501740),(979,224854020571180),(987,3547445),(990,1391682107537244198),(993,3547447),(997,9445872508950864920789),(1003,3547457),(1008,77380587633869427754893521),(1013,3318109),(1016,15385052987364913618985),(1020,9445746396615687774361),(1023,4132476041012858945552),(1024,175924612145169),(1025,140204713058511),(1040,563012082606710825),(1042,4649011904371877331020),(1044,1878069770264682532),(1047,120960709206164),(1050,1153061709319733421),(1055,1585335794821480477),(1063,3481959),(1069,1139542662221308052),(1074,279807698323500495343442067494),(1075,3481969),(1076,77380144830940816776470673),(1079,1499160),(1094,9445872506201682968733),(1103,8486186877130551762965),(1151,1396198906136027189),(1152,10330559516384881221654),(1154,4612235510914549522457),(1157,945894393560867997995703713862),(1201,7563570437072225681452),(1204,1540282755446382614),(1206,1819630179841876000),(1207,3416421),(1208,1148541614803320989),(1209,28412966809682178847457300),(1210,28412966809682178847457288),(1211,1387155418434150425),(1212,1387155418165714969),(1214,3383639),(1215,3383607),(1217,18740379584583234373206036),(1219,3416445),(1220,4612172460519632535584),(1221,37783433377471237355864141),(1229,1878056573507805204),(1230,1153061708313116883),(1232,279807698175895012607363776544),(1233,3468379716618840866835),(1235,38388006895679900456771609),(1237,132506252386457),(1238,28412966733120985450618902),(1239,117108525670534),(1241,77380587570808037050065044),(1245,3383679),(1248,4686036006804967432240),(1250,1387137825643929625),(1251,140204713017564),(1254,14563876948),(1255,14563311640),(1257,14563409944),(1261,3121473),(1268,140204712984792),(1270,442392),(1271,3800484176835083935785),(1272,3416405),(1274,77380144799411771631329440),(1275,3514721),(1276,436900847075852320),(1281,2629913),(1282,1153061709319864508),(1285,4685720720192743718944),(1289,1860020734655873062),(1290,11363577185613537116185),(1291,77380587552798587014054061),(1293,7261652348774667935541383610040423),(1294,999917329071644804),(1296,1855536379099480096),(1297,3320765255823988736044),(1298,572025878327255072),(1299,2535531480880623379406947543465988),(1300,12987070831176964505625),(1301,11363649242107593523206),(1303,1148536666665402521),(1305,121510330744989),(1306,3416373),(1309,1253416),(1312,1387155418165714973),(1314,38388006967723750129573908),(1319,68010194893606654997430422),(1322,123709488152729),(1323,3383655),(1326,139103053660317),(1328,9445881507353825247385),(1333,38388006967746290587664416),(1336,85838345315523856779345932),(1337,4612140932570307436576),(1338,14056905430107952029764),(1339,3210012722242485747737),(1344,29319919505397767626555414),(1345,14967038078),(1346,10330415389651463372805),(1348,169882936098908),(1349,4612235508163019046932),(1355,563012082002665504),(1356,175929444081696),(1357,79167588868105),(1358,1153061709118447806),(1361,3121463),(1362,4686035991410394767380),(1364,116553870131224),(1365,1531305793096949842),(1367,1396185707164614694),(1369,572025878327312416),(1371,4169419053361137000486),(1372,4612235513110284541984),(1374,27649359904),(1375,34156250045217882449068076),(1379,4685909874126006566941),(1381,1031446924644491461),(1383,3210116313280386867225),(1385,1139529467276009619),(1386,139103792013525),(1387,12987070831176628543513),(1388,38387195238940657773371433),(1389,1724930340168548422),(1392,38387896201690914952200230),(1397,3449129),(1401,4612235510914550038560),(1404,169328482099236),(1407,572008833413857312),(1408,139102919516317),(1413,1396149973036736550),(1414,62871706505693199774892168),(1415,139100905914525),(1417,31133566480215799031472148),(1418,10330424401798990340103),(1419,8449599696438547423365),(1420,3514711),(1425,8117346605888185802900),(1429,1139534965237276850),(1431,139103790956628),(1432,436900847075967008),(1435,563017030878871584),(1438,633893310309008307950621294620),(1444,571987392802979860),(1445,140753059373269),(1446,563017030878756896),(1448,77379554472072916932026528),(1450,77380144799408473029337248),(1452,9445746396616225120464),(1455,28412966863738020437475350),(1456,28412966809694825110355993),(1458,1139532216055480524),(1460,1148541614467752086),(1461,139103053717710),(1465,120411020517526),(1466,1148557009375502524),(1467,1148538315932745878),(1469,8855473099851636269140),(1471,563000536660877332),(1472,1873515038850056200),(1473,1139534415213011077),(1474,1032473428561937776667439472646),(1481,1148550411231920273),(1482,131956697178221),(1486,1148550411701641429),(1487,3481897),(1493,9408852906269715513494),(1496,31131979875570177766735876),(1497,563000536660877337),(1498,9408852906269715611798),(1499,563003285439946777),(1500,217707194990636),(1502,111225861386506744732450857),(1503,7140200499893041555769980992454688),(1507,217709342736460),(1510,1878069770264944708),(1513,1499188),(1515,1139543212245549244),(1516,3800421137435417001991),(1519,131951059410985),(1520,633901773527669425848832401568),(1525,1475820599486753849348),(1526,208915733127260),(1529,14967038156),(1538,1261083213888143380),(1539,6382978816356022435886),(1540,12987070831177568067609),(1544,8302021207809422663822),(1548,77380587557302186171629781),(1549,1878069770264682516),(1552,9445881516150320775340),(1560,3136320334185749331972),(1561,27808430103891370167140360),(1565,119860794851527),(1566,1139536614907355284),(1569,9445872497403912134830),(1570,1153061709319749822),(1575,1837530776884428881),(1577,4686035998008136097824),(1585,1148557009375371469),(1586,8892267488468502978700),(1589,1153061709118578863),(1594,1153061709319692478),(1595,314466089898014508338383159316),(1600,140203907678424),(1603,29058531360),(1605,108202698242202934377373737),(1613,9445872500154771898583),(1614,11437373169107428777991),(1622,208915598639163),(1626,886471457400942560273295024160),(1628,3099395315889445421062),(1629,1148557009375387855),(1634,114861087508177387602452557),(1635,85772108308513),(1636,10330559509787811454981),(1644,84628386433217747979804692),(1647,126034354081518715711144013),(1649,1819630178901876768),(1651,175930383753248),(1655,314474552969070140199497277476),(1656,14020966716625668907040),(1657,89464348029139843910148101),(1658,169328750534676),(1659,10367538570177045381128),(1660,11807303344999421444116),(1665,623989487689483388551901184148),(1675,572024229194088480),(1677,1531276106215891012),(1680,2140043011473245519876),(1681,12544240884268098854917),(1687,1031444175731146949),(1693,139103322169501),(1694,563017030140674077),(1695,1824027674583752780),(1697,572025878461775927),(1700,279245718563242001),(1702,9335178533710866424028),(1704,9445872513900143747292),(1705,77380587588822435559547028),(1708,9408965505606718382214),(1709,123709488251033),(1710,13023815693936053395461),(1721,37782510954696409709019158),(1724,115465033918153988346667033),(1730,972895731307823254),(1734,6896712542192339286123809593303060),(1738,7969961830873688367239),(1739,13134590746619634556964),(1741,4612122917624860639254),(1744,169328482099220),(1745,990910679573217413),(1747,940940827135494306750597283869),(1748,84628017354219986402648089),(1749,1261061223655587860),(1753,1153061708514443439),(1754,1085491219885859022),(1756,55010810729386642336292905),(1761,1387155418031472669),(1763,4169148825836944801800),(1764,1153061708313141438),(1768,140204713058479),(1771,1153061708514320556),(1772,972895731106570390),(1773,122060220833942),(1774,1387164214258737193),(1776,123709488251030),(1777,123622995624112820179902484),(1779,972894631594926228),(1781,1148536116775346326),(1782,279253416822439958),(1783,279804675418570045929589809177),(1790,122060220833927),(1793,132506722246871),(1798,1396185707164639254),(1799,633901773121827541580049457358),(1800,9445818456959042117777),(1801,9445881502405955821775),(1807,1130525566757953671),(1808,9445746396066469290144),(1809,175926021431321),(1810,9445881507354093682848),(1811,131956831232041),(1813,132506520920279),(1817,1261023840260243476),(1818,4501446954581060010003),(1819,1441221702901375008),(1820,9445872495206566863053),(1822,11437553330685045284889),(1824,13577312605488242360361),(1828,72845344589573134576918664),(1834,1148557009375502556),(1838,3209981195944173182996),(1839,4686036006804832837680),(1841,6287802009404685512048074960191492),(1842,4686035998005652791334),(1844,3579060193707361017881),(1845,1837528577726980174),(1847,140753059455189),(1853,15237433991081979469849),(1854,9445872513898734149806),(1859,508960090515554321),(1861,4612240023311276949550),(1862,4686036006804967112745),(1864,1261030437329993745),(1875,131957302001805),(1876,12987016787981436035104),(1877,3726481016211514793992),(1879,9445746396616225054880),(1882,237503035449436),(1884,175924612112401),(1886,1139534415213011092),(1889,83572547723273),(1895,1013430327178879126),(1898,139103322218702),(1900,31133160660864922755940356),(1904,1396163716931960851),(1908,140204713033950),(1910,222105577119788),(1912,571987392802979862),(1913,67103352950413652806238343),(1919,38386900045993434027507756),(1922,123709689569425),(1924,1585320401457225760),(1925,139104396050648),(1934,1085487370991141009),(1936,1819630175009447968),(1937,14093884491596093415511),(1938,1022632168259496368033604354070),(1939,115154243070420634778779670),(1943,954848886466486293),(1944,1153045214363517085),(1945,8892344075504718643407),(1950,11437445230550093045801),(1951,14093884498193834369086),(1952,25388807397082652290990086),(1953,96718234938697844852711456),(1954,37783101318059662709833774),(1955,15237433991081509568537),(1956,1787976884513071108),(1957,116561924366485),(1960,123709488275609),(1966,1842001386330562566),(1967,38388006922700398239588400),(1971,1153061709118447799),(1972,1044961022799651021),(1975,77077507489113046001041542),(1977,4686036006804967055413),(1979,126457864577158),(1982,4686035996358532849689),(1983,314473646385412919117069566022),(1986,4686036006804967112752),(1987,15436669071),(1988,569519521424225365397653946518),(1992,14093884496543895789647),(1996,210015244632123),(1997,6896247072203837765527830072967172),(1998,12618036868861837647879),(2000,13577312604388730732585),(2003,1842020078028251140),(2004,208915598770235),(2005,175929443950609),(2007,465559453355915472362194644924334820499478),(2010,1787968085936906244),(2011,7261375016351812373411957227986948),(2012,140754602909886),(2013,222109872152620),(2016,8322211925),(2017,13208422760010325221414),(2018,124826276857169123925016614),(2019,4685936921012873895977),(2028,279253417023766550),(2030,132506252427473),(2034,31433842382079911780335633),(2036,1049438776252465206),(2043,209464548728864),(2045,1387137825308483604),(2046,4612194984565083021344),(2053,140203907653848),(2057,15237573608719084118071),(2059,1085493419445952708),(2065,6715299436706505596949),(2066,29319919527919614859599897),(2072,85767611654165),(2073,77380144799408472895103136),(2075,4686036006804967055408),(2076,17114587340),(2082,138003810541721),(2087,1842018978516606982),(2089,34156213174255427869024288),(2090,83568588398613),(2094,13134644792563942072388),(2099,108206203155103788065808425),(2100,93997672215712058747043860),(2102,1153061709319626942),(2105,1873531533537984534),(2109,1030089729150913121982588534788),(2110,34155954870289456265691158),(2114,123709890871453),(2116,122060220833990),(2118,140203303641304),(2122,1013431426824708302),(2124,4888627757517009094939016997478540),(2125,1153061709319749852),(2126,4685864854622742945817),(2127,122060556394709),(2136,12987016787981905371153),(2138,140202833780893),(2140,100061396803607),(2145,28412966863738020437499911),(2147,1441221706256932893),(2151,77380661380305078804144288),(2152,3320792278522472734741),(2158,38387195184879868917915677),(2160,8486457093106046279701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753000 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129c4178da302f5 0x5ee000812f8896 0x1a7c3638a1704ad 0x2f5c2f98d5102c6) (w 0x7c6391817b125a 0x40f8812f1265 0xb1c1018ac6825f 0x17cc7f488db12a6)) (q (w 0x19640bc8f0b0636 0x3b609780ed095e 0x7c626c817b0419 0x20bc1c380bf00b1) (w 0x3f1c5544205898e 0x4cc0bc8205126a 0x8ac10289328457 0x136405580ed03e2))) (q (q (w 0x24418081050086 0x17cc30880348157 0x94448f80358e46 0x249426c872303d2) (w 0x6142ad813c81db 0x415409088ba827b 0x249426c8379124e 0x36e449340ed81da)) (q (w 0x3c2c18d85f3123e 0x3b425784d906f2 0x2ac22c820d124a 0x10c08283010122) (w 0x9ac0bf82008087 0x2464a1892d1d7a 0x36c1e382e301b9 0x814495827f0956)))) (q (q (q (w 0x94401a80910902 0x24aa048c72303d2 0x2441898b4b1c06 0x24600089210e46) (w 0x614053840b1b29 0x45a583211832 0x2b2c4a140a7894e 0x26bc05387250157)) (q (w 0x246484f84c7105e 0x165c0c3891c814f 0x416190831681db 0x165c076892b0956) (w 0x29e0748001014e 0x14a076c1871285 0x1e47dd8343024e 0x3b44a589470c5a))) (q (q (w 0x26bc1b88acb030e 0x131c253882f1b46 0x4490844b213e 0x2440538a3b1232) (w 0x136436884fb0fd6 0x112029c1670086 0x11624080ab1c56 0x2fc02280591241)) (q (w 0x427c263882f070e 0x10bc2dd40458002 0x36c394827f078e 0x24ac048c4ab00f3) (w 0x36d2022c045014f 0x1ca43fc80ed84fe 0x1adc03641f181b6 0x380c18c894b121a))))) (q (q (q (q (w 0x427c2538b9d0a52 0x11405383130896 0x251402c80aa808b 0x29e02c895280db) (w 0x2ae84f85491239 0x70c0968a4f1f11 0x3a3448482e306b2 0x12ac00084811ee6)) (q (w 0xa0416787108403 0x1c7c0508547030a 0x24c40008201126a 0xc6448442018956) (w 0xbf2106cf73040b 0x151c2c18e130502 0x24d4115c71f0142 0x24ac2558201041a))) (q (q (w 0x4055819d1262 0x14c0748925008a 0xcea022c04309b2 0x14e1b0897f11fe) (w 0x82c10487ad1455 0x2ae2ef822f00a6 0x2a62074c0431239 0x1064720886d0fae)) (q (w 0x8062c38583035a 0x3a2104c00b120d 0x280c75c420d9a76 0x195c342422f9d22) (w 0x10cc03b861318ca 0x1343d642458382 0x12ac26c8078809b 0x30ec3568f6880f3)))) (q (q (q (w 0x378476784a10d4a 0x12ac2c28587025a 0x8bc45042518a92 0x2d22130c8b92046) (w 0x2f7c1308f5f113e 0x4128827f1e0a 0x9462a484ab0b0a 0x243c4308a571435)) (q (w 0x3a3481b8e4106b2 0x25342f182a90c5a 0x10640008251129e 0x249c2a484ab0b0a) (w 0x12ac4b881c30e16 0x98655f8fb684a3 0x249426c807904a1 0x1e60748045041a))) (q (q (w 0x2f7c05f8b49120d 0x172c1db8f051de6 0x152452a84c90b0a 0x73418d84ab0002) (w 0x892128c4d903e2 0xf7400489530d5a 0x172c1db8c3b1042 0x25742c385850d4a)) (q (w 0x15246ad8a550992 0x734255800112e2 0x136403c825103e2 0x1e6074820d124a) (w 0x244c1b0804d12f1 0x3dcc483404d918e 0xc640488481009a 0x244406b84d4809b)))))) (q (q (q (q (q (w 0xc6402688c512aa 0x3c12026c0910002 0x1f3c7d588b104fe 0x161448b8979146a) (w 0x70c4ae88cb0632 0x24425589710a92 0x12ac000822a8123 0x28ec026809083e3)) (q (w 0x138427980e900f2 0x1364022820d124a 0x1b1c13740458086 0xe1c6a6816307e2) (w 0x16430b842f0516 0x11d406d812f078e 0x1360bd88bd1e5e 0x24c45bd82e30401))) (q (q (w 0x24d40008481009a 0x17740bd872502f2 0x2422026c4ab062e 0x3cbc0268319007a) (w 0x24ac46a88bd035e 0x5e40bd8935033a 0xb8c2c1404d924a 0x1ca413f83c7085e)) (q (w 0x1e6255848101b6 0xd6452b82e31435 0x29ac3e68b7b1212 0xaa454c8935007a) (w 0x1e449881f10bc6 0x6bc25580010902 0xbcc063893480f3 0xf1c18c842f1212)))) (q (q (q (w 0x24625580db04fe 0x7c449a80c70409 0x6bc79780790122 0x67449588d5117a) (w 0xd9a026c17b009a 0x1b1c12b86570572 0xa2c6a68163057a 0x36c1e38617085e)) (q (w 0x11d439281790002 0x93410b8e7c80f3 0x128435086a91eee 0x15240968583093a) (w 0x61439284ab0002 0x24648e84d9124a 0x3b2063c4f511a5 0x151c0f885831e66))) (q (q (w 0x242074c4ab0e3e 0x2ac46d4091818e 0x63a055c8dd11a2 0x2ae49180ab035e) (w 0x22e402987ad1481 0x2ac46288c71166 0x177418e892702d2 0x249418b837d0632)) (q (w 0x247407484ab0002 0x2342055c09109b2 0x5bc46f8f730632 0x2ac27a88dd11c6) (w 0x13448e80e90122 0x114000804309b2 0xe1c000806c809b 0x131c41780bf1476))))) (q (q (q (q (w 0x2342036c92b213e 0x38a048c8df0272 0x12b423a84c71a5e 0x4e40ce40ab8e4a) (w 0x1e40558aa91262 0x10bc5ac40ab8266 0x36c394827f078e 0x1644a740c7895e)) (q (w 0x14fc1c380bf1a5e 0x427c263882f0a8a 0x3d4448440599262 0x31c02c81390636) (w 0x14fc697894c80b3 0x427c26388210a8a 0x31c02c892f12aa 0x1b400080ab124a))) (q (q (w 0x2fc69780a680b3 0x20bc2a2853f070e 0x24d44ac909f098e 0x1b4074800100b2) (w 0x13d459e40599476 0x1e41e38925085e 0x136406d872904fe 0x802036c91d095e)) (q (w 0x4374489862d0a92 0xc5c18d85dd0122 0x242053c4af0e4a 0x29c49284f50636) (w 0x246036891d09b2 0x3241548b4905ed 0x4036809112aa 0x187482286e880db)))) (q (q (q (w 0xf1c48b8b1312a6 0x1c9423a831b095a 0x1afc4ac84f5124a 0x3a4000806d11c6) (w 0x16451d84d9123a 0x10c26c8045009a 0x1161ac8b0a8087 0x37464d8357078d)) (q (w 0x18441b2404d8e4e 0x15140e840599aa2 0x2a246d0406d8a7e 0x1dbc0098a848123) (w 0x4e0678213008e 0x20dc6ae81090589 0x5cc21190b1016a 0x310a023c0d70376))) (q (q (w 0x15b2053c2af161e 0x20dc4b68ea91a7e 0x2ae3ba87770faa 0x18c4f8882d2161) (w 0x1cf408b8003015a 0x3e6a001c0390eaa 0x1f3c51a89f10332 0x240401c800312da)) (q (w 0x35c0dd80ab028a 0x15b405c85708007 0x1ddc4c387d5106e 0x30c201cc76f0eea) (w 0x11a42b880230796 0x27c441b8a1508c6 0x35c3b78777146a 0x5c3b789008047))))))) (q (q (q (q (q (q (w 0x5e0d880d70426 0x23a031c2431bdd 0x112c6ec8b7316d6 0xb740588b6a811f) (w 0x14c3e690c68157 0x2b60da803c80a7 0x5e45d801711a5 0xa058c4a71231)) (q (w 0x120445d80038062 0x247402180b11246 0xba018c9270956 0xbe06b81bb0552) (w 0x389c45d89210c5a 0x248c25389190002 0xc449384ab123a 0x70404340318086))) (q (q (w 0x4c54188a311a6 0x4e49186f3008e 0x1b0c38b81bb06ee 0x246401880010086) (w 0x246402088bb094e 0x12ac48e84a71176 0x21e30f836e808f 0x2c4c48f8c750472)) (q (w 0x18c469837701ae 0x449087170376 0x246402080639246 0x11c48e84a71176) (w 0xc602184ab0062 0x11e0c8812b011d 0x2aa058c31d0d65 0xc32055c6c30896)))) (q (q (q (w 0xbd400740b9825a 0x32638b8272818f 0xe40a240dd816e 0x38e096808e8073) (w 0x3b6263851d0669 0x36146f58d2f078e 0x45e00080b70896 0x2484023805311a5)) (q (w 0xd0a097c9230002 0x4bc0c8891f0256 0x24841b0805311a6 0x3f62029c9230002) (w 0x177c48f808f0206 0xc64483836100a6 0x248c00089210376 0x14c001891880a7))) (q (q (w 0x22ec01880430902 0x1cac05840039246 0xc4928071123e 0xc40218481124e) (w 0x248c00089210ac2 0x241c00989188007 0x1c5c05883190156 0x22ec00081bb0d86)) (q (w 0x14e1f98e8a8027 0xd7c36e86d905e2 0x7c6f688891506 0xc640818907058e) (w 0x1bcc0008921022e 0x872038c8bb0376 0x2e5436e8889003e 0x248445d81bb00e2))))) (q (q (q (q (w 0x4c49289230002 0x2ae5d9891880e3 0xc009892500e2 0xe45d80310086) (w 0x156442790672111 0x5ec39a8b6b0f7e 0xc404780470206 0x248431680031c4e)) (q (w 0x241a009c9230002 0x4e018801301c6 0x3ec05f838108ed 0x234c1a881910a3e) (w 0x112c009891f0486 0x449088bb0062 0x2462009c9230006 0x10c3168013005e))) (q (q (w 0x389c49189211176 0x2462009c0010006 0x27a419080c900c6 0x10c0098927016e) (w 0xc45d80310002 0x6ec7fb8bec8027 0x249449188bb124e 0x2ec41828906805f)) (q (w 0xcdc65682e1024e 0x34c4bf89871052 0x1f343e780bf0186 0x6ec54b8a99037e) (w 0x449081170206 0xbc49289231176 0x2ac4928923052a 0x22ec0018013124a)))) (q (q (q (w 0x61a001c0310086 0x41ca009c317063a 0xd8404882bf026a 0xbe16386b7144a) (w 0x11e84281c3040d 0x18e4928f730439 0x248c00089210026 0x82448f4013924e)) (q (w 0x18c18b831d0632 0x248445d89270026 0x2da2009c9230002 0x247c483800b013a) (w 0x1c7c1b980b1059e 0x22ec48e80130a8e 0x2e00180310002 0x2e0c288806d1439))) (q (q (w 0x151484a806c8027 0x1b62f5818480c7 0x35c0d782131701 0x247409c801080e3) (w 0x44908923124e 0x1a640ff860e8023 0x3fec720866707a2 0x219c7cc81711b86)) (q (w 0x295c4dd8781146a 0x2a643e687cf0fa6 0xaa406b862d035e 0x24469d88d28123) (w 0x1b4418b83210b2e 0x449088bb1c4e 0x249c00889191246 0xc40058003123a)))))) (q (q (q (q (q (w 0x152450d40918086 0x306c7c2884b06b2 0xaa44838091124a 0x4448c80d70272) (w 0x248449189270c5a 0xc402188bb123a 0x40058e270006 0xdcc16781848023)) (q (w 0x247400085470e3e 0xc4001800b0022 0x2952005ca3b0007 0x89c75a401196a2) (w 0x71c008403186c2 0x249c09c86ca8023 0x24649180011242 0x6a435087cd03f1))) (q (q (w 0x12bc541811f145e 0x248c00089211c4e 0x24418d89070de6 0xf2001c0030016) (w 0x2312005c28f198e 0xd847b98a4521c2 0x80c55b8952807b 0x2ba048c2c70272)) (q (w 0x27606b861503ce 0x249c492802f120d 0x2494017890c8157 0xc64055402f9296) (w 0x2ae22584a706fa 0x249c48c831906d9 0x247405584810376 0x2a46d040af9c56)))) (q (q (q (w 0x1eec3db81e51c1a 0x2fb410582bf1112 0x399435b82c706c2 0xdf418c84251172) (w 0x23142cb844b094e 0x2a671588c10002 0x6f4347842d14b9 0x2c3c01f82b100b2)) (q (w 0x2c043918bd70c22 0x120411b800b1192 0x22f471588c10be6 0x2c18c88b88017) (w 0x2e05788cb0152 0x36145f98acb01d9 0x129c0c2812d1bb6 0xfe00580010896))) (q (q (w 0x61411781771145 0x2edc06b892517ae 0x12044938919002e 0x2472005c03f0016) (w 0x2e45d800b1c56 0x1f0c3db84490559 0x8c6c6880f0fae 0x68463b81090a66)) (q (w 0x35c16383611306 0x248448f8919120e 0x2c05581bb0002 0x246200bc9270632) (w 0xc6401740238082 0x112c253837d1c06 0xa8c1be402f8626 0x5bc495403f802e))))) (q (q (q (q (w 0xbc01f89251766 0x2e200bc8bb002e 0xc00083450202 0x1a7439d402f894e) (w 0x34c0618fbb0f2e 0x1adc5458ab31052 0x24940ed85e114e6 0x40178921123e)) (q (w 0x10c00180170016 0x482017c9270376 0x248448f891901ae 0xc00b800b0002) (w 0xbe493802f0086 0xc00b806d1239 0x2d5201fc02f0086 0xcc403c8ed50392))) (q (q (w 0x1062558723086a 0xa9c11e899b0f2d 0x35c0208ec31146 0x247c48c81db0bc2) (w 0x2c0008921123a 0x1ca4708400b802e 0x3ae448e88a30956 0x24945f688890fae)) (q (w 0xbc01f89270016 0x22ec0218003002e 0x2e7409e83128017 0x2ddc00483b6802f) (w 0x260c29183990206 0x79c1ac81a30b6a 0x32ec0738c75056e 0x88a017c9090c22)))) (q (q (q (w 0xdac12386a500a2 0x32ec073855b18ea 0x84c3b7814500ae 0x191c587828f005e) (w 0xde45eb8611047e 0x6ec2b0871d0002 0x8c18c8313002e 0x4947b7402f802e)) (q (w 0x148c5958131001a 0xadc30c868f07be 0x32ec073828904a6 0x158438e83790632) (w 0x8c00085950626 0x2c09e8017005e 0x39a006c0430006 0x1c7418c890d013a))) (q (q (w 0x4f4715892b0be6 0x12ac6404017802e 0xbe189891d0047 0x52428b83ed0239) (w 0x191433b8009078e 0x1a844ce8d590cde 0xc2c1888bb51756 0x8c1b982cd030a)) (q (w 0x12ac13f80e90a8e 0x3400b802f123a 0x2c38e80010086 0xaf2004c8bb0006) (w 0x1bc41f48163013e 0x185c71c814d08ee 0x3d4000872316d6 0x2b4470400b9bce)))))))) (q (q (q (q (q (q (q (w 0x192006c95f122a 0x6d40b8843300d6 0x249a00bc8d11142 0x1e1439b80171a86) (w 0x3460d80990f9e 0x2fc07a800b0636 0x14a47c383c71bce 0x361418683471bb2)) (q (w 0x12bc000844b1bb6 0x2e264811f1476 0xe7c19c869115c1 0xb1c24e849f0a52) (w 0x2aac0e5400d8406 0x1da449685a31156 0x213c3e6843d0042 0x28d44f8896f173e))) (q (q (w 0x1eec3df897f001a 0xb1c1b089211e7a 0x46c2578001120e 0x28ec2f989270bba) (w 0x255a005c00b023e 0x86c492400d8d1a 0x3c2c4938907001a 0x12bc32c80010016)) (q (w 0x42005c31b1476 0x247426484af0e52 0xd6419c400b8016 0x156c0e98373073e) (w 0x448f858f0bc2 0x2c51d900b0e3a 0xc6c4838301095e 0xe02180030012)))) (q (q (q (w 0x261d085371efd 0x3eec19681df20f5 0xbb40cf82cb1f0a 0x35c13b897705ce) (w 0x2e1df87a1087e 0x26b2006c0f1027d 0x106c51040118376 0x1d2c1c2401784ce)) (q (w 0x25f441289688043 0x25e456787ad0742 0x360dd800c8047 0x6ec06784f10071) (w 0x39ac12e87a6805f 0x1b5c1a58ce7070a 0x261c4dd87d517da 0x1adc3b7876d0eea))) (q (q (w 0xfe390832e8073 0x261c061802502a9 0x1eec19e827d146a 0x38f41b08ef1003a) (w 0x7635b82c7021a 0x1adc5f684f90dad 0x1061ae8d20804b 0x2b5c04983d10ffd)) (q (w 0x1e144fb87cf14e2 0x13c401780991836 0xbe067852b0a5e 0x582021c7d70125) (w 0x211c1aa8f091972 0x178416c881b106e 0x6ec06180d703b6 0x16656d86f880a3))))) (q (q (q (q (w 0x1312032c7191889 0xb046d08af905ca 0x1f3c4bf8a35193a 0x1ae1638f210f9a) (w 0x9ec15081db0031 0x2cc44fc8473105a 0x667e084e905fe 0x288c77686bb1a79)) (q (w 0x276c195406d8f42 0x3d245dc4079870a 0x27e46b986bb053e 0x9d2049ca9715e6) (w 0x37c4c38bcd050a 0x1e204cc4e916fe 0x14c36c407981b2 0xfe2a7803e80a7))) (q (q (w 0x27612f90b91175 0x248449181130631 0x33c00881070216 0x27e45d85310002) (w 0x274483876d1b51 0x248c04f88bb0362 0xc48d88d31242 0x27648e89270002)) (q (w 0x249c36581391475 0x27400089211246 0xa4c8368b6a813b 0x2464734890706ea) (w 0x1c5c00088bb11a6 0xc48d807b013a 0x9c4bf8044813f 0x28ec54c82030f9a)))) (q (q (q (w 0x234c4e68329036a 0xc6c48389211246 0x27438b8001013e 0x2474001891b00f6) (w 0x246c73488ba808b 0xaa403c81be813f 0x6d454b852f1476 0x90203cc4f11246)) (q (w 0x20fc049882d01b2 0x248c278891b00f2 0x234c001809f036a 0x369a03cc045124a) (w 0x4643e7882d1112 0x1bcc295852f0482 0x24e067892309e2 0xbac0b8801b000d))) (q (q (w 0x5643db87870efa 0x1a5435d81070216 0x24146b98269106e 0x6c40498c0901ee) (w 0xc48d88bb019e 0x1e4483831b09e2 0x11404e892511a6 0x76416b4007923a)) (q (w 0x4fc12f876c8037 0x27e40858040808b 0x42c08940419662 0x11629880451346) (w 0x1e62c6850f06d1 0x241a049c0031235 0x6bc06780931cba 0x3c8c1e78bbc813b)))))) (q (q (q (q (q (w 0xa6a04fc2a90c5a 0xfcc04f8927106a 0x12c42888c191c1e 0x24845978919123e) (w 0x26ec51a88671ff6 0x2a643e687cf0fa6 0x1c9418c8e270486 0x158400089251f82)) (q (w 0x27e04981af019e 0x3fec4e28cf504c1 0x1f343e78a57146a 0x2a6402e84e509ee) (w 0xc6471382a9037e 0x33c000809f1242 0x1c04e8923035e 0x6140a6862480bb))) (q (q (w 0x1c94258851110b6 0x26ec77f890a813b 0x1f34302860314ae 0x1adc1548a99169a) (w 0x27e746836306ba 0x388478280790f25 0x14a03cc1c70962 0x10ec26c8fa10462)) (q (w 0x1e42e685870832 0x389c0e3854f14c2 0x261c38f84b10002 0x14e3e988670f9e) (w 0x3f0448c809d1475 0x14c4004079924a 0x3c1421d88a3042a 0x298451d81c70b9a)))) (q (q (q (w 0x249c38f80a10a9e 0x274c03c86d11ee6 0x449089071176 0x17448d80070ac2) (w 0x248c02e886f0006 0xee410e400791a6 0x28a029c301123a 0x29c0428ea70fc2)) (q (w 0x228c1ac80270382 0x16fc294818d1bda 0x19c4e382c7021a 0x249c48386c30e2e) (w 0x246c00380530a3e 0x247418c81bb0006 0x2a62013c743124a 0x6ec12f80538f9a))) (q (q (w 0xf344be83f480bb 0x2a644fc80210f9a 0x19c4e385290bf6 0x1741548fc1124e) (w 0x147c0dd816720fa 0x3c8a02ec3010bc6 0x3d746438c4f112e 0x18b44d0810b008a)) (q (w 0xaa42f185310376 0x17ec3159052808b 0x1c5c4e38375099a 0x1141548927120e) (w 0xc042f1805d021a 0xc48d80070a3e 0x247449281bb004e 0x41a9878c808b))))) (q (q (q (q (w 0x24441b08e8680bb 0x40c0e5831b1146 0x1c5c4ac853100ba 0x5f425a8d5315a6) (w 0x24740b38001118a 0x27b202ec0070a3e 0x246c013805d0272 0x354a013c0450006)) (q (w 0x22ec49380f50e2e 0x3f044e780270a3e 0xc48d8045000e 0xb448d4027924a) (w 0x248c0138003005b 0xa440bf8be0804f 0x216c25887250162 0x5fc7578e0e808b))) (q (q (w 0x1c9428c85a71832 0x11456a83210962 0x2464492800110b6 0xc48d8fc1004e) (w 0xb447ae4027800e 0xefc10e8e5d19c6 0x14bc29581bb0f42 0x9c0dd80f30126)) (q (w 0x30c7ce833e808b 0x397440d883701a6 0xc0410e81bb003e 0x24740138093008a) (w 0x1dc4131401f9246 0x3cc022c7d1077e 0x14ac29781bb1532 0x3cc07b804480bb)))) (q (q (q (w 0x1740dd8a99002e 0x9c0008e270602 0x5e48e801f0126 0x212c1318cb5077d) (w 0x248a00fc76f105a 0x11622a8017802e 0x1aa02ec0170e85 0x398a033c0f30f42)) (q (w 0xcac44487c3193a 0x2be40ec80670aca 0x80c03e82c11b42 0x59c29589ed058e) (w 0x2d7a033c2a908b2 0x262a035d0c305ca 0x1a4c222830f083e 0x368457c81d900d6))) (q (q (w 0xb1c101807d0582 0xfcc033831b120e 0x59c48f8333078e 0x3d422d88210552) (w 0x9c48d83011176 0x116400b8003123a 0x248c003805d008a 0x3dcc85a8940808b)) (q (w 0x11400080031276 0x92033c027000e 0x14d429b8e3d1546 0x44b889591efa) (w 0x14b2035c56102ce 0x12c422c806b1ee6 0x1c02280670a26 0x1ae10e8067804e))))))) (q (q (q (q (q (q (w 0x23147b990b51195 0x1ac3a140798002 0x7ec0c4831480d7 0x150c02583c71a5e) (w 0x2ec47e2404b8a52 0x1f3406184830c0a 0x27c02a8dc70036 0x3b0c0db8fab045e)) (q (w 0xd7415481331146 0x15c58640559d1a 0x30440258f05078e 0x4a4527808101fa) (w 0xd6402a81c30a26 0x247c15481331d1a 0x2c5c00780331042 0x24c1808907123e))) (q (q (w 0x144c01380671042 0x11400384b10092 0xce000806b1c4e 0x1ab42d78b23028d) (w 0x116c58b8d2f1d5e 0x12c428984790d4a 0x24438f83288093 0x12cc0c98049129a)) (q (w 0x1b4403c80f5039a 0x441085130962 0xe0c0c980488097 0x144c07a81cd0966) (w 0xcc410804b1176 0x11401386d100d6 0x6dc00e4033800e 0x4347be80690a6a)))) (q (q (q (w 0xce0198922803b 0x398c428824f0f75 0x1f45ec82c10d2e 0x10fc41082c70406) (w 0x13a45bf80df0196 0xc0448c88bb0d96 0x247448d805d1c4e 0x9c0008003002e)) (q (w 0x43401140178066 0x13cc099803d0047 0x248a01ecbb309c2 0x1841074017802e) (w 0x1d4c39b8e630682 0x1cc43e787bb0f2e 0x2f6410180990e76 0x32c5db843f058e))) (q (q (w 0xcc48c404581be 0x401e89068093 0x13cc005403d8ac2 0x1adc0048bb309c2) (w 0xc6401e4009887e 0x5c01980490602 0x2e3a18093004e 0x2ecc27084f30045)) (q (w 0x248400489188047 0x401380330126 0x73c7828e248013 0x249c451871f0142) (w 0x2ecc06b84d9045e 0xcc00380091232 0x260058027002e 0x9c1808f7313d9))))) (q (q (q (q (w 0x2224195403d8012 0x32c06f83f30d2e 0xb046d084d9210a 0x274c493807d12e2) (w 0xc0448c82a90ac2 0x24001891b007a 0x9c01980170016 0x248c00489ed000e)) (q (w 0x80c3de8da0800f 0x11f480b4009858e 0xdd407c83c71a5e 0x405a005c71d022a) (w 0x2e4c34f852707ca 0x1ca47b38115007e 0x9e0868982802f 0x2c6444b8d791239))) (q (q (w 0x24c71e87c10f86 0xd6481c80648067 0x6ec6318a77007b 0x255c0d589590093) (w 0x1c0008003128a 0x258c1e3404b8126 0x1c4432282590d92 0x14ac29787131842)) (q (w 0xd641ad835f0a52 0x1c0dd802712e6 0x247202ac093021a 0x1c49389250092) (w 0x3c2451140498126 0x1941fa8cf90a52 0x28d44be87d5106e 0xe841ac835b06be)))) (q (q (q (w 0x1dbc3b687750eee 0x1c6d58055004e 0x9e0dd8093021a 0x200c6e88a5d03d1) (w 0x24ac49a80271e5e 0x1c02580491266 0x301405240278066 0xbbc0de877509ae)) (q (w 0x4cc6d08e5d0f6a 0x301c6104049821a 0x2faa025c5290a5e 0x2a04105881b0086) (w 0x12c5b0848b12ea 0x10e1e383c91db2 0xd641af80f909ae 0x6ec7ec81811b36))) (q (q (w 0x30c48e892111a6 0x249c02480d3019e 0x24c0868001000e 0x3e47dc80428093) (w 0x34c061835906be 0x347ec81811b36 0x24bc49589350376 0x43400380270092)) (q (w 0x9e00080930066 0x3ba484d864516c9 0x9c483403398c6 0x1c1898e6e804f) (w 0x9e18c80271232 0x9c049909d120d 0x2edc01181b28087 0x24c01389071f82)))))) (q (q (q (q (q (w 0x1a2011c3190086 0x9e0498907021a 0x6ec0d7801d1219 0x1c8c32c8925004e) (w 0x24c00380230e52 0x1c011871d124e 0xe147c8829c803b 0x206c58c87d7112a)) (q (w 0x30c76c8a810916 0x3dc35b800d01a6 0x1cc1ae8c5309da 0xc6400e400d8a62) (w 0xda44fa83c6803b 0x8e25890331c42 0xee44834027835a 0xf1c69790168087))) (q (q (w 0x4cc0c2801c8093 0x1760e1802280ab 0x147c446834d0069 0xd600386110e46) (w 0x7ac04d801b0081 0x4629881bb0022 0x7448f803511a5 0x75431b8cee806b)) (q (w 0x1cec3d28ed9077e 0xd8c1ae84ed1f4e 0x3dc00d81070216 0x2494006807318a6) (w 0x9b2006c5310376 0x76c02882e91336 0x14c40dd8301006a 0x34049801d0022)))) (q (q (q (w 0xc0400e80070cb2 0x724011400d8126 0x6e43e78eb91146 0x17cc3588511123e) (w 0x1c8c597891d0bba 0x3422c801d000e 0x306c3e782aa8023 0x33c71984f7020e)) (q (w 0xa840024035864e 0x1edc71b83850556 0xd401288890fae 0xe41938263077e) (w 0x1600d85350a6e 0x17cc48e87291cdd 0x1cea01ac91f004b 0xb647dd881b1f3a))) (q (q (w 0x6c00282e91a2e 0x1ca401140058d6e 0x116400281ad123a 0x17840f081db0126) (w 0x1c01a858f003a 0x4449286b70602 0x6448c4005801a 0x1c32c85310376)) (q (w 0x360028093003a 0x461228f31078d 0x42002c0051231 0x1ca407084350be6) (w 0x247446988a3123e 0xe8402c40118002 0x4200cc5370c6e 0x343798007069e))))) (q (q (q (q (w 0x2dfc26c822f154a 0x3f04180801d01ae 0x160498005087e 0x172006d099078d) (w 0x13d403840118e52 0x10600289268073 0xbc120882d1811 0x3da017c1bb019e)) (q (w 0x14bc86840518a56 0x7c5c287f10336 0x2fc005891f0bc2 0x234c51983c90602) (w 0x14432c801d005e 0x3e41e38c63124a 0x10438e811506ea 0x24c0dd800700aa))) (q (q (w 0xe34006806e8017 0x2a6c3f2843300ee 0x2c07780f11bc6 0x6c01788d31466) (w 0xf1c1e48c63124a 0x19641ba811501f2 0x6ec180801d0126 0x1c02a80410e3a)) (q (w 0x2a6c755400b9232 0x8c85a81c911a6 0x2474003871d003a 0x1c0028035124e) (w 0xe2002c9190016 0x247c46980171536 0x248448e834f007e 0x15400e80070002)))) (q (q (q (w 0x2edc06b807b08b2 0x10400280931f82 0xb9c7a08af8800b 0x1445d400b858e) (w 0x2a00bca3b001b 0x25fc51a87cd218e 0x2abc1d3810f0f76 0xb1c4938ad906a6)) (q (w 0x80c00180051236 0x32005c301002e 0x87a005c00b0d96 0x8640fa88470f2e) (w 0x27ba00dcddd0222 0x764838c63007a 0x80c00e801b1249 0x247c18d81db120e))) (q (q (w 0x320418085dd1176 0xc48d800b2016 0x5c00289cf000e 0x26ac006400b9232) (w 0x2464005891d000e 0x1fe47578db48017 0x161c2a084b70e52 0x42140e684b70e52)) (q (w 0x1b2a00dc1cd219e 0x5c5bf8301008a 0x1c48e84e90cb2 0xc48d8fc1001a) (w 0x13cc51340178016 0xc45ec80cb01be 0x3451d82c70012 0x3f0435b843f0032))))))))) (q (q (q (q (q (q (q (w 0xc002891b0016 0xc0400689270d96 0x12dc394801a800b 0x247c818834e8013) (w 0xc48d800b1476 0x2418084b72016 0x1c0068017000a 0x1294288804c8007)) (q (w 0x1e001865c800b 0x241c004c00317a5 0x1e00388ba8017 0xcda006c003063d) (w 0x21c502401781fe 0x406e401b988a 0x4e0098ebc803b 0x241c0818361034d))) (q (q (w 0x248c4908bd3011e 0x69400e8001124e 0x760dd8003094e 0x1c00e80131239) (w 0xaca009c00d124a 0x336405a877509de 0x169a00ec1bb021a 0x7e0018c3d0276)) (q (w 0xcc11f841116d5 0x18442f98b751caa 0x10c48e402f8e2e 0x45e980319242) (w 0x246c0038003003e 0x249a019c9250026 0x18744e3402f805e 0x18ec836903916d6)))) (q (q (q (w 0x6c438b81a706b2 0x248c38b815f11a6 0x34017810d124e 0x7c48e402f8006) (w 0x7c0178920803f 0x1c01980010016 0x4e009891b124a 0x62a00fc62d0469)) (q (w 0xc00b402f8d4e 0xc05e8122802f 0x231400f88c68067 0x13c00740359172) (w 0x3e13f80631bfa 0x65407580c71465 0x289201cc0030896 0x6ec01c88d309e2))) (q (q (w 0x129c00b8907123a 0x129c00b800f0026 0xe450e8d02807b 0x1b4449380b70ab6) (w 0x3c253844b0002 0x4c2538017007a 0xca007c0071236 0x5e00185f3005e)) (q (w 0x375c635869f0091 0x1c7426b801702d6 0x269c01240178006 0xd840078013000e) (w 0xc1c3b38e22805f 0xce086820311a6 0x4713865d0069 0xbc00986b7001a))))) (q (q (q (q (w 0x3cfc49140358006 0x80c18387c3112e 0x44908013021a 0x3c017803506c2) (w 0x7b4812402f801a 0x3ee41e383c90096 0xd641af84f101f2 0x60400b803311a6)) (q (w 0x4c01281bb1b36 0x1c493871d021a 0xc04007800d005e 0x80c7a38052802f) (w 0x158c01040258376 0xd7c7a280251ffa 0x248c154907d034e 0x6ec6cd81811c4e))) (q (q (w 0x5c08680010026 0x4e007800d000e 0x18ac010c97f1e49 0xd640a98dc90f9a) (w 0x1c7c85a803311a6 0x249c7138923123a 0x43401780010026 0x80c0078007002e)) (q (w 0x241c0008921001a 0x2464007c00317a6 0x1f3434a8a128027 0x5e0da8d3d06fe) (w 0x48a00fc5e3003d 0x96001818b0d4e 0xb6a017c1bb1449 0x1fa01ac0030382)))) (q (q (q (w 0x2c540468cad19e2 0x35743eb8777130e 0xe60dd8837105a 0x16d4493823311a5) (w 0x18440a580e5029e 0x17cc007892517ae 0x4c0018fc11236 0xba01ec007120e)) (q (w 0x4dc619402f89d2 0xe1c3538a9b04ca 0x96c0c588690d1e 0x106407381410c2a) (w 0xa0c38e8a291236 0x449089270072 0xbc27481bb0be6 0xf40018013001a))) (q (q (w 0x4e4918907000e 0x156c17a8e1f05f9 0x7c34a8a0a805f 0x249c01ec2030552) (w 0x156c00d403f8376 0xfc4928717029e 0x3c00689190106 0x6e0018013000e)) (q (w 0x5446648b150119 0x6ec3e787bb0ede 0x16c1918738807f 0xe3c39787db0fca) (w 0x346c65680d5018a 0xfc4f88987097e 0x3aa42b8841b0932 0xa0c54b803902ea)))))) (q (q (q (q (q (w 0xf410182a909d2 0x156c06840398376 0xe4041801b124a 0x3401e8919124e) (w 0x6ec32c85610b2e 0x248400780070026 0x4ea009c9070002 0xc0ab401b8006)) (q (w 0xfe001815a8073 0x572020c0030611 0xc0b240438006 0x126001816a808b) (w 0x60a025c00302d9 0xc12d404d8006 0x146009891c8007 0x413c4b4853b0e5d))) (q (q (w 0x27c458c80d5018a 0x1f0483483a1074e 0x434183853d0f76 0x38ac02840538406) (w 0x166007802c80ab 0x41a44f88303006d 0x14f418383a70f76 0x10fc00c8203021a)) (q (w 0x3c2cb89191236 0x248435b8361000e 0x15402c800d0002 0xde6d980488033) (w 0xdc0018f4b0049 0x234c2a7800f03ee 0x249c0078919012a 0x642f987291236)))) (q (q (q (w 0x248c028800700aa 0xb547e14003920e 0x178c01e801f05a6 0x24841b082030c5a) (w 0x4003800d0006 0x295c14680208033 0x540f78526803f 0x12c017804f06de)) (q (w 0x8600c8926802b 0x3a438f84ab008d 0x12ac000800f002a 0xc32c80a10e3e) (w 0x1344014854701d2 0x1b6200ac02100a2 0x1ad431584d91e4e 0x3c1454e8dc90b12))) (q (q (w 0x234c45181c306b2 0x43404a8fe500a6 0x80c2a782a91236 0x28400c85971232) (w 0x12c49286591c4e 0x400a80070e3e 0x840078003001a 0x4490801300a2)) (q (w 0x33dc7484003920e 0x24001400f80be 0x1a009c91f0007 0x56001800d0082) (w 0x40c1cf8255060d 0x66101849d0936 0x7ca00ac0151239 0x28941148aff0c0e))))) (q (q (q (q (w 0xd842f086b7166e 0x80c11640218406 0xbec01840258c5a 0x4003800b002a) (w 0x3e153800e805f 0x146401f80db078d 0x80c007403184fe 0x4cc2d289211146)) (q (w 0x2464000824b0392 0x340188549000a 0x2c0178925000e 0xbc2ee8e02800b) (w 0x2482002c91b000a 0xbc2b088d30042 0x6b40e180010026 0xbc00685490496))) (q (q (w 0x427c484400f800a 0x261c36c84d909ea 0x234445088010f9e 0x92c00481c30392) (w 0xbc0078549001a 0x248c48d80050d6e 0x337c6918ed8800b 0x38d418387bb13e2)) (q (w 0x163c2f085c50406 0x25a007c43f021a 0x3bfc37c83f90802 0x1b6427284f7077e) (w 0x1f4c4dd89870ebe 0xa9c40087cd0f9e 0x863d386b700be 0x1f4473580c1178d)))) (q (q (q (w 0xdfc29b85350c0e 0x1468b8b371566 0x922018c0130d6e 0x26cc23c86170a9a) (w 0xa447ee801b0b06 0x12c439485110f96 0x44019403d8006 0xd8401780011242)) (q (w 0xd8c1ae8020807f 0x72446888a10062 0x9c55c80230022 0xf449286b7007e) (w 0xbc39480050026 0x3a008c007001a 0x14a429a88a30422 0x24840198f7d1a92))) (q (q (w 0xbc39480011232 0x43400986b7001a 0xb40038361000a 0x241c00284810022) (w 0x6c14840058012 0x160028922801f 0x243c4a68011804a 0x14e4002401b8006)) (q (w 0x2424008819c8043 0x2494082800c8023 0x12ac00080050cb2 0x12011c003005e) (w 0x449083610076 0x8e00989070046 0x8a012c9c11221 0x6a011c91b0012))))))) (q (q (q (q (q (w 0x44a680050bc6 0x1c94007401b8006 0x1432c84b110b6 0x2492007c003005e) (w 0x4c00080250042 0x14154800f124a 0xaa4012400f801a 0x3c2f280111f82)) (q (w 0x3400d80050046 0x447e08e5f0002 0x34154801b0bca 0x240118005001e) (w 0xf1c2aa8044800b 0x1c6401c8dd716d6 0xf2c53a400f98c6 0x4630389890dba))) (q (q (w 0x1b43ff86091311 0x14493401b89e2 0x43473d808a8043 0x1ddc4be8fae8047) (w 0x20dc41587d70f86 0xb440664025821a 0x67c7a1876b004f 0xd6c012856f0836)) (q (w 0x6ec08680890046 0x9c00e402389de 0x8c2b1852f1e86 0x6ec086808909de) (w 0x6ec012856c803b 0xbe40158d968047 0x5a012c5fd20ba 0x5e006835f03fa)))) (q (q (q (w 0x9e00682a71fc9 0x10c01a8e491e39 0x33145df402b8382 0x261c3ea88371446) (w 0x1ddc150829912de 0x50c247876f0eea 0x34020810d0376 0x135c015402d8006)) (q (w 0x5c008801a8057 0x15c01588d309e2 0x24940c08d9b005a 0x9c1d088a3001e) (w 0x241c08682030b8a 0x1040dd891f0bc2 0x84180891d000e 0x24001800d1246))) (q (q (w 0x9ac0cb8028801f 0x12c4846872116d2 0x5e39080b28023 0x5c0e480271145) (w 0x80c008891b021a 0x1c25883010bc2 0x3c0108923123e 0x24001800d120e)) (q (w 0xc84737400f9232 0x3400180010e3e 0x14a400e80228023 0x249402682c311a6) (w 0x247c020810d0cb2 0xc00680011242 0xc3a8800c802f 0x247400b800a8037))))) (q (q (q (q (w 0x5e0108007001e 0x1bdc110802504e1 0x219c4fb8cf3064e 0x295c4b78aeb0ee2) (w 0x1f443e987d512fa 0x2ec00d87cd0f9e 0x3400785fd0082 0x24740dd8a990006)) (q (w 0x3c1548017123e 0x5e001800d000e 0x1432c8011124d 0x3e48c8017001e) (w 0x3b8411d8fb51915 0x2ee43dd87971096 0x13fc0eb81dd038a 0x80c43286310c5e))) (q (q (w 0x3400d85fd0b1e 0x404c43e4011801e 0x10fc2c780111f52 0x3c00685fd0552) (w 0x5624080148023 0x1c4c4ce83590031 0x7c55e4017801a 0x163c10180170c56)) (q (w 0xc04483800d0a8e 0x2426885dd0026 0xdcc1ac824b035a 0x12ac38f85470002) (w 0x41908021002a 0x34010801509a2 0xa0c02040098006 0x2474001800f001a)))) (q (q (w 0x3c0048083000e 0xe00580011242 0x1d200ac0091235 0x78c2a7803703ee) (w 0x234c45181cf086a 0x1c0868095004e 0x80c0018729124e 0x3c00a80130bc2)) (w 0x52001c00d000a 0x4c00480830022 0x24840018923001e 0xb0002))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h30 h32 h36 h44 h58 h59 h64 h79 h92 h100 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have good : Claims4 f s2753000 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R u1 Z3 1),(R u1 Z3 1)⟩,Z944,(R u37 Z1974 37),Z2766⟩,⟨⟨(R u79 Z331 79),Z3875,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1142 21),Z2170,Z2899⟩,⟨⟨Z506,Z4046,Z506,Z506⟩,(R (R Z1363 u28 28) u59 59),Z2355,Z3239⟩,⟨Z712,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2479,Z3452⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3747,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z985 u81 81),Z2026,Z2798⟩,⟨⟨Z402,Z3902,Z402,Z402⟩,(R u32 Z1193 32),(R Z2221 u123 123),(R u121 Z2940 121)⟩,⟨⟨Z547,(R (R Z4107 u36 36) u100 100),Z547,Z547⟩,(R u124 (R u92 Z1440 92) 124),Z2375,Z3298⟩,⟨(R u79 Z771 79),Z1782,(R Z2563 u58 58),Z3519⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3778,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u92 Z1020 92),(R u57 Z2070 57),Z2838⟩,⟨⟨Z460,Z3931,Z460,Z460⟩,(R Z1233 u96 96),(R u37 Z2291 37),(R u57 Z3124 57)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4132,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1532,Z2411,Z3328⟩,⟨(R u79 Z805 79),(R u101 Z1889 101),(R Z2615 u59 59),Z3578⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3826,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1086 21),(R (R Z2138 u44 44) u58 58),Z2869⟩,⟨⟨Z480,Z3959,Z480,Z480⟩,Z1296,Z2335,Z3187⟩,⟨Z651,(R u32 Z1560 32),Z2435,Z3403⟩,⟨Z901,(R u101 Z1934 101),Z2651,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,Z954,(R u101 Z1988 101),Z2771⟩,⟨⟨Z336,Z3879,Z336,Z336⟩,(R u85 Z1157 85),(R (R Z2194 u44 44) u59 59),Z2908⟩,⟨⟨Z520,Z4054,Z520,Z520⟩,(R u92 Z1368 92),Z2361,Z3251⟩,⟨Z720,Z1729,Z2485,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,(R u65 Z64 65),(R u65 Z64 65)⟩,Z992,Z2045,(R Z2804 u117 117)⟩,⟨⟨(R u1 Z408 1),Z3909,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1200 32),Z2253,(R u121 Z2944 121)⟩,⟨⟨(R u79 Z555 79),Z4114,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u21 Z1461 21),Z2382,(R u124 Z3307 124)⟩,⟨(R u79 Z775 79),(R (R Z1787 u33 33) u36 36),Z2583,Z3546⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3784,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1044 21),(R u57 Z2083 57),Z2842⟩,⟨⟨Z466,Z3938,Z466,Z466⟩,(R u57 Z1242 57),(R u101 Z2310 101),(R u121 Z3143 121)⟩,⟨⟨(R u92 Z597 92),Z4139,(R u92 Z597 92),(R u92 Z597 92)⟩,Z1544,(R u79 Z2415 79),Z3337⟩,⟨(R u79 Z812 79),Z1905,Z2626,Z3608⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3830,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1107 85),(R (R Z2143 u44 44) u58 58),(R Z2883 u64 64)⟩,⟨⟨Z489,Z4023,Z489,Z489⟩,(R (R Z1312 u28 28) u58 58),Z2341,(R Z3205 u122 122)⟩,⟨Z678,(R Z1579 u15 15),(R (R Z2456 u44 44) u64 64),Z3427⟩,⟨Z924,(R u101 Z1938 101),(R u124 Z2675 124),Z3644⟩⟩⟩,⟨⟨⟨⟨Z35,Z3716,Z35,Z35⟩,Z969,(R u101 Z1998 101),Z2790⟩,⟨⟨(R Z349 u69 69),Z3883,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1168 85),Z2201,(R u57 Z2923 57)⟩,⟨⟨Z532,Z4058,Z532,Z532⟩,(R u92 Z1373 92),Z2367,(R Z3260 u123 123)⟩,⟨(R u79 Z753 79),Z1755,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1001,Z2052,Z2813⟩,⟨⟨(R u65 Z434 65),Z3917,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1215,(R u124 Z2261 124),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨Z562,Z4120,Z562,Z562⟩,(R u85 Z1481 85),Z2388,Z3319⟩,⟨Z790,Z1810,(R Z2591 u122 122),Z3566⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3792,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),(R u121 Z2102 121),Z2852⟩,⟨⟨Z472,Z3945,Z472,Z472⟩,(R Z1256 u17 17),(R u101 Z2317 101),Z3158⟩,⟨⟨Z613,Z4146,Z613,Z613⟩,(R Z1548 u96 96),Z2420,Z3351⟩,⟨Z821,(R u37 Z1909 37),Z2639,Z3616⟩⟩,⟨⟨⟨Z284,Z3835,Z284,Z284⟩,(R u85 Z1111 85),Z2152,Z2887⟩,⟨⟨Z496,Z4030,Z496,Z496⟩,(R u92 Z1317 92),Z2345,(R Z3210 u122 122)⟩,⟨(R Z697 u30 30),(R u79 Z1596 79),(R (R Z2461 u44 44) u64 64),Z3434⟩,⟨Z929,Z1957,(R u124 Z2682 124),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,Z980,Z2011,Z2794⟩,⟨⟨Z389,Z3895,Z389,Z389⟩,(R u32 Z1187 32),Z2214,(R u57 Z2927 57)⟩,⟨⟨(R u79 Z539 79),(R (R Z4103 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,(R u124 (R u92 Z1429 92) 124),Z2371,Z3292⟩,⟨(R u79 Z759 79),(R (R Z1760 u97 97) u100 100),Z2548,Z3510⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1013 u28 28),(R Z2059 u100 100),Z2824⟩,⟨⟨(R u65 Z449 65),Z3924,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1224,(R Z2271 u100 100),(R u57 Z3111 57)⟩,⟨⟨Z570,Z4125,Z570,Z570⟩,(R u85 Z1488 85),(R Z2404 u15 15),Z3323⟩,⟨Z795,(R u37 Z1873 37),Z2600,Z3572⟩⟩,⟨⟨⟨Z146,Z3820,Z146,Z146⟩,Z1076,Z2117,Z2859⟩,⟨⟨Z476,Z3952,Z476,Z476⟩,(R u121 Z1277 121),Z2329,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4153,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1553,(R u79 Z2426 79),Z3375⟩,⟨Z897,(R u37 Z1913 37),(R Z2645 u123 123),Z3620⟩⟩,⟨⟨⟨Z293,Z3866,Z293,Z293⟩,(R u21 Z1130 21),(R Z2166 u122 122),Z2893⟩,⟨⟨Z500,(R (R Z4038 u36 36) u100 100),Z500,Z500⟩,(R Z1339 u122 122),Z2351,(R (R Z3232 u59 59) u64 64)⟩,⟨Z706,(R Z1601 u96 96),Z2474,Z3443⟩,⟨(R Z933 u81 81),(R u37 Z1961 37),(R Z2696 u100 100),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,Z945,(R u101 Z1985 101),Z2767⟩,⟨⟨Z333,Z3876,Z333,Z333⟩,(R u21 Z1143 21),Z2188,Z2900⟩,⟨⟨Z512,Z4048,Z512,Z512⟩,(R (R Z1364 u28 28) u59 59),Z2356,Z3240⟩,⟨Z713,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2482,Z3454⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3749,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z988 u81 81),Z2031,Z2799⟩,⟨⟨Z403,(R (R Z3906 u36 36) u100 100),Z403,Z403⟩,(R u32 Z1196 32),(R Z2222 u123 123),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z550 79),(R (R Z4110 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R u92 Z1441 92) u96 96),Z2377,(R u124 Z3301 124)⟩,⟨(R u79 Z772 79),Z1783,(R Z2565 u58 58),Z3521⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3780,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1023 92),(R u57 Z2074 57),Z2839⟩,⟨⟨Z462,Z3932,Z462,Z462⟩,(R Z1234 u96 96),(R u37 Z2296 37),(R u121 Z3132 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4133,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1533,(R u79 Z2412 79),Z3331⟩,⟨(R u79 Z807 79),(R u101 Z1891 101),(R Z2616 u59 59),Z3579⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3827,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1103 85),(R (R Z2140 u44 44) u58 58),Z2872⟩,⟨⟨Z481,Z3960,Z481,Z481⟩,(R (R Z1309 u28 28) u30 30),Z2336,Z3188⟩,⟨(R u79 Z656 79),(R u32 Z1562 32),Z2437,Z3412⟩,⟨Z903,(R u101 Z1935 101),Z2654,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,Z956,(R u101 Z1995 101),(R Z2776 u53 53)⟩,⟨⟨(R u79 Z343 79),Z3880,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1159 85),(R (R Z2195 u44 44) u59 59),Z2909⟩,⟨⟨Z521,Z4055,Z521,Z521⟩,(R u92 Z1369 92),Z2362,Z3252⟩,⟨Z721,Z1732,Z2486,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,Z995,Z2046,Z2806⟩,⟨⟨(R u1 Z417 1),Z3910,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1202 32),(R u124 Z2255 124),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u79 Z556 79),Z4115,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u21 Z1467 21),Z2383,(R Z3314 u96 96)⟩,⟨(R u79 Z776 79),(R (R Z1788 u33 33) u36 36),Z2586,Z3559⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3786,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1046 21),(R u121 Z2093 121),Z2849⟩,⟨⟨Z469,Z3939,Z469,Z469⟩,(R u57 Z1245 57),(R u101 Z2311 101),(R u121 Z3144 121)⟩,⟨⟨(R u92 Z599 92),Z4140,(R u92 Z599 92),(R u92 Z599 92)⟩,Z1545,Z2416,Z3339⟩,⟨Z814,(R u37 Z1906 37),Z2630,Z3613⟩⟩,⟨⟨⟨Z247,Z3831,Z247,Z247⟩,(R u85 Z1108 85),Z2144,(R Z2884 u64 64)⟩,⟨⟨Z491,Z4024,Z491,Z491⟩,(R (R Z1313 u30 30) u58 58),Z2342,(R Z3206 u122 122)⟩,⟨Z684,(R u79 Z1591 79),(R Z2457 u44 44),Z3428⟩,⟨Z925,(R u101 Z1939 101),Z2677,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3718,(R u1 Z36 1),(R u1 Z36 1)⟩,Z971,(R u101 Z1999 101),Z2791⟩,⟨⟨Z371,Z3884,Z371,Z371⟩,(R u85 Z1170 85),Z2205,(R u57 Z2924 57)⟩,⟨⟨(R Z533 u15 15),Z4061,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u92 Z1375 92),Z2368,(R Z3262 u123 123)⟩,⟨(R u79 Z754 79),Z1756,(R u121 Z2516 121),Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1008,Z2053,Z2814⟩,⟨⟨(R u65 Z437 65),Z3918,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1218,Z2262,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z565,Z4122,Z565,Z565⟩,(R u85 Z1482 85),Z2390,Z3320⟩,⟨(R u32 Z791 32),Z1811,(R Z2592 u122 122),Z3568⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1062 85),(R u121 Z2106 121),(R Z2855 u117 117)⟩,⟨⟨Z473,(R (R Z3949 u36 36) u100 100),Z473,Z473⟩,(R u121 Z1268 121),(R u101 Z2320 101),Z3166⟩,⟨⟨Z618,Z4147,Z618,Z618⟩,(R Z1549 u96 96),(R u79 Z2421 79),Z3352⟩,⟨Z883,(R u37 Z1910 37),(R Z2641 u123 123),Z3617⟩⟩,⟨⟨⟨Z286,Z3841,Z286,Z286⟩,(R u85 Z1112 85),Z2154,Z2888⟩,⟨⟨Z497,Z4032,Z497,Z497⟩,(R u92 Z1325 92),Z2346,Z3211⟩,⟨Z698,Z1597,Z2462,Z3436⟩,⟨(R Z930 u81 81),Z1958,(R u124 Z2684 124),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3724,(R u1 Z41 1),(R u1 Z41 1)⟩,Z981,Z2019,Z2795⟩,⟨⟨Z393,Z3896,Z393,Z393⟩,Z1189,(R Z2217 u123 123),(R u57 Z2928 57)⟩,⟨⟨Z542,(R (R Z4104 u36 36) u100 100),Z542,Z542⟩,(R u124 (R u92 Z1430 92) 124),Z2372,Z3293⟩,⟨(R u79 Z760 79),(R (R Z1761 u97 97) u100 100),Z2553,Z3512⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1014 u28 28),(R Z2060 u100 100),(R Z2829 u53 53)⟩,⟨⟨(R u65 Z450 65),(R (R Z3928 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1227,Z2276,(R u57 Z3112 57)⟩,⟨⟨Z576,Z4126,Z576,Z576⟩,(R u85 Z1490 85),(R Z2406 u15 15),Z3325⟩,⟨(R u32 Z796 32),(R u37 Z1875 37),Z2601,Z3574⟩⟩,⟨⟨⟨Z149,Z3823,Z149,Z149⟩,(R u21 Z1077 21),Z2124,Z2860⟩,⟨⟨Z477,Z3953,Z477,Z477⟩,(R u121 Z1280 121),Z2330,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u79 Z645 79),Z4163,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u32 Z1554 32),(R u79 Z2427 79),Z3378⟩,⟨Z898,(R u37 Z1915 37),(R Z2646 u123 123),Z3632⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3868,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1131 21),(R Z2167 u122 122),Z2894⟩,⟨⟨Z503,Z4040,Z503,Z503⟩,Z1341,Z2352,(R (R Z3233 u59 59) u64 64)⟩,⟨Z707,(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2475,Z3445⟩,⟨Z936,(R u37 Z1969 37),Z2753,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3707,(R u1 Z9 1),(R u1 Z9 1)⟩,Z946,(R u101 Z1986 101),Z2768⟩,⟨⟨(R u79 Z334 79),Z3877,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1144 21),(R (R Z2191 u44 44) u59 59),Z2906⟩,⟨⟨Z515,Z4049,Z515,Z515⟩,(R (R Z1365 u28 28) u59 59),Z2358,Z3245⟩,⟨Z718,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2483,Z3456⟩⟩,⟨⟨⟨Z61,Z3752,Z61,Z61⟩,Z989,(R Z2033 u36 36),(R Z2802 u117 117)⟩,⟨⟨Z404,Z3907,Z404,Z404⟩,(R u32 Z1197 32),Z2250,(R u121 Z2942 121)⟩,⟨⟨(R u79 Z551 79),(R (R Z4112 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1447,Z2379,(R u124 Z3302 124)⟩,⟨(R u79 Z773 79),Z1784,(R Z2567 u58 58),Z3524⟩⟩,⟨⟨⟨Z113,Z3782,Z113,Z113⟩,(R u92 Z1033 92),(R u57 Z2076 57),Z2840⟩,⟨⟨Z463,Z3933,Z463,Z463⟩,Z1235,(R u101 Z2304 101),(R u121 Z3137 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4134,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1536,Z2413,Z3333⟩,⟨(R u79 Z808 79),(R u101 Z1895 101),(R Z2618 u59 59),Z3589⟩⟩,⟨⟨⟨Z172,Z3828,Z172,Z172⟩,(R u85 Z1104 85),(R (R Z2141 u44 44) u58 58),(R Z2880 u64 64)⟩,⟨⟨Z484,Z4018,Z484,Z484⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2339,Z3192⟩,⟨(R Z669 u69 69),Z1566,Z2439,Z3417⟩,⟨(R Z906 u17 17),(R u101 Z1936 101),Z2660,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z957 u17 17),(R u101 Z1996 101),(R Z2777 u53 53)⟩,⟨⟨(R u79 Z344 79),Z3881,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1166 85),Z2197,Z2910⟩,⟨⟨Z522,Z4056,Z522,Z522⟩,(R u92 Z1370 92),Z2365,(R Z3258 u123 123)⟩,⟨Z722,(R (R Z1734 u33 33) u36 36),Z2487,Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,Z996,Z2047,Z2811⟩,⟨⟨(R u1 Z421 1),Z3914,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1205,Z2256,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨(R u79 Z557 79),Z4116,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1470 u30 30),Z2385,Z3317⟩,⟨Z777,Z1808,(R Z2588 u122 122),Z3563⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3787,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1050 21),(R u121 Z2096 121),Z2850⟩,⟨⟨Z470,Z3943,Z470,Z470⟩,(R u57 Z1248 57),(R u101 Z2313 101),(R u121 Z3150 121)⟩,⟨⟨(R u92 Z603 92),Z4141,(R u92 Z603 92),(R u92 Z603 92)⟩,Z1546,(R u79 Z2417 79),Z3341⟩,⟨Z816,(R u37 Z1907 37),Z2632,Z3614⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3832,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1109 85),Z2145,(R Z2885 u64 64)⟩,⟨⟨Z492,Z4025,Z492,Z492⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2343,(R Z3207 u122 122)⟩,⟨(R Z692 u30 30),Z1592,(R (R Z2458 u44 44) u64 64),Z3432⟩,⟨Z927,(R u101 Z1940 101),(R u124 Z2678 124),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,Z972,(R u101 Z2000 101),Z2792⟩,⟨⟨Z372,Z3885,Z372,Z372⟩,(R u85 Z1171 85),Z2207,(R u57 Z2925 57)⟩,⟨⟨(R Z534 u15 15),Z4063,(R Z534 u15 15),(R Z534 u15 15)⟩,(R Z1393 u123 123),Z2369,(R Z3263 u123 123)⟩,⟨(R u79 Z755 79),Z1757,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3508⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1010 u28 28),Z2057,Z2815⟩,⟨⟨(R u65 Z440 65),Z3922,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1220,(R u124 Z2265 124),Z3105⟩,⟨⟨Z566,Z4123,Z566,Z566⟩,(R u85 Z1484 85),Z2394,Z3321⟩,⟨(R u32 Z793 32),(R (R Z1813 u97 97) u100 100),(R Z2593 u122 122),Z3569⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R u121 Z2109 121),(R Z2856 u117 117)⟩,⟨⟨Z474,Z3950,Z474,Z474⟩,(R u121 Z1271 121),(R u101 Z2322 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4150,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R Z1550 u96 96),(R u79 Z2424 79),Z3357⟩,⟨Z894,(R u37 Z1911 37),(R Z2642 u123 123),Z3618⟩⟩,⟨⟨⟨Z287,Z3854,Z287,Z287⟩,Z1128,Z2158,Z2889⟩,⟨⟨Z498,Z4033,Z498,Z498⟩,(R u92 Z1326 92),Z2348,Z3227⟩,⟨Z701,(R u79 Z1598 79),Z2464,Z3437⟩,⟨(R Z931 u81 81),(R u37 Z1959 37),(R u124 Z2688 124),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3742,(R u1 Z42 1),(R u1 Z42 1)⟩,Z982,Z2020,Z2796⟩,⟨⟨Z400,Z3900,Z400,Z400⟩,(R u32 Z1190 32),(R Z2219 u123 123),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z543 79),(R (R Z4105 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,(R u124 (R u92 Z1435 92) 124),Z2373,(R u124 Z3295 124)⟩,⟨(R u79 Z765 79),(R (R Z1762 u97 97) u100 100),Z2560,Z3515⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3775,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1015 u28 28),Z2064,(R Z2832 u53 53)⟩,⟨⟨Z455,Z3929,Z455,Z455⟩,(R Z1229 u96 96),(R u37 Z2278 37),(R u57 Z3117 57)⟩,⟨⟨(R Z586 u28 28),Z4129,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u85 Z1493 85),(R Z2408 u15 15),Z3326⟩,⟨(R u32 Z797 32),(R u37 Z1879 37),Z2604,Z3575⟩⟩,⟨⟨⟨Z155,Z3824,Z155,Z155⟩,(R u21 Z1080 21),Z2126,Z2862⟩,⟨⟨Z478,Z3954,Z478,Z478⟩,(R Z1282 u81 81),Z2332,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u79 Z647 79),Z4164,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u32 Z1557 32),(R u79 Z2428 79),Z3384⟩,⟨Z899,(R u101 Z1932 101),Z2647,Z3633⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3873,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1133 21),(R Z2168 u122 122),Z2897⟩,⟨⟨Z504,Z4041,Z504,Z504⟩,Z1352,Z2353,(R (R Z3234 u59 59) u64 64)⟩,⟨Z708,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2476,Z3446⟩,⟨Z941,(R u37 Z1970 37),Z2764,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3708,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z953,(R u101 Z1987 101),Z2770⟩,⟨⟨(R u79 Z335 79),Z3878,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1156 85),(R (R Z2193 u44 44) u59 59),Z2907⟩,⟨⟨Z516,(R (R Z4053 u36 36) u100 100),Z516,Z516⟩,(R (R Z1366 u28 28) u59 59),Z2359,Z3246⟩,⟨Z719,Z1712,Z2484,Z3458⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,Z990,(R Z2034 u36 36),(R Z2803 u117 117)⟩,⟨⟨Z405,Z3908,Z405,Z405⟩,(R u32 Z1199 32),(R u124 Z2252 124),(R u121 Z2943 121)⟩,⟨⟨Z554,(R (R Z4113 u36 36) u100 100),Z554,Z554⟩,(R u21 Z1458 21),Z2380,Z3304⟩,⟨(R u79 Z774 79),Z1785,Z2579,Z3525⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3783,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1038,(R u57 Z2080 57),Z2841⟩,⟨⟨Z465,Z3936,Z465,Z465⟩,(R u57 Z1239 57),(R u101 Z2307 101),(R u121 Z3138 121)⟩,⟨⟨(R u92 Z594 92),Z4137,(R u92 Z594 92),(R u92 Z594 92)⟩,Z1543,Z2414,Z3334⟩,⟨(R u79 Z810 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2619 u59 59),Z3591⟩⟩,⟨⟨⟨Z178,Z3829,Z178,Z178⟩,(R u85 Z1106 85),(R Z2142 u58 58),(R Z2881 u64 64)⟩,⟨⟨Z486,(R (R Z4022 u36 36) u100 100),Z486,Z486⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2340,Z3198⟩,⟨Z671,Z1571,Z2450,Z3424⟩,⟨Z922,(R u101 Z1937 101),Z2674,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3715,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z959 u17 17),(R u101 Z1997 101),(R Z2778 u53 53)⟩,⟨⟨(R u79 Z346 79),Z3882,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1167 85),Z2198,Z2911⟩,⟨⟨Z528,Z4057,Z528,Z528⟩,(R u92 Z1372 92),Z2366,(R Z3259 u123 123)⟩,⟨Z723,(R (R Z1735 u33 33) u36 36),(R u57 Z2490 57),Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,Z999,Z2051,Z2812⟩,⟨⟨Z429,Z3916,Z429,Z429⟩,Z1214,(R u124 Z2259 124),(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨Z558,Z4117,Z558,Z558⟩,(R u85 Z1475 85),Z2387,Z3318⟩,⟨(R u32 Z789 32),Z1809,(R Z2589 u122 122),Z3564⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3789,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2100 121),Z2851⟩,⟨⟨Z471,Z3944,Z471,Z471⟩,(R u57 Z1251 57),(R u101 Z2316 101),(R Z3155 u117 117)⟩,⟨⟨(R u92 Z605 92),Z4144,(R u92 Z605 92),(R u92 Z605 92)⟩,(R Z1547 u96 96),(R u79 Z2418 79),Z3342⟩,⟨Z818,(R u37 Z1908 37),Z2636,Z3615⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3833,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1110 85),Z2148,Z2886⟩,⟨⟨Z495,Z4026,Z495,Z495⟩,(R u92 Z1316 92),Z2344,(R Z3209 u122 122)⟩,⟨(R Z694 u30 30),(R u79 Z1595 79),(R (R Z2460 u44 44) u64 64),Z3433⟩,⟨Z928,(R u101 Z1941 101),Z2680,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3721,(R u1 Z38 1),(R u1 Z38 1)⟩,Z979,Z2009,Z2793⟩,⟨⟨Z378,Z3886,Z378,Z378⟩,Z1182,Z2211,(R u57 Z2926 57)⟩,⟨⟨(R Z538 u15 15),Z4064,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u124 (R u92 Z1424 92) 124),Z2370,(R u124 Z3291 124)⟩,⟨(R u79 Z756 79),Z1758,Z2541,Z3509⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,(R Z1011 u28 28),(R Z2058 u100 100),Z2823⟩,⟨⟨(R u65 Z446 65),Z3923,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1221,(R u124 Z2268 124),(R u57 Z3106 57)⟩,⟨⟨Z567,Z4124,Z567,Z567⟩,(R u85 Z1487 85),Z2399,Z3322⟩,⟨(R u32 Z794 32),(R (R Z1814 u97 97) u100 100),Z2594,Z3570⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2112 u97 97),(R Z2858 u117 117)⟩,⟨⟨Z475,Z3951,Z475,Z475⟩,(R u121 Z1274 121),Z2325,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4152,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R Z1552 u96 96),Z2425,Z3372⟩,⟨Z896,(R u37 Z1912 37),(R Z2644 u123 123),Z3619⟩⟩,⟨⟨⟨Z288,Z3861,Z288,Z288⟩,Z1129,(R Z2164 u122 122),Z2892⟩,⟨⟨Z499,Z4034,Z499,Z499⟩,(R u92 Z1328 92),Z2349,Z3231⟩,⟨Z705,(R u79 Z1599 79),Z2472,Z3439⟩,⟨(R Z932 u81 81),(R u37 Z1960 37),(R u124 Z2691 124),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3746,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z983 u81 81),Z2025,Z2797⟩,⟨⟨Z401,Z3901,Z401,Z401⟩,(R u32 Z1191 32),(R Z2220 u123 123),(R u121 Z2939 121)⟩,⟨⟨(R u79 Z545 79),(R (R Z4106 u36 36) u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u124 (R u92 Z1436 92) 124),Z2374,(R u124 Z3296 124)⟩,⟨(R u79 Z766 79),Z1765,(R Z2562 u58 58),Z3517⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3776,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 Z1017 92),(R u57 Z2067 57),Z2837⟩,⟨⟨Z459,Z3930,Z459,Z459⟩,(R Z1230 u96 96),(R u37 Z2287 37),(R u57 Z3118 57)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4131,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1496,Z2409,Z3327⟩,⟨(R u79 Z804 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2613,Z3577⟩⟩,⟨⟨⟨Z158,Z3825,Z158,Z158⟩,(R u21 Z1083 21),Z2135,Z2863⟩,⟨⟨Z479,Z3957,Z479,Z479⟩,Z1288,Z2333,Z3186⟩,⟨⟨(R u79 Z648 79),Z4167,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u32 Z1558 32),Z2429,Z3395⟩,⟨Z900,(R u101 Z1933 101),Z2648,Z3635⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u15 15),Z3874,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u21 Z1140 21),(R Z2169 u122 122),Z2898⟩,⟨⟨Z505,Z4042,Z505,Z505⟩,Z1358,Z2354,(R (R Z3236 u59 59) u64 64)⟩,⟨Z709,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2477,Z3449⟩,⟨Z943,(R u37 Z1972 37),Z2765,Z3690⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
