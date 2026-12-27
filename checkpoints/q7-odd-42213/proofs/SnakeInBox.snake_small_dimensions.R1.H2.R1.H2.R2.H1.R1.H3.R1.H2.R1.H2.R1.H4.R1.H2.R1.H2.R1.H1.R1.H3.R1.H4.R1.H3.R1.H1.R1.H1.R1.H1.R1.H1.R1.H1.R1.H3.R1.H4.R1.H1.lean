import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2751466 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643981342) (lf 57349) (lf 57349)) (lf 7583703085) (lf 14832804051) (lf 2072701)) (node (node (lf 1204243) (lf 12214362166) (lf 1204243) (lf 1204243)) (lf 136901614297257) (lf 139103053717709) (lf 3162395)) (node (node (lf 1286173) (lf 15772467302) (lf 1286173) (lf 1286173)) (lf 4228358193) (lf 1108016365720617126) (lf 3391829)) (node (lf 97318121824421) (lf 7315628109) (lf 62129856946257) (lf 3441023))) (node (node (node (lf 4630585349) (lf 14362632278) (lf 4630585349) (lf 4630585349)) (lf 3959857203) (lf 15101255833) (lf 2089087)) (node (node (lf 46732801187861) (lf 14362894422) (lf 46732801187861) (lf 46732801187861)) (lf 12685107355) (lf 69825364451415) (lf 3522857)) (node (node (lf 319523) (lf 138555109113976) (lf 319523) (lf 319523)) (lf 1613893) (lf 909419) (lf 3473761)) (node (lf 10994736881380318609442) (lf 7449862223) (lf 9445818464107209818288) (lf 12080840756))) (node (node (node (lf 4764917767) (lf 16912769148) (lf 4764917767) (lf 4764917767)) (lf 1387137825643986964) (lf 6376104027) (lf 141304359002361)) (node (node (lf 117110136348821) (lf 126458065109076) (lf 117110136348821) (lf 117110136348821)) (lf 8389107757) (lf 193520556818524) (lf 3359031)) (node (lf 125905692598437) (lf 15503909063) (lf 132507057823949) (lf 3342701)) (node (lf 11879686309) (lf 16174948559) (lf 1859795) (lf 10469269532))) (node (node (node (lf 92919001325701) (lf 138549740404776) (lf 92919001325701) (lf 92919001325701)) (lf 1396149973036613654) (lf 53332555767837) (lf 3252619)) (node (node (lf 118209782145159) (lf 125359358771296) (lf 118209782145159) (lf 118209782145159)) (lf 4228341791) (lf 129757741858980) (lf 3227973)) (node (lf 100617059377319) (lf 12175328519692063703106) (lf 69826438291535) (lf 3539321)) (node (lf 7449600047) (lf 5839151123) (lf 140754200477880) (lf 139648446742556)))) (node (node (node (node (lf 286739) (lf 11275624488) (lf 286739) (lf 286739)) (lf 91882494582086001678942224) (lf 990909030104334484) (lf 1711436586065559612)) (node (node (lf 10134659219) (lf 123157516910646) (lf 10134659219) (lf 10134659219)) (lf 136901614280857) (lf 9298167940976811344076) (lf 3326235)) (node (node (lf 10478164998020038557708) (lf 139653412798566) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 175926021685296) (lf 6913040425) (lf 3359063)) (node (lf 101716705222821) (lf 15906480325) (lf 7584194609) (lf 9663963152))) (node (node (node (lf 10000343173) (lf 15302156388) (lf 10000343173) (lf 10000343173)) (lf 12282405043) (lf 1843413) (lf 1720444884831944766)) (node (node (lf 86321931657363) (lf 15436636262) (lf 86321931657363) (lf 86321931657363)) (lf 12550824091) (lf 69825364418591) (lf 3260715)) (node (lf 1368227) (lf 15369609413) (lf 1958123) (lf 3195235)) (node (lf 1532079) (lf 14966972615) (lf 1007699) (lf 14228324436))) (node (node (node (lf 11208302727) (lf 100066832859176) (lf 11208302727) (lf 11208302727)) (lf 103916265447573) (lf 14832853203) (lf 141304358904033)) (node (node (lf 30238650327059) (lf 136353669906516) (lf 30238650327059) (lf 30238650327059)) (lf 95509714816837451367415836) (lf 6913040483) (lf 3522871)) (node (lf 125906229502117) (lf 8486466157489704943750) (lf 132507057627309) (lf 3342703)) (node (lf 11611185293) (lf 16174948557) (lf 17114800375) (lf 100066027552796))) (node (node (node (lf 11342585993) (lf 13087703092) (lf 11342585993) (lf 11342585993)) (lf 101717107859607) (lf 68725718556701) (lf 3350935)) (node (node (lf 12416393365) (lf 131956428636256) (lf 12416393365) (lf 12416393365)) (lf 8523341879) (lf 1892455) (lf 3227975)) (node (lf 127005875314855) (lf 1695939) (lf 140203907735783) (lf 3277179)) (node (lf 16040468655) (lf 14430134419) (lf 8389615675) (lf 12080021534)))) (node (node (node (node (lf 1335429) (lf 12215148598) (lf 1335429) (lf 1335429)) (lf 97318390276241) (lf 1540278906820018198) (lf 141304224653533)) (node (node (lf 14161240211) (lf 15772074038) (lf 14161240211) (lf 14161240211)) (lf 1116994424628740248) (lf 69825498701915) (lf 3522847)) (node (node (lf 8117414157133615890572) (lf 16644923512) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 565315) (lf 8121098341) (lf 3539287)) (node (lf 792726454291169416) (lf 8707854109071898083468) (lf 132507192107185) (lf 123154966773776))) (node (node (node (lf 13221601413) (lf 1925155) (lf 13221601413) (lf 13221601413)) (lf 12282388627) (lf 1745049) (lf 140204578824383)) (node (node (lf 117110136283283) (lf 16643981379) (lf 117110136283283) (lf 117110136283283)) (lf 4094124085) (lf 140202699612375) (lf 3227955)) (node (lf 29140078370853) (lf 125908377182341) (lf 68727060930661) (lf 3391845)) (node (lf 1053944579064430754) (lf 1712209) (lf 1666398938913718322) (lf 15436284006))) (node (node (node (lf 13355835527) (lf 117659019165736) (lf 13355835527) (lf 13355835527)) (lf 846777897163571348) (lf 9224371956933029675162) (lf 141303956250849)) (node (node (lf 47832447049751) (lf 125358687682646) (lf 47832447049751) (lf 47832447049751)) (lf 103915996946589) (lf 1876069) (lf 3350935)) (node (lf 8412490009117514285188) (lf 1630345) (lf 139104127393965) (lf 3391859)) (node (lf 15906218125) (lf 15101206673) (lf 17114783959) (lf 123155772080156))) (node (node (node (lf 17043571204103) (lf 125356405981236) (lf 17043571204103) (lf 17043571204103)) (lf 9076653869361651925142) (lf 123709890977949) (lf 3547567)) (node (node (lf 50029859676187) (lf 126459138850916) (lf 50029859676187) (lf 50029859676187)) (lf 69823216705567) (lf 13208364209366475784230) (lf 3195211)) (node (lf 127005875298439) (lf 1053962173398220994) (lf 140203907735727) (lf 3391869)) (node (lf 16040583343) (lf 51132995624981) (lf 114248139091603012690067514) (lf 14227767326)))) (node (node (node (node (lf 1335443) (lf 1597603) (lf 1335443) (lf 1335443)) (lf 1080961229026328744) (lf 1761493) (lf 1153060609606910140)) (node (node (lf 46731190509587) (lf 139650191573046) (lf 46731190509587) (lf 46731190509587)) (lf 4228341811) (lf 53332690001951) (lf 3326245)) (node (node (lf 88521223381137) (lf 17047576702) (lf 88521223381137) (lf 88521223381137)) (lf 1614019) (lf 1621357445350457384) (lf 3293533)) (node (lf 385069) (lf 7449747535) (lf 141303419117745) (lf 1245214))) (node (node (node (lf 7231862348606289805445) (lf 16107462768) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 29140480991253) (lf 16711950489) (lf 9445881521099733975230)) (node (node (lf 99516071190661) (lf 17047249022) (lf 99516071190661) (lf 99516071190661)) (lf 4094074925) (lf 1144037465621446862) (lf 3391797)) (node (lf 55528894275589) (lf 56630687883271) (lf 68726792429613) (lf 3342697)) (node (lf 3288702989) (lf 53331750395921) (lf 2023603) (lf 16644243576))) (node (node (node (lf 1122313) (lf 11275165736) (lf 1122313) (lf 1122313)) (lf 1499191) (lf 53332555816989) (lf 3162371)) (node (node (lf 100615582834835) (lf 131955757547606) (lf 100615582834835) (lf 100615582834835)) (lf 851282596235411612) (lf 13134568224772871192612) (lf 3506497)) (node (lf 30239321546759) (lf 647245) (lf 1957999) (lf 3408249)) (node (lf 3288719375) (lf 5839167571) (lf 16577650871) (lf 15771861020))) (node (node (node (lf 44533509398543) (lf 131953475846196) (lf 44533509398543) (lf 44533509398543)) (lf 101717107974313) (lf 139103322218709) (lf 3227925)) (node (node (lf 102814874558611) (lf 136354743648356) (lf 102814874558611) (lf 102814874558611)) (lf 140200551866551) (lf 1108016365720846534) (lf 3342667)) (node (lf 1384489) (lf 7315529805) (lf 8855513644349823500462) (lf 3539325)) (node (lf 3288719377) (lf 1531274456545771540) (lf 17114816731) (lf 15435874334))))) (node (node (node (node (node (lf 155653) (lf 16912449566) (lf 155653) (lf 155653)) (lf 3288670225) (lf 14295916693) (lf 68727732019293)) (node (node (lf 1543675923) (lf 13087719478) (lf 1543675923) (lf 1543675923)) (lf 136901614297241) (lf 121510330736797) (lf 3244315)) (node (node (lf 51129237069845) (lf 131956831289446) (lf 51129237069845) (lf 51129237069845)) (lf 175926021685296) (lf 9076870067985174806694) (lf 3424597)) (node (lf 101716168335525) (lf 14832771277) (lf 62129856946225) (lf 3506559))) (node (node (node (lf 2483200005) (lf 15033172003) (lf 2483200005) (lf 2483200005)) (lf 3557187603) (lf 2040023) (lf 69826438225983)) (node (node (lf 46732801122309) (lf 15033172035) (lf 46732801122309) (lf 46732801122309)) (lf 16845873339) (lf 52232909938719) (lf 3162411)) (node (node (lf 417827) (lf 139654620758136) (lf 417827) (lf 417827)) (lf 55531042086981) (lf 876643) (lf 3490145)) (node (lf 1433773) (lf 14027448519) (lf 1153054011731607728) (lf 12215058486))) (node (node (node (lf 4765048839) (lf 17046683683) (lf 4765048839) (lf 4765048839)) (lf 1387141674136010772) (lf 8255152219) (lf 141304359002353)) (node (node (lf 117110136283269) (lf 14227955796) (lf 117110136283269) (lf 117110136283269)) (lf 8389107741) (lf 193520556818512) (lf 3408183)) (node (lf 99517145063557) (lf 15503777927) (lf 132507057823917) (lf 3211631)) (node (lf 12685025453) (lf 14027448465) (lf 1859763) (lf 10940022812))) (node (node (node (lf 11342520453) (lf 139649252048936) (lf 11342520453) (lf 11342520453)) (lf 105015777091763) (lf 68725987057741) (lf 3260675)) (node (node (lf 963853893275631750) (lf 126458870415456) (lf 963853893275631750) (lf 963853893275631750)) (lf 8523341883) (lf 125909249589412) (lf 3293509)) (node (lf 96218610196615) (lf 1695949) (lf 69826438291503) (lf 3187075)) (node (lf 7449468943) (lf 14698586323) (lf 2056315) (lf 286750)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080021539) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318524493969) (lf 1761367) (lf 1711436585126035516)) (node (node (lf 12013707411) (lf 125356540198966) (lf 12013707411) (lf 12013707411)) (lf 136901614182553) (lf 8265136760400524181660) (lf 3440925)) (node (node (lf 8117288054694580748428) (lf 16107044971) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 21475344432) (lf 8121098343) (lf 3408215)) (node (lf 101716168319113) (lf 13758931085) (lf 7583965233) (lf 98965710602256))) (node (node (node (lf 11074084997) (lf 15435874339) (lf 11074084997) (lf 11074084997)) (lf 12550840499) (lf 16711950549) (lf 1720444884026638398)) (node (node (lf 99516071190675) (lf 1925187) (lf 99516071190675) (lf 99516071190675)) (lf 16845856923) (lf 140202833862875) (lf 3309867)) (node (lf 1466531) (lf 15369674949) (lf 1925347) (lf 3228003)) (node (lf 1925295) (lf 16040714439) (lf 1007667) (lf 14362542166))) (node (node (node (lf 13355786375) (lf 11274838056) (lf 13355786375) (lf 13355786375)) (lf 101716973625493) (lf 16846135515) (lf 141304224751857)) (node (node (lf 47830836371475) (lf 138552693194836) (lf 47830836371475) (lf 47830836371475)) (lf 103916399665309) (lf 106993846205060452603936802) (lf 3277117)) (node (lf 125905692565637) (lf 14027382981) (lf 139104127590605) (lf 3457393)) (node (lf 15906218149) (lf 132506252353741) (lf 16712130791) (lf 13087506460))) (node (node (node (lf 11342651529) (lf 116560312827956) (lf 11342651529) (lf 11342651529)) (lf 105015642742935) (lf 105181121531399715726917660) (lf 3416479)) (node (node (lf 10805780617) (lf 136354475212896) (lf 10805780617) (lf 10805780617)) (lf 4228243487) (lf 7449927751) (lf 3293511)) (node (lf 127004935774343) (lf 1794255) (lf 132507192058063) (lf 3309947)) (node (lf 12819226791) (lf 14698569875) (lf 8523833435) (lf 12214255646)))) (node (node (node (node (lf 1597573) (lf 548899) (lf 1597573) (lf 1597573)) (lf 132503030833321) (lf 1540282755446259734) (lf 141304224653501)) (node (node (lf 7748434236364146507923) (lf 131953610063926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1116994424494424216) (lf 53332690034719) (lf 3178789)) (node (node (lf 10551960982613777399830) (lf 16912449643) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 581699) (lf 7584129065) (lf 3391835)) (node (lf 828755251310133384) (lf 1695823) (lf 141303419363505) (lf 126453501706256))) (node (node (node (lf 11074183301) (lf 1335403) (lf 11074183301) (lf 11074183301)) (lf 12550824083) (lf 16711852185) (lf 140203773386943)) (node (node (lf 86321931657349) (lf 16644595832) (lf 86321931657349) (lf 86321931657349)) (lf 4094124061) (lf 140202699579599) (lf 3277107)) (node (lf 29139809902597) (lf 8412670172895966150788) (lf 68727060930637) (lf 3359079)) (node (lf 1417261) (lf 62128917192783) (lf 2056439) (lf 1245291))) (node (node (node (lf 11208417415) (lf 123156577386536) (lf 11208417415) (lf 11208417415)) (lf 828761849185206420) (lf 1810525) (lf 1157564759124345056)) (node (node (lf 47832446984199) (lf 126458199326806) (lf 47832446984199) (lf 47832446984199)) (lf 139100905971885) (lf 7315693637) (lf 3375425)) (node (lf 8412526040113556504708) (lf 1712325) (lf 8855504637150434525356) (lf 3506547)) (node (lf 1433647) (lf 16174948497) (lf 17114783927) (lf 125354795368476))) (node (node (node (lf 25840603766799) (lf 126455917625396) (lf 25840603766799) (lf 25840603766799)) (lf 9076626847213796245654) (lf 139103053766869) (lf 3383707)) (node (node (lf 10404224882845128286226) (lf 15301697636) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823216672815) (lf 131407143526599) (lf 3244363)) (node (lf 6715398561535624495238) (lf 1679437) (lf 132507191861423) (lf 3416479)) (node (lf 8781505959783715618958) (lf 51132995510293) (lf 17114833147) (lf 14362001438)))) (node (node (node (node (lf 1597587) (lf 14227767331) (lf 1597587) (lf 1597587)) (lf 1080961229026328720) (lf 14430150809) (lf 1153060609606779068)) (node (node (lf 46732801122323) (lf 14227767363) (lf 46732801122323) (lf 46732801122323)) (lf 4228341787) (lf 69825498701903) (lf 3211559)) (node (node (lf 123705863938201) (lf 136355548954736) (lf 123705863938201) (lf 123705863938201)) (lf 1630403) (lf 1621361844068073512) (lf 3318163)) (node (lf 483373) (lf 5436465167) (lf 1153054011731837136) (lf 1245219))) (node (node (node (lf 1543577607) (lf 16643981347) (lf 1543577607) (lf 1543577607)) (lf 33538661720085) (lf 2039961) (lf 9445881521099197104318)) (node (node (lf 117110136316053) (lf 117661971955796) (lf 117110136316053) (lf 117110136316053)) (lf 4094074909) (lf 1843297) (lf 3424565)) (node (lf 88255274378863047984037892) (lf 12027736546106338197510) (lf 110016382146554406048989228) (lf 3178861)) (node (lf 7315267629) (lf 62128917192721) (lf 2056419) (lf 16912679036))) (node (node (node (lf 92919001325703) (lf 15771959336) (lf 92919001325703) (lf 92919001325703)) (lf 1396149973036711974) (lf 68725718605909) (lf 3187075)) (node (node (lf 100615582834823) (lf 136353804124246) (lf 100615582834823) (lf 100615582834823)) (lf 1135011022429847708) (lf 130307497681061) (lf 3522881)) (node (lf 56628540153895) (lf 745549) (lf 69826572574823) (lf 3424633)) (node (lf 7449485359) (lf 6107603027) (lf 2039929) (lf 131951865233436))) (node (node (node (lf 7674638247921714299016) (lf 136351522422836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101717107974297) (lf 139103322218701) (lf 3211543)) (node (node (lf 120407060603027) (lf 138553766936676) (lf 120407060603027) (lf 120407060603027)) (lf 140200551833775) (lf 1108016365720846502) (lf 3178833)) (node (lf 26940786663461) (lf 5436448781) (lf 9372026984762365821102) (lf 3359103)) (node (lf 7583703087) (lf 1531270608053633044) (lf 17114816699) (lf 876574))))) (node (node (node (node (node (lf 155655) (lf 17046683678) (lf 155655) (lf 155655)) (lf 7583703081) (lf 117112149942421) (lf 1711436586065690716)) (node (node (lf 3422724115) (lf 116560447045686) (lf 3422724115) (lf 3422724115)) (lf 101716973658265) (lf 139103053717661) (lf 3277083)) (node (node (lf 51131384569877) (lf 136354877866086) (lf 51131384569877) (lf 51131384569877)) (lf 175926021685296) (lf 7584145509) (lf 3490133)) (node (lf 101716705222823) (lf 15906513101) (lf 7584211025) (lf 3539327))) (node (node (node (lf 4630683653) (lf 15033720928) (lf 4630683653) (lf 4630683653)) (lf 3691405331) (lf 1761433) (lf 1720444884832075870)) (node (node (lf 10182836931262867980292) (lf 15033983072) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12819325083) (lf 69825364418639) (lf 3195179)) (node (node (lf 811043) (lf 139654889193596) (lf 811043) (lf 811043)) (lf 55531042021381) (lf 1007723) (lf 3514795)) (node (lf 1532077) (lf 14966989007) (lf 1153054011597390000) (lf 1245251))) (node (node (node (lf 9597689991) (lf 17046986878) (lf 9597689991) (lf 9597689991)) (lf 99517816152213) (lf 104576584825608357357961242) (lf 141304359002337)) (node (node (lf 7822122132367603810436) (lf 15772319828) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 68723570810925) (lf 193520556802128) (lf 3424567)) (node (lf 125906229469349) (lf 127008023109831) (lf 139104396091597) (lf 3244399)) (node (lf 15906250925) (lf 132506252353743) (lf 1728691) (lf 92369446043676))) (node (node (node (lf 92919001391241) (lf 100067638165556) (lf 92919001391241) (lf 92919001391241)) (lf 105015777091751) (lf 68725987057693) (lf 3293443)) (node (node (lf 10268893333) (lf 15033262176) (lf 10268893333) (lf 10268893333)) (lf 4228309039) (lf 1062975421309026468) (lf 3342661)) (node (lf 127005338443943) (lf 1679555) (lf 69826438094895) (lf 3195259)) (node (lf 11879702695) (lf 14295916691) (lf 8523849851) (lf 1335326)))) (node (node (node (node (lf 1106053) (lf 12080930868) (lf 1106053) (lf 1106053)) (lf 132503030849705) (lf 1540282755446358086) (lf 141304224768237)) (node (node (lf 14161191059) (lf 126456051843126) (lf 14161191059) (lf 14161191059)) (lf 833265998702641304) (lf 1826911) (lf 3490077)) (node (node (lf 8117414157133615939732) (lf 16108052592) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 21475328048) (lf 7584145449) (lf 3424599)) (node (lf 6789194545579406164104) (lf 15906611405) (lf 13577312605488510795824) (lf 116557896908816))) (node (node (node (lf 13221568645) (lf 15436374118) (lf 13221568645) (lf 13221568645)) (lf 12148170899) (lf 15101239449) (lf 141304358887647)) (node (node (lf 99516339626131) (lf 1597547) (lf 99516339626131) (lf 99516339626131)) (lf 9224227824150620029082) (lf 140202833862871) (lf 3326251)) (node (lf 1859747) (lf 15369543813) (lf 2056427) (lf 3309923)) (node (lf 1532067) (lf 16040845519) (lf 811059) (lf 15033630816))) (node (node (node (lf 10134610055) (lf 13087604776) (lf 10134610055) (lf 10134610055)) (lf 103915996881045) (lf 14967070931) (lf 141304224751841)) (node (node (lf 47832446984211) (lf 139652204838996) (lf 47832446984211) (lf 47832446984211)) (lf 139100906021045) (lf 15504023779) (lf 3277119)) (node (lf 125906229436549) (lf 1630405) (lf 139104127590573) (lf 3482023)) (node (lf 12684992653) (lf 132505178579089) (lf 16712130743) (lf 116558702215196))) (node (node (node (lf 86321394720901) (lf 117659824472116) (lf 86321394720901) (lf 86321394720901)) (lf 7010591510958326464662) (lf 105181121517887267174711324) (lf 3449251)) (node (node (lf 12416458905) (lf 138553498501216) (lf 12416458905) (lf 12416458905)) (lf 8523341871) (lf 6912794663) (lf 3342663)) (node (lf 127005875364007) (lf 1925327) (lf 132507192058031) (lf 3342715)) (node (lf 11745419407) (lf 8043744303020015894674) (lf 8523833403) (lf 548894)))) (node (node (node (node (lf 1335431) (lf 1597475) (lf 1335431) (lf 1335431)) (lf 132503030833297) (lf 14967038151) (lf 139104127525053)) (node (node (lf 1220629) (lf 136351656640566) (lf 1220629) (lf 1220629)) (lf 4228358203) (lf 53332690001999) (lf 3227941)) (node (node (lf 10551960982613777399822) (lf 16913358972) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 680003) (lf 8120999977) (lf 3178845)) (node (lf 828759099802173576) (lf 5436465223) (lf 141303419347153) (lf 136349106503696))) (node (node (node (lf 13221666949) (lf 1925283) (lf 13221666949) (lf 13221666949)) (lf 1482805) (lf 2040033) (lf 9445881521099734106334)) (node (node (lf 99516339658901) (lf 16913031292) (lf 99516339658901) (lf 99516339658901)) (lf 8389107771) (lf 1008928926708973774) (lf 3309875)) (node (lf 55528894308389) (lf 1630279) (lf 68727060930605) (lf 3178857)) (node (lf 3288703013) (lf 53331750412305) (lf 2023651) (lf 1925272))) (node (node (node (lf 13355901063) (lf 125355600674856) (lf 13355901063) (lf 13355901063)) (lf 846776247694688404) (lf 53332555817045) (lf 1157564758855909600)) (node (node (lf 10256632915856606773254) (lf 14362173526) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 139100905971869) (lf 6778560549) (lf 3408193)) (node (lf 1368103) (lf 1613961) (lf 9298240007368015970476) (lf 3252619)) (node (lf 3288719399) (lf 132506252353681) (lf 16577781975) (lf 126454307012636))) (node (node (node (lf 95667176464518) (lf 12080472116) (lf 95667176464518) (lf 95667176464518)) (lf 9076653869361651826838) (lf 121510733455517) (lf 3391763)) (node (node (lf 10404369013426501156891) (lf 15772450916) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 69823216672799) (lf 127008828350631) (lf 3260747)) (node (lf 8486285992611741450374) (lf 5436448837) (lf 140203773452495) (lf 3441021)) (node (lf 1450033) (lf 1531274456545771588) (lf 16980599003) (lf 15033171998)))) (node (node (node (node (lf 873787397950718084) (lf 14228414548) (lf 873787397950718084) (lf 873787397950718084)) (lf 1466419) (lf 1843415) (lf 1139548160517701820)) (node (node (lf 29139004465157) (lf 14228676692) (lf 29139004465157) (lf 29139004465157)) (lf 12819341499) (lf 53332689936415) (lf 3309863)) (node (node (lf 1335331) (lf 138554572243056) (lf 1335331) (lf 1335331)) (lf 1728707) (lf 1925227) (lf 3375457)) (node (lf 876591) (lf 6375989319) (lf 1153054011731837104) (lf 1335448))) (node (node (node (lf 1543626759) (lf 16644333688) (lf 1543626759) (lf 1543626759)) (lf 1387141674136125476) (lf 1117015867253227672) (lf 9445881518900173848766)) (node (node (lf 99516339626117) (lf 123159530176596) (lf 99516339626117) (lf 99516339626117)) (lf 8389107765) (lf 1585320401457348688) (lf 3506485)) (node (lf 99517413531813) (lf 15503843527) (lf 110016824868412175078228012) (lf 3244397)) (node (lf 7315234853) (lf 12396716465226540220432) (lf 2056403) (lf 17046896766))) (node (node (node (lf 11342520455) (lf 131952670539816) (lf 11342520455) (lf 11342520455)) (lf 1396149973036711958) (lf 53332555767885) (lf 3195139)) (node (node (lf 118209782161559) (lf 138552827412566) (lf 118209782161559) (lf 118209782161559)) (lf 1564735) (lf 130307497435301) (lf 3547567)) (node (lf 56628540203047) (lf 745551) (lf 69826572574799) (lf 3449251)) (node (lf 4228243495) (lf 5704933395) (lf 3080313) (lf 136349911810076))) (node (node (node (lf 7674638256168252850312) (lf 138550545711156) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 136901614297269) (lf 123709890863261) (lf 3277079)) (node (node (lf 120409073885339) (lf 139653278580836) (lf 120409073885339) (lf 120409073885339)) (lf 105015844192430) (lf 1071983720075411622) (lf 3293521)) (node (lf 3288670245) (lf 6241755205) (lf 1974385) (lf 3383707)) (node (lf 3288703017) (lf 12544200348022960848916) (lf 16846119099) (lf 1925150))))) (node (node (node (node (node (lf 286727) (lf 11274616867) (lf 286727) (lf 286727)) (lf 7583703057) (lf 14832803989) (lf 1711436586065690684)) (node (node (lf 82814444134824463330082835) (lf 117659958689846) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 136901614280873) (lf 139103053652125) (lf 3293467)) (node (node (lf 10478164998020038606868) (lf 138553901154406) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 21475344444) (lf 8121016421) (lf 3539285)) (node (lf 101716168335497) (lf 14832738501) (lf 62129856716849) (lf 10201726992))) (node (node (node (lf 4630814725) (lf 15301640227) (lf 4630814725) (lf 4630814725)) (lf 92484965266054652776169490) (lf 16711868569) (lf 1720444884832075838)) (node (node (lf 10182981046450943836164) (lf 15302418532) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 16845889723) (lf 52232641437727) (lf 3244331)) (node (lf 1351843) (lf 11953940561512599404548) (lf 1941739) (lf 3539297)) (node (lf 1925293) (lf 16040730831) (lf 1007715) (lf 1597592))) (node (node (node (lf 10134560903) (lf 98967321215016) (lf 10134560903) (lf 10134560903)) (lf 103916265447589) (lf 14967087323) (lf 141304358969585)) (node (node (lf 1237015) (lf 131955623329876) (lf 1237015) (lf 1237015)) (lf 68723570810909) (lf 1859683) (lf 3506487)) (node (lf 125905424130181) (lf 127008023044231) (lf 139104396091565) (lf 3285391)) (node (lf 12684992677) (lf 132505178595473) (lf 1126035161941164210) (lf 98966515908636))) (node (node (node (lf 10268844169) (lf 12080144436) (lf 10268844169) (lf 10268844169)) (lf 105015777091735) (lf 68725718556749) (lf 3326211)) (node (node (lf 10805780631) (lf 15772418144) (lf 10805780631) (lf 10805780631)) (lf 4228309023) (lf 129757741613220) (lf 3211591)) (node (lf 100616656707719) (lf 1794253) (lf 110620845065368920025317422) (lf 3219847)) (node (lf 12819243183) (lf 14698602707) (lf 8389615707) (lf 11274616862)))) (node (node (node (node (lf 1204357) (lf 12214255651) (lf 1204357) (lf 1204357)) (lf 132503030849681) (lf 1540282755446358038) (lf 139105067180253)) (node (node (lf 14161207443) (lf 12214689846) (lf 14161207443) (lf 14161207443)) (lf 1116994424628740264) (lf 53332690034775) (lf 3359007)) (node (node (lf 8117414155484147122316) (lf 16643981419) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1597507) (lf 8121016361) (lf 3490135)) (node (lf 828759099802173604) (lf 15906480269) (lf 141303419363565) (lf 117657408552976))) (node (node (node (lf 11074117765) (lf 876579) (lf 11074117765) (lf 11074117765)) (lf 12550856883) (lf 2040021) (lf 141304358887615)) (node (node (lf 117108525670547) (lf 16107724912) (lf 117108525670547) (lf 117108525670547)) (lf 1548349) (lf 140202833862863) (lf 3178801)) (node (lf 1351717) (lf 125907840311429) (lf 1941613) (lf 3342691)) (node (lf 1925307) (lf 8781650092566125265038) (lf 679987) (lf 15302066276))) (node (node (node (lf 11208351879) (lf 116559507521576) (lf 11208351879) (lf 11208351879)) (lf 846777897163571364) (lf 14698569883) (lf 141304224686305)) (node (node (lf 47830836371463) (lf 123159664394326) (lf 47830836371463) (lf 47830836371463)) (lf 139100906021021) (lf 8634112179769926238370) (lf 3326271)) (node (lf 6641602578041397330052) (lf 1712327) (lf 130307497500845) (lf 3359091)) (node (lf 15906349229) (lf 16175079633) (lf 17114783975) (lf 117658213859356))) (node (node (node (lf 918828891648401540) (lf 123157382692916) (lf 918828891648401540) (lf 918828891648401540)) (lf 9076653869361651925158) (lf 139103322218715) (lf 3514795)) (node (node (lf 6789122479188201341064) (lf 139653010145376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8523341855) (lf 61029808136231) (lf 3162443)) (node (lf 127005338427527) (lf 1794243) (lf 140203907735759) (lf 3375485)) (node (lf 16040452263) (lf 1744981) (lf 8255135803) (lf 1597470)))) (node (node (node (node (lf 1597575) (lf 1335363) (lf 1597575) (lf 1597575)) (lf 797232803100295312) (lf 9076798001593970114710) (lf 1153060609606910172)) (node (node (lf 29139004465171) (lf 138550679928886) (lf 29139004465171) (lf 29139004465171)) (lf 4094124083) (lf 69825498701911) (lf 3309861)) (node (node (lf 10551960982613777367054) (lf 17046683755) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 811075) (lf 8121098281) (lf 3277149)) (node (lf 828759099802157192) (lf 6376005711) (lf 141303419347121) (lf 10470227996))) (node (node (node (lf 13221798021) (lf 16107044899) (lf 13221798021) (lf 13221798021)) (lf 33538661834773) (lf 1843353) (lf 9445881521099734106302)) (node (node (lf 117108525703317) (lf 17046683715) (lf 117108525703317) (lf 117108525703317)) (lf 68723570860085) (lf 1144037465621479638) (lf 3375413)) (node (lf 55528894341157) (lf 56630687948871) (lf 68726792429645) (lf 3211625)) (node (lf 4094042157) (lf 62128917192781) (lf 2023635) (lf 16107372656))) (node (node (node (lf 13356032135) (lf 126455112319016) (lf 13356032135) (lf 13356032135)) (lf 846777897163456660) (lf 68725987057755) (lf 1157563659344281824)) (node (node (lf 10256777031044682629126) (lf 15772336214) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 139100905906333) (lf 59930162274341) (lf 3440961)) (node (lf 30239724216359) (lf 114362498449544) (lf 9298226494919463764140) (lf 3375481)) (node (lf 4228259887) (lf 1728595) (lf 16577781943) (lf 10469859356))) (node (node (node (lf 113261375774854) (lf 15772057652) (lf 113261375774854) (lf 113261375774854)) (lf 9076653868811560468630) (lf 139103053766813) (lf 3178773)) (node (node (lf 10404369013426366930962) (lf 131956697071716) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 96114251522628260181950494) (lf 131407143297191) (lf 3293515)) (node (lf 8486322024707295297670) (lf 6241787981) (lf 140203773452463) (lf 3506557)) (node (lf 3288719401) (lf 12544200348022960848916) (lf 16980598971) (lf 15301640222)))) (node (node (node (node (lf 1089541) (lf 14362001443) (lf 1089541) (lf 1089541)) (lf 3691421747) (lf 16711950551) (lf 1153060608667254972)) (node (node (lf 46731190509573) (lf 14362001475) (lf 46731190509573) (lf 46731190509573)) (lf 12685107379) (lf 69825498701855) (lf 3375401)) (node (node (lf 303139) (lf 139654083887216) (lf 303139) (lf 303139)) (lf 1859779) (lf 893035) (lf 3408225)) (node (lf 483363) (lf 7449731143) (lf 1085498367919390896) (lf 11275534376))) (node (node (node (lf 2617434119) (lf 16912449571) (lf 2617434119) (lf 2617434119)) (lf 1387141674136125460) (lf 1794139) (lf 9408965512754617893054)) (node (node (lf 117108525670533) (lf 125358553464916) (lf 117108525670533) (lf 117108525670533)) (lf 4094009373) (lf 1585320401457348688) (lf 3522869)) (node (lf 95119098552453) (lf 13893165191) (lf 139104396091621) (lf 3309933)) (node (lf 7315365933) (lf 15101206735) (lf 2056371) (lf 10469228572))) (node (node (node (lf 9731907717) (lf 136350717116456) (lf 9731907717) (lf 9731907717)) (lf 1396146124410372118) (lf 68725987057749) (lf 3227907)) (node (node (lf 118209782145171) (lf 139652339056726) (lf 118209782145171) (lf 118209782145171)) (lf 4228341815) (lf 129757741859012) (lf 3178821)) (node (lf 88859811084653856798556166) (lf 876635) (lf 69826572574767) (lf 3506553)) (node (lf 7449468967) (lf 6107619411) (lf 16712130745) (lf 138548935098396))) (node (node (node (lf 7674638256168252833928) (lf 139650057355316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101717107875993) (lf 139103322218653) (lf 3326231)) (node (node (lf 119859250946194) (lf 15435915366) (lf 119859250946194) (lf 119859250946194)) (lf 139650796044462) (lf 1108012517094375590) (lf 3375445)) (node (lf 10920688686960707141640) (lf 7315497029) (lf 7584211053) (lf 3408255)) (node (lf 3288702993) (lf 1531274456545656852) (lf 9372081034554964132026) (lf 16107044894))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc1a2f8c5250be1 0x1254206492785ce 0x142c4494929866e 0x16e413a492b911a) (w 0x8a4138426d84da 0x2f40a1825684eb 0x24be2f28628925b 0xf64207493185ea)) (q (w 0x18142d483f49267 0x24de2d48628926b 0x1ba398c7730e61 0x1df4384406f8716) (w 0x1b063be86c09273 0x1c7c49dc7730ee1 0x24fe2608605127b 0x25062dc85c309f5))) (q (q (w 0x18d24a1c55b0c4d 0x3fa4a2c5b70b7a 0x3fe08581110542 0x42e31485ab04b9) (w 0x19b433787810d8e 0x103a4a3c70d0e1e 0x87c12e49498b5e 0x185a4a6c0d11297)) (q (w 0xf641fc494f8be6 0x254e3be877a92a3 0x182431489558ede 0x103a4abc5e50952) (w 0xf6406884a9128e 0x256e320894e92b3 0x231c465853f117d 0x257e2d9861692bb)))) (q (q (q (w 0x258621d84311191 0x258e3dc842f0f51 0x10dc475496592c2 0x1eb24b4c43b12cf) (w 0x25a43dc896b886a 0x25be218886a92db 0x25c63bd877d0ead 0x1df437f49738bba)) (q (w 0x10341fb89758e12 0x1dcc36a497787b2 0x25ee3b386f092f3 0x1c724bec5f30c35) (w 0x26063bd897f8efa 0x1d3e339874f0b61 0x260e142828910bd 0x10dc4c2c4311179))) (q (q (w 0x10dc21288ce930f 0x262e36086b69313 0x1c7c4c6c7730e01 0xf6425f83f7131f) (w 0x264629f84de87ef 0x264e336875b0bb9 0x13fa4bfc97f0e11 0x26561a085d502d2)) (q (w 0x1c8a4cbc34109fd 0x266e36c89998e4a 0xc0c4cec9790d71 0x26863ae8702933f) (w 0xff608483fd0d16 0x1862345c5a90c49 0x23d40d849a38be6 0x2696093813d028a))))) (q (q (q (q (w 0x18a24d3c4311109 0x1df436949a985d2 0x26b6322897c9357 0x3524d7c50711c1) (w 0x1b04369467b8cf6 0x1f1c05d87cc9363 0x26d62dc82509367 0x1f424dbc43b10f5)) (q (w 0x87c12049b9886e 0x88431282f69377 0x2ec42349bd8b56 0x2ec46449bf909e) (w 0x14fc30f49c190f6 0x1a36337868c9387 0x1c8c2ee866f0ebd 0x1aac38d86f68e47))) (q (q (w 0x6c24e2c1a106c2 0x59c13949c78ae2 0x272e11682509393 0xb7413849cd8162) (w 0x2746157861a939f 0x1ab60d086690d59 0x274e35c87730eb1 0x275e4dd89d58bba)) (q (w 0x10324ecc5d304e1 0xb5430d49db926e 0x277e2fb81b093bb 0x21aa4f0c2dd0615) (w 0x26ce4d980b5016e 0x278e423827f10c9 0x278c142827b1091 0x1f1413f87c893c7)))) (q (q (q (w 0x19fe334867e93cb 0x7040d849e781aa 0x27ae3b986b893d3 0x22ce41e88b30039) (w 0x27b613f828b1129 0x27be24385450c3d 0x27c638287250d79 0x87c1fd89f38482)) (q (w 0x27de21d88da93eb 0x14443d749f9884a 0x724fec7b713f7 0x175c28049ff8462) (w 0xb541284a0182d2 0x28160b0826c9407 0x1eba503c2f90361 0x26ac3bd4a098a62))) (q (q (w 0x1c12505c30b0ef7 0x19042f04a0d8e4a 0x117c3dd4a0f8b92 0x284e14385e09423) (w 0x64a50ac11b0fe9 0x1d6a50bc1270252 0x286e36b8a198eba 0xfec50ec98d0eb1)) (q (w 0x1cca50fc3d90bba 0x17ac31447338efa 0x288e2fa84509443 0xdc2512c5d304e5) (w 0x16bc1fd4a2788ee 0x1aae35581a09453 0x2772515c16b0329 0x70410d4a2d88fe)))))) (q (q (q (q (q (w 0xd0c4ff8272945f 0x28ba4ffc1690bae 0x9b40ca819305f6 0x1142518c169145f) (w 0x65a07dc3eb01f6 0x84c2d244518426 0x24dc2074a338a8e 0x1f943f7801c946b)) (q (w 0x28de23281088fdf 0x280a51cc5d904e5 0x36400e4a038452 0x28ee45c889901b6) (w 0x171a51ec75d0ee9 0x9f43d14a3f8896 0xa244324a418f42 0x96a520ca410506))) (q (q (w 0x249c3cc4a4385d2 0x291e4bc8770948b 0x81c1864a49860e 0x293617387f09497) (w 0x171a527c32b09c5 0x16bc11f4a518bfa 0x295624c879894a7 0x1d0a52bc4970981)) (q (w 0x25ee2b3836112f6 0x19bc3c0870f13b5 0x96c36286c70cda 0x1c3252cc2e9092e) (w 0x29763c08a5b8eba 0x16ac2d789a9081a 0xc2a52cc49714b2 0x29863cc8a5f85de)))) (q (q (q (w 0x1b12531c5f30c69 0x1e62362c7810eba 0x1d5432f4a6581a2 0x2822533c00b0d4e) (w 0x72c2aa4a0989be 0x65a534c4df09c6 0x29ae2aa81c50396 0x29b616682d30361)) (q (w 0x1dc43044a6f84a2 0x24f43044a718cd6 0x29d610f823c94e7 0x94a53bc7550de5) (w 0x125c2064a798452 0x29f64c783f494f7 0x171a53fc54b09bd 0x96a540c2330bee))) (q (q (w 0xb5c0d84a83843e 0x121c5134a85859e 0x1de0f68076944f 0x130c543c9810c51) (w 0x199a544c2ef093e 0x8b404946678cd2 0x19a611785c68127 0x2a2e1fa832109bd)) (q (w 0x2a36335871f0981 0x1c3a504c52f1411 0x2a463638a8f8e4a 0x117c549c71d0981) (w 0x19cc384840c952b 0x2a5e1ec8a95952a 0x1eac3dd8a55066a 0x2a6621787a90682))))) (q (q (q (q (w 0x29624e5c0ad1395 0x144c3d74a9b866a 0x19cc3698a60953b 0x19043de840d0e12) (w 0x6c2530c20507b2 0x2f45014a9f845e 0x5a4530879e9543 0x1ef424b8a9b0f46)) (q (w 0x5543db8a990c82 0x10bc3d483410f56 0x19cc5494a61866a 0x2a6e2068a938e12) (w 0x1ef43dd84971529 0xf6453086470c96 0x1ea419a83410f56 0x17943024a61885e))) (q (q (w 0x2a8e1748a82952b 0xfe2552c5f50b8d 0x6c2553c4610142 0x17d42fb83710aa2) (w 0x289c542861f0c36 0x5940b6828c8aa3 0x8d43da81290aa2 0x28242cd87b68aa3)) (q (w 0x117c2f286050a5e 0xd341a785510f76 0x172c18d85e1067a 0x1dbc53084f509ee) (w 0x19cc37f8aa70f2e 0xcd424b840d0e12 0x13d621787a907b2 0x13d42f08a591481)))) (q (q (q (w 0x29840aa85cb066a 0x13d41a087aa89eb 0x1b1c54144f58f7a 0xb74206870f0cde) (w 0x13044cd83068aa3 0x154414387a08ce7 0x1eac3d1817307b2 0x1054132848d03d6)) (q (w 0x17cc2f086350c6e 0x15c0aa8129066a 0x1ea453084f51532 0x105627b85cb085e) (w 0x8fa27ac98f0981 0xf6420644f7857a 0x8fc4ce83068aa3 0xe8c2a48370933b))) (q (q (w 0xe8e18d85a30b3a 0x13022a4ca8d0ee1 0x7142cd4a0994e6 0x166c2ab8a278b46) (w 0x7940c281728aaf 0x29862fd81b094b3 0x213a539ca9104bd 0x14d43034a8d885e)) (q (w 0x2a661dd84c29523 0x1dd2554c3b10989 0x16a41fc4aab9342 0x19bc3ba87050c12) (w 0x19be35d86bd0cda 0x197e330865f0015 0x16bc336870307f1 0x19bc304823f0eea))))))) (q (q (q (q (q (q (w 0xfe44ba8a7a8cc3 0x2a4c53d466d87b2 0x125c54b46bb892e 0x1c161f38a508e07) (w 0x1812549c6ad0e91 0x7d41854a9786fe 0x5b454f8270955b 0x2541ff4aaf8252)) (q (w 0x2ac6114824e87ff 0x1b22350c6710d41 0x5940d846c98ce2 0x19c633886be9567) (w 0x29e235fca670341 0xc842714a6784fa 0x19bc11f4ab5825e 0x8cc2e3466f8b56))) (q (q (w 0x1a9e35381a0956f 0xd82555caab07f1 0xb2c0d846f38de6 0x16a43044ab985a2) (w 0x1c043b883f51577 0x1d343a54abd8cd6 0x1d361f48a808e97 0x94255fc03304a1)) (q (w 0x9f45584ac1838e 0x2b1613e82749587 0xfea563c54d09c1 0x16ac3144ac98642) (w 0x2a566ca431597 0xc3232cc65b0cb2 0x196e380866b0daa 0x1ada567c2e71005)))) (q (q (q (w 0x11842604ad19272 0x2b56063841295a7 0x171a530c52d14c1 0xc841fa4ad787d6) (w 0x2b6e17787f295b3 0x98256ec2ef0fd1 0x17cc31b4adf85ce 0x118427a8aa695c3)) (q (w 0x29660948a5889eb 0x1c02571c3d914f5 0x196c553470192f2 0x11843e4465b8576) (w 0x159c1718a9292f3 0x2b96312862903c2 0x29ba4d5c9ab0e11 0x29be09481730452))) (q (q (w 0x1042198c33109c5 0x1dc43024ae78b5e 0xaf43034ae98cd6 0x2bb62d5860895d7) (w 0x1ae43b88aef847e 0x1d8c340466b8cd6 0x1ae624c88028d03 0x218a3b8c21d04e1)) (q (w 0x171a578c851092e 0x2bba579c3e50462 0x105235ec7770d7a 0x144c45f44158876) (w 0x1a7e3be869e95df 0x256257ac64b0b45 0xb9c5414af785ea 0x2bee177862895f3))))) (q (q (q (q (w 0x181257ec2c71411 0x4945494aff8a62 0xe640f085b10ace 0x6fc2c082b7046e) (w 0x12f4312892f0a3e 0x1e043a986050c12 0x1d74392876f0e3a 0x1c24386870f0efa)) (q (w 0x17941ec8ae30cda 0xaa42e3458188be 0x125c2c042a98556 0x19b6101830c8b03) (w 0xb6a386c5db12c1 0x17944d4470f838e 0x8fa3a9c4970e4b 0x26c4130475d9316))) (q (q (w 0x10544b542618616 0x2a4e21a88ee9363 0x17824d8c43b1361 0xaf41864b0184fa) (w 0x2c1619484de9607 0x25b2583c2e70fe9 0x12a457d4b098bb6 0x168c1c2859c95f7)) (q (w 0x6400a80e29617 0x2c3e2348950961b 0x18642df81c1049d 0x69417f4b11838a) (w 0x133427f4b138346 0x340714b158b96 0x15dc0d84b17801e 0x8a455f8ac29633)))) (q (q (q (w 0x1a7e34f8708957f 0x1c26499897507f1 0x25d62348aab0c11 0x6941158151049d) (w 0x15402b82729557 0x2c761d5857a9637 0x2c7e2b085631389 0x24c2590c4cd09f5)) (q (w 0xcd428149318952 0xa743874b238ab2 0x95a387c25304a2 0x28f43ad4b25816a) (w 0x1d5a51ec6090eb7 0x29744994b279272 0xa4015825694bb 0x2cae2ac84f89653))) (q (q (w 0x7ac135805302e5 0x2cbe29f8618965b 0x2cc6463855b1181 0x24c24f4c1e713d1) (w 0x297606884a914ba 0x93a025c04b09fd 0x173c27f4b338b86 0x2cde2e18252966b)) (q (w 0x168a59cc5d50a05 0x199c0054b3b879e 0x2cf62e784fa8ccf 0x2cfe26685d509fd) (w 0x2d0628b851511ed 0x1ffa5a1c17104e5 0xbfa5a2c89301a2 0xbbc4ab4b47853a)))))) (q (q (q (q (q (w 0x281e17d8a0692af 0x9ba5a4c14d04a5 0xbec31b8b4b83de 0x9ca5a6c5d30be6) (w 0x2d3e114827503d6 0x6c25a8c77b0c55 0x2d4e2d985f7169e 0x2d1a5aac5d704e9)) (q (w 0x94a5a3c275169e 0x1c041844ac19582 0xb0c23489568e03 0x1b6e36e86da92af) (w 0x9d25abc2dd04dd 0x2d1c1284b59940e 0x174c5ac4b478452 0x2d6e2f2860896b3))) (q (q (w 0x2d761148b4d14d9 0x2c125afc05304dd 0xcd45954b058a82 0x2d8628689049657) (w 0x1c225b1c4cd09f1 0x1b74348470987b2 0x1b762f28afa8d23 0x2d962ee8a1b0615)) (q (w 0x15c45304b6785de 0x1f525b4c63d0c72 0x1b825b5c9070586 0x1b86193836114ee) (w 0x282e36e82ef1415 0x139630b85bb09c9 0x18ee31d85b30c79 0x1da037c03100dd)))) (q (q (q (w 0x4a45964077809e 0x17fe29685fe8c7b 0x15e21a4c31b0691 0xc7c26745798a52) (w 0xfb618e83ec899f 0x5ca199c3190665 0x4a40bb41738252 0x5d6094817482ef)) (q (w 0x154a2bdc5290af5 0x149c2aa45538a4e 0x54609381508aab 0x54a0a7c127029d) (w 0x17345624153824e 0x2b162e68b0094ef 0x2c724f4c12713d1 0x147c29e4b018a52))) (q (q (w 0x14ee28f853a8a7b 0x89a0afc12102bd 0xc4419342278246 0xcee189833a864f) (w 0x132a2b3c5210acd 0x47c09d44cb8a46 0x28ae02e8a2a8277 0x2afa51dc8451475)) (q (w 0x34456f4abf84fa 0x2c461698b1095bf 0xe8a557c5d7155d 0x149c53543a3834e) (w 0x6b60d68aaa94d7 0x2bf24ffc31b13fd 0x148458f4aab88ca 0x26f610f89bc95fb))))) (q (q (q (q (w 0x2a332c6650015 0x198c005465d8cba 0x21e33a80868017 0x682331c6a30341) (w 0x1aa40d046758d4a 0x1a8e35882268343 0x89a352c6b3044d 0x1bbc1b042278d6a)) (q (w 0x1ac637883608d53 0xd82359c6f506c1 0x1be41b046b58dee 0x1116389844486c3) (w 0x132a377c72b0995 0x1ca426546f18e5e 0x132e39684ca8deb 0x17c22d8c7510b61))) (q (q (w 0x1db42f846f78ed2 0x1c4e3b285f08df3 0x1a3a2f8c76b0be1 0x1dcc043468f8efa) (w 0x11163b98444810f 0x198a2d8c7730b61 0x1d8c35446638ec6 0x19763b3865c8d53)) (q (w 0x1ac233ac7670ce9 0x1d9c37a46b18ece 0x1c4e3b387128deb 0x1a5233cc7550cf1) (w 0x1d5437446958eaa 0x1a8e3aa86a28dd3 0x2a377c7550ddd 0x1d1c0d0400b8e8e)))) (q (q (q (w 0x1ace3a386b28343 0x1b8a343c71b0d0d 0x1c6c37546e38e36 0x1bf638d86fc8dd7) (w 0x199238cc71b0e31 0x1c6c35a46658e36 0x1b3e36886ce8d6b 0x1a2234cc6d10d31)) (q (w 0xda400e46898da2 0xc7618e801c86d3 0x7218cc3190039 0x22b400e46d1902a) (w 0xc3e187801c8e37 0x7218dc31b0039 0xd9400e431f863e 0xdbe1b7801c86cb))) (q (q (w 0x72394c84d0039 0x227400e472b914e 0x1cbe45a801c8e5b 0x723a3c8b90039) (w 0x228400e4751915e 0x1d8e441801c8eab 0x723b2c8a90039 0x229400e47678f4e)) (q (w 0x1dae434801c8ed3 0xdc200ec7cb0039 0x20641b8401b8036 0x4e00983708edb) (w 0x1db200bc01706e1 0x4b42674371906a 0x1b4608e86d0899f 0xc3a38dc8330e35)))))))) (q (q (q (q (q (q (q (w 0x4b418f430f902e 0x1bc609286f0863f 0x1bd2265c1250995 0x49437746f5824a) (w 0x1ca640487288ddf 0x1cb2395c8290e55 0x2104397472d903a 0x1d1e42287468e5f)) (q (w 0x1d523a8c8390ea1 0x20443b147559042 0x1d9641687648ec7 0x1da23b3c79d0ecd) (w 0x20343b54769904a 0x763e1801c8ed7 0x1afa3b6caaf04d9 0x8fc09982230442))) (q (q (w 0x6c45946bf8486 0x1dce4888013002e 0x1df606d80d90631 0x1e9e06d80d91165) (w 0x1f0e17380d104b9 0x5a43e5c5d709fd 0x205e364825c902b 0xbd449888198f0a)) (q (w 0xb62419c0d1043e 0x185c2d285f70426 0x166a41ac53f0c3e 0x5a426c5410796) (w 0x186a434c4ab095e 0x22762a98883839e 0x28ac0c981c102a5 0xbd44a648a182d6)))) (q (q (q (w 0x2b0416d8250914b 0x94a16dc5bf0bf6 0x2762453c145045a 0x286c18348a9940e) (w 0x22be17788ad8bba 0x15a42ce48b58576 0x18e40f882fc9173 0x1ad217ec5f314c6)) (q (w 0x1f0a251c4a70946 0x50c12944a7843e 0x21c2557c2291263 0x247a58ec8790a22) (w 0x224a58fc8fd0a22 0x231a596c88b0a22 0x240a5b6c8bf0a22 0x1f1a5b7c5070a22))) (q (q (w 0x185a5b8c2bd0586 0x15a44a0489d913a 0x87c3ae894c96e7 0x251c499475d85ce) (w 0x286e50d85dc96eb 0x2dde06d80d90ed5 0x15a45bcc16909f5 0x2df622984c096f7)) (q (w 0x178c28185590c4d 0xcc1274b7f8b76 0x6b60d6822b1703 0x27ac4c68a29047d) (w 0x186c0e289de9453 0x19bc33049df8c3e 0x19be2f986388cc3 0x6b611581ad04a1))))) (q (q (q (q (w 0xd82510c4911441 0x1cb25c1c3b3076e 0x124c2604b85815a 0x2e1e102830c8927) (w 0x28845c4c9810981 0x9725c5c4550922 0x144c47c4b8d844a 0x11541fa4b8f8a2e)) (q (w 0x2e4e24884c09723 0x17443374b9588aa 0x124e22a8492972f 0x26344a9893707f1) (w 0x2e66260871f0e3a 0x20025cdc4b10ee5 0x186a5cec30b05ce 0xbbc4004b9f8bee))) (q (q (w 0x2e8e24f88009743 0xb2616481a10d95 0x186a365c4591725 0x2e841854b93871a) (w 0xc325d2c6db1743 0x16ac12d4ba78db6 0x2eae0ac825e9753 0x246400980170e8d)) (q (w 0x1b402f807e975b 0x1fe1db84c480bf 0x42a178c2f10c51 0x117c262410b92a6) (w 0x14943038912876f 0x14943024baf8a3e 0x2ece2f486089763 0x2ed60eb81db0c4d)))) (q (q (q (w 0x2ede18a831107e9 0x2ee60eb81db0c55 0x75c0ea8ba91769 0xef435486fa9753) (w 0x2eee3218a628df7 0x1a9a5cbc643172d 0x29b2351c2990d46 0x2ef6094852903de)) (q (w 0x182a5d8c51f1761 0xad45d94bbf836e 0x2f062b485a29767 0x186a5e1c0f70229) (w 0x18925e2c2550b7e 0x18a25e3c5250a42 0x13e25e4c2e30bda 0x2f362b48bcb8682))) (q (q (w 0x18925e7c2af060d 0x2f4624d84c30732 0xc625e9c2e3060d 0xb841834bd5806e) (w 0x7645e14bd7856a 0x6c00b872a83b3 0x6ec5df4bc38026 0x18fc2b48656977f)) (q (w 0x15a42804bd98c72 0xb743144bdb8ba2 0x2f560938bd497bb 0x189a5efc2eb0615) (w 0x15bc5314be18bda 0xb4c2a389a297c7 0x2f9e321897c97cb 0x2fa61ba83791269)))))) (q (q (q (q (q (w 0x2f4a5f5c56909f5 0x7f43554bd3856a 0xbb41854bed83ee 0x15b40b684fa97df) (w 0x2fce3218be497e3 0x6c00980170ea9 0x1b6c5e94bf591ae 0x1b4c4a9862897a7)) (q (w 0xbde36682f697ef 0x15a420b85c109f1 0xc0449746cd8682 0x1c7436d89531742) (w 0x2e8c2608a090e4e 0x16ec31f43018bca 0x1b3427c863d1743 0xd042ea856917b6))) (q (q (w 0x2f9450386388c7b 0xc1a366c5f30c86 0x2fdc1834ba38db6 0x2fde5e489c497cb) (w 0xc2a5fcc3db07e9 0x11dc3b94b5196a2 0x17dc30e4bfb890e 0x42e360810a97fb)) (q (w 0x6c25ffc30b0da6 0x17dc27f84f903de 0x187c30d85470b76 0x16462c886189803) (w 0x300e1e083c90ee5 0x1862524ca4916b5 0xe6437d4c058bee 0xfd42698604980f)))) (q (q (q (w 0x2e265c4892e9813 0x9f45588abf02a1 0x30362b685009817 0x2f52607c5e51411) (w 0x124435a4c11802e 0xf6c5c84c138936 0x246400d8bac9723 0x2b364a98acc975b)) (q (w 0x130260ac5590c55 0xb544f7499b9336 0x19044d14c178c96 0x306e22f84c09833) (w 0x131260ec45f1731 0x119426043b98772 0x4ac093824e983f 0x105c2e084fe9843))) (q (q (w 0x309622f88969847 0x7606080c30039 0x243400d80170ea1 0x76058801c984f) (w 0x133a085c2e90215 0xba45ff44cf8a56 0x263e4c783f897ff 0x2e041284c298982)) (q (w 0x30ae5c98c189703 0x30b623089990981 0x260626089810c49 0x155a617c5e50c49) (w 0x12044a745578ade 0x2d746054c318a8a 0x2ae41284c3384fa 0x72c5614c358182))))) (q (q (q (q (w 0x17cc5ae8c330c32 0x2d42619c27d0c82 0x15ea61bc49f05de 0x7e45ef43a7874e) (w 0x30e626983f497bf 0x131261dc7230981 0x30fe1d88c3d8e46 0x14ec19386e30e7d)) (q (w 0xfe40df80250dc7 0x14dc19189349883 0x96a29bc93b131a 0xc3249ac2e502ba) (w 0x12742614c4383fe 0x311e297860a988b 0x2f6e1a0816917b5 0x17725e6c5d11799))) (q (q (w 0x312e4c68c498eb2 0x172427c89b109f5 0x313e4cc875e989b 0xd22628c0b504a1) (w 0x174c57043a98752 0x3156327861698a7 0x185a62bc48d0819 0x1e0c3154c598a7e)) (q (w 0x2d0e2eb8b4298b7 0x1692025c0490095 0x16a42074c5d8a82 0x13044bf840e98bf) (w 0x313e62784c292ff 0x318642a851110b9 0x1dfa555c5e51555 0x25fa538c5e514e2)))) (q (q (q (w 0x156c3154c638932 0x319e177849f18cb 0x25fa634c0d11265 0x138a635ca090b52) (w 0x1b7c1934c6d966e 0xf8c2044c6f8cb2 0x150c0a484e098e3 0x31d62e585e098e7)) (q (w 0x105627c841509f5 0x130a63bca8f18b5 0x13342704c798932 0x31f649c840e98f7) (w 0x137a63fc6470bc1 0x320e2978c81899a 0x2c525a5c1f11695 0x2d7c53b4c8582e2))) (q (q (w 0x17825afc2290b9a 0x16a463e4c878c96 0x31f62618a890e3a 0x16822bcc3ad0af1) (w 0x14c0ba4c898762 0x5d654384c080a7 0x2a1e2e584cd0829 0x257e29f895f190d)) (q (w 0x1692645c5c90cdd 0x2efc1864c8d879e 0x25cc3134c8f8582 0x48c12d4c918bca) (w 0x2c9c2ee4c938242 0x17743608756992b 0x87c64cc25d192f 0x327626685c69937))))))) (q (q (q (q (q (q (w 0xfd264fc21f047d 0x117c5db4ca1931a 0x328e173830a976f 0x329624b82e9128d) (w 0xc4c20880d10fd9 0x10ec3d24ca7862a 0x32ae24b8ad29953 0x29ea656c9f1047d)) (q (w 0x312c5db4caf9272 0x32c60688c62976f 0x329a659c7570bb9 0x32d62ee87571272) (w 0x13e265bcc950821 0x173c2ba8cb9867a 0x32f664a840c9977 0x32fe142814504ad))) (q (q (w 0x33062e785690c69 0x13345e5c5d51795 0x15bc257863a9987 0x17746508758998b) (w 0x331e050823e9943 0x1022664c1cb029d 0x121430e44dd89ba 0x333634a813a9997)) (q (w 0x1c42516c5f31459 0x13345274817902e 0x334619584e6999f 0xc2c26185870c55) (w 0x2a3c36d871d0f06 0x125c2c3c7111272 0x19046454cd395c6 0x33560fa81969917)))) (q (q (q (w 0x249a66bc2030615 0xba43134cd98da6 0x337629f84e099b7 0x337e10f82e904b9) (w 0x1382670c2890bc1 0xcac26f4ce3848e 0x339e174862a99cb 0x326265accb51161)) (q (w 0x10dc4514c998b56 0x13340b58b3499d3 0x87c2d84b358686 0x33b604a8a1e99d7) (w 0x26a2677c1e90b35 0xc324b9c5e512e6 0x14fc6024cf19436 0x33ce0f385a0980b))) (q (q (w 0x138a0e8c1d10aa9 0x32b41fd4cf5899a 0x33de1748304995b 0x140267cc2e716c9) (w 0x2a4267dc5d50682 0xaf43054a918582 0x16363a5858c99fb 0x1fb23a5c2bd0479)) (q (w 0x177c1284cff8932 0xb5459745df8b72 0xf042d14d018be6 0x341609784e69a07) (w 0x22064408ca91969 0x64a654c4990981 0x10943d24cb582d6 0x9ca440c881113e))))) (q (q (q (q (w 0x332426f4d078462 0xc1a664c5c109c6 0x5a40c94d098576 0x8142ad8b509a17) (w 0x13340a384e29a1b 0x344621d88b09a1f 0x227c65e8cff19d1 0x32f618a8313084a)) (q (w 0x185a674c64f1385 0x33fe2f9853f0c86 0x253a65eccbd1a21 0x9ca688c4790c8a) (w 0x2ec1294d1382d2 0x345e229861c9a2b 0x94a68cc105060d 0x2d9268dc1450156))) (q (q (w 0x347e16e8d1d83ea 0x53a5f1c4af17c5 0x9e41284d218392 0x9e40a28a789a47) (w 0x1e9665e87a49a4b 0x155a65ec0630325 0x155e3248363078a 0x5c009801b0e59)) (q (w 0x2e43964d27918a 0x7a42bd4d298156 0x514115824e9a57 0x15b4106859c9a5b) (w 0x652697c61f150a 0x9ba698c165041a 0xf6465b4d338bae 0x34d62e784f8996f)))) (q (q (q (w 0x34de1c0844106c1 0x1402334c5d70cd1 0x24fa69cc5690b9e 0x53a49fc45f0bca) (w 0x137c0e38d3b806e 0x16ec69fc4e11a7b 0x192c29f89c30c2e 0x350e26688149a83)) (q (w 0x260622f85e51301 0x2ff60d88a8517f9 0x351604d80a30ccd 0x1d9a6a3c45f1579) (w 0x1ed400980170036 0xf9405880929a93 0x314e5038c529a97 0x185c0e7829d0361))) (q (q (w 0x4c6134d4d8c36 0x199c69b4c27921a 0x182411f86070046 0x2e45604d4f847a) (w 0x34c5d5813a9aa3 0x1aac35386650d2a 0x8f40de860a8d2b 0x2eae49d89eb058a)) (q (w 0x24e412f80430821 0x34c3b087570d92 0x35561ca833a9aa7 0x355e17484971469) (w 0x24cc6acc4990fc5 0x47c091874a9ab7 0x1b1c54789328e97 0x25364a680d11abb)))))) (q (q (q (q (q (w 0x1e226afc6b50be1 0x117c4bf4d6180ce 0x1e408a4d6387b2 0x1e245b382ef01ee) (w 0x1acc08c85f10d0a 0xe541bb87c10d6a 0x31e42608ad30926 0x16c449c8999081a)) (q (w 0x1d643ab875f0d22 0x48c1ec85dd0ec2 0x204c0cf81250012 0x206a03cc499105e) (w 0x349441345f18862 0x1e262878507100e 0x359623282c31411 0x36436880b91691))) (q (q (w 0x1e6a6b3c22901b6 0x19045624d698876 0x24c606189309ad7 0x1b424e4c0e11391) (w 0x346c13980b902ce 0x359e1148d671a4a 0x2aba6b6c2dd16c9 0x1b426b7c2790172)) (q (w 0x209a6b8c0db01b2 0x64c0a28d738a0e 0x2e4368816700b6 0x9e46b4883b0156) (w 0x20ec3c485d71056 0x1e262eb882b1ad2 0x342c6bac5071055 0x209c6b8814300c2)))) (q (q (q (w 0x20ec13c87891ace 0x5a46ba4d719ad2 0x209c1148d7104e6 0x20ec13c87891ace) (w 0xb0c45647899ad2 0x50c01481929acf 0x1e263c4879a9ae3 0x167a6bac48d081d)) (q (w 0x5b45904d77879e 0x1e2428788069643 0x2c826bccd691076 0x145441b88270ada) (w 0x35e441585d70a2e 0x1e244038d691076 0x2cfe1a08b3e9af3 0x1d126bdc515104e))) (q (q (w 0x2a9400d47458dd2 0x137c5ea832907d2 0x208a6bec53f09c2 0x189420e87e3093e) (w 0x15ac6be883f0bca 0x5c427c88430ab2 0x20c46bd8341179a 0x145441384cd0bae)) (q (w 0x145c41b850f1056 0x206c21488229af7 0x16c431283d9092e 0x15642b488430bca) (w 0x6a6bec1250246 0x150436881b10bfa 0x293c26f814d0292 0x16c41ec881b0656))))) (q (q (q (q (w 0x20c408e81230bc6 0x145c41b8d79024a 0x13e419e84fb02e2 0x175c28a8827099a) (w 0x35a441d850f1056 0x208a368c789100e 0x210c4a286491ab2 0x16c420685e5091a)) (q (w 0xcd436885c707ae 0x4940918d7d09f2 0x143c41584cd0bae 0x35ec40f8517106e) (w 0x1e244038515104e 0x1b461148d691076 0x17dc1ec8d1707e9 0xc8419581b11036))) (q (q (w 0x14fc27084df0292 0x207c368883f14da 0x263449c89531af6 0x4742ee87590eae) (w 0x13346bc82291062 0x143c4158515104e 0x1e244038517106e 0x2e6208ecd691076)) (q (w 0x1a2c20746d1893e 0x1e262668bcc8d17 0x1e6a40dc53f18f5 0x5245634831886e) (w 0x15a42e78ae0928b 0x324c17387e29ab3 0x203c6b4883b192e 0xec4261411d823a)))) (q (q (q (w 0x179424b86249af3 0x254622f89509af7 0x30326bec53b0c0d 0x16c0774c0d82ca) (w 0x27ac3a54d7f81b6 0x10223a5c11d1016 0x15bc6814d818656 0x1d2e3a58c489a07)) (q (w 0x31321c2c38509bd 0x8bc1374d838ad2 0x1d2c21d883a9b0b 0x114c56c474b8f36) (w 0x17744e9824095b3 0x3bc0638d5a93a7 0x3ba6c3c06b1ab7 0x361c4114d8980d6))) (q (q (w 0x13341aa84de9b0f 0x209c41b882b0a7e 0x356c28a85170a1e 0x1d2c41f8d87100e) (w 0xcea413c8231076 0x123c389850f0dce 0x10444998497073a 0xf643a5819f000e)) (q (w 0x123c4f386f88e27 0x2400384970932 0x14fc30e4007833e 0x444018838b0666) (w 0xfbc19083f508a6 0x35e419a83568013 0x1d2c3898007081a 0x1d7c4cc882307b2))))))))) (q (q (q (q (q (q (q (q (w 0x80c6b040079076 0x24003805902fe 0x48412c8517106e 0x1d3c2f1874b107e) (w 0x8f415786a1024a 0x47c2ee87610ce2 0x202c4118aa70f82 0x1e6c41883d9023a)) (q (w 0xa3c09189391076 0x20c408e8827100e 0x357a003c9390f36 0x130c221845d0766) (w 0x20bc409819f0982 0xc622e807e8013 0x125424786f70d66 0x20bc409819f0012))) (q (q (w 0x2cbc6b9882a8013 0x2441b86431ab2 0x324c55182dd1086 0xabc003827f101e) (w 0x1d7c3388999047a 0x48441385dd0ec2 0x1b043a5883f023e 0x48c3a785e31272)) (q (w 0x20c4411879b024a 0xf6408e880b1076 0x2603c87e2800f 0x202c08f812313a5) (w 0x240038095023a 0x1d2c3cd88311046 0x312c41d8cb31076 0xa042f040079076)))) (q (q (q (w 0x35a400340098b9a 0x16623f861a800f 0x8f203cc4850c35 0x1c2f8407f93aa) (w 0xbbc18340078f36 0x47e1bb846c823b 0x2f441ca85a914f5 0x48e2eb8b208243)) (q (w 0x2652092c9f107f1 0x17dc334419f899a 0x110e2a3861e8717 0x1c40f84250f35) (w 0x11b618b84ca800f 0x1bc2265c3170ddd 0xc5c37a45f1862e 0x7461c781d08ddf))) (q (q (w 0x35621c7c27d16bd 0x2ec69446f18c86 0x1bde13c8aae8deb 0x2dea20ac5cb0829) (w 0x172c64e47138b9e 0x1e6e325895e8e97 0x34023e0c5d91391 0x147c69b47e38c86)) (q (w 0x202e1428d1a900f 0xb6a407c27f1afd 0x119c29b42db8be6 0x204e2f98c2a8a6f) (w 0x22821b6c36d0aad 0x174c3664557801a 0x207e2d98b7e8d9b 0x31f2411c5cf17b1))))) (q (q (q (q (w 0xdac25c4827892e 0x16d428044b7896e 0x172463f44b989fa 0x1406116880a89fb) (w 0x155a405c6411025 0x119c5f4455780ba 0x143c28a88f09027 0x217c02e88b29057)) (q (w 0x115422e8360905f 0x2f142de84dc9063 0xb54242861b0c3e 0x6c60844dd8182) (w 0xd4c2d18573106f 0xe240a885530312 0x102412881b1006e 0x17dc2fa81270396))) (q (q (w 0x187c29685bd0b7e 0x30416a89dd178a 0x4e41204553890a 0x20fe0038c6e9077) (w 0x90a421c64514c5 0xabc1fc88a193e2 0x257e30b861908a6 0x27724cac56b0829)) (q (w 0x171a4e4c5f508ee 0x1bf439f49d3899e 0x279e47a8bc293ab 0x2abe2f985d30b8d) (w 0x2c862a382d30c3d 0x2d7e237847b13cd 0x15c40e78d4d16d1 0x15144f384ab14c6)))) (q (q (q (w 0x2f8c5af89ad0c2e 0x2d7e2f9882911ea 0x64a5bdc28518a1 0x218a5bfc05b02ce) (w 0xf9c20b4bc38a2a 0x89412f44178ba2 0x2a5c1fa4225819a 0x2a5e49d898d08ce)) (q (w 0x1c32c86770149 0x127c24c88de978b 0x1fcc24b880497b3 0xbd451a4bd997b2) (w 0x1da25f4c0d10952 0x14a458c4c1181b2 0x3340698bc49633 0x31461148d229857))) (q (q (w 0x35a51eca3d0bb9 0x35e12e825b007e 0x31be2f584a10c49 0xfe263ec6ed0675) (w 0x12944e24c7f9896 0x185a649c0070942 0x102244ec89d0a9a 0xddc2604d018b82)) (q (w 0x1c5724d1b8986 0x2bf60038afc95cb 0x196235fc0070d7d 0x1c0054659800e) (w 0x1976003865c8017 0x197a333c0070ccd 0x1c332465f800e 0x1aae00386aa8ccb)))))) (q (q (q (q (q (w 0x1a9a356c0070d59 0x1c33146a7800e 0x19d600386748cc7 0x2fda0d0c0070341) (w 0x1c4e24bf7800e 0x1a8e00386a2938b 0xb225f6c00717d9 0x1c6a742c9800e)) (q (w 0x34a60038d449a47 0x1692003c0070d29 0x2d6a34ac1f50762 0x59c0ca4d37857a) (w 0x192c0044d4580b6 0x2a405988b29a9f 0x127c565899c8153 0x1a740af499d85de))) (q (q (w 0x141c4464d598cca 0x9fc44b4d5b9116 0x1acc38b4d5f8f76 0xf43334d61823e) (w 0x40c04b8113022a 0xf408a4097813a 0x26c69480f70226 0x1a2438a8097023e)) (q (w 0x346c1cc83610d52 0x1a3c29084c10986 0xf636c89990da6 0x25e4688ccf11a5) (w 0x271204ec6650d55 0x321a081c6fb03fe 0x47e3d187bb0b9a 0xf2344c0cf081d)))) (q (q (q (w 0x17b44ce83070f4a 0x18ac4978a210c52 0x9ca01ec49f05de 0x13345bc47159282) (w 0xf45d18784933b 0x584139403d85de 0x18745fe85b30b7e 0x9cc0b081b09ad3)) (q (w 0x35ce2d985bf0bee 0x35fe0e581c10b3d 0x1a5e09d86650d2d 0x197c355868303b1) (w 0x172444c41d98cca 0x18aa6c3c0090bc2 0x125c5cc4d8b894a 0x123c22a8c289b1b))) (q (q (w 0x4c00b87689b1f 0x166a6c8c8e70036 0xd826c9c5450792 0x1041ca8d958cce) (w 0x12f401283230106 0xfe41fa840d1266 0x1e0c4c68a5b1332 0x125c1ec877f0f02)) (q (w 0x121c23b8d489b2f 0x2ca411687669b33 0x14fc2d24d9b849e 0x65403187669b3b) (w 0xac0c74d9f9456 0x4a45594da1832a 0x2d3a6d1c4b91567 0x8c34b4da584f6))))) (q (q (q (q (w 0x19ea34bc23d047e 0x9e4558467b8cba 0x5ac1a384fe9b4f 0x20c5e24da98baa) (w 0x36ae0ed8566978b 0x9c454fc161153d 0x36b614085cd04da 0x2a7e1368a9f1151)) (q (w 0x36be05c827b1691 0x331a6d8ca070c7d 0x175c6894cc78576 0x24c613c89309a27) (w 0x166a6d9c1690a05 0x36d62938529079e 0x33926dbc5d71339 0x2de2672c52b0a4e))) (q (q (w 0x15c27c4b798bae 0x1ba419d4db989f6 0x37413946e98de6 0x56e0ad8a829b77) (w 0x27124a1c5e51285 0x14c13845358a6a 0x9c121405384de 0x173c31b4dbd8dc2)) (q (w 0x31f63338c7c9b7f 0x2b5613b833515a9 0x1f6648a8ccb0fb1 0x34ee2708d3b09bd) (w 0x103a6e0c0b301dd 0xf542cd4dc3819a 0x14a420a88e70ca2 0x235a6e2c52b0a4e)))) (q (q (q (w 0x1b743fe4dc78682 0x1d5c4a9834111ae 0x246432789150bba 0x149c1ea859b0c92) (w 0x8646e289110a52 0x37260d581a7042e 0x372e1fa80251855 0x373644882e916c9)) (q (w 0x224446b8be90ff9 0x14ac27c85d70baa 0x17743ab89531272 0xf542cd86491232) (w 0x371448885290a4e 0x6ac0d382170432 0x12643fe4be99b92 0x339428a88f49b93))) (q (q (w 0x24e420683d9118a 0x3445ff4dcf8eae 0x235c3fe8bff892e 0x175c2ea89191122) (w 0x14ac29484f91a6a 0x37465f488e703ea 0x24446e48dcf0bb9 0x37446e383351b8a)) (q (w 0x85c42d8be911ce 0x69e0d581a70432 0x8662e78d6d0c7d 0x6ac47a89a509c1) (w 0x6ae2958527035e 0x6be295852916f1 0x37324d2c9390aa1 0x10544888919035e))))))) (q (q (q (q (q (q (w 0x239c0fa852b0a52 0x1b245664b79834e 0x1774566c7610eae 0x244410c8b7897d3) (w 0x14a429688e7082a 0x18fa10cc1f50a56 0xb7417489190b9e 0x2de668e85290a5a)) (q (w 0x8645bc84351221 0x8640d788908433 0x254c4ed4219834e 0xba42ee87571272) (w 0x173c2e589191222 0x2de61748be893b7 0x14ac29485d71b65 0x36ce29484b897d3))) (q (q (w 0x172c48c8b791221 0x36cc0aa84f91a6a 0x14ac2948be91122 0x2de610c848d034e) (w 0x24e42a884311189 0x12342ee87570f6a 0x26c448888d7066a 0x15465bc82190682)) (q (w 0x22442a889db09f5 0xcd41a081af11ae 0x69c10c848d16f2 0x1f620d3c52b0a52) (w 0x14b415782bb057a 0x2b6430e42198a4e 0x245446283d909be 0x14b415782bd0432)))) (q (q (q (w 0xc3410cc52b0a4e 0x26343b086db03ea 0x1ed2296c5dd0eb2 0x14b446b8551884a) (w 0x14b428388f48a5b 0x6aa296c1a71202 0x240429688770a0e 0x7844e2452d834e)) (q (w 0x26c621d87b48fb3 0x276e15882b90d59 0x14b629689b11221 0x1bb256cc4a51a45) (w 0x143c4884b798cce 0x26c40d3890110b6 0x31c13b41a78a5a 0x7d44f0452d85ba))) (q (q (w 0x2fa6324859a93c3 0x348e2f3845b0c09 0x33c23a4c6ad0e91 0x19246da4db3857a) (w 0x37162f286069b6b 0x1ff26e3c0bb04a1 0x5545514dcd81a2 0x14a40d784fb1122)) (q (w 0x4bc1214dcf8a56 0x374e1ec83f49ba3 0x20624cdc99b0619 0x4d411e48199292) (w 0x6ae0d5885a9bab 0x18926ebc2210479 0x1cea6ecc49b0ac2 0x37246274ddb8cc6))))) (q (q (q (q (w 0x313e46b83b10bba 0x197a5f0c2e317c1 0x33c26eec6a702b2 0x115c5c14ddf8582) (w 0x130a6f0c4c10986 0xc8450f4de39706 0x57c33a869a9bcb 0xbb417186aa9bcf)) (q (w 0x37ae1ec8a969bd3 0x1afe12181310d7d 0x69c29385291aed 0x145c0d54ded91ce) (w 0x24446f6890d0a22 0x35dc48641ab9362 0x149c29485171aef 0x239c4d88911034e))) (q (q (w 0x14a42858d769bdb 0x26c448881a70a4e 0x6d411e4d7791ce 0x8640668cf70d2e) (w 0x1b24338898d04ba 0x1d843ac8d530db6 0x339446283d90bba 0x87c455851111ea)) (q (w 0x26c448881ab10ee 0x24040d7889105d2 0x8666f6885b1aee 0x24bc01f80cd15b1) (w 0x24ec4a98aa304ba 0x1d643ab86c90ce2 0x179415e85dd0ec2 0x24342ce864f122a)))) (q (q (q (w 0x147429482e90432 0x239c0d388ab0a4e 0x24040d78891043e 0x21dc6f6885b1aee) (w 0x8664d889110356 0x235c2ea8c971b9d 0x216c6bb89010432 0x21dc4d889111bda)) (q (w 0x373465b41ab8356 0x144447a8ce5118a 0x22444738db5121a 0x24446f6885b035e) (w 0x246469a83351362 0x35dc480852b0356 0x2f2c46b41ab8a52 0x14a46bb89010356))) (q (q (w 0xe644e241ab8a56 0x14760308dc08433 0x126406889490f85 0xee623183b890ef) (w 0x2a0a3fec8770ff9 0x19f20bdc30502f6 0x2a9a06bc0d70016 0x2a0a33eccc70b5e)) (q (w 0x313a455c2dd02aa 0x2434480859f1796 0x14a442d85170a1e 0x24440d3852b0a4e) (w 0x235a295c1ab1362 0x26642618dc9084a 0x167c2ee83b10ebe 0x6bc480850b121a)))))) (q (q (q (q (q (w 0x1ed40d385270a52 0x14ac0d589b11222 0x1b243fe88d6834f 0x17743ab89390ec2) (w 0x26c448881a71122 0x28c32f41a78356 0x69e2a881a68357 0x199a0d7cb791aa9)) (q (w 0x37a46c5452781a6 0xa6414b83048a53 0x174c5af452b844e 0x222c47088fb11fa) (w 0x10341cf8c2e8aa3 0x1c5c23547b5894a 0x355420647178d66 0x116c2f38a3c8ffb))) (q (q (w 0x89e14c822690b7 0xa6630e85e30c49 0x224639d85e91af9 0x2422462c5e90c0d) (w 0x235e13985d70ba6 0x28b2473c3950985 0x1ef43cb87bb0c8a 0xc0a47ac7a10f5a)) (q (w 0x12ac6a4430397da 0x2d413d8a029203 0x244660a84b8921b 0x316248ac27b1449) (w 0xad446249198be6 0x19fc00180d4918b 0xdf43d288310dc2 0xe7c14c40d588aa)))) (q (q (q (w 0x26c60d38b528cff 0x9c2516c17109fd 0x2b662d985e317ba 0x1d3a48ac2291229) (w 0x90a5a9c5250a46 0xbc25afc1310572 0x17ac1b042f18bda 0x2de63158629073e)) (q (w 0xa562f682950c51 0x2f2e2b484cd1a69 0x9da236c6b508d9 0xe0429e4bdd8ba6) (w 0x119c22d86f28a7b 0x238423f87d2989f 0x355629f84e699cb 0x1a9a6bbc2b71bad))) (q (q (w 0x1d3a6bec2e105d6 0x20fa2f7c6a70bde 0x36d61fc83fb06fa 0x21e26e0c5ab0c09) (w 0x21fc438887d19fe 0x174c503866e9b93 0x185c41c88930a9a 0x37360d385f318b2)) (q (w 0x270c1578dd109c9 0xa744e34dcf8a7e 0x71c2da8b6914c6 0x14fc6aa84df024e) (w 0x271e0d385f3165e 0x36fa690c02f1a41 0x13345f54dd18ad2 0x132c39e4beb8b9e))))) (q (q (q (q (w 0x1da23a7c74f0a76 0x36c3974dd781b6 0x37be2dd84de9bdb 0x37c62e785771085) (w 0x2d925c6c0cd1719 0x9463e4df3840a 0x6c60d381b09beb 0x2a123b6c1a70ed9)) (q (w 0x69c55c4a85834e 0x29a60d38a689573 0x27a2537c1a714dd 0x69c50349e9834e) (w 0x29b60d38a6c940f 0x2d625aec1a716b9 0x69c4544b59834e 0x4e0d380129153))) (q (q (w 0x5a4efc1a713bd 0x69c00d4017834e 0x21a60d388688037 0x3002366c1a70d99) (w 0x69c61a4c01834e 0x30ce0d38c32986b 0x314a6a6c1a71a99 0x69c6974c53834e)) (q (w 0x2ff60d38bfc9a5f 0x36b241bc1a7106d 0x69c6b44dad834e 0x36c60d38db09ad3) (w 0x2aca6d1c1a71b45 0x69c54f4ab3834e 0x69e0d38d72953f 0x375a6b9cbb11225)))) (q (q (q (w 0x20c33d4dd781b2 0x2fac4164df78f4a 0x4a441488451072 0x37ee009876a9bf3) (w 0x2f163d280cf1789 0x34d26fec2e50d55 0x6c3b14dff8ad2 0x6c3974e018026)) (q (w 0x6c00b87649c07 0x87c6a94e058026 0x31b2704cd291c0f 0x5c6fd4c6d828a) (w 0x150c2704dfb8036 0x49c1294e0b8282 0x150c2734e0d8256 0x6c3944e0f8282))) (q (q (w 0x2d746284e118026 0x16e411582fc9c27 0x385e70982511c2b 0x8f2704c3d91c11) (w 0x5c7014e198b56 0x6d41824e038026 0x1aaa70dc23d0d2e 0x1f1270ec2b10572)) (q (w 0x38643044e1f8586 0x353423d8d489c43 0x210c33785770aea 0x15c453648438b9e) (w 0x17cc3ce88429c47 0x190c4e348438c8a 0x1e5c05087a0938f 0xf0c19e83569c4b)))))))) (q (q (q (q (q (q (q (w 0x285650a87be8787 0x32da713c14519e9 0x2c341394e29818e 0x2a144be4b0d8252) (w 0x84c0d8497d8c8a 0x1a4c09d4e2b841a 0x369e0a28da69c5b 0x12d26fbc0a31bed)) (q (w 0x38be3378ae1075a 0x2a9a54fca07153d 0x7a45364a1d943a 0x364c30c85a51c63) (w 0x1682719c5450792 0xb345368e2b0ae2 0x151430b86190706 0x24344234e358be6))) (q (q (w 0x1bc271bc8490f8a 0x2042455cd391156 0x28960958129144a 0x1e5c05680bd0ecd) (w 0x11162f384449c73 0x225a71dc05d06ad 0x4dc11e4ded9bda 0x8c468941378572)) (q (w 0x15a4109859c9c7b 0x384600b8e109c7f 0x344a700c0171c01 0x170c40a4e418452) (w 0x7740af4e439a26 0x391640a876483bb 0x6c2723c1691a65 0x38ac0ca4e49855a)))) (q (q (q (w 0x39360ef815e9c97 0x1f52722c31f1c89 0x632727c9071406 0x2672728ca6d03ce) (w 0x26762eb8d431602 0x344c1a8822f1c95 0x3242725c1691c86 0x36ac1824e539bd2)) (q (w 0x2a140884e558c4e 0x4ac689882c9caf 0x396e6068d4c9cb3 0x397662c853f1bdd) (w 0x6c24ffc9ff1c85 0x39343154e5f8396 0x299c41e4e4d9506 0xd5a533c127101a))) (q (q (w 0x74401c4e618642 0x398e24c88008073 0x250413681f11601 0x39960b48e431a26) (w 0x1c5a733c7a716b1 0x11844c7471786fa 0x39424c7c3d91956 0xb0c4ba4e51849a)) (q (w 0x29b438749758bca 0xd540cb4e6984a2 0x16632680589cd7 0x20540f88e4b1601) (w 0x9cc2e1826d1282 0x2241364e4b8b9a 0x63c0c981e7105e 0x51469281791ae2))))) (q (q (q (q (w 0x23e46d38a6d02c2 0x2b1a417c83d1242 0x15b427d4d718282 0x39be63188009cdb) (w 0x39c610681630329 0x1682739ccb11001 0x29b430a820d0ae6 0x125c65289328c2b)) (q (w 0x11844ee87dc994b 0x3444004e7588a6 0x117c1ec8e6e9cef 0x193c62c4e6f9cee) (w 0x2c9616a8b249cf3 0x6c273dc54d0361 0x29b46968b33158e 0x34b60c9819703ca))) (q (q (w 0x32d273ec14500d6 0x8ac5bd4cb58096 0x1fda73fcab90362 0x95a740c0c718c6) (w 0x238a741c0b51572 0x34b2742c7d5131e 0x31f2696c145142e 0x318c3cc4e878086)) (q (w 0x2ef40f4818e9d13 0x2cdc12b841514da 0xd8c1998356966f 0x12e40f48d2b074e) (w 0x1740b58a2b0686 0xcfc1e08e3a874f 0x26d41998d491c72 0x192c6438c171392)))) (q (q (q (w 0x305e3cb82d5125a 0x284e2e486411425 0x303271dc2ed125d 0x6c2745cd3106a2) (w 0x94412b822b027a 0x2e9a747cab91d1b 0xe9a5d3c71103ea 0x14d2748c5cb190e)) (q (w 0x118433945358a66 0x38e417487ad092e 0x1d9c6cd88a7055e 0x366e0a287a30f7a) (w 0x3a4e3b180ad0f91 0x189a74acaf70fd1 0x25644004e9783be 0x3a6e44a8e9985d2))) (q (q (w 0x185274ec1fb0615 0x16c18f4615878a 0x14046968cdd00c2 0x83459d4e9f828a) (w 0xca42734ea18ae2 0x12346604ea38a82 0x15c410685a29d4b 0x20f44e48e7f1806)) (q (w 0x7ac31d4e7f97e6 0x29b47158571032a 0x385e1428e17059a 0x1bec1b080710ccd) (w 0x12fc078839b0646 0x1c74089811707ea 0x24e41738691131a 0x24cc40087110e16)))))) (q (q (q (q (q (w 0x26404f8e17091a 0x96444083d9012a 0x1ac2f98e75107a 0x398c38440719236) (w 0x23e42f98e7500e2 0x10e447440718fba 0x11bc23d8dfa81e3 0x3a9e09c89f48227)) (q (w 0x200a754c75d1129 0x10324acc2e912b2 0x256444b4eab866a 0x3ab62ac84b892b3) (w 0x139a757c4370f6d 0x51c19681970b2e 0xcb4273459780c6 0x19c470d4eb1828e))) (q (q (w 0xe47584eb38db6 0x3a1a01cc147065a 0x1044499825f073a 0x39cc44a4e8787b2) (w 0x9b431789409d6b 0xc6a75bc1691a26 0x2844c74eb99636 0x2a9c4f88cc69d77)) (q (w 0x7940bb4ebd843e 0x3afe658879882ef 0xb9c4a64ec18f46 0x22ca762c4991d87) (w 0x376c29d4ec78462 0x33366668d7c9bb7 0x1d4a3aec75d1001 0x12f24aacb5b12aa)))) (q (q (q (w 0x4bc68547fd8ffa 0x20541a881949d93 0x10ec3d74ecb82d2 0x3b3e21a88889d9b) (w 0xcde19c83371b29 0x147628e8ec71a25 0x248a6cac3351d59 0x3b144004e999d32)) (q (w 0xe6c0f18bf69d5b 0x1a443c181170c56 0x24cc1bb8711151e 0x125c1ec882718c6) (w 0x22521bbc2ef1716 0x19542cb87a7194a 0x165e06388eb0c42 0x11dc1fa8c031cc1))) (q (q (w 0x16ec6b84e6188a6 0x39826b4c61d1ad2 0x1aec19a871f131a 0xabc6b484530982) (w 0x20f41ec8801007a 0x1f7429f849700d6 0xfea6b4c8eb1d76 0x26341208db5004e)) (q (w 0x1b472b4db593d6 0x1e5408c805f0416 0x1c7463c83b10776 0x318c49984531272) (w 0x2cc24c883d07b2 0x8bc58c89408167 0x2cc3ee420b9a66 0x1e9c400849909ea))))) (q (q (q (q (w 0x1f0a059c0c707b2 0x2c6606884991aba 0x31e26aecead1129 0x20041dd845314fa) (w 0x8440e187950c3a 0x50427381970642 0x20f41ec8a9f0a9a 0x117437042118be6)) (q (w 0xfec1fc80030777 0x1a4a53ec98d1b6a 0x4ec22a80f50d02 0x33404382b90562) (w 0x8fc12083f90006 0x87c4f5898d1b6a 0x3a9a043c3d91d7a 0x41dd40f5864a))) (q (q (w 0x1a0640b89328777 0x1ff4264815d0bdd 0x24e438f825b026e 0x1bfc4c686c90ce2) (w 0x39322f7c21f0e0e 0x254c571862b09de 0x393655188179272 0x205a72bcead13d9)) (q (w 0x1b2432e8aa30d36 0x27d438386ff0272 0x34c17483d907f6 0xfe240bcca5019a) (w 0x363c6f145ef8bde 0x27d61ec82b90d5a 0x11ac2ae87190a51 0x39dc44a446b8e2e)))) (q (q (q (w 0xf415c83768a53 0x22c438bc80106ef 0x1a3c08a47199246 0x2f7c347c0f70da6) (w 0x197c355868300e6 0xae41588b8b0cca 0x200401e82ef019e 0x1f7445881190f2a)) (q (w 0x28c04d89231d76 0x1a0e16f8dfc80e7 0x33724bec47f12f9 0x69a6f1ce790b76) (w 0x14fc62a8de30282 0x2e0c0e986ac9bfb 0x246c2a68a890362 0x270c30f85e30bee))) (q (q (w 0x2a2641e88b10c36 0x20da039c0731b11 0x39742fa83c50796 0x20d673c8de3106a) (w 0x152c1948def0c2d 0x3ab62298c289d4f 0x1aac2af81fb186d 0x33c15c82b10cca)) (q (w 0x1dfc60a4ebd807a 0x1e943d78db5150e 0x3b1e58c8804982b 0x33d2768c2dd1731) (w 0x3002769c12f0642 0x1e6276acc0d150a 0x1e8a76bc21f1632 0x10ec3d84ed98876))))))) (q (q (q (q (q (q (w 0x20c42f783609db7 0x199c32f83230dce 0xf6407a88170cba 0x33406982e9092e) (w 0x365c5bc45ef994a 0x11bc23d8e008dcf 0x3b7e24c87f89dbb 0x25f2770ca850c35)) (q (w 0x25f63d68e250f3a 0x210c6f8846f1a99 0x210e3ce85f30cde 0x20e26f8c0a10fc1) (w 0x103a771c12719ba 0x27cc1fc4a7394e6 0x3b96174815a93e7 0xeb43374ee78d92))) (q (q (w 0x90a774c5f30c6e 0xbd43404eeb855e 0x15ac25c46818952 0x8745ab8aca9ddb) (w 0x3bbe21d879e96af 0x166a778c56b0b45 0x1dcc6018ef38ad6 0x28c092883a9deb)) (q (w 0x3bde2238772824b 0x29ca340c0d10d01 0x1a020acc0d302b2 0xd743734a73843e) (w 0x28c6948c7d06b2 0xcb40a684e28dcf 0x3bee1d388b29df3 0x1bb277ec3b11465)))) (q (q (q (w 0xf641fc87fd1a52 0x214c28a88e08ddb 0x145466e88288ffb 0x3bfe093812d1012) (w 0x1f6a630cb4118c1 0x23f2780c7c50a2e 0x145c48f4bc39786 0x37e2782c8631e07)) (q (w 0x23826fcc8090a2e 0x285a783c8e90a22 0x15dc27d4a1780d6 0x3c2e28a87ae9e13) (w 0x21c4786c515108d 0x37d61cf8df49e1f 0x3c463cf85170f6d 0x3c4e43c8517108d))) (q (q (w 0x20c04f8041035d 0xfe453d8933097a 0x1d7c4c689391332 0x125c1ec87590eae) (w 0x145c48141af88c2 0xcb46874f1590ae 0x20145ec8c689a1f 0x2545644f178816)) (q (w 0x114c2dd8a8a9593 0x2a2e29f89c3165e 0x1db278cca731001 0xf3c6ce4f1b8112) (w 0x5e477f88389e3b 0x2c9c4994f1f8a2e 0x11241f64b278bba 0x275c26a8a1e9e43))))) (q (q (q (q (w 0x3c9667588749e47 0x23c259dc56d1675 0x373a793c8f70a16 0x3b4c4eb4f2988a6) (w 0xcf47764ed3943e 0x3cae0b081949ddb 0x38fa796ca85041a 0x2acc7844e3f8a8e)) (q (w 0x29fa784c5cf0362 0xf047784a7f8652 0x16ec6b881a69de3 0x10ec1468c74834f) (w 0x3cc65bc8a7a9e5f 0x15ac0d88d99173d 0x2652799c79d0ada 0x187c30c8d990b76))) (q (q (w 0x1dcc19e8c00932b 0x183e41e85f50c1e 0x300630f84771de9 0x30642b4854718a5) (w 0x10ec797879d0f7a 0x26c06786e69deb 0x30a44bf86bb05de 0x16ec30d84530f32)) (q (w 0x13a41ec8f33082a 0x1e5c24b87b30f4a 0x10ec21a87ad1d76 0x3ccc2a389949e67) (w 0x1e843d68ebb0f2e 0x186a4cac43b086a 0x6c43b985f708ee 0x27bc41e856d0ad6)))) (q (q (q (w 0x183e2d9860e9e67 0x19c7308ba50e0d 0xcf40fa81e5042e 0x300c3b985a31dda) (w 0x3ccc307861b08ee 0x27bc60089ef0a8e 0x25b41ec8ebb0fba 0x85e4ca887b0f72)) (q (w 0x2f8c44a8ec511d5 0x151c400877318a6 0x268c30d84471b26 0x17cc66085cf0ad2) (w 0x3bd441e887b1246 0x15ac5d64217842e 0x151c0d8460f8ad2 0x16ec2fb8bf10c3e))) (q (q (w 0xa5435549958c36 0x2a8c11e813702ae 0x2a3c36486710f06 0x27cc3738a7b0e22) (w 0xba409a81250cca 0xf6410f849702b2 0x23e2092cca5019a 0x34e210bc2171d9a)) (q (w 0x314c5138265069e 0x2bd2373c5690de2 0xcd41a78a7b174e 0x2a142b6816d0972) (w 0x1b9c3de8ebb0f2e 0x3cbc4b6879d0f42 0xabc1ec843b18ea 0x151c0e1859c869f)))))) (q (q (q (q (q (w 0x314c4a688948dcf 0x123416e88010dce 0x17cc66085690de2 0xf4400494d907a) (w 0x1ee25d3c2af15eb 0x248c57a8c0192ce 0xabc1a7887b129a 0x15b45fe4217842e)) (q (w 0x1b403a434f8b1e 0x5c419e83af06d2 0x3e407e82770ee6 0x20f40d8822f054a) (w 0x3ec459406d8bae 0x19943b98343003e 0x5b43558eed0972 0x16542a2806d03a6))) (q (q (w 0x192c458890f0c1a 0x2ff42dd8bf080db 0x44203ac5d70c3a 0x3b4036c10d00da) (w 0x32c229834f00ea 0xac46c680c7019e 0xbbc01e83770572 0x102c0748801096e)) (q (w 0x1f7441e88b1121e 0x190c49187b91d76 0x3a6325864f11d6 0xd5c3698335195d) (w 0x3ac3ca806f19ae 0x2a4036810f0232 0x8bc152827302e2 0x102c25b85d711d6)))) (q (q (q (w 0x248c40082ef0c9e 0x16543b6864b0c86 0x1be2eb871480db 0x1bc0b6806d0361) (w 0x32c229834f00ea 0xac46c680c7019e 0xbbc01e83770572 0x243c1ec80e91002)) (q (w 0x3aec3ee883d1162 0x23ac32189230f72 0x1a3a036c64b0c9e 0x1a1461b8a5f03c6) (w 0x19940058bed0d56 0xae41588b8b019e 0x125c177803d06ee 0x2e04d80a31d76))) (q (q (w 0x243c03680759002 0x23ac32189231162 0x762036c64b0c9e 0x263452f83fb064a) (w 0x1e143bf86db0d22 0x114c30e85e315f6 0x363415880cf0196 0xbbc01e83771716)) (q (w 0x22c448783d91002 0x151c0d98ebb092e 0x1b4458890f00ea 0x193c47586431246) (w 0x3cc2036c64b11f2 0x199c35b893912a6 0x87c1ec80f50482 0x125c1748b75019a))))) (q (q (q (q (w 0x1b478c88948153 0x192c43d86431246 0x23ac4918ba7042e 0x192c327864310f6) (w 0x15ac65c406d842e 0x3ae0f2859c81d3 0x3b647e85091211 0x281c2e3801907d9)) (q (w 0x173423b8e2f04c6 0x151c32585f30c36 0x98c2e340f59832 0x122c22384491916) (w 0x17cc30d80f51016 0xfbc2e685e101da 0x12ec32584cf0816 0x3e621d828c81eb))) (q (q (w 0x25b407a80ed141e 0x14243d740ed80da 0x17342f082830f62 0x223207ac06d0c96) (w 0x4d44f9821f0a12 0x23fc092888c81f7 0x114c76685091102 0x1782086c64b0c36)) (q (w 0x4342d980f981f2 0x1643ea410d8c96 0x3ec050850911c6 0x166325861b08a6) (w 0xba4663898b02b5 0x23c44458ce5043e 0x3e42d9861b00b2 0x1b41ec80f5021a)))) (q (q (q (w 0x21ca02cc0ed0c96 0x164076c8710a12 0x15c4629405980da 0x166a07dca8505ae) (w 0x7bc075410d8ae6 0xa3450787bc81d7 0xf43fc41258876 0xf43fb82af0a12)) (q (w 0x29cc3fc415b855e 0x1eba0ecc509111a 0x76447081e3886e 0x1b407a812502b6) (w 0x16603680ed00b2 0x281c2b78ef70c71 0x186c2a3854518a6 0x190c2f9883d1346))) (q (q (w 0x142448240ed8ba6 0x1b402c88f901eb 0x1b60e085a480b3 0x56e69d84e106a6) (w 0x16cc2da8d3f165d 0x322a0ecc64b0a7e 0x169422381c3140e 0x139c75183530916)) (q (w 0x268c07d895f025e 0xf643ce87bd0be6 0xfbc25d8d410a7e 0x76464382830c96) (w 0xfe44c6871f14ae 0x85e6a0845307b2 0x25b20adc15b09bd 0x2a1210bc059042e)))))))))) (q (q (q (q (q (q (w 0x16ec2cd8b2f0ae6 0x1e746cc815b0782 0x14fc14182171c4a 0x192c0ec8c871a82) (w 0x192c0ec80f900b2 0x26dc3d040f980b2 0xcda07cc0f902b7 0xfdc21f822306f6)) (q (w 0x122c65683fd12ee 0x24142738ea30642 0x25343ee812f0266 0x3ec4af8453055e) (w 0xfbc2f989191346 0x22c4487853f07b2 0x76673184bb107a 0x300c69d806d09c1))) (q (q (w 0x187c30c84770b76 0x1f745d3806d8a7e 0x21ec0ec89231d76 0x34ec0e084e083b3) (w 0x14c4b48292842f 0x11fc0e182d9053a 0x170c2668c59165e 0x7a410b85b50b76)) (q (w 0x23ac78e83cf0b36 0x2bd449142238a7e 0x1f7403682af01f6 0x20f411181d90142) (w 0x76602c80f910f6 0x11dc601810d0ee5 0x34ec2dd8c59090e 0x14fc03682d7150a)))) (q (q (q (w 0xaec3ae406d907a 0x225403687dd0142 0x3e443d805903b2 0x17d423b861c80db) (w 0x193c75688ea821b 0x1bfc4a9862483b3 0xc846bf83fb0ab2 0x178c69d84df09c2)) (q (w 0x300c0ec861d0b76 0x190c491853f021a 0x1f7424b83d9174e 0x23ac32189231d76) (w 0x243c03a887b0c9e 0x23ac32189231162 0x365203ac87b0c9e 0x1d403641d982aa))) (q (q (w 0x217a02cc05901f2 0x6c202cc0591dde 0x1b62dd85f717e2 0x1ef43ce80fb1c49) (w 0x38041d2859a80eb 0x121c23b82fd0ae2 0x22643e48a85059e 0x1ef207cc53f1022)) (q (w 0x125c61442238876 0x10ec3db426387b2 0xd3e7668513059f 0xd3a1a9c50d11c5) (w 0x12643f3434f80b2 0xff6282885687ef 0x3bba224c43510a5 0x199470e434f869e))))) (q (q (q (q (w 0x2e00587fe8b2b 0x2a61ac84d50151 0x152c1c38d0512bd 0x74c4e243599d4e) (w 0x39ea1c3c1b10726 0x1a2435f44d58bee 0x1b4c36a893913d6 0x2a1418681d30f32)) (q (w 0x118430d8797055e 0x1ecc3ce8c2908a6 0xf6411185f30876 0x183616787a5040a) (w 0x1e62347c3d91851 0x1c5624c86bf8876 0x183602c896d0c1a 0x29f41fc83bb07f5))) (q (q (w 0x190411143bb931a 0x3ba2306c60d0ebb 0x18646cc854d140e 0x202e3ce85f30c36) (w 0x1ec401883370819 0x15dc49c8999087e 0x314c36986d91c5e 0x2a1416b830d05f6)) (q (w 0x1e743d1880b055e 0x102c21d8e250f66 0x172425d87a507b2 0x96409246d9859e) (w 0x1c5404d80a30db2 0x25b411182cf040a 0x1d74306834f00b2 0xe1c6a441259dde)))) (q (q (q (w 0x187c2fa85f70a9a 0x117422a8ea70c36 0xe1e3ce87b308a6 0xabc15c82b11852) (w 0x18363d2849707b2 0x1836306803d0f31 0x15642ad8a870f61 0x183621d860c8db3)) (q (w 0xabc30d845304c5 0x1dfc18289a90bc6 0x34c0668db50daa 0xf6410f82e9194a) (w 0x25b238ac7a5092e 0x18361a781250c1a 0x2e3d2890b0015 0x19942078de918ed))) (q (q (w 0x26c05183d91bee 0x5fa3aec4970f4a 0xfc01d8a7b0d3e 0x1d744bf803b8082) (w 0x1ecc36c8387186e 0x1e941ec82590876 0x8ec1578205092e 0x1d721c3c2b10572)) (q (w 0x3b9c3c2469f986e 0x10ec36c87b10c56 0xe1c7978ed905d2 0x26f411e4387892e) (w 0xe1c01e86be8ebb 0x1b14551400b8016 0x38742af81570c56 0x25b40058eee870f)))))) (q (q (q (q (w 0x4941a780590c1a 0x1c8429e858c8017 0x363c614873b1706 0xbb433186ad13ea) (w 0x1e9424b860107b2 0x1e6229ec2b10572 0x81421d86d9186e 0x20c4614458d859e)) (q (w 0x14f629e86ad0aba 0x14f22c6c58d1ddd 0x1e9424b83d90572 0x1eb2171c2ed05c6) (w 0x14f6326858d0876 0x199470e855f0d3d 0xae43d2809b0146 0x28c33283870b1b))) (q (q (w 0x81424b87a50136 0x49429e800a870f 0x2e0ad8059069e 0x2192092c43b0f41) (w 0x135430f434f9d2a 0x353226aca850c36 0xa7416c453d88a6 0x18362f989ad113a)) (q (w 0x331a326c5e313a1 0x7ec70e469f843e 0x1c8675e88268d7f 0x48a405c8770fd1) (w 0x3f415648278aee 0x6c45038773045e 0x227630e854d0a96 0x135415788271d51)))) (q (w 0x24662f9883d0c36 0x20f44138a851139 0x3b1444a489d8be6 0x12646148453113a) (w 0x24142668cbb1002 0x196c3ee850d171e 0x217c02c891b040a 0x196e00583d910f6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,28317776298909169624835092882556359134184931999748),(4,140754199961769),(5,76473745379914302614069333),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,959366236432547868),(24,1585329197751640141),(28,76171182104294251924881541),(29,2576106206328545566456228778008583),(30,572010483016966175),(37,1108012517093875847),(41,609136019573626447386241253544),(44,76473450232009123261243477),(47,7674638256169058181253),(54,626473529050466815860840693922),(55,8781690611767021191318),(56,105325098507168459343274285544319492294649652222252189736075976726),(57,12756591099582859340787027069312485457361862306883128413839381),(58,42540427911491259238388230795391836181),(59,13825794191),(60,9445872513898264363165),(63,544968543817842724),(67,4649841502959057529392961247894549092823629830),(73,7748447747163028619411),(75,7896165820435117408342),(78,262463237744553761983627837444),(84,11601851323299758926556390300120973763776402849798),(89,2821381858131627908018285152821177784768045109),(106,144296340892049234050952912657769606340614),(107,51509329287318229683920250671667920900),(116,1108018014988288207),(117,1153054011597119655),(118,77078356169959118277632120),(120,1121528258879160416),(122,1117019159478968361),(124,348491185552477203367380143590430669717532),(125,633902378470253106081599602845),(127,66498963579883003948712076),(129,18611342099260499994968268333337944110),(133,1860056471401062422),(134,1139540462795194525),(137,9335065932723052249140),(142,175930383761439),(143,9187564017382824312886),(144,945892588104301574292467490895),(145,1071983720276615343),(146,16711581748),(155,1387164214124494893),(157,10773348923201055662084),(167,810742502202318980),(168,1026915284316102788),(169,1026919682631049348),(172,28412966863738020437499911),(173,12080578612),(175,10847144907794660253702),(185,819750800968704134),(186,4686022487209388245054),(187,1035927981732978822),(189,792375319181330021054232731685),(207,1040457422433869993),(208,1806001728584532012),(211,626473528423020785786737148054),(213,119989023840511190087385094),(214,8412562077158187901096),(215,933445176779522179785300656157),(216,102266259734690),(232,138554573168781),(236,127001042673703),(238,10847144917140509089798),(241,15302664292),(261,631419242512218195991316447394),(264,190836766530167113744920039188423101444439565256024149),(267,8707894651362471190696),(268,2251609936497483573855380341899308),(273,17047691390),(274,1396163716931960851),(275,14905252968024146075666),(304,279253416688271382),(305,4685909894469455093780),(310,855785096552431766),(314,9076653869361651949718),(330,1720444882952626235),(332,945862663279975253389777682526),(340,1108009767241474203),(356,307041168527758110209454997532),(359,16712073328),(365,9408969982265559056532),(369,23111410891440253236354736586259049461058927722516),(376,1720444882952609823),(379,120897230824728158263427102),(382,77380661434359819607163062),(384,9150157086440144248924),(385,122113314174700370147098665),(391,80273342496835),(396,887298196832829572),(397,896305396087570564),(398,950348591616016516),(399,124804368744580),(403,1459221259950268420),(408,1031448573777313925),(409,1026937276964839556),(411,2150190460839210870385628521054212),(413,1468229558850871302),(420,1035945575865442438),(423,6715425560588031008820),(425,1035951067181613097),(428,5192923331761019288934336038346772),(432,15053020595190753755202),(434,923326993851793540),(436,932334193106534532),(438,9408974517204422500559),(439,986377388634980484),(440,119860593524899),(443,2576128492271751886425418243498006),(450,1031448573509214404),(451,1416251145350781386981951880636289106424537094),(453,9335092957069864034487),(455,1121500773102297223),(465,77380144857956366622785709),(467,5152326320370260023121287215898756),(468,1035950524204638342),(475,1585335794821406800),(476,1585335794821341201),(477,4649849670234526966816608124662051079144751124),(481,1040445326530584712),(502,981902380739747986),(507,756658070088245288),(510,1035920280856076328),(511,1531305793096949828),(522,1121527164602957921),(523,9408839397120100843670),(545,9445872508950931800237),(546,126035128804232467466305562),(548,136900472733736),(552,8892159400978538594440),(565,285857938287773657948827920787178386273595109281202204),(566,262474119626695511910847709250),(585,1585320401255964703),(593,122407650373614628820762655),(595,1396163716932083743),(603,139653010940118),(604,130857387475110),(613,218259904036963),(615,15436906723),(618,77380587539282836839481501),(622,9445872502353392214173),(626,77380587570812985120686244),(634,3579091735399373381661),(635,1387177408264028180),(638,140204444623032),(640,1031423831812808851),(654,337598493176365749410803059159020868780152),(659,123615875086332472095555588),(660,1116992771199787031),(661,122113313940507691361632274),(662,9076622340864583655447),(666,2535581007852476998544656895000622),(667,1878069770868924493),(669,13429734148748914294828),(670,77380587633842486095659101),(676,209463475421276),(680,633898146307029301497164464182),(681,9445872501803636400285),(682,1135039063399170220),(683,8523422683936004055175),(691,13503521126143398363182),(700,1080995317645303982),(701,1144046262788145326),(704,314474552673922235021151223861),(707,12655038453846345760830),(710,1416251145350781386981951843711275762083602438),(712,77380587633869978248642737),(714,262463237855265752722788368388),(715,2865983356172865739350547519974787223804108885),(728,1878068121400131634),(751,1121532109519233172),(759,1416241616613740103339403075900731061398994964),(760,224307217989731),(767,1144052860663316666),(774,42540468506036442838484966577813225628),(775,8892407130847169839230),(778,42540427911502140972838929594485907618),(797,1153061708313116862),(798,9408924972110560551080),(806,1153060607592718397),(812,1751936540138848260),(813,5172640900998914889678014743486484),(814,1769950938648330244),(815,1787965337157812228),(816,4612100396326377136148),(817,1751958533056086060),(818,1823994134176776196),(819,1842008532686258180),(820,9224412492627606724791),(821,15385147558008749203476),(822,175925887311889),(823,9445881522749001416894),(824,3547445),(825,436900847075967036),(826,1769972931565568044),(828,3252501),(829,19949268407121976427069444),(830,12545173132139743846429),(831,7748506937589557275769057701388359),(832,4685864854622742921247),(833,1819512527802261548),(835,3318043),(836,12617996332616565121031),(837,115465033918161135642271766),(838,3514653),(839,3579091739247999885332),(840,3547423),(842,1153054011596349489),(843,51177306242105847302383458256748167174),(844,3350821),(847,1387155418165714973),(848,3547433),(849,262462330902642123870004674578),(850,14757656497436332810258),(851,1783483730447679532),(852,14352044320389790793794),(853,1819512527466643500),(854,1842030525603495980),(856,14499618272979467206722),(857,14794766178158820032578),(858,14942340130748496445506),(860,1134975282328625239),(861,4685909894469455069254),(862,15790975927630359339028),(863,14905478176593420918833),(864,3383607),(866,3137847),(868,3547447),(869,1585336894333083677),(870,77078356138423475190014114),(871,3350847),(872,38386973855492675073204244),(876,75264081564413395032989793),(877,3547457),(878,1720444885033213983),(880,262473514794756239832709087236),(881,33853944789819434383802372),(883,9445872508952139767981),(884,262474119257666047147430658054),(885,3318087),(886,3925396717713596383555582153961607545359867910),(887,216060880781411),(888,1148557009375518910),(889,14610298737421724516418),(890,815235655193903188),(891,824258248953725061),(892,15053110685878018850874),(893,277330608654923736974124138512),(894,3318097),(896,187470893776944),(897,4686035998007800537158),(898,9076816018191838306482),(900,3468402264857574031380),(902,16711360596),(903,76169374120719644240347284),(905,9408924972110828724393),(906,348491183138521321542256642764484154621972),(907,41208644032489705363933124019431579670),(908,5152346093858695571378451773825046),(909,80273342496875),(912,172882219891452806027885848498496400932868),(913,2891897),(914,1720444885033271351),(916,756685010740740136),(917,1026900988382969956),(918,954843394345042004),(919,1134987379439861884),(920,3416421),(921,3383655),(930,3006791),(931,1143994578694602878),(932,1652879341253935148),(933,9224493560170953719986),(934,9335160511064610136211),(935,68623870013699443234546637358607253548),(936,1080944183911415920),(937,14093884498192760496183),(938,963850593599782998),(941,3121529),(942,520004299715280955723422921664809970991134),(945,819735405523927094),(946,1035908187637710950),(947,83572682702980),(948,1008886589873487968),(949,810728206269186100),(950,8523251547150365327510),(952,9076653869361651695667),(953,1117012568181407864),(957,3137857),(958,7268841412844082880644),(964,1148550411634647255),(973,9335174030110769250488),(978,67),(979,9150409303414520447096),(986,115465033918169381509677135),(992,7932928714643804070023),(993,1396163716932059167),(997,1040455772025577638),(1004,2251609936497372893390938420232236),(1009,9408979020804116619421),(1015,80273342496798),(1022,1026943871618064480),(1027,15053034108739421585474),(1029,103374595369077759438938164),(1031,6752269527285920596103),(1033,14021056788617746849869),(1034,1040455772025577641),(1035,1416234810301726839448864548010525579949703188),(1036,115767265224433358701256726),(1037,1139543212379906212),(1039,115461677079162465094197310),(1041,631425591586668718407550746814),(1043,1148544913941913775),(1045,126459139006505),(1047,614073876825574464719307079780),(1048,123314344747336099095494722),(1049,4686035992508094652447),(1050,5192923329040936284947636555161756),(1051,981897982156251301),(1053,11363649242107861958661),(1055,30225949706249592599789572),(1057,633902378470275647172299702424),(1062,9445818464106740195533),(1069,563016479982395452),(1076,1148541615004549255),(1083,12618969115633971027999),(1088,1491011),(1089,9445872513899875238061),(1096,7870515798429769397531877688434732),(1102,42374274429362000722657160824792260728),(1104,1535760461839237140),(1106,11437553330685045284895),(1107,8449437547607555735699),(1108,77075810226508334890238102),(1109,767599902713074198861454958645),(1110,8120680508),(1111,69827109027871),(1113,1116972980930379896),(1114,572023676686557213),(1116,9445881516151260635312),(1122,208915598770235),(1131,55617340012335922936791142),(1139,1585320401457242183),(1146,5608377720136916172828),(1152,9408852910117402280088),(1158,1139511323186667673),(1160,115460939060763134205345854),(1162,9408663735840623763606),(1164,23386869886714225423372222022776880741660905168916),(1171,175925887426591),(1172,12618036870511105556559),(1173,1080990366620917814),(1174,6936804533563372576901),(1175,1720444885033271358),(1176,7859137233649826865285),(1177,1540282755446382614),(1178,1396172513025081391),(1179,1720444882952806462),(1180,3383639),(1181,3416445),(1182,3121505),(1183,4686036004055785652309),(1184,130857387319462),(1185,14093884498193834369086),(1186,1139536614974202029),(1187,12655038443398636167190),(1188,1540282755446104086),(1189,1396149973036736534),(1191,1153061709319864540),(1192,12544348973408069525524),(1193,3383679),(1194,38388006895682650913603639),(1195,4686035992510107738141),(1196,9297978738109106020437),(1197,1148557009912430812),(1198,8744711522236567945300),(1199,5192923331761277002917761473871892),(1200,10268639316),(1201,10201530452),(1202,983124),(1203,136349710483552),(1204,10268639328),(1205,16711352416),(1206,983136),(1207,98966314844212),(1208,3137913),(1209,572025880273731639),(1210,4686035991410394767380),(1212,6715317457704702353462),(1213,2271904730338006202848682145497134),(1214,631425891235246141933781426197),(1215,3579091739247999860758),(1216,4686036005155297280085),(1217,833265447134494760),(1218,123155570753620),(1219,10268442708),(1220,10268442710),(1222,3416405),(1223,4685909891720541347860),(1224,1139543212245663940),(1225,3448953),(1226,5192923330552536308345290353991842),(1227,1108012517094514854),(1228,3514721),(1229,436900847075950640),(1230,76775645023141753464930473),(1231,169878707732528),(1232,3449173),(1233,1153061709319864508),(1234,1860038328989687878),(1235,100065826471990),(1236,1720444884831944759),(1237,2810177),(1238,1148557008301686972),(1239,1026943868463800416),(1240,626473526762809314453939830934),(1241,689132662241525788),(1242,1112492474403037332),(1243,98966315139124),(1244,85772175409180),(1245,1387138925356941332),(1247,6198795141428650868776),(1248,9150274193224595308596),(1249,9445872508951536042172),(1250,262470492037476332793191841836),(1251,9408979020804116955332),(1252,1153060607526084765),(1253,846777897163399315),(1254,959370087072440467),(1255,9076626847213796114495),(1257,9224480048822248685746),(1258,2990417),(1259,544965795038658580),(1260,9408695262688423854230),(1261,1842030525804879918),(1262,9445872513898734067869),(1263,77380587498732848208527522),(1264,21476401329),(1265,833250047327371304),(1266,6825997952930667626524),(1267,1026940575633997924),(1268,105015844151461),(1269,3416373),(1270,833258850064728118),(1271,9445872508949925167261),(1272,2793781),(1275,117658012811350),(1276,10268639318),(1277,125354527105137),(1278,131956697399417),(1279,69822255308815611368489092),(1280,1071983718196240553),(1281,9334881264245931221140),(1282,7010591510958125162646),(1283,1148522920622260386),(1284,4612235510914550038588),(1285,572025877991653407),(1286,3514709),(1287,140204713124024),(1288,1134990675491397717),(1289,1148557009911980201),(1290,725163659088871452),(1291,101166412488857),(1292,3449209),(1293,2629753),(1294,13909281927475604398109),(1295,544983389372448788),(1296,1720444883154198590),(1297,9335052421375286984858),(1298,1148519070989205558),(1299,1153054011731607725),(1300,15384967400829514850324),(1301,1040432680804884615),(1302,9076838540037124972679),(1303,5172608715767372912442026948165768),(1304,5172608729972288249454111220695176),(1305,9445872508950126370985),(1306,115465033918152339079282710),(1307,85838345315539249942134796),(1308,7932928714643804045462),(1309,9371635123209427206198),(1310,563017031751532604),(1311,9076816019291618558130),(1312,136901613240372),(1313,1396185707164614694),(1314,175932061483063),(1315,3121473),(1316,572025878327312444),(1317,175929444237329),(1318,116553870204983),(1319,125909249728676),(1320,9076816018191502762162),(1321,1387154318989631508),(1322,83569394049111),(1323,1585336894333091927),(1324,833265998501306502),(1325,3449175),(1326,4686035992510107934751),(1327,175930383663135),(1328,1148555905367113890),(1329,9445881522749001547998),(1330,83568722632727),(1331,824248351939559476),(1332,9298240002969432588484),(1333,76171182140342292813521032),(1334,1139514621721690274),(1335,626453277144609765429198618758),(1336,1724948484660625468),(1337,4685864854622742945823),(1338,1387141674270367780),(1339,1121500773102297238),(1340,828762948898160788),(1341,12618144956902162448454),(1343,139103590695117),(1344,9335160511064274591891),(1345,1396149973036736550),(1346,1139514621251829917),(1347,1121527164602982497),(1348,191585055368480542020667614906882174242462238895341599),(1349,841876607301651917912513618002),(1350,136900472635432),(1351,3514711),(1352,1711436586065731629),(1353,139654687866976),(1354,1711437685778645084),(1355,15385147574503101579341),(1356,1585329197751713809),(1357,3579091739247999860806),(1358,125354527039529),(1359,77075810226505036154028182),(1360,9334881264245931221125),(1361,1396185707164639270),(1362,9335160511064878760114),(1363,12544222866021097578525),(1364,193528073035868),(1365,4686035998008270037021),(1366,21476286526),(1367,9408979012556504359090),(1368,846777897297813668),(1369,1040433780048076967),(1370,125909248548901),(1371,9224480046622017282195),(1372,851279847053607069),(1373,1711436584052219964),(1374,15385147558010427047996),(1375,1121499673590669445),(1376,828761849185280148),(1377,1121499673590669476),(1378,140754199961781),(1379,1139536614974136484),(1380,1531332185201221714),(1381,1720444882952634419),(1382,13909417040410885677094),(1383,138546787115063),(1384,2810165),(1385,1585320401457291293),(1386,6937193211099269804917620864696407),(1387,9224480046622621188243),(1388,945862056898437423727169757278),(1389,117656267702335),(1390,98964569841716),(1391,1396163716931960863),(1392,9445881522749001547966),(1393,12618144956902162473030),(1394,7748194942241286634894017040072748),(1395,1540278906014556182),(1396,1878069772278399068),(1397,1711436586065690677),(1398,1711436584052031539),(1399,1026937270857007145),(1400,9371909852130196578344),(1401,9224480046622218576019),(1402,9150157083689821372469),(1403,572004987136565279),(1404,1396146124611698719),(1405,1720444884831887391),(1406,314470321470415540720478142508),(1407,14020088513050473963612),(1408,1144046262788087982),(1409,175930249486384),(1410,132506520928461),(1411,123151745278007),(1412,2039904),(1413,1153054011731583152),(1414,74356833941526190629347480),(1415,12544348967910376710164),(1416,9445872477612233072813),(1417,17047216301),(1418,1121523316177813670),(1419,117657945956485),(1420,3579060210200169824287),(1421,9076694401758298259591),(1422,1080989266975072308),(1423,1144046262049292409),(1424,9445872508950931742893),(1425,9076838540034976899143),(1426,9334881263145278742681),(1427,544987237797502998),(1428,846777897163235461),(1429,1108012517093662791),(1430,1080989267109290038),(1431,9445872513900143747260),(1432,8855473099851636269140),(1433,1022420481855627428),(1434,1148544913941799047),(1435,42041886258673189162548974283077615713),(1436,8781690634858913120422),(1437,9445818460258180661423),(1438,1148548762367180966),(1439,127008962699430),(1440,131956697145385),(1441,8523224525002509566087),(1442,1080963973643952151),(1443,76775866172376166591283348),(1444,8449437547608159715461),(1445,9076874545743393079471),(1446,77380661434325732129390767),(1447,9076626847213997645974),(1448,572017632124321840),(1449,227056332455986),(1450,8523251547150365401238),(1451,945860545741162898842087833651),(1452,77075810226509984157679766),(1453,1711437685778513980),(1454,633902378470018916152197423266),(1455,1387137825308483604),(1456,1117019159479066665),(1457,1108016365720871110),(1458,8120680496),(1459,69827108929567),(1460,633902378211998707192077582498),(1461,1135033560404377661),(1462,1080989269122555988),(1463,131956831363173),(1464,98966516506685),(1465,1148550411634237606),(1467,6752319063033396625460),(1468,8276168942867201469388755357417534),(1469,6936791021115223023769),(1470,193528878342238),(1471,6789226070776663449735),(1472,846777897163571333),(1473,123314603042287727034376258),(1474,64079746868077093224218708),(1475,175929444237353),(1476,4686035998008270356542),(1477,572010485097603134),(1478,1396163717401862163),(1479,136354743590953),(1480,1531277205727518788),(1481,9445872513899875115196),(1482,1585336894333083733),(1483,9408979020803647135934),(1484,38386973864503724162400276),(1485,77078171589914098054824056),(1486,1441288228253917232),(1487,1153060607593251003),(1488,9408947493957323702462),(1489,29058646076),(1490,1950194986617077808),(1492,14094708658021262041135),(1493,15385147558008279416877),(1494,1144034165945630846),(1495,208924121587772),(1496,208915598762076),(1497,208915598639163),(1498,1720444884831576111),(1499,563016480385048643),(1500,1720444882952527919),(1501,9408979023553701462238),(1502,1139542110049312935),(1503,1711436584051941421),(1504,9445881516150924902576),(1505,1144039660952993913),(1506,26296055177628833498177540),(1507,210015244607582),(1508,210015244501051),(1509,1148550411634647238),(1510,1148550411634622679),(1511,21476384830),(1512,14094897809210108289103),(1513,238052791263291),(1514,108312969494662),(1515,175930249535519),(1516,139652338819167),(1517,9408924972110090526889),(1518,9408695262138332397718),(1519,175925014814737),(1520,210015244632123),(1521,77380661434359820882550991),(1522,572024229194088508),(1523,1148557009375428796),(1524,9408924975959790854352),(1525,1148550411634647206),(1527,175930383663151),(1528,9076883578784056795311),(1529,1148557009375109293),(1530,981902380337037398),(1531,63473212927221098099327446318045315116),(1532,1531274456948449348),(1533,9335169515514481582200),(1535,4685909891718528237599),(1536,16643981408),(1537,1117025213370474616),(1538,9445872508951535780027),(1539,277332120402534599665211949072),(1540,940937193163791765516623454290),(1541,75264044833085625088704680),(1542,9076883578782177681577),(1543,4686035998008270356540),(1544,67706598095883976588689504),(1545,122408425186410819356295234),(1546,1526538427309757491567605407339991221535839984230684835846),(1547,42041886283445289276038036612703256604),(1548,1148557009912430780),(1549,1585335794821480533),(1550,38388006895683750291030036),(1551,1585335794821480477),(1552,103366442524835),(1553,74357461301979076122427542),(1554,9297978721614351212598),(1555,1080983771162443888),(1556,3579091739247865643028),(1557,215421516141055859897210675204),(1558,1932097572764819485),(1559,1720444885033402462),(1560,9445881522748665798861),(1561,631425893781140035533712720034),(1562,64382089111547529435299997),(1563,572017632325533727),(1564,12544276918013390397522),(1565,66526963810396),(1566,66526963794000),(1567,114907086069852),(1568,56494461720635688689786308427396980797),(1569,175925887344657),(1570,1585320400517718047),(1571,1711498158918041660),(1572,3407993),(1573,2793593),(1574,1148554810150936802),(1575,119688268305299409180672066),(1576,846777347407683732),(1577,77380661434355418943291554),(1578,9335178533710866424028),(1579,1540353673946349638),(1580,9445872513900143747292),(1581,1927610466885681214),(1582,9445818459157528420528),(1583,1540298698834763798),(1584,131956697530489),(1585,3579082729299630088214),(1586,14093884491596093440062),(1587,14093884491596093464607),(1588,12617996332616766644255),(1589,37782510954696409709248534),(1590,8449491592453157101716),(1591,1720444884026613847),(1592,990912328840544404),(1593,1085493419445756077),(1594,140754200355000),(1596,1585320400987488287),(1597,129757876101284),(1598,30830486412040401280090116),(1599,544986138151632916),(1600,129757876101316),(1601,127008962543725),(1602,9187519006128649724039),(1603,1139547611433148600),(1604,9445818464107209556049),(1606,1153054011597529264),(1607,1711543788650594349),(1608,572025880273862718),(1609,2576128491667288936085707345477676),(1610,2809977),(1611,2547833),(1612,554009278781251606),(1613,544969643463712790),(1614,9224480049372071608498),(1615,1387141674270367764),(1616,544986138151632964),(1617,175925551824927),(1618,4685909891720541560854),(1619,188022327369783),(1620,1585320401323089951),(1621,12987079838376353505309),(1624,3579082729299630284831),(1625,3375225),(1626,74357461319976430255505543),(1627,544983389372465174),(1629,140203236540623),(1630,828755251310133381),(1631,8449455562006065258644),(1632,9445881521099398504670),(1633,130857387729111),(1634,9445881516150522241214),(1635,1387155418031472669),(1636,8449559153044570308740),(1637,9335178530960543547549),(1638,262473513798478917671705632772),(1639,127008962683044),(1640,129757741752484),(1641,38387564173822132971159614),(1642,828755251175686193),(1643,175926021529617),(1644,226503422304287),(1645,1720444884832075831),(1646,1139543212245663908),(1647,1396185707164639254),(1648,1153058410314768537),(1649,8707894651363075236021),(1651,1720444884026638391),(1652,9335137994716412084412),(1653,15385134050509878386741),(1654,671102870770851908),(1655,9445818463005818888367),(1656,8120664112),(1657,77380144857966262831538351),(1658,127008962543780),(1659,1441221703773904944),(1660,66524144861215),(1661,130857387614374),(1662,1711436585126035509),(1663,1148557009375502556),(1664,1022438075987951764),(1665,1153061708514320560),(1666,129757741613093),(1667,9076626847212990808211),(1668,175926021627933),(1669,8523224525001905701000),(1670,4685981958111276548137),(1671,127008962322565),(1672,1148557009039925461),(1673,8523224525002509721750),(1674,7859141737249454194841),(1675,1139548160517439581),(1676,1441203012210237461),(1677,193520556818509),(1678,11879260222),(1679,12819243129),(1680,98967322140813),(1681,1711436585126027349),(1682,1031424932129874068),(1683,981901280825409620),(1684,15089819494550180372486),(1685,1144046262788145329),(1686,9335083926778918805640),(1687,5192923329041194566386265514852509),(1688,8892371076208741654664),(1689,8523251547150365376678),(1690,1148548762367180998),(1691,1711437685778513973),(1692,1148550411634393254),(1693,8707894651362471149736),(1694,71335072983966311997833381),(1696,76473745654667421699965096),(1697,1040457421293019305),(1698,6789226074625289691271),(1699,15385147560759206117436),(1700,119860593524888),(1701,959366236768223379),(1702,77380587633858430155210914),(1703,1139547611097129129),(1704,6789217068525815013509),(1705,13909236889828251287559),(1706,1139543212245418148),(1707,115465033918153988346667030),(1708,252559716987521837668862312452),(1709,1035953270835585078),(1710,74960115971435126546145333),(1711,1135008822265348150),(1712,20605184100368234344513846969725632540),(1713,4612122919274128515094),(1714,563017030140936221),(1715,68727597416477),(1716,1551071085004603405933122701517484285847876485621966610485),(1717,1148557009911996597),(1718,12818784304),(1719,824258248953766021),(1720,1139536614974136489),(1721,208924121587804),(1722,1540353673946349590),(1723,1387177408666705956),(1724,193528073035870),(1725,14093884498193632993367),(1726,1783483730783207455),(1727,1085498366040055973),(1728,1031445275242807444),(1729,1148554810352263394),(1730,9076653871010986516646),(1731,9445854463212917866550),(1732,6789163015433339715732),(1733,14093884489945752133694),(1735,3579078225700204462100),(1736,1008926177124515936),(1737,1153060609002946765),(1738,127004733988935),(1739,63639366426696328461942222926344003650),(1740,1139532215585317016),(1741,23203892232876892279743852128923277796909769220181),(1742,9445872508951535943856),(1743,69822255277290414245347474),(1744,828759099802173573),(1745,8781690619463803961513),(1746,9076622342514455814294),(1747,1031427681043259561),(1748,1040455773166313607),(1749,13503521126143398363185),(1750,75262642858011976906588310),(1751,8449433044008532385925),(1752,631424986976139917556459077794),(1753,68727597342768),(1755,1071983720276615337),(1756,1108016365720846471),(1757,74356870835014338048475289),(1758,419245490346004150271289601012829079904276),(1759,9445881521099197178046),(1760,1711436585126035507),(1761,12617996332616565317651),(1762,1711437685778645052),(1763,7859159753297432559769),(1764,66497561474192870334038068),(1765,462799306899207946952516221462738133770261),(1766,633902378470199081030495633462),(1767,6247616059698279057990599152410644),(1768,9445881521099398504638),(1769,1531274456680013892),(1770,11363649245956354228265),(1771,8264965587876461969504),(1772,14093884496543895789647),(1773,277331515939669825596911108140),(1774,17613609726801645310645872814238875652),(1775,68727597301805),(1776,1010265462141191375150966882370),(1777,9335137994716412084388),(1778,887275652884635668),(1779,262474118076930293647676858374),(1780,1819524075560099884),(1781,15385147574503235821645),(1782,76167972019532010070442038),(1783,138004548853956),(1784,9371648620261259255829),(1785,66528037290025),(1786,274853518949503037197898629126),(1787,25691666153878105062809606),(1788,6198840164783024291940),(1789,981897982156111924),(1790,42041723994456992720608713744097493142),(1791,1148550411634622662),(1792,981897982156128310),(1793,1135026966690889852),(1794,1035947774888738918),(1795,13909236889828251312135),(1796,1012748896604056054748563283989),(1797,1085493419445690537),(1798,101167217795220),(1799,1085493417432424617),(1800,981897982156013608),(1801,5192928284426210489173364251574420),(1802,77380661434346622783234227),(1803,348491518001453014704814048575342827962504),(1804,1387176309222187044),(1805,435612606965043339685143058709363996901382),(1806,1819512527668027438),(1807,756690507694317608),(1808,114859316620739711664037924),(1809,77078356138432821441503394),(1810,810733705034899477),(1811,1040457421158785193),(1812,680110070025592902),(1813,1085469776657326242),(1814,14315123785353289572356),(1815,633902378470275643323539177662),(1816,9335128965523971645602),(1817,77380587633869975966884002),(1818,633902378470253114877558464674),(1819,76470756885714495001133084),(1820,815235105438089244),(1821,1720444885033271343),(1822,8523224525001905586323),(1823,77380661434357071431966889),(1824,8523224525002711048342),(1825,8523287575947384266902),(1826,59848580340443732211957862),(1827,8523251547150365376681),(1828,619027450555899340452879679642),(1829,5152348603289343715875113227534486),(1830,37728468029302870783802761932102687196440160436230),(1831,569508035411300763278066368540),(1832,42040709774929214065692443350488227976),(1833,122106193817088750129070124),(1834,63478060952964682481458105457817665596),(1835,5030495670602910978730556186599477),(1836,6789226070776596316262),(1837,348491185633619224809526212434719285780642),(1838,9445872508951536042180),(1839,1067455377946484898),(1841,1116958684795887703),(1842,76775645023117014453264534),(1843,42374172858843148554837362301851435128),(1844,472948712273240629038416101524),(1845,887310293474287780),(1846,9076883578784056729766),(1847,74958013042610723657261111),(1848,8892159402078049992839),(1849,74957828471584446353129527),(1850,5192923331761720157141988404863061),(1851,1116958684124471319),(1852,9335178533710396661980),(1854,76473007528172902856016025),(1855,42540468506038861280244346565665431672),(1856,68914343085157418468565074),(1857,55617266207344130883035289),(1858,569520123673129509918369030164),(1859,465557787601701690339386409654765251346436),(1860,5608247098154932650006),(1861,9076883578781238157481),(1862,56826302738953897734586516),(1863,55617266207346879662104724),(1864,42208120932364766280185416452049789060),(1865,55012803184930330922893340),(1866,6641399871522575147060),(1867,14093884496541143916583),(1868,9372062948128576938039),(1869,9150404785519161172053),(1870,175929444253743),(1871,76473450452694305189732505),(1872,9445881516150521979049),(1873,132506520756388),(1874,9445881521099398504543),(1877,1540340480276619346),(1879,16107970672),(1880,129757741392005),(1881,71946493676245762537683182017566621702),(1882,74960115971435126881706066),(1883,77682892790150197620842646),(1884,609126650177158998776142250116),(1885,4685909891720541544477),(1887,5608247098154932650039),(1888,6715299443306125779026),(1889,3468379745757912539167),(1891,76771438561932525716299826),(1892,8523224525001905471525),(1893,8523413676736950698153),(1894,16711975012),(1895,136901412257846),(1896,57730893796494112394485780),(1897,571997513617522550261875646484),(1898,42540427923886377437964624076519784605),(1899,5608247095406019141685),(1900,16711598134),(1901,16711991398),(1902,9335065932723052265526),(1903,1035883995898568791),(1904,77380587633858429014261917),(1905,1139536614974054512),(1906,11437553339481138307113),(1909,1387212592636002324),(1910,132506654990502),(1911,16711483432),(1912,1153054011261837488),(1913,9445818463007362646223),(1916,125909249466501),(1917,345768095727893113361993332880254673387640),(1918,9445872508947777527889),(1919,1139543208151507065),(1920,1080956280015626268),(1921,1144046255204147241),(1922,1144046258022760569),(1923,1080989269927862368),(1924,77077544414110445611589794),(1925,125354527105065),(1926,810740300024422452),(1927,1026919682362253364),(1928,131952670867577),(1929,1080962877890699316),(1930,1080990365681393766),(1931,103372529090547124091396151),(1933,69822476674255792762953875),(1934,9445872508951536083120),(1935,139099160649769),(1936,995413179621859474),(1937,36573732677505322381123604),(1938,126037158072189611890327607),(1939,1080990369707925604),(1940,6247616059698279057977398100664340),(1941,6789226074625692475528),(1942,5132046373951342373413160987369608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751466,get4 s2751466 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751466 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ac51489291b79 0xc3436986d51272 0x18324a6c3d91b1e 0x12ac237866f1232) (w 0x13341ac8cbb0ee6 0xf642e7851311f2 0x17cc02c891b10be 0x196c40088eb0c8a)) (q (w 0x196e005887b1246 0x16432d8b611235 0x246a32dc00b10be 0x22746ae49198a26) (w 0x23e42668cbb17f6 0x248c42f80591232 0x2c43d80a10fba 0x2466098823c913b))) (q (q (w 0x16448d889d16c1 0x25b4005865b10be 0x334c5958b508cb7 0x175c40082ef092e) (w 0x23e42668715112a 0x195448d82050a26 0x253238ac6210976 0x3434171826308ba)) (q (w 0x125c38a89050a26 0x246c10288b1121e 0x21ec42f865b12da 0x1c42131c00b00b2) (w 0x163401d840f174a 0x81448783d904b2 0xe1a01dc23b092e 0xec44a82e902b2)))) (q (q (q (w 0x125c48783d9046e 0x196c42f826315ea 0x2c43d80591236 0x113c1f6403b92da) (w 0x19a415680598122 0x267c11f4159845e 0x105a131c21f05d2 0x8a449842ad8962)) (q (w 0xe1e1148dae85c7 0x2dfa20bc2791c81 0x19145f1444f84fe 0x196e13f8d448b1b) (w 0x3b8a1e1c0690785 0x193c78e4715825a 0x24c62eb8bf0913b 0x36c241fc311107d))) (q (q (w 0x1754611494d8ba6 0x19ee3d2867a92ef 0x2c324c5c31318f9 0x190c71a49bd8256) (w 0x27ce1408eb693a3 0x3a3a4fac2851cf9 0x18c01c4a299c1a 0x29f61428e9e8073)) (q (w 0x3a3257ac6491d41 0x190c07d4b0d9842 0xc4618886e081f7 0x3852370c3130dd1) (w 0x9e441746e98452 0x2dd613c8e12905f 0xcda29ac51f0a69 0xf7c6c743378626))))) (q (q (q (q (w 0x2b662df8ad896ff 0x39a2124c2491ca1 0x173c4214ba59c1a 0x185632786149087) (w 0x2cda5bcc31316f1 0x2f1c5724b37850e 0x2e9e6538e8695cb 0x154a5f1c2d51395)) (q (w 0x191442144dd89ba 0x210e5e38b788aa7 0xe3a5bcc5cb190d 0x302c3a381a305fe) (w 0x2f8c55081ad1866 0xbfe13e82d51842 0x283c3a38b1b1909 0x172c5508be305fe))) (q (q (w 0x88a17fc22904fa 0x2341c54b1b9866 0x10ec5a580c50362 0x5245078a93150e) (w 0x2ac46108b1b099a 0x172c1f782511702 0xbfe17f822904fa 0x48a1c5ca0f1089)) (q (w 0xbfc58d8a6d1696 0x9f41c582290b96 0xf6476042ff8016 0x17cc4ee84530f5a) (w 0x3afa1c5c2890c82 0xf643d1879708c2 0x31d4144838b0f5a 0xbfc11184350c82)))) (q (q (q (w 0x3944de42898016 0xbfe12c8a67144a 0x2d74503854d1831 0x2d3402982ff1866) (w 0x173413e82350c82 0x2c20582230452 0x21dc3cc42898512 0x1c1c37f86c91272)) (q (w 0x11844ee879685ff 0xbfc1fc438b88a6 0x17cc320838b07b2 0xa2411187a312da) (w 0xe3a144c43b0016 0x280c6058e391626 0x18844c7879705aa 0xda217fc43b04fa))) (q (q (w 0x2afc2fb8669011a 0x4a45378bbd0362 0x2c042bd8c85162a 0x133454389451696) (w 0x8a42e6862105fe 0xa244b6827d16f2 0x14343db42ff8016 0x10ec2e6827d190e)) (q (w 0xbfe00582ff1db6 0x10ec3d68a651949 0xa2417f8ed9086a 0x26f657b87f685ff) (w 0x38dc21c898f10a5 0x299457b87e694cb 0x2c11a82ff0f3e 0x2bdc3cc42898512)))))) (q (q (q (q (q (w 0xa2c14087a285ff 0x361c32087bc94cb 0x299e144843b14ca 0x299c3d08ed70f59) (w 0xa2e21a82890516 0x87c21a8ec711dd 0x299c1458a0f10fe 0xf042b985a28517)) (q (w 0x9040348ec894cf 0x1e0c54c8b570f0e 0x24e454786710e3a 0x399406389330e22) (w 0x1edc24b862102d2 0x162c4cc8c788f0f 0x1e646338c370f06 0x1edc3c387b10ab6))) (q (q (w 0x29942e6843b1a9e 0xa244b6815b1db2 0x2a440b47878516 0x125c12c88810bde) (w 0x1ec2054cca501a6 0x30545418a7b09da 0x2a404386c30e16 0xba40bc83d90f66)) (q (w 0x87c34082591102 0x329406680d3092e 0xa2c3c3896d0876 0x38a054c15b0512) (w 0x39945508be3074e 0xb742c3893282b7 0x5a4732826f018e 0x139a145c4970452)))) (q (q (q (w 0x514309858786aa 0x1e5a2f7cda71a5a 0x14144c787b102b6 0x243db85ef0f5e) (w 0xfbc30087a3023e 0x10ec1438a130816 0x2a44b68a130446 0x284c111411f8512)) (q (w 0x305a0adc2890152 0xa1c1f7843b131e 0x18c6cd45ef859e 0x1c544fa861380ba) (w 0xa1c50985ef1a5a 0xe9c3b345ef8976 0x1e5c16a8be3125a 0x1ebc282898f0f62))) (q (q (w 0x284c21d857d07de 0x1ac30943a7850e 0x284c2f783a71a5a 0x56c4b684bb050e) (w 0xa24054811f04b2 0x163476e8cfe8153 0x56e0638932823f 0x316a144ca730f31)) (q (w 0x2b8c33a8a8f05da 0xcd439b8559092e 0x205428d84fb1246 0x243c27481690e26) (w 0x1ee21d3c57d02f2 0x16ec30e451b8152 0xe9c279806e8bdf 0xe9e2eb81691c86))))) (q (q (q (q (w 0xfec53d8325066d 0x1dfc3c0898d14b6 0xe9c4828afd0c56 0x22c41bb80c70196) (w 0xae45bf82ef121e 0x30a422e803d0562 0xdde49184a907b2 0x241473280c70e31)) (q (w 0x23ac1bb891b0a0a 0x2254400890f10f6 0xec28d89ed0152 0x35a21bbc51b086e) (w 0x114c54486550b2e 0x2e6415782b10572 0x243c475803d1716 0x27b444a82ef0952))) (q (q (w 0xddc47c803b0a36 0x21ec400892314e6 0x10dc28d43778152 0x3b21bbc377074f) (w 0x12fa279c83d01f6 0x31c38f8a9f1dfa 0x11845538709131a 0x20f41ec84f30fba)) (q (w 0x2004475849910f6 0x146c4f680a9112a 0x12fe1bb86430076 0x1f7428e8119145d) (w 0x155c0b4806b0166 0x246c282890509ea 0xf6444a89ed097e 0xddc01d851b10f6)))) (q (q (q (w 0x2a440088eb0932 0x3b0c25f44f589a2 0x21ec40088eb0932 0x2cc10844bf8152) (w 0x12fc48d821180d6 0x22544f684f511f2 0x146c47584991d86 0x2a401d880110f6)) (q (w 0xdde28d843706ee 0x114c1908def0c39 0x24344c787dc897f 0x146c054892306ee) (w 0xe9c054889511d6 0x6c42dd8944874f 0x7a45368c05165e 0x156c4c544f58b36))) (q (q (w 0x1d142b3451d8aba 0xe9c0548e988aaf 0x2c3473888b2874f 0x156e16a892d1396) (w 0xb5449689cb1df5 0x3b47118c528b2f 0x3b65f98643107a 0x190c2f98e750e11)) (q (w 0xe9c076889501a2 0x14a2309c0a906ee 0x184c60040ed81da 0x184e054891b1002) (w 0x3002340c4370f71 0x2a430988010932 0x1c2e5c989a28c27 0x18742678f21155d))))))) (q (q (q (q (q (q (w 0x22cc0a481cb02e2 0x29b46a880ab049e 0x36945ac89d9174a 0x1ee413d890d122a) (w 0x102c44a82290ba6 0xddc054883d07de 0x39dc06383a70be6 0x24343dc47458152)) (q (w 0xf6461484610fba 0x200424c889506ee 0x6b472f47878152 0x2d345ae824f1346) (w 0x20f4268851b04f6 0x19141bb82290152 0x5245ac41ad874e 0xe1c5ae87a7049e))) (q (q (w 0x6b447c851b04f6 0xddc11480a9107a 0x1e1c47583a70c8a 0x2e720d6c0a9112a) (w 0xf6420787110db6 0x398c30982050152 0x6b43a280a910be 0x2ac20d6c0a91802)) (q (w 0xbec5038a6d027a 0x1414482816904de 0x8a42e98279105e 0x14a43a2c83d0c02) (w 0x14a60548377074e 0x2dec400821d1631 0x1c2423087dd05aa 0xe9c3a288950f72)))) (q (q (q (w 0x6b429480a906ee 0x2a60548e630c26 0x2a605489690a35 0x4f42e1822b1e11) (w 0x6b616a8b2516f6 0x5ca1bbce310b35 0xe9e7768ef103ca 0x18aa27ac4f51139)) (q (w 0x11844bf451b9656 0xf643de8797092e 0x31c3d680951406 0x2542e6827d168e) (w 0x4a005c00b0152 0x1ef21d3c00d074e 0x10ec00587a305fe 0xbbc17883028017))) (q (q (w 0x254c020867b0cca 0x1c7435d897f0db6 0x32ac23082af0e4e 0x1f74128809f0132) (w 0x96413d890d0452 0x243c054809507b2 0xec74d84971162 0x217c47589230f72)) (q (w 0x32a43f5400b8016 0x1e8c1c58ebe8a53 0x17cc1ec8d6b0c27 0x338400586410076) (w 0x2c32085c90076 0x56441381b08f0f 0x1ee240bca07099a 0x31c631482f8f0e))))) (q (q (q (q (w 0x1f74560846116b2 0x9ec48682291002 0xec054809507b2 0xe9c07a492d907a) (w 0x2c6410e825502a2 0x2fcc4f789c91002 0x23e405480950c86 0xec16a885f112a)) (q (w 0x25244d5830a81eb 0x2c6424c82e701a2 0x246c10283a79002 0x20bc496889501ea) (w 0x3d63c3885f0016 0x3d43ee84611ce5 0x2c1ec892d112a 0x2faa07ac82f0f0e))) (q (q (w 0x18ea496c6f103d6 0x79c60189ab888e 0x27b62b8859d0b36 0x167424581e71355) (w 0x1f8c62c853f1c66 0x17cc5978a6d0ae2 0x27b4536459d8c86 0x190c29f8b2f18b2)) (q (w 0x399a4d5c83d0be6 0x9ec11483871582 0xe9c44a49ed907a 0x2a404a882f13da) (w 0x3d44d5891b040a 0x1e1c005803b10be 0x172467087ac81eb 0xec07a88eb0c82)))) (q (q (q (w 0x15d4626400b8016 0x10d4005403b899a 0xe9e05087c881eb 0x1f523c3cdf110fd) (w 0x25a2417c8730142 0x3d43dc800b0976 0xfc19c84f08017 0x16145a840f58cf6)) (q (w 0x1ef439082ef0b16 0x29946a78a0f0f6e 0x26c0518ec30f46 0x2c3d287b30f42) (w 0x2a43d687990932 0x1e8a278c43b086a 0x1a43c945859a9e 0x65454c8c650516))) (q (q (w 0xb740f3871d0f06 0x103c1378939151e 0x1eb40638161092e 0x31441148b4714da) (w 0xa1c70683d90b9a 0x13c450980a9012a 0x16143db87a30016 0x2c2788a130f7a)) (q (w 0x13ac6cb862a8517 0x3b6c6a486bb087e 0x125c17487b30716 0x1eb43de8ecd14ce) (w 0xb3453681451c56 0x16e42ef8e3304a6 0x192c6438b790b66 0x2541438e0d07b2)))))) (q (q (q (q (q (w 0x2c2788a130152 0xe2e14582591102 0x2c2788a130f79 0x34c28e862a8b0b) (w 0x1c744bf86bb12a6 0x1e5c04f8cab08c2 0xba41ec808117c6 0x3a443b34081892e)) (q (w 0x2cdc0a18081028a 0xa1c70683ef0f62 0x13c450980a9012a 0x16143db87ad0016) (w 0xc62040c28b0716 0x229c696832d00ba 0x14143d7428b98da 0xe2c3db80810516))) (q (q (w 0x2a404a82871c1a 0x10d421d800b09e2 0x23ac72b800a8103 0xe2e040887b0f72) (w 0x1f7447584f31ab9 0x13c604080a90142 0x243c04a80c700e5 0x23ac49184970f72)) (q (w 0x13c4491871700e7 0x23ac487800b1162 0xe2c04080a910f6 0x464518890489e3) (w 0x2cc47c8d890a0a 0x1f7447580950422 0x2a43dc806b0142 0x3574040891b0016)))) (q (q (q (w 0x2ce040887b11d6 0x13c405980730e31 0x2c054887b0716 0x1ce04088eb121e) (w 0xfbc20589830879 0x1cc040800b02f2 0x8461f7843c8167 0x22541088e7f00e1)) (q (w 0x102c076864316ea 0x2cc145857d11d6 0x1cc040883d121e 0x1c605480950016) (w 0x3caa076c0810f71 0x31441668a6d1c56 0x199c19188428423 0x26344a980d307ea))) (q (q (w 0x1c7c38e86bb12fe 0x27c04c8cab08c2 0x2254174855b0fba 0x125c076806b0422) (w 0xa2c47c80711246 0x2a404a83d90166 0x23ac005883d1162 0x1ab2038c0730102)) (q (w 0x1ee2059c20103f6 0x20400581791306 0x15dc4a0825081db 0x28a416a859702ca) (w 0x22521c5c83d0516 0x254c20b851d19ce 0x25fc38e80c70082 0x248c24b8cab0d76))))) (q (q (q (q (w 0x2c32278c46107b2 0x1d1475a44f394da 0x27c04c846109e2 0x1414482838b0fba) (w 0x246c076828b11f2 0xf641f7807300e2 0x2c41e80a9012a 0x25b2005c08111d6)) (q (w 0x3c22005c00b0976 0x14543fb40718352 0x141c42b40738fce 0xfe2040c82b10aa) (w 0x26341ec8a1f097e 0x26600585dd0eb2 0x27e429850f11c5 0x1e7c054c50f0f61))) (q (q (w 0x1f1428a87d281db 0x1d7c4cc87fd1956 0x3c2c3cf438b8bba 0x13c6205843c897f) (w 0x14761f7800b0bb6 0x156e285850f10b9 0x37e44138a6d102d 0x25142688f050be6)) (q (w 0x31842ad8f15099a 0x165e28b88e88b0b 0x281c37845df90a6 0x12fc005466797e6) (w 0x218c28789088cf7 0x14fc1e784f48e2f 0xa4c77f864f0cf6 0x13d628e800b0bb6)))) (q (q (q (w 0x14763ff85170fcd 0x3c4238ccf1f1011 0x186227ac00b09ea 0x15a450385470dce) (w 0x18662f986430de2 0x29ec3af899911cd 0x17743ab8939092e 0x115437046e787b2)) (q (w 0x103c02086ed08ba 0x29ec37386ed87b2 0x1d644c683d9092e 0x1d7c4cc87571272) (w 0x10dc3fe47218bba 0x13a43d288f30e42 0x1d160058f0f0102 0x1c84421c43710a5))) (q (q (w 0x2f0c3a2851510b2 0x1c6413d8f0f0c32 0x20427484f50f4a 0x325463447458016) (w 0x3304246888b114f 0x2c04085f30c86 0x145445389e291cf 0x3304039848d11ce)) (q (w 0x20427a85f30c86 0x176c3a2828f046a 0x76431548a78016 0x24e424b8a7b159a) (w 0x222a0ecc75712a6 0x2bdc03948e7937a 0x2f0c473851513c6 0x1d141478235114e)))))))) (q (q (q (q (q (q (q (w 0x1d1627a800b0bb6 0x2eb40868787143d 0x137c19080e914fe 0x13340058d3b038e) (w 0x2b92453c53f18f6 0x125c53d8299073e 0xa6630e85e307b2 0x13340748a7f1b21)) (q (w 0x1f4450a811091cf 0x2bec14c886f0142 0x114c327861d0bc6 0x24e44a983f51516) (w 0x1d643ab8095131a 0x72445385dd143e 0x186469d81b3038e 0x1c641ec827b0bae))) (q (q (w 0x31ec274857d09ea 0x14fc26684df0642 0x2eb2088c00b0e8a 0x260e2d985f501d2) (w 0x14fc30e84531941 0x29641a5859e9357 0x15b473684f902de 0x26ac2d985f70362)) (q (w 0x4441478945048e 0x133463d84df0642 0x2c38c85db07b2 0x31fa088c7450a7e) (w 0x114c00583d9105e 0x28463f416f99fe 0x5bc28789e313ca 0x33fc597845301f6)))) (q (q (q (w 0x1c641ec85f30c86 0x96400581110e8a 0x27a0b7c4f504f6 0x21cc47f8721086e) (w 0xeea417c00b0f4a 0x189417785ab1bee 0x1042758c6f0c56 0x125c53d86e71266)) (q (w 0x254c49c875907b2 0x210c1ddc5dd0eae 0x20bc287885913c6 0x96413d816f0e2e) (w 0x1d1426884f50f4a 0x166a0b7c00b0222 0x2cbc1e78a6d0ae2 0x14fc2f986430b3a))) (q (q (w 0x26ac6fa8098905f 0x33416a862b0bc6 0x22343ea82e91352 0x1d7c4cc8cab0a7e) (w 0x103c53d804112a6 0x17743ab8939092e 0x278a421c00b07b2 0x210c28784eb19ce)) (q (w 0x1e941ec849714f6 0x1d5c4a98939046a 0x2a2a4dec00b0bba 0x193c1e7889d06ee) (w 0x1d644c689bd013e 0xa3c41787170bba 0x1d1429f811102de 0x1c642ed83d907de))))) (q (q (q (q (w 0x20da088c4f50016 0x153456384df021a 0x17cc2668a85102e 0x28742ee416f904e) (w 0x11bc6e6428f87b2 0xdde3228c270956 0x12ac237860d0cdd 0x19141bb85171c22)) (q (w 0x5bc780828f0bbe 0x1c641f7840b1976 0x96463084cd14fe 0x3c4c2ad8f150bae) (w 0x2f1c390416f8016 0x17743ab8953092e 0x287c55a824286ef 0x1d8433880a10576))) (q (q (w 0x10dc2ef460d8bba 0x3c4c0b78f0506ee 0x156c27a87a504f6 0x34d227ac00b0222) (w 0x242a2efc48d1d56 0x224a3a2c8590a2e 0x26f642488178a2e 0x1b2427f815515bd)) (q (w 0x177465b8761066a 0x280e28e89e581a2 0x3c542668f050b9e 0x283e4de8c610ab6) (w 0x284e005811109ea 0x284c50acaf70a39 0x2c08884f5137a 0x13d65be8d4c8223)))) (q (q (q (w 0x103419a8d3903d6 0x1d5c3af89391332 0x1bc438c83d90bba 0x17cc3218cc1091a) (w 0x3842509c00b0102 0x163425589e70a2a 0x173c6c98a130ffa 0x17cc32185691982)) (q (w 0x222a509c00b0102 0x76250ec8490a2a 0x243421e4a2f85d2 0x28bc3908a1d1e1e) (w 0x125c53d8bc70626 0xfbc20587fd0716 0x20427485db07b2 0x17743ab89531272))) (q (q (w 0x10dc33d438b8016 0x2c5098bc30716 0x85c45c88a68717 0x10f61c584cd0a7e) (w 0x2514536806d1355 0x175c29f84df0642 0x10f233dc4cd1262 0x26aa21ec8a70c86)) (q (w 0x34ec21e81c70b66 0x137c1908c7b07b2 0x2c1c5853f099a 0x31642d98e6c887b) (w 0xfd4536845301d6 0x133426f83211516 0x167447740eb8a7e 0x29fc4c1459d8e32)))))) (q (q (q (q (q (w 0x190c3f082d51356 0x26341fa80eb08c2 0x10f42ce85dd0eb2 0xfbc26684df0642) (w 0x14fc005871907b2 0xdd441f40eb8716 0x103425e80830082 0xc844e3848d081e)) (q (w 0x26641fc83f5004a 0x1d7c229898d1272 0x177467f87590eae 0xf64075809f0e2e) (w 0x3ae1c584d10016 0xa642d985f511cd 0x15f40d981c71356 0x13a43ab89531272))) (q (q (w 0xc841fa845318f6 0xe2c29f84cd09be 0x17743ac898d07b2 0x19fa14cc00b01d6) (w 0x1043e486e105aa 0x2e4422e8bc7081e 0x125c53d8a2f035e 0x13a43ab89531272)) (q (w 0x26341ec83f508a6 0x220400585dd0eb2 0x4344da88e6835f 0xba468c87d105aa) (w 0x1b6c08881af1112 0x1d644c683f50ec2 0xc8450f80950bba 0x34ec33d80eb09be)))) (q (q (q (w 0xe2c29f84cd0532 0x6be1ec800b0e32 0xe7c27586ed10e5 0x170c13842998626) (w 0x71c4d543758b6a 0x137c2708d3b0642 0x254c29f8ad906ea 0x21222cec5dd0eae)) (q (w 0x1674174888d0a1e 0x44414c862b05ba 0x26643ac898d0716 0x254c5e38a7b0ebe) (w 0x27c24b840f018e 0x17743ab8939035e 0x167600583d901d6 0x2d1c04a824d0131))) (q (q (w 0x4446aa84df0b6a 0x31c310838b0a7e 0x6bc04f8497081e 0x3ac2ee87571272) (w 0x16ce2ce800b07b2 0xb54727850f0f89 0xc8450f89ab012a 0x4443008ad90b66)) (q (w 0x266465589530716 0x125c20780c70ebe 0x1d5c49c81af013e 0x2c1ec80eb0bba) (w 0x339c42445b38b3a 0x16cc421850f09d6 0x125c53d83130b3a 0x24e44a981af013e))))) (q (q (q (q (w 0xf6407585dd0eae 0x3842075c38b0016 0x11ec2b78e050a1e 0xf3c67f859b08de) (w 0x6be327853f0e2e 0x166c62a846f0c1d 0xca41e7882f1306 0x6bc266843d09be)) (q (w 0x14fc005871907de 0x6be075864f0716 0x10f62668d3d18f5 0xb7417780530fd5) (w 0xc1467b85b50b86 0x166c0fa821703d2 0x14fc21e83cf113a 0x17743b086db0c9e))) (q (q (w 0x33bc44e4217855e 0x2a2c10b8a6d079e 0x6bc2ee8759131a 0xe2c29f80eb0c9e) (w 0x444005871907b2 0x31842668a0281d7 0x3ac2ad8f150b9e 0x3ac0b789bd0016)) (q (w 0x1e941bb416f8016 0xcd4714876c835f 0x5b409184ff03e2 0x103210bc4cd0bae) (w 0xe2e17784a90a36 0x146e1ec85d70a3a 0x17743ab89531272 0x3c54266816f1e0a)))) (q (q (q (w 0x2c0758c610ab6 0x26f4539851c8b3b 0x3c4c0b78f050b3a 0x283a0b7c00b01d6) (w 0x102c1f7816f0b0a 0x146a0b7c00b01d6 0x31842ad8f15099a 0x1d5c4a9893901d6)) (q (w 0x146e005816f0bba 0x5bc28d8a151379 0x1bb2075c00b01d6 0x2f6463c840d072a) (w 0x245c45b887f100a 0x1d644c683d90816 0x1d7c4cc87571272 0x1bc471f8a0682df))) (q (q (w 0x5bc477451b8c86 0x38ac1d18f088a3b 0x15a42ef8cc08747 0xf6428e85f30c86) (w 0x17743ab893909d2 0xe4c4c545858016 0xfd425a8083004a 0x3534229844707f2)) (q (w 0x103419a8041181a 0x1bc4660848d081e 0x16ec096851d0c86 0xf6420585850b6a) (w 0x1d644c684e901d6 0x2c2ee87571272 0x147621b87bc8727 0x11ec0898a831c01))))))) (q (q (q (q (q (q (w 0x55409481691a9a 0x103419a8d39181a 0x163416e848d0956 0x17cc3788cc10b9e) (w 0x24e41c9864f0a3a 0x17743b087570d92 0x1616075800b07b2 0x146e28d812d0e25)) (q (w 0x167647e85071211 0x16ce438850710e5 0x1a2468d83950dc1 0x126463c8493081a) (w 0x141c47f88e30ff2 0x9fc54f439587b2 0x177c43b888a8bbf 0xec40638a330f5e))) (q (q (w 0x1fdc24c8c79081e 0x26641ca882911c2 0x1d5c3af86c91272 0x3ac1ec85dd0ec2) (w 0x2c2c2859d0c86 0x19fe4d788e28cf7 0x141c344c4370f61 0x177c3d846ed8016)) (q (w 0x2da4246840f018e 0x20b41e78a33140e 0x3ac00583d90a0e 0x1eba38bc5d30c86) (w 0x123420780c70bbe 0xf3c5198a0716d2 0xf642e987171052 0x2c2ce864301d6)))) (q (q (q (w 0x1fdc253888a8e2f 0x1b2449c87170dda 0x16cc2ee87610eae 0x161633d800b0b0a) (w 0x156413b82dd0c55 0x31c27f84b90b86 0x254c53d840f066a 0x19ee24b85d71272)) (q (w 0x201c26c47179966 0xd842d3832307ea 0x18ac6c586270476 0x2ea40ef8cf718de) (w 0x2e340518d291ab2 0xba45518f231c0e 0xf640d788e51112 0x1b2436d888109d2))) (q (q (w 0x1d64398898d0ec2 0x8ee2ee875712a6 0xc8e4328a2f10dd 0x8ec4708a2f1115) (w 0x8ee1ec85dd0646 0x170c13f80c71a25 0x12a41c587ad081e 0x1d5c3fa893912a6)) (q (w 0x13a41ec85dd035e 0xa9469944d98bae 0x2a14715810f045e 0x7040a98033005e) (w 0x114c6858d31032a 0x130403589e30f8e 0x19ec38e87a115a6 0xf64406886f092e))))) (q (q (q (q (w 0x5e411d816904b2 0x136400580eb0b0a 0x161407581790476 0xcd476a423b8016) (w 0x12a43cb840d08fe 0xf643cc879d116a 0x1d5c49c864f01d6 0x175c21b800b0bba)) (q (w 0x136621b87a0854b 0xa9611d8585054a 0x10dc144c2890f45 0x8ec2c282a5069e) (w 0x29ec2768aa28477 0x23c447988e10776 0x1d8436487a507b2 0xe542ee87571272))) (q (q (w 0x1d7c4cc87571272 0x161411d85b30bba 0x1bb40f142a58016 0x22220f1c23b054a) (w 0x14640d787391c12 0x8ee3d285dd09d2 0x2262152c3230bb9 0xfd42298cff1e2e)) (q (w 0x1d643ab898d1272 0xd3e00583d90bba 0x5a433d838b0fe9 0x8ec4a989390bae) (w 0xf642ee8a1f0eae 0x1df44ff423b82f2 0x8ec3d082a504fe 0x1c5426883d90726)))) (q (q (q (w 0x3ac63d81470afa 0x14fc26684df0642 0x34ba11dc00b03c6 0x15f438a853f08fe) (w 0xf3c77942a58c9e 0x20d4237847b106e 0x137c11d864f054a 0x14fc07584cd18f6)) (q (w 0x3824418423b83c6 0x245c48488991252 0x287c1fa845319fe 0x220411d81e307b2) (w 0x1d5c49c8759131a 0x1652152c00b0bba 0x24d411e809b0146 0x226410f89d71c0e))) (q (q (w 0x22041ec89171212 0xe4e3b086710d92 0x268c1578a7501f1 0x16d41c9864319fe) (w 0xc846aa84df025e 0x17743b08671054a 0x8ec0f1853f051e 0x27c41fa40f98016)) (q (w 0x137c0978321047a 0x1872152c53f19ba 0x1ac0d384531e5a 0x24cc13f80c70982) (w 0x102c5ec87e10f7a 0x15f40f187150a7e 0x32a43df41a781d6 0x33fc4d180fb08a6)))))) (q (q (q (q (q (w 0x24e44cc81a70c86 0xa3c2ee87570ebe 0x15f40f187150a7e 0x1ac22841a78016) (w 0x1eb4503827f051f 0x4bc24584470cde 0x1f44050895f06b2 0x33fc4d185d301f6)) (q (w 0x69c47785f30c86 0x1c5429f83d907de 0x69e075857d03c6 0x16d417e829d0cdd) (w 0x114c15782a5091a 0x33fc4d1821f1d86 0x23bc44487f50c86 0x14fc1ec81a701f2))) (q (q (w 0x2aa42d240f983c6 0x33c43af81f51332 0x268c22982af0bba 0x21fc6e4886f0c86) (w 0x1344005860101f2 0x3e62be81e30a7e 0x37dc1fc80d507f5 0xa6431540d58082)) (q (w 0x2f1c20780d505de 0xf6424b8a7b0dce 0x24e43ac898d09a2 0x1d7c4cc875712a6) (w 0x355206ac00b0bba 0xabc1908243025e 0x14fc1ec809907f6 0x1d644c687610ce2)))) (q (q (q (w 0x103204cc00b0bba 0x12a431581a789d6 0x35447187f505de 0x254c49c83d904b2) (w 0xa6600585dd0eae 0x18ac27681df1ab1 0x42c02082e91546 0xf6424b8a7b01aa)) (q (w 0x1b243d280eb02f2 0x1d5c4a989390ec2 0x3aca06ac00b0bba 0x87c703815d0b2a) (w 0x239444482e91546 0x28c14c80d511c6 0x1d8436480990136 0x5e41ec85dd0f4a))) (q (q (w 0x8ec0f184d101d6 0x18aa06ac00b01f2 0x254c53d84eb15ba 0xf642ee87571272) (w 0x21cc07c886f092e 0x35606a800b0476 0xc7c66e40f98a3a 0x4bc00980170036)) (q (w 0x257c237847b0b1a 0x3e42f98cff0ba6 0x193c0f1853f07b2 0x10dc03a410b81aa) (w 0x14fc085851d1346 0x1d606a864f03c6 0x19c42da8c9f023d 0xfe4097870719ba))))) (q (q (q (q (w 0x33fc22985f312be 0x193c29f89a3055e 0x2844dc8e248217 0x3e467f847f0216) (w 0x12ec0f183d900ea 0x3645ea407581aa 0x378c6fe8e5d101e 0x1354106889c81f3)) (q (w 0x15f438a879708fe 0x46c07c410b8c9e 0x193c2be871508fe 0x12ec08589b904fe) (w 0x381c70d40f9812a 0x19c436d82e9043e 0x1e8a085c5dd0ec2 0x3e4085811b886e))) (q (q (w 0x26c4c68a8b055e 0x1e9404c87590142 0x2c1ec80750bba 0x78c26880eb02f2) (w 0x35426c80d50c9e 0x9646b78a3a80eb 0x105c28d87bd0133 0xeb42268e0481ab)) (q (w 0x20b436689d118a6 0x279a07ccbf30c86 0x274462983ad089a 0x3e428388290d9a) (w 0x1674557864317e6 0x35611480d5099e 0x47e69880b51451 0x1184142806b0fc2)))) (q (q (q (w 0x1d644c683f90f7a 0x78e1ec88ef0bba 0x103422983351cb5 0x1d5c4c6893907f2) (w 0x177407583d90eb2 0x12342e786f10016 0x8ee2f986431982 0xa66094812d09f5)) (q (w 0x78c2b485cf0476 0x78e00580eb00ea 0x8ee0358d3109e5 0x21143de82a5850a) (w 0x78c04a80eb00ea 0xf6430987ac85fb 0x1d407582a500ea 0xa642f98643012a))) (q (q (w 0x78c17e85690b9e 0x2c075807501aa 0x11844ee87be83c7 0xa6632185f308a6) (w 0xbf63d785070f61 0x8342b88aa90b45 0xbf41428e0d09e6 0x21dc14c83f9012a)) (q (w 0x1b244c689391332 0x1d843ac87570ebe 0x190c33f8d5b0bba 0xf6406a81e30b3a) (w 0x35603a80eb0016 0x5a400583d90e2d 0x35bc6eb41e381d6 0x105c06a81e30f5a))))))))) (q (q (q (q (q (q (q (q (w 0x13c20f1c07501d6 0x47a14cc5db07de 0x177451787c900d6 0xa64142898f07b2) (w 0x277c2cc8356823f 0x2ac3b48a2b0686 0x34c453684f30172 0x114c3d6828500d6)) (q (w 0x1d64190898d07f2 0x47c41285dd143e 0x35403a80eb07b2 0x1e8a08fc1e30016) (w 0xa661ec85dd145e 0xa1411dce0d0475 0x2c03a80eb0532 0xa943d64299812a))) (q (q (w 0x47c04a8299104a 0x35403a80eb03c6 0x78e28387d2823f 0x263c17e890d1d0a) (w 0xbf214cc00b0cfe 0x254706821100d6 0x1d407582790532 0xa66005811f01aa)) (q (w 0x24e453d84ed0ff1 0x2bdc2ee8acd0eae 0x125c14c8d5b05d2 0xf6406a811f0cfe) (w 0x2245a740d58016 0xb545368035018a 0x31613c8da71a4a 0x16d4062834f0f59)))) (q (q (q (w 0x35541908a7d07de 0x1c5403a814519ba 0x316075857d01aa 0x1d7c4cc8cab0f2d) (w 0xb5406285dd0f5a 0x35542dd83211356 0x35453e814519ba 0x1d4075800b07b2)) (q (w 0x3ac28d87bc818b 0x167407c8aae81ab 0x35407cc229099e 0x96430085510a0e) (w 0x1d406284bb0c9e 0x105c04c80eb0016 0x154428380f90a36 0x1d4075800b0c02))) (q (q (w 0x964062864f0976 0xfe4096853c8133 0x254c6068815103e 0x1d643ab8335131a) (w 0x193c1ec85dd196e 0x31c2eb800b018a 0x8a469982dd082e 0x3ac03a827902d2)) (q (w 0x303470684f281ab 0x32dc06a8335012a 0x9e420b85d7018e 0x2c04c80eb00ea) (w 0x29b45cf81b08133 0x20a4283882c81ab 0x2c04c82fc81f3 0x2cea04cc0c5086e))))) (q (q (q (q (w 0x2cf208fc0d5041a 0x4a409688450ad2 0xc7c18d8d348533 0x12bc434801b0026) (w 0x15a466089d10956 0x193c14c87bd0be6 0x352468e8ef0854b 0x47c327846f08f6)) (q (w 0x1e8c17483cf1466 0x1d407582a50f3a 0x2c04c80c50c9e 0x31421b800b05fa) (w 0x6c009831e8133 0x16ec5978615002e 0x378c66e846f08f6 0x193c04c81450e2a))) (q (q (w 0x3ac2be8075018a 0x26628887fe80eb 0x186a062cb6f1e4d 0x1d44fe411f8b76) (w 0x87469942a58016 0x5bc3388a070482 0x13a42ee83770ec2 0xd3e21b8f0682df)) (q (w 0x4bc3d28b1d02de 0x1ac68581950382 0x285c03a80c502d2 0x3ac00582a504fe) (w 0x36c18d8e4482df 0x5bc20b8d6f01b2 0x13a4075827f142e 0xa940058075018a)))) (q (q (q (w 0x1d64703808682df 0xf642ee8b191e46 0x2c741a78087843e 0xa943d280eb02f2) (w 0x2c03a816f165a 0x1f4c28887da86b3 0x26340d683f908c2 0x17745178759163e)) (q (w 0x5bc59680c507b2 0xd641428a1700ea 0x5be00580eb054a 0x26606880990fed) (w 0x1d4152816f069d 0x8bc784416f8016 0x5a45038d330b86 0x2c7c0d7834e835b))) (q (q (w 0x65450b81c1035a 0x13a40b4827f0326 0xd3e58e806b018a 0xd6641c85111051) (w 0x1b245d385111689 0x17743ab89390ec2 0x28c04d80c509d2 0xd3c596821f02de)) (q (w 0x1d458e80eb054a 0x3c1c58c87f70016 0xa941a78b2d043e 0x2c03a8b1d01d6) (w 0x32da1a7c2a5086e 0xcd46998b2d0132 0x27a40f48da31282 0x6a40b28193032a)))))) (q (q (q (q (q (w 0xd3c14284f30346 0x1ac0b7809506b2 0x3ac00580c5054a 0x7c44ce409980ea) (w 0xa961bb890882df 0x142c48583bb123d 0x142c3db42a5854a 0x2954206434f8f62)) (q (w 0x3ac1ec8d43066a 0x17743ab89390132 0x1eb428587b10016 0xdde03a800b0f6e) (w 0x1ffc06384991265 0x21e428588728727 0x31c72c81ac872b 0x13a410b8cb7133a))) (q (q (w 0x13346b88d43066a 0x9fc04c80750016 0x347c0cb421781d6 0x2a7c6b8814106ea) (w 0x1ac1c983ad84fe 0x2c03a8a170132 0xeb21c9c0eb04fe 0x142c0358edf02b6)) (q (w 0x26426882a50726 0x9fc50b87a504b2 0x17743ab893901d6 0x1d41bb8217072a) (w 0x142c474415b8016 0x85c0ad82a591c6 0x56e005807506ee 0x171c70083eb0ec5)))) (q (q (q (w 0x17cc2e78cbb166a 0x90410e81af1132 0x17743b086711376 0x33d40a3812f09d2) (w 0xc8426f854b01d6 0x26400584cd143e 0xddc405886486ef 0x1d5c49c87610d92)) (q (w 0xdde005815b0bba 0x38043b183eb156d 0x173c65d8f09166a 0x343c53f88990be6) (w 0x35c42748811035e 0x2c04c80eb099a 0x66c1588696835f 0x11541938bf88337))) (q (q (w 0x66c1c9c6f906b6 0x382437285f119d6 0x6bc517821f1c0e 0xf64300809b0146) (w 0x26426880eb02f2 0x26343b086711102 0x2c0ad85dd0eb2 0x6a0d7c37709d2)) (q (w 0x2cd43b5823315ae 0x3c246878a7f1976 0xc8c43f85f30b9e 0x56c2ee83d9101a) (w 0x26407584cd1ae2 0x1f0c3fa43238016 0x22241d6c21f06ef 0x1d843648323035e))))) (q (q (q (q (w 0x6be005815b0bba 0x138c37c84c719d5 0xc8441f812f06b6 0x38741fa810b047a) (w 0xf6449489351062 0x134410f819b131a 0x21c04d80a30cca 0xba424b8e4c8217)) (q (w 0x42c2f88ceb0726 0x66c32e86e50d36 0x21c04d80a31c12 0x1d8433886c909a2) (w 0x381c49c8759131a 0x17743ab821f16a6 0xe5449582a507b2 0x18040ad8881035e))) (q (q (w 0x1d407581790016 0xe2c3cc40878132 0x133404385530f7a 0x103424689530bae) (w 0x85c2ee87571272 0x2640758d43066a 0x21a085c00b07b2 0x1a220adc0751d5e)) (q (w 0x42c043815b0a16 0x1bac19d410b8016 0x2b2c0208de902b7 0xd742508933081a) (w 0xae44d6889908d6 0x4bc1218241055e 0x223c229837d19ea 0x3b4c1fc83211126)))) (q (q (q (w 0x1d41ec8601143e 0x19c444080870976 0x24e43ac898d0ec2 0x13a42ee875712a6) (w 0x264266810b0c1a 0xa243de419b8016 0x6be04384370216 0x10dc3ce807112f9)) (q (w 0x21c25d819b035e 0x26407584cd1ae2 0x173c4f287e880e3 0x1c44328e9510fe) (w 0x2c0858099099a 0x1a2428587fe80e3 0xe54495821f0f86 0x17743b086c900e2))) (q (q (w 0x2c085808700ea 0x2c6f28e2680e3 0x21e075809900e2 0x1d407589f50f6d) (w 0x1ec2085c0710132 0x4b4085850b13ea 0x21c50f832109c6 0x26403881450016)) (q (w 0x27d43d1410b81d6 0x1c404a8d251022 0x1ef20cdc09901d6 0xf640cd87ad145e) (w 0x6be085800b0bba 0x6bc2e789e50f31 0x42c04c84cd0336 0x285c145419b8016))))))) (q (q (q (q (q (q (w 0x2540cd81af850a 0x26403880eb0216 0x85e28587b08337 0x2540cd81af069d) (w 0x1c403a800b0216 0x1e8a085c0eb0132 0xbfc0cdc0951a4a 0x3ac04c8071010e)) (q (w 0x23d40828a44835f 0x6bc25d82350c02 0x1b6c4c683f50336 0xf642ee87610eb2) (w 0x389c190810b0016 0x3ac04c8071010e 0x18402d8318820b 0x14041428d2d1c1a))) (q (q (w 0x389c0438095020a 0x21e038809901d6 0x21c10b80750f6d 0x285c4fa400b8016) (w 0x264075800b050a 0xbbc3f3400b80e2 0x14fc21e8ce880e3 0x266463c879880eb)) (q (w 0x2660058962810f 0xdc2075c00b0fe1 0x175c4ca80e90a8a 0x186c2fa861f023e) (w 0x42e24b8ad8820b 0x47e2f98883129d 0xc1c11f82dd0ee1 0x6be10e82768337)))) (q (q (q (w 0x186c157811d0f31 0x31ec09a87ae842f 0x187415781c70486 0xe645fb42898a8e) (w 0xc2c510862b03ee 0x1954144876d05ba 0x130c68d8453042e 0x1ef424b810b0982)) (q (w 0x1ecc3d284bb0bb6 0x2df408f410b96be 0x1bc46608a07091a 0x1e43cb42178be6) (w 0x1e7410b8f1080f3 0xa243218f108513 0x42e3cf810b0513 0xf7c49b839f0fb1))) (q (q (w 0x346c20784130d16 0x1ef2145c4971792 0x1ecc3d2828b0512 0xa4c5af810b018e) (w 0x1d8433886db0f42 0x26643ab89531272 0x176c3cf85dd0ebe 0xc2a085c0990f46)) (q (w 0x3c42144c3070d7e 0x414788428b8c9e 0x31c0cd82af0516 0x11e43d185d70f42) (w 0x19c436d800b0f52 0x42c3d685dd0ec2 0x41604c85db0526 0x1ebc03a8b870f6d))))) (q (q (q (q (w 0x1ea423c8243026a 0x1d8433886db0016 0x26408587ad0bba 0x317a03ac79f0f42) (w 0x1ef43cc8afb0952 0x41403a82af135a 0x24e400587a908f2 0x1eb42ee875712a6)) (q (w 0x392a03ac0990216 0x13a414089f31cb2 0x10bc400409982d2 0x42e0d082f6820b) (w 0x66e23984810ee5 0x1f82145c1e70361 0x114c24287d114ae 0xbde2968306854b))) (q (q (w 0xbfe26681470661 0x156425c894115a9 0x16a449b862505ba 0x24e42eb84970cf6) (w 0xc6c40a432392a6 0x5bc6db435d863e 0xacc15f86aa82df 0x2c21487a88567)) (q (w 0xe4e0b4832286fb 0x1d9a1ccc221047d 0x133417f8b3515e6 0x146c17fc9fd0bae) (w 0x1e8c1c987bd0be6 0x17743ab800b0f52 0xe4c3ab43bb8f5a 0xdf41dd44478bba)))) (q (q (q (w 0x170c699407580ea 0xcd42ac82dd0a06 0x103c209868b126e 0xeee2eb893912a6) (w 0x1d6005807512c9 0x87c209c7c30f31 0x1ef424b89a8889b 0x104a228c5e30be6)) (q (w 0x87c3b0846b8d92 0x122e3dc847f8bba 0x98e15c820104c5 0x122e3d0848b00e9) (w 0x1d5c4a9893703b1 0x10ac3d441d9892e 0x2b4453d442b8016 0x12e46ac83351076))) (q (q (w 0x2e34069815503be 0x22042748cdf1546 0x1564174821f04b2 0xabc15d8078898f) (w 0x1b0c4f5823f00f3 0x156454387af098e 0x87c22889370c56 0x2c3d482e9092e)) (q (w 0x1b24226445182f2 0x1782228c4510f0a 0x172c12c8451051a 0x1e84245842b0f5a) (w 0x334332428d80ea 0x2a3c41d8d5701a6 0x131c36186c713d6 0x1b6413186ab0f5e)))))) (q (q (q (q (q (w 0x24dc31585ed0abe 0x1ecc12c88811352 0x5e41748497043e 0x98c235878484c7) (w 0x98e3db87ad043e 0x1e7c1028bff0f31 0xa3432587b704c6 0x122c21587ad0f42)) (q (w 0x1214770426380ea 0x1adc3608412851b 0x1e8410f8079047e 0x2c3d486410be6) (w 0x122c03a82630f7a 0xc4c18a840c80eb 0x4d4098800680f3 0x26604c8008800f))) (q (q (w 0x98e189831514f5 0x964440821f000d 0xc4e07d89ee800f 0x21aa18ac7c30fe1) (w 0xf7c207442b8852 0x196433b80a687bf 0xdf43d644518f4a 0xf861f08dc286fb)) (q (w 0x17743ab83931e21 0x11ae3de837d0f72 0x11ac3d18c971149 0x1e843dc87bd0f32) (w 0x18ac5108c0688d7 0xbbc63c8d1b19ae 0xe4c4cc879f0f32 0x1d5c3af86db12a6)))) (q (q (q (w 0x1ecc3d285dd0ec2 0xe4e2be84970f72 0x1774245c2e903b1 0x11ac1c987a3098f) (w 0xdf63dc87bd06fa 0xdf41c9c5db12c9 0x55c541437d8016 0x5a45ee446b85e6)) (q (w 0x144c0638a070f3e 0xf5c493840f0f46 0x1ebc36d89390b8a 0x1d843ab87b70812) (w 0x17742a283890a96 0x12bc25582af1a92 0x26b408f8799091a 0x344423c86450aa6))) (q (q (w 0x1ea43ce8075012a 0x1ea203ac37d0016 0x3c442f9800b05fe 0x85a17fc7b906fa) (w 0x1d7c4cc82ff0c86 0x1eb41be879d0bba 0x1e8a03ac7b900ea 0x1e843dc807508fe)) (q (w 0x1d600587a9085e 0x38f210bcb230819 0x261a17fc27f01b2 0x18aa1bec0750016) (w 0x1f9a10bc937042e 0x375223cc7c5116a 0x14fc21e447f933e 0x1b0449c8876887b))))) (q (q (q (q (w 0x140e1f185c689e3 0x133c16c829f0b8d 0x11cc1f18cff023e 0x47e2f986f11c5e) (w 0xa7e2a381c30b41 0x47a16cc2bb0f91 0x11cc2b8861b051a 0x47e2f98e2f15c2)) (q (w 0x29ea146c3a5053d 0x2546e7429f8b5e 0xa3453143a58812 0xa362b785d318a6) (w 0x1e42296c4ab1981 0x7d410185a1078e 0x1d8436483768a7b 0x1d8436483ac86ef))) (q (q (w 0x11cc2408d90875b 0x35042dd8ce28903 0x14fc62c879b1386 0x154e1b8831c8aa3) (w 0x3522afcd750c71 0x206451a40d59642 0x161617a80d1128e 0x47c24c82fb09e9)) (q (w 0x17cc404840b0fce 0x47e43188490ba6 0x1d5c27885150fcd 0x140c71744f58bba) (w 0x8a43338a07099e 0x47c2f98bf30ba6 0x102c40488631092 0x1d7c4cc84f50a2a)))) (q (q (q (w 0x155c19d411f8bba 0x29ec27781df073e 0x24dc3158acb04b6 0x125c6ab82e901a6) (w 0x2bec242864c83bf 0x14543f38479007a 0xe7e2ee875712a6 0x1bec4e282bf1885)) (q (w 0x3540e982bf8242 0x130c2608d1b08a6 0x211c26e87c50d96 0x2f1c131857d1012) (w 0xe7c28a84971792 0x24e44a9875f1332 0x17743b086db0eae 0x13c466c411f823e))) (q (q (w 0x15c4629888b0fee 0x20a45f380d5055e 0x1c7465440d597e6 0x254c0ef439f89e2) (w 0x32cc0efc6c11272 0x346c36582be88f3 0x1d7c36d89990986 0x254c5e489390ec2)) (q (w 0x10c43d742bf892e 0x47e3fe811f09bb 0xe9227ac1f500f9 0x17743b086710656) (w 0x10221d2cc590b7a 0x1682272c4e5049a 0xcac27245039af2 0x16f429f884709cb)))))))) (q (q (q (q (w 0x155e1d289c318b2 0x1d5c4a98afb0fd1 0x10f428788728b2b 0x13942ab83a51386) (w 0x14fc62c89c30b7a 0xc3434a84c4874b 0x1b6c29f8557855e 0x17743af89990ec2)) (q (w 0x20122ccc3a508a6 0x32a429f85991346 0x114c2ee875f1332 0x1d7c4cc8a57074a) (w 0x47c1d284530bba 0x29b4496809e874b 0x10f404f4599904a 0x14fc4d18599087b))) (q (q (w 0x6c22ccc3a5023e 0x8d421e420f841e 0x21ba2d1c11f074a 0x31642de85a309ca) (w 0x13961d2811f0a7e 0x1fd22cdc3c10b35 0x29b42b9853d16ce 0x14fc2728481087a)) (q (w 0x23bc4298825023e 0x166a21ec3a50b32 0x270c240809f0ad6 0x47c29f83a5087a) (w 0x47e65487e6813f 0x1eda1d2c1711a65 0x27e04f843d8862 0x145c240c4310f3d)))) (q (q (q (w 0x804341409f813e 0x3182100c30d060e 0x12ec04f88630c86 0x77e0ef875689cb) (w 0x14f6157811d0fcd 0x26fc4f1822904a2 0x1bea2b9c849108e 0xc341838de903fe)) (q (w 0x1ad40ef85730576 0x346c261857d0242 0x188424b86cb0caa 0x27c2ed800b09ca) (w 0x1b6c42c884b0976 0x1d5c4a989390ec2 0x77e2ee875f1332 0xafc1768bb90615))) (q (q (w 0x15f4321886315e2 0x1b6c42c884b0816 0x7fe3ab89530ec2 0x1f9a0efc1df0f3d) (w 0x4846b085eb15f6 0x180468d84c10986 0x24e442c884b0016 0x1d7c4cc875712a6)) (w 0x190c57888630bba 0x77c20584bb013e 0x1df98c2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,421967749017621098016838501415330152333316),(4,140754199961769),(5,16979255381),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,959366236432547868),(24,1585329197751640141),(28,9298240002965606924421),(29,1148554809681158351),(30,572010483016966175),(37,1108012517093875847),(41,609136019573626447386241253544),(44,117661972979867),(47,7674638256169058181253),(54,626473529050466815860840693922),(55,8781690611767021191318),(56,92367500075048),(57,125355600846878),(58,1139537711398584407),(59,13825794191),(60,188022797295683),(63,544968543817842724),(64,126459139391609),(67,1932127809535926352),(73,7748447747163028619411),(75,7896165820435117408342),(76,1121523313090568342),(78,262463237744553761983627837444),(79,77380587516760990008942679),(84,126454038732841),(89,1842034377115516977),(98,131956832239737),(106,42540468506036745180620322026872905815),(107,51509329287318229683920250671667920900),(116,1108018014988288207),(117,139102448705566),(118,126455112728697),(120,1121528258879160416),(122,59485184131476656981537574888744828932),(124,126459139350649),(125,77078356138405333248000157),(127,66498963579883003948712076),(129,18611342099260499994968268333337944110),(130,14295171102),(133,311992928758686608703401328670),(134,1139540462795194525),(136,1139512421825306709),(137,9335065932723052249140),(141,15100985398),(142,175930383761439),(143,12987264485961411256360),(144,945892588104301574292467490895),(145,1071983720276615343),(146,16711581748),(155,1387164214124494893),(157,10773348923201055662084),(167,810742502202318980),(168,1026915284316102788),(169,1026919682631049348),(172,5071174397523272421231499501068471),(173,1824013929413140486),(175,10847144907794660253702),(183,76775645023141754001875113),(185,819750800968704134),(186,4686022487209388245054),(187,1035927981732978822),(189,792375319181330021054232731685),(205,9335169515514951745656),(207,1040457422433869993),(208,1806001728584532012),(211,12618072902607129206866),(213,119989023840511190087385094),(214,77077544224957611994587298),(215,9076653868810755031091),(216,102266259734690),(232,138554573168781),(236,113949781466451338357882935),(238,10847144917140509089798),(239,626466576509190099626546094120),(241,1026906485068455964),(255,7647104798230322613216304739713053),(256,14906410425567597264951),(261,631419242512218195991316447394),(263,8892168410377017901201),(264,5132046372440148196399527845068936),(267,63477573991950504935607605853692813374),(268,2251609936497483573855380341899308),(273,17047691390),(274,1396163716931960851),(275,14905252968024146075666),(285,626470506182258724409126887572),(292,5131922579947303091869184766943368),(304,279253416688271382),(305,1540300898059345987),(310,855785096552431766),(314,9076653869361651949718),(324,14906410425567597281333),(325,860289795288826018),(326,633902378470253115977607078050),(327,8892159400978538594457),(330,1720444882952626235),(332,132506654630014),(335,12618144956902162350131),(338,871586563781514671605471174684),(340,1108009767241474203),(342,1148538315932745878),(345,1819512527667970077),(356,307041168527758110209454997532),(359,16712073328),(364,819740898182479925),(365,9408969982265559056532),(369,959367338091946117),(376,1720444882952609823),(379,96723142191511198560124951),(382,126459139260537),(383,1040432130579177619),(384,9150157086440144248924),(385,122113314174700370147098665),(391,80273342496835),(392,32040223973969267557703684),(393,633902378470253114877692625053),(394,11437936136655317950514),(396,887298196832829572),(397,896305396087570564),(398,950348591616016516),(399,124804368744580),(401,124830114095222515898785879),(403,1459221259950268420),(408,1031448573777313925),(409,1026937276964839556),(411,262474421489161483201370275844),(413,1468229558850871302),(420,1035945575865442438),(423,131956831617145),(425,1035951067181613097),(428,131956697489529),(430,69822218352273219801628804),(432,15053020595190753755202),(434,923326993851793540),(436,932334193106534532),(438,9408974517204422500559),(439,986377388634980484),(440,119860593524899),(442,1022421581367271574),(443,13909853890675929964594),(446,1139537711398125655),(450,1031448573509214404),(451,1031424932129742981),(453,7748727293939270622000969662742559),(455,1121500773102297223),(457,2039892),(458,1080990366486700084),(460,1387141674538803220),(463,436899747228737567),(465,348491517758056674542501813002600841552034),(466,8523251547150365376647),(467,6715317451105015078933),(468,1035950524204638342),(470,13909853890675929964597),(475,1585335794821406800),(476,1585335794821341201),(477,8377207150223629689048501349703702),(481,1040445326530781329),(495,1540282755714834454),(496,1540282755446136851),(502,981902380739747986),(507,756658070088245288),(510,1035920280856076328),(511,1531305793096949828),(521,1396199453207486514),(522,1121527164602957921),(523,1040432131384615062),(533,123707138408500),(542,16107872368),(545,9445872508950931800237),(546,126035128804232467466305562),(547,69822218352253976670117975),(548,136900472733736),(550,1396199453207486517),(551,824251651548455047),(552,3099179116718851145732),(565,11437553313092724973609),(566,262474119626695511910847709250),(572,4686017991856299368503),(575,30527664611779644701933609),(576,14295564328),(581,13909885432916423139383),(585,1585320401255964703),(593,122407650373614628820762655),(595,1396163716932083743),(603,139653010940118),(604,130857387475110),(607,125355601100921),(611,8522967785733452652599),(613,218259904036963),(615,15436906723),(618,77380587539282836839481501),(620,15100969012),(622,15302565988),(632,1860039978256883743),(633,76471347307691621823561876),(634,7674566190327676338225),(635,1387177408264028180),(638,140204444623032),(640,1031423831812808851),(641,871587167801765679789666738270),(653,9408979020804250853545),(654,17047494782),(659,123615875086332472095555588),(660,12987327536356194443318),(661,122113313940507691361632274),(662,77380661420846272550281435),(666,309519165997544756919495245870),(667,1878069770868924493),(669,13429734148748914294828),(670,1441255795882713128),(676,209463475421276),(680,77380587629366377950445736),(681,65894242622850078675615876),(682,1135039063399170220),(683,871606511168295346867503112284),(685,131952670613607),(687,6937217986827230880150140731670550),(691,13503521126143398363182),(700,1080995317645303982),(701,1144046262788145326),(704,314474552673922235021151223861),(706,572008835561480223),(707,129757741351049),(710,9408979023553701355727),(712,77380587633869978248642737),(714,13909655749337104965684),(715,1080987063992188969),(718,1144040764491153529),(728,1878068121400131634),(751,77075773283475643096572054),(759,1139540463332327612),(767,1144052860663316666),(775,8892407130847169839230),(780,9408979020804250853538),(797,1153061708313116862),(798,9408924972110560551080),(812,1751936540138848260),(813,824255500174696583),(815,1787965337157812228),(816,4612100396326377136148),(817,1751958533056086060),(818,1823994134176776196),(819,77078356138428422992339106),(820,9224412492627606724791),(821,15385147558008749203476),(822,175925887311889),(824,3547445),(825,436900847075967036),(826,1769972931565568044),(828,3252501),(830,12545173132139743846429),(831,1035953273654157408),(832,16644841592),(833,1819512527802261548),(835,3318043),(836,15436882022),(838,3514653),(839,3579091739247999885332),(840,3547423),(844,3350821),(847,1387155418165714973),(848,3547433),(849,262462330902642123870004674578),(850,14757656497436332810258),(851,1783483730447679532),(852,14352044320389790793794),(853,1819512527466643500),(854,1842030525603495980),(856,14499618272979467206722),(857,14794766178158820032578),(858,14942340130748496445506),(860,1134975282328625239),(861,4685909894469455069254),(862,15790975927630359339028),(864,3383607),(866,3137847),(868,3547447),(871,3350847),(872,38386973855492675073204244),(877,3547457),(878,1720444885033213983),(880,32040297760945562395926534),(881,33853944789819434383802372),(884,9445881522747390468275),(885,3318087),(887,216060880781411),(888,1148557009375518910),(889,14610298737421724516418),(890,815235655193903188),(891,824258248953725061),(893,277330608654923736974124138512),(894,3318097),(896,187470893776944),(897,4686035998007800537158),(898,9076816018191838306482),(900,3468402264857574031380),(901,9445881522749269713084),(902,16711360596),(903,76169374120719644240347284),(905,9408924972110828724393),(906,139103590178928),(908,139099496538233),(909,80273342496875),(913,2891897),(914,1720444885033271351),(916,756685010740740136),(917,1026900988382969956),(918,954843394345042004),(919,1134987379439861884),(921,3383655),(930,131952670613611),(931,1143994578694602878),(932,1652879341253935148),(933,9224493560170953719986),(934,9335160511064610136211),(935,68623870013699443234546637358607253548),(936,1080944183911415920),(937,14093884498192760496183),(938,963850593599782998),(941,3121529),(942,520004299715280955723422921664809970991134),(945,819735405523927094),(946,1035908187637710950),(947,83572682702980),(948,1008886589873487968),(949,810728206269186100),(950,8523251547150365327510),(953,1117012568181407864),(957,3137857),(963,9371756723147742289941),(964,1148550411634647255),(978,67),(979,9150409303414520447096),(986,115465033918169381509677135),(992,7932928714643804070023),(997,1040455772025577638),(1009,9408979020804116619421),(1015,80273342496798),(1033,14021056788617746849869),(1034,1040455772025577641),(1035,1080963974247661609),(1037,1139543212379906212),(1041,631425591586668718407550746814),(1043,1148544913941913775),(1045,126459139006505),(1047,77078356138427325426868386),(1049,4686035992508094652447),(1055,3689691126247949647876),(1062,9445818464106740195533),(1069,563016479982395452),(1076,1148541615004549255),(1088,1491011),(1096,7870515798429769397531877688434732),(1102,1139543212245655728),(1104,1535760461839237140),(1108,77075810226508334890238102),(1109,767599902713074198861454958645),(1110,8120680508),(1111,69827109027871),(1113,1116972980930379896),(1114,572023676686557213),(1122,208915598770235),(1131,55617340012335922936791142),(1152,9408852910117402280088),(1158,1139511323186667673),(1160,115460939060763134205345854),(1162,9408663735840623763606),(1164,11363464594523139973161),(1171,175925887426591),(1172,12618036870511105556559),(1173,1080990366620917814),(1175,1720444885033271358),(1176,1085494518957400239),(1177,1540282755446382614),(1178,1396172513025081391),(1179,1720444882952806462),(1180,3383639),(1181,3416445),(1182,3121505),(1183,4686036004055785652309),(1184,130857387319462),(1185,14093884498193834369086),(1186,1139536614974202029),(1188,1540282755446104086),(1189,1396149973036736534),(1190,77078245444448234050519202),(1192,12544348973408069525524),(1193,3383679),(1194,38388006895682650913603639),(1195,4686035992510107738141),(1196,9297978738109106020437),(1197,1148557009912430812),(1198,8744711522236567945300),(1200,10268639316),(1202,983124),(1203,136349710483552),(1204,10268639328),(1205,16711352416),(1206,983136),(1207,98966314844212),(1208,3137913),(1209,572025880273731639),(1210,4686035991410394767380),(1211,8523395679381877997718),(1212,6715317457704702353462),(1213,2271904730338006202848682145497134),(1215,3579091739247999860758),(1216,4686036005155297280085),(1218,123155570753620),(1219,10268442708),(1220,10268442710),(1222,3416405),(1224,1139543212245663940),(1225,3448953),(1227,1108012517094514854),(1228,3514721),(1229,436900847075950640),(1232,3449173),(1233,1153061709319864508),(1234,1860038328989687878),(1235,100065826471990),(1240,626473526762809314453939830934),(1241,689132662241525788),(1243,98966315139124),(1246,1080963977402327094),(1247,6198795141428650868776),(1248,9150274193224595308596),(1250,262470492037476332793191841836),(1252,1153060607526084765),(1253,846777897163399315),(1254,959370087072440467),(1255,9076626847213796114495),(1257,9224480048822248685746),(1258,2990417),(1259,544965795038658580),(1260,9408695262688423854230),(1261,1842030525804879918),(1264,21476401329),(1265,833250047327371304),(1267,1026940575633997924),(1268,105015844151461),(1269,3416373),(1270,631424381885793091214239760504),(1271,9445872508949925167261),(1274,9335083925128846000281),(1275,117658012811350),(1276,10268639318),(1277,125354527105137),(1278,131956697399417),(1280,1071983718196240553),(1282,7010591510958125162646),(1283,1148522920622260386),(1284,4612235510914550038588),(1285,572025877991653407),(1286,3514709),(1288,1134990675491397717),(1291,101166412488857),(1292,3449209),(1293,2629753),(1295,544983389372448788),(1296,1720444883154198590),(1297,9335052421375286984858),(1298,1148519070989205558),(1299,1153054011731607725),(1301,1040432680804884615),(1302,9076838540037124972679),(1307,85838345315539249942134796),(1308,7932928714643804045462),(1310,563017031751532604),(1311,9076816019291618558130),(1312,136901613240372),(1313,1396185707164614694),(1315,3121473),(1316,572025878327312444),(1317,175929444237329),(1318,116553870204983),(1319,125909249728676),(1320,9076816018191502762162),(1321,1387154318989631508),(1324,833265998501306502),(1326,4686035992510107934751),(1327,175930383663135),(1328,1148555905367113890),(1329,9445881522749001547998),(1331,1153054009650970799),(1332,9298240002969432588484),(1333,76171182140342292813521032),(1334,1139514621721690274),(1336,1724948484660625468),(1337,4685864854622742945823),(1338,1387141674270367780),(1339,1121500773102297238),(1340,828762948898160788),(1341,12618144956902162448454),(1343,139103590695117),(1344,9335160511064274591891),(1345,1396149973036736550),(1346,1139514621251829917),(1350,136900472635432),(1352,1711436586065731629),(1354,1711437685778645084),(1355,15385147574503101579341),(1357,3579091739247999860806),(1358,125354527039529),(1359,77075810226505036154028182),(1361,1396185707164639270),(1362,9335160511064878760114),(1365,4686035998008270037021),(1366,21476286526),(1367,9408979012556504359090),(1368,846777897297813668),(1369,1040433780048076967),(1372,851279847053607069),(1373,1711436584052219964),(1374,15385147558010427047996),(1376,828761849185280148),(1377,1121499673590669476),(1378,140754199961781),(1380,1531332185201221714),(1382,13909417040410885677094),(1383,138546787115063),(1385,1585320401457291293),(1389,117656267702335),(1391,1396163716931960863),(1393,12618144956902162473030),(1395,1540278906014556182),(1396,1878069772278399068),(1397,1711436586065690677),(1398,1711436584052031539),(1399,1026937270857007145),(1401,9224480046622218576019),(1402,1148550411231551657),(1404,1396146124611698719),(1406,314470321470415540720478142508),(1407,14020088513050473963612),(1408,1144046262788087982),(1409,175930249486384),(1410,132506520928461),(1411,123151745278007),(1412,2039904),(1413,1153054011731583152),(1415,12544348967910376710164),(1416,9445872477612233072813),(1417,17047216301),(1419,117657945956485),(1422,1080989266975072308),(1423,1144046262049292409),(1426,9334881263145278742681),(1427,544987237797502998),(1428,846777897163235461),(1429,1108012517093662791),(1430,1080989267109290038),(1431,9445872513900143747260),(1432,8855473099851636269140),(1433,1022420481855627428),(1434,1148544913941799047),(1436,8781690634858913120422),(1438,1148548762367180966),(1439,127008962699430),(1440,131956697145385),(1441,8523224525002509566087),(1443,76775866172376166591283348),(1444,8449437547608159715461),(1445,9076874545743393079471),(1447,9076626847213997645974),(1448,572017632124321840),(1450,8523251547150365401238),(1452,77075810226509984157679766),(1453,1711437685778513980),(1455,1387137825308483604),(1456,1117019159479066665),(1457,1108016365720871110),(1458,8120680496),(1459,69827108929567),(1460,633902378211998707192077582498),(1461,1135033560404377661),(1462,1080989269122555988),(1464,98966516506685),(1465,1148550411634237606),(1467,6752319063033396625460),(1472,846777897163571333),(1473,123314603042287727034376258),(1474,64079746868077093224218708),(1475,175929444237353),(1476,4686035998008270356542),(1478,1396163717401862163),(1479,136354743590953),(1482,1585336894333083733),(1483,9408979020803647135934),(1485,77078171589914098054824056),(1488,9408947493957323702462),(1489,29058646076),(1490,57732997103667068974366868),(1491,56830784619348350871457587738250985476),(1493,15385147558008279416877),(1494,1144034165945630846),(1495,208924121587772),(1496,208915598762076),(1497,208915598639163),(1498,1720444884831576111),(1499,563016480385048643),(1500,1720444882952527919),(1501,9408979023553701462238),(1503,1711436584051941421),(1504,9445881516150924902576),(1506,26296055177628833498177540),(1507,210015244607582),(1508,210015244501051),(1509,1148550411634647238),(1510,1148550411634622679),(1511,21476384830),(1512,14094897809210108289103),(1513,238052791263291),(1514,108312969494662),(1515,175930249535519),(1516,139652338819167),(1517,9408924972110090526889),(1518,9408695262138332397718),(1519,175925014814737),(1520,210015244632123),(1521,1139511872942481555),(1522,572024229194088508),(1523,1148557009375428796),(1524,9408924975959790854352),(1525,1148550411634647206),(1527,175930383663151),(1530,981902380337037398),(1531,63473212927221098099327446318045315116),(1532,1531274456948449348),(1536,16643981408),(1538,9445872508951535780027),(1540,940937193163791765516623454290),(1543,4686035998008270356540),(1544,67706598095883976588689504),(1545,122408425186410819356295234),(1549,1585335794821480533),(1550,38388006895683750291030036),(1551,1585335794821480477),(1554,9297978721614351212598),(1556,3579091739247865643028),(1557,215421516141055859897210675204),(1558,1932097572764819485),(1559,1720444885033402462),(1560,9445881522748665798861),(1561,631425893781140035533712720034),(1562,64382089111547529435299997),(1564,12544276918013390397522),(1565,66526963810396),(1566,66526963794000),(1567,114907086069852),(1568,56494461720635688689786308427396980797),(1570,1585320400517718047),(1571,1711498158918041660),(1572,3407993),(1573,2793593),(1575,119688268305299409180672066),(1579,1540353673946349638),(1582,9445818459157528420528),(1584,131956697530489),(1585,3579082729299630088214),(1588,12617996332616766644255),(1589,37782510954696409709248534),(1591,1720444884026613847),(1592,990912328840544404),(1593,1085493419445756077),(1594,140754200355000),(1596,1585320400987488287),(1597,129757876101284),(1600,129757876101316),(1601,127008962543725),(1603,1139547611433148600),(1604,9445818464107209556049),(1606,1153054011597529264),(1607,1711543788650594349),(1608,572025880273862718),(1609,2576128491667288936085707345477676),(1612,554009278781251606),(1613,544969643463712790),(1614,9224480049372071608498),(1615,1387141674270367764),(1616,544986138151632964),(1617,175925551824927),(1618,4685909891720541560854),(1620,1585320401323089951),(1624,3579082729299630284831),(1625,3375225),(1626,74357461319976430255505543),(1627,544983389372465174),(1629,140203236540623),(1630,828755251310133381),(1631,8449455562006065258644),(1632,9445881521099398504670),(1633,130857387729111),(1634,9445881516150522241214),(1635,1387155418031472669),(1636,8449559153044570308740),(1637,9335178530960543547549),(1638,262473513798478917671705632772),(1639,127008962683044),(1640,129757741752484),(1642,828755251175686193),(1643,175926021529617),(1645,1720444884832075831),(1646,1139543212245663908),(1647,1396185707164639254),(1652,9335137994716412084412),(1653,15385134050509878386741),(1654,671102870770851908),(1656,8120664112),(1657,77380144857966262831538351),(1658,127008962543780),(1660,66524144861215),(1661,130857387614374),(1662,1711436585126035509),(1663,1148557009375502556),(1664,1022438075987951764),(1665,1153061708514320560),(1666,129757741613093),(1667,9076626847212990808211),(1668,175926021627933),(1669,8523224525001905701000),(1671,127008962322565),(1674,7859141737249454194841),(1675,1139548160517439581),(1677,193520556818509),(1678,11879260222),(1680,98967322140813),(1681,1711436585126027349),(1682,1031424932129874068),(1683,981901280825409620),(1684,15089819494550180372486),(1685,1144046262788145329),(1686,9335083926778918805640),(1689,8523251547150365376678),(1690,1148548762367180998),(1691,1711437685778513973),(1692,1148550411634393254),(1693,8707894651362471149736),(1697,1040457421293019305),(1699,15385147560759206117436),(1700,119860593524888),(1701,959366236768223379),(1702,77380587633858430155210914),(1705,13909236889828251287559),(1706,1139543212245418148),(1708,252559716987521837668862312452),(1709,1035953270835585078),(1711,1135008822265348150),(1713,4612122919274128515094),(1714,563017030140936221),(1715,68727597416477),(1718,12818784304),(1720,1139536614974136489),(1721,208924121587804),(1723,1387177408666705956),(1725,14093884498193632993367),(1726,1783483730783207455),(1727,1085498366040055973),(1728,1031445275242807444),(1729,1148554810352263394),(1730,9076653871010986516646),(1737,1153060609002946765),(1738,127004733988935),(1740,1139532215585317016),(1742,9445872508951535943856),(1743,69822255277290414245347474),(1744,828759099802173573),(1746,9076622342514455814294),(1747,1031427681043259561),(1748,1040455773166313607),(1749,13503521126143398363185),(1750,75262642858011976906588310),(1753,68727597342768),(1756,1108016365720846471),(1757,74356870835014338048475289),(1759,9445881521099197178046),(1760,1711436585126035507),(1762,1711437685778645052),(1763,7859159753297432559769),(1765,462799306899207946952516221462738133770261),(1768,9445881521099398504638),(1769,1531274456680013892),(1770,11363649245956354228265),(1772,14093884496543895789647),(1773,277331515939669825596911108140),(1774,17613609726801645310645872814238875652),(1775,68727597301805),(1776,1010265462141191375150966882370),(1778,887275652884635668),(1779,262474118076930293647676858374),(1780,1819524075560099884),(1781,15385147574503235821645),(1782,76167972019532010070442038),(1785,66528037290025),(1787,25691666153878105062809606),(1788,6198840164783024291940),(1789,981897982156111924),(1791,1148550411634622662),(1792,981897982156128310),(1793,1135026966690889852),(1795,13909236889828251312135),(1796,1012748896604056054748563283989),(1797,1085493419445690537),(1798,101167217795220),(1799,1085493417432424617),(1800,981897982156013608),(1803,348491518001453014704814048575342827962504),(1804,1387176309222187044),(1805,435612606965043339685143058709363996901382),(1807,756690507694317608),(1808,114859316620739711664037924),(1811,1040457421158785193),(1813,1085469776657326242),(1814,14315123785353289572356),(1820,815235105438089244),(1821,1720444885033271343),(1827,8523251547150365376681),(1828,619027450555899340452879679642),(1833,122106193817088750129070124),(1834,63478060952964682481458105457817665596),(1841,1116958684795887703),(1845,887310293474287780),(1846,9076883578784056729766),(1847,74958013042610723657261111),(1852,9335178533710396661980),(1856,68914343085157418468565074),(1857,55617266207344130883035289),(1860,5608247098154932650006),(1861,9076883578781238157481),(1865,55012803184930330922893340),(1867,14093884496541143916583),(1869,9150404785519161172053),(1870,175929444253743),(1873,132506520756388),(1874,9445881521099398504543),(1880,129757741392005),(1881,71946493676245762537683182017566621702),(1884,609126650177158998776142250116),(1885,4685909891720541544477),(1887,5608247098154932650039),(1893,8523413676736950698153),(1895,136901412257846),(1896,57730893796494112394485780),(1900,16711598134),(1906,11437553339481138307113),(1909,1387212592636002324),(1910,132506654990502),(1911,16711483432),(1916,125909249466501),(1921,1144046255204147241),(1924,77077544414110445611589794),(1925,125354527105065),(1926,810740300024422452),(1928,131952670867577),(1929,1080962877890699316),(1930,1080990365681393766),(1933,69822476674255792762953875),(1938,126037158072189611890327607),(1940,6247616059698279057977398100664340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751466 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e603c83e10a4d 0x254c49c81210985 0x1d7c4cc87570243 0xf865e38916857f) (w 0x77a272c1f716c9 0xafc2ee41df8a2a 0x77c26e42bf892e 0x137665487f683bf)) (q (w 0x149e31281e10acd 0x103420780410dc1 0x123c22c84c08acf 0x1f140ff85dc88b3) (w 0x1ec20ffc4bb013e 0x143c19584df099a 0x77c29f843103fe 0x30416b814e83ff))) (q (q (w 0x16ec6808ccb017e 0x12141958d5509be 0x7fe0ef853f03fe 0x9162e382451b01) (w 0xf941f180170639 0x32ec77c8611048a 0x333c03a8a7f09be 0xcac2f984cd0b9e)) (q (w 0x7fc2ad86551e2a 0x12ec04f85db0862 0x3a7204fc71903be 0x1ad410082b305ca) (w 0x7fe16f867483bf 0xd5a100c6eb0d39 0x142c21e42458656 0xb5e03a87b08567)))) (q (q (q (w 0x33fc59784530aad 0x1b6c32185f30a7e 0x10f63af89990ec2 0x13a421882fd0bba) (w 0x13c43fc42b38566 0xb5a242c5dd0eae 0xace15982d78862 0x10c43d184790f79)) (q (w 0xace16b82b30a16 0x12d216bc1d90bb9 0x385c239820d14ce 0xa1403580d509e6) (w 0x102c3d788290176 0x190c25d809f0a0e 0x5141958d5481ab 0x125c2c287f688f3))) (q (q (w 0x11e444580d511fa 0x3561598507013e 0x8ee14280bb0475 0x121465984f10f32) (w 0x11e606a82b3013e 0x11e43d1823b1119 0x35606a82b3013e 0xd3a11dc43113f9)) (q (w 0x514527812d13ea 0x514667809f0476 0xacc06a809f0476 0x1f5428587da81ab) (w 0x11e6218834e8567 0x1d72242c43105f9 0x1b3c2cf81b50ab2 0xec40fa8bb91bd2))))) (q (q (q (q (w 0x33c418383610d6a 0x116415f84c31a36 0x19c436d82bb116a 0x98c3af89990ec2) (w 0x1d5c4a98bc71272 0xc7a131c4970bba 0x11cc146801b002e 0x190c67f89a31862)) (q (w 0x60c13b428d8a7e 0xaee2e185b506ea 0x98e3de82630f41 0x340430e80951dd5) (w 0x266415282bf8b76 0x17743b0875f0ce2 0xa3413187a10976 0x3ac46aa84df025e))) (q (q (w 0x14fc06a832b0862 0x27c2be84850e2a 0x38ac0b0818e84c7 0x5146d382cd14da) (w 0x121438a826304f2 0x98e2be80d5013e 0xa36131843100e9 0xbfc50b80db06b9)) (q (w 0x1b42c98590854b 0x12e40ca82110492 0xd7402a80471626 0x34cc20b851b0bae) (w 0x1b60b482790452 0x1b40588e8b09e5 0x1e7417182790bae 0x9e41718417054a)))) (q (q (q (w 0x27c06a8263051a 0x49c0968a4e80db 0x846036847881ab 0x1d2036c06d0475) (w 0x1b46678431028a 0x1fd2036c09f0422 0x30c3b3409f95be 0x8ee21887ac8423)) (q (w 0x1eb2124ccf90fe9 0x10a4036800b130e 0x98e1d685dc80db 0x642146c08308a1) (w 0x6c4025894103d2 0x8b411583191566 0x12a42c2404b8b72 0x19d4158823c83d3))) (q (q (w 0x57c6ac869b0272 0x2e3412e80d3026e 0x87c36486711506 0x242c5ed88d481a7) (w 0x2164447891711fe 0x14440cf88f28273 0x230a0afc90b0e8a 0x244c6b9845f0832)) (q (w 0x57e3c4815e833f 0x8f64bb86330971 0x23ca152c42311a9 0x23fc152890f02be) (w 0x57e44788d5122e 0x243c28885150271 0x67a09cc15f054a 0x141c48588f3087a)))))) (q (q (q (q (q (w 0x17743ac893b0a16 0x245c09c841d11ca 0x30c5a4413991aa 0x1d6449d8aea82bf) (w 0xa9622f8a3c833f 0x4e41d6c423121d 0x2bac43a413991aa 0x11464c98774887b)) (q (w 0x254c31382ef0ff5 0x148429285dd0eae 0x11e62b58b6288e7 0x18aa09cc4730271) (w 0x294c1fc447385de 0x235409c83ac890b 0xeb60ab8ddc8273 0x1fc225ac52f15d5))) (q (q (w 0x15c0b9451b8932 0x23422abc4fb09f2 0x15c13b45738a22 0x21ac005886c8b0b) (w 0x1b4005872c8b23 0x13840e48d3a8b27 0x2fd40058d268393 0x15d41a28d348b33)) (q (w 0x30bc6ca840c8aeb 0xb0415a8c928b37 0x18742f986548b47 0x15c5f545a78c3e) (w 0xb1448c45b39796 0x7e40fd86fa8b73 0x221c00588848b8b 0xb0c4d982508bd7)))) (q (q (q (w 0xf22f6c235055e 0xaf4182403d857a 0x183604480e28be3 0x29aa308c2811a15) (w 0x12d4273402d805a 0x90c11f812f0b56 0x1841ae44b5857a 0x9fc0b48193089e)) (q (w 0x1b445e461385fe 0xaf403f46158016 0x4a409684fe80ff 0x20842ea83410c37) (w 0x21b403685908c8b 0x4b40948b388c9b 0x19be17387e48cbb 0x19d63ce843b1079))) (q (q (w 0x1d8a337c66f0ec5 0x285c13f8c9105d2 0x14541ac88090532 0x54008801909a2) (w 0xd6617787e48533 0xa140fa85f10ed5 0x37e40358a170322 0x5400880191922)) (q (w 0x1b6c14c8129024e 0x19ee41685dd0ec2 0x37e450b827f0cdd 0x6414c867b06b2) (w 0xa6641680150022 0xa6442085930c89 0x5400880190ab2 0xd0432e4299905a))))) (q (q (q (q (w 0x1dac41987e486b3 0x164c4208a17050a 0x19160088019002a 0x333c40e8a5d0fc9) (w 0x191439485151052 0x20842c98841024e 0x4400c801506b2 0x13ec2eb8763105a)) (q (w 0x4a400a80110032 0x1d1a1acc82d025a 0x20b414c8359167a 0x4400c812d0252) (w 0x2c0c3b5412d802a 0x64436d828503ea 0x20243b0806b142e 0x4a4093850f0bba))) (q (q (w 0x642c98841025a 0x19d43ce80150022 0x17cc3218b2e825b 0x26c05180d68533) (w 0x3a8c3a840d7843e 0x4400c850b01f2 0x3e62748127002a 0x1d520d5c09b0355)) (q (w 0x4400c812d084a 0xfe2008c79d002a 0x1444459401587ba 0xd662ea8996825b) (w 0xf762888a6913cd 0xda41b284251a91 0x15ea322c01106de 0x197627f84f903de)))) (q (q (q (w 0x4b21eec57d07b9 0x164c534412d885e 0x10bc09688b313ce 0x2fd418c831f0afa) (w 0xd941b4836f0c8a 0xf74459412d8022 0x19142cc8319063e 0x441b4836506de)) (q (w 0xf7421d876687bb 0x74204412d825a 0x34d200ec45308ca 0x16ec2fc85fb0746) (w 0xe8e3248cc10ad2 0x29a21eec5a90821 0x36c3aa4385870a 0x1843aa459381b2))) (q (q (w 0x291c5c3466f80b6 0x24ec71046758c16 0x1c9c38f86710cf7 0x24ec5768dd48d17) (w 0x27ac33d469593d6 0x2c22f89248cf7 0x13ce27986528d2f 0x11e234ec4630989)) (q (w 0x6ec6784345868a 0x13343e54479837e 0x1afe10f807e8d6f 0x131426083970779) (w 0x233421887bc8d87 0xfe41908f288d8f 0x24ec25a43fb87f6 0x1b2e3b087590ce2))))))) (q (q (q (q (q (q (w 0x22e019808b0635 0xe2a366c50f120d 0x17743ab893912a6 0x133421288dd07b2) (w 0x218440186cd0bae 0x1b3428a88fa8d9b 0x19245e046cd90c2 0x117c4098c3c8d9f)) (q (w 0x1b9e24b8c0e8db3 0x265c3b5874d1565 0x343c6d485d51ae2 0x2c747898395099a) (w 0x1bb61778a488dd7 0x164237cc6c915bd 0x164643e842f0846 0x1c561e283cb1bf5))) (q (q (w 0x138427183890059 0x125c384402d828e 0x1a3e22f868e8e13 0x13e427d805714b1) (w 0x30bc595840c80af 0x1c661e48c5c8e2f 0x32021a2c5d50689 0xf0437547218a82)) (q (w 0x114c61f46eb8c9a 0x1bac089872990de 0x81c5b88cf08227 0xf3c6fd887908e2) (w 0xf443c58383077e 0x44e089887d0e52 0x6b21dfc5431901 0x44c4db43d18382)))) (q (q (q (w 0x10943d041138f42 0x164443d864d08e3 0x107443745918c02 0x11ce24f84728dd7) (w 0xfe4394c0250621 0x17445dd473187ea 0x1d162b784b30e73 0x2b4a293c5270c51)) (q (w 0x9ca3a6c48d0e46 0x1d762ec823101be 0x91602e833f0489 0x1cc61ec848f0e61) (w 0xcac1f280af0811 0x1df623c89c48ee3 0x298a3c5c6431861 0x17cc31c8d4d03e2))) (q (q (w 0x15ea3dfc6430f37 0x13346b847c383e2 0x48624b81208f8f 0x1f6606d80d90e59) (w 0xa2e14e81c30515 0x7843a447db831a 0x31bc4978527052a 0x302214ac5e50942)) (q (w 0x141c4b283d908be 0x1dfc49d898d0bca 0xbac17086628a4f 0x175c1a18a2c8e93) (w 0x112c0748e028ff7 0x524204838d0aaa 0xf940588af309be 0x1cbc2eb832b199e))))) (q (q (q (q (w 0x102626687fb1df2 0x2482225c3eb147d 0x2b0c48e88610a2e 0x13840e785431b4e) (w 0x29423fec4cd0292 0x380c0d8880787d6 0x21042aa80e91262 0x1f0c27d480b8bae)) (q (w 0x5641288265140e 0x1db2407c2290bae 0x23c4078247053a 0x175c2e383e9011a) (w 0x9a4049476d8452 0x3c6a049c22904a2 0x15ec27d80930496 0xa8c1538a610556))) (q (q (w 0x175c0d8876d0b7a 0x171c047827684d3 0x209c09185ff03e2 0x138c13481a902da) (w 0xd8c1b383290a82 0x8a42eb88411016 0x1fec77c872f0812 0x9da134c7fd099a)) (q (w 0x175c0b6812303e2 0x6c582880e8247 0x1f2c13b83ab053a 0x6411484cd0bae) (w 0xfa41f285bd034a 0x7c61f5808f011a 0x8a414e826504a1 0x1554074801a853b)))) (q (q (q (w 0xaae27184e10712 0x5645aa82cd048e 0x16f40d284cd0bae 0xfac04783e907ca) (w 0xa740f884fa82b3 0x13342eb808d02b2 0x2c04582801a82b3 0x17f43e584fb0756)) (q (w 0x8a40ac85c714c2 0x6a400c85d7099a 0x92c15541f1834a 0x7c4049808916aa) (w 0x17dc15185fd054e 0x6940ac85c70552 0x24e11484cd0bae 0x5661b58cbb0bfd))) (q (q (w 0x19720f8c2c30f99 0x56400d85f9069a 0x150c12a808d0b8e 0x138c2708389039e) (w 0x5b40d88149128a 0x6411484cd0bae 0x150c3e141598126 0x6c4125863109c2)) (q (w 0x48c13b82730b8e 0x641148089011a 0x13ec3e583ab0126 0x91e2eb84cd02b2) (w 0x52427081cf04a9 0x29fc2fa801a8497 0xa8e36e87f4853b 0xd9c153c34d14d1)))))) (q (q (q (q (q (w 0x23c2e3829d0bfe 0x6c44138e6d0246 0x13ec1d582470496 0x6404981590f96) (w 0x6611484cd0bae 0x13fc32e817106d1 0x13342eb8ef91d72 0x1fea049c0190452)) (q (w 0x4443aa4159899a 0x9e400c81590e5a 0x137a088c4cd1df2 0x24c0ac853f0632) (w 0x133400881111df2 0x25c46bd40938032 0xc6a088c7690bba 0x4a40b882479df2))) (q (q (w 0x13342eb84fb09f2 0x29b472441298032 0x17cc2bb8a0700b2 0x13344a28093155e) (w 0x2f5202cc1290452 0x155453484e10ff6 0x29842e383ed06ce 0x6411484cd0bae)) (q (w 0x24e094856900b2 0x138c01a87fb0631 0x8a426681490496 0x12a43f7429d8032) (w 0x17743ab89530c4a 0x17942c78ac51166 0x1d1c397865d09be 0xc6c1b487550632)))) (q (q (q (w 0x6426685d702b2 0x24c02c81290ab2 0x1662668ef9053a 0x48c3e58055048d) (w 0x8a4266805902da 0xc6202cc0110032 0x534049c4e30662 0x13ec27c81710636)) (q (w 0x16406a8019099a 0x4b43a841298bae 0x24e049814d025b 0x524125840509c5) (w 0x2c043188a070b8e 0x1f2c02a812304ee 0x8a4266809302e2 0x175c02c80d50032))) (q (q (w 0x10a408840938252 0x163c1348ac51166 0x1b1c3aa84df0a7e 0x15a43fd8ef90656) (w 0xfbc09485590126 0x16600c84cd00b2 0x24e2eb83471459 0x4c166856b0aa9)) (q (w 0x2f54197825509c2 0xd62668319006a 0x4462ee875b1529 0xd4271814d0c89) (w 0x5b414e81b10e0a 0x175c27f84f90c36 0x16404980190452 0x6602c8341099a))))) (q (q (q (q (w 0x2d4201ac3e71549 0x2d0a02cc2ef0952 0x22a45a3409381b6 0x1eaa091c2291582) (w 0x2142094c7a90016 0x13fa0a6c84f0016 0x2c46d415980aa 0x34841c841719192)) (q (w 0x2c040d485fe848f 0x9a63d2877c8353 0xa761ed845b0889 0x13ac3d881690b35) (w 0x24e44a9840d185e 0xaa61ec85dd0eae 0xaae0dd8a1b0609 0x16c433883f1047d))) (q (q (w 0x18a411087850efe 0x15941d084cb0d5a 0x1cf43548c910ac2 0xaac29d873b0e82) (w 0x1ecc3d282bd0bca 0x3712155c46708b6 0xaae15e82ab08a2 0xcbe15e85e5147a)) (q (w 0x160c1d0844112f5 0xc14314862703b6 0x1d5c4a987610db6 0x2bac1c08601175e) (w 0x24ec15e8b5b0bca 0x8bc4f441db8eb2 0x8460588210868f 0x27121c4c32b077d)))) (q (q (q (w 0xc1c30581d706f2 0xe466478bb3061a 0x80619d820103b9 0xcee2dd85fb1e11) (w 0x77612e81dd04bd 0xb0418281bb0c0d 0x13c0f681728377 0x13e425c83af0bae)) (q (w 0xefe2ad8f1483db 0x22a1edc0dd0b25 0x2ec108408b824e 0x10e0218200824f) (w 0x1712091ce0d0245 0x4ac025419d833a 0x40e0ce81028097 0xe4206bc7a501ad))) (q (q (w 0x141c47d412b9762 0xf3c367419d920e 0x218428b891c8403 0xe4628589068423) (w 0x14942918f25111d 0x101600587ba87e3 0x20fa204cde50d95 0x10dc788444586fe)) (q (w 0x102620485dc88a3 0x33f433d852f1a09 0xaf449d832107e6 0xe461c8891c87e7) (w 0x1d9c208823105ed 0x5a42eb87fb066a 0x1e8a17bc4cd1a86 0xe415e82f7089a)))))))) (q (q (q (q (q (q (q (w 0x1b6c1ec8409012a 0x1d5c49c87610d92 0x114421b84050bba 0x27f421b834f0016) (w 0x10dc4fe4039886e 0x92c10e841285ef 0x1e8c50f8555012a 0x6427083210652)) (q (w 0x1e8426681451c4e 0x17743b086c9069e 0xe422884370016 0x173c02b403985ee) (w 0xa143de85690d9e 0xc84676825280af 0x9541578dc48497 0x287c3ac80951276))) (q (q (w 0xa1402b87bb0bba 0xc84025852f0496 0x646398ef918f6 0xf3c00581451c4e) (w 0x287a025c4cd0072 0x1e8c3d085dd1c12 0x33ac3ac40578f4a 0x1e8c3d085dd0bca)) (q (w 0xf6400584370f76 0xbde25286b08497 0xaa43ac8deb087e 0xcf42ee85e51a92) (w 0x184c6a187bb0f66 0x1cdc377800b0496 0x13442be81790a32 0x443d2804b09d2)))) (q (q (q (w 0x2402202c0391d46 0x443de83a31976 0x13347518405086e 0x37ac17b44058072) (w 0x179412582a90eb2 0x1eec3de87b30bba 0xaa217bc7a50016 0x1ef417b824b0942)) (q (w 0x92e00584370f76 0x92c367818117d5 0x1cdc37783cf080a 0xe42be81790a32) (w 0x12e02584e909a2 0xb7406381af0b61 0x17946488cb70eb2 0x1eea0d7c3d90bba))) (q (q (w 0xc5c236424b8d9a 0x17940d78deb0a46 0x12944a98c6f0eb2 0x17743ab8939081a) (w 0x1344005824b07b2 0x1adc19a804b09d2 0x175c26684fb0ab2 0x15041238ea2835f)) (q (w 0x254c1c58802848f 0xf642ee87571272 0x92e00584cd0bae 0xfd41fc8bb10e51) (w 0xbde21b87988553 0x36ac06389cf1921 0x1b840bf821d196e 0x9c01085190b62))))) (q (q (q (q (w 0x1cd426587430002 0x1aa437986b10622 0x1d642f28deb07b2 0x862ee87610d42) (w 0x9a2013c51f0879 0x8dc1558dc505da 0x17743ac893b0442 0x14ac6d58be082ff)) (q (w 0x16c4042817f0d4a 0x842658743143e 0x1acc37986b10d6a 0x1e9421b8293004e) (w 0x1c5c25084a50552 0x263449d893912a6 0x1d643ab8deb0db6 0x92c2ee85e50ec2))) (q (q (w 0x642eb81af02aa 0x15f41ec85db04b2 0x133427484d10072 0x10dc02b40218096) (w 0x17946f5888106c2 0xfd422d802107e2 0xf642ee8759131a 0x159c6418d2280af)) (q (w 0x5fe1ec87b509d2 0xc840bf84a905ed 0x24ec2f28deb00ae 0x1ed4010875907e2) (w 0x17743ab893912a6 0x29cc401405787b2 0x2c02b889710fa 0xcf40f640578042)))) (q (q (q (w 0x6be194872082ff 0x886010800b12b1 0x287a11bca5d0f31 0xe00180850622) (w 0x1a9411382971ca9 0x132c3a185b10006 0x1bcc35986b10d6a 0xe42be8237111e)) (q (w 0x1d8436d888109d2 0x24e44a987b5087e 0x1d642f28deb0eae 0x159a001c3d90bba) (w 0x10dc001408587c2 0x35242b5817e8007 0xf3c042848d086e 0x37ac31084e90072))) (q (q (w 0x254c3da87590bca 0xf642ee87571272 0x348c0df829482ff 0xc0bf835f10b6) (w 0x24ec49c89530f6a 0x8842ee87590eae 0x8402b8235035e 0x134401c857d07b2)) (q (w 0xe02584cd09d2 0x216c6918c4117f1 0x26341ec835b08b6 0x862ee87591276) (w 0x5c009831b1795 0x1c4202bcbad0036 0x12344028c690df2 0x3bb40f6889902aa)))))) (q (q (q (q (q (w 0x183c02b833d1976 0x12c2668039079e 0x155a0bfc0030022 0x6fe2cf84fb03ca) (w 0x5fe01c81af02fd 0x1f841fc82c71141 0x7b6492887f0f0e 0x11f40f6856917d1)) (q (w 0x3a8c123812f08a6 0x3a402b83290a82 0x2c0bf80190bae 0x133401c83cf07b2) (w 0x12e00180110096 0x15e32485f90a59 0xc01c804b0a3a 0x254c3da82a88007))) (q (q (w 0x37ac4c6893b1272 0x1f9c28787f88097 0x2b7c2768cb682ff 0x1d8436482f701a2) (w 0x7b600186890bba 0x1d62110c4370f75 0x7b408d4227957a 0x150c68e8c8c8237)) (q (w 0x18e400882dd140e 0x19242e985f90956 0x17744b886dc83db 0x7b421b87bd0f32) (w 0x2c01c811b0442 0x2bf42d188908237 0x394c2b185210d52 0x1ad42ee87591276)))) (q (q (q (w 0x349456484e683db 0x14bc6e24237828a 0x8de6d38237055e 0x2da20d3c1a7185d) (w 0x281c6c24247940e 0x88600582208497 0x9a644b81e91005 0x4bc3d186bf0f41)) (q (w 0x1ef214acea3028a 0xaae01c82978c92 0xbb63de8d031a91 0xaac08d80390e32) (w 0x12bc6b6863a85ef 0xa543de8d490ade 0x46c01c82f703ea 0xa563cf82ab0442))) (q (q (w 0x1c9417481bb03d9 0x1ed43d187b30f62 0x1b6c49d893912a6 0x1d843ac87571bd6) (w 0xa542ee85e50042 0x134401c857d07b2 0x2a444082210006 0x174c12340a98006)) (q (w 0xa5600187b0848f 0x84c0e08ea31c21 0x150c5138c8d0ade 0x4412342ab879e) (w 0x2f7217bc50f0556 0xd5c11789d9030e 0xea418c81b101c6 0x21a41b8801b0026))))) (q (q (q (q (w 0x361471540e3895e 0x1c6407c81810312 0x174c1e780e31d46 0x2bd417b850f0556) (w 0x3e60088a0681c7 0xaac07c80e30f3d 0xc01c840b0f7a 0xa5428780a90236)) (q (w 0x3d2071c039052e 0xce403f8cb70b5a 0x34a4051809b037a 0xcbc2048aeb0c46) (w 0x1fb41b087a103da 0x1ccc12c81a70952 0x1d5c49c89530f6a 0xe42be80211bd6))) (q (q (w 0x263411b802709a2 0x24ec2f283d90152 0x88407185dd0eb2 0x1f9a013c0030f62) (w 0x9c36e87b10a1e 0x17743ab89530006 0xe21b822101c6 0x348c01084d317f1)) (q (w 0x1d6449d898d08b6 0x10dc17e40218bba 0x14e46f440278006 0x294054c1db15d6) (w 0x19e400280010bca 0x313c35a86e10f7a 0x24cc246839d0746 0x1e9401384e9196e)))) (q (q (q (w 0x1ecc3ab89391276 0x14dc01c857d0042 0x2c3dd80030f5e 0x4421b85dd0eb2) (w 0x1d6449d80a88003 0x36ac5b240a58bca 0x105c3d182e919b6 0x1ad43a180a50f42)) (q (w 0xf642f287b50d62 0x24e43d2802709d2 0x843d9875712a6 0x1ebc29b80390afa) (w 0x1d6400587bb0006 0x406384370bba 0xcec6b68dbe8003 0x19243678a2703ea))) (q (q (w 0x29600883cf0ad2 0x168c6f48bb516c9 0x287c2698dc50582 0x1ad42f2893b0002) (w 0x1e943d984e90ace 0xc3d785370042 0x1ef43da857d0eb2 0x24e401c8027014a)) (q (w 0x1d5c4a9800b0f76 0x621b83d90bba 0x24ec4c68c391529 0x2a423480008153) (w 0x1eec3d780a50f7a 0xe41ec800b086e 0x17743ac80270006 0x23ec28a88608003))))))) (q (q (q (q (q (q (w 0x421b84be804f 0x79427d40018006 0xe2e785bb14c2 0xb146e281bd14e9) (w 0x1d6449d87610ce2 0x179c22086088073 0x2a600588be814b 0x1dec08e40e391a2)) (q (w 0x179457f40f58dba 0x6f619684e28237 0x13e40a2834b037d 0x320463d84cd0baa) (w 0x7962768ba6837f 0x7b6005806d1181 0x6c2110c0390bb9 0x8de1ba8a051c16))) (q (q (w 0x8da14ac2bd1159 0xfb211bc271045e 0x3324534800f06ce 0x1b6c0bd42978b82) (w 0x4490417b8d92 0x111c49042ab886a 0x21217bc2ab11da 0xfe422a845d0242)) (q (w 0x24cc1c580411bee 0x24e44a9899915c6 0x1d643ab875f131a 0x133400c85dd10fa) (w 0x13a42eb82f7004e 0x2484492849707b2 0x48612c82ab11da 0x2b8c27584731005)))) (q (q (q (w 0x23b43ab893912a6 0x48448385dd0556 0x2692090c921124a 0x2b343ab890709da) (w 0x225c17485dd098e 0x248449284970242 0x2a7a090c2ab11da 0x37b4227865b0382)) (q (w 0xbde12c88410e5e 0x17743ab84f11005 0xc5e15588ed1242 0x13b4021432f9abe) (w 0x3341128b8d196e 0x184c14783908087 0xbfc0ce40cd9082 0x33409f814105ee))) (q (q (w 0x177c0638b26819b 0x225c4018499019a 0xaac4768841062e 0xcbc09087bb1242) (w 0x24e435c840c819b 0x2f2c19a85dd0eae 0x844013850f120e 0x248409080cd10c2)) (q (w 0x9e15588ed07b2 0x9e013843b0f75 0x237401384311195 0x3272066c7bb084a) (w 0x380c11785fd07c6 0x175c49880e90362 0x6bc1c484cd1082 0x67621887ba8243))))) (q (q (q (q (w 0x28e2108c4f11965 0x249c3f942258452 0xd845c1869c851f 0xaae6f08495091e) (w 0x38ea17bc4f10fd1 0x2b9c12e42ff892e 0x83a18bc6c11272 0x12744e2420f842a)) (q (w 0xbbc24f8174842b 0xce62f287e9065f 0x2fdc4e28bd30f09 0xce622f83388677) (w 0x348a1a5c45f1ba5 0xd6e3a083610a76 0x125c38184eb1301 0xdc609f8cbc86bf))) (q (q (w 0x21ea1c5c4791b89 0x10aa1c8c1251e26 0x21b4092887b0002 0x21aa1d1c86f0dd6) (w 0x21f41d1887f0672 0x16542ee43398b22 0x21b4326887d0bca 0x49443d83390836)) (q (w 0x21ea19cc7a110fe 0x235c5b98125163a 0x5a419c84e90c42 0x50465a876a8747) (w 0x2dcc1d187c7005a 0x235c54f85c30462 0x18842eb84e9101a 0x1e82016c1690672)))) (q (q (q (w 0xb40d6837116ee 0xb60b48339101a 0x1e8211ec3410479 0x5e412c802d13c6) (w 0xf5c62b863e805b 0xb478643718b7a 0x37ea1d1c12510f6 0x15a402b8649109a)) (q (w 0x6c4530866887c3 0x209c266838907db 0x1cc42f18dea87e3 0x103424684950c7e) (w 0xfc443583d908be 0x1d5c4c6893906e2 0xcd443785dd0eb2 0xe442b48bcb07c2))) (q (q (w 0x175c43a880d1976 0x21f4436802d0672 0x1334092887b0c9a 0xdc623883a310e2) (w 0xe460928df310f5 0x15c3248715144d 0xe461c888790ad2 0x45c08a80cb01ed)) (q (w 0x115c34386fb0736 0x31e460f8d1b0d56 0x80c0fb8bd70982 0x1b6c3488999040a) (w 0x12643b0875f16ca 0x21f41c8886f0bba 0x21ac20c886d0c9a 0x211c0d9886710ea)))))) (q (q (q (q (q (w 0x306a07bc12510f6 0x124c5eb86d9042a 0x187c08985a0822b 0x45443e86430a8e) (w 0x7dc15788790ad2 0xc2c18381f5040a 0x1b6c4c6893b1332 0x21d43b087590ebe)) (q (w 0x49443d81b310ce 0x1fa407b88470bba 0xb41b882dd01f2 0x44e092887b0672) (w 0x408bc47110d9 0x1fa407b811310de 0xb74092887b01f2 0xb619c802d06e2))) (q (q (w 0x306a07bc5431919 0x2f7c37d41138e46 0x306c08a83b7093a 0x266464786d90926) (w 0x1d7c36d898d1276 0x117c2ee87610eb2 0x219c43a859110fa 0x21bc092887b0afa)) (q (w 0x21ec016839509b2 0x1e82016c7e9024a 0x1312016c02d12de 0x119416181158256) (w 0x12f41bc86048257 0xb94331421588c6 0xdc624b89728673 0xe460928cb310f5)))) (q (q (q (w 0x21bc01682f710c9 0x10b4016c1170722 0x4210886c822f 0x49443d811710d6) (w 0x1f3a016c7a1005a 0x9d208bc8cf185a 0x862092c38707b6 0xbc468d84c3036e)) (q (w 0x4742398bb91442 0x1d7c36d89531332 0xbbc5b287610eae 0x18ec14585a08433) (w 0x2fd4257856f078a 0x14fc597846f08f6 0xbde2f988211cf2 0x2fd21c8c6f111a5))) (q (q (w 0x31ca1cac46f08f6 0x1184465439b899a 0x16dc13d81228747 0x2a603680a887c3) (w 0x5ee338817b14e9 0xb21f8c4b31735 0x9ec68a42db85b6 0x9c46543f58452)) (q (w 0x117c1fc440591ba 0x104e24b868e8813 0xadc0f080410139 0x26c0518175058a) (w 0x1794373898112fe 0xf6424b84130d76 0x2c463409d88be 0x17a451e41e180da))))) (q (q (q (q (w 0xdfc37142c5856e 0x19ec30584d70843 0x28c650893b1756 0x177433085a90eb2) (w 0x10ae10f845f054a 0x247221ec3970989 0x37c096443f83c2 0x43d5444781c2)) (q (w 0x4466444d8f52 0x43e6444f91be 0x469344518f9e 0x11c136445597ea) (w 0x4460445b8092 0x275429d445d91a6 0x1f321bcc379077a 0x36021dec45f08ca))) (q (q (w 0x7b4469446d88a6 0x11c630a88ce88df 0x19d2239c0a911a1 0xb415e8d3b0a5e) (w 0x263449d82a888f7 0x1b5424784950a66 0x8145c3899b0cea 0x101223ec45f07b2)) (q (w 0x6a090c1210846 0xf43f944a1900e 0x1ef401e8798894b 0x130e0168433097b) (w 0x130c265c70d0f51 0x32a46bd88048987 0xc846a3871f0efe 0xa0c63a858f09be)))) (q (q (q (w 0x13346c184150ab2 0x6401682bd08be 0x1ef45388d7a89b3 0x360c20a855909b2) (w 0x6401682bd099a 0x12f401644d988be 0x48426680191b06 0x109c25288de897b)) (q (w 0x360c26184d9097a 0x640168121099a 0x17e41f5874a8243 0x53c0478dac87d7) (w 0x33d42a78a0707da 0xfac00d83291902 0x64266803b104e 0x155469d403b8462))) (q (q (w 0xef42a48cfc811f 0x14bc0e881cf021e 0xfae34584c083a3 0x4bc0e3810f077a) (w 0x23c0e884e10392 0x234194848917b2 0xaf42668091052e 0x194c004842f080a)) (q (w 0x6401684bb0242 0x19741b1808e811b 0x171c2ff81a9034a 0x105400c85cb011a) (w 0x194c0048231099a 0x1972046c4bb0242 0x2341b58367054e 0x172c3fd812d0076))))))))) (q (q (q (q (q (q (q (q (w 0x108c0908011099a 0x117c23d879e8077 0x23e41383ec811b 0x10140a5808d0f51) (w 0x343c21181bd0f6e 0x48401d843b085e 0x4a201dc019099a 0x3b6401d808d8846)) (q (w 0x2baa01dc42f0876 0x3d43f840918b56 0x10ec01d896a821f 0x4864a982a28077) (w 0xd4469583d10c21 0x205427d8ecb0756 0x5a414080110b96 0x170c5898e468297))) (q (q (w 0x2c5c19983c2834b 0x15ec1b181a50436 0x170c5a58e470c5e 0x442798152834b) (w 0xc7c0448b1302a7 0x6946d0818f1456 0x10bc0b48b4b0c5e 0x2421a843b0b96)) (q (w 0x170c72384230132 0x54a0d2c2810296 0x2240e081e7035a 0x2c5c1ae8611032a) (w 0x694500834306a2 0x2640a585c31c8e 0x2421d84350846 0xec0b482810022)))) (q (q (q (w 0x12ec76740999db2 0x2124289888a8297 0x54e01d88930132 0x8fa0d2c2c10d59) (w 0x2c3e740918122 0x1a5438f41a98f9a 0x126415e845f1836 0xa0c04c879e835b)) (q (w 0x144c46841c982a6 0xec54e81c883a3 0x7260a98283059e 0x2c47d82bd08f9) (w 0x144c468842f117e 0x79e01d82cf0846 0x86e428843b00e9 0x1f9c67e893d1951))) (q (q (w 0x14c4217884f08be 0x2154428821b10c2 0x26401d823503ce 0x1eaa0f3c423059e) (w 0x2c577421b8876 0x10bc10d8ac50ca6 0x48a11fc02d1dde 0x144c22f83d91d02)) (q (w 0x1c7c26e42818b96 0xa5e22f8951131a 0x144c14b80950501 0x10bc5774281804e) (w 0x3bbc0088c330502 0xb4777823f03a2 0xec0e4842303ce 0xb3c21a81530132))))) (q (q (q (q (w 0x2384289885282a7 0x26421a82cf02a6 0x35943e440998076 0x260048ed882a7) (w 0x10bc21181290809 0x72676c8c750506 0x31d414184230f55 0x6b43cc41d19db2)) (q (w 0x176c3cf87af12ca 0x2b140168b090076 0x3b6463a82830012 0x3592004c1d10392) (w 0x17943238b0917b2 0x24325842f080a 0x125c3d5403b8132 0x1f3405e8b84835b))) (q (q (w 0x6b416e8095183a 0x2c2413a81231686 0x10ec2e5803b0452 0x243258423080a) (w 0x3b6413e842f0132 0x1d5405e87ce835b 0x31c04a80890e12 0x2f6460d408988be)) (q (w 0xabc5ad87771332 0x72622f822904a2 0x2241d28bd91da1 0x8a422f81c9012a) (w 0x101401d81ad0996 0x2c2413e8423085e 0x24323864b1db2 0x1046fb403b8132)))) (q (q (q (w 0x1c0c1fc840f0083 0x22622f803d07b2 0x2220d6c9f90f55 0x24e44d0821b092e) (w 0x117c304876f0eea 0x10142f282bd0996 0x243258b090846 0x10bc01d802d0132)) (q (w 0x26400486470446 0xee10f84f68013 0x2260058951004d 0x271204cc0a50255) (w 0x123c1ef412b8536 0x241cf87988393 0x754069400988be 0x90401f80d681a7))) (q (q (w 0x1b243388cdf1546 0x1fca06bc21f05d2 0x372c4a841d18016 0x1dfc15e898d194a) (w 0x964440875312aa 0x1eea0f3c45f07b2 0xe4c1f781290012 0x108c21d87ab1612)) (q (w 0x31c0aa89768013 0xeb211fccdf1546 0x11fc29d40c98192 0x25ec39f819903ee) (w 0x11041c083a10d6a 0x2ebc30387250c4e 0x5ec3bc878516b6 0x87c12c88810bca)))))) (q (q (q (q (q (w 0x7a43cc4199857a 0x180417481988503 0xa0e320879a8333 0x154a046c43b0119) (w 0x387c43042978026 0xa8e16187ce8537 0xa5a153c1f504c1 0x108c4284297802e)) (q (w 0xac61588de68653 0xb2119c2330941 0x1dec4a14287850e 0xce2199c2ef023a) (w 0x2c3c013433985be 0x126461d43518016 0x7600e802c86bb 0x37ac30284d30551))) (q (q (w 0xaa61ec893b131a 0xaa42d581e504bd 0x2240218cb7004a 0x1d84364845f0696) (w 0x1d5c49c8759131a 0x2e0401640438bba 0xaa6000884e83cb 0x862089c49f0225)) (q (w 0xe2c6f44219893e 0x10a4154885e86c7 0x10d442f42a9886a 0x306060802c86cf) (w 0xdae300829b057a 0xe2e2b88cf30c6d 0x123c24a81b90255 0x307c51b810703ae)))) (q (q (q (w 0x1c7c3468307061a 0x119433586bd0daa 0x17340914107857a 0x318c65880c71092) (w 0x6e605a802c8257 0x307a1cfc2bd0cc1 0x2d43e2829b0132 0x1ddc494839f005a)) (q (w 0x283436d89390e3e 0x22438386ff131a 0x218442583d908be 0x2d604a800910ae) (w 0x1a34262837b0211 0x41c33586bd0e3e 0xdac05b87c508ca 0x212c05a884f137e))) (q (q (w 0x2d604a886110b2 0x2d605a842710a1 0x1e7a05bca770059 0x8b401640b5816a) (w 0x179c22b8a08820f 0xfac0da8d7c8213 0x6ac15e86731336 0xe7c1ec8c63019e)) (q (w 0x32c452041ab88be 0xb41ec845f0256 0x6ac546412b951a 0x4ac42588590932) (w 0x2d421188510fce 0x1b446140b590c2 0x6d470c412b9226 0xae423c830d15d6))))) (q (q (q (q (w 0x8b6168802c8357 0xb209ec13d0059 0x94c016424f849e 0x9d613a802c84a7) (w 0xb2128c2510059 0x2ec016427d84fa 0x95612a802c8177 0xb212bc2570059)) (q (w 0x2b401640bd817a 0x2ae055802c815b 0xb2058c0b10059 0x30c01640b98172) (w 0xa16142802c8187 0xb20a1c1430059 0x9ec016427984f2 0x8a6114802c84f7))) (q (q (w 0xb2115c22b0059 0xb3401642cb8596 0x5160a2802c859b 0xa4a0a4c1490059) (w 0x8d41484293846a 0x53e11a814e8523 0xb2126c24d0059 0xb4c01642d185aa)) (q (w 0xb56558802c85a7 0xb21b5cab90059 0x2ca4016437b958a 0xeb6588802c874b) (w 0xb21e1cac10059 0x29b401643d18e1e 0xfb65a3802c87bf 0xb21fccb590059)))) (q (q (q (w 0x2ccc0164415969e 0x11e637b802c8883 0xb223dcc350059 0x32fc016438f871e) (w 0x11fe37a802c88fb 0xb2244c7e30059 0x8d4664448f9a96 0x1296692802c8943)) (q (w 0xb225eca790059 0x272401644c38a02 0xb8e171802c89a7 0xb226ccda50059) (w 0x26c40164387870e 0x13ae486802c89bb 0xb2276c9150059 0x38e401644f38dd2))) (q (q (w 0x105e20b802c89ef 0xb2280cba50059 0x3a0c01645139b4e 0x1476592802c8a33) (w 0xb2291ce930059 0x34b4016452b9396 0x14ee5f1802c8a5b 0xb22a4c9ed0059)) (q (w 0x199c016454f9df2 0x155e417802c8aa7 0xb21bec23506f9 0x8d403a455b8bda) (w 0x8d66e3802c80eb 0xb22b0c9cd0059 0x49c01641238246 0x57e0af802c824f))))))) (q (q (q (q (q (q (w 0xb200cc0190059 0x89401641bf837e 0x496092802c844b 0xb21fac3f50059) (w 0xe6c01643e187c2 0x232400488c0805b 0x159674d89228737 0x275a0dec4cd0379)) (q (w 0x3aa2b3c0a30266 0x14143d840eb80da 0x7460e887f08ad7 0x15ee1cd800b11a5) (w 0xb2e11582cb04a9 0x9d20d2c2b50349 0x24ec04842b584f6 0x141448d409193d6))) (q (q (w 0x17e425886348b07 0x76c2ee45918ba2 0x9e00580268b27 0x1212228c4510fb9) (w 0x38b2242c9eb131a 0x19c45d18a750672 0xfcc6a345958146 0x166e22f839f057a)) (q (w 0x167e16881b904a1 0x168600c850f11a5 0x8642ee45a393ee 0x227446f88cf0b5b) (w 0x227c41088d50aae 0x1f402687548b83 0x464295805f01de 0x170446e82a30372)))) (q (q (q (w 0x23643c783d300ce 0x27dc0fa82050406 0x27da026c2af0862 0xb9c443405f96ca) (w 0x237202fc5a300be 0x19bc29681b90546 0x1f6157847d0986 0x1f4428804d00bd)) (q (w 0x33c44fb404d8fe6 0x19bc0a28cd5009a 0x145c46c405f8986 0x286c026828e80fb) (w 0x1684443404d93ee 0x27dc02f8851009a 0x130424a8098809b 0x2144429829b0f8a))) (q (q (w 0xb1c232866a80bf 0x3be06882608133 0x91204cc0991891 0xa5c250831d0782) (w 0x91619580d507ca 0x986469850f10a1 0x1eac2ee80870ebd 0x19ec04a846c810f)) (q (w 0xa3e19582bd096a 0xec420c8431010d 0xf941f18296810f 0x10a4043823a852f) (w 0x8ee214823a810f 0xa3e338893b051d 0xa6e2ee87610eb2 0xd5c024804704ed))))) (q (q (q (q (w 0x15602a85848763 0xf062a1814909cd 0x1064236c4310f55 0x12861a1835688fb) (w 0x1e6225ac5b51741 0x8ec21884c38422 0xf8c122447d88fa 0x24ec62384e6848b)) (q (w 0xaf43ac812f07c7 0x114c19585dd0536 0x1eac03687bb0802 0x14a200c4310832) (w 0x982029c62f0526 0x32a40bf452b8032 0x1d7c4cc852b08a6 0x101c25284190032))) (q (q (w 0x1e8c2ee823b0802 0x29ea0bfc43108fa 0x10c43d1440189de 0x15bc25a440788fa) (w 0x14c2d2447d8752 0x139c2e181c11afe 0x383c1c4854309be 0x10bc218832b0346)) (q (w 0x14e20385d3010e 0xd5a02ac0550761 0x58402e81f300a2 0x6c40a78571041a) (w 0x1542e1822f149e 0x281c2e980870656 0x14620380d500a6 0x60c1ab808b04ed)))) (q (q (q (w 0xcac0a782370316 0x14c50385d3010e 0x144306840701aa 0xd22045c4310832) (w 0x61c149418b88fa 0xdd413b818b06ae 0x18340458a4f0b86 0x1064218832b00a2)) (q (w 0x281c2e98087085e 0x14620380d500a6 0xa4527818b06ad 0xcac028800d0066) (w 0x14c50380870832 0x23a028c40701aa 0x3540298051099a 0x1e5a028c403080e))) (q (q (w 0x902029c7bb1556 0x1d5c3388939053e 0x14a045c5dd0ec2 0x10c405787ab092e) (w 0x144363853f0832 0xcac26f823b07de 0x293c01984310ece 0x1d6414788dc80a7)) (q (w 0xcd42ee808b0ec2 0x53c029805d06ae 0xcc363853f0a86 0xfbc52784df025e) (w 0x25411d80870656 0x14e20c80510806 0x2372045cbd9125d 0x19c415f84030536)))))) (q (q (q (q (q (w 0x4bc20c85dd0ec2 0x14c26d817f0656 0x35fc15d814e811f 0x25242ac82dd018e) (w 0x23c24b86250c52 0x24e44a982410b56 0x17743b087570ce2 0x14c04a8407010e)) (q (w 0x1443638033025e 0x152019c23b07de 0x2bc314831f05ba 0x2643ab879712a6) (w 0x170c2da80950bba 0x14c20380870bca 0xcac0198d550f76 0x8ec20c87ab092e))) (q (q (w 0x14621880510f7a 0x14405f80990f2d 0x25411d84310f76 0xce19580331aaa) (w 0x1d5c49c8a7b04c1 0xeac4a686c70bba 0xac1ab83350752 0x51c2a180e9001a)) (q (w 0x16f41eb8297048a 0x293c26f8b050b6e 0xfbc0198d011b02 0x21c20c832b01aa) (w 0xae203817f0476 0xebc2ac8c910f75 0xd5c36384b7008a 0x15419f82dd140e)))) (q (q (q (w 0xf9414b853f063a 0x137c582854f0b6e 0x3541f78d011b02 0x5fc04384290862) (w 0xac114832b0782 0x17ba019c419080e 0x14fc6aa84df049a 0xcc015817f0656)) (q (w 0x281c04586c6808b 0xb0419d405185ba 0x1f5417f84971bb2 0x119423182a30fae) (w 0x17940888dc508ae 0x174c26f86c70a5e 0x254c3ac893b0b6a 0x49a029c5dd0eae))) (q (q (w 0x254c028805300aa 0x3541f785dd0eae 0x8a419583c1010e 0xcc06084190032) (w 0x101c015823b0f4a 0x2592015c045033a 0x236a019c02b07de 0x10c43dc40459cc6)) (q (w 0x24ec4cc805e80a3 0x1d843ac875f0db6 0x218405a885f0bba 0xd8a029c8531096) (w 0x1b6c18387591276 0x331202ac5dd0ec2 0x52412a405f8c92 0x124422b84c0810f))))) (q (q (q (q (w 0x23e24f82f08117 0x214a04cc5ad0fcd 0x108c42f40d5883a 0x5fe2e482828223) (w 0x11220c3cb8d1d65 0x67642f818b816a 0x4420f9c6010a16 0x7cc01388510a16)) (q (w 0x1542088c481109e 0x217c0c581f38c96 0x44442e8a190bba 0x2184038892e8317) (w 0x217a038c18b0f02 0x7cc42c884b0132 0x266088885d00e2 0x264429853d19d1))) (q (q (w 0x21740c586d700e2 0x306c43040718222 0x1d7c4cc886319fe 0x120442780710bba) (w 0x384204cc4e9077e 0x256c25984b10a96 0x217c05a817f029a 0x218c24088090132)) (q (w 0x26606a807180e2 0x264428800106cd 0x1204427807110a6 0x2461d885e80e3) (w 0x266240884f08be 0x214a088c59b1891 0x214401380010132 0x1204427800910be)))) (q (q (q (w 0xf9c07e8a2282ff 0x18b42a68e110362 0x2432a85a71976 0x2a1426a84cd14fe) (w 0x2cfc66181ef1012 0x3f6038885702fe 0xd142c7810d1c21 0x1f1426a8a8501fa)) (q (w 0x213c404885315a6 0x2cfc66181ef0902 0x215c2668a7f02fe 0x264430872300e2) (w 0x1074429800910be 0x1c6038885702fe 0xd6a04cc4250f3d 0x16bc1fd40fd872e))) (q (q (w 0x214a050c0a1198e 0x2144038800107ee 0x674240884f0132 0x1c62408099029a) (w 0x252a086c957004d 0x165201fca83007e 0x87c3b087591756 0x5fe15e839f0bba)) (q (w 0x9520c5c1e7004d 0x266408f419d87fe 0x214408fc5dd0ebe 0x1c603884530132) (w 0x217c05a800b0651 0x1c6240884f00e2 0x79e03882a910a5 0x214c0f3841d10a1)))))))) (q (q (q (q (q (q (q (w 0x135c33d407180e2 0x117c15e8cfd1a8e 0xe2c54241e79276 0x7be1e4854513de) (w 0x241fe41f39c22 0x8ee0388080846f 0x1d1432185f303e5 0x8ea0f9c5d11012)) (q (w 0x1c8c60d848d0c7a 0x108c42f85ad10c6 0x21644258481109e 0x12c431e80808477) (w 0x218c11d886103e6 0x108c42f87e70b5a 0x354038884b10b2 0x318411b885e8103))) (q (q (w 0x20442e807110aa 0x1c4154885080e3 0x24cc24a80428103 0x2243ab89391856) (w 0x9c2ee8759131a 0x117c08f885e8087 0x9c0408853016a 0x213c0388851029a)) (q (w 0x10e442f40718902 0x2c20580530002 0x1204427802708d2 0x14e3cf80710f8a) (w 0x14e029809910a1 0x7fa038c1e91001 0x7744a5869b05ca 0x1610f80050106)))) (q (q (q (w 0x1b044a98e971505 0x117c744408185e6 0x9c00083d90f5a 0x1f0406f87668133) (w 0xd3c00c89fc816b 0x47e3ed826e81ab 0x367a0a6c57d01a9 0x3d40fa82af0ac2)) (q (w 0x1e6404c87a91416 0x9e420b8169018e 0xbf204cc019097e 0x2643db802b8056) (w 0xabc15241dd8f76 0x3b417e87ad0a26 0x2640ee87a90002 0x1ef43dd85e5029a))) (q (q (w 0x26403681288133 0xb8c05a40998816 0x6425f8279082e 0x1eaa05ac2290056) (w 0x1e620a6c001083a 0x5360a687ad0226 0x1edc0eec4e90055 0x1eaa0f4c14d0f52)) (q (w 0x7a42c98099016a 0x1e943db814d0f52 0x3c4204cc62105ba 0x15f44fe834f02de) (w 0x14a04cc6210132 0x4443d640b58a26 0xd6466787a9089a 0x3c4426681690282))))) (q (q (q (q (w 0x15f44fe80d5069e 0x1e7404c87bd140e 0x4f4157844081ab 0x12fc45682790e26) (w 0x6420a6c2950032 0x383c735826506aa 0x3b417e8e2b0282 0x281c17c82dd029a)) (q (w 0x1edc04c87bd0f3a 0xba40ed409981aa 0x2212076c5dd01ab 0x2b3c541414d984a) (w 0xef41d187de82df 0x7ce4bc888483d3 0x7fe466800b11bd 0x1d6211bc59b1199))) (q (q (w 0x32842ee85a915d2 0x221400088868477 0x121436a42419112 0xe3c30680b6848b) (w 0x89e11385dc816f 0xbdc46f82af115d 0x1fcc10d88db0c9e 0x13413d8886849b)) (q (w 0x9960fa8b6684c3 0xe541e287f30b4a 0x14fc46f824d19d2 0x86c46d864f05ee) (w 0x1d8436d8114849b 0x1d7c4cc87591276 0x6945da8bee822b 0x22c35a836100aa)))) (q (q (q (w 0x1d8436d85e50772 0x1d7c4cc875712a6 0x65c02940558bba 0x6962e18250832f) (w 0x94a0a2c14500a5 0x9a13bc0ab020e 0x146c45e42838696 0xa4e26588c8851f)) (q (w 0x24a02dc05b00a5 0x119430540938452 0x64c0294295858e 0x1b240698a828327) (w 0xa5e0aa809e81a7 0xa6e31b89e11615 0xa7e06e827b07f1 0x326c01f80230519))) (q (q (w 0xf7c0b0811e851b 0x8a423c81e50052 0x2002014c14304f2 0x43c6411f8002) (w 0x1fe2151c78f0f2a 0x14c28780730032 0x643fb40739002 0x142c28882a98ff2)) (q (w 0xafe28687f88577 0xaee15d84231001 0x1fcc0e880eb0209 0x321a082c8030576) (w 0x1cc15dc5cd04fa 0x1ce40181050ffe 0x4f42678a810361 0x105c1ef82d50a26)))))) (q (q (q (q (q (w 0x1fbc06f83e9082a 0x1cc13c87c10052 0x200407587f30bb2 0x1f9408287ff0576) (w 0x1d8a014c2291006 0x29fc65d8f090466 0x173c26687c7166a 0x20444958b2d137a)) (q (w 0x3ae2f9870a80e7 0x2cb44de8d0f00e5 0x1b42f540739256 0x2e0c6224105910e) (w 0xae615c89db138a 0xaee24384771c01 0x1fc2163c5ad0fdd 0xc62171c8bd0b5a))) (q (q (w 0x22c5fb42f18022 0x10bc3b9408b97a2 0xd941b4836f00da 0x1d52179c72f0022) (w 0x1d92179c2f30832 0x1c6c16342f78a0e 0x166421188b3061e 0xd94397836f05e6)) (q (w 0xbda163c01106d2 0xbc44c8872b179a 0x4b421188b3063e 0xd941b782f30b32) (w 0xbde397801106d2 0x1664163841d0ed1 0xbdc3a3872f05e6 0x441b7836506d2)))) (q (q (q (w 0x4ae013812a858f 0x15ea046c42f0119 0x9ec04942f388de 0xbde20980268127) (w 0x9a187c581004d 0xcc2ab43199836 0xca63478026863b 0x376a092c27b0249)) (q (w 0x24411433b8a3e 0xd2615e855a867f 0x242010c021004d 0x2740134091857a) (w 0x1e0998006813b 0x8a412c8a251151 0x84e10980528267 0x14a09fc13f00a5))) (q (q (w 0x604029413d827a 0x83610680528303 0x14a0c2c18500a5 0x1a4029406580ca) (w 0x1ae035805280d3 0x14a030c06100a5 0x50c029405d80ba 0x9fe13f80528287)) (q (w 0x14a13cc27900a5 0x58c029416182c2 0x5960b2805282c7 0x14a0b5c16b00a5) (w 0x504029416982d2 0x51e0a380528283 0x14a031c06300a5 0x60c02941898312))))) (q (q (q (q (w 0x59e0b380528307 0x14a142c28500a5 0x63c0294287850e 0x6360c68052831f) (w 0x14a0cac19500a5 0x5e40b940538322 0x5460bc815082e7 0x138a0a7c179029d)) (q (w 0x174c3634179828a 0x17742d5819e8323 0x5e4395407f80fe 0x1d9417885070a1e) (w 0x4b418f831b1bfe 0x141c088872a82f3 0xc6c6ff8765058e 0x5e60bc812d063e))) (q (q (w 0x5e60bc84310e59 0x8d20b9c1eb02e5 0x1fba0cfc22904f6 0x5e43a385e5065e) (w 0x5e63b482c70022 0x5e40f5c64508a9 0xda41b783650862 0x7ac3b441798022)) (q (w 0x10c4396817908be 0xda41b78365058e 0x79c3ac41798022 0x5e421d88b283d7) (w 0x62c161895482f3 0x4418d84f88317 0x1d1c18f812d0ad2 0x5e60bc8766825b)))) (q (q (q (w 0x452096c5cf0259 0xe5c3ac893b014a 0x2963af8999098a 0x4b43a341159876) (w 0xb1e0358194825b 0xbc613f806b0325 0x3e4133813f0325 0x36ea031c063047a)) (q (w 0x5e209fc5d904fe 0x8340d8423d82ce 0x117c67e42678426 0x14cc29883268637) (w 0xd2e0b48194863f 0x1aaa189c6430625 0x2322085c10b0946 0x1ea21aac8db0aca))) (q (q (w 0xbca1abc7bb00da 0xd66205807500da 0x9cc16e85c3042d 0x5a41dd80c704da) (w 0x85e4a989390bae 0x5e21b1c0230275 0x5e2057c0bf015e 0xd9606d80bf81b2)) (q (w 0xd0e1a1816b0971 0xcc21b3c14307e9 0x95a198c4cd028e 0xfb21b4c0b90286) (w 0x5dc0c9436f84f6 0xd1c0ca4177832e 0x6c21a3c26d04e6 0x281c117826d02c2))))))) (q (q (q (w 0x84c0cb422f9152 0xd44161870086eb 0x48609087568713 0x341a1cac1450979) (w 0x16c030817901b2 0x23b409085dc8747 0x10ec475840b08e2 0x173c0d284fe8243)) (q (w 0x55c19a88e3050a 0x2b7c18b815502ba 0x1d5c36487f501a2 0x23bc17285dd0ec2) (w 0x55e21d88eb0242 0x57613d822904a1 0x55e0ae81571111 0x22f43e88c4b06a1))) (q (q (w 0x23ac04a80bb0372 0x71c07c415d8876 0x19fc0b482f104de 0x23bc2e9843b11d6) (w 0x5740ab83950242 0xbac272822904f6 0xc5e21d88eb0fea 0xc5c44482e51159)) (w 0x23ac0ae8157055e 0x1578876 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123703179010133),(1,77078282337941328869294242),(2,6287809451249984112778050709659667),(3,51509734987502575441508606129801043986),(4,2040039),(5,16979255381),(8,163),(9,119860593524869),(10,1531274456545263635),(11,119860593524871),(12,127008962437172),(13,119860593524883),(14,527425932572828993108897931316),(16,544997133670604885),(19,8322211925),(20,100613635866654),(21,1085493968328917113),(22,1085494519158644788),(24,1585329197751640141),(25,16175112405),(26,9335160511064878801074),(28,13909417057452846129197),(29,1387177408398270484),(30,572025878662783007),(31,1396149973036736519),(32,25692293347692855668432917),(33,164712784304815400008827147735835892482052),(34,1117010363385913439),(37,567659611995583294888358254587283363242066),(38,8449572657244570042420),(40,16644743288),(41,792724804889280552),(42,314474553374939047715848863761),(43,1148550411634614491),(44,572017631654445087),(45,84121834545192),(46,9195020328),(47,1148550411231813822),(48,84121834528808),(49,631419243434586924873782698024),(50,84122371432488),(52,9731907624),(53,10268778536),(54,139102516093015),(55,8781690611767021191318),(56,1116962534630023223),(57,9408979020251206197302),(58,1139537709519003701),(59,13825794191),(60,123625283051928447866822660),(62,1080981566433968169),(63,563016481122983972),(64,15237582629110666403887),(66,63477574011718552836208387439154806860),(67,8449455560357066211380),(68,1531277205459083284),(69,4259921471596003737765284261618336664658493484),(70,2072825),(71,1720444883153936415),(72,1878069771338424340),(73,1040432129505288244),(75,7896165820435117408342),(76,860288144343277689),(78,38387305919405101037404213),(79,11437990184798850048038),(80,6896781913686355331722377494437917),(82,113945870621598623935774780),(84,1139536058171293783),(85,84122639949876),(86,86321663205428),(87,117108525670534),(88,117107988783156),(89,1842034377115516977),(90,1031427681042202664),(91,75263528333258758529654836),(92,84122639835188),(93,117108257234996),(94,86321663090740),(95,824242854582861956),(96,117108525670452),(97,117107988668468),(98,131956832239737),(100,17613609726801645236845384620470099972),(102,2064508),(105,589386673847065438610858651662851745652776),(106,113945944534679554886131765),(107,1072094460589134899425434697758),(113,1139536064413335652),(116,1108018014988288207),(117,1153061709319610556),(118,38388007003774538119307317),(119,3210012722242150252575),(120,1121528258879160416),(122,572025877991751711),(123,9445818459158669033645),(124,140200551833772),(125,77078356138405333248000157),(126,4549869270469426273826185337488237960370864172),(127,66498963579883003948712076),(129,2271892346101135253292024943034417),(130,1139528365683712054),(131,12013690932),(132,563003286044237884),(133,171519927126141472606626950686331178958892),(134,572004987136368669),(135,7821991513130841833532),(136,8449171802239359688757),(137,4686036011202611159071),(138,113945870729686114504294460),(139,129665559258870089339551829),(141,14020097521898996146268),(142,175930383761439),(143,1117016408485175326),(144,1008890437694128215),(145,9076626847211917049908),(146,74357387370869998001766452),(147,117107988676660),(148,139102583947416),(149,68177841971287),(150,1040411787265081470),(153,9408668240540165390388),(155,1387164214124494893),(156,7181353014),(157,10773348923201055662084),(158,95118829191208),(159,7932924208294592192552),(160,125905692565544),(161,90718635196456),(162,125905154768936),(163,125905155432488),(164,125905692565556),(165,136904298643510),(166,9298113876332685008950),(167,774709854475821097),(168,1026915284114505769),(169,55011880739633654970171446),(171,8264830448547263840303),(172,9076838540034977226887),(173,1824013929413140486),(174,8264830477684926242868),(175,8449568153646620778548),(176,100617059360808),(177,96218475716648),(178,127005338427432),(179,100616522227752),(180,127005875298344),(181,127004801294376),(183,11438116300979431710758),(184,1139547059529613432),(185,860287595594170409),(186,4686022487209388245054),(187,69520023849405603923410984),(188,9798992004),(189,15975159623998408925225),(191,2535600813986189848000245692538920),(192,97317987590184),(193,101716034101288),(194,101716705206312),(195,4828533302233976554210969446897296326950977542),(196,101716705189928),(197,38388006895682650913808439),(198,6789194543930004275240),(199,828759099600830504),(200,135801967984724),(201,828753601908244520),(202,828759099600601128),(203,828759099466383400),(204,38388006963242140734758953),(205,9335169515514951745656),(206,841856052795360005665344487476),(207,959370087005102132),(208,1806001728584532012),(210,1022420481855356980),(211,945889557857643582124173484114),(212,1139528367697264668),(213,114859760166774358537576493),(214,14362280022),(215,132506655170765),(216,102266259734690),(220,86321931657268),(221,14020966716627682312237),(222,127008962281605),(223,596759038729724023150615117876),(228,1540284404982276118),(232,139102583947294),(236,113949781466451338357882935),(237,113945944534679554886189109),(238,1085484618386186343),(239,6490650879657268016648745268994077),(240,1139542655241158743),(241,1026906485068455964),(242,846777896961876020),(243,15385147562959034818613),(244,1135023664799686749),(245,13909408037062270689333),(246,1139537157682937943),(247,5192928284428645743150858201481373),(248,954848891298807869),(249,7822239228153448603702),(255,1144053407936053374),(256,1148550411634614448),(261,631419242512218195991316447394),(262,132503030849576),(263,1085469776657268881),(264,544988887064698911),(265,132503030833192),(266,114860939934234693262360653),(267,1022608294705032899583736995880),(268,113945944516667357480370207),(269,16711860310),(272,4686036011199792324653),(273,17047691390),(274,7932928714642998607924),(275,4612231004565539422268),(276,12282388532),(277,12550823988),(278,103915459944500),(279,77075810226505035684167720),(281,9076816011044274528403),(282,7859159753297231028276),(283,1032518768003116296376062582837),(285,4612231013362102345796),(286,824250550828695592),(287,767592648014341266779396300853),(288,7896161326732369723446),(290,11843224073220521369620),(291,77380661380303427321823394),(292,1008872843427373104),(293,631423775873361286408464285858),(294,9335137994716412035158),(295,846777896962129972),(296,846777896961998900),(297,828760198978109492),(298,846774597487591476),(299,846777896022474804),(304,8449572640197643255860),(305,8264686333359188009013),(306,97315302875167),(307,1085469776657268776),(308,1135007170179334231),(310,855785096552431766),(314,9076653869361651695668),(315,828752501658509364),(316,101717106917416),(317,101717107744820),(318,136901614297140),(319,101717107744808),(320,83571407249463),(321,1531277205459083332),(322,101715093651496),(323,136901613223976),(324,14906410425567597281333),(325,105016045478050),(326,6287846584011254749349645186727957),(327,1008922871139590228),(328,1116994424628510773),(329,14228062292),(330,14020088505352818434077),(331,11437990223832117076023),(332,1148557009375502524),(333,792359005804064224957440049357),(334,15385147559110341468186),(335,77076953924637605676392500),(337,9150598488138068394000),(338,4612235524108890841148),(339,797171222596337686),(340,824214813613129758),(341,1010265462141191375150966825026),(342,1148538315932745878),(344,2150187976193165593699170983927814),(345,1080990364876087324),(346,9076653868809882615860),(348,3925084980185476497829640486501333848859983903),(349,9335047910076594757686),(351,126451420831774),(354,563016480049291317),(355,828759099600740392),(356,307041168527758110209454997532),(357,842263300809064500),(358,139100906020916),(359,16712073328),(360,139100905775156),(361,139100905906228),(362,846777897297674292),(363,69820152100728444130148407),(364,819740898182479925),(365,9408969982263881269300),(369,67707667889930166877192258),(374,77380144767876675950280830),(376,824250002281013288),(377,1139537163924963430),(379,572010484829167636),(382,126459139260537),(383,14093884498192760496175),(384,9150157086440144248924),(385,122113314174700370147098665),(391,38387158345452511361024053),(392,32040223973969267557703684),(393,77078356138414129341022365),(394,11437936136655317950514),(396,1585320401457307733),(397,14020088505352818696245),(398,9408979020804116463668),(399,11954053171846933159940),(401,124830114095222515898785879),(403,1459221259950268420),(404,436900846740611092),(407,572024229395660831),(408,1040457422299242536),(409,4686036006804967096351),(411,262474421489161483201370275844),(412,1751958533391704108),(413,33853944789819433645621292),(415,77078319285472674971369662),(417,130857386958888),(418,1085494519158989007),(419,609122116668365387428021731368),(420,6789203543979815764029),(421,8523224525002375233576),(423,131956831617145),(425,1035951067181613097),(426,9372062999814012846200),(427,684615321202122836),(428,9334737114967692730421),(429,555403963680349886941672969790262272868396),(430,544988887400505375),(431,4686036001307006525525),(432,15053020595190753755202),(433,10773348923201055662101),(434,100615582834820),(435,7859137218253643218984),(436,6936804518167793008680),(437,851275997957562420),(438,9408974517204422500559),(439,76775866167856072209104948),(440,4686036011202611175479),(442,8892159400978202820648),(443,13909853890675929964594),(444,33853944789822183766851600),(445,140754199961652),(446,1139537705760907317),(450,9298240002969432629444),(451,1031424930250530868),(452,37782141979266043579965460),(453,633902378359595188228338614447),(455,1121500773101920308),(456,77078356138419077612617814),(457,2039892),(458,8449437548705657290792),(460,1387141674538803220),(461,116556286443604),(463,563000536660877332),(465,74355727132368820902109224),(466,846777894210412596),(467,6715317451105015078933),(470,9445872477611964604468),(475,1585335794821406800),(478,954848891298914397),(481,828760199582089268),(488,76169374120717993496444980),(493,824242854582845526),(494,1540298698364862486),(495,1139514621251829812),(496,7785350241959946649652),(497,126038966186406545745215548),(501,37782510954696407897251876),(504,9408956492909435781240),(505,126038965866607537734197269),(506,959367336950964276),(512,846789374361613980964590600231),(514,138552828133500),(516,12544348973407935283220),(528,4132561619850535206916),(533,309521583959895979665381580853),(542,1585320401524457551),(543,1080932088410931287),(544,1022420481855488052),(545,9445872508950931800237),(546,4021840605965778468868),(547,1080982120351064196),(549,9076816019291618295955),(550,1013427578130858105),(551,9371959417022582866041),(552,9150598488138068492316),(554,68010121097625910757654649),(556,1585320401255981085),(557,855785096552194183),(558,8486515701484524347494),(565,11437553313092724973609),(566,14363041878),(567,1139537163924217958),(568,1139533865389334624),(569,1139536064412590180),(573,64382089098034530724585524),(575,689132665597231156),(580,9408979020804116422708),(581,13909885432916423139383),(583,959351393092788276),(585,1585320401255964703),(592,1040445876286324871),(595,1396163716932083743),(606,828762947757178932),(609,684613670324068407),(611,8522967785733452652599),(613,16711843924),(615,15436906723),(617,1153060607525888052),(620,9076622339214444511284),(622,626473526762809309505466318900),(629,1139511321576022068),(630,9408663727593414115380),(632,1860039978256883743),(633,9445881522747390451764),(634,7674566190327676338225),(635,684629065969598492),(638,140204444623032),(640,57732997090154069860974644),(641,871587167801765679789666738270),(652,55617007907890002828402740),(654,9334881253798960111668),(657,55011622525754514354896924),(659,115759333264102050753159255),(660,12987327536356194443318),(666,309519165997544756919495245870),(667,1878069770868924493),(669,1139511871331786804),(676,631424381885793075820741197876),(681,77078356138428422992183348),(682,1135039063399170220),(687,6937217986827230880150140731670550),(688,959370087072161844),(691,4464494902046164852741),(693,126454038667365),(697,1026938370905743446),(698,1148544913740849359),(700,1080995317645303982),(705,1117024657037123685),(707,129757741351049),(710,9408979023553701355727),(712,1153061708313092311),(713,38388007003774538119364661),(714,71946615454890258442583377360760143893),(715,1080987063992188969),(716,9335034403677772824780),(717,15385615950514420883509),(718,1144040764491153529),(719,9334881261495541506100),(726,4686017988557764313119),(728,1878068121400131634),(729,1148550411634647175),(732,11363757328498919055401),(757,1139528367697477686),(760,1441220604396478512),(774,963853893275656326),(780,9408979020804250853538),(812,1751936540138848260),(815,1787965337157812228),(818,1823994134176776196),(821,15385147558008749203476),(822,175925887311889),(824,3547445),(825,436900847075967036),(830,12545173132139743846429),(831,1035953273654157408),(832,16644841592),(833,1819512527802261548),(843,9371513496330056687701),(844,3350821),(847,1387155418165714973),(849,262462330902642123870004674578),(851,1783483730447679532),(853,1819512527466643500),(854,1842030525603495980),(858,14942340130748496445506),(863,563016477566214180),(865,106397868842561390946910224),(866,3137847),(868,3547447),(871,9408924972110761820336),(872,38386973855492675073204244),(876,114860497212376374477234253),(877,3547457),(878,1720444885033213983),(883,4686035998008136097852),(886,572025878327296031),(888,1148557009375518910),(893,277330608654923736974124138512),(894,3318097),(898,9076816018191838306482),(908,1153054011127603376),(913,2891897),(914,1720444885033271351),(924,9408979020804720935127),(930,1148557009375387855),(932,1751958533391613983),(934,1004369243867357213),(935,68623870013699443234546637358607253548),(937,14093884498192760496183),(942,968375087236694163),(948,1008886589873487968),(952,1031445275242373267),(964,1148550411634647255),(965,1148557009375371469),(973,77380661434359819607441570),(978,67),(979,9150409303414520447096),(986,115465033918169381509677135),(991,77078356160951921304895650),(1004,7822243730107432730708),(1021,127008761110663),(1035,1080963974247661609),(1037,1139543212379906212),(1045,126459139006505),(1062,9445818464106740195533),(1088,1491011),(1108,77075810226508334890238102),(1109,767599902713074198861454958645),(1122,208915598770235),(1131,55617340012335922936791142),(1160,115460939060763134205345854),(1173,1080990366620917814),(1177,1540282755446382614),(1178,1396172513025081391),(1179,1720444882952806462),(1180,3383639),(1181,3416445),(1183,4686036004055785652309),(1184,130857387319462),(1188,1540282755446104086),(1189,1396149973036736534),(1190,77078245444448234050519202),(1193,3383679),(1198,8744711522236567945300),(1200,10268639316),(1202,983124),(1203,136349710483552),(1204,10268639328),(1206,983136),(1210,4686035991410394767380),(1215,3579091739247999860758),(1216,4686036005155297280085),(1218,123155570753620),(1219,10268442708),(1220,10268442710),(1222,3416405),(1224,1139543212245663940),(1228,3514721),(1229,436900847075950640),(1235,100065826471990),(1248,9150274193224595308596),(1250,262470492037476332793191841836),(1257,9224480048822248685746),(1260,9408695262688423854230),(1276,10268639318),(1277,125354527105137),(1278,131956697399417),(1283,1148522920622260386),(1284,4612235510914550038588),(1285,572025877991653407),(1288,1134990675491397717),(1299,1153054011731607725),(1312,136901613240372),(1313,1396185707164614694),(1317,175929444237329),(1318,116553870204983),(1319,125909249728676),(1327,175930383663135),(1328,1148555905367113890),(1329,9445881522749001547998),(1332,9298240002969432588484),(1338,1387141674270367780),(1341,12618144956902162448454),(1343,139103590695117),(1344,9335160511064274591891),(1345,1396149973036736550),(1352,1711436586065731629),(1354,1711437685778645084),(1355,15385147574503101579341),(1357,3579091739247999860806),(1361,1396185707164639270),(1366,21476286526),(1373,1711436584052219964),(1374,15385147558010427047996),(1382,13909417040410885677094),(1385,1585320401457291293),(1389,117656267702335),(1397,1711436586065690677),(1401,9224480046622218576019),(1404,1396146124611698719),(1410,132506520928461),(1411,123151745278007),(1412,2039904),(1423,1144046262049292409),(1430,1080989267109290038),(1432,8855473099851636269140),(1439,127008962699430),(1440,131956697145385),(1455,1387137825308483604),(1456,1117019159479066665),(1458,8120680496),(1461,1135033560404377661),(1462,1080989269122555988),(1476,4686035998008270356542),(1478,1396163717401862163),(1479,136354743590953),(1482,1585336894333083733),(1483,9408979020803647135934),(1489,29058646076),(1493,15385147558008279416877),(1496,208915598762076),(1497,208915598639163),(1499,563016480385048643),(1500,1720444882952527919),(1503,1711436584051941421),(1506,26296055177628833498177540),(1508,210015244501051),(1509,1148550411634647238),(1510,1148550411634622679),(1511,21476384830),(1514,108312969494662),(1515,175930249535519),(1522,572024229194088508),(1523,1148557009375428796),(1525,1148550411634647206),(1536,16643981408),(1538,9445872508951535780027),(1544,67706598095883976588689504),(1545,122408425186410819356295234),(1549,1585335794821480533),(1551,1585335794821480477),(1556,3579091739247865643028),(1557,215421516141055859897210675204),(1558,1932097572764819485),(1565,66526963810396),(1570,1585320400517718047),(1572,3407993),(1585,3579082729299630088214),(1589,37782510954696409709248534),(1592,990912328840544404),(1596,1585320400987488287),(1600,129757876101316),(1604,9445818464107209556049),(1607,1711543788650594349),(1608,572025880273862718),(1612,554009278781251606),(1615,1387141674270367764),(1616,544986138151632964),(1617,175925551824927),(1620,1585320401323089951),(1629,140203236540623),(1632,9445881521099398504670),(1638,262473513798478917671705632772),(1639,127008962683044),(1640,129757741752484),(1643,175926021529617),(1645,1720444884832075831),(1646,1139543212245663908),(1656,8120664112),(1661,130857387614374),(1663,1148557009375502556),(1664,1022438075987951764),(1668,175926021627933),(1675,1139548160517439581),(1677,193520556818509),(1681,1711436585126027349),(1689,8523251547150365376678),(1691,1711437685778513973),(1692,1148550411634393254),(1699,15385147560759206117436),(1705,13909236889828251287559),(1709,1035953270835585078),(1713,4612122919274128515094),(1714,563017030140936221),(1715,68727597416477),(1718,12818784304),(1721,208924121587804),(1723,1387177408666705956),(1725,14093884498193632993367),(1737,1153060609002946765),(1740,1139532215585317016),(1742,9445872508951535943856),(1753,68727597342768),(1756,1108016365720846471),(1760,1711436585126035507),(1768,9445881521099398504638),(1770,11363649245956354228265),(1775,68727597301805),(1785,66528037290025),(1795,13909236889828251312135),(1805,435612606965043339685143058709363996901382),(1841,1116958684795887703),(1846,9076883578784056729766),(1847,74958013042610723657261111),(1873,132506520756388),(1874,9445881521099398504543),(1884,609126650177158998776142250116),(1885,4685909891720541544477),(1887,5608247098154932650039),(1895,136901412257846),(1906,11437553339481138307113),(1910,132506654990502),(1921,1144046255204147241),(1925,125354527105065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751466 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e3449a80d31c35 0x87c0bd803f060a 0x19c436486db05ca 0x59c608822e81a7) (w 0x65c0ca8141028e 0xd2c471850711c2 0x7d40fc879100ca 0x1fd20bdc27f104a)) (q (w 0x5ec18bc30505d6 0x17743b086db057a 0x5ec0fb831682f7 0x1d8436d80d31112) (w 0x228c0ab85dd057a 0x102c23888ed11ca 0x484477843b11d6 0x55e15b839881a7))) (q (q (w 0x5ee208839d081d 0x5040a380bf045d 0x59c33f806b032e 0x2fe13f882502d2) (w 0x9fc05f83a30329 0x23bc21d88eb0ba6 0x1ac02940bf8242 0xb1c14286bf025e)) (q (w 0x10ec475847111da 0xa5c05f88890816 0x22242ee87610d92 0x2fe21d88eb017e) (w 0x17743b086c9013d 0xa5e0aa843b11d6 0x5e46d983870cfd 0x8bc0b4816701b2)))) (q (q (q (w 0x20940c282971112 0x10ec475847111da 0x7d409088ef0816 0x92e2e9824a830b) (w 0x23bc12582491111 0x7d421d88eb0242 0x84c4128267030a 0x36cc1424185817e)) (q (w 0x23b405f81f5030a 0x102c21d88eb08e2 0x4c411c874e817f 0x6cc530894c830b) (w 0x35dc444833b02da 0x209430181850d7e 0x17743b086710eae 0x42c182416d91c6))) (q (q (w 0x2314098817d000e 0x1034246816d00fe 0x2f2c55e833508ce 0x238c1f9856917d6) (w 0x26c28a850f11c2 0x228c15e898507b2 0x34c09088ef11ca 0x1d8436486db0afa)) (q (w 0x1d5c49c87591276 0x11c447680bf0bba 0x1e21d88eb0816 0x640aa809f1111) (w 0x143c47088e317d6 0x1b2409088ef0a2a 0x23ac05f85dd0ec2 0x1e003809f8876))))) (q (q (q (q (w 0x55c09a83810675 0x90c5af80910cd6 0x19c4003809f057a 0x2fc2ee87610eb2) (w 0x11c447680d30afa 0x1e205843b11d6 0x24621d88eb0b2e 0x23a403f85891b65)) (q (w 0x102c23888ed000e 0x65a03fc43b11d6 0x1940fa888904fe 0x1c47482070f22) (w 0xce401f818680cb 0xec011813b0d26 0x228c0da8065043e 0x19c436482bd11ca))) (q (q (w 0x11c447685dd0ec2 0x4bc21d88eb0816 0x23aa032c09100fe 0x157a04fc43b04c6) (w 0x8bc2f185a9018e 0x2fe2e981b31522 0x1da43fa801f1999 0x7e47280db01b2)) (q (w 0x5a431c85790c6d 0x276413681a30b7e 0x9fc05f801f045e 0xb7404f88890ba6) (w 0x24403f80650be2 0x1d5c36d893b1272 0x20942ee87610eb2 0x23a4476812111de)))) (q (q (q (w 0x23ac23880070cae 0x177200fc43b0816 0x94c444821d06ee 0x23ac0a28285097a) (w 0x238400f815d0876 0x23ac00388e90a2e 0x1c47485110876 0x64a003c43b11d6)) (q (w 0xa2c0c7401f868e 0x13344c8406584de 0xf7c1c1838a80ff 0x17cc2a280eb0c2e) (w 0x12c423b879a8123 0x15a41a1409f8ba2 0x6c409e8196817f 0x63a069c1630092))) (q (q (w 0x59473640eb827a 0x48622182468217 0x4c62a182130b49 0xe3678a270005) (w 0x34c0c7413b8ad2 0x5c009817881a7 0x50427040138036 0x1840bc40178a9a)) (q (w 0x65a0a0c05b0037 0x5020aec1c50396 0x4f416a416d8462 0x364055812282fb) (w 0x13b405c823c830b 0xa142e981850246 0x59c07082248173 0xb4c0be40e184f2)))))) (q (q (q (q (q (w 0x1c467417d84f2 0x2ce0598360830f 0x5fe0f3845f02fd 0x2e20d1c13d0a31) (w 0x2e613f839501ca 0x3702072c0910025 0x7e40ea825b06f2 0xd6c35682e50616)) (q (w 0x1b6464784c5072e 0x1d8436486db1876 0x2edc3af8999131a 0x24ec22f8bb11766) (w 0x65a0e2c5dd0eb2 0xb2c10680d30036 0xa1413b81b90a32 0x294260401b828a))) (q (q (w 0x266444d83bd03e2 0x13c43f840d38ebe 0x22120f8c7570397 0xa1402641cb8396) (w 0x79c2cd888a809b 0x27c0f7801283f3 0x27e2f986430e8a 0x263415d867d0f91)) (q (w 0x1d643a28cff0ce2 0x4442ee88970ec2 0x7be4448d5b1256 0x311204fc5d1013d) (w 0x2cc18642078766 0xa2417582e10572 0x1b6c01882070d6a 0x266424987a50ec2)))) (q (q (q (w 0x151c12340b38ebe 0x3664009861f0962 0xc4c07d86430e8a 0x282103c7a30f76) (w 0x1e5c3218671131a 0x81c3dd87610eb2 0x4417e81110bba 0x12c423b81208143)) (q (w 0x1d1418980fb0026 0x2841a741218c86 0x1eea050c4250f5a 0xd3c3cb817f013e) (w 0x1a7c3ac80110f66 0x1eb42ee87610ce2 0x28620e84250142 0x5fe460850b118d))) (q (q (w 0x284103c4250f51 0x1d8428385948143 0x235405987f28427 0x236408880268167) (w 0x444483422591d2 0x89428588e305e6 0x3ec14c422f818a 0x1f3c4438111080a)) (q (w 0x29207dc01111a2 0x2664013831908be 0x235410942398ebe 0x3ec64f8a75036a) (w 0x19f43d28cf10472 0x1d644c687610ce2 0xa6446840fb8bba 0xabc15e8027080a))))) (q (q (q (q (w 0x61c3d640fb81f6 0x3ee28380fa836b 0x241c0f3811111e1 0x8bc0da80fb05e6) (w 0x3ee05085dd0eb2 0x3ec00084370f55 0x129c3f840fb8142 0x1fc2109c7610d92)) (q (w 0x22f467f84531952 0xed43578208845f 0xc1c081874903ae 0x4240d58db317ae) (w 0x1fc41478c791a36 0x1b6c45e889b1186 0x1d6449d87610ce2 0xaf42ee875f1332))) (q (q (w 0x1d7c4cc822f1196 0x22fc46388bb0bba 0x6240c0824a8413 0x115438c8ea304ce) (w 0x3e4123805f0956 0x4c61e786490262 0x22140c0c2130bb9 0x231c45f82090262)) (q (w 0x230445d850b0a0e 0x28600880a101f6 0x9bc0f2816107bd 0x5f445480f9088e) (w 0x3ee2e8822904f2 0x4c25884f30069 0x190c18e8091099e 0xdd2098c5d10e8a)))) (q (q (q (w 0x170c0ce4189827a 0x67627384e10642 0x5841b542098a5e 0x8a40a280b500ca) (w 0x10941a7421384f2 0x1e8a121c57d045f 0x141c10981c5838a 0x10943d687b105fa)) (q (w 0x4c406682430ba2 0x90e0508011045e 0x17740528c2d0ebd 0x1eb43cb845f0586) (w 0x3343d28243084a 0x284008822f0262 0x24ec55d84088263 0x4c2117c45f131a))) (q (q (w 0x58c0bb4131883a 0x1ac14285190326 0x91e28588d88487 0xd3a124c00b08de) (w 0x3140a280110486 0x90c2e982128487 0xf8a121c0c50022 0x177411387590642)) (q (w 0x11a4125c2c3044f 0x92420282430566 0x4c405080c5028a 0x90e28388d0818b) (w 0x926005846f0912 0x6c0e2c1c50f59 0x96e2be801109a2 0xa0c04480250085))))))) (q (q (q (q (q (q (w 0x90c46942638042 0x17743ac898d04c6 0xa26440867f1ab6 0x96e080857d04b6) (w 0x174c26c81a30265 0x8340cb41a384f2 0x5e40a18519051f 0x1ac0d180db01b2)) (q (w 0x84c17e82790022 0x924202825b0ba6 0x31409880110142 0x11bc18e824281b7) (w 0x89a0d1c0110016 0x99c115824f055e 0x61c142819703d2 0x514202801100d6))) (q (q (w 0x10142be84d1038a 0x17741618114838b 0x71433f828903d2 0x456202857d1102) (w 0xabc3d282390bb9 0x2e405a87ad0f56 0xb0c0f18b6a8173 0x1d7c4cc8c1b014a)) (q (w 0x19fc0f485dd176e 0x68c20281150172 0x4c405080c501b6 0x2344026844c8173) (w 0x2e4000845d0a0e 0x5fc05cc0a10262 0x9ac145818c818b 0x34e06988ca81b7)))) (q (q (q (w 0x22fc18e801b0bba 0x207405088bd0a0e 0x10dc05c80c51182 0x4a050c0b90f52) (w 0x142c47140b98962 0x1a60348196818b 0xac208ac2af0411 0x754183803f036e)) (q (w 0xfe57c82e71946 0x1e8a059c0270165 0x109410e80c704be 0x29fc0098035055a) (w 0x4443b087bb0d92 0x6f2098c7ad0bba 0xf9c540812d028e 0x29fc00b80130362))) (q (q (w 0x2cfc0b2816b099a 0x5542128130802f 0x173c2668b3f1976 0x10944fe41318682) (w 0x27f2098c131028f 0x10940988169167e 0x2cc11241318142 0x4c42ee81b50222)) (q (w 0x26c05184448167 0x224141831b1c0e 0x2634468802707b2 0x23620bfc7591276) (w 0x5fc28881e7087e 0x2cc2ee8759165a 0x82a098c131036a 0xbc40ca81c101f2))))) (q (q (q (q (w 0x5fe0b4806b04fe 0x4c40bf80b313f9 0x10dc059c0110142 0x2cc000841d0f56) (w 0x164414d80128167 0x4c62f987450c86 0xb641d381f30489 0x225c444809f0262)) (q (w 0x4c40b7409f8022 0x17743b086db0d92 0x5a40aa85cf013e 0x284059856919f6) (w 0x1e8c21587ac813f 0x5a42be809f057a 0x2cc212856919f6 0x99c1a5409f8142))) (q (q (w 0x34cc06c82f90282 0x5a44a0827f00de 0xabc5d1406f8ad2 0x6a4009847717ce) (w 0x19c4455869f067a 0x221c2ee87610d92 0x1bc46c982dd0c32 0x4401384050c86)) (q (w 0x312206cc0a10ad2 0x7ac2ee414183f2 0x4440a0817f0f5e 0x36415e81b50856) (w 0x2cc2be80a10022 0xf2c009409f813e 0x33042dd813b0aea 0x36602b8649095a)))) (q (q (q (w 0x4ec0fa8d6d0c6d 0x15a42e783cf0402 0x284059809f0c92 0x15dc6dc409f8022) (w 0x8ac09e812d0362 0x14ec28e8369034a 0x188416881b90b3e 0x5a059c2850b9e)) (q (w 0x173c31084cd1976 0x4407d8072802f 0x8ea039c0cd013e 0x1384271852f0642) (w 0x2cb407dc4cd028a 0x1804444814d0283 0x34cc031812c82df 0x9e40b4875d01c2))) (q (q (w 0x1884039816f0452 0x4a031c09f0142 0x1d1432180910b22 0x50c03282d480e7) (w 0x5a43ae80e1025a 0x148a0b7c22904f2 0x148a0c6c25103ca 0x6340c18255017a)) (q (w 0xb746b387c906d6 0x1c8c60d848d067e 0x2f340b285bb0b86 0x5bc44480bf19f6) (w 0x18c2b48073019a 0x2842e780110c42 0x8ac1274063813e 0x2b4c21e81de82df)))))) (q (q (q (q (q (w 0xc412c888108c2 0x28400b89fa8063 0x10943db84250022 0x3ec0a34017819a) (w 0x5c22f809f0142 0x60e21287ac828f 0x1cc0664147828e 0x13120c6c5cf0ad2)) (q (w 0x124c651849d0206 0x96444087991836 0x10943d7853708be 0x24ec4cc8d731766) (w 0x1d843ac875f0db6 0x1cc2be85dd01f6 0x63422f85cf0ad2 0x51c031809f0022))) (q (q (w 0x5940ca40638142 0x18c0c14147841a 0x5f407c8d3280c7 0x636114827902d2) (w 0x1f3c01884930fe5 0x41446a88d90166 0x1d7c4cc87610db6 0x10143d5818d0bba)) (q (w 0x27c0508011004e 0x174306418d80c6 0x4f4032819304ae 0x5fc1398d33140e) (w 0x173c114827902d2 0x30ac0e48042832b 0x68c22c80308347 0x23dc1418089004a)))) (q (q (q (w 0xb0c11c403191a2 0x263446c81a384c6 0x35cc01885110eb2 0x263449d89391332) (w 0x1d643ab875f0db6 0x180407d85dd0ec2 0x654440814108be 0x284008818d08be)) (q (w 0x18c0da8063013e 0x2cc26982ec8063 0x1d7c5b2811703ea 0x330416e848d0bba) (w 0x17cc32186f10122 0x443108027080a 0xc4031809f0b9e 0x8cc09640b38142))) (q (q (w 0x6f40858cbb0362 0x13340168145035e 0x42e05f85cf0c42 0x221c391845f0a51) (w 0x27c0508011032a 0x40a08bc0b300c6 0xb743f98b650926 0x13142468397067e)) (q (w 0x15f446885371876 0x1d7c4cc82591102 0x24ec5d986011ae6 0x40e22f85dd0eb2) (w 0x263412c88810345 0x40a096c5dd0eb2 0x1ac0c4814714c2 0x3ec09687ab050a))))) (q (q (q (q (w 0x18c04f8011022e 0x117c05080310afa 0xc603181b50166 0x1343d54063883a) (w 0xc4000809f009b 0x403188d90ae6 0x163407240638062 0x4408540b38c92)) (q (w 0x1d8436d829a81cb 0xf2c09d85dd0c92 0x2cc072836d0026 0x18c2b480570c92) (w 0x27c05085cf0022 0x2cfc5b640318062 0x18e01880a102d2 0x29c14683390ced))) (q (q (w 0x8c2ee87610d92 0x7d4034878c8047 0x10941488cf11496 0x1afc3b0812f0db6) (w 0xaf403188850bba 0xc446385db002e 0x284008817e802f 0x13a41ac81cb00c7)) (q (w 0x22f445d85dd0eae 0x1a60508031002e 0x35dc0ab853106c5 0x7ec34c86ad118a) (w 0x1b6c67882ab0356 0x1d6449d87610ce2 0xaf42ee875f1332 0x160028022813f)))) (q (q (q (w 0x22ec034809f0809 0x22f444d88c3002e 0x33ea00bc031118e 0x28400b856902d2) (w 0x1b24526828c8047 0x19c4465803b0d7e 0x1b6c09880d30202 0x17742e785690ec2)) (q (w 0xc445e8023110a 0x1ea2011c0a1002e 0x28400b801100de 0xc5445d40178062) (w 0x1d84364821f0046 0xc400b88850bba 0xc403187a8802f 0x5e20e80168047))) (q (q (w 0x221400b81811175 0x2db200bc0310046 0x5c01880a10032 0x18e01882068047) (w 0x1c74651858b18f1 0x231c3f884f10da6 0x221403188bd1176 0x1ea2011c0310046)) (q (w 0x8e0188023086e 0xbe4503826701d5 0x8a413c81691a66 0x27e0f885dc80d3) (w 0x1a444280631176 0x4405080170046 0x2522053c031117a 0x24e412e813b1d4a)))))))) (q (q (q (q (q (q (q (w 0x34417383cb0d92 0x1fc422a87610eae 0x394059836d0bba 0x173c05380570c92) (w 0x1a444280631176 0x4405080170046 0x8e28b80178062 0xa9200ac09b0029)) (q (w 0x1a9a018c2b70bd2 0x1e9400a865f058a 0x29e21287b680c7 0x133453f40b38046) (w 0x23a40888b4081cb 0x8c46c8001004e 0x21a075c0170166 0x8ac3824087845a))) (q (q (w 0x5ec03c86e48203 0xdcc1888327092a 0xc840448a69004a 0x1d5c650898d1272) (w 0x177444980210eb2 0x117c48184cd0032 0x23a428785151682 0x401383d90016)) (q (w 0x2cc011890b11b2 0x231a005c01701d6 0x2e00580170a2e 0x8e47686f111c5) (w 0x23ea03cc3910809 0x1454005882b0de2 0x1d343ea40b3802e 0x7bc4838121172e)))) (q (q (q (w 0x2cc01180790f12 0x9c00580110a1e 0x1e244834023802e 0x143c0598079063a) (w 0x2c00b80110046 0x1fe2011c02705ba 0x36cc01140eb8f12 0x42e3c4888a8207)) (q (w 0x45e5d584210635 0x20aa085c10b1119 0x49628787b1024a 0x49400c84250f5d) (w 0x5c28a85d10816 0x2c28785150216 0x496081801705ba 0x1454469801911a1))) (q (q (w 0x117c1ae88870a1e 0x4c65828012825b 0x1fac28785150551 0x5c0118125025a) (w 0x6447040238206 0x2224287851511c6 0x8e00b81030046 0x2ca081c0dd0569)) (q (w 0x2c00b850f01d6 0x1d1404880b88167 0x2e62e88643172e 0x8c17382dd0165) (w 0x3ae1bf833a8167 0x1b6461d80fd0989 0x263412c88810d5a 0xb9416f875f1332))))) (q (q (q (q (w 0x24ec300845f1ae6 0x145464785dd0eb2 0x15f405980fd88be 0x24ec3b086db0016) (w 0x8c00b85dd0eb2 0x9c28780788167 0x2cc00b82dd0016 0x1b6c005857d01fa)) (q (w 0x17743ac893b0ec2 0x8a059c023002e 0x6d2011c0b3160e 0x3742059c8e10f12) (w 0xf3c32485690006 0x16ec2fc81308007 0x12b406c86391056 0x192400b80110ba2))) (q (q (w 0x117202fc00b00be 0x44287805f0006 0xb74011800b002e 0x16cc0b9400396ca) (w 0x186447d402397d6 0x145400580110f12 0x8c468405f802e 0x351c5d980ea8047)) (q (w 0xaf449d845f0636 0x1bf436c86c281b3 0x263422f8bb30d56 0x190c6ce40eb9276) (w 0x3ae39180ea81fb 0xf4c07e89071892 0x80c0fb81fd0f26 0x143c41588e311fe)))) (q (q (q (w 0x7d4005857d002e 0x15c41ef40fd8006 0x4962e8829900e6 0x2efc10181f701d5) (w 0x140a075c93b08be 0x164424680130a8a 0x7d432187450e72 0x17c085412d8ad2)) (q (w 0x5c28a84e90016 0x221c30c840480bf 0x17e005801100be 0x42e3c4812d11f5) (w 0x42c274802300f1 0x9642ee875f1332 0x3f4005802700be 0x8e00b80030a2a))) (q (q (w 0x1d6449d8d7301d5 0x8c300845f0bba 0x5c001800b0afa 0x5c07e85150166) (w 0x17e20e80238016 0xf5428786cf08b9 0x176c101805f0546 0xc0fa800b002e)) (q (w 0x7f46ef40038046 0x31e41078c888047 0x335c2a387f10f1a 0xb7417c8633140e) (w 0x1f3202fc6430022 0x17c45d8d090242 0x154c3788a6305ba 0x15a42e780110c86)))))) (q (q (q (q (q (w 0x1dc27a8db280bf 0xcf45f580670232 0x1e341e980d31796 0x17c46582bd0cda) (w 0x1d8436d875f1332 0x145445f80190bba 0x5c005850f1182 0x17e00187a90006)) (q (w 0x22ec02f809f1109 0x2c28a88bf0f12 0xc00b850f1182 0x15c426801280bf) (w 0x22f202bc5690c92 0x2f2c19e805700be 0x143c28a88c1117e 0xe001800b002e))) (q (q (w 0x1194052400b8832 0x1d7c4cc82c3183e 0x5c002803a802f 0x1d8433886c90d7e) (w 0x1e9400b8796800b 0x148466d81388077 0x375419d405f8a4a 0x3743cc40678b72)) (q (w 0x1e621287b880ef 0x17443df878b07e1 0x28443d4409f8022 0x120c23a8012814b) (w 0x1d140cd809e8167 0x34e00881b0813f 0xf7a075c01106d5 0x4423d40fd8022)))) (q (q (q (w 0x46600884dc8217 0xa2a090c0110a31 0x4475c412d8022 0x506008829e8263) (w 0x1ba00dc0110035 0x44048406f8022 0x36e00880da8123 0x4ea0abc01104cd)) (q (w 0x44032413b8022 0x1ce008807280cb 0x2e2034c01100d1 0x4409240b98022) (w 0x49621180788023 0xd346804045808a 0x15a40b48d3909f6 0x1b1423541738ba6))) (q (q (w 0x9fc10b417f85fe 0x9cc0b6801e8303 0x7e13f85d702d2 0x243c458809d12c1) (w 0x248c3dc812511b6 0x7f409a80d8813b 0x266c1f5871f03ae 0xaf422f83190ce6)) (q (w 0x45a06cce63004e 0xaf449d8abd03ce 0x45e22f839f0146 0x232409ace6f004d) (w 0x49446d889500a2 0xc6c36f831e82db 0x33c49d8abd0cb2 0x31ac38f809b0146))))) (q (q (q (q (w 0xaf422f8c1b0652 0x1444648801004e 0x236c458891b008a 0xdfc18d4045824a) (w 0x28c19b893b157a 0x42454d871f0196 0x126460d8c630652 0x243c03789051002)) (q (w 0x1140b6809d0f72 0x9c15e845f07b2 0x49446d80511192 0x15f402888c901b2) (w 0x11609288db008a 0x12bc1e2813b1981 0x1160228c0080df 0x11204dc43b0f2d))) (q (q (w 0x9c4b2409d886a 0x36619987f28147 0x4a084c43b0089 0xaf4087413b879a) (w 0x63601987ae82db 0x65638f8ca90f31 0x2740da845f0b36 0x6b44b280270f5e)) (q (w 0x79c0ca409d824a 0x259404e802708be 0x4940da8125035a 0x1160848045086a) (w 0x2762ae849b0c49 0x241a084c5ad0f31 0x584137412588de 0x66e2d687f2832b)))) (q (q (q (w 0x68e484800b11a5 0x23920d2c1690645 0x20120d4c5211af6 0x23ba0d5c7f30016) (w 0x225a0d7c8cf0016 0x2c46841b1820a 0x1dc40bc41bd91fa 0x8643fc41c18662)) (q (w 0x5542468910838b 0x1b241748aa3047e 0x7263ab89530ec2 0x2fc05980af02e5) (w 0x722057c1691dda 0x66a059c5dd0682 0x4ac09c40bf91aa 0x7262d681d082e7))) (q (q (w 0x4ac46a41cb8f4a 0x74600181fe8257 0x16b20eac0031199 0x2c3de87b30f4a) (w 0x1e6420e87ad008a 0x117c69b41d78f56 0x304c079829c83bf 0x14cc35585350d0a)) (q (w 0x20404e80150342 0x117c0188039152a 0x26343d987a50bca 0x1d5c4a987591276) (w 0x2f9200ac0450bba 0x1e6425482ef057a 0x75c03a87bb0bca 0x1eec057803a8063))))))) (q (q (q (q (q (q (w 0x1d400184290f5a 0x1201cc1d7008a 0x19c43d987a5026e 0x87c02285dd0ec2) (w 0x1eb42ee80390f46 0xc1f7818d0852 0x1d43dd80310f7a 0x160eb804509d2)) (q (w 0x102c3d681dd0899 0x143d881d7008a 0xae002802a8063 0xf640d34039808a) (w 0xe43d4403b804e 0x143d884970076 0x17743ab89531272 0x1602281d70062))) (q (q (w 0x143de802b0005 0x10a42264005808a 0x1140eb802b8816 0x17425040318f5a) (w 0xe3414a87970382 0x137c53483850a5e 0x24ec00284cd0656 0x11401885dd0eb2)) (q (w 0x144fe40398c02 0x1e8a01cc039008a 0x3aec0898015034a 0xe400187a90f7a) (w 0x17743ab80050f6e 0xd3c02281d70062 0xd5a002c005008a 0x75c0028015804e)))) (q (q (q (w 0x11428a8005808a 0xee20e87ac8073 0x143c3da8a970109 0x841ec84970bca) (w 0x63400187a90f7a 0x1d5c49c89530072 0x75c00a85dd0eb2 0xc402280050f6e)) (q (w 0x1600280450a2e 0x262400240318862 0x17621b81868073 0x1d602287a501d9) (w 0x14040c42500b9 0x2762128004810b 0x2be3d28adb03b5 0x1c076c42d0009))) (q (q (w 0xd2a079c039000a 0x1f6403087f104ca 0x3cc120827f003e 0x1400380010816) (w 0x9a200fc0450072 0x114036825900ea 0x1012079c01f0072 0xe4205807506fa)) (q (w 0x75200fc01f01e6 0x400f804501da 0x11401c8005000e 0x19240378056803f) (w 0x1be0b5815880af 0x7c003842d08b9 0x1402280390816 0x1b2401f81aa803f))))) (q (q (q (q (w 0xe62ee87610db6 0x87c00181171199 0x35402285dd0eb2 0x1d602285dd0f4a) (w 0xc466859b163d 0x1d42be80d5008a 0x1142ee87590f4a 0x4bc556805280eb)) (q (w 0x7640aa88bb01ae 0x7fc01f82e91486 0x1ac03a84050256 0x17743b086db0d92) (w 0xc274801f000a 0xfe022821f0062 0x102c00189170071 0x1142748031007e))) (q (q (w 0x114059803e8073 0x77c44240398072 0x1d643ab893b0302 0x125c0188039000a) (w 0x1142ee84e9003e 0x14e05785dc807f 0x201203ac1730391 0x233446f869706ba)) (q (w 0xc4274801f0006 0xfc20240af808a 0x101402980af0062 0x2bc022803109d2) (w 0xfc3008074807f 0x7c01c87a5015e 0x7e022803109d2 0x24e404480411265)))) (q (q (q (w 0x44c3ac8757131a 0xe624b80450bba 0x17ac442830f080a 0x14212801e807f) (w 0x18ac49b8400803f 0x1d5c566893912a6 0x61c088859c8083 0x284466844f004e)) (q (w 0x14022801f0062 0xe601c830e80a7 0xaf401e82a50fe1 0x14c2f28031008a) (w 0x61c000816c807b 0x140188045007a 0x72c029403d80a6 0xc401e84050256))) (q (q (w 0x10dc2384053808a 0x11401e840500a6 0x233a01ec0050062 0x22ec15e82a5086e) (w 0xc405088df0bca 0x11400f803d000a 0x1e940e4805c80a7 0x235400f80a111be)) (q (w 0x14c0188405007a 0x7e04e8005008a 0x35c179812f1035 0x7fc364801f1dca) (w 0x27445d80450006 0x72a01ec09d080a 0x140c381d111aa 0x6cc0644053808a)))))) (q (q (q (q (q (w 0xcb40a78a831296 0x206c2b382f5011e 0x236445d803d00fe 0x49409585170f4a) (w 0x254c3b086c90a1e 0x10140e885dd0eae 0x11400f809d0062 0x143c09285dd0916)) (q (w 0xc420281d1003e 0x6c40428045013a 0x22ea01ec045013a 0x17743ac80758b36) (w 0x28604e80450062 0x143c28b8199007d 0x2740228031003e 0x1d6411b803d0142))) (q (q (w 0x11401880030bba 0x664227403f807a 0xf401f81870482 0x143c28b809d000a) (w 0x1140188003003e 0x117c4c68062807b 0x381c0c3875902fe 0x159c20285dd0442)) (q (w 0x23f444583d90002 0x22fc479847311a2 0x7c28a8005007a 0x27402280310006) (w 0xc425d8052807b 0x112c30e403f813a 0x16640e382310bea 0x3a4196814f17aa)))) (q (q (q (w 0x7844ae807f1036 0x39428a8517004e 0x1fec2eb8031080a 0x274092803d099a) (w 0x14e022801f0a1e 0x1014029803f0109 0x1d401fc031013a 0x11401885dd0eb2)) (q (w 0x2f240334053813a 0x29ec2d782bd15d6 0x8542ac84f9066a 0xbfc6bd84cd0bae) (w 0x233446085e5092e 0xfc01e850f0a2e 0x1d6449d87610ce2 0x26643ab89531272))) (q (q (w 0xc00f85dd0ebe 0x166c02980450062 0xfc02285dd0eb2 0x1e94177859280a7) (w 0x61c01f8003089e 0x274018800500a6 0x1fcc00f80450a1e 0x40874063813a)) (q (w 0x61c22782bd00c6 0xc002803f00a6 0xfe04e80450062 0x10140008039030d) (w 0x22fc23988d111fa 0xc01e8259007e 0x27428a850f0062 0x160228005003e))))) (q (q (q (q (w 0x237200fc0dd06dd 0x1408040318832 0xcc285891c8073 0xf46678124807b) (w 0x14018840b028a 0xc6019891d0a2e 0xcc04b806d048d 0x1b420c814509a2)) (q (w 0x1f201ec0050062 0x1b420c803d0066 0x632018c0510062 0x10bc018403d89a2) (w 0x141668c048063 0x1ecc08487b8807f 0x136002804c808b 0xba45f240538832))) (q (q (w 0x95c15784970bca 0x51401880bb050a 0xdc43dc4063800a 0x14c018806300cf) (w 0x6d4216828080c7 0x14e029840b00c6 0x1eda031c44109c1 0x1ee4174803d1be6)) (q (w 0x1eb201ec0530862 0x1ef400587ab0986 0x10a421887b9007a 0x41c0588252807b) (w 0x3404241855480a7 0xc430080c1010e 0x236203ac0050b86 0x14029407d883a)))) (q (q (q (w 0x1413087aa80a7 0x176405d801e80ff 0x5c3e4401f800a 0xcac6688a4f00ea) (w 0x51444080310066 0xf444485dd000a 0xc401988168063 0x116a018c429007a)) (q (w 0x9e40c78193025a 0x5e401ec00502ce 0x9e405a805302be 0x14e0028229028a) (w 0x145c28780331205 0x14018801900a6 0x672018c42f00a2 0x16ec5e780051a2e))) (q (q (w 0x2a52019c53f19ba 0x3340528227022a 0x1b6c4c6893b0066 0x1ef43b0875905d2) (w 0x1e8c3d480030bba 0x51401882850f72 0x1840bb4033800a 0x92c3f0405382f2)) (q (w 0xc08487bc80eb 0x34a042c7b90f66 0xeb40b180fd02de 0x1402d81970326) (w 0x64c0b280fc810f 0x5e4029806106d2 0x21e0028277010e 0x200204bc4250099))))))))) (q (q (q (q (q (q (q (q (w 0x117c180409d865e 0x29628781a28143 0x2354001819b11bd 0x2204018842511b6) (w 0x2164408031010a 0x3f2057c9f90f71 0x14c220805b051e 0x51413b881b19ba)) (q (w 0x17940a940b3800a 0x2332060c49706e2 0x3340f480c100ea 0x514019801b0166) (w 0x1404280310006 0x143c16b81ec8067 0x102c1b8840505d2 0x8402540758062))) (q (q (w 0x17942ee87590eae 0x6c4082814d07b2 0xc42688075110a 0x1a0a025c57d0816) (w 0x354c64c817b02b6 0x370461583dd0582 0x14bc01286050c16 0x24ec49c8c810112)) (q (w 0x1d5c1908909131a 0x5c650850f0eb2 0x1a5c06683d90bba 0x7444668899122e) (w 0x102c44080330096 0x1404280310006 0xc40438404804b 0x1414281450816)))) (q (q (q (w 0x4840b281928067 0xdc4060806b1256 0x1414281450066 0x142c07d89088067) (w 0x233448f8697019a 0xc205803303a2 0x782019c0050062 0xdc417484051be6)) (q (w 0x205c781840b0062 0x12ec01286550066 0x960188003010a 0x1ef4019c3710029) (w 0xc400180250f46 0x117c0c54025810a 0x574031404b804e 0x140a281970386))) (q (q (w 0x232409a889480c7 0x960428031004a 0x1d6012808d0199 0x92042c0310995) (w 0xf6475f40878876 0x21c3d18423035a 0x94042845f0bb6 0x9c10d402580ea)) (q (w 0x1ea4012898680eb 0xa1405940858062 0x21e012803b000a 0x94a044c005049d) (w 0x1413a408d800a 0x30600282508167 0x2aa064c00504ad 0x1405840ab800a))))) (q (q (q (q (w 0x30e00280c28163 0x8aa06ac0050451 0x140a440d7800a 0x39600289c081bb) (w 0x2902074c00505a9 0x1407540ed800a 0x3ce002837a81d7 0xf0a07dc0050749)) (q (w 0x141e84101800a 0x3f600280fc820b 0xb6a083c0050881 0x143514109800a) (w 0x44600282c8821f 0xe3a085c0050215 0x140f24113800a 0x45e002848e822b))) (q (q (w 0x462090c005070d 0x142754119800a 0x4be00284ec8257 0x13da09bc00509e5) (w 0x142804149800a 0x54e0028bc4829f 0x8d20acc0050a91 0x1400e415b800a)) (q (w 0x5760028560803b 0x49a091c0050245 0x1400c4127800a 0x57e00281be8033) (w 0xf820b1c00507e9 0x140164165800a 0x2b600280ac805b 0x9ea0b5c00508fd)))) (q (q (q (w 0x1413e416d800a 0x5ce00281b882df 0x2f205dc0050175 0x1414340bd800a) (w 0x516002814482ef 0x2da0bdc0050509 0x1401440b7800a 0x10e00280428053)) (q (w 0x50a049c0050125 0x140994143800a 0x50600281408267 0x4f20bfc00504f1) (w 0x1413b413d800a 0x6e002801a8317 0x2d2048c0050121 0x141ca40b5800a))) (q (q (w 0x63e002819e831b 0x6120ccc00506d1 0x140be4185800a 0x626002818882fb) (w 0xd9a070c00501c1 0x1405c419d800a 0x4600280108173 0x1a2039c00500e5)) (q (w 0x140814069800a 0x13404380a6800b 0x21e0428027019a 0x202053c50f11d5) (w 0x143c3dc4081804a 0x4a40cfc41f0207 0x9401880810f5a 0x248a043c087019a)))))) (q (q (q (q (q (w 0x89c47541298a1e 0x6d43e8842708d2 0x2241578437028a 0x16c0cb815701ae) (w 0x5ec00d818b00a6 0x6e0a284e9004a 0x21c00d80250075 0x10d43dc403b810a)) (q (w 0x1eb401d87ab0002 0x21c04280250036 0x6d421380a68037 0xee21b801b004a) (w 0x9401d819f0f59 0x44b6401b8036 0xec3d6801b0f56 0x25a00dc085004a))) (q (q (w 0x21421c891b0002 0x6c3db802511d2 0x143c078891a8077 0x9400d87b70076) (w 0xe40e980d28037 0x1eb421281b48073 0x15b4069403b804a 0x1ec2029c02d02be)) (q (w 0xfc029805b884a 0x9c29f864f049a 0xe44e2403f819a 0x348c462801308ce) (w 0x14bc2a083a1152a 0x254c0af81bb0e4a 0x1d5c2ac86db1276 0x177464887610eb2)))) (q (q (q (w 0xb4266888105d2 0x1eac2ea83450bca 0x1ee402b80010f7a 0x2043d987b10012) (w 0xec00d8085007e 0x246c000807c805b 0xec01689030012 0x5e200dc0850036)) (q (w 0x18841aa402d817a 0x9420e88888073 0x52c44a403f8036 0x2224018803f0482) (w 0x225200dc0250036 0x107401d403f9d9e 0x15e06b80d280a7 0x1fc40fa815501dd))) (q (q (w 0x1ac17481970326 0x22ec0a2844d02f6 0x4026407d8062 0x1f6029803b00fa) (w 0x206202807502e1 0x1f401880530071 0x6a01cc03b086a 0x25b201cc0390a2e)) (q (w 0x232201cc039004a 0x6bc475403b83aa 0xe4012841d00fb 0x236c00188de810b) (w 0xe40188085010f 0xc00088ee810b 0xb9c0aa82a68113 0x1ac0688193032e))))) (q (q (q (q (w 0x2243dc880102f6 0xec0a28025010a 0x2c2204bc0310072 0x1f204bc097004a) (w 0x1ef2003c7ad000e 0x113a03ec7b90006 0x2244b640a78006 0x9401c80850076)) (q (w 0x941a940398062 0x25c00d80390012 0xfa00dc039086a 0x9401880530482) (w 0xf40b5401b8036 0x2d40a280310f52 0x9600d817f031a 0x9c03f85d900c9))) (q (q (w 0x33407e8161004a 0x5fc0a280d504b2 0x5e201cc01b016a 0x5fc0a281210316) (w 0x1bb403b403f8036 0x1ee403e809904e2 0xabc0bf80d50062 0x38401f85d9016a)) (q (w 0x52423484230036 0x5fc0c680e1007e 0x14e01c80250036 0xbdc01e803f00f9) (w 0xc42ed8001036a 0x63404a80b5028a 0x1de026801b02fe 0x5143dc803d007d)))) (q (q (q (w 0x88a042c01b016a 0x1edc0a484fd12ea 0x1dc042803d007e 0x94029804d07b2) (w 0x63404a80b5028a 0x13601c801b02fe 0x51403181cf0b0d 0x18e00d80b502fe)) (q (w 0x194c03180f9016d 0x3141178c4880c7 0x25405a82af0032 0x13400d817f031a) (w 0xca203bc0250072 0x1dc46d88eb1cc6 0x6c0bf818d012a 0x29a03bc02500a6))) (q (q (w 0xc4000845d01b2 0x13405a82af0032 0xe401280530036 0x632012c08500ee) (w 0x14c026857d00c6 0xfc07980390c02 0x2d40bf8145007a 0x9421a801b004a)) (q (w 0x232201cc50f004b 0xc446080250a1e 0xf6211801b0032 0x1e9401c81c511c5) (w 0x177412c840b0272 0x44201cc01b0032 0xfe24f808f15a6 0x25423086d11001))))))) (q (q (q (q (q (q (w 0x1409187dd05ba 0x4840b687a70256 0x23ac00d803d0bb2 0xe601c89210f72) (w 0x6c01280190149 0x248a026c40b0072 0x13448d89210022 0x92008c41d0072)) (q (w 0x6c00c8b610a2e 0x16a008c0250022 0x6c01280190a1e 0xf405080108073) (w 0x13620e803911d6 0x14e03d83c70275 0x80c184822f0da9 0x4b40e680530f2a))) (q (q (w 0x1243ee80e90586 0x5cc06e82ad009e 0x4c40978179012a 0x140c281590282) (w 0x354090816d0f4e 0xf400d85d9004a 0xe4475804d1246 0xe448d87b90022)) (q (w 0xb7400287b88023 0xe400d85d90022 0xe4482850d083a 0x108c012801b0032) (w 0xbcc2878170800b 0x9400c8031080a 0xa4a008c0050036 0x266418c88c10a1e)))) (q (q (q (w 0x6401886dd0f06 0x96403f8499004a 0xe600281b50036 0x6c00c81291211) (w 0xc0ac403d804a 0x1f4194803d012a 0xc400880390076 0x1403f81b50932)) (q (w 0x31aa01cc01b04b2 0x30409182af018e 0xf6422f8c29012a 0x17340b784cb004e) (w 0xc40da84990072 0x964002807f01aa 0xd2407a40398036 0xc43d4803b02da))) (q (q (w 0x964002807f01aa 0x5cc06040498036 0x43407a8451055e 0x1ee40b680d50062) (w 0x1403f80490002 0x13600d803904b2 0x37407481c301ed 0x13449186490266)) (q (w 0x246c090816d0f4e 0x4402480010f72 0x6c12c800500fe 0x10d401c40118072) (w 0x9c59840118022 0x640188a0b00b2 0x6c12c800500fe 0x9400882050afa))))) (q (q (q (q (w 0x1f7416e83888093 0x1e9c04a817304e2 0x174c0ac812102da 0x224491807d004e) (w 0x1fc06a80310076 0x12ec00d8259000a 0x9400882050072 0x4601c84350092)) (q (w 0xe620281d10101 0x12604a82af0181 0x13600880050fe5 0x13e01880110fe1) (w 0x6c00c81030f61 0x1245044053804a 0x35424b82f708be 0x12601385e50036))) (q (q (w 0x14024811f030d 0x1600d816d0022 0x1401e80031001 0x44018804f00a6) (w 0x1243fa4005809a 0x173400885e10ca2 0x13c00d800502de 0xc600887ff009a)) (q (w 0x5bc00884fd1009 0x1ffc018801b000a 0x6415f40058022 0x14012801b0022) (w 0x220420d8044800b 0x4405f81ac8023 0x106c3d640119102 0x460088019919e)))) (q (q (q (w 0x4446182e31191 0x226c2d640119102 0x96409c84190fe2 0x30c0a1808c8037) (w 0x232400f87b8804b 0x6e31080110036 0x6c44f819b11b5 0x4600882590272)) (q (w 0x5e405880df0245 0x3540bf80e1004a 0x6445e401b8bb2 0x15f45b640118022) (w 0x7e0cd88ce8033 0x17c2d684250f31 0x22042ee875712a6 0xfa018c0790306))) (q (q (w 0x297c08e8bb9036e 0x1d8436d8c1b0052 0x1d7c4cc875712a6 0x46c37d403d8bba) (w 0x117c1db86d900aa 0x126c3f680290fee 0x24ec4c6803d093e 0x1d7c4cc8b950eb2)) (q (w 0x96409c80050bba 0x2bc0c180310022 0x236c46a801e8023 0x322008c011113e) (w 0x5740bc80c30286 0xa6056802c803f 0x302016c4230021 0xb7415781130052)))))) (q (q (q (q (q (w 0x3542f281751412 0x44016821a8053 0x2a41b880cc8023 0x1ee2016c00511f2) (w 0x102018c17b0066 0x125c46485dd05d2 0x1b402840338022 0x3340138033007b)) (q (w 0x149c3a940338022 0x4401680330022 0x34c06b815a805b 0x1ac0a3818901fa) (w 0xc4016806d120a 0x131c46040318022 0x1ee2019c0111192 0xb4019806d0062))) (q (q (w 0xc60088027019a 0x33401881e11235 0x15c08540318022 0x2582019c1470312) (w 0xfe008837107de 0xe6a020c3710021 0x4401f80410096 0xb4008803100ce)) (q (w 0x1428380a8805b 0x2340a187d88063 0x5a42eb816b04e6 0x35401881250126) (w 0x540d8806d02f6 0x5606680270816 0x9c00a89610f71 0xb1a00ac02d0022)))) (q (q (q (w 0x3540858161041a 0x140bd888b0063 0x1f4c1af87af117e 0x125c6b2850711ee) (w 0x5e201fc0050bca 0x24c2eb819d030a 0x5ec478888b0083 0x1ac0194045800a)) (q (w 0xb1a019c17b111a 0x1260b0820d02f6 0xc60bd80310065 0x3540b481051a65) (w 0x224a019c7c90faa 0xcc01889030082 0x125c6b286010176 0x1faa018c17b0bca))) (q (q (w 0x1794300814d065e 0x230439183188067 0x50c1784041892e 0x1c7413983190fb2) (w 0x1040c081690bae 0xcc0bd849701aa 0x26413740318062 0x5a42eb80d502fe)) (q (w 0xfc01887b10f46 0x9b408b823c8063 0x34c085814f0542 0x63c08083650092) (w 0x3540bd80bb033a 0x14e408785b08067 0x25fc041871f0ac6 0xc644c0893f1712))))) (q (q (q (q (w 0x23241ec845f05ee 0x179424b84c90066 0x225447c87b9121e 0x1840c94033800a) (w 0x175c13987a70286 0x354019890502d2 0x246c3dc889502f6 0xb400880150062)) (q (w 0x59c07e801e802b 0x5200fc17f02c2 0x1d41c9402d885e 0xc6008840b002a) (w 0x10cc3d785270f61 0x2400884970e4a 0xce0188015000a 0xfe21d804b0f51))) (q (q (w 0x5401980418022 0x1fac014809a8067 0x125c2f28d65065e 0x5dc014c4cb08be) (w 0xc4019802d0022 0xf40664015802a 0x38a018c011005b 0x5420584050a2a)) (q (w 0x4401380311192 0x8c0454031800a 0x8543ab895305fe 0x24ec2f2875f1332) (w 0x6a424b85dd0eb2 0x442ee875712a6 0x39c07f40238f4a 0x114c00e8c7102ca)))) (q (q (q (w 0x3c0068037005e 0x4041a481510dce 0x225406a816d02c6 0x3946b287dd00e2) (w 0x4424b80230f72 0x5400283ef0bca 0x117c04e400d8062 0x342f280231192)) (q (w 0x10bc006c0150062 0x102c03a84ca801f 0x760768028802b 0x340078015007e) (w 0x1b4051400d8022 0x2322007c011019a 0x9c006800f0032 0x19a007c0050022))) (q (q (w 0x5600780110862 0x23e43d7850b0089 0x14440284019800a 0x2e3c00a800d0032) (w 0x232200ac005001a 0x15fc49f4019927e 0x1424b88bf1302 0x14c428880188047)) (q (w 0x125c00780150046 0x10bc007c00d0022 0x22fc282839a802b 0x34008840b00ea) (w 0x1400a800f0bb6 0x54020800e801b 0x3c00a800d003a 0x102c0da400d8022)))))))) (q (q (q (q (q (q (w 0x1074006c00d0022 0x3c02e87aa801f 0x32007c00d0976 0x5a44e94011886e) (w 0xfa406f875d0232 0x3840be811502f2 0x1406a85d902fe 0x660b080fc802b)) (q (w 0x3400084bb130d 0x6007800d0056 0x10d400080110f71 0x15ac3d74001801a) (w 0x3e0a180da801b 0xc108842d11c1 0x400281bd11fa 0x1ebc00288f90fee))) (q (q (w 0x46002888b000a 0x763d5800b0f79 0x6b448d809f1245 0xb400885070002) (w 0x14140084023819a 0x400e40238046 0xa62838010803b 0x18cc00981370069)) (q (w 0x2e432187450122 0x133c2c185d100e6 0x14491801109d2 0xec01c80290002) (w 0x4600080cd0046 0x142009c029015d 0x39bc00340238052 0xec01488950022)))) (q (q (q (w 0x10dc00080130046 0x4ba008c0290f72 0x7c01288df07b6 0x40bf80d50036) (w 0x5400c813e8027 0x74009803b0072 0x4e00080cd01aa 0x4c205806d03a1)) (q (w 0x2bca009c001019a 0x5609381790212 0x9bc0b081670216 0x9404c87bd0ba6) (w 0x6600080d502fe 0x2ec1b281910245 0x3541f780250032 0x167200cc00102fe))) (q (q (w 0x133c00980190006 0x4002801109d2 0x35417d81948037 0x5200fc5d302fe) (w 0x36c07440158ba6 0x9bc02380f9027a 0x42c00a816704e6 0x174c0bf80d5004a)) (q (w 0x6c03c4015803e 0x6c4918015010e 0x427484cf0022 0x1ac0cb4023800a) (w 0x5e405580c90386 0x4bc0998167027a 0x4491817f0f4e 0x2cc0968196804b))))) (q (q (q (q (w 0x5fc0cc80610ba6 0x318c4b440298286 0x20041ec8029018e 0x66407587dd08d2) (w 0x7c3dc817f004a 0x5401d8023004e 0x133c008801b1246 0x46002800109d2)) (q (w 0x400e842511bd 0x1ef4218803a802b 0xc94021401b8002 0x1a5c00b80211942) (w 0xf6404485110bba 0x447e83ef004e 0x226400a801b000a 0xa00ac0011102))) (q (q (w 0x2e00a800b08da 0x10c42618429000d 0x1e8a003c0010006 0x2c1f78007134e) (w 0x2bc003c0150006 0x5600380508017 0x541cd8e6f0071 0x1c44a840b0022)) (q (w 0x1ee44b380010016 0x640014007800e 0x1400084cf1212 0x18400781988017) (w 0x235c699809906ca 0x354009800b02d2 0x3ea005c00102fe 0x3540a1819300ca)))) (q (q (q (w 0x3e0b485d702fe 0x2e00380110015 0xd9403080db0331 0x3c223401382fe) (w 0x5a446b892300d2 0x40bf80d5120a 0x41c037860c801f 0x4c00785d30192)) (q (w 0x34cc49180f9027a 0x354482816911ae 0x44005800702fe 0x3e409e80650002) (w 0x24142e981691a66 0x3540bf800b1246 0x1e0008011000e 0xb3a005c0010446))) (q (q (w 0x1c0bb800b09fa 0x10ec002800c8017 0x1e003800b0012 0x10c400084cb0075) (w 0x2c78587b88017 0x2e1c98005000e 0x2a006c5151245 0x3447e400f87de)) (q (w 0x60028001000e 0x3c0008003015d 0x22544758135001b 0x3c00580010006) (w 0x12646b180268023 0xb7418140138016 0x32c05982c30cca 0x4c06380cf02a6)))))) (q (q (w 0x24ec1418bb3064a 0x1c9c38f86db131a 0x200424c8ca90652 0x23e4458890f02da) (w 0x9c22f85d30006 0x3c002800b000e 0x23ac00680110f72 0x2e00780010006)) (w 0x400780030d01 0x143d740018016 0x1c000843b0a12 0x421d80090f62)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h44 h52 h58 h59 h64 h79 h100 h108 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751466 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3978 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u32 Z1197 32),(R u108 Z2144 108),Z3158⟩,⟨⟨Z406,Z4051,Z406,Z406⟩,Z1429,Z2372,Z3441⟩,⟨⟨Z671,Z4149,Z671,Z671⟩,(R u32 Z1608 32),(R Z2645 u116 116),Z3708⟩,⟨Z1016,(R u37 Z1913 37),Z2862,Z3883⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3998,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1242 57),(R u108 Z2256 108),Z3211⟩,⟨⟨Z478,Z4084,Z478,Z478⟩,(R u85 Z1481 85),Z2394,Z3515⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4165,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1712,(R u37 (R u21 Z2716 21) 37),Z3761⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),Z2909,(R Z3923 u12 12)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4014,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2278 37),Z3291⟩,⟨⟨Z504,Z4117,Z504,Z504⟩,(R u32 Z1515 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3572⟩,⟨Z922,(R u100 Z1799 100),Z2791,Z3817⟩,⟨(R u85 Z1103 85),(R u100 Z2043 100),(R u121 Z2942 121),Z3941⟩⟩,⟨⟨⟨Z181,Z4032,Z181,Z181⟩,(R (R Z1366 u28 28) u59 59),Z2342,Z3322⟩,⟨⟨Z558,Z4133,Z558,Z558⟩,(R u32 Z1556 32),(R (R Z2589 u116 116) u122 122),Z3635⟩,⟨Z967,(R u37 (R Z1888 u5 5) 37),Z2823,Z3864⟩,⟨(R u21 Z1144 21),(R u57 Z2080 57),(R (R Z3100 u116 116) u122 122),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3982,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1205,(R Z2168 u122 122),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4056,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1436,Z2376,Z3449⟩,⟨⟨(R Z697 u16 16),Z4153,(R Z697 u16 16),(R Z697 u16 16)⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u52 Z2651 52),Z3716⟩,⟨Z1026,(R u101 Z1937 101),(R u52 Z2872 52),Z3898⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4002,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1265 121),(R u108 (R u100 Z2260 100) 108),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z486,Z4090,Z486,Z486⟩,(R u85 Z1490 85),Z2401,Z3522⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1750 100),(R u101 (R u85 Z2742 85) 101),Z3767⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),(R u57 Z2924 57),(R Z3929 u12 12)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4018,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1326,(R u101 Z2307 101),Z3298⟩,⟨⟨Z524,Z4121,Z524,Z524⟩,Z1525,(R u57 Z2490 57),Z3579⟩,⟨Z927,Z1817,Z2795,Z3825⟩,⟨(R u85 Z1108 85),(R u100 Z2049 100),(R u121 Z3026 121),Z3945⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4037,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1375,Z2348,Z3328⟩,⟨⟨(R u108 Z607 108),Z4137,(R u108 Z607 108),(R u108 Z607 108)⟩,(R u32 Z1560 32),Z2594,Z3645⟩,⟨Z971,(R u101 Z1894 101),Z2837,Z3870⟩,⟨(R u85 Z1159 85),(R u121 Z2106 121),(R u57 Z3112 57),(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3986,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1220,(R (R Z2194 u44 44) u59 59),Z3198⟩,⟨⟨(R u65 Z450 65),Z4060,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1443 u96 96),Z2385,Z3467⟩,⟨⟨Z723,Z4157,Z723,Z723⟩,(R u37 (R u1 Z1666 1) 37),(R u52 Z2658 52),Z3724⟩,⟨(R Z1038 u116 116),Z1957,Z2889,Z3909⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4006,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z1277 121),(R u108 (R u100 Z2264 100) 108),Z3252⟩,⟨⟨Z495,Z4097,Z495,Z495⟩,(R u32 Z1501 32),Z2420,Z3557⟩,⟨Z894,Z1758,Z2764,Z3776⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2011,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3933 u12 12)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1337 u122 122),Z2325,Z3307⟩,⟨⟨Z531,Z4125,Z531,Z531⟩,Z1543,Z2541,Z3613⟩,⟨Z932,(R u108 (R u100 Z1853 100) 108),Z2799,Z3835⟩,⟨(R u85 Z1112 85),(R u100 Z2055 100),(R u121 Z3037 121),Z3952⟩⟩,⟨⟨⟨Z305,Z4042,Z305,Z305⟩,Z1390,Z2359,Z3339⟩,⟨⟨Z622,Z4141,Z622,Z622⟩,Z1569,(R Z2620 u59 59),Z3663⟩,⟨Z982,(R u101 (R Z1904 u69 69) 101),Z2841,Z3874⟩,⟨(R u85 Z1170 85),Z2124,Z3129,(R Z3970 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1230 u96 96),(R u108 (R u100 Z2251 100) 108),(R Z3206 u122 122)⟩,⟨⟨Z466,Z4064,Z466,Z466⟩,(R u21 Z1458 21),Z2389,Z3496⟩,⟨⟨Z814,Z4161,Z814,Z814⟩,(R u101 (R u65 Z1692 65) 101),(R u52 (R Z2670 u36 36) 52),Z3747⟩,⟨(R u21 Z1044 21),(R u37 Z1961 37),Z2905,(R (R Z3919 u12 12) u79 79)⟩⟩,⟨⟨⟨Z87,Z4010,Z87,Z87⟩,Z1296,(R u108 Z2268 108),Z3260⟩,⟨⟨Z499,Z4102,Z499,Z499⟩,(R u32 Z1511 32),(R Z2433 u79 79),Z3564⟩,⟨Z903,Z1785,Z2771,Z3800⟩,⟨(R u21 Z1079 21),Z2026,(R u121 Z2938 121),(R Z3937 u12 12)⟩⟩,⟨⟨⟨Z141,Z4028,Z141,Z141⟩,Z1341,Z2333,Z3317⟩,⟨⟨Z541,Z4129,Z541,Z541⟩,(R Z1547 u96 96),(R Z2566 u58 58),Z3618⟩,⟨Z944,(R u37 Z1873 37),Z2806,Z3859⟩,⟨(R u21 Z1132 21),(R u57 Z2067 57),(R u121 Z3041 121),Z3956⟩⟩,⟨⟨⟨Z363,Z4046,Z363,Z363⟩,Z1422,Z2367,Z3415⟩,⟨⟨Z650,Z4145,Z650,Z650⟩,Z1592,(R Z2641 u116 116),Z3670⟩,⟨Z989,(R u37 Z1908 37),Z2855,Z3879⟩,⟨(R u32 Z1190 32),(R (R Z2140 u44 44) u58 58),(R u121 Z3143 121),(R Z3974 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3979 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u32 Z1199 32),(R u108 Z2147 108),Z3166⟩,⟨⟨(R u1 Z408 1),Z4052,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1430,Z2373,Z3445⟩,⟨⟨Z678,Z4150,Z678,Z678⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2646,Z3710⟩,⟨Z1017,(R u101 Z1933 101),Z2863,Z3885⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3999,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u57 Z1245 57),(R u108 (R u100 Z2257 100) 108),Z3231⟩,⟨⟨Z479,Z4085,Z479,Z479⟩,(R u85 Z1482 85),Z2395,Z3517⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4166,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1729,(R u37 (R u21 Z2719 21) 37),Z3762⟩,⟨(R u85 Z1060 85),(R u101 Z1985 101),(R Z2910 u116 116),(R Z3924 u12 12)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4015,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2284 37),Z3292⟩,⟨⟨Z505,Z4118,Z505,Z505⟩,(R u32 Z1516 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3574⟩,⟨Z923,(R u100 Z1801 100),Z2792,Z3820⟩,⟨(R u85 Z1104 85),(R u100 Z2044 100),(R u121 Z2943 121),Z3942⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4033,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1368,Z2343,Z3323⟩,⟨⟨(R Z560 u79 79),Z4134,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u32 Z1557 32),(R (R Z2591 u116 116) u122 122),Z3639⟩,⟨Z968,(R u101 Z1889 101),Z2824,Z3866⟩,⟨(R u21 Z1145 21),(R u121 Z2096 121),Z3105,(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3983,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1214,Z2170,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4057,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1440,Z2377,Z3454⟩,⟨⟨Z719,Z4154,Z719,Z719⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u52 Z2652 52),Z3718⟩,⟨Z1029,(R u101 Z1938 101),(R u52 Z2878 52),Z3901⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4003,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1268 121),(R u108 Z2261 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z488,Z4092,Z488,Z488⟩,(R u85 Z1493 85),Z2411,Z3524⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1752 100),(R u101 (R u85 Z2745 85) 101),Z3769⟩,⟨(R u85 Z1068 85),(R u101 Z1996 101),(R u57 Z2925 57),(R Z3930 u12 12)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4020,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1328,(R u101 Z2310 101),Z3301⟩,⟨⟨Z525,Z4122,Z525,Z525⟩,Z1532,Z2511,Z3602⟩,⟨Z928,(R u100 Z1845 100),Z2796,Z3829⟩,⟨(R u85 Z1109 85),Z2051,(R u121 Z3027 121),Z3948⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4039,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1384,Z2353,Z3331⟩,⟨⟨(R u108 Z609 108),Z4138,(R u108 Z609 108),(R u108 Z609 108)⟩,(R u32 Z1561 32),(R u52 Z2600 52),Z3649⟩,⟨Z972,(R u101 Z1895 101),Z2838,Z3871⟩,⟨(R u85 Z1166 85),(R u121 Z2109 121),(R u57 Z3117 57),(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3989,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1221,(R (R Z2195 u44 44) u59 59),Z3199⟩,⟨⟨Z455,Z4061,Z455,Z455⟩,(R Z1446 u96 96),Z2386,Z3488⟩,⟨⟨(R Z747 u16 16),Z4158,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u37 (R u1 Z1672 1) 37),(R u52 Z2660 52),Z3735⟩,⟨(R Z1039 u116 116),Z1958,Z2894,Z3911⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4007,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 Z1280 121),(R u108 Z2265 108),Z3257⟩,⟨⟨Z496,Z4098,Z496,Z496⟩,(R u32 Z1503 32),Z2425,Z3559⟩,⟨Z897,Z1763,Z2767,Z3784⟩,⟨Z1076,Z2019,(R u121 Z2935 121),(R Z3934 u12 12)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4025,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1338 u122 122),Z2329,(R Z3314 u96 96)⟩,⟨⟨Z532,Z4126,Z532,Z532⟩,Z1544,(R u52 Z2553 52),Z3614⟩,⟨Z934,(R u108 (R u100 Z1855 100) 108),Z2802,Z3840⟩,⟨Z1129,(R u100 Z2056 100),(R u121 Z3038 121),Z3953⟩⟩,⟨⟨⟨Z308,Z4043,Z308,Z308⟩,Z1391,Z2361,Z3341⟩,⟨⟨(R Z639 u5 5),Z4142,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1571,Z2632,Z3665⟩,⟨Z983,Z1905,Z2842,Z3875⟩,⟨Z1180,Z2135,(R u121 Z3132 121),(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3995,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1232 u96 96),(R u108 Z2253 108),(R Z3207 u122 122)⟩,⟨⟨Z469,Z4081,Z469,Z469⟩,(R u21 Z1461 21),Z2390,Z3500⟩,⟨⟨Z816,Z4162,Z816,Z816⟩,(R u101 (R u65 Z1698 65) 101),(R u52 (R Z2672 u36 36) 52),Z3756⟩,⟨(R u21 Z1046 21),(R u37 Z1962 37),(R Z2906 u116 116),(R Z3920 u12 12)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4011,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1305,(R u108 (R u100 Z2269 100) 108),Z3261⟩,⟨⟨Z501,Z4114,Z501,Z501⟩,(R u32 Z1512 32),Z2435,Z3566⟩,⟨Z906,(R Z1788 u36 36),Z2776,Z3810⟩,⟨(R u21 Z1080 21),Z2031,(R u121 Z2939 121),(R Z3938 u12 12)⟩⟩,⟨⟨⟨Z175,Z4029,Z175,Z175⟩,(R (R Z1363 u28 28) u59 59),Z2335,Z3318⟩,⟨⟨Z546,Z4130,Z546,Z546⟩,(R Z1550 u96 96),Z2574,Z3619⟩,⟨Z945,(R u37 Z1875 37),Z2811,Z3860⟩,⟨(R u21 Z1133 21),(R u57 Z2070 57),Z3052,Z3957⟩⟩,⟨⟨⟨Z402,Z4047,Z402,Z402⟩,Z1423,Z2369,Z3424⟩,⟨⟨Z651,Z4146,Z651,Z651⟩,Z1597,(R Z2642 u116 116),Z3689⟩,⟨Z990,(R u37 Z1909 37),Z2856,Z3880⟩,⟨(R u32 Z1191 32),(R (R Z2141 u44 44) u58 58),(R u121 Z3144 121),(R Z3975 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3980 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u32 Z1200 32),Z2152,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4054,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1434,Z2374,Z3446⟩,⟨⟨Z690,Z4151,Z690,Z690⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u52 Z2648 52),Z3713⟩,⟨Z1020,(R u101 Z1934 101),(R u52 Z2865 52),Z3886⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4000,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 Z1251 57),(R u108 (R u100 Z2258 100) 108),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z480 u12 12),Z4086,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u85 Z1487 85),Z2399,Z3519⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4167,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1732,(R u37 (R u21 Z2720 21) 37),Z3763⟩,⟨(R u85 Z1062 85),(R u101 Z1986 101),(R Z2911 u116 116),(R Z3926 u12 12)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4016,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1322,Z2299,Z3293⟩,⟨⟨Z507,Z4119,Z507,Z507⟩,Z1518,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3575⟩,⟨Z924,Z1808,Z2793,Z3821⟩,⟨(R u85 Z1106 85),Z2045,(R u121 Z2944 121),Z3943⟩⟩,⟨⟨⟨Z184,Z4034,Z184,Z184⟩,Z1372,Z2345,Z3325⟩,⟨⟨(R u108 Z595 108),Z4135,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u32 Z1558 32),(R Z2592 u122 122),Z3641⟩,⟨Z969,(R u101 Z1890 101),Z2826,Z3867⟩,⟨(R u85 Z1156 85),(R u121 Z2100 121),(R u57 Z3106 57),(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1215,(R (R Z2191 u44 44) u59 59),Z3186⟩,⟨⟨(R u65 Z441 65),Z4058,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1441 u96 96),Z2382,Z3456⟩,⟨⟨Z720,Z4155,Z720,Z720⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u52 Z2654 52),Z3719⟩,⟨Z1036,(R u101 Z1939 101),(R Z2883 u64 64),Z3907⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4004,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1271 121),(R u108 Z2262 108),Z3245⟩,⟨⟨Z491,Z4093,Z491,Z491⟩,Z1496,Z2414,Z3525⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1754 100),(R u101 (R u85 Z2746 85) 101),Z3773⟩,⟨(R u85 Z1069 85),(R u101 Z1998 101),(R u57 Z2927 57),(R Z3931 u12 12)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4021,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1331,(R u101 Z2313 101),Z3302⟩,⟨⟨Z528,Z4123,Z528,Z528⟩,Z1533,(R u121 Z2516 121),Z3610⟩,⟨Z929,(R u108 (R u100 Z1846 100) 108),Z2797,Z3830⟩,⟨(R u85 Z1110 85),Z2053,(R u121 Z3029 121),Z3950⟩⟩,⟨⟨⟨Z284,Z4040,Z284,Z284⟩,Z1388,Z2354,Z3333⟩,⟨⟨(R u108 Z610 108),Z4139,(R u108 Z610 108),(R u108 Z610 108)⟩,(R u32 Z1562 32),(R u52 Z2604 52),Z3651⟩,⟨Z980,(R u101 Z1896 101),Z2839,Z3872⟩,⟨(R u85 Z1167 85),Z2112,(R u57 Z3118 57),(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1224,(R u108 Z2201 108),Z3204⟩,⟨⟨Z459,Z4062,Z459,Z459⟩,(R u21 Z1449 21),Z2387,Z3491⟩,⟨⟨(R Z748 u16 16),Z4159,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u37 (R u1 Z1677 1) 37),(R u52 Z2662 52),Z3742⟩,⟨(R Z1040 u116 116),(R u37 Z1959 37),Z2899,Z3915⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4008,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1288,(R u108 (R u100 Z2266 100) 108),Z3258⟩,⟨⟨Z497,Z4100,Z497,Z497⟩,(R u32 Z1504 32),(R Z2430 u79 79),Z3560⟩,⟨Z898,Z1765,Z2768,Z3793⟩,⟨(R u21 Z1077 21),Z2020,(R u121 Z2936 121),(R Z3935 u12 12)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4026,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1339 u122 122),Z2330,(R Z3315 u96 96)⟩,⟨⟨(R Z533 u12 12),Z4127,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1545,(R u52 Z2557 52),Z3615⟩,⟨Z936,(R u108 (R u100 Z1859 100) 108),Z2803,Z3854⟩,⟨(R u21 Z1130 21),Z2057,(R u121 Z3039 121),Z3954⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u79 79),Z4044,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1392,Z2362,Z3403⟩,⟨⟨(R Z642 u5 5),Z4143,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1572,Z2636,Z3666⟩,⟨Z985,(R u37 Z1906 37),Z2849,Z3876⟩,⟨Z1182,(R (R Z2138 u44 44) u58 58),(R u121 Z3137 121),(R Z3972 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3996,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1235,(R u108 (R u100 Z2254 100) 108),(R Z3209 u122 122)⟩,⟨⟨Z476,Z4082,Z476,Z476⟩,(R u85 Z1475 85),Z2391,Z3505⟩,⟨⟨Z830,Z4163,Z830,Z830⟩,(R u101 (R u65 Z1703 65) 101),Z2700,Z3758⟩,⟨(R u21 Z1052 21),(R u37 Z1969 37),(R Z2907 u116 116),(R Z3921 u12 12)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4012,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1310 u28 28) u58 58),(R u108 Z2272 108),Z3262⟩,⟨⟨Z502,Z4115,Z502,Z502⟩,(R u32 Z1513 32),(R (R Z2456 u44 44) u64 64),Z3569⟩,⟨Z920,(R u100 Z1797 100),Z2778,Z3813⟩,⟨(R u21 Z1083 21),(R Z2034 u36 36),(R u121 Z2940 121),(R Z3939 u12 12)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4030,(R u100 Z177 100),(R u100 Z177 100)⟩,(R (R Z1364 u28 28) u59 59),Z2340,Z3319⟩,⟨⟨Z548,Z4131,Z548,Z548⟩,Z1553,Z2586,Z3620⟩,⟨Z954,(R u37 Z1879 37),Z2814,Z3861⟩,⟨(R u21 Z1140 21),(R u57 Z2074 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3958⟩⟩,⟨⟨⟨Z404,Z4048,Z404,Z404⟩,Z1424,Z2370,Z3427⟩,⟨⟨Z654,Z4147,Z654,Z654⟩,(R (R Z1600 u79 79) u96 96),(R Z2643 u116 116),Z3694⟩,⟨(R u52 Z1002 52),(R u37 Z1910 37),Z2859,Z3881⟩,⟨(R u32 Z1193 32),(R Z2142 u58 58),(R u121 Z3150 121),(R Z3976 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3981,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u32 Z1202 32),(R u108 Z2156 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z429,Z4055,Z429,Z429⟩,Z1435,Z2375,Z3447⟩,⟨⟨(R Z694 u16 16),Z4152,(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u52 Z2649 52),Z3715⟩,⟨Z1023,(R u101 Z1936 101),Z2869,(R Z3895 u12 12)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4001,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1256,(R u108 Z2259 108),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z481 u12 12),Z4088,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u85 Z1488 85),Z2400,Z3521⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1735 u36 36),(R u101 (R u85 Z2736 85) 101),Z3764⟩,⟨(R u85 Z1064 85),(R u101 Z1987 101),(R u57 Z2923 57),(R Z3927 u12 12)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4017,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1325,(R u101 Z2304 101),Z3295⟩,⟨⟨Z512,Z4120,Z512,Z512⟩,Z1519,Z2488,Z3578⟩,⟨Z925,Z1811,Z2794,Z3823⟩,⟨(R u85 Z1107 85),Z2047,(R (R u121 Z2945 121) u122 122),Z3944⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4036,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1373,Z2346,Z3327⟩,⟨⟨(R u108 Z598 108),Z4136,(R u108 Z598 108),(R u108 Z598 108)⟩,(R u32 Z1559 32),(R (R Z2593 u116 116) u122 122),Z3644⟩,⟨Z970,(R u101 Z1891 101),Z2829,Z3868⟩,⟨(R u85 Z1157 85),(R u121 Z2102 121),(R u57 Z3111 57),(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3985,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1218,(R (R Z2193 u44 44) u59 59),Z3192⟩,⟨⟨(R u65 Z447 65),Z4059,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1442 u96 96),Z2383,Z3460⟩,⟨⟨Z722,Z4156,Z722,Z722⟩,Z1659,(R u52 Z2656 52),Z3722⟩,⟨(R Z1037 u116 116),(R u101 Z1941 101),Z2887,Z3908⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4005,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1274 121),(R u108 (R u100 Z2263 100) 108),Z3246⟩,⟨⟨Z492,Z4096,Z492,Z492⟩,Z1500,Z2416,Z3545⟩,⟨Z883,Z1757,Z2753,Z3774⟩,⟨(R u85 Z1073 85),Z2009,(R u57 Z2928 57),(R Z3932 u12 12)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1336 u122 122),(R u101 Z2320 101),Z3304⟩,⟨⟨Z530,Z4124,Z530,Z530⟩,Z1536,Z2537,Z3612⟩,⟨Z930,(R u108 (R u100 Z1849 100) 108),Z2798,Z3833⟩,⟨(R u85 Z1111 85),(R u100 Z2054 100),(R u121 Z3036 121),Z3951⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4041,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1389,Z2358,Z3337⟩,⟨⟨Z612,Z4140,Z612,Z612⟩,(R u32 Z1563 32),Z2613,Z3661⟩,⟨Z981,(R u101 Z1898 101),Z2840,Z3873⟩,⟨(R u85 Z1168 85),Z2117,(R u57 Z3124 57),(R Z3968 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3991,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1229 u96 96),Z2222,(R Z3205 u122 122)⟩,⟨⟨Z465,Z4063,Z465,Z465⟩,(R u21 Z1452 21),Z2388,Z3495⟩,⟨⟨(R Z749 u16 16),Z4160,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u37 (R u1 Z1678 1) 37),(R u52 Z2665 52),Z3746⟩,⟨(R Z1041 u116 116),(R u37 Z1960 37),Z2900,(R Z3918 u12 12)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4009,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1294,(R u108 (R u100 Z2267 100) 108),Z3259⟩,⟨⟨Z498,Z4101,Z498,Z498⟩,Z1507,(R Z2431 u79 79),Z3563⟩,⟨Z901,Z1782,Z2770,Z3794⟩,⟨(R u21 Z1078 21),Z2025,(R u121 Z2937 121),(R Z3936 u12 12)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4027,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1340 u122 122),Z2332,(R Z3316 u96 96)⟩,⟨⟨(R Z534 u12 12),Z4128,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1546,Z2560,Z3616⟩,⟨Z941,(R (R u100 Z1867 100) u116 116),Z2804,Z3858⟩,⟨(R u21 Z1131 21),Z2064,(R u121 Z3040 121),Z3955⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),Z4045,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1393,Z2365,Z3412⟩,⟨⟨(R Z643 u5 5),Z4144,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1579,Z2639,Z3668⟩,⟨Z988,(R u37 Z1907 37),Z2850,Z3878⟩,⟨(R u32 Z1187 32),(R Z2139 u44 44),(R u121 Z3138 121),(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3997,Z35,Z35⟩,(R u57 Z1239 57),(R u108 Z2255 108),(R Z3210 u122 122)⟩,⟨⟨Z477,Z4083,Z477,Z477⟩,(R u85 Z1478 85),Z2392,Z3508⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4164,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),Z3759⟩,⟨(R u21 Z1053 21),(R u37 Z1970 37),(R Z2908 u116 116),(R Z3922 u12 12)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4013,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1311 u28 28) u58 58),Z2276,Z3263⟩,⟨⟨Z503,Z4116,Z503,Z503⟩,(R u32 Z1514 32),(R (R Z2457 u16 16) u44 44),Z3570⟩,⟨Z921,(R u100 Z1798 100),Z2790,Z3816⟩,⟨(R u21 Z1085 21),(R u100 Z2042 100),(R u121 Z2941 121),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4031,(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R Z1365 u28 28) u59 59),Z2341,Z3321⟩,⟨⟨Z554,Z4132,Z554,Z554⟩,(R u32 Z1554 32),(R (R Z2588 u116 116) u122 122),Z3632⟩,⟨Z959,(R u37 Z1885 37),Z2815,Z3863⟩,⟨(R u21 Z1142 21),(R u57 Z2076 57),(R u108 Z3088 108),Z3959⟩⟩,⟨⟨⟨Z405,Z4049,Z405,Z405⟩,Z1428,Z2371,Z3430⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4148,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R (R Z1603 u79 79) u96 96),(R Z2644 u116 116),Z3707⟩,⟨(R Z1010 u28 28),(R u37 Z1911 37),(R u52 Z2860 52),Z3882⟩,⟨(R u32 Z1196 32),(R (R Z2143 u44 44) u58 58),Z3155,(R Z3977 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
