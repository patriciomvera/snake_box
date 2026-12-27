import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2730340 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 136901614297257) (lf 2056403) (lf 139651399532616)) (node (lf 99516071190661) (lf 15369609413) (lf 3416479) (lf 99516071190661)) (node (lf 1351843) (lf 6107619411) (lf 10200793112) (lf 1351843)) (node (lf 7449600047) (lf 123709958095056) (lf 15436374118) (lf 7449600047))) (node (node (lf 11074183301) (lf 12819341499) (lf 16712122552) (lf 16644866148)) (node (lf 118207768879239) (lf 8486430125394151096454) (lf 3424565) (lf 118207768879239)) (node (lf 6641602578041397330052) (lf 135804653068487) (lf 16644243480) (lf 6641602578041397330052)) (node (lf 7084346957107568115856) (lf 1108012517094375590) (lf 105565196386356) (lf 7084346957107568115856))) (node (node (lf 110511187370117) (lf 139100906021045) (lf 16980353213) (lf 110511187370117)) (node (lf 102265051635858) (lf 1053962173398220994) (lf 3342667) (lf 102265051635858)) (node (lf 8486285992611741450374) (lf 68725987057755) (lf 286750) (lf 8486285992611741450374)) (node (lf 103916265447603) (lf 13429720636300764741676) (lf 138550679928886) (lf 103916265447603))) (node (node (lf 12013723795) (lf 1581121) (lf 2072825) (lf 12013723795)) (node (lf 4362330129) (lf 16040845519) (lf 3441021) (lf 4362330129)) (node (lf 1433773) (lf 53332690001951) (lf 11274616867) (lf 1433773)) (node (lf 105015777091751) (lf 1958125) (lf 15033983072) (lf 105015777091751)))) (node (node (node (lf 1597573) (lf 136902151184565) (lf 1728691) (lf 16644751446)) (node (lf 12147990677) (lf 1630279) (lf 3383707) (lf 12147990677)) (node (lf 1351717) (lf 14698602707) (lf 98966247473176) (lf 1351717)) (node (lf 11745419407) (lf 130307497435301) (lf 16912449571) (lf 11745419407))) (node (node (lf 11208302727) (lf 12550824091) (lf 17114833147) (lf 16644882534)) (node (lf 819738705199775878) (lf 936859236700815496) (lf 3424567) (lf 819738705199775878)) (node (lf 30239321546759) (lf 1108007568553951382) (lf 10469269532) (lf 30239321546759)) (node (lf 3691405331) (lf 6913040425) (lf 15772057652) (lf 3691405331))) (node (node (lf 110512261243017) (lf 139100905971885) (lf 1720444884832075838) (lf 110512261243017)) (node (lf 1946378261) (lf 15906513101) (lf 3490139) (lf 1946378261)) (node (lf 101716168335525) (lf 123709890977949) (lf 12214255646) (lf 101716168335525)) (node (lf 101716973625493) (lf 139104127590605) (lf 109964048269376) (lf 101716973625493))) (node (node (lf 29138736029715) (lf 581699) (lf 2040033) (lf 29138736029715)) (node (lf 4362313753) (lf 53331750412361) (lf 3383707) (lf 4362313753)) (node (lf 1925295) (lf 69825364418639) (lf 12215148598) (lf 1925295)) (node (lf 9076653869361651925142) (lf 1941681) (lf 2031683) (lf 9076653869361651925142)))) (node (node (node (lf 1335443) (lf 106115288604825) (lf 16712130775) (lf 126458870415456)) (node (lf 30238650343447) (lf 113812943986823) (lf 3211559) (lf 30238650343447)) (node (lf 55528894341157) (lf 14765670596) (lf 13087473688) (lf 55528894341157)) (node (lf 35737416622121) (lf 129757741613220) (lf 98967321215016) (lf 35737416622121))) (node (node (lf 13356032135) (lf 35738221977645) (lf 16846119099) (lf 2031851)) (node (lf 101715094462601) (lf 114362699776136) (lf 3391803) (lf 101715094462601)) (node (lf 96218610196615) (lf 104576584825608357357961242) (lf 10469531676) (lf 96218610196615)) (node (lf 12550856883) (lf 893035) (lf 12214362166) (lf 12550856883))) (node (node (lf 792713258540826760) (lf 35738356211743) (lf 17114816703) (lf 792713258540826760)) (node (lf 990878240020267148) (lf 7449731143) (lf 3309933) (lf 990878240020267148)) (node (lf 97318121808009) (lf 15101304989) (lf 14362001438) (lf 97318121808009)) (node (lf 846776247694688404) (lf 13503516619794991923246) (lf 126456722931776) (lf 846776247694688404))) (node (node (lf 86321931657363) (lf 1630403) (lf 1144052860462039232) (lf 86321931657363)) (node (lf 6510092317) (lf 15101206735) (lf 3539327) (lf 6510092317)) (node (lf 7315234853) (lf 140202699612375) (lf 1597603) (lf 7315234853)) (node (lf 106115288719541) (lf 1007667) (lf 17046683715) (lf 106115288719541)))) (node (node (node (lf 10000343173) (lf 7084382990303170461848) (lf 17114783927) (lf 138553498501216)) (node (lf 47832446984199) (lf 127008023109831) (lf 3309867) (lf 47832446984199)) (node (lf 99517145063557) (lf 1761367) (lf 125354526933016) (lf 99517145063557)) (node (lf 11879686313) (lf 131407143297191) (lf 15771959336) (lf 11879686313))) (node (node (lf 110512261111943) (lf 68723570810909) (lf 1711436586065690684) (lf 16913465468)) (node (lf 828746454143238280) (lf 1794253) (lf 3522881) (lf 828746454143238280)) (node (lf 127004935774343) (lf 14967070931) (lf 126454307012636) (lf 127004935774343)) (node (lf 1387141674136125476) (lf 1958123) (lf 125356540198966) (lf 1387141674136125476))) (node (node (lf 10403094675) (lf 69823216672815) (lf 2089209) (lf 10403094675)) (node (lf 4362330141) (lf 16040730831) (lf 3219847) (lf 4362330141)) (node (lf 828759099802173576) (lf 16980353181) (lf 1925150) (lf 828759099802173576)) (node (lf 1396149973036711958) (lf 16040714415) (lf 139650862661696) (lf 1396149973036711958))) (node (node (lf 12147925139) (lf 125907840344261) (lf 3252619) (lf 12147925139)) (node (lf 1335331) (lf 15101206729) (lf 123154966773776) (lf 1335331)) (node (lf 15906218149) (lf 1144036915530088654) (lf 15033172003) (lf 15906218149)) (node (lf 106115288719529) (lf 2023651) (lf 126457259802696) (lf 106115288719529))))) (node (node (node (node (lf 1106053) (lf 136901614297241) (lf 2056371) (lf 123159664394326)) (node (lf 10268876933) (lf 13758931077) (lf 3449251) (lf 10268876933)) (node (lf 1368227) (lf 1761491) (lf 10200834072) (lf 1368227)) (node (lf 11879702695) (lf 15504023779) (lf 1925283) (lf 11879702695))) (node (node (lf 13221666949) (lf 12685107355) (lf 2056315) (lf 138553766936676)) (node (lf 118209782161559) (lf 8486466157489704943750) (lf 3522869) (lf 118209782161559)) (node (lf 8412490009117514285188) (lf 135804653068439) (lf 138548666662936) (lf 8412490009117514285188)) (node (lf 1466419) (lf 1108016365720617126) (lf 12080144436) (lf 1466419))) (node (node (lf 110512261111941) (lf 106115557138589) (lf 1139548160517701820) (lf 110512261111941)) (node (lf 119859250954395) (lf 7315628109) (lf 3359063) (lf 119859250954395)) (node (lf 8486322024707295297670) (lf 68725987057741) (lf 1335326) (lf 8486322024707295297670)) (node (lf 101716973740197) (lf 16980484325) (lf 139650191573046) (lf 101716973740197))) (node (node (lf 14161207443) (lf 1441187619047702576) (lf 16980582593) (lf 14161207443)) (node (lf 6509813777) (lf 16040714383) (lf 3506557) (lf 6509813777)) (node (lf 1417379) (lf 69825498701903) (lf 12080021539) (lf 1417379)) (node (lf 101717107859607) (lf 16040960209) (lf 15302418532) (lf 101717107859607)))) (node (node (node (lf 1204359) (lf 101716973658265) (lf 1126035161941164210) (lf 138552827412566)) (node (lf 12147925125) (lf 56630687899719) (lf 3178773) (lf 12147925125)) (node (lf 29140078370853) (lf 14430134419) (lf 100065759117336) (lf 29140078370853)) (node (lf 16040452263) (lf 129757741859012) (lf 16912769148) (lf 16040452263))) (node (node (lf 13355786375) (lf 16845856923) (lf 16980599003) (lf 138553901154406)) (node (lf 963870385950048390) (lf 936859236700815496) (lf 3506487) (lf 963870385950048390)) (node (lf 56628540153895) (lf 1108003719927611542) (lf 10940022812) (lf 56628540153895)) (node (lf 12282405043) (lf 6912811049) (lf 16644472884) (lf 12282405043))) (node (node (lf 6198790635083801870468) (lf 139100905971869) (lf 1720444884831944766) (lf 6198790635083801870468)) (node (lf 6241361947) (lf 14832738501) (lf 3318163) (lf 6241361947)) (node (lf 92919941079177) (lf 16980353243) (lf 12885426206) (lf 92919941079177)) (node (lf 846777897163571364) (lf 139104127590573) (lf 117660629778496) (lf 846777897163571364))) (node (node (lf 29139004465171) (lf 680003) (lf 2040001) (lf 29139004465171)) (node (lf 6509797401) (lf 53331750395977) (lf 3408255) (lf 6509797401)) (node (lf 1532067) (lf 69825364418591) (lf 12885426211) (lf 1532067)) (node (lf 9076626847213796245654) (lf 1712305) (lf 2031811) (lf 9076626847213796245654)))) (node (node (node (lf 1597587) (lf 136902151184553) (lf 16712130743) (lf 15033262176)) (node (lf 47832447000599) (lf 127008023060679) (lf 3309863) (lf 47832447000599)) (node (lf 55528894275589) (lf 14765670548) (lf 109961363914776) (lf 55528894275589)) (node (lf 35737416605737) (lf 1892455) (lf 105564391079976) (lf 35737416605737))) (node (node (lf 84122371432583) (lf 35738221977629) (lf 9372081034554964132026) (lf 16912449643)) (node (lf 828746454143238280) (lf 12175328519692063703106) (lf 3522875) (lf 828746454143238280)) (node (lf 127005338443943) (lf 14967087323) (lf 13087506460) (lf 127005338443943)) (node (lf 12282388627) (lf 909419) (lf 13087719478) (lf 12282388627))) (node (node (lf 936845489248256140) (lf 69823350956087) (lf 9408965512754617893054) (lf 936845489248256140)) (node (lf 990895282651873428) (lf 7449862223) (lf 3211631) (lf 990895282651873428)) (node (lf 101716168319113) (lf 123709890863261) (lf 15033171998) (lf 101716168319113)) (node (lf 846777897163456660) (lf 17114718439) (lf 15772155968) (lf 846777897163456660))) (node (node (lf 99516071190675) (lf 1728707) (lf 3162371) (lf 99516071190675)) (node (lf 4362280977) (lf 14027448465) (lf 83572547584016) (lf 4362280977)) (node (lf 11879686309) (lf 140202699579599) (lf 13422362659) (lf 11879686309)) (node (lf 101717107974313) (lf 679987) (lf 17047249022) (lf 101717107974313)))) (node (node (node (lf 11074084997) (lf 9150449853405433495704) (lf 16577781975) (lf 139653010145376)) (node (lf 100615582834835) (lf 118211393151111) (lf 3211569) (lf 100615582834835)) (node (lf 125906229469349) (lf 1540282755446358086) (lf 126454038577176) (lf 125906229469349)) (node (lf 12953460905) (lf 1108016365720846534) (lf 16644374568) (lf 12953460905))) (node (node (lf 84122371432581) (lf 106115557187765) (lf 1711436586065559612) (lf 17047683198)) (node (lf 101165338640520) (lf 1695939) (lf 3547567) (lf 101165338640520)) (node (lf 127005875364007) (lf 16846151899) (lf 15771861020) (lf 127005875364007)) (node (lf 1387141674136125460) (lf 1925347) (lf 126456051843126) (lf 1387141674136125460))) (node (node (lf 12013707411) (lf 69823216672799) (lf 17114800321) (lf 12013707411)) (node (lf 6509813789) (lf 14027448463) (lf 3375485) (lf 6509813789)) (node (lf 828759099802157192) (lf 9298167940976811278492) (lf 2031646) (lf 828759099802157192)) (node (lf 1396146124410372118) (lf 140203773452495) (lf 14362001475) (lf 1396146124410372118))) (node (node (lf 86321931657349) (lf 15369576645) (lf 3293443) (lf 86321931657349)) (node (lf 303139) (lf 14027399313) (lf 16644177936) (lf 303139)) (node (lf 15906349229) (lf 1843297) (lf 15033720928) (lf 15906349229)) (node (lf 106115288719513) (lf 2023635) (lf 15772221512) (lf 106115288719513))))) (node (node (node (node (lf 1204357) (lf 106115288703145) (lf 1859795) (lf 126458199326806)) (node (lf 12147957909) (lf 15369543813) (lf 3514795) (lf 12147957909)) (node (lf 1466531) (lf 1794259) (lf 10939990040) (lf 1466531)) (node (lf 12819243183) (lf 8634112179769926238370) (lf 2031651) (lf 12819243183))) (node (node (lf 13221798021) (lf 16845873339) (lf 8523849851) (lf 139653278580836)) (node (lf 118209782145171) (lf 114912455614601) (lf 3359031) (lf 118209782145171)) (node (lf 1368103) (lf 1108007568553951430) (lf 139648178307096) (lf 1368103)) (node (lf 3691421747) (lf 9076870067985174806694) (lf 117659824472116) (lf 3691421747))) (node (node (lf 92919001391241) (lf 106115557073053) (lf 2089087) (lf 92919001391241)) (node (lf 119859250946194) (lf 14027432133) (lf 3424599) (lf 119859250946194)) (node (lf 1384489) (lf 68725987057693) (lf 11274616862) (lf 1384489)) (node (lf 103915996995749) (lf 15906676941) (lf 12885450816) (lf 103915996995749))) (node (node (lf 7748434236364146507923) (lf 12953559225) (lf 2072801) (lf 7748434236364146507923)) (node (lf 6510092319) (lf 8781650092566125265038) (lf 3539325) (lf 6510092319)) (node (lf 1925293) (lf 69825498701855) (lf 12080930868) (lf 1925293)) (node (lf 7010591510958326464662) (lf 1958097) (lf 15436636262) (lf 7010591510958326464662)))) (node (node (node (lf 1335431) (lf 136901614280873) (lf 17114800375) (lf 139652339056726)) (node (lf 6641530511650192507012) (lf 118211393167559) (lf 3195163) (lf 6641530511650192507012)) (node (lf 29139809902597) (lf 14698569875) (lf 105563317338136) (lf 29139809902597)) (node (lf 16040583343) (lf 129757741858980) (lf 17046683683) (lf 16040583343))) (node (node (lf 11208417415) (lf 1548349) (lf 17114816731) (lf 139653412798566)) (node (lf 1253401) (lf 110514207752328) (lf 3522871) (lf 1253401)) (node (lf 88859811084653856798556166) (lf 1108007568553853078) (lf 98966515908636) (lf 88859811084653856798556166)) (node (lf 12550840499) (lf 6778593321) (lf 139650057355316) (lf 12550840499))) (node (node (lf 86321394720901) (lf 9298023808194401632412) (lf 1720444884026638398) (lf 86321394720901)) (node (lf 6241361941) (lf 15906611405) (lf 3490145) (lf 6241361941)) (node (lf 101716705222823) (lf 14832853149) (lf 1597470) (lf 101716705222823)) (node (lf 846777897163571348) (lf 130307497500845) (lf 123158187999296) (lf 846777897163571348))) (node (node (lf 29139004497941) (lf 811075) (lf 16711950529) (lf 29139004497941)) (node (lf 4362313745) (lf 123709085573321) (lf 3441023) (lf 4362313745)) (node (lf 1053944579064430754) (lf 123710025195735) (lf 12886237248) (lf 1053944579064430754)) (node (lf 9076653869361651826838) (lf 130857723101360) (lf 16912449603) (lf 9076653869361651826838)))) (node (node (node (lf 873787397950718084) (lf 136902151184537) (lf 17114783975) (lf 15772418144)) (node (lf 47832446984211) (lf 118210990497927) (lf 3195179) (lf 47832446984211)) (node (lf 88255274378863047984037892) (lf 14094467220) (lf 117657945423896) (lf 88255274378863047984037892)) (node (lf 11215841098488869093392) (lf 61029808136231) (lf 123156577386536) (lf 11215841098488869093392))) (node (node (lf 92919001325703) (lf 68723839311925) (lf 2072701) (lf 16913358972)) (node (lf 84122707067016) (lf 1695949) (lf 3375425) (lf 84122707067016)) (node (lf 100616656707719) (lf 16846135515) (lf 109961632350236) (lf 100616656707719)) (node (lf 6863008549520194945170) (lf 1007723) (lf 109963377180726) (lf 6863008549520194945170))) (node (node (lf 936845489248239752) (lf 69823350956079) (lf 17114833145) (lf 936845489248239752)) (node (lf 990895282651824268) (lf 14027448519) (lf 3359091) (lf 990895282651824268)) (node (lf 828759099802173604) (lf 16980353229) (lf 15301640222) (lf 828759099802173604)) (node (lf 1499191) (lf 16040911055) (lf 16644571200) (lf 1499191))) (node (node (lf 10268876947) (lf 1859779) (lf 3187075) (lf 10268876947)) (node (lf 6510092313) (lf 123709085556937) (lf 85771570872336) (lf 6510092313)) (node (lf 12685025453) (lf 1008928926708973774) (lf 14362001443) (lf 12685025453)) (node (lf 101717107974297) (lf 1666398938913718322) (lf 117661166649416) (lf 101717107974297)))) (node (node (node (lf 13221568645) (lf 4228341787) (lf 16577781943) (lf 126459138850916)) (node (lf 118207768879251) (lf 127008023044231) (lf 3375413) (lf 118207768879251)) (node (lf 125906229502117) (lf 1540282755446358038) (lf 10201423896) (lf 125906229502117)) (node (lf 11879653521) (lf 1108016365720846502) (lf 138549740404776) (lf 11879653521))) (node (node (lf 92918464454789) (lf 106115557187741) (lf 1711436585126035516) (lf 139654889193596)) (node (lf 101165338624136) (lf 1794255) (lf 3195211) (lf 101165338624136)) (node (lf 127005875298439) (lf 9224371956933029675162) (lf 16644276252) (lf 127005875298439)) (node (lf 11363464594523139899412) (lf 2056427) (lf 15772074038) (lf 11363464594523139899412))) (node (node (lf 14161191059) (lf 106115691405495) (lf 2089185) (lf 14161191059)) (node (lf 4362330137) (lf 14966972615) (lf 3391869) (lf 4362330137)) (node (lf 385069) (lf 1826911) (lf 16912449566) (lf 385069)) (node (lf 1396149973036613654) (lf 140203773452463) (lf 14362894422) (lf 1396149973036613654))) (node (node (lf 99516339658901) (lf 13490495621) (lf 3326211) (lf 99516339658901)) (node (lf 319523) (lf 15101206673) (lf 138548129792016) (lf 319523)) (node (lf 3288719399) (lf 6510338141) (lf 15302156388) (lf 3288719399)) (node (lf 136902151184567) (lf 2023603) (lf 16644636744) (lf 136902151184567))))) (node (node (node (node (lf 1335429) (lf 106115288703129) (lf 1859763) (lf 15772336214)) (node (lf 10537312389) (lf 8412634141899923931268) (lf 3547567) (lf 10537312389)) (node (lf 1859747) (lf 1728659) (lf 92369177608216) (lf 1859747)) (node (lf 12819226791) (lf 1876069) (lf 2031779) (lf 12819226791))) (node (node (lf 10134560903) (lf 16845889723) (lf 8389615675) (lf 15772467302)) (node (lf 118209782145159) (lf 114362699792580) (lf 3408183) (lf 118209782145159)) (node (lf 30239724216359) (lf 999917328870719638) (lf 10469228572) (lf 30239724216359)) (node (lf 3959873587) (lf 6913040457) (lf 123157382692916) (lf 3959873587))) (node (node (lf 110511187435657) (lf 103915996946589) (lf 1720444884832075870) (lf 110511187435657)) (node (lf 1286173) (lf 14832771277) (lf 3490135) (lf 1286173)) (node (lf 26940786663461) (lf 15101305051) (lf 12080021534) (lf 26940786663461)) (node (lf 103916265447589) (lf 15906676909) (lf 13087801408) (lf 103916265447589))) (node (node (lf 1220629) (lf 869299194305118384) (lf 2072769) (lf 1220629)) (node (lf 1946361873) (lf 1712209) (lf 3359103) (lf 1946361873)) (node (lf 1532079) (lf 69825364451415) (lf 12214255651) (lf 1532079)) (node (lf 9076653869361651925158) (lf 1941713) (lf 1925187) (lf 9076653869361651925158)))) (node (node (node (lf 1597575) (lf 136901614280857) (lf 16712130791) (lf 125359358771296)) (node (lf 1237015) (lf 127007486189767) (lf 3178789) (lf 1237015)) (node (lf 55528894308389) (lf 14832672917) (lf 10201096216) (lf 55528894308389)) (node (lf 1450033) (lf 125909249589412) (lf 17046986878) (lf 1450033))) (node (node (lf 13355901063) (lf 35738222026805) (lf 17114816699) (lf 2031723)) (node (lf 101715094462613) (lf 114362699792520) (lf 3359035) (lf 101715094462613)) (node (lf 100617059377319) (lf 6376104027) (lf 105563585773596) (lf 100617059377319)) (node (lf 12148170899) (lf 1925227) (lf 105565330604086) (lf 12148170899))) (node (node (lf 95118293082253) (lf 1564735) (lf 17114816735) (lf 95118293082253)) (node (lf 121508719730829) (lf 1695823) (lf 3514795) (lf 121508719730829)) (node (lf 101716168335497) (lf 15101305037) (lf 13422362654) (lf 101716168335497)) (node (lf 828761849185206420) (lf 9298226494919463764140) (lf 125357211287616) (lf 828761849185206420))) (node (node (lf 10182728842672787832836) (lf 1614019) (lf 1843393) (lf 10182728842672787832836)) (node (lf 6509797393) (lf 14027448521) (lf 3506559) (lf 6509797393)) (node (lf 1417261) (lf 123710025162959) (lf 1597475) (lf 1417261)) (node (lf 9076653868811560468630) (lf 1007699) (lf 16913031292) (lf 9076653868811560468630)))) (node (node (node (lf 2483200005) (lf 136901614182553) (lf 17114783959) (lf 16644833376)) (node (lf 47832447049751) (lf 127007083520135) (lf 3244331) (lf 47832447049751)) (node (lf 99517413531813) (lf 14765555860) (lf 123155503644696) (lf 99517413531813)) (node (lf 11879702697) (lf 127008828350631) (lf 11275165736) (lf 11879702697))) (node (node (lf 110511187370119) (lf 68723570810925) (lf 1711436586065690716) (lf 17047576702)) (node (lf 101165338640532) (lf 1679555) (lf 3408193) (lf 101165338640532)) (node (lf 127005875314855) (lf 14832853147) (lf 123155772080156) (lf 127005875314855)) (node (lf 1482805) (lf 1941739) (lf 123157516910646) (lf 1482805))) (node (node (lf 10134659219) (lf 69823350956063) (lf 2089213) (lf 10134659219)) (node (lf 2080612377) (lf 14966989007) (lf 3449251) (lf 2080612377)) (node (lf 828755251310133384) (lf 14832738461) (lf 15435874334) (lf 828755251310133384)) (node (lf 1396149973036711974) (lf 16040911023) (lf 138551351017536) (lf 1396149973036711974))) (node (node (lf 10537312403) (lf 13758963909) (lf 3227907) (lf 10537312403)) (node (lf 6510092305) (lf 14027432137) (lf 9663922192) (lf 6510092305)) (node (lf 12684992677) (lf 1144037465621479630) (lf 14362632278) (lf 12684992677)) (node (lf 136901614297269) (lf 2056439) (lf 123158724870216) (lf 136901614297269)))) (node (node (node (lf 13221601413) (lf 94905178124558541550665754) (lf 16577650871) (lf 15772450916)) (node (lf 100615582834823) (lf 7896134315035445444742) (lf 3391797) (lf 100615582834823)) (node (lf 125906229436549) (lf 1540282755446259734) (lf 15771828248) (lf 125906229436549)) (node (lf 12953460881) (lf 1071983720075411622) (lf 100067638165556) (lf 12953460881))) (node (node (lf 92919001325701) (lf 103916399665309) (lf 16980484317) (lf 92919001325701)) (node (lf 10404368998033204142098) (lf 1794243) (lf 3293515) (lf 10404368998033204142098)) (node (lf 6715398561535624495238) (lf 1810525) (lf 138548935098396) (lf 6715398561535624495238)) (node (lf 1387141674136010772) (lf 1941613) (lf 16644489270) (lf 1387141674136010772))) (node (node (lf 10403111059) (lf 106115691372719) (lf 2089153) (lf 10403111059)) (node (lf 6509813785) (lf 16040714439) (lf 3416479) (lf 6509813785)) (node (lf 10994736881380318609442) (lf 69825498701911) (lf 17046683678) (lf 10994736881380318609442)) (node (lf 101717107957927) (lf 9372022478413690945710) (lf 15033172035) (lf 101717107957927))) (node (node (lf 10537345173) (lf 125907571875973) (lf 3350935) (lf 10537345173)) (node (lf 417827) (lf 1728595) (lf 85772107743256) (lf 417827)) (node (lf 7449485359) (lf 1585320401457348688) (lf 15435874339) (lf 7449485359)) (node (lf 101717107875993) (lf 2056419) (lf 138551887888456) (lf 101717107875993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7b231fc28b0635 0x112a0f2c1e507fa 0x190612d81ed884a 0x130a321c3ef0895) (w 0x13a4252464589d2 0x19061b286408c8f 0x75a324c4df09b9 0x4540af8259024e)) (q (w 0x11d423c848f092e 0x456000847308ee 0x49e1fe84070739 0x34406a82230189) (w 0x112c1f881d8818b 0x120c24284ed0956 0xc72068c4c5098e 0x1dc00a422387e6))) (q (q (w 0x96618883130046 0x11de04b81a503b1 0xa8223cc4170651 0x123e19383290836) (w 0x136c24bc4e909cd 0x10941b5843b0896 0xc9c1fd832c89cf 0xcb61b7828d064f)) (q (w 0x22c325c27d0629 0x193e03681ba8c9b 0x19462ea82170b25 0x12da329c0850625) (w 0x854328465589be 0x12f626c84bc8caf 0x194432b82110b35 0x122426a83f48ca3)))) (q (q (q (w 0x82c107859a87eb 0x195e26b84a089ab 0x133232cc6470939 0x195424f44cd899e) (w 0x196e149832a8cab 0x141c28682130a41 0xfbc223465d8ca2 0x198613b83108cbf)) (q (w 0x13542c882170b55 0x1646129844a89ab 0x14b2246c4d90919 0xff40e64663810a) (w 0x199e13b83168ccb 0x12fa334c4130841 0x57c15984990996 0x19ae02d80148933))) (q (q (w 0x7a2336c0790029 0xc0c189466f849e 0x19ce321831a8ce3 0xc4a331c07f0cc5) (w 0xd5c160467586b2 0xb141574677869a 0x137c24f42c5855a 0x161c2f580148cf3)) (q (w 0xd5c03b83168bd7 0x10240f5467b84ee 0xb2c160467d87f6 0x190c18e467f8666) (w 0x28404e80148d03 0x150c2a680148d07 0x15360cd81588a87 0x82409f81670369))))) (q (q (q (q (w 0x1382342c1030426 0x10ec0dd86578cae 0x1a1e03683450472 0x10ea33bc67704b1) (w 0x22c33646898cae 0x1a2e1a2843a8cdb 0x934158801b03a1 0x9dc18b8355058e)) (q (w 0xc1418382c1002a 0xcd4205468d8812 0x5416081af0d1f 0xc54189827d04ee) (w 0xc5a346c66d0d1a 0x541ab8277010e 0x19dc18283070582 0x199e1ab86668d23))) (q (q (w 0xfb2349c3050582 0x1d400a4695879e 0x11c05d46978106 0x1a6e07285508d33) (w 0x19dc141833506b5 0x102c141c3150626 0xca20dac683036a 0x2740da469d8606)) (q (w 0x19fc18941b5815e 0x1a5e34b867f862a 0x59c19d844f0865 0x191c26d444f82d2) (w 0x13fc06c85008d3f 0x1a860b483030cee 0x1a8e18186970651 0x94c21d869f03ad)))) (q (q (q (w 0xa0c341469f884a 0x1492057c303015e 0x7dc285428388b2 0x83c2cf46838a12) (w 0x6d22cfc6830406 0x16f409f86a302ce 0x1a0e18181030406 0x147c33b80f109fd)) (q (w 0xdec18186830d4b 0x167c0db81450206 0x123e33f848e8d07 0x197418181030d49) (w 0x2f2352c40f0842 0x9ec1c746a780f6 0x42408785190d53 0x1ab6218840a8d57))) (q (q (w 0xd540df86890a45 0xc541888067067e 0x9dc17b82b08d5f 0x19dc04486928d63) (w 0x4fc0b081670d1a 0xd1434481b88d1b 0x109429246898472 0x1aac10c868908b6)) (q (w 0x14240d281d5028a 0x141c0a786b08d27 0x3c4286414f8d26 0x148c359c4630d63) (w 0x1094141414f829e 0x148c35586890d6b 0x114c29246b788c2 0xc6c1ae86b986be)))))) (q (q (q (q (q (w 0x10ec26d84890986 0x148c1a286b707e2 0x1434283823308c2 0x142c0fe820103c2) (w 0x1aee2108509029e 0x82410681f70d19 0x1aea346c4210206 0xfc41f986af0802)) (q (w 0x143411982770d6e 0x80428386ab03fa 0x1424210814f0a16 0xfcc0dd414f8512) (w 0x120c26184a10636 0x10ec26d84e10912 0x8e41a2806706be 0x10b429183130a4a))) (q (q (w 0xc14211842b066a 0x1a4c078865c885b 0x1084189834b0a46 0x1a143584693860a) (w 0x77c285869300b6 0xb04182842d0816 0x13fc3468509029e 0xa3c28a84210d22)) (q (w 0x103c14482710526 0xe5c1cc80310206 0x8c335414f8a3e 0x1acc1ad83110626) (w 0x31c081837b0816 0xc6c12786b8885b 0x129625284c303ae 0x122426d86b50875)))) (q (q (q (w 0x1acc2918345094a 0x19ae2308522894b 0x1292348c1fd0d61 0xbfc348850b034a) (w 0x4941448271085a 0x148a216c4210062 0x8cc11c850d08c6 0xc6c1b0850088c7)) (q (w 0x130c25081bb07e6 0x136c27084890906 0xd14189843b00ce 0x108c230852306b6) (w 0xaf416e842d0802 0xa241388319053e 0x118c063803106f6 0x8c02b8014885b))) (q (q (w 0xcec18883130652 0x123a231c303066a 0x864342806100b6 0x118c205848f83be) (w 0xc0c35282c1028a 0x9c421685150532 0xe5c1cc80310206 0x103c210814f0a3e)) (q (w 0xc0c247442d8a12 0x4fc359844e891f 0x1184341444f8206 0x113c0ea81fd0a1a) (w 0x113e0a282b50842 0x128622d81670865 0x78c10c813f0d66 0x123c205844f0652))))) (q (q (q (q (w 0xa7c3528303028a 0x9c421682b50572 0x147c1cb80310206 0x10b62078421029e) (w 0x40c10c84a1027d 0x8d434f8282889f 0x69422781450cba 0x148c28f81250a16)) (q (w 0x39428044a18a12 0x7f4270c50d094b 0xaf419f83590942 0x9c4200867704b2) (w 0x108428f80310206 0x96621684ff081e 0xf4415984bd09a5 0xd0c1a082550803))) (q (q (w 0x13b421d81ed088e 0x1314244848309b6 0xd7c212831b0986 0xb3c16e84530a4a) (w 0xbfc1818515053e 0x8640f081df0816 0xa241388261046a 0x148c287851d0062)) (q (w 0xc0c33b41df8a12 0xc40818271053e 0x1084235821883c3 0x77a12ac145081e) (w 0x9540fe850d08c2 0xe5c1cc8393028a 0x53c12c840f0842 0x13b4263867283bf)))) (q (q (q (w 0x12a42558483090a 0x956129835f03ae 0x4dc28581a50506 0x14540ef865d0a0e) (w 0x10b427f81e10532 0x147c09282890a12 0x53e2078421029e 0x77e27684d70989)) (q (w 0xfc41f985910636 0x1a820f0c35f04aa 0x14940f085150532 0x167c286813f08b2) (w 0x6dc104820d03ee 0xa241388421029e 0xc40928103081e 0x13b426b84a8829f))) (q (q (w 0x96622581d704ab 0x906120824902d9 0x73a124c1a50371 0xd7c18d42838356) (w 0xbfe1e4838a859f 0x11f20ebc1a503ad 0x6bc032431b88fe 0xd0e266837e8683)) (q (w 0x12ac1e4c4cf098d 0x10b60d8816c87e7 0x96223ec25303ad 0x109421d447f84a6) (w 0xd9412d82588907 0x136c21d4485884a 0x12861f9831e8913 0x5360c1814d027d))))))) (q (q (q (q (q (q (w 0x76a254c42f02d9 0x24c0d2831f07e6 0xc2435643f386be 0x12f61df83ec8957) (w 0x40c09d842d03d1 0x130e0d581ca885b 0x128a256c4870959 0x8fc0b64487890e)) (q (w 0x116431b4247848e 0x13160bb81cc8947 0x772263c1f70985 0x3ac29744d78122) (w 0xfc422544ed81ea 0x11d423980008a13 0x11d612d84d688e7 0x532254c3bd0951))) (q (q (w 0xcfc189414d8206 0xfcc2e544d780ce 0x1a321f9c5af0b42 0xc42078271051e) (w 0x7dc210451d872e 0x1082341c13f0ce7 0x1082342c40f041a 0x1164219468d881e)) (q (w 0xa7c15e84610d23 0xe3a349c03104e2 0x5434a86a1850a 0x1a4c20583070d4b) (w 0xe6420781c1038e 0x5842308103072e 0xb5415a818302ce 0x5a428e8271053e)))) (q (q (q (w 0x6bc35241c18062 0xad433681cf038f 0x1a4e138829f05aa 0x5434ac11f0d29) (w 0xad420583070d4b 0x714138829f05aa 0x60c28e81c10d26 0xe5c230816102d2)) (q (w 0x103c08180310732 0xaf40b384610d22 0x5a428e8271053e 0x82412641c18062) (w 0xa6418186770842 0x40c20782710382 0x59c0b084610062 0x6bc05441c182d2))) (q (q (w 0xb2c16083350816 0x19fc18983150652 0xe5c20782990606 0x9c408180310cda) (w 0x1a9233fc1690276 0x1a460e681d3035e 0xfb20e1c1c3038d 0xc1c18a81c78712)) (q (w 0x74434a80150246 0xe5c1cc86910386 0x118434281030cda 0xad40e0818302c2) (w 0x9c433f829f05aa 0x1a0c01881690a3a 0xc4081840f0d0a 0x174c33b852e8383))))) (q (q (q (q (w 0xc4081827108d6 0x1a1c23585d68387 0x113a0e1c1a50386 0x84c247840b08c6) (w 0x9c40e185bd0b5e 0x3d418180310206 0x19dc10984ec8387 0x10942058635091e)) (q (w 0xc0c21081c30846 0x103c13882930532 0x53c1cb80310206 0x172a0e1c1c108c2) (w 0x3d41f9438988d6 0x49414481c308d6 0x10ea0e1c1c1029e 0x127c26e81bb07e2))) (q (q (w 0x3d40a743f38902 0x113e22c85d88847 0x70e23581c30846 0x118e20781fd0841) (w 0x37c2a541c38386 0x53e0e1814f0903 0x16820e1c285062d 0x704211814f08d6)) (q (w 0x78422c85ac829f 0x80c21041c18b42 0x123e0a7840f0847 0x108224fc1a508fd) (w 0x3942ae44dd842a 0x103c26e85d709db 0x152a28ec461029e 0x85424fc549093e)))) (q (q (q (w 0x103c24781250842 0x123e28e8425029e 0x1a8a33bc69d0c0d 0x154433fc2710532) (w 0x53c018840f0206 0x123c1ae835f0cee 0xd7c24f448f881e 0x172a24fc425024a)) (q (w 0x6d224fc49f0d36 0x59c24f82990606 0x80c10b8215027e 0x9c420781030842) (w 0x53c1bd83970062 0x123c0db851d086a 0x8ac114840a836b 0x6d62ac81b48453))) (q (q (w 0x16ba115c1a50909 0x108410a822b01ca 0x14740a7840f024a 0xbac1bf41b5836a) (w 0x103c21181b4891f 0x3942af41b5829e 0x8542acc5d9093f 0x103c21081b5029e)) (q (w 0x19de02480bc836b 0x114a0dac4590369 0x61c33f8697015e 0x80c10b813f02d2) (w 0x103c08184210606 0xdec1cc803104e2 0xa640a7851d086a 0x1a1610784208d07)))))) (q (q (q (q (q (w 0x151c20581a30909 0x19fc2cf85ad015e 0x16a421083030d06 0x40c09282990d0a) (w 0xe5c0188271081e 0x10d40a780ad06f6 0x1692057c1b50a3a 0x167c10782150382)) (q (w 0x53c0568289024a 0x932057c0af036a 0x2bc210414f82ee 0x19640dd40af881e) (w 0x706234861a836b 0xc0c18a4397815e 0xe5e22c83968a3b 0x112e1b582570895))) (q (q (w 0x167e20783830741 0xc922d2c36f0649 0xcaa2d6c30906da 0x196620f80a50616) (w 0x5b233fc3030655 0x19b211ec23d048a 0xe0c1ce466d84e2 0x2f400d81ce8d07)) (q (w 0x2140e746918102 0x1a5602086a68d27 0x1a5e05d8019016d 0x53a351c01d062d) (w 0x53e0e781cd0442 0xc52352c13b03cd 0x101c0e746a7810a 0x1ab618186a68d57)))) (q (q (q (w 0xe7218dc31b0001 0xdb419346af882a 0x95e12b84e68d63 0x73a359c1670499) (w 0x107435246b5823e 0x131626281ce8d4b 0x1ade00280030155 0x15225cc4bb0971)) (q (w 0x9ec09146b985fa 0xaba35dc1cf062a 0x41434946bd85f2 0x9e41c546bf8202) (w 0xe0c1cd46c1878a 0x1b1614b86bc8d87 0x2aa363c4250895 0x10ca055c1ab035e))) (q (q (w 0xee41ef4433877a 0xa8e13882a287bf 0xe12150c2710541 0x9c414f438584ea) (w 0xa1e1378286853f 0x50a09fc103027d 0x40c0a041438206 0xf3e1db83ce8283)) (q (w 0x482091c1010245 0x104421041218202 0xf061d883c08d93 0xf42096c0fd0259) (w 0x80433443d18766 0x10b620e842c8d97 0x208ac0fb0229 0x12540af400188f6))))) (q (q (q (q (w 0x11ee257821e82bf 0x87a24ac4b1043d 0x12fc159421f8966 0xace26082b2895f) (w 0x11ea198c4c90661 0x137c24a447b89d2 0xcc62678330892b 0x57a10fc4bb043d)) (q (w 0x132c000415f89b2 0x12be26584ae8003 0x5215dc2bb0029 0x9bc00a427384e6) (w 0x12c62b7801484df 0x52138c2710029 0xadc00a427584ea 0xafe15f8014856f))) (q (q (w 0x52259c5e30029 0x17bc00a44bb8b8e 0x13062f98014897f 0x52264c5dd0029) (w 0x179400a44cb8b66 0x13662888014899f 0x5226fc5e10029 0x4c16040158a66)) (q (w 0x13a62b882c08027 0xb02004c0090581 0x160c274400f801e 0xe1608383848583) (w 0x9d207cc0f90961 0x15f42594275820e 0x12ce2b684ba8963 0x130225dc58b097d)))) (q (q (q (w 0x15dc26444bf8b1e 0x13262b484ca8983 0x1362265c581099d 0x15ec26f44cf8a0a) (w 0x56295801489b3 0x1b12216c42d03c9 0x8d429f44df806e 0x9ec15844e98466)) (q (w 0x17aa288c2f90a0b 0x18c4004800f0026 0x27c04d826e8a57 0x27c04d85ea8a67) (w 0x94404b81d88ad3 0x15b620e83a084a3 0x15be27884ad03b1 0x10bc262824d0399))) (q (q (w 0x6bc0e744038806 0x694128442f8236 0x15de183826e8ae3 0x14aa0d4c1a903b1) (w 0x224189457d86e2 0x160e1aa86608b03 0x2400780130965 0x24604881d88b17)) (q (w 0xec41da84390c65 0x6ac0f881cc8763 0x16ce1818580876b 0x114a2e3c02504dd) (w 0xc0c32d45dd87a6 0x178e04584ba8bc3 0x162a2e3c1010b8d 0x4c138458b8ba6)))))))) (q (q (q (q (q (q (q (w 0x17be1e9839c8bcb 0x17ce1eb813b0739 0x6bc03c84c50d75 0x29c19546338c9a) (w 0x17f235dc41f052a 0xed2362c621075a 0x18ea1dac2430112 0xa4c15746cd88be)) (q (w 0xbbc17b852a8d9f 0x1b4e12a86408da3 0x37c2ad447588ea 0xc5416582868dab) (w 0x1403c82878626 0x114e16f84528daf 0x1b6608281010395 0x1b6e06f80f50a95))) (q (q (w 0x179614682950bc9 0x191e25a864703b1 0xe841cd818b027d 0x173c1d485d08317) (w 0xe161dd83848dbb 0x1b7e157801d054d 0x10ca370c0790629 0xc2c13946e3866a)) (q (w 0x1b9e10484208dcb 0x1b6a223c425088d 0x1b6e36a84110dce 0x1ba604482470399) (w 0x172a375c1f70cd1 0x1b5423586db01ea 0x1bb61b883248db7 0x11141cd83970739)))) (q (q (q (w 0x8d421c4397881a 0x114411384328ddf 0x1bc613d812288a3 0x2f2379c0830179) (w 0x139a37ac0410102 0x102435346f7867e 0x1bee348801d0df3 0xc7237ec0a3016d)) (q (w 0xec05e43ef87de 0x28c33e832a8dff 0x1c0601b82728cfb 0xca4150c2dd0541) (w 0x28405d47038656 0x2dc01380bc8e0b 0x1c2600e80bc8e0f 0xe32378c27d0de1))) (q (q (w 0xe72385c3c7023a 0xe32057c39b015e 0xe0c1c5470d8706 0x1bc637883168e1f) (w 0x2ba388c28b063d 0xc42389c40f0706 0x9ec18847158606 0x29e053867e8e2f)) (q (w 0xc4a33fc3830815 0x171a38cc3110046 0x1c6e0e981cd035e 0x1c761af825301a1) (w 0x1c7e043827d062d 0x2d22eec4150bb9 0xa3c1cd47218076 0x1c8603d87208e47))))) (q (q (q (q (w 0x69411a83f50911 0xcaa136c26d04d6 0x5e409043f58836 0x196e20d865a8913) (w 0x110a392c27b0629 0xe0c354472786b2 0x1cae13d83908e53 0x1cb619482dd0655)) (q (w 0xc52048c1a50121 0x1642165c3130596 0x96c048472f884a 0x1cc618183248123) (w 0x1cce192802f0651 0x1cca14dc29b064d 0x3a39ac4110606 0xcac19382d70612))) (q (q (w 0xb420882af058a 0xf0c1c642c58052 0x1cde016832a85af 0x1cba1e6c3cd0241) (w 0x17c42e2873986be 0xb3c0ef845908d6 0x116423085f10bda 0x6ea0efc26b04d2)) (q (w 0xc0c2c14269834a 0xc0c03f867484d7 0x160e17782b0859f 0x19233ac2970559) (w 0x27403981af0616 0x1cee183831280cb 0x1c9214dc0a10535 0xe0c1c7473d860e)))) (q (q (q (w 0x9b6212826c8e7f 0x7623a0c4110d09 0x24c3a1c1a504a6 0x9b613685f08e8b) (w 0x1cca2f8c4690bd1 0x8d40dc47478612 0x1d2e185865a8e93 0x10440c582c50741)) (q (w 0x23c0ec42c58526 0x116413685c48e9b 0x1fc338426d88d6 0xcfc1a285310e9f) (w 0x104434285a304da 0x17b42f885df0b62 0x77c2ed426d88c2 0x17c42ef85b104da))) (q (q (w 0x9b609581e083bf 0x177c23580f50b89 0x17a40ef850f0be2 0xbbc13d82a683bf) (w 0x2143384531851a 0x16c613d87148b47 0x1a722e2c3090651 0xe2a2edc41f0146)) (q (w 0x12241c545df880a 0x17b62028489871e 0x1cf22f8c2f90561 0x80c334473d80ea) (w 0x1d4e2f481df0ea3 0x107c014802b0cf9 0xca414e86e48cfb 0x108a372c41b064e)))))) (q (q (q (q (q (w 0xdf412c4423883e 0xdf612984250d3e 0xaca3aac4150735 0x1782159c2c3065e) (w 0x10541d145e18836 0x94090475787a6 0x3dc07284f68eb3 0x1d7607a84a48eb7)) (q (w 0x240078013099d 0xc6c159475f8a3e 0x10ec0dd8439002e 0xc2437642b38372) (w 0x8e4345431b882e 0x28c1934417884a 0x1bb61a786608d17 0x1d2607d80ff0e91))) (q (q (w 0x1a0a34ec4110d39 0x1bac2c246838276 0x197e32f831c8dd7 0x1c3233ec67d0175) (w 0x25c2a0470d8786 0x1d8e04981da8ec3 0x16123b2c3030e49 0x11d42a0476788c2)) (q (w 0x159c07e84590b1a 0x15e43b385890dd6 0x1506107850308d2 0x1da612982550891) (w 0x1a4a2a0c5410d91 0x11fa349c42107fa 0x11642c6842506be 0x1bac2b380ff01fa)))) (q (q (q (w 0x11a42bc85410aea 0x15aa23fc7670b12 0x11fe23f854188d6 0x18ca0edc76103b5) (w 0x11fc2c24633860e 0x1bae20784dc88ff 0x1d861ce82df053d 0x16123b3c08f016d)) (q (w 0x19e43a4856b08d6 0x16123b5c47f0ac6 0x3d42bc476d83fa 0x1db42b5858508d2) (w 0x15ac3b185668ad7 0x1dac25380ff01fa 0x3f40ed85668ad7 0x76e3b584a701fe))) (q (q (w 0x140c0ed82030b09 0x11f42a041db8ad6 0x104c20685670b1a 0x129c0ed85850842) (w 0x11fc2b180fd0ed6 0xe5e1e9839683b7 0x16140ed84610b11 0x11f620e868283b7)) (q (w 0xa742b983ab0afd 0x1dc07c80a70d76 0x120c19f86710e32 0x1a242b384e50a52) (w 0x1d24212837d090e 0x16242bc858d046a 0x3f4230846908b2 0xc0c20880fb01fe))))) (q (q (q (q (w 0x11fc2b181db0aea 0x15e407a8502814f 0x15843648469042e 0x15040ed8575014e) (w 0x3e604e874a814f 0x143a053c0a70b09 0x103c05740fb8ea6 0x3f61078692815f)) (q (w 0x18ca07fc4290805 0x8c38441db8022 0xe7c1fc83a28807 0xe8e18386d6873f) (w 0xc4a201c2070805 0x20437f44298cda 0xd941b0860c8103 0x15441af855e86cb))) (q (q (w 0x54405e436586ca 0x13dc077852688ff 0x36c07184f481df 0x8d41be40ef81de) (w 0x191c131437d834a 0xe8a281c253034a 0xc9a217c079085e 0x16b2287c0270056)) (q (w 0x772294c41b0526 0x11ca0eec25b012e 0x29c0004473814e 0x57e053815e8003) (w 0xaca24cc0a70931 0xccc1ba40a7814e 0x4249812c8567 0xdd619983768003)))) (q (q (q (w 0x5ce0bc817307d9 0x124e206840f0c59 0xca22a0c3a90a35 0x1586185841f014a) (w 0xc5a261c1f30985 0x7622b1c27d0106 0x1be22b3c1a50126 0x21438381cd0e36)) (q (w 0x15ce05181ea8ad7 0x2da2bac46b0c61 0x14ea2bcc075013a 0xe2a29dc6350e4e) (w 0xedc0b2838d0eb2 0xb409f457f8776 0x16260fd86fc8b0b 0x163604e80750171))) (q (q (w 0x2bc306c4690c29 0x18ce31883bb0772 0x166011805904e1 0x191e1af871d063d) (w 0x2d403d807104e1 0x8d4119853a80f7 0xef611683b7077a 0x18fa29dc4590c61)) (q (w 0x18fe32284970c86 0x1832321c65504c5 0x18c42e9865581ea 0x21423f46838aea) (w 0x29a23fc21701fa 0xebc212872f06d2 0x18d2053c1a50bce 0x19e432480a708c2))))))) (q (q (q (q (q (q (w 0x12dc04a8099092e 0xef41318503096a 0x16f4129847f0b52 0x63c36486cb0c0e) (w 0x147c10b85750ba6 0x14ec31b86310d06 0x63e02382ae814f 0xa24145851f0bf6)) (q (w 0x185430381e101ea 0x108423483eb0822 0x18cc31385750ba6 0xda61d4861e83c3) (w 0xebe2cc86330c4e 0x78410786550a3d 0x174c09583af0afe 0x6842cc86330c4e))) (q (q (w 0x5960b4857502ca 0x18cc313857f06d1 0x5942de81f70b32 0x5942de84130842) (w 0x18da053c631014e 0x72a053c0a70a76 0xc439b416587fa 0x88c2b7844c82d3)) (q (w 0xd7c04982530e3a 0x13bc19f83428343 0x16f41fd872f0626 0x174c3a88421010a) (w 0x11841f682e70c6a 0xedc1dc80a708d6 0x18dc364860706be 0x4240aa41cb88b2)))) (q (q (q (w 0x4ac24385990372 0x6941be84f1024a 0x29e11a80a70e5e 0xd7c05387510b79) (w 0x11ac2e986c90c0e 0x2bc31384610c6a 0x116431b83bb0772 0x128a053c1cb0b52)) (q (w 0x16642d4812b06fa 0x80c10b820f0b7a 0xee40578627014e 0x18d423585d30776) (w 0x962053c60d08c2 0x1c743238223072a 0x24c12981a106be 0x11ac07a85d28343))) (q (q (w 0x29e30680a70a3e 0xd6a0e5c35f06fd 0x786188831500fe 0x15ba12cc07f016d) (w 0xb9e06882238446 0xd0e12980930e5e 0x70a1b4c10f0371 0x122c03741c3810e)) (q (w 0x51c0dc406f88e6 0x12b4243826303ae 0x29c31841478972 0xe5617c82a6814f) (w 0x4521d7c13d0741 0x42e08781a50216 0x4561e983830ea9 0xe421dbc1fb016d))))) (q (q (q (q (w 0xe0c2f743b98786 0x2540d443bb882a 0xef61e581208353 0x10b20b6c0a702d9) (w 0x29c12343cb814e 0x8f6053823c848f 0x22120c0a70481 0x29c0074009814e)) (q (w 0x4e0538012801f 0x1792216c0a70dd1 0x29c162444d814e 0xb161e98754814f) (w 0x132a239c0130975 0x11fe0048013001e 0x10f21e3c3c70719 0x3c239448b846a))) (q (q (w 0x17c06944738012 0x34e08d84c280bf 0x44611881110371 0x8c612f825d02d9) (w 0xe820b8c1710371 0xfac0ac425d8ec2 0xd261a4852a87d7 0x128e01f80350975)) (q (w 0x1f603e824703a5 0xe42123c3530691 0xa8a1a4c3c504f2 0xd4e15682b105aa) (w 0x42a25ac3f9071d 0xf541cf410b821a 0x12de23485a6821b 0xef61c583bd071d)))) (q (q (q (w 0x1882261c0970ab5 0x47c1c7451f875a 0xb41d0453b84fe 0x15be147839e805b) (w 0xbfa086c28f0219 0xf5439142ff84f2 0x15fe07485368aeb 0xe7a136c28b04d9)) (q (w 0x42c0dc4599824a 0xf761ee847c8217 0x69412986430375 0x16f620e85f28b53) (w 0xd640e684090625 0xaba125c24b0112 0xbb40044359806e 0x3d427f42ed85ea))) (q (q (w 0xf4c35742f581e2 0x163e08181070b1e 0x156a2e9c4610c2d 0x11942e945e581ca) (w 0x11842c345d381ea 0x174c23085208bcf 0x1184362859a8ba7 0x17ce23286168bdf)) (q (w 0x5e421f80210de1 0x9ec354838b077a 0x1a840108316877b 0x119c2ea45fb850a) (w 0x174e23085d30c0f 0x1836026808701a9 0x5b230ac0f50ba9 0x3742a94185830a)))))) (q (q (q (q (q (w 0x18ea313c0f50c3f 0x12042e6445788ae 0x18ce36a86168c63 0xb04007801304dd) (w 0x156a31ac2850502 0x19562ea863781ba 0x1d0c38e82550d01 0xc7212ac35f04a6)) (q (w 0x1ba18ec3670602 0x7c062406f81f6 0x31616c839a803f 0xda216cc2310795) (w 0x177c39243698c86 0x16821e5c3c304f6 0xc422efc215041e 0x17f2321c34b060a))) (q (q (w 0xea431046838756 0x25c25084768d27 0x1284128447784b6 0x11da128c1a5012e) (w 0x15c046447786d6 0x6d60da85668943 0x1a022b3c2c104e5 0x96c04b80d10446)) (q (w 0x14bc06d854a812f 0x88e078852681a3 0x2400982750715 0x1a061e18635001e) (w 0x1592111c0e50445 0xdac04b46af8db2 0xdae0728544812f 0x1ba2b5c2070ad5)))) (q (q (q (w 0x9ec1554017802e 0xc1c03c831280df 0x40408386a88557 0xac401582a68d8b) (w 0xbbc17b80088dab 0x1b660a982b08daf 0x173a303c4610c0d 0xeac2da46e98752)) (q (w 0x1be604982548de3 0x18761d583ad0c39 0xfba323c0930c8d 0xd7c04981a10e3a) (w 0x57c11781b88343 0x4b400084910226 0x6a40ec80990222 0x694256848703ae))) (q (q (w 0x446051865a8003 0x1b0a089c08b0d69 0x1b7c137412d87aa 0xbdc1ef81728353) (w 0x16820dcc161056a 0x12dc107821501e2 0x14da0ebc20f0a5a 0x11a430c421588d2)) (q (w 0x121c10f810a845f 0x13940648129095a 0x1ac06684830d3e 0x1262035c425034a) (w 0xb4c16180cb08f6 0x112424186ef065e 0x64c24b84e50e5e 0x16a424e84870322))))) (q (q (q (q (w 0x186c212806b0376 0x8bc234861308b2 0x13a405680fb042a 0x1652035c1d7034a) (w 0x1ae10b806b08d2 0x1ac12984590381 0x1ac23485b680d7 0x3942a4406b8406)) (q (w 0x1ae111806a8193 0x306008816b0181 0xc92065c3a70bf9 0xe52066c36f051a) (w 0x4c004826f089a 0x10141d240fb801e 0xdda085c41b064a 0x4a6193832b0672))) (q (q (w 0x2f42a7804709ed 0x45401883ba8327 0x18d41a7831083af 0x47c35586a0842b) (w 0x6d60d281b4843f 0x3e415381690351 0x12c20d4c2930836 0x11a42bd43398752)) (q (w 0x44259854301ca 0xe72003c00d000e 0x1c2c3437787c2 0x40c006825c800f) (w 0x4041c6400d820e 0xa841954107820e 0xc0c20f80a30bb6 0xa8632b841684bb)))) (q (q (q (w 0xe56003846b0b0d 0xe962b282070d7d 0x1abc0e780890499 0xfbe1a8831687bf) (w 0xf7a23dc36f0e61 0x5ac080810502c6 0xd442d941018aca 0x58e1a88310820b)) (q (w 0x1cca0b5c40f0315 0xdb439943df86de 0x126604b863a8923 0x732258c0830629) (w 0x11ac2ec44b7810a 0x4b614c812c89d3 0x17b2296c0f50c35 0xb6c028456584f6))) (q (q (w 0xf141c5405180aa 0xb6e2b2872480ab 0xac22acc46b0ab1 0x15640e045658dae) (w 0xb7431a41c18c76 0xc0c372832b0666 0xb8419245598836 0x62a170c41b0736)) (q (w 0x144004402d805a 0x22192c357069a 0x16922bdc357069a 0x6fa2c3c41b0532) (w 0x1b820dfc06d0472 0xd441c045a5860e 0x16ce0fd867c8b53 0x12c230cc36d0b89))))))))) (q (q (q (q (q (q (q (q (w 0xd3418944b184fa 0xfbe03f83ee8caf 0x2f4189801d0aed 0x761a883ef0e0e) (w 0xd6a2bbc09d0655 0x2232dc2b5057a 0x232226c44d051a 0x11ac2d5467d8006)) (q (w 0xb9e17381ec8d3f 0x198a357c35f0126 0xcec2054663818e 0x16e02b805b0652) (w 0xcd42ac80610815 0xc0c02d8313062a 0x4b2030c3830836 0xf14387412d8836))) (q (q (w 0x18219dc635066b 0x10443984559800a 0x10602087008d6b 0xba61b182e906fd) (w 0x7aa1b1c29d07e9 0xdfe20f81b3014a 0x1be01c829100dd 0x2d21fac0830d45)) (q (w 0x15c13846a380fe 0x1a7635a87350d3a 0xcf233ec00b0cf9 0x19c202cc31100b2) (w 0x1ad618187190d3a 0x1afe2ce82170a45 0x5d611081750309 0x61614f82dd08a5)))) (q (q (q (w 0x88620e8297075d 0xd0216ec30d0d1d 0x78e0d581cd03c6 0x4ec23e818d03dd) (w 0x1b0414f418d883a 0x7bc16f80a50026 0x10c4005856d073a 0x6ac183840b044e)) (q (w 0x78a186c41d0706 0x8a4112830d00f2 0xe0c20e83070816 0x1e40e841e38356) (w 0x5b408e838d02f6 0x440d583830276 0x7241e3422983c6 0x15c0c681eb02da))) (q (q (w 0x8a40f180110356 0x7420f5c41d0706 0x47608e838d02f6 0x5ee17f842b0025) (w 0x102c0bd86e30851 0x6340528063053e 0x7ac08e816d07ba 0x8a42b6839d05be)) (q (w 0x1074005801103c6 0x32031c1ab0706 0x154007400d8d8a 0x89c20583050c6a) (w 0xe6414f802f03de 0x16f4385816d0356 0xf5420e800d0706 0xe3c350826e805f))))) (q (q (q (q (w 0x171c1f0838a80ab 0xbc1d0813d00aa 0x107400680630706 0x9c408f8054805f) (w 0xe0c1ce839b027a 0x47620e800d00c6 0x9c41c583e3054d 0xbc110853b04f6)) (q (w 0xe0c20e800d023a 0xf841cd400d80c6 0x47c2e382710716 0x10741c1806300aa) (w 0x40c1bb8106805f 0xbe20e8383005e 0xbc20e829d075d 0x154a006c383001a))) (q (q (w 0xe2a017c4f901c2 0xd3433e40558c6a 0x18e18283150622 0x18d402a83cd0e7d) (w 0x60422341078706 0xd3c295411d83da 0x22c10f413d868e 0x606184849082f7)) (q (w 0xb820c6c30b0aed 0x27c2d941e38532 0x3ee16080fa83d7 0x7a081c1030351) (w 0x9e419a401f8046 0x12a40c1839c8047 0xb920c1c41507fe 0x58435941a985e2)))) (q (q (q (w 0x183c1d4861083df 0x88611c864e843f 0x1844113c3ab0bed 0xb8603b873a8453) (w 0x1c5a172c3ab0bfd 0x128a178c305068e 0xa7c0c542ff885e 0x1bd438384ba8317)) (q (w 0x27425d41db83b6 0x1a3431c429f8142 0x83c31c430b8c56 0x19dc17f80bc861b) (w 0xc2a105c0850416 0x2140ed85ff0756 0x76e186820b0b3a 0xd0a105c07f0179))) (q (q (w 0x11c03d42ff86be 0x6c354407b852a 0x151a185c4050bda 0x168423485a701ca) (w 0xdbc345430d8d3e 0xc342d543358532 0x50e0148142861b 0x1a221a0c2c10899)) (q (w 0x1e42f14377884a 0x104c0f884208733 0x6041ef800e83e3 0xe861c1870a873b) (w 0x162a1d7c3730af9 0x2841b143c78676 0x3fe07f830c879b 0x153a043c0870c95)))))) (q (q (q (q (q (w 0x2421eec12b08ea 0xa840df40918da6 0xa4614882a68543 0xf3a1efc71b0a39) (w 0xa3423d43e3859a 0xc5c00c85f087ff 0xa401381e4885f 0xf3e0b083ce83cb)) (q (w 0x29432c86190899 0xc0c37640a5883e 0x26c03a83b68863 0xed61da830c876f) (w 0xaea229c1db0a45 0xb41b144758032 0x1842e3402d853a 0xd8e3a8850c80c3))) (q (q (w 0x7223dc61f0b99 0x7f4286401d80fe 0x97c35241fd8406 0x97e36d830c8407) (w 0x145a1d6c3ad0bfd 0x16dc3a8847d8c3e 0x124423185cc8923 0x324231c4690b6e)) (q (w 0xfb2248c46b0b5e 0x53409f83cf879e 0x12a623085c08947 0xe7a2a3c57b0e31) (w 0xa1a2a7c3d50532 0x151e2a384b300ee 0x1c7c20285750af5 0x1204231456d810e)))) (q (q (q (w 0x7f4346457788d6 0x3d40fec4910aee 0x118c3a884a508c6 0xaba0fec1fd0922) (w 0x167c0b5802907ca 0x5ae1c181fd03aa 0x9ca231c0f50a49 0x2d605a87210066)) (q (w 0x702201c4030619 0x5f4000449188b2 0x129432e400184c6 0x145a0bec217028a) (w 0x85c0be826388d2 0x137428b417d8d1a 0xc3226ec40f08da 0x11a42e645778d0a))) (q (q (w 0x7f40e082530af7 0x51a2bec4dd08b2 0xda41e04147834a 0x1004268815d0322) (w 0xcbc16182d3095e 0x57621c872f0892 0x51c27284f10906 0xe4c342830d034a)) (q (w 0x98c0ea81df081e 0x5f42ca86130afa 0x13742e6842503fa 0x1a320c8c4590382) (w 0xb4e18682c3841e 0x17341318191046a 0x1184117419189ba 0x5720c8c19104c7))))) (q (q (q (q (w 0x139427884830762 0x7540ef8425028e 0x6420aec235034a 0xf34137419188d2) (w 0x19c438a871900ea 0xf7c186432f8606 0xec604b854a86d3 0x172a1e0c7410619)) (q (w 0x14bc1ab832f0762 0x7040d2810f06ee 0x11642ef85cf0bae 0x7f434683c708c2) (w 0x1c0c882b9056a 0x70215cc17d0b26 0x172c0fe84590762 0x4341ac84a28763))) (q (q (w 0xf1e1ea82ef051e 0x1b3c24283e50b31 0x101419580b10a96 0x103c05382930d1a) (w 0x11842eb819103aa 0xc340d284590382 0x7f40be83b10e82 0x494242854a814f)) (q (w 0xa742a340b1873e 0xf542a3429d8532 0xa7419580b10142 0x173c08783770a5e) (w 0x164c20784050706 0x5f43a0830d034a 0x64423085d703fa 0x29c1d884590382)))) (q (q (q (w 0xca4199832e814f 0x13c425681d9011e 0xc242a5864104b6 0x29c05783d50b16) (w 0xc342eb81c1034a 0xec43a0846108b2 0x7f420780070572 0x1432053c6eb0322)) (q (w 0x9ba053c0a708d6 0xb40f1863500b6 0xc0c38a86710bf6 0x5f40fe81d5081e) (w 0xc1432b40af8706 0x76604b85008163 0x14540fe84590382 0xa7619d875e83c7))) (q (q (w 0x78a15cc25302b9 0x5742a242c38586 0xcbe186832981ca 0xe5c0e082530586) (w 0x5f40fe83930706 0xb0e21a80a70322 0x64416180e50aa9 0x3940c842c3814e)) (q (w 0x12421bbc551014e 0xe5e05381fd04a6 0x2042c0850619 0x57427885970972) (w 0x7540ef873906fa 0xe4c2488235086a 0x29c0c8817d03fa 0xb4c1cb83770586))))))) (q (q (q (q (q (q (w 0x10d415c400183c6 0x5341e7858483bf 0x153c179872d02d2 0xb2c058875f07aa) (w 0x3dc27f84f30112 0x1d04210830301e2 0x7f40be81d5081e 0x40538191086a)) (q (w 0xca40e04169870e 0xe4c0b4830d08b2 0x64421a81fd02fa 0xcba0b4c397014e) (w 0x7f40be83930e82 0x40538191086a 0x12ac14e41e3872e 0x1c2c1eb816d035a))) (q (q (w 0xe0c389812d061a 0x78c283851902ba 0x984003840f0726 0x64421a81fd02fa) (w 0x5a41cb8001014e 0x71422140018922 0x10ac1a583050cfe 0x5a6000866a82bb)) (q (w 0x1c4c0e2c4610c45 0x78e0c8800107aa 0x40be85ef0c45 0x10fc16681e0853b) (w 0x2bc31a80550606 0x984003819106f6 0x78c0b48383014e 0x1a1408340af853a)))) (q (q (q (w 0x2bc0c58003001e 0x5f40fe81d5081e 0xa741c181e302d2 0x8c1de8472815f) (w 0xe0c389816b05be 0x714000819102fa 0x420780af0d0a 0x40e2402382d2)) (q (w 0x182c04b855c815f 0x11640e0800108c2 0x94030410783fa 0xb41f0838d0e1e) (w 0xe0c38981070612 0x7542078023015e 0x1c0c8817d03fa 0xeb4011c0a704c2))) (q (q (w 0x1184000817d0b3a 0x199c1e38472804b 0x3c429f807f0162 0xe1c053819103aa) (w 0x7f4012840f0842 0x5f423080230a46 0xbb436f40018002 0x9600485668047)) (q (w 0x136426086470b1d 0xb614482710966 0x312030c4610cb5 0x22418640a785aa) (w 0x9600780248113 0x1d0a057c46b0a95 0x1722062c4250ed2 0x37c2ae410788d6))))) (q (q (q (q (w 0x3d4240800082d3 0x11ea0b5c46b0002 0x5ac235800108d2 0x8dc0b884388003) (w 0x5c623485f682d7 0x142a0bec20d0619 0xd44170418b8d96 0x9e436c83488323)) (q (w 0x90c18641c585ee 0x7f6104830c83c7 0xc42104c2250865 0x10441ff420d8c6a) (w 0x8de03f8666844b 0x164a082c1050619 0xc32121c46b06d6 0x81c18641af835e))) (q (q (w 0x9e62b5830c840f 0xc32144c0a10bc1 0x83c1864117822e 0x73e0e7830c841f) (w 0xc320e6c1cd0619 0x8ec18641f783ee 0x7460e8830c8477 0x2320e9c1d30619)) (q (w 0x1cc186408d836e 0x1e603c830c80e7 0xc32045c08b0619 0x81418641c98392) (w 0x46608c830c840b 0xc320f9c1f30619 0x6ac18641f583ea 0x6b60d6830c8357)))) (q (q (q (w 0xc3211fc23f0619 0x47c186411b8236 0x8660db8218823f 0xc32090c1b70241) (w 0x131c186429d8ca6 0xb0e353830c8573 0xc32166c6ad0619 0x53c18642d3898a)) (q (w 0x906120830c829f 0xc32176c6910619 0x2ac18643098d56 0xca61d1830c8157) (w 0xc32197c64d0619 0x1c6c186436b885a 0x196032830c86ef 0xc321c3c1b70bd9))) (q (q (w 0x168c18642838506 0xe5e214830c8727 0xc3207ec0fd0619 0x19b418640818102) (w 0x5960b2830c8747 0xc32069c0d30619 0x1f418643ad8cca 0x92e125830c80fb)) (q (w 0xc321d8c53b0619 0x6dc244417b82f6 0xf1e0db84a0877b 0xc321efc4b70619) (w 0x169418642ab8556 0x36006830c87c3 0xc321f2c6e70619 0x6dc03143ff8e16)))))) (q (q (q (q (q (w 0x103e0db867c80c7 0xc32089c1130619 0x6dc18541db83b6 0x10a637d830c8617) (w 0xc32215c6730619 0xe64186442d88a6 0x6de0db82da8733 0xc320f8c1f10619)) (q (w 0x57418642db8742 0xc362c0830c82bb 0x7421d0c4250d0d 0x30a11fc1ad047e) (w 0xc0c10640c3866e 0xcde0d283a0841b 0x10941d0c45d0c75 0x139421e83450c2e))) (q (q (w 0xfc41198221090e 0x8ce18186608443 0x29213ec27d085d 0x17aa052c0110466) (w 0x1aec13e823388d2 0x4a052c0a50606 0xcb4193801100b2 0xfdc38c83c7011a)) (q (w 0xcaa008c4310606 0xe7405486190682 0xdb419e4059819a 0x9bc19680c10582) (w 0x30602c83f70152 0xa5419686b1001d 0xc8c17c838084fb 0x1c6418880c104fa)))) (q (q (q (w 0x10c4052830300b2 0xdb400885c48183 0xaac02b832d0026 0x2e06084310016) (w 0xc4413780a104f9 0xc0c2b18075072a 0x9c35e40118862 0x17ac218829504fa)) (q (w 0x2c03b871f0822 0x2c03b80590022 0x10c405283030022 0x14f2005c3030626) (w 0x274290835101ae 0x4c112832d0ab6 0x46005834f068e 0xc3c154850f08e9))) (q (q (w 0x2a401382ae80af 0xa3419682f90022 0x9e18180cd083e 0xc0c02b864b0575) (w 0x9c14d8395051a 0xbe4008800b06de 0x2c1a3834f01f6 0x73a008c5cd0017)) (q (w 0x5e4090402787fa 0x12d41c583150042 0xdf202bc3f907f6 0x11a430440598256) (w 0x29434d8602814b 0xc1c14340a98b96 0x336230860a8183 0x2a6304846b0151))))) (q (q (q (q (w 0x141207dc07f0e49 0x89639e86c50082 0x9213ec2c706b5 0xe2c15682c905aa) (w 0x104182840504f6 0x106112873d0d8a 0x14f4112c0db0ab5 0x9c214ac617051b)) (q (w 0xaa615882a7006e 0x9d415680490779 0xb0c39e86c504e2 0xaae02084b104f6) (w 0x8aa157c21707d5 0x175c2e885cd0256 0x1ac2c985af0a96 0xabc02b84210382))) (q (q (w 0xb0c23584590ea2 0xd2c33a82f901f6 0xaa417782c7001e 0x1c5c362873d0962) (w 0xdc15680310082 0x3ec155829504f6 0x10425882a905f2 0xc6362827b0e7a)) (q (w 0xe2a01bc68106b5 0x15e13d804187ce 0x148407dc0eb0a79 0xf9c39581530842) (w 0x39c28b41538062 0xc40a9853709f2 0x15c1fc82fb05f2 0xc1439280190096)))) (q (q (q (w 0xbe417d82ef006e 0x9ec15682a7058e 0x190c01b404b8062 0x15e298827b04d6) (w 0x10c00c830b0e49 0xf9c1c840e784f6 0x9ec00c80210562 0xcdc31d40198eca)) (q (w 0x18e430b853d0b7e 0x1a742b084790a42 0x1b1400c8271078e 0xc0c00587650062) (w 0x6e40e281208033 0x861a484590842 0x14f4075c0eb0c2d 0x6c01081538a42))) (q (q (w 0xd6c13e83490562 0x15c00c83330642 0xc413d800b0526 0xefc24540198096) (w 0x54424383ed09ca 0x5cc2ea8121037e 0x39c32d82df08de 0x9ec1a982a3054a)) (q (w 0x148400c804b067e 0x18e4084853d0062 0xa3c09e80ea8037 0xc4290804b0036) (w 0x6e01885d30a7a 0x18ec275844b0ab5 0xcfc22e83f30442 0x11bc2ea823900da)))))))) (q (q (q (q (q (q (q (w 0xa8c31c83bf0cb6 0x6c39483b90722 0x9ec290853d0c12 0x6e00c804b0062) (w 0x4151846900c1 0x6602580190036 0xe4360851106b5 0x1c941e581b7080a)) (q (w 0x64001840f00c6 0x232001c03104f6 0xc5c20283070bf6 0xc413d80030622) (w 0xe42c1800e8007 0xc141c382730d82 0xc440e182e1080a 0x66001827b0d8a))) (q (q (w 0xe1c13982ef00dd 0x9ec3628307004a 0x3c17782908037 0x9d402082a68043) (w 0x6c392807704e2 0xd5c1a680210d8a 0x6e13d80030032 0xd3400d80e70ac9)) (q (w 0xe13d80030032 0x9401083b10575 0x199c39280b1080a 0xc1f086c50112) (w 0xbe401b401984f6 0xaec13982a70622 0xf843628271056e 0x6e00c827b0006)))) (q (q (q (w 0x8601082f70da9 0x961d88405065d 0x9413d80210035 0xc40a9401b8006) (w 0x6600d82f10032 0x10841f381c90721 0xafc36a83f90032 0x1c941f086c5004a)) (q (w 0x9ec001801b060a 0x6c15f86d50082 0x1b1400183e1004a 0xf641f6400384f6) (w 0x6e04b855a8033 0x125c322835f0cbd 0x96234859a8043 0x942ca82430b35))) (q (q (w 0xde209842a804b 0x1062fe87110c11 0x11fa025c2110049 0x18ea02bc52b0002) (w 0x62c01240618036 0x1b626b843a80c7 0x192037c0d30049 0x9bc0f1823b0186)) (q (w 0xb341c983a506ee 0x1c1a032c085040e 0x9203bc085040e 0x78c0e940c382b6) (w 0x39e08d802481a7 0x73a075c4090399 0x1ce0398109835e 0x17aa032c07700c9))))) (q (q (q (q (w 0xb3203bc09d0142 0x19605480650806 0x2e401580eb0655 0x25c2db402b8142) (w 0x36c29e40eb8aa6 0x194075861a8237 0x3ae018860e80cb 0x196237844500c9)) (q (w 0x11bc032845f0c35 0x78c235828c80cb 0x7c4032815184f2 0x1940a8861680cb) (w 0xd4012406588de 0x19240368268806b 0xc42da406d8cf2 0x85402b41518b72))) (q (q (w 0x54e130860680af 0x920abc1570049 0x14cc1f7415b8a9a 0x5ce04d809f002a) (w 0x1d7423e418b8852 0xbd42bf8516836f 0x3b401d84f68373 0x13d2076c5270a86)) (q (w 0x36407080150076 0x1c1c05e809b01da 0x560fa8085016e 0x5433181f5016d) (w 0x98400381f50316 0x198c05e8015018e 0x150a003c1f5002a 0xba00ac4d901ca)))) (q (q (q (w 0x26c00a80810eb6 0x1e00381f5013e 0x7d40038085016d 0x148200ac1b7000f) (w 0x11a4017c55b01ba 0x1482003c007002a 0x9200ac53d01d2 0x11ac2f540818d96)) (q (w 0x27e1ca826e8137 0x1362076c5e70975 0x1184295418b88d2 0x3b415b82bf0576) (w 0x68425f40ed8976 0xad419d41bf8992 0x16e02e805a8387 0xc9202ec3b30801))) (q (q (w 0x1400f41c5809a 0x7e10b8024800b 0x920ccc1990049 0x66c0124117822e) (w 0x72610080248337 0x920e6c2130049 0x81401241e383f2 0x6760ce802483e3)) (q (w 0x920cbc1970049 0x1240124045808a 0xfe01f80248093 0x9201ec03d0049) (w 0x46401240398072 0x7e60ff80248233 0x920f9c1f30049 0x4c4012412f825e)))))) (q (q (q (q (q (w 0x4ce09980248263 0x9209cc1390049 0x10c0124137826e 0x5260a480248087) (w 0x920a5c14b0049 0x5f40124135826a 0x5560aa802482fb 0x4fa012c1590049)) (q (w 0x5140a0413f828a 0x48e0a281228283 0x86a090c1450241 0x51410c4159828a) (w 0xe3c0bc8120828b 0xc42e441218716 0x11a40f041798b9e 0xbfc33484c883c3))) (q (q (w 0x116426c84b3097e 0x1b24260846908d6 0x5262f580ed0292 0x7820c3c187027d) (w 0x9cc0768435013e 0x17ac1ca82bf056e 0x486090833883c3 0xf4c2c782710735)) (q (w 0x12ca0ffc4bf04ea 0x58c26c846b01ea 0xc0c04f851d011a 0x17ac0b1c1e1099e) (w 0x26e04d84b28403 0x108422c8413037d 0x426581e1099e 0x130411984d90136)))) (q (q (q (w 0x116425f41bf8402 0x133c0e484c905fe 0x8cc26c809b03c2 0x6fc10084c101da) (w 0x27c00084cb0242 0x10540ff409b84ea 0x26e04d85ea813f 0x12fc0d0846b0965)) (q (w 0x133c00084cb08b2 0x522090c18b03c2 0x79c0b382b90282 0x102c22884330412) (w 0x11640808273057e 0x6ac20981f708d6 0x10d413a81210992 0x40f084cf01da))) (q (q (w 0x62a076c09b0bd6 0x3b40f084cf04be 0x12fa076c09b0bd6 0x67435c409f813e) (w 0x78c0ad4101809a 0x107c0fc85728243 0x52623085d68283 0x11ac2e8415b88d6)) (q (w 0x65c0b641678002 0x4dc012418b8332 0xf141408390833b 0x34e04480d2837f) (w 0x3b20f0c03f0de5 0x1c407641e3806a 0x7ec2c4869703d6 0xd438240718146))))) (q (q (q (q (w 0x80603a80ec83ff 0xc5a102c01f0841 0x812103c3570502 0x4e41cf4209881a) (w 0xa1428e4211852e 0x7fe02581fe8427 0x50401281b10315 0xa14166414183f2)) (q (w 0x6c618187028317 0xca40d780e7039d 0x25c2a941f989aa 0x1d442db82090c36) (w 0x6660cc80c28413 0x430883a901d5 0x184410482270412 0xedc07640eb8002))) (q (q (w 0x85607382828413 0x552075c0eb0c2d 0x1520f3c1e702ea 0x1c341c1812d02ba) (w 0x84202ac41b0786 0x45c061415d87a6 0x554098802902da 0x3c00480ec8263)) (q (w 0xfc04d40098026 0x3ac301400f806a 0x30c01f80ec8027 0x1f411f81970262) (w 0x39c26a80730cc6 0x109c0d3849480fb 0x126c246815f017e 0x45c0cc409b832a)))) (q (q (q (w 0x45e0098516817f 0xe601c8043013d 0x10e0cb81330049 0x27e1dd81d7030d) (w 0xda2098c235028d 0xe4c04284410056 0x4ce1a580088057 0x51e18180850595)) (q (w 0x3a068c22301a1 0x4de09b814106fe 0x4da025c04b04cd 0x3d42904137872a) (w 0x61e23082cf0283 0xc0c03a83cd01d9 0x241c2805a832b 0x1cb413585b100b7))) (q (q (w 0xf1c207808d0362 0x19c438c82050606 0x179400084110606 0xc4a0c3c33f030e) (w 0xc0c29e852100fe 0x61c31c834501ea 0x7c2314199867e 0x69e0cc86c908b2)) (q (w 0x1644036c06d09d5 0x72400f80f50a16 0xc0c35a86c906ba 0x69c1ca8425046a) (w 0x1b220d3c199067e 0x6640d381690d7e 0x70c2954169830e 0xeac314412d825a))))))) (q (q (q (q (q (q (w 0x140403f8526830f 0xd1407a867101ca 0xc3494199867e 0x6543148683034f) (w 0xcfc18183130e32 0x70e07a852102d2 0x40cc84610c55 0xea40b442118386)) (q (w 0xc17242178422 0x84423086230433 0x85c0b481990386 0x1ae03586c882d3) (w 0x186a0ccc46908f9 0x1d3c0cc41c388b2 0x16a0b4c169067e 0x6c439685b104ee))) (q (q (w 0x1c6420783c7011a 0x418187150ce2 0x5a419f805b8822 0x1ae230806a811b) (w 0x1c120ccc4110409 0x1c6403a80ed001e 0x1d600f83030ce2 0x1ae0b4806b0119)) (q (w 0x23619f874f005e 0x14f40b4c0d90ab5 0x1ae035808d0363 0xeac046c1c90d91) (w 0x11ac35d85c90ba2 0x16c17081630002 0x16e181833f0e32 0x16bc048c0910a95)))) (q (q (q (w 0x11ac2e685d70a1a 0x16e230806b00b6 0x17220b1c1cd0d91 0x242e78277074e) (w 0x1c541b883730c6a 0xcfc2ec85d10d6a 0x1ac23583950002 0x4bc090405b80b6)) (q (w 0xe54306803d047a 0x4863198520807b 0xdbc106405b80b6 0x11bc2ea412f86da) (w 0x81602d806b0393 0x174435a812f0dd1 0x812097c3950002 0x18e202dc05b08d2))) (q (q (w 0x83603582058c0e 0x2dc007c09d001d 0x16c0358651017a 0xd143a7853c813b) (w 0x16c19f8617041a 0x7fc0f08200841b 0x175402d8651013a 0x6540c3409d80d6)) (q (w 0x2c2fe809d0106 0xc0c189820d00b6 0x181c2eb409d867e 0x1ac2e6852f068a) (w 0xcfc3a7809d08d6 0xcfc03a419580b6 0x11ac19f812e80eb 0x16c04e819500ea))))) (q (q (q (q (w 0xd34004405b80d6 0x117c2ea406b86ae 0x2761ca816c80eb 0x902097c3950479) (w 0xe5415d416d872a 0x8061ca836a832b 0xe5a106c3950899 0xe541d14211872a)) (q (w 0x86e1ca8230842f 0x1562110c39505b1 0xe540ba4223872a 0x60e1ca818282eb) (w 0x2d203dc39500f5 0xe5400e40b5872a 0x5ce1ca8172803b 0x79a03ec39500f9))) (q (q (w 0x72409041e7872a 0x88c076402f805e 0x20e04182128243 0x7fc2c684b101d9) (w 0x156a0ffc0490606 0x105c26d84970c82 0x117c31d86070c72 0x84e30b85d50a7a)) (q (w 0xf3409680830241 0x48628f80838606 0x972109c2130b7d 0x1422113c02f03d6) (w 0xfd20d1c1a30cde 0x19c10480b906ea 0x121c24b81a3037a 0x18ec20b84e509b6)))) (q (q (q (w 0x1cb40f581fb0c2e 0xd74051841f0606 0x117c11c802f0bb6 0x188408784670c72) (w 0x89c09b853d0106 0x1754109802f03f6 0x14f2033c5d508de 0x6c4033408381e2)) (q (w 0x197401781ff00cf 0x2e62ea802f015a 0x2e431481a700cd 0x17aa05cc6170bca) (w 0x3e414483030962 0x2e601780670172 0x44409484050ae9 0x28e149841b0146))) (q (q (w 0xc6c20286d10205 0x2e2081c2c50eae 0x2f2033c0670016 0x19c03f8259001e) (w 0xbc056865d005e 0x18e4242855a801f 0x1c42df812b059e 0x1c42df81a50c52)) (q (w 0x3c2ea8067005e 0x185c2f285d50d9a 0x2e6167863880e3 0x1dc01786a300cd) (w 0x38427d80450202 0x156c033802f001e 0x18a41d580710203 0x61c2fe41118bfa)))))) (q (q (q (q (q (w 0x1c40058110826f 0x185c2f2800e80e3 0xbc0908070801f 0x404007c5fd001e) (w 0x42c0c4813e8203 0xa641b7829b0352 0x1d3c123833507aa 0x19c017800f0202)) (q (w 0x1d34094400f80e2 0x494278810d095a 0xa4c20d84850c82 0x16fc0d280b904b6) (w 0x156c033863b0146 0x185c017800f00e2 0x28e149810280cf 0x14a426f80230bd5))) (q (q (w 0x3e414980a300ce 0x3e0178071001e 0x8e0ca80a10e59 0x8d409884e50905) (w 0x2042e0406784a6 0x6cc16e820c80e3 0x28e005861a8143 0x16da05cc00b0a2d)) (q (w 0x2342d740f98016 0x11840b185d6811b 0x197404885d88203 0x3c08086c9039a) (w 0x2440b1808c8123 0x58c2bd408d801e 0x30a048c00f011a 0x242080c1550286)))) (q (q (q (w 0x3a048c00f08b2 0xeac2e8410388d6 0x172404880010217 0x1722048c00f0206) (w 0x11a431341038216 0x11a425285168217 0x246048800f0216 0x1964170867b0141)) (q (w 0xa84297808701da 0x173c0a2810f0d76 0xc1818421070a 0x56c23584110002) (w 0x3c23585d9011a 0x24423580110122 0x2c0db4087801e 0x1382005c091010e))) (q (q (w 0x24400580b908d6 0x2e0078459001e 0x17442e483ab0331 0x522043c46b0002) (w 0x17440d2812b090a 0x77c315408d8002 0x13b2050c5bb0123 0x127c05080c900b2)) (q (w 0x21c00084610846 0xeac30840878332 0x423482288143 0x21e22c80870332) (w 0x17640cc808d0a95 0x1d4423585af08d6 0x1ec13f829e811b 0x11c17d818f0562))))) (q (q (q (q (w 0x3c431184fd0a7e 0x11e31583a901ee 0x40238067093d 0x664046808708c2) (w 0x11e3a8808d0192 0x28a008c46b0021 0x44230822f00ce 0x3e40cc8087008e)) (q (w 0x116404380470ea2 0x2e02d800f0016 0xf5c09d81270405 0x185a007c265025e) (w 0x3d430b401188de 0x1a40b5809a808f 0x6d40bf86790c92 0x94c28180c5094e))) (q (q (w 0x8d40d280930e8a 0x123c02e405b884a 0xc7c18e811d05a2 0x125c01084cd0082) (w 0x105c26d84e30c8a 0xd7c2fe85e9068a 0x8600586090c76 0xf42b4406788be)) (q (w 0x38c32084fb0b7e 0x17aa01ec3c909de 0x1adc097813900be 0x18a40ce8043004a) (w 0xd840cd803d0082 0x182403f80b30ab6 0x12c0678050804b 0x139c071824f09f6)))) (q (q (q (w 0x66c012833f00d6 0x13ec022855b0c12 0x14f422f863b01c6 0xbc005855b00ce) (w 0x156c105811a804b 0x194401780250092 0x9610285d5005e 0x16fc2ad845f0931)) (q (w 0x2c304802f03f6 0x3540078186807b 0x2cc2b4804d038a 0x16fc27d807f033e) (w 0x8404b80e30a7a 0xf42fe802f0c76 0x117c00586090ab6 0x93c37b80d4801f))) (q (q (w 0x8840f48245009e 0x17ac0d98137083a 0x1fc019803b0ad2 0x38c29e85bf09f6) (w 0xbc31d8021012e 0x156c22f800b0c12 0x962007c00f007a 0x16fc29e86950ad2)) (q (w 0x182431d809701b6 0xf422f802f0016 0x814012800f0ab6 0x38c27d400f8baa) (w 0x1fc05980450043 0xbc04780db0a7a 0xbc328800f0ab6 0x7ec26185be804b)))))))))) (q (q (w 0x1824007802f0baa 0x130c30440338016 0x13c010403b8016 0x18a4110824501aa) (w 0x14f403f855b0756 0x16fc102833f068a 0xcc2fe85d50076 0xbc007808f004a)) (w 0x7b 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040039),(1,1876169),(2,990911778010669189),(3,12281454644),(4,14631420108),(5,1761333),(6,127008962437172),(7,9150021944912191594518),(8,16644579424),(9,123159664861280),(10,136349912072257),(11,1365185175439622160390),(12,1062963875161702575),(13,136347965382711),(14,123707407442073),(15,136901614051368),(16,136349106315295),(17,74356870952121120821756036),(18,9150021944912191594536),(19,1112490274037334068),(21,9335160505015215530036),(22,38386002167939151762148302034351611929),(23,2031768),(24,15369576601),(25,9150418279821610549301),(26,84121834545192),(27,16711606324),(28,8523301065852458090536),(29,136343133265943),(30,74960779950636788093517877),(31,84121834528808),(33,1040432680737505320),(35,136354474762265),(36,110511187370024),(42,1139537714687434804),(43,8449622215535994978406),(44,314474552710815711071929016361),(45,11602063187183629231349167501606519424202725072912),(46,33551455035463848864268334),(48,139654620438583),(49,1121479873723170840),(50,12953264180),(53,14832746653),(54,115762395423628729147383861),(55,1031427681042202664),(56,1135044003616964648),(57,828752501658509364),(58,17114792000),(59,1117010915356762244),(60,10000425012),(62,1031410636598706216),(64,16711606312),(65,136349911621697),(66,10268876852),(68,10537312308),(69,10000310324),(72,623991297720391897348741439529),(75,69824827285535),(78,12483674284),(79,9408879935012694573097),(80,1035951066040573993),(82,15101247574),(83,1108012517094465743),(84,1753174),(85,963868736682508340),(87,16710631454),(88,14698127508),(90,63776629951444050058035345),(95,828757448319205416),(96,1026930676136566916),(97,828759099466383400),(101,136352864460901),(102,136903559970902),(104,12886179937),(105,869295894159401012),(115,125905154768936),(117,123155570753623),(118,9798992004),(119,10470162529),(125,136349911621657),(126,136900204765236),(127,77078282130749906077515828),(128,69520023849412203543560232),(129,1035937878343417897),(130,123709487816756),(131,136902620020800),(132,828752501322965044),(134,127007486189734),(137,1031425481684066356),(138,140203236565190),(139,123159664394264),(140,90718635196456),(142,1720444885033271343),(143,125905155432500),(145,1026915284114505769),(150,1117019716550607063),(153,139103053660364),(154,100616522227752),(155,136354878521385),(158,136354543149262),(159,819750800901324841),(160,136349643186241),(163,118211258556468),(165,91820295004200),(166,833265998501306502),(167,623979815286658157105034461236),(168,819739251532431414),(169,2072769),(170,828759099600830504),(171,828753601908244520),(172,9150449853405433364521),(174,1148544912062472232),(175,1769972931565568044),(178,1112492474402897972),(179,16710942784),(180,16643530781),(182,139100905914420),(184,136902620217416),(185,8301859076023881072668),(186,12819341489),(188,864775247806136384),(189,125906430500916),(190,136901613223976),(192,1108009218089869447),(193,9408970011955728621740),(194,631424986976031819071848169606),(195,136354877481001),(197,1031442522436575284),(198,1108003719121936531),(200,15100780691),(201,6789090951236795219984),(203,11879702568),(205,12953460776),(208,38387195238940657437827097),(213,12282388532),(214,12550823988),(215,12013690932),(216,16644276289),(220,123155772538945),(223,15369609380),(224,2080894),(225,136904231075936),(227,8781681617762845589669),(228,16644841536),(229,12987079838376689066064),(231,828760198978109492),(232,846774597487591476),(233,846777896022474804),(235,140203236565127),(236,684616968187600920),(237,138548733771828),(238,11437553330685045162015),(240,101165338501160),(241,689131016531509288),(242,855785096552194183),(243,609123627862609962203474067496),(246,1720444885033271358),(247,1135012671898640540),(248,106115287646248),(249,101717106917416),(250,101717107744820),(251,136901614297140),(252,7379386761600534216744),(254,136902151184436),(256,828760199649271860),(258,16644014144),(259,125907839983764),(261,101165607100552),(263,136901614051380),(264,990907380098187316),(266,8449437548705657290792),(267,109411407282228),(268,1135033008501088297),(269,106115691372716),(271,1035953273653952553),(272,8523265057949247438998),(273,1040457422702567571),(274,16643792925),(279,138555176222816),(283,112713432015001),(292,1387141674270367780),(293,139100570230836),(296,28412966809700322802835487),(298,38386973832963681350492182),(299,38388006873161902521286687),(300,101165607100566),(303,53332085735449),(305,16711123040),(310,314467903397401870129397424169),(323,1026936177184374916),(326,16644276321),(334,120960373170228),(345,1008928926910300366),(358,118210654576692),(361,828760199582089268),(363,139103590695076),(365,127008962355252),(371,38388006882169101574660118),(372,12987079838376689000521),(374,828760198239789108),(388,1022418281489924148),(390,120960373202996),(407,115462210887732),(408,129661795582611912733114394),(417,38388006882169101775986713),(428,936859236700463239),(433,1121501872612966424),(434,139652338819167),(452,136903559659584),(457,120960708714548),(460,1134989028707237940),(464,16644841598),(470,1112492474402766900),(471,1148554259388358860),(474,106115154288692),(480,136903627317300),(486,1040449725516685447),(487,76171108312835801694470319),(488,1648378493358686254),(494,4056796395283044900504370476818457),(495,846777896962039860),(496,13154541620),(497,1135037413527888044),(498,136905708019764),(503,123708212748441),(511,125909249400884),(534,138546787024920),(547,1720444885033402462),(551,136902083592256),(555,16980574334),(571,4685864846376405737503),(572,1148539965200285846),(579,3547445),(584,2039934),(585,136905774579814),(587,3383679),(594,83569393803288),(596,136901412487222),(598,3547447),(606,130855843790957),(614,3514721),(618,101715093651496),(628,139654687866944),(655,136354743263273),(662,1144037459110666265),(672,1035911483957256216),(694,1108012515416318085),(695,1071983718800367782),(696,11437373174605322559519),(698,1108012517094449353),(699,136905707692084),(700,118209849270419),(707,1040455223410835663),(724,123709957996701),(726,1108009218089869510),(750,1148555359436914878),(754,16643792961),(757,136349240836228),(761,16980574304),(778,136352327540761),(782,126459138613289),(792,123158187737113),(794,125908712800453),(795,16643530777),(799,124826276812127629019258942),(804,3416445),(810,16644571161),(813,1135030266232430748),(814,101709120864280),(821,136899399221272),(833,136352864460841),(843,101165338640517),(844,905324690440110225),(848,125909249327237),(855,38388006895679900456771609),(867,14093884498192089227295),(868,16711868600),(872,136354073288905),(878,1035953271506206761),(879,114362699792517),(888,900819987944882217),(892,38386973832963681350492185),(919,14093884498192558989367),(924,115457101809195093984813111),(931,1108007568822427783),(936,16711606425),(939,140203236311206),(947,101165338624023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2730340,get4 s2730340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2730340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x134c0b7821d02bd 0xf4411083010662 0xbac1d5862900ba 0x111c08e81cb05d2) (w 0x138c24b84cd03da 0x109401e843b09b6 0x17a431d835f040a 0x18242fe808f0c5e)) (q (w 0xcc01d85bf0016 0x117c2ea800f004a 0x96407740258baa 0x3c017808f0d32) (w 0x16fa007c0250066 0x175401781fb0036 0x9600586090c76 0xce00580610c11))) (q (q (w 0x67c027821b04cd 0x3542ad80210077 0xf619f802180fe 0x81411c80210a79) (w 0x8b401280330b7e 0x8601785d5001e 0x13ac32484bd086d 0x14c12782e303da)) (q (w 0x67c01d82f304ce 0x156c03580e309f6 0x8e429e803d0042 0xcc2df8205084a) (w 0xbc31d835f004a 0x1824007822d0baa 0x17942ea845f0016 0x462ea8011001f)))) (q (q (q (w 0xe82010c3db0add 0x15c425684f10d8e 0x182423286390ab6 0x16fc00786170016) (w 0x5a42ea40118022 0x14f4007861708de 0x64405a8312804b 0x31c15e800502e6)) (q (w 0xde2002c07f07de 0x16a403f80050162 0x2c01780250022 0x16007861705fa) (w 0x4619f82570ab5 0x175427d80e10ab5 0x14007861708de 0x8d4304863b0022))) (q (q (w 0x175400584650c72 0x1174007861708de 0x16ea002c00f0c2e 0xc4311400f8ea2) (w 0xeac2dd40118a46 0x54428540258b6a 0xd9c079805a805f 0xe22019c0dd0686)) (q (w 0xee07a80050016 0x1401d84690c05 0xc2fa403b8016 0x11ac318403d8756) (w 0x1060028469000a 0x1162e086f9045d 0x3a430980330b6d 0x1184020804501ea))))) (q (q (q (q (w 0x14b4002803b08d2 0x1423484590082 0xeac019c0050102 0xea4001860e8077) (w 0x1892022c4690bee 0x12025c6010006 0x3742ab404d88c2 0x14000846b0ba2)) (q (w 0x10201dc03b009f 0xc0b8404181ea 0xec020804480a3 0xce0028033009e) (w 0x92201dc3a90095 0x5e0d281bb002e 0x18fc04a8099093a 0x3c411a825304aa))) (q (q (w 0x2c01980a906be 0x11ac1b185ae8083 0x13a4057828b08ee 0x2c01980a902ce) (w 0x25c2dd4045800a 0x146c31685570ea2 0x25c2e0404b8002 0x1042a4404f8aba)) (q (w 0x12943a8804f01ca 0x2c01980a908c2 0x9442e14041800a 0x104292855f0ea2) (w 0xd94002804b0516 0x2c01980a9008a 0x1161d5851a8083 0x4025c0e50aad)))) (q (q (q (w 0x11640204053800a 0x3040764041800a 0x8d4212806c80b7 0x82c297405d8e5e) (w 0x143402480af01b6 0x11ac01981070cba 0x2c1b2405f800a 0x144c001851880c3)) (q (w 0x134027863c80cf 0x13e00580a903aa 0x13c03187510951 0x5a027c0050066) (w 0x25404c84f1090e 0x149407882550e5e 0x8d400580330152 0xfec02e81c0802f))) (q (q (w 0x1400b801f0842 0x104030804f00be 0x3943a88548802f 0x1402f801700c6) (w 0x1422c80330082 0x14019866a802f 0x59c1d48178803f 0x176002846b009f)) (q (w 0x1342ff83a90021 0x5c00f805d00a6 0x1492008c0410066 0x428d850d00b2) (w 0x11ac0278033000a 0x244316401f800a 0xea026c0050002 0x10d400f804d00b2)))))) (q (q (q (q (q (w 0x146c1d48066803f 0xee00280330002 0xba007c001001d 0xec00783a90ea2) (w 0x1040028011003e 0x1422c80170066 0x462348116801f 0x140058033001e)) (q (w 0x2e1aa8132800b 0x39c26a830905ad 0x9c011400f800a 0x21407384d503f2) (w 0x140c583030062 0xa640c680ec802f 0xaa00fc41b079a 0x8e002820f0822))) (q (q (w 0x18a400b80310d05 0xe4c005818b003e 0x76c00280230606 0x2140074023800a) (w 0x11842fe400f800a 0x1400681868057 0xac230801b0b7e 0x115a007c00f0062)) (q (w 0x8c054800f08c2 0x3b2007c00503b6 0x30c01483990212 0x39c0cd817b02aa) (w 0x152011c00503e2 0x5f4210402f800a 0x8643154033800a 0x1044019803b8002)))) (q (q (q (w 0x104401940418c72 0x13e0078521009b 0x119c027804d0c29 0x10402685f30082) (w 0x1040178186809f 0x118402780030bfa 0x3c0a0402f8082 0x54c31c85f30baa)) (q (w 0x4d41cc40418c72 0x6ac037821503ce 0x140be80e70826 0x18f42068032809f) (w 0x8bc000862b0342 0x14c01185d680a7 0xbc066804f0b82 0x3e020800f0a46))) (q (q (w 0x3e007803b0081 0x3e00784610081 0x2407683330e8d 0xe4c0c5802700e6) (w 0x148404284d5002e 0x1405480e7037e 0x1f41ff824c802f 0x74c0e781ad000a)) (q (w 0x10d404284d50612 0x148400280e7001e 0x1403281d88047 0x18d200bc0170046) (w 0xf340768223003e 0x140c582cd0606 0x5c0548031026e 0x11e200bc5210036))))) (q (q (q (q (w 0x51c0c583af00ee 0x7e00280a90606 0xe8418c80e50025 0x4e00280650baa) (w 0x8e002811f0d41 0x18ec00f80130ab5 0x73a009c521002e 0x34a00bc1af00f2)) (q (w 0x4a00fc00503e2 0xa32017c61701ea 0x185c01785d5003e 0x5200fc00501ce) (w 0x11bc2ea8013015a 0x14304801f020a 0x5e0028016802b 0x7c00a801b0741))) (q (q (w 0x7e0018683002b 0x7c31480b10259 0x89429e80050112 0x85c2d6402f8c12) (w 0x4f402b83130302 0x7c314841b0b0e 0x1824181802f0c2e 0x60c0e3401f800a)) (q (w 0xb40c2801707c2 0x45404f8159014e 0x18ec22f841503ae 0xb6c1ea80230036) (w 0xeac314838303aa 0x2c400485fd002a 0x7c18c837b040e 0x2240018013015a)))) (q (q (q (w 0x18dc0094023800a 0x8e01186170392 0x612016c01b003d 0x27c0ac821701fe) (w 0x117c20a81d7022a 0x2b40ea802d0c76 0x7c1d586290632 0xc2fe80150026)) (q (w 0x3b2009c0050046 0x30c0aa817b0052 0x55c0ba81e4802b 0x1409a81f302aa) (w 0x5c0cd8014803f 0x17aa00ac00501ce 0x1bc00b8113003e 0x16fc0d580e703e6))) (q (q (w 0x17f41d580050026 0x16fc00686290006 0x144a006c0050026 0x4e002800d0aee) (w 0x1400083c10089 0xc2088012803f 0x7c0264013801a 0x4e0548013001a)) (q (w 0x7e2fc83dd0bed 0x12a011c0f10a71 0x9400f80a10756 0x3402680030002) (w 0x7e0068469001e 0x3423480f50385 0xfa4080401f803e 0x9c1c6808903de))))))) (q (q (q (q (q (q (w 0x5f4019816507f2 0x4007843501ce 0x1812013c005001a 0x9c0068001007a) (w 0x4e009801f04c2 0x1340be80150b95 0x40a00fc005001a 0x34001800108d6)) (q (w 0x9a009c013003e 0x83c0c9401f84c2 0x4ac13681dd0a26 0x1d9c1734029800a) (w 0x224014851b041e 0xd7c07b82530002 0x1439c84f1095a 0x9b407885348053))) (q (q (w 0x8e00080290046 0x32008c3190022 0x25c2ab402980a2 0x401483ab005b) (w 0x7c00180110d5e 0x94c009800f001a 0x3c248800c801f 0x7c00186f0801f)) (q (w 0x34000800f0b76 0x5f400a8026801f 0x124a008c005001a 0xeac2e883e5005a) (w 0x40018011020e 0x14009800f001a 0x541d581068023 0x7f400085bb0006)))) (q (q (q (w 0x3c008800d0b5e 0xdc0064003800a 0x73a001c0050006 0x140e8400d800a) (w 0x460028088801f 0x6aa009c0050115 0x140d64015800a 0x9e002829c803f)) (q (w 0x53a014c00505a5 0x140b6402d800a 0xc600282ec805f 0x3fa019c0050155) (w 0x14197403b800a 0x106002825e807b 0x842022c0050401 0x1407e404b800a))) (q (q (w 0x14600283ac809f 0xf7a029c0050209 0x1401b4055800a 0x15e002842c806f) (w 0xc3202cc0050769 0x14125405d800a 0x186002808480bf 0x7da031c00503e9)) (q (w 0x141074067800a 0x1b6002817c80d3 0x1352032c00500c9 0x1408c406f800a) (w 0x1e002800680e7 0x272002c005017d 0x11b42864079803e 0x17942ea407b8a42))))) (q (q (q (q (w 0x1fe2ba800880fb 0x3203ec07d0c2d 0x2da009c01300e6 0x37c290407380de) (w 0x1f430b855b00ca 0x136054804d00fb 0x104040c5410a31 0x13403e800100d2)) (q (w 0x87c03e86c90006 0xc026807d0002 0xc31040418152 0x1be0378520809b) (w 0x1754037805f0105 0x10d4238405f80ae 0x15202fc44500be 0x14017809d003e))) (q (q (w 0x1e4022401f8086 0x17a002c043000a 0x118402b402f8c2a 0x18aa02ac02f0087) (w 0x17e23085d70342 0xbc000804100aa 0x154230807080ab 0xbbc00c4055805e)) (q (w 0xa1c0cb806b07c6 0x44022805d0052 0x344009c0030026 0x1b421083fb07fa) (w 0x6602a802f086a 0x10841fd83fd0025 0x584091401380da 0xd64220813f001e)))) (q (q (q (w 0x43414782ef001f 0xff4189803d0016 0x1fa017c00307f6 0xc5c202830504ee) (w 0x1b7c0074027804e 0xa3c2ba82ef080e 0xbc013800b021a 0x1c2df400b8006)) (q (w 0x1e2ea80410036 0x1a007c0290245 0x402f40298086 0x10401480370952) (w 0x1442104029800e 0xf4091402f80d2 0x13c01783fb02ee 0xc03080690842))) (q (q (w 0xc0008081005f 0x10201ec0070032 0xdc01240238046 0x6401e80230002) (w 0x1b7407a8029000e 0xc00380010032 0x660328520800f 0x3ea011c01b0081)) (q (w 0x8c00c85bf00b2 0x1e003846b000e 0x8e00382630c2d 0x10d407580130371) (w 0x8c00385cd0082 0x4308860f0752 0x1c30b8003000e 0x11ac00386168027)))))) (q (q (q (q (q (w 0x1a5c0f140078026 0x36429e40138176 0x1c234800700a6 0x2a400384690ab6) (w 0x19423485d48047 0x8e003802300f6 0x156a012c053000d 0x8c012853d01ae)) (q (w 0x1c052800708d2 0x1c00e81b08047 0x16fc00d8022803b 0x19400e85d48037) (w 0x6e290801b00c6 0x36001800f0019 0x6c32a846f000d 0x2f2003c00708d2))) (q (q (w 0x1752007c0610092 0x78403b40198032 0x1ba009c5790026 0x1484007801b80da) (w 0x11a007c04d0196 0x3c00ec63b08ba 0x1ac025400f800e 0x5c0a58757021a)) (q (w 0x140ae8039060e 0xd402d4017800e 0x4a002c005007e 0x7429086090036) (w 0xb42ee4013800e 0x7c32d82b30066 0x57401380730076 0x18ec20a80170092)))) (q (q (q (w 0x1c29080610036 0x18400d8004802f 0x18a418c80170a42 0x4c1bd8261001e) (w 0x1607a80830006 0x1c00283a10c2d 0x3e00381c0800b 0x18ea002c00508b2)) (q (w 0x1403a4013800e 0x1422780138026 0x116c0e04005800e 0x160038013000a) (w 0x1494300802f0c75 0x1882003c005000e 0x4e001805708c2 0x2a00bc3a90009))) (q (q (w 0x1484015862900c2 0x140098057002e 0x2c22a80568017 0x5c026400b800e) (w 0x4fc0a683ce8027 0xa3c2038359001a 0x242b685750042 0x8dc20a83d30da2)) (q (w 0x4c2fe86290162 0x140018011086a 0x20c00c40098a42 0x1c00580090c2e) (w 0x32004c00708b2 0x5403080630062 0x2e29080050012 0x106400580670841))))) (q (w 0x1c22e80070012 0x116403a400781ea 0x185a003c007001e 0x1e007800708b2) (w 0x1e003845d001d 0x4001861d0009 0xc28f80048003 0x70002)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h52 h58 h59 h60 h64 h79 h106 h108 h120 h122 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730340 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1429,(R u121 Z2940 121),Z4113⟩,⟨Z499,(R u106 Z1755 106),Z3331,Z499⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2076 57),(R Z3919 u79 79),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1144 21),(R (R Z2483 u80 80) u108 108),Z4004,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1475 85),(R (R (R Z3102 u108 108) u116 116) u122 122),(R Z4145 u60 60)⟩,⟨Z547,Z1814,Z3566,Z547⟩,⟨Z930,Z2213,(R Z3937 u60 60),Z930⟩,⟨Z1229,(R Z2644 u116 116),Z4035,Z1229⟩⟩,⟨⟨Z182,Z1533,(R u128 Z3200 128),Z182⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 (R Z1904 u69 69) 101),Z3670,(R (R Z665 u69 69) u79 79)⟩,⟨Z985,Z2332,(R Z3961 u79 79),Z985⟩,⟨Z1315,(R Z2776 u56 56),Z4063,Z1315⟩⟩,⟨⟨(R u65 Z446 65),Z1606,(R u128 (R u120 Z3301 120) 128),(R u65 Z446 65)⟩,⟨(R u16 Z785 16),(R u101 Z1998 101),Z3876,(R u16 Z785 16)⟩,⟨(R u85 Z1060 85),Z2389,Z3981,(R u85 Z1060 85)⟩,⟨Z1372,(R u128 (R u120 Z2887 120) 128),Z4086,Z1372⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1433,(R u121 Z2944 121),(R Z4130 u60 60)⟩,⟨(R u106 Z504 106),Z1765,Z3341,(R u106 Z504 106)⟩,⟨Z883,(R u121 Z2102 121),Z3923,Z883⟩,⟨(R u85 Z1167 85),Z2586,Z4013,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1490 85),(R u121 Z3132 121),(R Z4151 u60 60)⟩,⟨(R Z559 u79 79),(R Z1866 u108 108),Z3575,(R Z559 u79 79)⟩,⟨Z944,(R Z2219 u108 108),Z3941,Z944⟩,⟨(R u57 Z1251 57),(R u52 Z2651 52),Z4045,(R u57 Z1251 57)⟩⟩,⟨⟨Z187,Z1544,(R (R Z3233 u59 59) u64 64),Z187⟩,⟨(R u16 Z672 16),(R u101 Z1934 101),Z3739,(R u16 Z672 16)⟩,⟨Z1017,Z2359,(R Z3965 u79 79),Z1017⟩,⟨Z1328,Z2796,Z4067,Z1328⟩⟩,⟨⟨Z462,(R u37 (R u1 Z1672 1) 37),(R u128 (R u120 Z3307 120) 128),Z462⟩,⟨(R u16 Z789 16),Z2016,Z3881,(R u16 Z789 16)⟩,⟨(R u85 Z1068 85),Z2399,Z3986,(R u85 Z1068 85)⟩,⟨Z1390,(R u128 (R u120 Z2900 120) 128),(R Z4097 u60 60),Z1390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1437,(R u121 Z3028 121),Z4134⟩,⟨Z518,Z1798,Z3500,Z518⟩,⟨Z901,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3927,Z901⟩,⟨Z1187,(R (R Z2593 u116 116) u122 122),Z4017,Z1187⟩⟩,⟨⟨(R u65 Z130 65),Z1511,(R u121 Z3150 121),(R Z4157 u60 60)⟩,⟨Z599,(R (R Z1870 u108 108) u116 116),Z3591,Z599⟩,⟨Z968,Z2299,Z3947,Z968⟩,⟨(R u121 Z1274 121),(R u37 (R u21 Z2710 21) 37),Z4051,(R u121 Z1274 121)⟩⟩,⟨⟨(R Z400 u80 80),Z1559,(R u128 Z3241 128),(R Z400 u80 80)⟩,⟨(R Z719 u80 80),(R u37 Z1970 37),Z3816,(R Z719 u80 80)⟩,⟨Z1027,(R u106 Z2368 106),(R Z3971 u79 79),Z1027⟩,⟨(R Z1339 u122 122),(R Z2829 u56 56),Z4072,(R Z1339 u122 122)⟩⟩,⟨⟨Z486,(R u101 (R u65 Z1698 65) 101),(R u128 Z3313 128),Z486⟩,⟨(R u16 Z793 16),(R u120 Z2045 120),Z3886,(R u16 Z793 16)⟩,⟨(R u21 Z1083 21),Z2420,Z3992,(R u21 Z1083 21)⟩,⟨Z1421,(R u57 Z2925 57),Z4101,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1441,(R u121 Z3038 121),Z4139⟩,⟨Z532,Z1808,Z3524,Z532⟩,⟨Z923,Z2170,Z3932,Z923⟩,⟨(R u120 Z1221 120),Z2639,Z4029,(R u120 Z1221 120)⟩⟩,⟨⟨Z177,Z1519,(R (R Z3180 u58 58) u64 64),(R Z4165 u60 60)⟩,⟨(R Z615 u108 108),(R u101 Z1891 101),Z3619,(R Z615 u108 108)⟩,⟨Z972,(R u101 Z2313 101),Z3954,Z972⟩,⟨(R (R Z1310 u28 28) u58 58),(R u101 (R u85 Z2742 85) 101),Z4057,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z437 65),Z1571,(R u128 (R u120 Z3295 120) 128),(R u65 Z437 65)⟩,⟨(R u16 Z780 16),(R u101 Z1987 101),Z3868,(R u16 Z780 16)⟩,⟨(R Z1040 u116 116),(R u106 Z2374 106),(R Z3976 u79 79),(R Z1040 u116 116)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u120 Z2842 120),Z4078,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u106 Z495 106),Z1750,Z3322,(R u106 Z495 106)⟩,⟨Z830,(R u120 Z2054 120),Z3909,Z830⟩,⟨(R u85 Z1109 85),(R Z2434 u79 79),Z3999,(R u85 Z1109 85)⟩,⟨Z1425,(R u121 Z2936 121),Z4107,Z1425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1430,(R u121 Z2941 121),Z4124⟩,⟨(R u106 Z500 106),(R u106 Z1756 106),Z3333,(R u106 Z500 106)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u121 (R u106 Z2093 106) 121),Z3920,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1156 85),(R u121 Z2516 121),Z4008,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1481 85),Z3105,Z4146⟩,⟨Z548,Z1817,Z3570,Z548⟩,⟨Z932,Z2215,Z3938,Z932⟩,⟨Z1235,(R Z2645 u116 116),Z4036,Z1235⟩⟩,⟨⟨Z183,Z1538,(R Z3209 u122 122),Z183⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 Z1913 37),Z3716,(R (R Z668 u69 69) u79 79)⟩,⟨Z988,Z2343,(R Z3962 u79 79),Z988⟩,⟨Z1316,(R u120 Z2790 120),Z4064,Z1316⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1628 u28 28) u64 64),(R u128 Z3303 128),(R u65 Z447 65)⟩,⟨(R u16 Z786 16),(R u101 Z2000 101),Z3878,(R u16 Z786 16)⟩,⟨(R u85 Z1061 85),Z2390,Z3983,(R u85 Z1061 85)⟩,⟨Z1375,(R u120 Z2888 120),Z4088,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1434,(R (R u121 Z2945 121) u122 122),Z4131⟩,⟨(R u106 Z505 106),Z1773,Z3412,(R u106 Z505 106)⟩,⟨Z894,(R u121 Z2106 121),Z3924,Z894⟩,⟨(R u85 Z1168 85),(R (R Z2588 u116 116) u122 122),Z4014,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1493 85),(R u121 Z3137 121),Z4152⟩,⟨(R Z564 u79 79),(R Z1867 u116 116),Z3578,(R Z564 u79 79)⟩,⟨Z945,(R Z2220 u108 108),Z3942,Z945⟩,⟨(R u121 Z1265 121),(R u52 Z2657 52),(R Z4047 u60 60),(R u121 Z1265 121)⟩⟩,⟨⟨Z188,Z1545,(R (R Z3234 u59 59) u64 64),Z188⟩,⟨(R u16 Z675 16),(R u101 Z1936 101),Z3756,(R u16 Z675 16)⟩,⟨Z1018,(R u106 Z2361 106),(R Z3966 u79 79),Z1018⟩,⟨(R Z1336 u122 122),Z2797,Z4069,(R Z1336 u122 122)⟩⟩,⟨⟨Z465,(R u37 (R u1 Z1677 1) 37),(R u128 (R u120 Z3308 120) 128),Z465⟩,⟨(R u16 Z790 16),Z2022,Z3882,(R u16 Z790 16)⟩,⟨(R u85 Z1069 85),Z2401,Z3987,(R u85 Z1069 85)⟩,⟨Z1391,(R u128 (R u120 Z2905 120) 128),(R Z4098 u60 60),Z1391⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1438,(R u121 Z3029 121),Z4135⟩,⟨Z522,Z1799,Z3505,Z522⟩,⟨Z903,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3928,Z903⟩,⟨Z1193,Z2594,Z4019,Z1193⟩⟩,⟨⟨Z172,Z1512,Z3155,Z4158⟩,⟨(R Z612 u80 80),(R u37 (R Z1888 u5 5) 37),Z3596,(R Z612 u80 80)⟩,⟨Z969,(R u101 Z2304 101),Z3948,Z969⟩,⟨(R u121 Z1277 121),(R u37 (R u21 Z2716 21) 37),Z4052,(R u121 Z1277 121)⟩⟩,⟨⟨(R Z403 u80 80),Z1560,Z3263,(R Z403 u80 80)⟩,⟨(R Z720 u80 80),(R u37 Z1972 37),Z3820,(R Z720 u80 80)⟩,⟨Z1029,Z2370,(R Z3972 u79 79),Z1029⟩,⟨(R Z1340 u122 122),(R u120 Z2837 120),Z4074,(R Z1340 u122 122)⟩⟩,⟨⟨Z488,(R u101 (R u65 Z1703 65) 101),Z3317,Z488⟩,⟨(R u16 Z794 16),(R u120 Z2047 120),Z3895,(R u16 Z794 16)⟩,⟨(R u85 Z1103 85),Z2425,Z3993,(R u85 Z1103 85)⟩,⟨Z1422,(R u57 Z2928 57),Z4102,Z1422⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1445,(R u121 Z3039 121),Z4140⟩,⟨Z541,Z1809,Z3546,Z541⟩,⟨Z924,(R (R Z2191 u44 44) u59 59),Z3933,Z924⟩,⟨(R u120 Z1226 120),(R Z2641 u116 116),(R Z4031 u60 60),(R u120 Z1226 120)⟩⟩,⟨⟨Z178,Z1527,(R (R Z3181 u58 58) u64 64),(R Z4166 u60 60)⟩,⟨(R (R Z616 u80 80) u108 108),(R u101 Z1894 101),Z3620,(R (R Z616 u80 80) u108 108)⟩,⟨Z980,(R u101 Z2316 101),Z3956,Z980⟩,⟨(R (R Z1311 u28 28) u58 58),(R u101 (R u85 Z2745 85) 101),Z4058,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z440 65),Z1572,(R u128 Z3297 128),(R u65 Z440 65)⟩,⟨(R u16 Z781 16),(R u101 Z1988 101),Z3873,(R u16 Z781 16)⟩,⟨(R Z1041 u116 116),Z2379,(R (R Z3978 u60 60) u79 79),(R Z1041 u116 116)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2849,Z4083,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z496,(R u106 Z1752 106),Z3325,Z496⟩,⟨(R u21 (R u1 Z836 1) 21),(R u120 Z2056 120),(R Z3915 u60 60),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1111 85),Z2435,Z4000,(R u85 Z1111 85)⟩,⟨Z1426,(R u121 Z2937 121),Z4109,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1431,(R u121 Z2942 121),Z4126⟩,⟨(R u106 Z501 106),(R u106 Z1758 106),Z3337,(R u106 Z501 106)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u121 (R u106 Z2096 106) 121),Z3921,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1157 85),Z2537,(R Z4011 u60 60),(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1482 85),(R u57 Z3106 57),Z4147⟩,⟨Z554,Z1851,Z3572,Z554⟩,⟨Z936,(R Z2217 u108 108),Z3939,Z936⟩,⟨(R u57 Z1239 57),Z2646,Z4040,(R u57 Z1239 57)⟩⟩,⟨⟨Z184,Z1540,Z3211,Z184⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1932 101),Z3719,(R (R Z670 u69 69) u79 79)⟩,⟨Z989,Z2345,(R Z3963 u79 79),Z989⟩,⟨Z1319,(R u120 Z2791 120),Z4065,Z1319⟩⟩,⟨⟨Z455,(R u128 Z1645 128),(R u128 (R u120 Z3304 120) 128),Z455⟩,⟨(R u16 Z787 16),Z2009,Z3879,(R u16 Z787 16)⟩,⟨(R u85 Z1064 85),Z2392,Z3984,(R u85 Z1064 85)⟩,⟨Z1388,(R u128 (R u120 Z2893 120) 128),Z4090,Z1388⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1435,(R u121 Z3026 121),Z4132⟩,⟨Z506,Z1796,Z3443,Z506⟩,⟨Z897,(R u121 Z2109 121),Z3925,Z897⟩,⟨(R u85 Z1170 85),(R (R Z2589 u116 116) u122 122),Z4015,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1500,(R u121 Z3143 121),Z4153⟩,⟨Z565,(R (R Z1868 u108 108) u116 116),Z3579,Z565⟩,⟨Z959,(R Z2221 u108 108),Z3944,Z959⟩,⟨(R u121 Z1268 121),(R u52 Z2663 52),Z4049,(R u121 Z1268 121)⟩⟩,⟨⟨Z284,Z1550,(R (R Z3236 u59 59) u64 64),Z284⟩,⟨(R u16 Z684 16),(R u101 Z1939 101),Z3762,(R u16 Z684 16)⟩,⟨Z1020,(R u106 Z2362 106),(R Z3968 u79 79),Z1020⟩,⟨(R Z1337 u122 122),Z2798,Z4070,(R Z1337 u122 122)⟩⟩,⟨⟨Z471,(R u37 (R u1 Z1678 1) 37),(R u128 Z3309 128),Z471⟩,⟨(R u16 Z791 16),Z2042,Z3883,(R u16 Z791 16)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2409,Z3988,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1392,(R u120 (R Z2908 u116 116) 120),Z4099,Z1392⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1439,(R u121 Z3036 121),Z4136⟩,⟨Z528,Z1800,Z3519,Z528⟩,⟨Z906,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3930,Z906⟩,⟨(R Z1205 u56 56),Z2613,Z4025,(R Z1205 u56 56)⟩⟩,⟨⟨Z175,Z1513,Z3158,Z4159⟩,⟨(R (R Z613 u80 80) u108 108),(R u101 Z1889 101),Z3614,(R (R Z613 u80 80) u108 108)⟩,⟨Z970,(R u101 Z2310 101),Z3949,Z970⟩,⟨Z1282,(R u37 (R u21 Z2720 21) 37),Z4053,Z1282⟩⟩,⟨⟨(R Z405 u80 80),Z1562,(R u128 Z3291 128),(R Z405 u80 80)⟩,⟨(R Z723 u80 80),(R u101 Z1985 101),Z3833,(R Z723 u80 80)⟩,⟨(R Z1037 u116 116),(R u106 Z2372 106),(R Z3973 u79 79),(R Z1037 u116 116)⟩,⟨Z1341,(R u120 Z2838 120),(R Z4076 u60 60),Z1341⟩⟩,⟨⟨(R u106 Z489 106),(R u101 (R u65 Z1704 65) 101),Z3318,(R u106 Z489 106)⟩,⟨(R u16 Z796 16),Z2048,Z3896,(R u16 Z796 16)⟩,⟨(R u85 Z1104 85),(R Z2430 u79 79),Z3997,(R u85 Z1104 85)⟩,⟨Z1423,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4104,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1461 21),(R u121 Z3040 121),Z4141⟩,⟨Z542,Z1811,Z3563,Z542⟩,⟨Z927,(R (R Z2193 u44 44) u59 59),Z3934,Z927⟩,⟨(R u120 Z1227 120),(R Z2642 u116 116),Z4032,(R u120 Z1227 120)⟩⟩,⟨⟨Z179,Z1529,(R (R Z3184 u58 58) u64 64),Z4167⟩,⟨(R (R Z617 u80 80) u108 108),(R u101 Z1895 101),Z3663,(R (R Z617 u80 80) u108 108)⟩,⟨Z982,Z2325,(R Z3958 u60 60),Z982⟩,⟨(R Z1313 u58 58),(R u101 (R u85 Z2746 85) 101),Z4060,(R Z1313 u58 58)⟩⟩,⟨⟨(R u65 Z441 65),Z1580,(R u128 (R u120 Z3298 120) 128),(R u65 Z441 65)⟩,⟨(R u16 Z783 16),(R u101 Z1995 101),Z3874,(R u16 Z783 16)⟩,⟨(R u21 Z1044 21),Z2382,(R Z3979 u79 79),(R u21 Z1044 21)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2850,Z4084,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z497,(R u106 Z1753 106),Z3327,Z497⟩,⟨(R u21 (R u1 Z842 1) 21),(R u120 Z2057 120),Z3916,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1130 21),(R u16 Z2439 16),Z4002,(R u21 Z1130 21)⟩,⟨Z1427,(R u121 Z2938 121),(R Z4111 u60 60),Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1432,(R u121 Z2943 121),Z4128⟩,⟨(R u106 Z503 106),Z1761,Z3339,(R u106 Z503 106)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 (R u106 Z2100 106) 121),Z3922,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1166 85),Z2541,(R Z4012 u60 60),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1488 85),(R u57 Z3112 57),Z4149⟩,⟨Z558,(R (R Z1865 u108 108) u116 116),Z3574,Z558⟩,⟨Z941,(R Z2218 u108 108),(R Z3940 u79 79),Z941⟩,⟨(R u57 Z1248 57),(R u52 Z2650 52),Z4041,(R u57 Z1248 57)⟩⟩,⟨⟨Z185,Z1543,(R (R Z3232 u59 59) u64 64),Z185⟩,⟨Z671,(R u101 Z1933 101),Z3722,Z671⟩,⟨Z990,(R u106 Z2356 106),(R Z3964 u79 79),Z990⟩,⟨Z1325,(R u120 Z2792 120),Z4066,Z1325⟩⟩,⟨⟨Z459,(R Z1653 u80 80),(R u128 (R u120 Z3305 120) 128),Z459⟩,⟨(R u16 Z788 16),Z2011,Z3880,(R u16 Z788 16)⟩,⟨(R u85 Z1066 85),Z2394,Z3985,(R u85 Z1066 85)⟩,⟨Z1389,(R u128 (R u120 Z2899 120) 128),Z4092,Z1389⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1436,(R u121 Z3027 121),Z4133⟩,⟨Z512,Z1797,Z3488,Z512⟩,⟨Z898,(R u106 Z2161 106),Z3926,Z898⟩,⟨Z1182,(R (R Z2591 u116 116) u122 122),Z4016,Z1182⟩⟩,⟨⟨(R u65 Z129 65),Z1501,(R u121 Z3144 121),(R Z4156 u60 60)⟩,⟨Z594,(R (R Z1869 u108 108) u116 116),Z3589,Z594⟩,⟨Z967,(R u37 Z2278 37),Z3946,Z967⟩,⟨(R u121 Z1271 121),Z2700,Z4050,(R u121 Z1271 121)⟩⟩,⟨⟨Z287,Z1553,(R u128 Z3240 128),Z287⟩,⟨Z717,Z1958,Z3763,Z717⟩,⟨Z1023,(R u106 Z2366 106),(R Z3969 u79 79),Z1023⟩,⟨(R Z1338 u122 122),Z2804,Z4071,(R Z1338 u122 122)⟩⟩,⟨⟨(R Z481 u42 42),(R u101 (R u65 Z1692 65) 101),(R u128 (R u120 Z3310 120) 128),(R Z481 u42 42)⟩,⟨(R u16 Z792 16),(R u120 Z2043 120),Z3885,(R u16 Z792 16)⟩,⟨Z1076,Z2413,Z3990,Z1076⟩,⟨Z1393,(R u57 Z2924 57),Z4100,Z1393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1440,(R u121 Z3037 121),(R Z4138 u60 60)⟩,⟨Z531,Z1801,Z3521,Z531⟩,⟨Z920,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3931,Z920⟩,⟨(R u120 Z1215 120),Z2636,Z4028,(R u120 Z1215 120)⟩⟩,⟨⟨Z176,Z1518,(R (R Z3179 u58 58) u64 64),Z4161⟩,⟨(R (R Z614 u80 80) u108 108),(R u101 Z1890 101),Z3615,(R (R Z614 u80 80) u108 108)⟩,⟨Z971,(R u101 Z2311 101),Z3952,Z971⟩,⟨Z1288,(R u101 (R u85 Z2736 85) 101),Z4056,Z1288⟩⟩,⟨⟨(R u65 Z434 65),Z1563,(R u128 (R u120 Z3292 120) 128),(R u65 Z434 65)⟩,⟨(R u16 Z778 16),(R u101 Z1986 101),Z3861,(R u16 Z778 16)⟩,⟨(R Z1039 u116 116),(R u106 Z2373 106),(R Z3974 u79 79),(R Z1039 u116 116)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u120 Z2839 120),Z4077,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u106 Z492 106),(R u106 Z1749 106),Z3321,(R u106 Z492 106)⟩,⟨(R u16 Z797 16),(R u120 Z2049 120),(R Z3897 u79 79),(R u16 Z797 16)⟩,⟨(R u85 Z1107 85),(R Z2432 u79 79),Z3998,(R u85 Z1107 85)⟩,⟨Z1424,(R u121 Z2935 121),Z4105,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1470,(R u121 Z3041 121),Z4143⟩,⟨Z546,Z1813,Z3564,Z546⟩,⟨Z929,(R (R Z2195 u44 44) u59 59),Z3935,Z929⟩,⟨(R u120 Z1228 120),(R Z2643 u116 116),Z4034,(R u120 Z1228 120)⟩⟩,⟨⟨Z181,Z1532,(R u128 Z3198 128),Z181⟩,⟨(R Z640 u5 5),(R u101 Z1898 101),Z3668,(R Z640 u5 5)⟩,⟨Z983,Z2329,Z3959,Z983⟩,⟨(R (R Z1314 u28 28) u58 58),Z2753,(R Z4062 u60 60),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z443 65),Z1584,(R u128 (R u120 Z3299 120) 128),(R u65 Z443 65)⟩,⟨(R u16 Z784 16),(R u101 Z1996 101),Z3875,(R u16 Z784 16)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2388,(R Z3980 u79 79),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1369,Z2858,Z4085,Z1369⟩⟩,⟨⟨(R u106 Z498 106),Z1754,Z3328,(R u106 Z498 106)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2064,Z3918,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1133 21),(R (R Z2456 u44 44) u64 64),Z4003,(R u21 Z1133 21)⟩,⟨Z1428,(R u121 Z2939 121),Z4112,Z1428⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
