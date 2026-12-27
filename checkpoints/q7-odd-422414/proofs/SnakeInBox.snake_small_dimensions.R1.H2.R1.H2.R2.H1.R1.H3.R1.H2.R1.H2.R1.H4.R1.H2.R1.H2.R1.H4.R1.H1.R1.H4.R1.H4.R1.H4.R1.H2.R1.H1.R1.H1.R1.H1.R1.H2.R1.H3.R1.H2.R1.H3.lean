import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit344456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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
private def s2387158 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12416524455) (lf 630859) (lf 3178821)) (node (lf 3154255887) (lf 91882494582086001678942224) (lf 47834326425623) (lf 126454038577176)) (node (lf 47832446984199) (lf 100617260679318) (lf 893029) (lf 12214640694)) (node (lf 2214830097) (lf 106115557171377) (lf 16175169712) (lf 15436914790))) (node (node (lf 2617434119) (lf 11745468587) (lf 113813078204559) (lf 3277139)) (node (lf 783705509597364358) (lf 132504104607889) (lf 8120901719) (lf 126454307012636)) (node (lf 84122774184073) (lf 106115288719541) (lf 127558852821158) (lf 933946)) (node (lf 106113677861009) (lf 1859779) (lf 136905641074869) (lf 106113677861009))) (node (node (lf 110512261177481) (lf 12684992653) (lf 12396716463577138528272) (lf 3219847)) (node (lf 1812111379) (lf 4094074931) (lf 136903761928345) (lf 14362001443)) (node (lf 3959660571) (lf 7084382990303170461848) (lf 136904835915945) (lf 737347)) (node (lf 1417385) (lf 56630687948871) (lf 7852499005) (lf 1417385))) (node (node (lf 13624369291) (lf 96768768688294) (lf 5973385299) (lf 9664610320)) (node (lf 99516339658901) (lf 9002857885867424759956) (lf 761933) (lf 13087653934)) (node (lf 121508719730829) (lf 4094124061) (lf 1941613) (lf 131955220676686)) (node (lf 100616656707719) (lf 860233) (lf 3211543) (lf 100616656707719)))) (node (node (node (lf 1597575) (lf 11879653513) (lf 893005) (lf 3293509)) (node (lf 43433863536651) (lf 106114751783081) (lf 47834259308566) (lf 10469269532)) (node (lf 100615582834823) (lf 35737953558569) (lf 1941733) (lf 12214747190)) (node (lf 270361) (lf 869298094524989600) (lf 63779392733266) (lf 1876082))) (node (node (lf 10134610055) (lf 3288703019) (lf 13893157006) (lf 3228003)) (node (lf 79724190736521) (lf 1466419) (lf 8120901717) (lf 11677319203)) (node (lf 101715094462601) (lf 106115288719513) (lf 1908841) (lf 113262583201856)) (node (lf 319523) (lf 11953940565911115726914) (lf 66528306077785) (lf 319523))) (node (node (lf 1812062219) (lf 26941189349415) (lf 63228026200147) (lf 95667175669776)) (node (lf 12013707411) (lf 7852236853) (lf 51133398278171) (lf 1335397)) (node (lf 6107127827) (lf 32439015923739) (lf 8855486620552901755048) (lf 15436636262)) (node (lf 1876141) (lf 113812943986823) (lf 7248511036) (lf 1876141))) (node (node (lf 95117487743115) (lf 1450033) (lf 7852499029) (lf 10939990040)) (node (lf 1237015) (lf 30790016974886) (lf 14832730268) (lf 11677769774)) (node (lf 8117414157133615939724) (lf 4362575901) (lf 13429734148748914294828) (lf 14362124374)) (node (lf 127005875298439) (lf 15638143177) (lf 3309861) (lf 127005875298439)))) (node (node (node (lf 1335443) (lf 15637749897) (lf 15906611405) (lf 3342663)) (node (lf 81605370723237347941498886) (lf 132504104607919) (lf 118761685926086) (lf 105563585773596)) (node (lf 118209782145159) (lf 66524279136281) (lf 57181517660230) (lf 1597498)) (node (lf 2214830105) (lf 106115221553312) (lf 2007157) (lf 15435972710))) (node (node (lf 13355901063) (lf 7315267629) (lf 925775) (lf 3342697)) (node (lf 97316510998665) (lf 63225878437907) (lf 8120901657) (lf 475171)) (node (lf 119309428007061) (lf 136901614297241) (lf 66527500754985) (lf 15369502784)) (node (lf 1368227) (lf 1679561) (lf 66528238960696) (lf 1368227))) (node (node (lf 5033385995) (lf 26391433527334) (lf 63228026183699) (lf 13087408144)) (node (lf 14161207443) (lf 12148170901) (lf 50033282596890) (lf 16107462768)) (node (lf 10470252690) (lf 32438948806682) (lf 1941707) (lf 1597554)) (node (lf 30239724216359) (lf 118211393151111) (lf 3227907) (lf 30239724216359))) (node (node (lf 112711552835723) (lf 35737416622097) (lf 14295916693) (lf 105563317338136)) (node (lf 5838675991) (lf 101717107957911) (lf 729121) (lf 11677876270)) (node (lf 2214813711) (lf 103915929829532) (lf 1974385) (lf 14362230870)) (node (lf 1384489) (lf 1663051) (lf 3244331) (lf 1384489)))) (node (node (node (lf 1006706695) (lf 32438747488267) (lf 5302214671) (lf 3293515)) (node (lf 113809185431687) (lf 132503030833297) (lf 1777753) (lf 117658213859356)) (node (lf 1253401) (lf 66524816023593) (lf 128108608643271) (lf 827450)) (node (lf 4362346521) (lf 811075) (lf 7852679221) (lf 16643981426))) (node (node (lf 92919001325703) (lf 15906218155) (lf 630801) (lf 3309941)) (node (lf 792721505079378060) (lf 98968060313746) (lf 136903762043081) (lf 1597475)) (node (lf 7969822186296669536392) (lf 106115288604825) (lf 108807751488355205353373736) (lf 136352327729216)) (node (lf 10773348927599370633250) (lf 1876181) (lf 136905574121656) (lf 10773348927599370633250))) (node (node (lf 10403045515) (lf 97318524510375) (lf 117661972979906) (lf 9664503824)) (node (lf 1220629) (lf 16443187381) (lf 761947) (lf 16644333688)) (node (lf 103914386186389) (lf 35738222026781) (lf 1859755) (lf 13825163342)) (node (lf 88859811084653856798556166) (lf 8486430125394151096454) (lf 3350935) (lf 88859811084653856798556166))) (node (node (lf 918828891648401546) (lf 62126769446957) (lf 14832803989) (lf 117657945423896)) (node (lf 47832446984211) (lf 101167352135846) (lf 13060808269526108487714) (lf 13087719478)) (node (lf 2147696654) (lf 35738154893360) (lf 62129655578672) (lf 15435874394)) (node (lf 3288670217) (lf 12175256454401242972170) (lf 3309875) (lf 3288670217))))) (node (node (node (node (lf 1138823) (lf 11342766217) (lf 6241755211) (lf 3195205)) (node (lf 5301739535) (lf 106114751783085) (lf 48384350765126) (lf 131951596797976)) (node (lf 84023517546404981246148614) (lf 1515577) (lf 958565) (lf 15369420854)) (node (lf 270365) (lf 106115557171361) (lf 16175136944) (lf 16107044965))) (node (node (lf 4764917767) (lf 11611234443) (lf 13893189830) (lf 3342675)) (node (lf 927820697673220230) (lf 8855301943827497320616) (lf 5973401625) (lf 131951865233436)) (node (lf 101715094462613) (lf 101717107974297) (lf 1044962122311188646) (lf 16643981370)) (node (lf 88521156264080) (lf 630857) (lf 136355885383892) (lf 88521156264080))) (node (node (lf 900812294115631238) (lf 15906349229) (lf 1728595) (lf 83572547584016)) (node (lf 1812127763) (lf 4094107701) (lf 1117012018962530504) (lf 14362632278)) (node (lf 6107144219) (lf 9150449853405433594024) (lf 136905372803273) (lf 1597530)) (node (lf 1482921) (lf 98530627489893313900199942) (lf 7785513052) (lf 1482921))) (node (node (lf 13624500363) (lf 96768768688270) (lf 6241820755) (lf 136349106503696)) (node (lf 117108525703317) (lf 1499191) (lf 761885) (lf 113261375242286)) (node (lf 6936696433977169445004) (lf 4362575925) (lf 7584194637) (lf 13825359950)) (node (lf 127005875314855) (lf 14564270279) (lf 3178789) (lf 127005875314855)))) (node (node (node (lf 1204363) (lf 15637815465) (lf 14832738507) (lf 3342661)) (node (lf 3154239495) (lf 97318524493969) (lf 119311441748119) (lf 10940022812)) (node (lf 118207768879239) (lf 35737953558553) (lf 2007269) (lf 136351656640566)) (node (lf 4362346513) (lf 106115490054320) (lf 63779392733234) (lf 16643981413))) (node (node (lf 11208351879) (lf 4094009387) (lf 113813011087502) (lf 3309923)) (node (lf 97316511015053) (lf 32439284441139) (lf 5973385241) (lf 11678277678)) (node (lf 119307280507017) (lf 136902151184567) (lf 66528037642343) (lf 117660629778496)) (node (lf 352291) (lf 1646787) (lf 66528305946681) (lf 352291))) (node (node (lf 2885804043) (lf 26941189349391) (lf 63228026216531) (lf 100065222246416)) (node (lf 14161191059) (lf 4279914871868140961812) (lf 50583642456138) (lf 15435874339)) (node (lf 3959644171) (lf 32989308665898) (lf 9150634525732254580904) (lf 16107044931)) (node (lf 1876149) (lf 127008023060679) (lf 3162371) (lf 1876149))) (node (node (lf 112709673787531) (lf 35737416622125) (lf 14564368595) (lf 95667712540696)) (node (lf 1677910035) (lf 30790016974870) (lf 761945) (lf 15369355310)) (node (lf 8117414155484147122316) (lf 106115557138589) (lf 16175177933) (lf 15369683030)) (node (lf 6715398561535624495238) (lf 14564270217) (lf 3326245) (lf 6715398561535624495238)))) (node (node (node (lf 1597587) (lf 8560118009301034123400) (lf 1062970472097464460) (lf 3162443)) (node (lf 96216999387275) (lf 132503030849681) (lf 118761685926038) (lf 10469531676)) (node (lf 819738705199775878) (lf 35737953542169) (lf 57181517660198) (lf 13825065018)) (node (lf 2214830097) (lf 581699) (lf 8121131123) (lf 136354877866086))) (node (node (lf 13356032135) (lf 7315365933) (lf 647185) (lf 3244397)) (node (lf 6493974569610265067656) (lf 92487031301390908245950482) (lf 103972048106303450790821912) (lf 1335354)) (node (lf 6789122479188201341064) (lf 106115288703129) (lf 66528037642313) (lf 126456722931776)) (node (lf 1400995) (lf 1745097) (lf 66528238829624) (lf 1400995))) (node (node (lf 9597722763) (lf 26391433527310) (lf 102157552558725185994768402) (lf 113259361976336)) (node (lf 12013756563) (lf 16443154611) (lf 1810525) (lf 933923)) (node (lf 10470252682) (lf 1548349) (lf 1941675) (lf 16643981379)) (node (lf 30239724199943) (lf 127007486173319) (lf 3260675) (lf 30239724199943))) (node (node (lf 95118293082253) (lf 62126769446959) (lf 14832836821) (lf 10201096216)) (node (lf 47832447000599) (lf 101717107859607) (lf 6174736416) (lf 136351119769646)) (node (lf 2214780943) (lf 1581121) (lf 7584194665) (lf 136353804124246)) (node (lf 3288670247) (lf 50033081294923) (lf 3309867) (lf 3288670247)))) (node (node (node (lf 1543626759) (lf 10994466657705893576714) (lf 5302181903) (lf 3342667)) (node (lf 113811198713999) (lf 106114751733905) (lf 5973401685) (lf 10469720092)) (node (lf 48932092911641) (lf 66524816023577) (lf 128108608643239) (lf 1876026)) (node (lf 88521223381137) (lf 1630403) (lf 8121131093) (lf 88521223381137))) (node (node (lf 110511187370119) (lf 12685025453) (lf 925769) (lf 3342709)) (node (lf 792721505079378056) (lf 100067571941522) (lf 119311441666201) (lf 1597603)) (node (lf 7969822190145161576584) (lf 136902151184553) (lf 136905372803303) (lf 13826023502)) (node (lf 1384611) (lf 1026937276964864194) (lf 136905573990584) (lf 1384611))) (node (node (lf 11476787339) (lf 97318524510351) (lf 963886882651390098) (lf 15369109520)) (node (lf 86321931657363) (lf 12685058197) (lf 6241869853) (lf 11677417518)) (node (lf 121508719730843) (lf 4362575931) (lf 15235375275) (lf 13825253454)) (node (lf 88859811120682653817520134) (lf 8486466154191170060422) (lf 3162383) (lf 88859811120682653817520134))) (node (node (lf 1171471) (lf 35737416572945) (lf 1761367) (lf 10201284632)) (node (lf 3691175943) (lf 101167352135830) (lf 1035953273856082082) (lf 113261912113206)) (node (lf 2147663886) (lf 35738154893344) (lf 16175169768) (lf 16107044954)) (node (lf 7046832169) (lf 13893214411) (lf 3211577) (lf 7046832169))))) (node (node (node (node (lf 1204359) (lf 15637749927) (lf 7315497035) (lf 3227973)) (node (lf 3154239499) (lf 97318524526737) (lf 48384350765078) (lf 10201481240)) (node (lf 100615582834835) (lf 35737953558581) (lf 1876195) (lf 126456051843126)) (node (lf 2214797329) (lf 106115557105825) (lf 64329148424243) (lf 16108003440))) (node (node (lf 11208302727) (lf 11745452171) (lf 113813011087502) (lf 3211609)) (node (lf 927837190347636870) (lf 8855234388183685070992) (lf 66526426882121) (lf 10469916700)) (node (lf 119307280507029) (lf 136901614297269) (lf 127558852591782) (lf 12885450816)) (node (lf 105563922038928) (lf 696393) (lf 134705476960436) (lf 105563922038928))) (node (node (lf 900812294652502150) (lf 8707709976289488486540) (lf 50033618231379) (lf 85771570872336)) (node (lf 5570224147) (lf 7852204085) (lf 977398781112287384) (lf 737315)) (node (lf 50031738724379) (lf 9150449853405299277976) (lf 136905372803241) (lf 1597541)) (node (lf 1876137) (lf 98531217785703672605851654) (lf 7785513020) (lf 1876137))) (node (node (lf 7453250302387237781643) (lf 96768768655502) (lf 7852433491) (lf 85772107743256)) (node (lf 954862087250813074) (lf 31339772796951) (lf 14832795852) (lf 117659421818926)) (node (lf 8117288054694580748428) (lf 35738221912093) (lf 7584194605) (lf 136353267253326)) (node (lf 100617059360903) (lf 15638012103) (lf 3195173) (lf 100617059360903)))) (node (node (node (lf 1335435) (lf 12416524425) (lf 15906480331) (lf 3162439)) (node (lf 5301723143) (lf 132503030849705) (lf 119311441649815) (lf 100066027552796)) (node (lf 118209782161559) (lf 66524816023607) (lf 1892455) (lf 12885426234)) (node (lf 270353) (lf 106115490054304) (lf 63779392602162) (lf 16644874360))) (node (node (lf 13355835527) (lf 7315234859) (lf 647245) (lf 3342691)) (node (lf 97316511015049) (lf 32439284424723) (lf 8120901705) (lf 12214255651)) (node (lf 101715094446217) (lf 101717107875993) (lf 62129454243881) (lf 12885639232)) (node (lf 417827) (lf 1679555) (lf 66527500640313) (lf 417827))) (node (node (lf 5033287691) (lf 26941189316623) (lf 50033618214931) (lf 9664151568)) (node (lf 10403111059) (lf 12416622771) (lf 50583642456090) (lf 15436374118)) (node (lf 6107127819) (lf 32989308665882) (lf 9150666052578913616040) (lf 16107724912)) (node (lf 1026919682631073954) (lf 118210990497927) (lf 3187075) (lf 1026919682631073954))) (node (node (lf 95118293049483) (lf 35737416622121) (lf 14832804051) (lf 100065759117336)) (node (lf 1677910023) (lf 30790016876566) (lf 6241853473) (lf 126455514972206)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 16175177901) (lf 126458199326806)) (node (lf 8486285992611741450374) (lf 15638012041) (lf 3211559) (lf 8486285992611741450374)))) (node (node (node (lf 873787397950750854) (lf 1400875) (lf 1695823) (lf 3195211)) (node (lf 113809185431691) (lf 106114751766673) (lf 118761685827734) (lf 13087506460)) (node (lf 963853893275631750) (lf 66524816023605) (lf 57181517430822) (lf 14362001466)) (node (lf 4362346525) (lf 614467) (lf 66528306159701) (lf 16107061360))) (node (node (lf 7305658333200028598407) (lf 11879686315) (lf 7583948817) (lf 3309933)) (node (lf 720655664502898824) (lf 100617462112403) (lf 136903762043093) (lf 12885426211)) (node (lf 7969714099905612644488) (lf 136902151184565) (lf 66528037642281) (lf 131954281152576)) (node (lf 1466531) (lf 1876169) (lf 66527433523256) (lf 1466531))) (node (node (lf 10403029131) (lf 26391433494542) (lf 102158438002440724053245970) (lf 117657408552976)) (node (lf 14161240211) (lf 12685090997) (lf 6241869909) (lf 1335410)) (node (lf 10403070090) (lf 35738222026805) (lf 15906463915) (lf 16644595832)) (node (lf 56628540203047) (lf 127008023044231) (lf 3293443) (lf 56628540203047))) (node (node (lf 112710479126669) (lf 62125695688721) (lf 16443449557) (lf 13087473688)) (node (lf 3691175955) (lf 100617327796375) (lf 1859683) (lf 12214288438)) (node (lf 1812127759) (lf 35738222010417) (lf 7584194609) (lf 827482)) (node (lf 3825541159) (lf 50033081278475) (lf 3178801) (lf 3825541159)))) (node (node (node (lf 2617368583) (lf 10994520700901422022666) (lf 43435743043599) (lf 3244369)) (node (lf 113811198697611) (lf 132504104607913) (lf 66526426882133) (lf 10469810204)) (node (lf 3246879176145877778452) (lf 94298575369917379513745432) (lf 128108608413863) (lf 15435874362)) (node (lf 106113677893785) (lf 1663171) (lf 8121131061) (lf 106113677893785))) (node (node (lf 92919001391241) (lf 11879686285) (lf 598033) (lf 3252619)) (node (lf 792721505079361672) (lf 1482805) (lf 136903762043033) (lf 13825064995)) (node (lf 7969822190145161560200) (lf 136902151184537) (lf 132506789404841) (lf 14362001475)) (node (lf 1417379) (lf 1630279) (lf 1121530463204868280) (lf 1417379))) (node (node (lf 13624270987) (lf 97318524477583) (lf 116562394103954) (lf 126453501706256)) (node (lf 117108257235091) (lf 16443220149) (lf 6241869853) (lf 105564793733166)) (node (lf 103914386137229) (lf 4094124085) (lf 1663147) (lf 15369617486)) (node (lf 100617059377319) (lf 598087) (lf 3211535) (lf 100617059377319))) (node (node (lf 1140973579) (lf 62126769446953) (lf 48934106587159) (lf 10201374744)) (node (lf 5838659591) (lf 828762948696850582) (lf 827491) (lf 117659958689846)) (node (lf 1745010702) (lf 35738154827808) (lf 132506990739632) (lf 933978)) (node (lf 7046897705) (lf 113813212455051) (lf 3277113) (lf 7046897705))))) (node (node (node (node (lf 1335431) (lf 12416589993) (lf 761933) (lf 3260741)) (node (lf 5301723147) (lf 132503030849709) (lf 48384350666774) (lf 136349643374616)) (node (lf 118207768879251) (lf 66524279136309) (lf 1908965) (lf 131953610063926)) (node (lf 4362346521) (lf 106115288670369) (lf 63228563054643) (lf 933989))) (node (node (lf 13355786375) (lf 1417261) (lf 13893189774) (lf 3318163)) (node (lf 1187857) (lf 8855301943827363070096) (lf 66526426882073) (lf 136349911810076)) (node (lf 119307817394327) (lf 106115288719529) (lf 127008761233574) (lf 13087801408)) (node (lf 1335331) (lf 696397) (lf 2039929) (lf 1335331))) (node (node (lf 1138699) (lf 1433647) (lf 63227757764691) (lf 10939924496)) (node (lf 5570256915) (lf 4094074901) (lf 1117012018828214424) (lf 1335386)) (node (lf 3959644179) (lf 33539064422427) (lf 132506789159081) (lf 1876163)) (node (lf 1482925) (lf 118211393167559) (lf 7785381948) (lf 1482925))) (node (node (lf 86321394720907) (lf 96218677297294) (lf 7852466261) (lf 10200834072)) (node (lf 954862087519248530) (lf 31339772698647) (lf 14832795804) (lf 11677679662)) (node (lf 8117414157133615939732) (lf 4362575917) (lf 7315497005) (lf 14362034262)) (node (lf 127005875364007) (lf 13490512009) (lf 3227941) (lf 127005875364007)))) (node (node (node (lf 1597579) (lf 15637881001) (lf 13758980237) (lf 3211591)) (node (lf 5301985295) (lf 106114751783057) (lf 118211661586583) (lf 10469457948)) (node (lf 118209782145171) (lf 66524279136297) (lf 57731273482279) (lf 548922)) (node (lf 532513) (lf 106115489988768) (lf 63228495937586) (lf 131956831289446))) (node (node (lf 11208417415) (lf 4094042157) (lf 647241) (lf 3211625)) (node (lf 97317584773263) (lf 63225878470707) (lf 5973286937) (lf 12215148598)) (node (lf 119307280490633) (lf 136901614297257) (lf 66527500755017) (lf 12885729344)) (node (lf 811043) (lf 1745091) (lf 66528238960728) (lf 811043))) (node (node (lf 2885902347) (lf 25841409253391) (lf 63227757748243) (lf 105562780467216)) (node (lf 12013723795) (lf 12685058227) (lf 50583642390554) (lf 16107044899)) (node (lf 6107389979) (lf 32989308600346) (lf 1941731) (lf 933955)) (node (lf 1368103) (lf 127008023109831) (lf 3195139) (lf 1368103))) (node (node (lf 112710479093899) (lf 62125695688745) (lf 16443416787) (lf 10201022488)) (node (lf 3691192343) (lf 30239925518358) (lf 761889) (lf 131953073193006)) (node (lf 2214813719) (lf 105565801316524) (lf 132507057627309) (lf 131955757547606)) (node (lf 8486322021408760414342) (lf 1044953874296258696) (lf 3162411) (lf 8486322021408760414342)))) (node (node (node (lf 1105927) (lf 32438747504683) (lf 5302214727) (lf 3244363)) (node (lf 96216999387271) (lf 132504104607917) (lf 118211594469526) (lf 113260167282716)) (node (lf 963870385950048390) (lf 35737953443865) (lf 56631426072614) (lf 737338)) (node (lf 2214797329) (lf 680003) (lf 66528306159669) (lf 136355548954736))) (node (node (lf 84122371432583) (lf 12684992683) (lf 925773) (lf 3285391)) (node (lf 792713258540826760) (lf 819754100241744018) (lf 119311441764505) (lf 12886237248)) (node (lf 7969822190145161576596) (lf 136901614280857) (lf 108807456308923179341512744) (lf 12885835840)) (node (lf 1859747) (lf 1745101) (lf 136905574121688) (lf 1859747))) (node (node (lf 13624254603) (lf 25841342136334) (lf 118211795902611) (lf 9664413712)) (node (lf 14161436819) (lf 12416622741) (lf 6241869901) (lf 16643981347)) (node (lf 3394471143134332141588) (lf 35738222026797) (lf 1859787) (lf 117661569302606)) (node (lf 56628540137479) (lf 7896134315035445444742) (lf 3326211) (lf 56628540137479))) (node (node (lf 112711552966797) (lf 35737416605713) (lf 16443482325) (lf 113259898847256)) (node (lf 5838659603) (lf 828762948696850582) (lf 13060754226330580041762) (lf 105565330604086)) (node (lf 2147696662) (lf 35738222010401) (lf 7584161841) (lf 1876058)) (node (lf 3825606697) (lf 12175202411205714526218) (lf 3211569) (lf 3825606697)))) (node (node (node (lf 4764852231) (lf 96218878664843) (lf 43435675926542) (lf 3162451)) (node (lf 113811198697607) (lf 132503030800529) (lf 5973401673) (lf 15369207836)) (node (lf 3246879176145877778440) (lf 94300641436780481642561560) (lf 127558852821190) (lf 16107044922)) (node (lf 106113677893777) (lf 1728707) (lf 112434528969722038816768052) (lf 106113677893777))) (node (node (lf 110511187435657) (lf 15906250925) (lf 925713) (lf 3187075)) (node (lf 1204243) (lf 3825639475) (lf 136903762026649) (lf 13825761358)) (node (lf 1269787) (lf 136901614182553) (lf 136904835915977) (lf 14362894422)) (node (lf 1482915) (lf 56630687899719) (lf 136904768684216) (lf 1482915))) (node (node (lf 11476885643) (lf 792729753094504590) (lf 1744981) (lf 131951059927056)) (node (lf 99516339626131) (lf 16443154581) (lf 761941) (lf 11677491246)) (node (lf 121508719730837) (lf 4094124077) (lf 129757540335786) (lf 126457662455886)) (node (lf 127005338443943) (lf 729161) (lf 3244303) (lf 127005338443943))) (node (node (lf 1140973575) (lf 62126769446929) (lf 48934106488855) (lf 15369175064)) (node (lf 5838921751) (lf 101167352037526) (lf 860261) (lf 12214550582)) (node (lf 1318945) (lf 35737886392352) (lf 132506990739632) (lf 16643981402)) (node (lf 11879653543) (lf 13893197963) (lf 3350935) (lf 11879653543))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e6e13a827f0db9 0x1e6c32482730c9d 0x1e7621887648f37 0xe64288479f8f2e) (w 0x6bc28947a18726 0x12c434045138352 0x1e5c25886828f47 0x1e9e0a781768f4b)) (q (w 0x1ea63bf8723031e 0x1e4a3d5c09b084d 0xa421447a38f46 0x1ebe25d83ba8f5b) (w 0x1c723d8c52b0b5d 0x109a3d9c779029e 0x10fc32e47b580f6 0x189c2f447b78f1e))) (q (q (w 0x1ee61d481b90c12 0x108a3ddc3bd0845 0x8142a647bd879e 0x1f0602c84268f7f) (w 0x10a23e1c3fb084d 0x75412847c58132 0x1f2621f86628f8f 0xac21447cb8f2e)) (q (w 0x1f3e139837e8f9b 0x1ec3e8c3bd0851 0x1f5607482fa8fa7 0x5e23ebc10b0929) (w 0x1f6e0c787d9829e 0x1f7632a83cf0cb9 0x152a3efc30d05d1 0x108a3f0c3e50a3a)))) (q (q (q (w 0xd6c1bc43fd87fa 0x16741ae85c486f3 0xcc1e581ec8fc7 0x1f9e29585b48fcb) (w 0x1fa60c480ef02f5 0x16fa15bc2cd056d 0x1b0c00a47eb897a 0xcb4099473f8e7e)) (q (w 0x1fbe14e83908fdb 0x1b1e3a186c70029 0x1ade39386b70029 0x1ace38886b30029) (w 0x5423d7c4b70f5d 0x45a0a8c1530016 0x1abc00a4153819a 0xa0c1c746af8df2))) (q (q (w 0x1fce0f383008fe3 0x17923fac4bd0b75 0x1fde0dc85fb0c82 0x7323fcc2830399) (w 0xea2361c76b0d86 0x17642f5476b8c02 0xa243fc45d98372 0x6c40da83008bd7)) (q (w 0xe6c1cf84968ff3 0x1ff6148838a8ff7 0x10a23ffc3cf0851 0xa5c1c74801878e) (w 0x6c40da82f89007 0x11e40af80e6900b 0x17405040e785b6 0xf6a050c4290846))))) (q (q (q (q (w 0xb3c17c48078736 0x17ae40281e70bd6 0x18c402c1e704cd 0x274214842707b6) (w 0xe6c1d085269013 0x203629585149017 0x1aae35586e10029 0x1fe63fd87f90029)) (q (w 0x1afe39d86bf0029 0x12dc39dc4570925 0x7b60d881ec901f 0x20460ee828904c9) (w 0x204e283850b0b71 0x1bca40ac3e90b05 0x10a240bc6e50942 0x14a42c1481987a6))) (q (q (w 0x108a40ec5b51037 0x1de240fc39b073a 0xfba410c6ff03aa 0x10fc3b74823841e) (w 0x209e0188428904b 0x178c414c63f0b95 0x16ca415c1b90002 0x15842bd482d8962)) (q (w 0xbde15482f6905f 0x172e2e685cb0001 0xe2a2e6c5930b19 0x70c418c29d06e2) (w 0x164c2e348338382 0x20b6188882c906b 0x13ee0db850509f5 0x1d8241bc43f0ca5)))) (q (q (q (w 0x10fc3414839887e 0x209641286549077 0x98a41bc8370ec1 0xabc1a6483d83fe) (w 0x2106193838a907f 0x187a421c43f0f29 0x18fc309461f8c7e 0xf9c1f282128c27)) (q (w 0x1bbc138865e908b 0xf3c215479b8f36 0x21261b08690908f 0x212e0178033092d) (w 0x152a426c4730775 0x152e2bd85810416 0x1692427c3d1092d 0x21462db85bf05b2))) (q (q (w 0x1522429c4a70b65 0x21562db85bb041e 0x7b242bc22504cd 0x216618082fb0402) (w 0x19a633a86690029 0xe3a33ac2690721 0x180242dc39105aa 0x18061d480011052)) (q (w 0x20aa414c2cf0719 0x58a42ec2ab055a 0x52036c06d06da 0x142c42841bb8376) (w 0x8ec1c6485f8b6e 0x21141ed48618722 0x71402083ba908b 0x139c1db84e88083)))))) (q (q (q (q (q (w 0x13a6030842a89cf 0x5da3ebc7af0fad 0xad417d486381e2 0x219e2c985b290cb) (w 0x1802434c4d90995 0x112435c3f307ea 0x834436c02707ce 0x21be29d8582841b)) (q (w 0x133a438c19d0719 0x11143004873829e 0x9a440d4445889a 0x206e18d837f0b6a) (w 0x125a43ac14102ed 0x13642674877879e 0x20f641e826690f3 0x21ee214802b0141))) (q (q (w 0x186a43ec0610f81 0x41fb85d70bfe 0x21fe041817a8c37 0x1bba440c2a10db9) (w 0x10bc1d448838862 0xa6c1c848858c16 0x22260ff81ec910f 0x13ca445c1890cd5)) (q (w 0x1364279488d89c6 0x182e30583a8911f 0x121a448c0370265 0xc4249489381fe) (w 0xb421148958922 0xcc42dd4897884e 0x226e1b0834c9133 0x124244ec3030721)))) (q (q (q (w 0xf6a44ac89507b2 0x7b21edc423112e 0x227e17c82fb005e 0x16fa450c0ff02ed) (w 0x228e2a085210402 0xea2452c1e30a41 0xcc1eb46058c0a 0x149a453c51f0a42)) (q (w 0x1efc29348a987a6 0x14ec2db47bf8a3e 0x22b61fd83da9157 0x171a457c2050a91) (w 0x43426348b18b22 0xea2459c491092e 0x3fc17546098c12 0x22de29485ae916b))) (q (q (w 0x15ea45cc3cf0921 0x20c0bc48bb8a76 0x22fe19585ba917b 0xae227dc3a109f5) (w 0x6c40f542b9836a 0x168e28585a283d7 0x169222dc39f08b5 0xe6c1eb45a58a16)) (q (w 0x11761cf845c87af 0x7ba22cc39f08b1 0x6d415d41ef8362 0x1f8628387e08577) (w 0x15221ecc39b07b1 0x141c2a645498a0e 0xade0da82b68a9b 0x86a3cdc3730f35))))) (q (q (q (q (w 0x6c43f2421b8356 0x14de27f85368fcb 0xfda1fcc39507f1 0x6ac10e43f7872a) (w 0x14e627f8538843b 0xaca2cfc5030b3d 0x14042b442b3835a 0x114e1cb84528ad3)) (q (w 0x76a22ac39708a9 0x6a40ec41db8352 0xf161c983c483b3 0x13da1e1c3930785) (w 0x6bc27c44f7835e 0x203e083880e89f3 0x21121c0c3810bd5 0xe5430d45eb8736))) (q (q (w 0x202600788088c37 0x1112422c39510d5 0x17540004445872e 0x175e2eb80008bab) (w 0x22e7c5cf0001 0x174c00045d18ba2 0x174e2f181b88003 0x6e22f1c5e50371)) (q (w 0x17a40dc45e58bce 0x179e30183a88373 0x18321d4c6070751 0x18fc2ed45e98c7e) (w 0x17be31f85ee8bb7 0x173a301c6410c29 0x19042f145cf8c82 0x179e32085e68bc7)))) (q (q (q (w 0x1742303c63d0c51 0x18f42f245d18c7a 0x181631e86048bcb 0xea2000c6370001) (w 0x189c30c43a98c6e 0x175631385d48c1b 0x175a304c6270c11 0x6c400a45d78bfe)) (q (w 0x6fe0df80148363 0x520dbc1b70029 0x6cc00a41a7834e 0x6d60da80148367) (w 0x520dec1bd0029 0x1b3400a45ff8d92 0x186636a80148c2b 0x52313c6d10029))) (q (q (w 0x1b6400a46298d16 0x5632380148c6f 0x732003c0070399 0x440e6400d801a) (w 0x73635d81cc8023 0x13e227bc39909ed 0x13f427b44f98732 0x13e627e84f889ef)) (q (w 0x6da31ec2050fc1 0x1ae40d341b78742 0x17fe3a285fe834f 0x18520e6c7470399) (w 0x1d4430c46158e92 0x189e3a686268c33 0x18da314c6950c51 0x194400a46378eaa))))))) (q (q (q (q (q (q (w 0x18fe0018808802b 0x13442448175083d 0x191e0a2889a8c83 0x6d215bc2f1056d) (w 0x1ee2328c00d000e 0xe3436e468b87be 0x14bc29887b88d2b 0x1406888588a5f)) (q (w 0x1ae61b385d88a63 0xe3a35dc3f1084d 0x1c35546c986da 0xdf2366c00d0022) (w 0x14ec2c186d184d2 0x1b6622888448dab 0xe323a2c5610b85 0xd842e347478606))) (q (q (w 0x1d360a284cc8e93 0x171c32385850999 0x1d562b685808c8f 0x12122c2c5850b8d) (w 0xac0d847e181e6 0x1f5615487d49013 0x18be2f1862f0a6d 0x1ec2355c05d0d55)) (q (w 0x1f4c243486b8b26 0x1d2626e87488fa7 0x226e2b285630f71 0xe441c6823b0549) (w 0x230e078817a9183 0x18462eb86110789 0x15f2462c4430925 0x16442dd48c78ada)))) (q (q (q (w 0x51432348c98606 0x35c298464789ba 0x232e19488708a63 0x1b32466c02d092d) (w 0x105c26546cd8dd6 0x4ea20bc44b0906 0x34422e48cf8422 0x15a2468c4950922)) (q (w 0x234e2e185c70466 0x10b430286330b26 0x12a425686df0dd2 0x18cc2b448d58de6) (w 0x235621888d491af 0x16bc2e18529105d 0x1bbc37988d50b26 0xa841c7482f8862))) (q (q (w 0x236627b858a91ab 0x15ea417c4d9105d 0x20bc37848db87ca 0x23761508582905f) (w 0xe3a46fc10d0929 0xdac00648e1833e 0x2396150839091c7 0x103c05a48e7833e)) (q (w 0x23ae074817691d3 0x234a476c3bd0929 0x1b9a31ac6090c6a 0xf4109482f905e) (w 0x149c1f2852091a7 0xf561ea849491df 0xde2478c0d305f5 0xdf2479c27d0632))))) (q (q (q (q (w 0x3f442248f586b6 0x23e61e0848291ef 0x23da47dc5ab0b8d 0x133424484cb0292) (w 0x1d163a2857a91ef 0x23f61d983cb11a1 0x86a47fc0e91189 0x16322f8c5e50be2)) (q (w 0xcac1c542b18562 0x147c01981ea9203 0xb3415c49038a42 0x1252482c30105fe) (w 0x16ea1e5c3cb0972 0xdec27983030932 0x24262a183ba920f 0x242e25c84b50775))) (q (q (w 0x229a486c11107a9 0xeea487c51f07c6 0xe42488c4c1097e 0x12642794913867a) (w 0x245e23b8850922b 0x24661d9854310a1 0x16fa48dc33d0719 0xd6c1bd491d867a)) (q (w 0x125428e82fe923f 0xbde18182f69243 0x160a491c5750b91 0x14a428a4925840e) (w 0x24a609f8176924f 0x153c2b688a30d99 0x22ac42885a10af6 0x20bc44186eb0a76)))) (q (q (q (w 0x127c24d88f68d9b 0x1ba422584170782 0x1aa637886e70d52 0x110c37789191129) (w 0x1b940a784cd0862 0x1b6c36686ed0d52 0x105437586e109b2 0x16fa354c6e7105e)) (q (w 0x4ea366c541065e 0x70c2d24883807a 0xfc426848a38a92 0x1b6622486d891ef) (w 0x19ac2c081991101 0x242c25e86490ad6 0x105c37786e50866 0x1b8426c888f0862))) (q (q (w 0x1aa424c882f0dd6 0x23e220bc6f10dce 0xd6c36a46498896 0x1d1626c87448d53) (w 0x222a417c3fb0845 0xfc43dd4881897a 0x1eee22588690906 0x223c3dd88810dc9)) (q (w 0x105c37186f10932 0x191e1b086468f77 0x13323ddc7bb0dcd 0x223c242816f82de) (w 0x222e37288818896 0x24ae335818909e5 0xf6a496c3cf0a3d 0x22c2497c42307c6)))))) (q (q (q (q (q (w 0xcf41c685bb06a6 0x6240c7866b0dba 0x21e2498c88f02fe 0x1ec3ec4933829e) (w 0x105c3718427126b 0x24e61f88932926f 0x1b6c49c84f1126d 0x16842dd49319262)) (q (w 0xa042f185f69277 0xf443d684948bef 0x1eee3dd89308f5b 0x184e3b5861307ed) (w 0x1b9a3f0c4a30fc1 0x1aac21447bb8f76 0x1aae1e787bd0f5a 0x1ef41fd87af1255))) (q (q (w 0x105c37186eb0dc2 0x8c1e246e18932 0x222a1e2c4850906 0x1b8637884990dc2) (w 0xf3c35580d10929 0x205c44046ab9172 0x1eec37086ab0dca 0x1b9c37884170dc6)) (q (w 0xc0c0bf8694882f 0x16c449b835306b6 0x1b6c2c989390b8e 0x105c376852b0de2) (w 0x1b9c3dd86f30dde 0x1a5645b8744882f 0x18d62e184090c69 0x1ba434a84ad0952)))) (q (q (q (w 0x1a562c985710dbe 0x1aae1d983c711a1 0x1b9c37886950de5 0x132a20bc7bb082e) (w 0x179c30746958886 0x9e413e85d88db7 0x1b8607f817a8dbf 0x167a371c32b0719)) (q (w 0x10a231cc6090c72 0x102c42646e980f6 0xb2423386388dd7 0x1bb61ff84268593) (w 0xb262e482c90b85 0x14ec3de840d0af5 0x1d161d888ac8ddf 0x130a3ddc18d0fb1))) (q (q (w 0x130a40bc3b1076e 0xb741c6488187d2 0x22b6121838e9117 0x133245bc2970b02) (w 0xfc4215492b829e 0x105c26c86e69263 0x1b9e0f488a8882f 0x149244bc3f1112d)) (q (w 0x11721e9c1e907a6 0x12d422e48a988d6 0x125406888b8926f 0xfa43df4939879e) (w 0xcfc2df493d8a3e 0x15dc1bf433f8a82 0x112c242493f8b6a 0x120e22584829283))))) (q (q (q (q (w 0x5ea4a1c36b02c5 0x10442bd494581d2 0x14ec28f49478776 0x252e19d85be9293) (w 0x16e44a6c4750b49 0x254616e85b8929f 0x182a207c40f00f1 0x3440d84953886e)) (q (w 0xf4424a4955805e 0x174c2f7821c92af 0x1c1c21886fa8bdf 0x14cc29a889a92b3) (w 0x51c0a585d692b7 0xc541b1837a92bb 0x258616285c692bf 0x174a4b1c36306f6))) (q (q (w 0xdea4b2c26b04da 0x6e24b3c3550626 0x1eaa4b4c26b04da 0x3435747ab87f6) (w 0x16224b5c7030022 0x1c4b5496d8b26 0x25be143826292d7 0x99a4b8c09d0855)) (q (w 0x186a41ec83d03de 0x154c2c04973809a 0x25ae381896a92eb 0x25de14d83390721) (w 0x25e61b583330719 0xe32364c2950d91 0xdac4b5497b86d6 0x8140f7497d86da)))) (q (q (q (w 0xccc19c896a92ff 0x260e0a181789303 0x26161e880990849 0x16da3e2c3d10f89) (w 0xabc2c54917922e 0x21444518854930f 0x16f62c885bc90a3 0x228e24889550929)) (q (w 0x12524aac2870b01 0x33c0da49899152 0x124c1f183d89317 0x8ac415498d892e) (w 0x26460f382fe931f 0x264e0d981b104cd 0x109c1e780631079 0xc2c1bf49958852))) (q (q (w 0x149c10281ea932f 0x11ac24a41eb8a3e 0x149a4ccc3d1109e 0xf3c0f5499b879e) (w 0x80415c82fa83d7 0x267648281ed0386 0x1e324cfc2d30b71 0x1b6c1e149a19026)) (q (w 0xabc17443938726 0x141c49687808db7 0x13f4415492d8a0a 0x123421449a38732) (w 0x269e2bd8784934b 0x23b2464c8c90b8d 0xb429348ed8932 0x164c2d849a98056)))))))) (q (q (q (q (q (q (q (w 0x26b629d85209357 0xaae155835d0695 0x201a4d7c3e5100d 0x150c2bd49b187c6) (w 0x26d621887289367 0x26de04780810ca5 0x9524dcc08f02f5 0x223435149bb83aa)) (q (w 0x26fe03a80bc937b 0x193a4e0c9b50e69 0x10c43c749c3831a 0x1c4c0a08696938b) (w 0x270e0c789c2938f 0x1ca24e4c35b0695 0xa3c39b49cb811e 0x1c30c49cd8cc2))) (q (q (w 0x1a4e7c789001a 0x1aca4e8c2890506 0x274e38d800d000e 0x1c0d981b104c1) (w 0x20224eac1cd001a 0x2026131826100b2 0x27524e9c01113a5 0x4435b49d58022)) (q (w 0x10d621a872893af 0x1cc4003800d13ad 0x1d262c9874893af 0x9821ebc8ef07ad) (w 0x116a100c2070402 0x88413349d988da 0x20e6219883893b7 0x2776351843f0c89)))) (q (q (q (w 0x1c7c4efc43f0c99 0x1d64218877a93c3 0x1a9c258866493c7 0x1dfc258867a93cb) (w 0x27a626d868e93cf 0xc024f5c4310cbd 0x139c20949ed83ca 0x1364271869a89cf)) (q (w 0x27c6219875893df 0x1df24f9c5930cc1 0x10fc32149f58b26 0xfd41f9844493ef) (w 0x27ee01e80ba93f3 0x194e41c89eb0ca5 0x99241cc33b0721 0x157a4f5c029005e))) (q (q (w 0xfa445749fd89f6 0x16fa4ffc5b90b76 0x169423a83b3115e 0x101c3454a0193fe) (w 0x170c11781f70586 0x4d2345c5790b8a 0x14ec2be4a03807e 0x281e2a28582940b)) (q (w 0x16fa504c28d0b05 0x141ec4925924a 0xbe2505c45d11a2 0x6644cb4a0d8656) (w 0x283e1218580932f 0x1a1a508c32b0b7d 0x19e2509c4a10946 0x35c15c4a158962))))) (q (q (q (q (w 0x28543b94a1785a6 0xb4c17c4a139426 0x1cfe3fc873e942b 0x1fe624883e51129) (w 0x275250cc4a30d09 0x98250dc5810486 0x33c15c4a1d80b6 0x265250fc2ff05f2)) (q (w 0x42c09d4995813a 0x28741324a218072 0x82c1028264943b 0x26be4d784289447) (w 0x289624c85bf1425 0x16da41dc83b0c85 0x142c1dc8507098a 0xf9c0214a27876a))) (q (q (w 0x125409d80331453 0xa5414d896a9457 0x28b6070813c92d7 0x364154859105c1) (w 0xd840ab834d0b8e 0x182c04285d682af 0x244419b8a2c945f 0x103e02b840e9463)) (q (w 0x2602457c507115d 0x6744bc49818652 0x25de0d0897692f3 0x1942375c39d0dd5) (w 0x8844b746518022 0x27b608889ec92df 0x268a1dac3b51231 0x243eb4919835e)))) (q (q (q (w 0x18e628186388faf 0x2652309c3950c25 0x204c4ff49958006 0x27fe0ca888c9347) (w 0x226a518c1cb1461 0x13fc4ad489b8a02 0x14be27f852e92b7 0x1aaa328c1cd0ca1)) (q (w 0xd641be4a338972 0x17442ef8090946b 0x274e38d89d2946f 0x2412466c0291199) (w 0x14744bf4a3983ca 0x10cc34b4a3b8066 0xc841c546978c8a 0x28fe1e08514947b))) (q (q (w 0x290603d81cf04c9 0x98a27cc62d09f1 0xb3c17d455d8aba 0xae400281ec9487) (w 0x291e1678a45943e 0x292628385090af9 0xbfa525c3d90929 0x79c4d14a4d8052)) (q (w 0x18e0318426949f 0x294600681cd0361 0x153202fc05f1011 0xc722a6c52111de) (w 0x10a218ec5e30bf6 0x7fc50f45e38136 0x16e416982fa8bf7 0x1e4429587989013)))))) (q (q (q (q (q (w 0x294e008899291df 0xa240e689d1001a 0x4430a4a558506 0xa2414189d1001a) (w 0x34008863693a3 0x149a52bc78d000e 0x164c3b843d787ae 0x296e110826094b3)) (q (w 0x108a52ec3ed0089 0x15562f585810aaa 0xbea2f5c29d1081 0x112c2c44841821a) (w 0x1e342c987888b13 0x18dc2c989ce94bf 0x297c003800d0022 0x3400881b694c3))) (q (q (w 0x1532531c505000e 0x440d84a6583ce 0x29a623785a494cf 0x1dfa535c5930f29) (w 0x1c2a536c6a709ba 0x11dc4284a6f8b26 0x24bc1cd842294e3 0x96e12d8426925f)) (q (w 0xbfa539c52b0b61 0x1b7c3054a758062 0x29e6246811494ef 0x99a526c02b1499) (w 0x43c17d4a7b83ca 0x29fe0f382f894fb 0x160a540c05b00c5 0x253c5084a83853a)))) (q (q (q (w 0x160a542c545129f 0x25342df4a878a7a 0xabc1754a898b72 0xc941978a629517) (w 0x340088668951b 0x2a3e33f80070cfe 0x2a4600880070365 0x4400680070d7d)) (q (w 0xad417c46bf8eba 0x2a4e0a0869a8ebb 0x15ea54ac1790fb2 0x2a4a2bdc5070a12) (w 0x29244ea4a93829e 0x3fc0778678952f 0x2a6e07484929533 0x19bc54ec4b109e5))) (q (q (w 0x2a7654e8684953f 0x6460c981910c85 0x5b40b3805500f1 0x64e0a1868e80f3) (w 0x2a8633780f10e29 0x2a6433680f10df9 0x75407786809533 0x2a9600680149547)) (q (w 0x3400880070c29 0x75436d46158f02 0x273e00889ce954f 0x18023ddc0810f75) (w 0x4c0aa4aa9880e 0x23c20f4aab801e 0x2abe139837c955b 0x6e2558c2ad05dd))))) (q (q (q (q (w 0x2ace28181f5058a 0x9524a5c5411295 0x11d42d14ab5811e 0x58c03a84e4956f) (w 0x15ac4884ab982ce 0x74412a4abb9176 0x16c428786da957b 0x142c28385b68a1f)) (q (w 0x2d410482a28a17 0xc341bf4abf8172 0x2b0e147838e9583 0x5e2562c295071d) (w 0x2b260a78ac78102 0x171a565c4df0c11 0xd8c35c4acd89da 0x2b3e025821c8d73))) (q (q (w 0x182a568c5750b89 0x952569c4e109be 0x2b2a128c251159e 0x42417f4acb89c2) (w 0x12b41f085ae959f 0xc3c18385d895ab 0x2b66033816295af 0x261e3b88a59130d)) (q (w 0x98a40cc0991031 0x1b7c4a94adb844a 0x27c0f2826492a7 0xdec47d84f295bb) (w 0x2b7e0a585ca91f7 0x247a570c53b0b71 0x179446b4ae3831e 0x2b960a0869891af)))) (q (q (q (w 0x1d9a573c18f06f5 0x167a499c3f11266 0x53c1a64ae98c76 0x1dc41578aeb8ece) (w 0x1c54395835b0dfa 0x2bbe1b686c295db 0x2bc6148828f1049 0xe441b683390d85)) (q (w 0x2bce0ce8979071e 0xdc257ac07b04c9 0xa0c3614af785ba 0x2be657989790512) (w 0xbbc03d81cf04bd 0x85433c8a990fd2 0x50434c834b15f2 0x1bf43b882af069a))) (q (q (w 0x2bf618182ea95f7 0x2bea577c36b15dd 0xe2a57dc71515e2 0x2be454c8af115fa) (w 0x2bec1a983610d32 0x1c5437e8771055e 0x284c2794af195da 0x2bf607d85ca95f7)) (q (w 0x2bfe1b081410699 0x1ff2470c28f11c1 0x160a580c2cf059a 0xac4bf4b0387da) (w 0x2c1e26d874c960b 0x23d2584c5430b05 0x10441dd4b0b84e6 0x162a40ac581102a))))))) (q (q (q (q (q (q (w 0x18b40dc84f70b32 0x74406185d70baa 0xabc36d8a8b03a6 0x2bce1348af2961b) (w 0x2c3e18781d105d1 0x2c460a382ad06a1 0x2c4e12b817505dd 0x2c4c0e981d11231)) (q (w 0xd441a5814b06be 0x2462588c2ab1622 0xbbc18780f501f6 0x143e15781d50a1e) (w 0x2b5c2ec81d10db5 0xd7428784f70c5a 0x864360876915d6 0x261c1578b11042e))) (q (q (w 0x1bf43b9877114b2 0x143e38a8af10dca 0x23c3ab8933084d 0x51c56f475780f6) (w 0x174c1348abc9267 0x5fc19e85cb0712 0x5e433c80f501f6 0x1da439e87e902fa)) (q (w 0x24cc2e949878d82 0xd7c0e981d1157b 0xd441a582ab1626 0x1a6457982548557) (w 0x236256fc83f0282 0x25742ea862d1566 0x2b7c0ea81d3161a 0x51c3ab87e90cf2)))) (q (q (q (w 0xaac10b8219107e 0x1cf43b486c1055e 0x1b6c0cf87468cf3 0x261c040824f0caa) (w 0xd841ae83470d32 0x86410b867906a6 0x143c3b882af0556 0x1bf436087690e7a)) (q (w 0x2bb438a8af10dca 0x19e607a8afc8a1f 0x8640e981d110b9 0xa5c3aa46e5842e) (w 0x1d5e26c85c68dfb 0x6e427b85970b15 0x2142ea45978c56 0x11cc40a462b8116))) (q (q (w 0x23665718714902b 0x2b4a4c3c4d91069 0x171411885d915aa 0x63c1ad883511ea) (w 0x1c5436087690e7a 0xc5452c87710ee6 0x23663b988d90632 0x12ce2f386250965)) (q (w 0x16042c1856f1211 0x18961ad86d08bcf 0xdea368c8b1120d 0x1cc05c48b18606) (w 0x28744f5898a920f 0x24260f3899105f2 0xd6c36884d90ecd 0x1b4639588d90e2a))))) (q (q (q (q (w 0x23664d182d31401 0x1b46395818f0da1 0x22923eac7d502ed 0x2b9438a48a5841e) (w 0x14fc26085be93d7 0xb5417c44c18662 0x23c3ec4ad5859e 0x2b8e0ee8a1e95bf)) (q (w 0x1b0a572c18f0e55 0xc841938aef158a 0x2bba575c50f0da2 0x2bac1c683910536) (w 0xa4444f4aeb8da2 0x1a92576c32b0a76 0x13643bf4af18b26 0x184e028861295e7))) (q (q (w 0x25a430484090b91 0x27c1324409860a 0x2c36132841695fb 0x9a403d81cf049a) (w 0x9ee13d837e849b 0x21ba503c29f140d 0xc142e94b118526 0x2c56040817a9627)) (q (w 0x10a58bc09f04cd 0x10cc33043ed87da 0x15042924b198ec6 0x13cc26c89f08a83) (w 0x11cc1f484c493e3 0x98a262c5bb0b72 0x7741324b1b850a 0x34548428b8516)))) (q (q (q (w 0x11f42664a91839a 0x100e201861a88fb 0x1184200808b145d 0x1334267898308a2) (w 0x50c26d84f307be 0x2c761de8482945f 0x11f6279847d02ed 0x13242424b1f8286)) (q (w 0x273a264c4f302ee 0x6c417c49cf8f12 0x2c8e26c86569643 0x11f2592c41910f1) (w 0x271c0bb4b27829e 0x2c7c34749c79372 0x2ca60f18a1e963f 0x23d41a7824b0fb1))) (q (q (w 0x94a125c14f06b6 0x13fc2d74347868e 0xaa44204b2b8a06 0x14ec2df4b2d8606) (w 0xe841cd851e965f 0x147e14c89068743 0x241e26b8401099d 0x1a62598c0730169)) (q (w 0x1da43608767145e 0x2ca360c7710e7a 0x1054329473d807a 0x2cd609680bc9667) (w 0x2a9600380111549 0x55259bc4e30d49 0x1bd259cc003000a 0x1d40b24b3b829e)))))) (q (q (q (q (q (w 0x2cfe13480bc967b 0x2c825a0c0e10265 0x13645934b21836a 0x184e20086129687) (w 0x40a441c32d1105 0x38409b41038bc2 0x2d162178ad28bc3 0x1c7a543c29f150d)) (q (w 0x1b642664b478862 0x75451f46d9899e 0x2d261e08516947f 0x2d2e37d830d0ec9) (w 0x2d3635384a10d31 0x3400380110c51 0x2d1e5a387128c53 0x12fe25f80e3026d))) (q (q (w 0x189a0cac1951469 0x28d600680070022 0xabc5a7c44b0b1d 0x1b143a087b896a3) (w 0x1fdc18f47b98eea 0x111e22386008fef 0x2c725a9c1830d21 0x2aec2df4b558932)) (q (w 0x15f255dc3310a76 0x5bc4a04b578486 0x8d4548416f8896 0x2d660c1868e846b) (w 0x2a525adc14102f1 0x1d6434d808f0306 0x29cc3914b5d8e2e 0x19125afc71d0e3e)))) (q (q (q (w 0xe3a5b0c183031a 0x223434b4b638342 0x2d764c18b5c8d2f 0xa925b2c18d0c99) (w 0x23925b3c1c3038e 0x23c38948e58342 0x2a545ae868e96d3 0x2c7e5938b1e96bb)) (q (w 0x27a426d8ac90c89 0x6044c14ac9963e 0x62433841818102 0x3c42644983831e) (w 0x1c36344c98946 0x199258fc011001a 0x28d25b5c1890306 0x12c43b24a358f0a))) (q (q (w 0x1e942188b6d8cee 0x1dfc0a7872296df 0x2c7e3bb8b1e96e3 0x190a5b9c4b10e45) (w 0x2db421986630962 0x65c3224b6d89e6 0x13ca0c8c1910cca 0x2dcc337419793de)) (q (w 0x2dd64db817a96e7 0x2db25bbc4e30d45 0xa8451a4b7989b2 0x2b1c32a4b7b852a) (w 0x245648a88be96fb 0x2dfe14d819f1071 0xbfa5c0c19f0721 0x2dbc2794b8391b2))))) (q (q (q (q (w 0x2bee4f78afa96df 0x2e160c681890c85 0x273a5c3c3270fdd 0x2b5450f4b8990ce) (w 0x5a423c80e49717 0x268432840e582c6 0x2e361b589ce88f3 0x3c43e9c7d302f5)) (q (w 0x2e460cf8860971f 0x2e4e2e185730b5d 0x2e561b6836b163d 0x2e5e38987a70eb1) (w 0x1d624e2c9c50ebd 0x128c0c4888f1372 0x128c0c487d301e2 0x26e45cb47d381e2))) (q (q (w 0x1a625cdc1891733 0xa5c57f838b06da 0x26325cec6c30e2a 0x2e7e17f84970066) (w 0x68a575c19f15d5 0xdc41c6838b0536 0x15225d0c1c10386 0xcac45f85b90972)) (q (w 0xe2c11e816a9747 0x9041c5416b86da 0x2dba120c295016e 0x279c4f84ba593de) (w 0x27c65b68b791646 0xe2a5bcc4d91255 0x2e925abc29716ae 0x2e045d04ba7833e)))) (q (q (q (w 0x283c4804b818536 0xf3c43d4a0f852e 0xe341b58a509743 0x5ea528cb91033e) (w 0x2542144ba98dd2 0x1b260cf86c89757 0x2eb63b38a13111d 0x65a5d7c1890232)) (q (w 0xfac24a4bb18d92 0x5ea106c045041a 0x53c3264bb380f6 0x5ec0bb80810cae) (w 0x2ede03380b8976b 0x2ee60878111036d 0x2eee38a87a70ecd 0x24041348ab5172d))) (q (q (w 0x14ec570894f05ba 0xdac51e4ab58656 0x230415281a3177b 0x6244e342a5838e) (w 0x271c5288652938f 0xcac4098189156a 0xe743de4a51839e 0x1ef25dfc1b1156b)) (q (w 0x29445dfcbbf07fe 0x1f4c0c48bbb14fa 0xcac123889f141a 0x29460748a0d005e) (w 0x67c32a87bb0ecd 0x2f0638a8aff0d32 0xa94035819f09cd 0x6fc48585570a9e))))))))) (q (q (q (q (q (q (q (q (w 0x204c405852715c2 0x2dd2035c8bf0656 0x1ac5d182a10142 0x91c5e08111091a) (w 0x240437188bf01d2 0xbd415c82cf05a6 0x46452882a9019e 0x2e6a035c7d30312)) (q (w 0x91c17c889f177e 0x3a45dd8111021e 0x1ef2050c1890fa6 0x2e2452b44e78aae) (w 0x29460c48bb48aaf 0x279a5bacbb10aad 0x2dd45c4cb730f4e 0x284181832114a2))) (q (q (w 0x1ac07481890232 0x2861b688e280d7 0x3a40c482a11769 0xe741ff81b491c7) (w 0x2bc0cf89c7084e 0x2eec08888e3054a 0x1f4c0c48119048e 0x2b541c68a3d01d2)) (q (w 0xbc406782b905ea 0x14ec4a7406b80d6 0x2be19582cf148e 0x2f0443d8937173d) (w 0x22fc570899d0066 0xa8432882d3056a 0x2bc48086e3052e 0xaa417f8813048e)))) (q (q (q (w 0x1692178c32b05f6 0x5ac24b84c508ee 0x147406980c901ae 0x68c4a784790572) (w 0x23642d388c1054a 0xcac17f82fb1026 0x12d422e84968193 0x1b8c45f851d1782)) (q (w 0xb3c16982b51012 0xcac17d82a905fe 0x1c5457f869882d7 0x14745c880d7092e) (w 0x5ac4a784790572 0x91c17888d90192 0xaa417f88130b4e 0x253a064c32b05f6))) (q (q (w 0x27c20b5c32b1012 0x2622152c1890232 0xe345e08877079e 0xbec15482cf056a) (w 0x2e7406b887685e3 0xbec15482f10572 0x7b4019887a85e3 0x32412382a505e2)) (q (w 0x1ac17f81190fa6 0x35c31e8496854b 0x194415c8b9d16ae 0xa841c58a49059e) (w 0x4643e980c9054a 0x1ac17d82a905fe 0xee437e8650854b 0x125c24983e3098e))))) (q (q (q (q (w 0x2ebc482830101ae 0x1ac06482a50642 0x1172178c7d30232 0x7b4002884b1332) (w 0x11de12389f11742 0x146c059805d0abd 0x15b4122857d0706 0x292400680690446)) (q (w 0x1d5400842238542 0x7a410682230362 0xa8452487fb0642 0x16042b68006841b) (w 0xa84524820d03da 0x91c5d782f108ee 0x6243e9806b0192 0x83615283210232))) (q (q (w 0x1dcc50988670ee1 0x295c25885568447 0xbc63648ba4854b 0x20438f87d90ef5) (w 0x11de2798b23087e 0x124c24c81970d92 0x35c18182a50446 0x241417f8301056a)) (q (w 0x6243e9806b0192 0xe32111c20d0232 0x12d61908a43174e 0x131c1dc82410ca1) (w 0x125c249886d0fca 0xae400580d7014a 0xbc4152424185f6 0x27c425a82410606)))) (q (q (q (w 0x3241068bad048e 0x4640c487d300d6 0x1254273893c8483 0x2eb412083cf125a) (w 0x1ac064850d03d2 0x83408c81890fa6 0x29643d842418446 0x1dcc509876f0eda)) (q (w 0xbc64338794854b 0xcc15289891095 0x88c12081ed000a 0x1f4c03580c9048e) (w 0x2bc2035c20d0232 0x1a82064c5b309c6 0x29b2106caf10f62 0x1efa064c4f30192))) (q (q (w 0xf3c496893d11fa 0xcc4ce42238a1a 0x2ca2120c531120a 0x81454142a58386) (w 0xee60e18327143e 0x2e0423b44b580d6 0xc9c25a81890232 0x14c424944b580d6)) (q (w 0x2040bd80e9133a 0x8145128a110cc6 0x70c1238a1f03c2 0x2e0424c8327054a) (w 0x1ac25a84b1064e 0x1e5a035c1890232 0x2e0c44f420585e2 0x1ec225ac32b1026)))))) (q (q (q (q (q (w 0x198c3db865f13e6 0xc9c0e18a84898f 0x146e1e7849489cf 0x340e6800714cd) (w 0x155e4f487168a63 0x28d22bec19f02cd 0x283237ec97906da 0x194400380110362)) (q (w 0x25e41b6800d039a 0x6345b086430363 0x2daa3b6c17f0dc6 0x19ea3dbca8f06d6) (w 0x223c5ca47bf8f76 0x190c5c087b68fa7 0x5fc1c683910476 0x196c4bc8aa48f6f))) (q (q (w 0xe223f2c18d16c2 0x196a3fdc19d0142 0xdc41c4465b887e 0x190c3df866e9097) (w 0x1b8c15081270f7f 0x253c0b582dd1202 0x5ae29d8ae11422 0x13643dd87b709e5)) (q (w 0x1ac436c66f0cf6 0x23f64f58b7c91c7 0x91c460819d032d 0x1b8c0d88196925b) (w 0x238c409892d0342 0x5ae152806b02d6 0x210407489410d31 0x18a434d82cf05f6)))) (q (q (q (w 0xe440d8823b0d4a 0x5ac0bf81830dc6 0x5ae152881311c6 0x2d723e9c7d310e1) (w 0x50c38b48e3936e 0x1f4c0cb492d8d1e 0x1ac43682a5126f 0x1f941b6838c927b)) (q (w 0x239449e817f16c2 0x21b6152806b10da 0x164c49ec4d91725 0x1a1c34186850cf6) (w 0x24de0358937129f 0x2e54530893d14ad 0x1a9249ec9790dfa 0x24f44f786a7106a))) (q (q (w 0xe341c883530476 0x253c49b817f0306 0xa94035816b10da 0x21b653684f282d7) (w 0x21c249bc97b151d 0xc7249ec8130362 0x414432494f83fa 0x25ee29d8a1090cb)) (q (w 0x26de2508ac90efd 0x19543b387bb0e29 0x239c51789e48ecf 0x19ec3dd87b70c86) (w 0x199c339866f0d0a 0x43451547b78cfa 0xdb452b84a115de 0x6744bc8871143e))))) (q (q (q (q (w 0x2e8417f47bb8932 0x26dc360810d11c6 0xa943dd8b61048e 0x239424c897b11c7) (w 0x1a9c0c0877e936f 0x26dc3db41818cc6 0x5ac24c897b00d6 0x67c4458a8e8f6f)) (q (w 0xa942dd883b1722 0x1ef41ff86689077 0x13c45b7488b9272 0x284c48684eb1116) (w 0x1edc0b584991076 0x1f5457f483b80d6 0x1f565b586650282 0x20ee035866f1076))) (q (q (w 0x295a445c93d0f75 0xd4c5ca89cf130e 0x2e440ce838d12f2 0xa96152893d1116) (w 0x222e5b382dd1201 0x287c28e887b0ca5 0x16ec50882471116 0x14760b587b70932)) (q (w 0x244c371823b15ed 0x12642dd851d0342 0x14760b5883b054a 0x14740b588e31075) (w 0x1d9437686368f6f 0x1b0636089b90942 0x2b436081831699 0x21040f4813d01d2)))) (q (q (q (w 0xb3c56a82db05f6 0xe4411d837110ca 0x6841528499071a 0x5ac41d851d0f6e) (w 0xa9603587be82d7 0xa5c23c82d31229 0x1db44f780af1202 0x169c273893d113e)) (q (w 0x280450f40af9026 0x49c45f44e79026 0x70c44584b51182 0x91c15280af09ce) (w 0x1b8a057c16b00d6 0x2e440cf8a8f06d6 0x227c1548aff0cca 0x227a25ac66f1702))) (q (q (w 0xa540d88371059e 0x68448986e30536 0x91c40980af096a 0x1f4a057c16b00d6) (w 0xdb414e87e50f76 0x6c60ce88710722 0xbfc01980d71339 0x43442084950926)) (q (w 0x12642508767096b 0x2d844f7818109e6 0x2bc15282470362 0x12843e5418182d6) (w 0x147601981ec8363 0x25e446085fb0721 0x2d8423b45fb833a 0x91c0c082a50bf6))))))) (q (q (q (q (q (q (w 0x2d840d888fc88ef 0x11dc24c84b50bf6 0x2bc15282470302 0x2e0449b40af82d6) (w 0x19bc3ea819f1722 0x212a0c0c0af00d6 0x6c60e181c10536 0x221c23bca45113d)) (q (w 0x11da25ac1a112f2 0x12d40d8889f1052 0x5ac12381810342 0x63458a40af815e) (w 0x2a3c36482a482d7 0x1ac19483270642 0x20d43424181815e 0x199427181b186c2))) (q (q (w 0xcac33786870302 0x1ae03580af0652 0x2be43a87a70d35 0x2dda0c0c69f0c51) (w 0xa9627984c7087e 0x169c15284a11049 0x12d60e08830854b 0x17ee1ce83ff1641)) (q (w 0x1a5c5b684e313c9 0x128c3b741918322 0x128c38a46298d06 0x128c34c46978cde) (w 0x12c44fb469b8cca 0x1e64323877e8d3f 0x200a323c7230d4e 0x84452e46c186da)))) (q (q (q (w 0x1d9e0d48ab28ecb 0x1b423b6c29b16f5 0x1e044e847b795d6 0xeb61d687448f03) (w 0x2bb23a2c3251011 0x140446b47bb8a8a 0x1b960d686e48f7f 0x179a3e9c1ad10b9)) (q (w 0x204c50045e78392 0x200e40988d88fab 0x179a404ca491029 0x10fc00a45e78532) (w 0x131e21f84c6902b 0x2096466802d1311 0x1d32414c2391521 0x1dfc53687230896))) (q (q (w 0x295c42986c28e9b 0x1a9a361ca8f14c2 0xc9c361474d8e9a 0xdb452b48318606) (w 0xdac52b483b86d6 0x214e1b583889097 0xb3c16e87bb0b71 0x2b8c20b47bb8656)) (q (w 0x2176193806b0386 0x131c3b78b8f0d05 0x1dbe0bf8a130ca6 0x21c4152487b851e) (w 0xe2c147817f10f6 0xa3c3e5806b082e 0x21ee03584170716 0x284c18184c705e1))))) (q (q (q (q (w 0xbc40cf80c885e3 0xca4509830302fe 0x29b40cf84c68193 0x284c064879709e6) (w 0x3260bf887b0652 0x5ea178c4a10e29 0x2644074871582fe 0x2014130807b070e)) (q (w 0x3240f3854d0ab2 0x32642e806b082e 0x21ee2da886711dd 0xa920d8c1b10cc9) (w 0x223410646658342 0x19940bf8a13137a 0x67c3b7420d82fe 0x1e62106c20d033a))) (q (q (w 0x83441d87730e9a 0x19960f38b8a841b 0x21740358417041a 0x2422064c0c90706) (w 0x105a106c1e71016 0x1a1a3a6c3290ffa 0x1ec40e87731186 0x29244ea823904c6)) (q (w 0xa4418183210b02 0x17ac0bf84170ffa 0x1ac064874d1426 0x223457885c48bd7) (w 0x1604436817f0ac2 0x284c1c2835302fe 0x28a343c0c90bd6 0x98450e8a4d0aaa)))) (q (q (q (w 0xdb44ea81dd1022 0x2924343819f06d6 0x1ac20b8665070a 0xe0e06485eb0706) (w 0x17222aacb030085 0x6742c0856113de 0x17ac1a983850706 0x137457840c98192)) (q (w 0x17144fa85c90b8a 0xc0c19086c28707 0xe322f5c2830512 0x141453183810642) (w 0xe06141828914ca 0xe045b082a50f95 0x2dac57d42a5851e 0xa9615283910652))) (q (q (w 0x295c53087b10f01 0x17ac1c6836b146a 0xa0c14482a51426 0x12843d845eb8702) (w 0x295c53087810ccb 0x232c57c89790dfa 0xa2414183810bd6 0xca441845eb854a)) (q (w 0x216c1c7839106da 0x1ac20b82a50bd6 0x27437642a58192 0x81643d82048bd7) (w 0x105c148885b152d 0xa9445b8687970e 0x212a064c06b0192 0xe441c682890506)))))) (q (q (q (q (q (w 0xa0c1b58a34854b 0x1b0e1c8838d0512 0x105a37ec36d0fe1 0x251417d474d80d6) (w 0xe6c1d788b28edf 0x16c429586148f03 0x11da3e5ca3514c2 0x1f2223bca1f03fe)) (q (w 0xa3c4ef47c9833e 0xe2c1a988348fe3 0x1ac27184170fe2 0x96c4fe47f18e42) (w 0x1c7c3f8868e84b7 0x27cc3ab86568fe3 0x20764ee843f06c2 0x207425881a10361))) (q (q (w 0x1fc40bf89ef09e6 0x157c2fd81908363 0xa3c12c83830ac2 0x210453e889f13da) (w 0x8ec0ff8371059e 0xe341c883531716 0x1dea0c8c4fb0192 0xd84351883509ba)) (q (w 0x6c43ca81ff8d46 0x2d7a0c8c7f10322 0x64418187210b26 0x1a843a487788363) (w 0x12541de880d0f22 0x88413081cf05e6 0x12643e5806b082e 0xc0c06481b110f6)))) (q (q (q (w 0x6441c383270642 0x1e540ff871e8363 0x20343af41b18362 0xfc41de8421083e) (w 0x73c179855f092a 0x98c130824300f6 0x105c1418221071e 0x81424c84fb00d6)) (q (w 0xc8406481b10f96 0x1e940c88303064e 0x6441948303040a 0x6c60e18ae28323) (w 0x1a2a0ffc69f098d 0x6740ff42599136 0x196c52a41ff833e 0xdac23b828f04ba))) (q (q (w 0x7fc1c683911716 0x1bf454742f38322 0x1ac20b887b0962 0xc84181819103fe) (w 0x7fe17983270652 0x6743d2888f0ef5 0xdac23b42f382fe 0xe341c886c30707)) (q (w 0x1e942d942f385e6 0x29ac17983290606 0x191c0c8c19103fe 0xe341c1839083ff) (w 0x1bf43a642a5854a 0xa94190832714ae 0x6443cb81ff0f92 0x7fe0a788bc8323))))) (q (q (q (q (w 0xa9619382891211 0x2ee4179c09d0ca5 0xe041c3828f1322 0x29942ac880504c2) (w 0x3240f3880b054a 0x2312064c74d0322 0xc9c25a41918932 0x1ec3b742a58386)) (q (w 0x27541318b010642 0xa942c087550aa6 0x3243a682911492 0xc9c0d842a582fe) (w 0x15b45de89d48643 0xc842c08a49054a 0xa96064874d0522 0x160415288ad0d0d))) (q (q (w 0x3243a68291048e 0x1c603884128193 0xa961a982150695 0xe42178c2f10e45) (w 0xa6c1c443278512 0xeac1cf87808653 0x1c7443587208703 0x24c56d43838e3e)) (q (w 0x1a1429589aa8757 0x81425887a30f4a 0x80e10181ec8843 0x1ccc39a886b0e6d) (w 0x1a04435868488ef 0x108423b831b0d06 0x10861ad89868637 0x279c25ac6850ce2)))) (q (q (q (w 0x32418d84b116e6 0x131e086873e8637 0x16342d881cf05ed 0x1cdc295880d0b26) (w 0x164c56842f78e66 0x13763c8835b11ea 0x6e436f835706f9 0x1ec423486090c16)) (q (w 0x137429587a10a26 0xc5421b843b1656 0x63c10284f30632 0x137606484770706) (w 0x14bc118818f06f9 0x138426f85af0b8a 0x1b3c1028835062a 0x1e54535878f0e96))) (q (q (w 0x1374064847706b6 0xd6c39042058706 0x16ac2c9838386f6 0x2d7c596858c88ef) (w 0x13843dc44dd8e42 0xd6c13c87570b8e 0x11dc26e88f511e6 0x110c25684a912be)) (q (w 0x1b4408684990926 0x241223bc0c90942 0x2b3226ec30101ae 0x1e4423b835b0b26) (w 0x110c17b880d0e3a 0x13740e78495077a 0x1b4408684990926 0x81418d80c90942)))))))) (q (q (q (q (q (q (q (w 0xd6c3ab877a840b 0x81439a871f14d6 0x25437642058192 0xc6e0498bb685ef) (w 0x11de06d819b0265 0x126425084930da1 0x222410180b689f7 0x144e2ed876a8407)) (q (w 0x154e074810d1711 0x144e21d85130121 0x58a263c4c70cd1 0x23dc21345c78336) (w 0x6fc08c83448bb7 0xe042638b210376 0x63c5a9434588f6 0xb440bf8ad90703))) (q (q (w 0x1ca2167c2b9059e 0x63c39944c7831e 0x191e0c786b68bf7 0x1bca220c07d0881) (w 0x1c8c06487391616 0x29da343c2050f2e 0xd3421d8461057e 0x2c1c1bd84f3120e)) (q (w 0xd6426d8195028a 0xd6c26c8922828b 0x314268419591ea 0x1942e883f1057f) (w 0x198c04880670bbe 0xaa41a88215087e 0x1f64074801b05f6 0x105404e87a9029e)))) (q (q (q (w 0x1a9c0238687048e 0x1d4c3c5877f028a 0x1e5c1bf83030dae 0x32410287390e46) (w 0x19610287970f3a 0x87c2f282bd14ad 0x24414582630bbe 0x91c3c586d7082a)) (q (w 0x1e743318093008e 0x9f43d487d90036 0x194134827f04f2 0x1a1c06487390efe) (w 0x19610287970e46 0x144a0a2c6bb10e5 0x112c3cc4279887e 0x1ec21383f109a2))) (q (q (w 0x1dfc3b9814f0fb2 0x1e5c3ce82050e46 0x6442664359840a 0x14b4288419189e6) (w 0xd5c1aa85870bb2 0x13441a7835108aa 0xe4c026804b0c3e 0x10ec13c860b0ed6)) (q (w 0x1f6400d819109aa 0x1d4c36b87a7120e 0x2fc06487390f16 0x9e60a7810f08f6) (w 0x1e5c12384150efe 0x19431b83590f3a 0x1e5c3c986870e46 0x3a40c84065840a))))) (q (q (q (q (w 0x21f43ce419182ee 0xd6610280650f2e 0xaca23ec47d0ee5 0xd3c1a8844b06aa) (w 0x175c026804b09a2 0x1354304860b0bf2 0x1ea423e87d901fa 0x1b5c3b989070876)) (q (w 0x2fc09f878b0ea6 0x2162159c77f0e46 0x18dc066847d81a6 0x136e032820506b2) (w 0x105426d824704f1 0xb8c3bf82b3131a 0x32439c87930f2e 0xd6431b80d5019a))) (q (q (w 0x63c102872300ca 0x19606482050e72 0x11741d9846b1495 0x6b40d7858e840b) (w 0xace26c863484f3 0xd6636884a1111d 0x1e9c386446b8192 0x23ac0a7866e89b7)) (q (w 0x3a408684db1036 0x2c03280c9133a 0x136c2a9899c89b7 0x263226dc00b08d6) (w 0xc6413d4205840a 0x144e0d2816684f7 0x223c5b984b10969 0xd642f58205021a)))) (q (q (q (w 0xd6600580c909b6 0x154c24a824109f5 0x223c24c84a10da2 0xa1c46342418192) (w 0x12d65b9832313a6 0x13fc2d483990565 0x12b425485150a2e 0xacc48f87328567)) (q (w 0x12541de85710192 0x194181810f0932 0x73c0ee863d096a 0x125406b84dd14fa) (w 0x43c447849909f6 0xd64064846b068a 0x14ba120c0650482 0x257c2d785c50462))) (q (q (w 0x137c2c9835b11ea 0x1ee2159c4f3080e 0x12a425684e10632 0x20d41bd85c50462) (w 0xd6c47a82b312be 0x1cb436287410b26 0x1c5c3be87790192 0xf9c09c42418482)) (q (w 0x1041f742b387c6 0x21f410240418a8e 0x1e60d28078868b 0x5ba159c2b3100d) (w 0x63c39b872d09b2 0x9040b7cae50942 0x63c4eb43598192 0xc8c16782fc8733)))))) (q (q (q (q (q (w 0x2d4101803d0732 0x81403380950a3e 0xe044e1817f0c8e 0x1cb2101c983021a) (w 0x63c1a98737130e 0xe044e1817f1572 0x80c06d880f059f 0x3244c1838106b2)) (q (w 0x191a101c24100ca 0x11f44c1810d068a 0x80c4c1816f021a 0xc6a0b7c2410192) (w 0x270c149838102fe 0x14bc2d742038192 0xd7c221840509f6 0x21e426685c306ba))) (q (q (w 0x117c26c8593106a 0x1cdc35a8725059e 0x324396870d029e 0x260c32380db020a) (w 0x5bc2fd82030702 0x63c06480650482 0x17c32342038482 0x21e4200852e80bf)) (q (w 0x16cc2da859d0b36 0x1ad439689d7044e 0xc0c191818f0e4a 0x13ec18082fb03ba) (w 0x17c06980cd01aa 0x270c2fd82931556 0x324101813f1306 0x17e032816f0482)))) (q (q (q (w 0x111a0b7c18f0e61 0x112c47b4203889e 0x11744274241884e 0x2092167c0051332) (w 0xe6c24842fd800a 0x98c3cd431b873e 0xf941ec434584d2 0x228c0db899a86b3)) (q (w 0x21520dbc3cf1272 0x1eb4089439994e2 0xf8e29d890e873f 0x100610c82170fa5) (w 0x101601680290929 0x1e9c0bd80830cad 0x1c0c077867e888f 0x111e2238b96889f))) (q (q (w 0x1cb2235c6250b01 0x134c279447d831e 0xa6c05e44b58932 0xecc27244db807a) (w 0x75412b44e58762 0x145e2a28b1e89f7 0x210215bc0cf056d 0x142c42a452d8662)) (q (w 0xc9e19c83268a8f 0x4d22a9c29304c9 0x2e122c3c0db020e 0x124a2cdc17f1586) (w 0x63c38645a98d2a 0x77e0ef85408bcb 0x150623684731129 0x18ca2fcc12302c5))))) (q (q (q (q (w 0x150450546078c0e 0x43c0d9461f912a 0x2642180c30113da 0xa453d46259162) (w 0x18de19a893a8c67 0xf8e4a4839b07c5 0x10a4019c03314e9 0x7ba345ca4d0d0f)) (q (w 0xcd44ea46958056 0x2c1413143358676 0x1e9c0c9433b84c2 0xa417e419382ee) (w 0x1a7e033816485fb 0x1a8625584af0c15 0x105a1a0c2d90681 0xdec18182691212))) (q (q (w 0x16ea35dc37d155e 0x29f2361c325142a 0x43c39d46ed856a 0x1c9608889568de7) (w 0x6c2038c56f00e1 0x2854570473b840e 0x2c08a473f864a 0x31c30041158006)) (q (w 0x7d44c740c788c6 0x94c061804f0042 0xb0c0bd817904aa 0x180612181688187) (w 0x78c29e832d11a5 0x22ec11f886e83c7 0x14f62b68a04847f 0x30e1bf80c306f9)))) (q (q (q (w 0x3ac08e80c102ed 0xf9445782fe8183 0x12f419884950b7e 0x11541d3861a87cb) (w 0xbbc15680010c42 0x1d8c423879103aa 0x5f4267808f0116 0x1c240a984cd08f6)) (q (w 0x1cdc369874f00d6 0xe420a9c13f01d2 0x1cdc4e680b30252 0xa6c4e742ad8cc2) (w 0x48c07080b31722 0x134c0b643a78242 0xa6c4e7815306d6 0x1cdc34283a7052a))) (q (q (w 0xf409487fa82a7 0xab437881530166 0x16403087210efa 0x1e24001804700ce) (w 0x11e33086850e6e 0x2ce19c8333139d 0x1a94066804702a9 0xdac4fd89ce808f)) (q (w 0x54e03980b30712 0x168c17080cf0575 0x28b4035857d08e6 0x273c070836b1462) (w 0xa3c14d80b10de2 0x1cc03a80b302a6 0x1cf20a9c6a50ea2 0xdb41b589cf0536))))))) (q (q (q (q (q (q (w 0x1a940a983a702c6 0xab6059839082a7 0xa6c4e780e11285 0x2e421d3c2ad0156) (w 0xe9c039836d0bf2 0x1984352804702a6 0x6240c681830d0a 0x11e0c7873702fe)) (q (w 0xdb45c88b3502c5 0x273a0a9c29500e6 0xe9e0a980e109b6 0x4cc0b1803d1719) (w 0xe9e0a980b3074e 0x574194c329139d 0x273a26dc0b301c2 0x4cc01e80b110a6))) (q (q (w 0x54c05983a709b6 0x6340c186610d4a 0x11c0c7873702fe 0xf44bc89ce82a7) (w 0xca21d3c0b30266 0x2cc1d3815901c2 0x60c33086a50d92 0x63c39b817f031a)) (q (w 0x1a12023c153008e 0x322023c0470312 0x4bc05e40b39422 0xca603a815382ca) (w 0x1121d3c215069d 0x223c3be404587d6 0x15f64a0872c89b7 0x2c5c2d1c09d0369)))) (q (q (q (w 0x1cf608886b68bf3 0x13323a4c05f0e71 0x112c26847538896 0x340038a528eab) (w 0xeb23b7c96f0ebf 0xeb64d983bb1176 0x1bda3b9c53b0741 0xd3a3c0c67101e6)) (q (w 0x1162116c233045a 0xe8445344599416 0x112c24443a18a76 0x2bc0c987168f1f) (w 0x64e1108a90815f 0x1ca23c9c3bf0a21 0x6140bd479b9696 0x1e761108b1a830b))) (q (q (w 0x28a3d0c18710c5 0x28e40881dd143a 0x12223d1c08f02f9 0x1076268817d083a) (w 0x1a663db81830d31 0x195634c818d0ca9 0x1a6601c81090fd9 0x17223d2c499111d)) (q (w 0xb544a847a98462 0x16dc1a085be8f6f 0x16de1a9837a8683 0x1a56131869504c1) (w 0x182a0fdc1fb0c5d 0x121a317c49b093e 0xb1c41547b98782 0x4740fc8019045e))))) (q (q (q (q (w 0x5ec08f837f0182 0x3061ad85c88033 0xdfa08ec5930b85 0x9a41bf411f8316) (w 0x6600c837a83f3 0x28741338093054d 0x1c8c186870c854f 0x6f40dd82a2858f)) (q (w 0x1c2402386e08547 0x1dec0a7871e8f93 0x1fb615783508f97 0x70c1f4c3e90a91) (w 0xeb23f8c4e70b72 0x11a42cf43ad8ad6 0x11a61ad80c10b8a 0xc241ab8abd02f1))) (q (q (w 0xdfc1be80fb060a 0xd542e9459f82f6 0x1fee0ba8679069a 0x5dc17589331625) (w 0x21c04687d30ff6 0xdfc2cf83570612 0x66c501459f86fa 0x4dc1f5884c8ff7)) (q (w 0x68405e43eb8266 0x1d963b280b69037 0x1e3a40ec2870ca1 0x15f4395478f8782) (w 0x11bc22e457d8e6e 0x2096047817888df 0x11be454846f0b75 0x289a403c48d100d)))) (q (q (q (w 0x215a415c8130662 0x1ec5ad42f385e6 0x20ee14783909063 0x10a2420ca3b0b05) (w 0x10a2423c0b31362 0x26ba425c12714f2 0x212c05988511466 0x32401781e704ba)) (q (w 0xbec4c888028167 0x200e064832b05fe 0x71c141820d09cd 0x20da425c0c90656) (w 0xb7451e884d851e 0xcac0ee8a4f0d7e 0x20da427c84b0192 0xe2c56a8371033e))) (q (q (w 0x212c427884d0722 0x139a41bc0c90656 0xe2c5c58a4f05ba 0x212e064832b041a) (w 0x2ca423c9af108d 0x1684371884714fa 0x293c12e84e705ba 0x204c01782f503ce)) (q (w 0x6ca017c0c90656 0x99c21480311502 0x2cc01485a28167 0x1b0c16987f11016) (w 0xbc5068a1f019e 0x20dc42580c90656 0xe74215402f9006 0xbc3a640b38736)))))) (q (q (q (q (q (w 0x7b428e87cc805f 0x1eec14b86be8367 0xcac5c386e30722 0x1ec4ba826283db) (w 0x5fc3ac87d904bb 0x1c4c14880c903da 0x3220f6c02f0e9a 0x178c0d142978656)) (q (w 0x150c45f8127100e 0xb741b581e505f6 0x1ff456a8b010f6e 0xa4414b820d0722) (w 0x1ff45248a1b0192 0x7b41dc8291052e 0x27fa017c02f0e9a 0x193c32186450946))) (q (q (w 0x68e2a28a08824f 0x6ca0f6c5091051 0xce41c4429783c2 0x219217ac1a10536) (w 0xa7c0f1439b8646 0xa7e2bd854a83c7 0xf6a1cec31b1129 0x142c48b43b9903e)) (q (w 0x152e18d87f88a3b 0x15022d1c7731575 0x7343af45418766 0x17c60d585f08c87) (w 0x7ea322c0d70925 0x62426441fb89fe 0x1061d980408993 0x31a27fc31b0c3d)))) (q (q (q (w 0x66c19440c7872e 0x80e1cb82028653 0xe6230fc50b10a1 0xdd420443998a16) (w 0x17e2d3805e86eb 0x1912204c3af0a81 0x4341f240cf819e 0x28e14480a287cb)) (q (w 0x142e19c8333000d 0x1506218843f0121 0x1ffa322c26915e9 0x1ffa0f5c1eb1352) (w 0x3c433d46bf80f6 0x11e429882f88dc7 0x32419585a71342 0x18cc2ac852688f3))) (q (q (w 0x2644405898b0062 0x32419581e714fe 0x1b0c1f485b88c67 0xcac273832105a6) (w 0x324506874d0c66 0xe2c1478b328643 0x268c01787d505ba 0xc8406486330656)) (q (w 0x2ccc01743218e9a 0x284402280b689cf 0xb7423c80690eca 0x24c00189a303ba) (w 0xe440d089010642 0x139c064832b051e 0x97c10f8370808b 0xe440cf804515aa))))) (q (q (q (q (w 0xcac14780931202 0x1d3427383210192 0x83414782f2808b 0xc84064832b0e9a) (w 0x79c3a64069808a 0x322022c04500d2 0xe42034c045141e 0x1ac20b82910e2a)) (q (w 0xbec074807b008a 0xdc458080c90656 0xcac03584170ffa 0x2de03480450192) (w 0x239c1b580a308f1 0xbc20a8a4d016e 0x11403584170ffa 0xbe03480c90656))) (q (q (w 0xb7445f8499032d 0x98c4088a9106d6 0x169c4d08069005e 0xa441c8817f0ffa) (w 0xcac022806b082e 0x3bc37f402f8192 0x1540b640458cf6 0x10a02ac15502a2)) (q (w 0x1a609c81370342 0x1c4a035c19d0df9 0x260a051c759029e 0x1a5205bc17f1072) (w 0x10c405140c98442 0x24b40bc41518f96 0x1640aa41dd952a 0x5fc0b4838082ab)))) (q (q (q (w 0x97e0c78738843f 0x1e5a163c2c70de9 0xbce3838735061a 0x161a17dc10708ed) (w 0x7fc38643218f5e 0x7fe39687290c9e 0xcae1ad83690d1d 0x1d6202ac05502cd)) (q (w 0xa3440e436989b2 0x139e2fc826688f3 0x1b7c18bc31706fd 0x12cc304860b0372) (w 0x18ce4bc8b608bf3 0x8942734695970a 0x29fc0f381051316 0x128c4a044e79322))) (q (q (w 0x251a38ac6710947 0xbc287447388e6 0x89415346d18da2 0x1d365a284f2854f) (w 0x10c456987a90501 0x8a42f84281885e 0x17c61a6834b009e 0x1d7e08683311241)) (q (w 0xb5e09d82d70269 0x7323b2ca931259 0x2cec37f41cd92ee 0x1eee0c7824a8f53) (w 0x22610c808909f5 0xeb207cc0f91561 0x2c241dd43ad876e 0x8762f9821c876f)))))))))) (q (q (q (q (q (w 0x1f361a686e5069d 0x2b3a108c21107d9 0xbc4c143ed8662 0x1fc60a784d08fab) (w 0x225c26847f98896 0x1cdc225870d029e 0x1adc017872d005e 0x200e017872b005e)) (q (w 0x201e13880810185 0x270a408c5930b15 0x16243b4481d805e 0x140c27e87750f0e) (w 0x1da601488268b13 0x1584413c4d90239 0x276c41580069053 0x18a2415c09f03ca))) (q (q (w 0x1b440938197087e 0x3942078424824f 0x6941b78b39024e 0x81c146828b0066) (w 0x276c002802f1056 0x1f5404f81e504ca 0xc944cf82f881cb 0xfa2093c1e501ca)) (q (w 0x10942ad86c30dce 0xcc0e1809f162e 0x144a019c1e5064a 0xbc0198553098a) (w 0xbe416882d315aa 0xc9404f81e51672 0x21d434b403381ca 0x49c01981970d36)))) (q (q (q (w 0xc9417f80e90faa 0x7941f681e501ca 0x7840f481b30067 0x24cc3d040e587da) (w 0x1b3c38f896712ca 0x9cc341874b0f06 0xc0c20b801706fe 0x1f2c3d08682824f)) (q (w 0x200c093868a832f 0x3943688003000a 0x14ec1e941278066 0x5ec0428018834b) (w 0x1c3c35886971542 0x200c48f87190cde 0xcc20b8003000a 0x1ec343401981ca))) (q (q (w 0xc0c0728aa102f6 0x2ee416740198032 0x620e1c6e70006 0xcc20b827311ea) (w 0x1440180e51306 0x65c01781c30006 0xc002880301ca 0x660d281c30da2)) (q (w 0x24120cbc0051471 0x1400c832f0366 0xbfa002c7690066 0x643b48005052e) (w 0x92c3bc40058066 0xf44417890a8033 0x242bd80050e4a 0xce08882ce800b))))) (q (q (q (q (w 0x1c92002c005024e 0x143ea80e5097a 0x1f5c4748984800b 0x5bc01b809907a2) (w 0x2d02072c17f005e 0xf2426141278646 0x1a64441803501c6 0x49c598800703c2)) (q (w 0xdc072838102de 0xbc0bf881d0132 0x5a201ac109000a 0x1de03b82450822) (w 0xee1e4803b07dd 0x115201ac0350fa9 0x186c26884cf08c6 0xbc1c04099920e))) (q (q (w 0x23d42ba80c081cb 0x13cc2d58756834b 0x83c2a641b386f6 0x16b412c41c38a42) (w 0x65a0f0c3150632 0x15cc08e41e98212 0x17641af868e848b 0x1a742b985c50586)) (q (w 0x14cc56981fd0d12 0x164c349869d0b5e 0xbc56b868c84b3 0x9662758258852f) (w 0xcac1af82970d21 0xa5e344869d0d1e 0x96427588670d4d 0xb042cb42598d4e)))) (q (w 0x16c4539853512b6 0x182414b85650b26 0x20d408e85630c16 0x12b434986890d3a) (w 0xa5e12c86a70952 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(2,136903090692231),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,8485961676806473244704),(23,1581239),(25,118211393020039),(26,113811735502881),(29,8560262141533687586951),(32,596752388456989396940082192529),(34,100065759412247),(35,933921),(42,8117414157133615890578),(47,126456119214201),(49,113810930253963),(50,1117024664419754118),(52,4381495708741934918596408827347078),(53,869290946961055897),(54,58337054090517623562469515),(56,8892321548159524642955),(59,507612242114560930430376452250),(60,4462635250374772020399927075176592),(68,3800385095994014294027),(76,56162195241938593853520315023267807238),(80,8412584596254762442891),(81,13825064987),(87,10469244950),(89,13893132430),(91,1121493075581141025),(96,59379802447931),(97,247607957531392624566368206862),(99,2028471242300489109506482273075206),(100,8486322025807343886504),(103,118761685672083),(114,12282200097),(115,121508719665298),(124,391845606865551379),(129,118477903405421912725274630),(138,117657945956491),(142,66528171884636),(143,35737886392337),(147,55315034689386229911437448),(162,932323194366025787),(168,16107814939),(169,4462667431979057076604786407776396),(170,10403070095),(171,465521072037140974590423703578),(181,3154296849),(183,15369502753),(192,810742502202245148),(194,13745371881486),(200,968324503526703130),(201,1026919682832425128),(202,508956790034489376),(203,100617059221639),(209,136905372328105),(210,508957339790303264),(211,80273610948643),(216,101167352111273),(217,4464526447035571208224),(218,873796743799586950),(219,69823436044572409723961478),(220,14905419600110310195234),(221,873791246241448070),(222,873793445264703622),(223,873797843311214726),(225,9150666051479267647654),(230,7195099482442398113937),(236,10847144907794660253702),(237,10847144912192706764806),(238,10469244942),(239,1121523314097250473),(240,164715941687832997718625112885712858325026),(241,8892371075658583056529),(244,100617059246215),(245,8523413693780991590574),(246,130304208887976),(247,1035927981128999046),(252,97311141593120),(253,277330306866150144393750085666),(255,927847086018789408),(256,101716571013289),(257,2332724718724998253256490438705158),(258,8486470661086043586694),(262,1040432681274704047),(264,128102769434758),(269,1342097980676988938),(270,1819486138248028170),(271,8117432186925086769185),(273,9150666051479267893455),(278,59927343505434),(282,1026919682966642856),(287,136905372786861),(288,7637591620890867195930),(290,544998784414589020),(293,409863304178425888),(294,3288653839),(296,10994520703100713795622),(300,9150287685331310059548),(301,8707899144518214492335),(302,132502963740687),(303,136352327729185),(316,7718191139),(317,544971291791458321),(320,67796793885162106203156944593139073040),(325,824254950418817166),(331,9150287685331310026780),(335,1117025214578606280),(337,594269858843580798572375916678),(338,103915324923954),(339,72542633514826559015665803),(341,247607957310063222529385119778),(342,7121235940555042791538),(344,522480784196984851),(345,569517102945257196904988704902),(347,12416606359),(348,12081062034),(349,12215279762),(351,409868249765961747),(355,1116998272918437945),(356,2434171435411844410366175868420162),(359,118211392749703),(363,7969808679346279465096),(376,136353803870266),(377,9150666030035837517881),(378,869298093518168209),(379,13892722827),(381,64986551913254707258335368),(382,14429577351),(384,532372856547274895651708911754),(395,292760366809874457),(397,14497276099),(398,2028399433919380983149711151349784),(400,4624921765511848427887129443590280),(403,869290946692645017),(404,544759209075239204665674637457),(405,10469515325),(410,75264044855604722401665196),(413,8597218666330316988586),(415,1121523315305160857),(416,75264192533143952200892568),(418,8855202846491604951089),(419,2250768515762013560846),(428,1049465170840576134),(436,13825187918),(442,136128234594227601939960004231437333422114),(444,35738087784496),(448,12886179873),(449,62676525318176),(457,247614002861602096447494873094),(460,9187559539076595646664),(461,100617461899411),(462,8486475169637500305608),(463,65289927291486859166933138),(464,75264524642109967228846280),(467,94012271190042),(468,14794739153262386675778),(469,96768768483467),(470,75264524628592570807197890),(474,136905372664009),(475,75264524628591471094153392),(476,1035945575932575944),(481,12027664488512367419398),(482,98531217830747915955060808),(485,1121523315238314134),(490,1040450275608019079),(491,8523413693231168536710),(492,1035941177416278150),(493,8486466158039662133442),(497,75264524642109967430238414),(498,9187559539076192723097),(501,4624936620792319960538468557439124),(507,1486230763086635018),(508,1486237360156401674),(510,113813212414091),(512,2028404386284037923464322595749894),(513,28110403335904291960471558),(514,118761685377159),(516,1035949424760234190),(523,1425454),(526,3357699279667998179350),(528,544998782937866299),(538,927847083938414609),(544,101553901269623918823596043),(546,2028466291749516060052333485178886),(547,927820692035207190),(551,125906296438807),(553,12470404365078758055954),(556,8486475167988299972808),(557,117661972979858),(558,14228807826),(564,112434528956207939050758196),(565,1085497256930926624),(567,136903359135890),(569,72846340947973834647601346),(571,55616380669045303061651592),(572,8892357563211104788655),(574,12885639201),(577,517963990832963654),(593,517963990765346838),(601,2434136767347830231678982132613144),(602,14832836640),(607,75263491412736369298186390),(608,1121523314298642585),(611,113262583201825),(612,6107619353),(621,7651131424),(622,116010759012502),(626,1810633),(627,571990867219176207610987880582),(628,932353984919879819),(635,23757373539),(636,27381350499),(637,463901001343385614),(639,8486497688185728516296),(645,8412584594056007590023),(647,14362787926),(651,9187564044322738634842),(653,1040450275608486038),(654,136904768725208),(655,8892109854235006476430),(662,1121514516997619865),(663,2454431560583041301546289728946210),(664,1026919682631073959),(667,13282160193960348811304),(668,13282196226605859799080),(670,1121528813869990061),(672,9961750731850824892422),(675,9187577558973267247304),(676,1080992019110232232),(677,8597218685024632193230),(682,8892123369431062618246),(683,10469744698),(686,111612242813070),(692,1639371844329504812),(701,1974501),(702,963875879279656982),(706,517964540253012019),(707,65289927079803932852248712),(708,1753189),(715,8194393096125162813400294109806626),(717,869298093920813089),(719,2028436574841048498591740620718112),(721,9187564043226448322713),(722,16443408564),(724,7969961796231957798986),(731,103908211359776),(734,1121523865061097589),(739,56825306493165181198278796),(741,14351864145614343323654),(742,66528171671602),(743,14499438098204019736582),(744,14647012050793696149510),(745,14315123789751604543522),(746,14942159955973048975366),(747,15089733908562725388294),(748,15089887040847405711394),(749,932323194298843162),(752,65288783476248604570755222),(753,113812742463633),(754,12885377057),(755,9187564032778806075537),(756,3187015),(757,13892968587),(759,247605539200120032794440384522),(760,247606143921320289786875199528),(763,2271877479334687806636249575604240),(764,89804983568082739536354086099199807894533472874938400),(765,126456722931745),(767,80273610948709),(768,71636972158769917806723212),(769,3219787),(770,14647165200672710262850),(771,2990435),(772,14942313105852063088706),(773,15052993570294320398402),(774,3318091),(776,2068998919981883390543564107759622),(777,3689727159996596682779),(778,1035926881885814886),(780,80273610948722),(781,23576857725373137717116934),(783,9187559539076260069576),(786,69822218379288215059660832),(787,1080944184179867760),(789,14942159963120948363279),(791,15052993573043837698114),(793,869294244153655329),(794,35062981289907302915702850),(795,1121515068766822581),(796,297140974714950986839901093940),(798,136355079839911),(799,7896138818633998917771),(800,3357699279667998572614),(801,8412526041763293757582),(802,96218407903247),(803,864771402066083873),(804,4243215057748501389391),(808,1026919683100868776),(809,16107815056),(810,14362001441),(813,15369109617),(818,544999334170386519),(820,684627416971264024),(826,106115221422129),(828,14351864157160289263626),(842,106115019964449),(843,117657945448506),(844,6752269527285920596103),(847,66496823744058005491163275),(848,15052993573043099418649),(852,9187564043215508561952),(853,118761685901513),(855,819735405792378934),(857,80273610948666),(859,864771402066083904),(860,15089887047995372142626),(861,69822624243666292723646496),(863,127008023109647),(864,1085473624679514269),(865,1121515066753458342),(867,80273610948698),(868,106114483200145),(870,1121523315305275561),(872,1753174),(874,9187564043215508570144),(876,2332724720236450689190755142156294),(877,517946396499173414),(879,123616834470152191827386402),(880,47832447057934),(881,83568924221463),(882,247607957310063223079140941863),(884,13893156879),(885,1026942225639629000),(886,968375087236817043),(887,9187564043225576104141),(889,972895731307700371),(894,869290946961080477),(906,58034047669664598855254038),(914,972895730905047175),(925,100617193644201),(926,64986847178252377344000064),(927,9187564043223428407462),(930,1121523862846480534),(931,106115489857593),(932,9150620994039631102016),(934,15052993572493544931360),(937,517964540790104090),(938,517963990765748250),(939,7785373756),(942,828762948898177171),(943,75264229494199290384801945),(946,1277979),(947,1819518574713471015),(948,13892771975),(949,14315123807345938333762),(950,869293696008462448),(951,72846193220876314833387662),(953,136905372786883),(960,7084369463005371957271),(967,4243215057748434214934),(969,468430992672743497),(973,9150512907648506642489),(974,96218878451854),(975,136355549659256),(977,43433863626774),(978,14563368992),(979,50031738748950),(980,12214255643),(981,113813212225681),(982,118761685901447),(983,8412692696941886718105),(984,544999334170386520),(985,15435874331),(986,13893189647),(987,136904768463029),(988,463919145969901590),(989,50032141623343),(990,127008023109834),(991,33853944681719847509622818),(992,113813010735243),(993,13893214350),(994,118211392708743),(995,463901001410535466),(996,100063209250830),(997,16107044891),(998,247607957346974727824092749850),(999,508942495779250208),(1000,13892698183),(1001,2028404386284037923462673126735878),(1004,50031738748942),(1005,50032141623310),(1006,7637848342013284106256),(1007,544971292731129894),(1008,47834259185689),(1009,66527701721141),(1010,7121217923957040218145),(1011,544997684231733304),(1012,3691192334),(1013,1121523864993988761),(1014,517946396431958042),(1015,1085473625417785504),(1016,50033282596923),(1017,1040432131183337622),(1018,1121530462063755417),(1019,2434136759790973803798492227059736),(1020,517963990765748283),(1021,65289410557456870878118033),(1022,1085473625686343855),(1023,127008023109774),(1024,118211393167502),(1025,7896138809285666750528),(1026,1040432130981970062),(1027,30225580753343275612766225),(1028,1085489020795371696),(1029,15503745190),(1030,544997684231585830),(1031,118211795427475),(1032,66528171802674),(1033,16711983288),(1034,657604719695413361),(1035,136354006221005),(1036,127007485730951),(1037,7121235930108675588232),(1039,1695939),(1040,1035927975893524519),(1041,7969898772231695442056),(1042,43433863675930),(1043,66528171884635),(1044,130300249006171),(1046,66528238559257),(1047,13893214406),(1048,78619041071133),(1049,1085473625417785500),(1050,66528171753532),(1053,869295894897623185),(1054,8486322025257252274310),(1055,517946946456313882),(1056,1085476923818508455),(1057,16107061265),(1058,2028466290842674116885172300431366),(1060,864776894657568827),(1068,8486326530506415587462),(1069,106115020226720),(1071,136904768684244),(1072,106115221528736),(1075,66528171720760),(1076,6107578442),(1079,136905372786864),(1080,869298094524833945),(1081,50583642390587),(1083,1040449725517127830),(1084,6107512858),(1087,43432856961041),(1088,1117020815256895700),(1090,15052993570294521757762),(1094,5905842205),(1095,6107627552),(1096,55616491349509745386070151),(1097,48384350666807),(1100,1121530462130856089),(1102,106114684551225),(1103,8486331036855090659496),(1104,47832447057946),(1106,1040455771153162409),(1109,1121530463808970968),(1114,47832514355250),(1116,1040450275608510671),(1117,136905372827879),(1124,1121515060645560377),(1127,70427898814747242860322966),(1128,118761685942470),(1130,1085473625686147217),(1133,132506990485703),(1134,132506721984657),(1135,972895730301067417),(1136,869298093920854161),(1138,1085473625417654417),(1139,1085473625417687185),(1142,118207567044679),(1144,828762947153215635),(1146,35738087718944),(1148,463919145969926223),(1149,544986136809275424),(1151,118761684885527),(1153,8560329705972183711912),(1154,100616455241874),(1155,6107537434),(1157,9187505488733838868674),(1160,9187505488733100589209),(1161,1121502421899804825),(1164,29922832695026112912244742),(1165,1121502422705111193),(1166,1121523865061171353),(1167,35738087784480),(1170,1121528813937426601),(1171,128100017422374),(1172,10402136086),(1173,50583642456123),(1175,1035947225669820618),(1176,113812742193227),(1177,14351864159359312551942),(1178,78621188775968),(1181,1121515068766748853),(1183,4464621020978478514208),(1184,517963990832963606),(1189,1121523315305357481),(1190,16443449524),(1191,2129900615736198756450881027457048),(1193,2292159898610594674288159088844834),(1194,132506990272685),(1196,131955221250102),(1198,15089733922307694616582),(1199,66524815990816),(1200,50581561876533),(1201,50581897388064),(1202,117269494144196338226946082),(1203,292766414929133593),(1204,122105197422654854925770786),(1205,7121262966551994310710),(1206,66528171802706),(1208,932356186829086859),(1209,23576857725373137717157894),(1211,106114214731921),(1212,106115020071065),(1214,7121294492848293650486),(1215,1049465169229701254),(1216,869296444452053046),(1217,12886147105),(1221,873796744135131270),(1222,8486470663288824971398),(1224,1040432681274695830),(1225,7158124910807975280774),(1226,968387731553378443),(1227,35737819283481),(1232,15369437304),(1234,977399330532155534),(1235,129757943210096),(1237,66528171851832),(1238,1121528813870399654),(1239,8597218683924583137414),(1241,136905372827849),(1242,113262583488576),(1244,43433863675926),(1245,463901001410535438),(1247,7563957791726800871560),(1248,131955221332032),(1249,12886081569),(1250,131956832059494),(1252,35738087735338),(1253,927847080649941007),(1254,797233348962942992),(1255,98967590600818),(1257,98967590600762),(1258,8412526042313250930856),(1259,864790096045736000),(1260,121510397894802),(1261,96218878623886),(1264,16107307066),(1265,16107815002),(1270,968374537145409671),(1276,2028466291749516073564784185065478),(1283,136905372278929),(1291,16443400371),(1292,83570534850647),(1294,96768768655499),(1295,101167352152230),(1296,65289927187896921448718471),(1297,128104850071694),(1300,896308694488260742),(1305,136903627759817),(1307,1582191371073917348503010435743750),(1309,128106460790951),(1311,3837386685927263756335),(1312,96768767614991),(1318,101167351849095),(1322,8412584591307564245134),(1325,96768768712870),(1327,16644874357),(1329,124806650757288),(1332,16443400372),(1335,1116992770998689846),(1337,544999334170386488),(1342,968375087236792467),(1343,1040432681274720431),(1347,132506654679185),(1348,136904768422068),(1349,517946396499173398),(1350,1121521114201645228),(1351,810742502202212376),(1356,117659959230487),(1357,118761685925911),(1358,684613671464960032),(1359,684613669988286496),(1360,117657945194519),(1361,8486186851289478258711),(1363,4243215040154167599151),(1364,2028471242602572963435951522136070),(1366,43435675926575),(1367,508942496047685664),(1370,127008023109827),(1371,16645005529),(1372,64080005136009323428872337),(1374,2028404386283927211470834052063238),(1375,594269253716565678909459382412),(1376,544971292731113504),(1378,869298093786661009),(1379,25840670949393),(1381,1824012830908153922),(1385,1837523629790265410),(1387,123617129618052973334986786),(1390,932345739992227975),(1391,409871000759820320),(1392,1121530463808970936),(1395,4362567736),(1396,15053083660431359901748),(1401,16643981405),(1406,932341891634348167),(1413,508942495980576800),(1414,96768164479022),(1415,544965794837422121),(1416,1121528813869981841),(1420,13825605746),(1422,896279553872953431),(1423,98967590600794),(1424,7158165463545855164550),(1426,50033080877071),(1427,414381199336103968),(1429,8121000024),(1431,1121528813870317752),(1435,10469916765),(1436,1269895),(1438,66498483964537087903039633),(1439,720655664368648241),(1441,50033618018336),(1443,16107814970),(1444,463924643528040486),(1447,517967839324987442),(1448,4243192539750297198647),(1450,977390528264626263),(1452,10469457953),(1455,9150666050922128818232),(1456,10470162465),(1457,869298093987930257),(1458,9664151585),(1460,113253590360079),(1461,10470228001),(1464,16643981339),(1468,6107578427),(1471,1121502421430018193),(1474,10201727009),(1482,869298643206905946),(1484,113252852039702),(1492,113812741292054),(1493,113812742217867),(1497,9596829718),(1498,79167991578646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387158,get4 s2387158 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387158 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96414b82450b5d 0x26b2122c6a70b26 0x249212cc53114c6 0xdb400842978a8a) (w 0x18ec23442c186d6 0x1fc49942d18dbe 0x105a03fc17b02ee 0x259c55e42f984c2)) (q (w 0xf26104839085ff 0xf4617583530e8d 0xd4c18187cd05d9 0x2b7a1e9c38f0722) (w 0x188404c43e9808e 0x3d43a786d30002 0x5dc00d808501fe 0xbc38480470fb2))) (q (q (w 0x1df439086f1029e 0x1df41f487208003 0x2ba2000c6f10002 0x158435c85c306c6) (w 0x12ac134826d0b02 0x2a74279899706f6 0x1f3c3ca87870da6 0x1cdc0cc86f10616)) (q (w 0x1a143be84d90002 0x1cdc0cc888e8133 0x1c821f4c77d0002 0xc4c21b85f906ae) (w 0x1d3c36987cf155e 0x1cdc0cc86f10f0e 0x12c425784ab0002 0x33c16982b887db)))) (q (q (q (w 0xb4e597889f0b76 0xc0c00083830e6d 0xfb43ca829705a6 0x286425887710f32) (w 0x1a140cc83e90932 0x26438480010e6e 0x13cc26a88848133 0xc5a0ccc42d0d42)) (q (w 0xafc0bb42d384da 0x1ffc1f28064857f 0x3dc3848771059e 0x5240bb80e901ea) (w 0xb3e3be8099008e 0x2ec01d80db0545 0x13cc01f8499027a 0x19c22f84d50776))) (q (q (w 0x14a455f860b00ea 0x1a942bc819b0876 0x1d3c11383650466 0x2643a887890f0e) (w 0x9cc21b8aaf0ae2 0x11c37887cf0606 0x94201dc0010e6e 0xec0dc81f50f76)) (q (w 0x1df43e78aaf0586 0x17cc04580850bae 0x23c3b182cf0c56 0x1d3c061857100f6) (w 0x1cdc3c3804704e6 0xee36986f10002 0x1c82128c149057d 0xfc43be84d910e6))))) (q (q (q (q (w 0x1f6c39042a3884e 0x439b82a300f6 0x38c44042a38efa 0x273c34c832d0426) (w 0xac05e812700e6 0xae04c819b006e 0x2ea093c19b02a5 0x36c09786190056)) (q (w 0xeea015c0990336 0x25a401f860908be 0x2b9c18183150266 0x19c015816706a6) (w 0x1dc43cc87c9024e 0x1e2419487af1222 0x9a44dc80e90ea2 0x1e1c369874f0186))) (q (q (w 0x1bc40478179027e 0x10bc21680990336 0x13cc26982a30ec6 0xae0008737008e) (w 0x4dc0b383030b6d 0x1cc02089ce82a7 0x2ec05e83bb005a 0x1d443c48037137e)) (q (w 0x15bc209402d8336 0xfc01e83bb139e 0x19c05c80bd00ba 0x38c070802d0c32) (w 0x134c015815301b6 0x1e543a8878909e6 0x9a44dc80e90076 0x1e1c369874f0186)))) (q (q (q (w 0x1d8c0478179027e 0x1cdc02386f10546 0xae04c819b0002 0x273c03b815f00e1) (w 0x17401f803d0776 0x19c05c80bd00b6 0x38c070802d0c32 0x66c3a8878901b6)) (q (w 0x2ae422f860a805b 0x10bc1a9842d0d72 0xb409b830306f6 0x2640cd802b0932) (w 0x26e4074803b0f2a 0x1d3c061826d04d2 0x5e409f87870da6 0x1bc41518763011e))) (q (q (w 0xae0008737008e 0xb635281430ef9 0x1d8c04781790056 0xae02386f10546) (w 0x1e1c3a786d3100d 0x439b80470de2 0x21e2000c02b0cc2 0x834384402b87e2)) (q (w 0xdec1348303061a 0x1c841ad800111ea 0x41d382628077 0x1c84352814106c2) (w 0xe1427181568083 0x23d439b8a55070e 0x50413480010f12 0x1c84352804102fe)))))) (q (q (q (q (q (w 0x1c84352817f1062 0x99442084288083 0x17603d817880b7 0x1c614888431399) (w 0x1de22680f70839 0x1c600080710e6d 0xe0a04cc2cd0fe5 0x50e1868141808e)) (q (w 0x54e023847f1765 0x1c820abc19d064d 0x19820afc04711ea 0x10c421f87630bc6) (w 0xb2427941678002 0x10f421c81b91596 0x26c15e866104ee 0x7cc130826503da))) (q (q (w 0x1e1c3a786d3039e 0x15840d185a7008e 0x57c13480010b02 0xe4c0a984da8427) (w 0x8c330845f0872 0x10345d9809b076e 0xef41ee84230852 0x1e1c20a82130a2a)) (q (w 0x160402387510f12 0x160c294886f0f22 0x54e0af82690002 0x3a424a849909b5) (w 0x106c3b8804702f6 0x21bc3c883bd0782 0x54c3b1815f04d2 0x8bc2fa82808427)))) (q (q (q (w 0x8448c85cb0bae 0x2fc0bc817b00a2 0x7b404b82bd0c32 0x98450e8265083e) (w 0x14440e781f3049a 0x2c6421982130a2a 0x1e4429481530ec6 0x68c43785810b06)) (q (w 0x91c3c3874f0da6 0x40af8269008e 0x1c2401d805e82a7 0x11c00080970286) (w 0x13ca04bc1530f32 0x2b2c30481438952 0x9dc21e84390372 0x17a109c95f04f6))) (q (q (w 0xe0a0f2c1e503ce 0x9940f28709061a 0x19840008269012e 0x57c0a987990426) (w 0x1b4c3a78787008e 0x1c8401d82d0812f 0x79c0a08709060a 0x9940e785150f22)) (q (w 0x1d8c33083bd0136 0x10fc2ba857702ce 0x9a404b87950862 0x43c386d302be) (w 0x239c020403b808e 0x8e40f6833510b6 0x68c43785810676 0xbc00087890b06))))) (q (q (q (q (w 0x26c2ae8426812f 0x25c3ca84310ec6 0x1cdc03880010cc2 0xdac02040978076) (w 0x7b419a885b0ffa 0x21bc2c0833b0472 0x10fc3ca85830346 0x1c40008789012e)) (q (w 0x10601d8737005e 0x6840cf8b371539 0x1e6401d8737008e 0x90c4e740978082) (w 0x2c6404b885b11aa 0x1d8c21887950b02 0x25e01d80710e6e 0x23940a0c7e90d09))) (q (q (w 0x25c511820f00f6 0x2c6421887950b06 0x1c2403880010ec6 0x25e01d8737005e) (w 0xf3c3b884a11125 0x160c3ca880d0f22 0x10a40e783bd0c7a 0x1c4000809b04ca)) (q (w 0xec39b802f0e12 0x10604b80410f32 0x54e1328a3b0851 0x108c0db840d0f5d) (w 0xb20afca3b12fe 0x98411c82ad033a 0x16043a8878902be 0x27c04e804700ba)))) (q (q (q (w 0x4017858302a6 0x1ec3e487710282 0x10fc3ca858302a6 0x1c2404b80410cc2) (w 0xec39b8071005e 0x53c0be40018002 0x1c3401dc72d005b 0x1fcc402807b01d2)) (q (w 0xbc01d4041805e 0x438a872c8077 0x79c180872b01d2 0x89435b81050e4e) (w 0x10601787f30082 0x2a3439c84a70b69 0x149c338872b0a52 0x4244f689db0a4a))) (q (q (w 0xc0c02080310052 0x79c01787f314fe 0x1cac078857c8063 0x3c401d4041805e) (w 0x1b344eb89db00f6 0x126425387390d86 0x1cac38681e70082 0x2d3c396403b805e)) (q (w 0x11e419881c309ea 0x79c39882b5143e 0x1b7400080310552 0x13d44084041805e) (w 0x139c39f83d70e72 0x6d40e38323054e 0x1c9c39d80410572 0x1cac01882a903ce))))))) (q (q (q (q (q (q (w 0xec33881e90002 0x64a020c02f0dba 0x83413082cd065a 0x1cc401d86710082) (w 0xbc36e803103ce 0x19c40c2864e8077 0x3a44c5810d0126 0xad41668905149a)) (q (w 0x79c39887270ca2 0x10603d802f0062 0xadc06b88770869 0x287c15c87350c9e) (w 0x1040e38287050a 0xbc01881e7100a 0x1cf448240418e76 0x1041128235056a))) (q (q (w 0x79c01787310e76 0x156445240418062 0x98416682210ca2 0xc401d8041041a) (w 0xbc36e81e70e62 0xee3ec866e8063 0x10613f818b11e9 0x247a023c3030419)) (q (w 0x133a02ec35b1192 0x135c3b5407189de 0x9241a5409789aa 0x174a084c2af0db6) (w 0x19e41a682e90586 0x9bc11482190fa6 0x1a0455189bb09f6 0x5f407480fb10ee)))) (q (q (q (w 0x1ed433e86730cce 0x133422184cf07e2 0x63c338802f0cda 0x10c433b867b029e) (w 0xd3c0f884008283 0xd4c07d8a8f069a 0xa8446a83d310b6 0x19cc0a086830d82)) (q (w 0x19c4017866d0cfa 0x2dac33d814f031e 0x854100414182fe 0x216c1a98a8f069e) (w 0x53c36483910b36 0xa3c0bf8b6b0cf6 0x54e335818f0ce2 0x5060a984ef0281))) (q (q (w 0x14520a9c18d0cc5 0x124a0afc5290fa2 0x23c0164167942e 0xd342c284cc805b) (w 0x62e20c84ce830b 0x20943ac824b0e25 0x260c37e8b6a8327 0xa3c489419f82fe)) (q (w 0x6b40d482ee836b 0x6de225896c835b 0x70e0a7835b0699 0x71e0a683f509a1) (w 0x17c203bc14900ed 0x7960fb82af060a 0xbba0f4c28714b5 0x7b63f682af049e))))) (q (q (q (q (w 0x59a0f8c9270b7d 0x1fd4296810d097a 0x10bc36c41678662 0x124c22b885e8403) (w 0x83e250877e841b 0xbba109c30d0b61 0x20ea10ac2af01fe 0x125c368422f8342)) (q (w 0x3a422183bd0902 0x93626e84928473 0x223213bc43b12a5 0x9ee34684990306) (w 0x2d2140c04d0ea9 0x246c37b42a3825e 0xa9e0c4818f0cda 0x25f44b5803d1035))) (q (q (w 0x1bdc325816106d6 0x63c0c682a70cda 0x58613d84b50312 0x7f41af835d0639) (w 0x29bc43388350b5e 0x1c2c24c86ad0e02 0x5842798189031e 0x58637a849909a6)) (q (w 0x1a3213dc1890cd9 0x63432542a78306 0xab64b580bc8553 0x1bdc15bc97912d5) (w 0x1bda15cc2a7031e 0xae405d42bf831e 0xe2415f40bb82fe 0xae6153817f02ba)))) (q (q (q (w 0x2f42e3836b12d5 0xb02164c2a702fe 0xb24055838912ee 0x1abc066818f0dee) (w 0x4cc01482a70e06 0x2014c0bb02fe 0x19c02c816502c2 0xa9c0bf813d0052)) (q (w 0x25ac15f40298176 0x5fc15c80bc8157 0x38405540bb8052 0xa601480bb054e) (w 0x1cc0bf83330559 0xa415382bf1302 0x2ae11d836e8053 0x260205dc97d057d))) (q (q (w 0x1bdc4be83890d92 0xf4153817f031e 0xa9a056c029015a 0x2ee014803d0176) (w 0x63c37b81290719 0x2f601480bb02fe 0x5fc05682b70171 0x2b6153818f0dee)) (q (w 0x1d4039898107d5 0x5fc37c8703015a 0x2f40c786f7054e 0x4b44b58388815b) (w 0x2f6153817f01c2 0x1cc05889810711 0x1bdc05e80ad02da 0x5fc01480bb031e)))))) (q (q (q (q (q (w 0xa613d82a9054e 0x191a056c8db11a1 0x2ee004800f0026 0x172205ec0811375) (w 0x1a544e140cd8ace 0x5860098320825b 0x8ee19983390019 0x5f200ac18d0029)) (q (w 0x9bc12a427b83da 0x5cc33c85d303a2 0x13dc3b3858a84df 0xaa62728472854f) (w 0xa424c888f0dfd 0xade1f08792855b 0x274a15cc44b0789 0xe409942bf866e))) (q (q (w 0x22ac16c82588073 0xa361468287165e 0x15a2164c30d06f5 0xed2166c4f70c0e) (w 0x2122167c3a107c6 0x17042c642d18656 0xabc225883f0ea6 0xc34250893e85d3)) (q (w 0x44608881968603 0x13643bb419780ca 0x1e1438d89d7034a 0x72c0e481c50af6) (w 0xcc43f5416f82de 0x19fc117865a862f 0x1c0c18189a10622 0x113a117c16f005e)))) (q (q (q (w 0x8bc5458813067a 0x1c6c01780010e06 0x297c539431d82de 0x148430a831d0f1a) (w 0x141411786db039e 0x438d87030a0e 0x72c0b7802f0392 0x8e42e6422f838a)) (q (w 0xbbc18189a1101a 0x240c30a81d50db6 0x141c282822f082e 0x1c6c3818001055e) (w 0x72c0b7802f0392 0x142428389a7038a 0x2f613a80bc82df 0x2564e180950c8d))) (q (q (w 0xbc07489c31751 0x19a40c38ba8838b 0xbc06880e90d6e 0x61e086848b0e4a) (w 0x72638f87cf0e19 0x61e0c38bab0389 0x200c0c780e91751 0x5920e2c18701a2)) (q (w 0x2544e1806709d2 0xbc1c0817f0006 0x15c0308164812b 0x116c238809480af) (w 0xecc31f406193b2 0x714068818708b6 0x15c0cd8bb4812b 0x3a404a8417015e))))) (q (q (q (q (w 0x11c44ec811500c2 0x3440c381c508b6 0x25c45da8416812b 0x19c49481648397) (w 0x25405781cb0336 0x3a44ec845b08e2 0x61c0e2811500c2 0x110c244406181a2)) (q (w 0x123c07486d1077a 0x66c34f406180c2 0x3443b48116812b 0xcac386411580c2) (w 0x63432b418785a2 0x344030839e838b 0x5920e5c1150916 0x10ac02c8053033a))) (q (q (w 0x270c5b0801507fe 0x3a40e5810b1752 0x2344236847101a2 0x14e08a848b091e) (w 0x1aca0e5c7c50225 0x42c36384d91256 0x8be06881150886 0x72a11cc1890cdd)) (q (w 0x45403080d1045e 0x123c0298bab00a6 0x5ac32e4053822a 0x5fc02b838080c3) (w 0x1b244bc800c80af 0x18c41e40d182de 0xbc04e89a51172 0x1242031c0530006)))) (q (q (q (w 0xabc5b2411580a6 0x2ed401481d505de 0x53c13d406180c2 0x5ae38287790e3a) (w 0x247438f880d0e45 0x14541778529055e 0x1e9c37a41cb83aa 0x5ac0e580290dfe)) (q (w 0x1f040b1416b805e 0xe3c091823b047a 0x72e0b7819d10e2 0xe4414e816b0001) (w 0x72c1b6823b001a 0x3a408a83bd12f2 0x44c0318417033a 0xc08b80531172))) (q (q (w 0x18e1ff816f005e 0x18c24683fd0f5d 0xc0898117001e 0x2d2031c16f005e) (w 0x674329805900de 0x1660b7800f0f5e 0x194c08ac29b1035 0x58c1b5836d001a)) (q (w 0x4ac3d7806f00b2 0x67408b800f024a 0x18c01780030226 0x6741e4405982de) (w 0xbc00181130252 0x2860b780a080df 0x4a4037811790e2 0x1be01780030226)))))))) (q (q (q (q (q (q (q (w 0x1bc09e806d0475 0xbc0018113033a 0x2182036c16f00b2 0xbd4329406f833a) (w 0x18c037800d024b 0x44c03680e10246 0x48e0b7802f0006 0x454094c0630ca5)) (q (w 0x48409180a102ba 0xbc001811300da 0x8ec1e4813c80db 0x6741b680a102b2) (w 0x344094411582de 0x1640368115024a 0xbc001811300c6 0x18e19c87ee80b3))) (q (q (w 0x1b0411d406d833a 0x67402c806d022e 0x5bc01780030226 0x5bc03589d48007) (w 0x42c18d81bc80b3 0x3460b783ba80db 0x42089c16f0f5d 0x5bc006401182de)) (q (w 0x1e0b78006801b 0x244208ac16f1215 0x5bc375411782de 0x48e0b789d48243) (w 0x1dba092c16f0b45 0x5bc321412982de 0x4f60b782348257 0x142a0b5c16f07d5)))) (q (q (q (w 0x5bc23941bd82de 0x8be0b783ac8397 0xb0211ac16f04b1 0x5bc0b0423b82de) (w 0x9660b782a882c3 0x16a0b7c16f0519 0x1ec02d42758522 0x22e4029851a80b7)) (q (w 0x1bbc14ec115051b 0x55c4bc80588553 0x79447a40598522 0x1fc20abc35b123e) (w 0x17ba0f2c397072a 0x7943a042c18456 0x19140bd41e58e1e 0x68448942d186fe))) (q (q (w 0x21c0a681788637 0x47e13f811e863b 0x32213fc5a101a1 0x31c24240c98382) (w 0x7060f28276818f 0xef41e788930a1d 0x66416985d884ef 0x24c426742d383ca)) (q (w 0x52400f86108643 0x5dc244849f0092 0x794225894102f6 0x13440248aa88657) (w 0x1274422841f0996 0xcb60f2844b094a 0x6a40d78b490d95 0x6d60d081b4835f))))) (q (q (q (q (w 0x10bc18e8679012d 0x287a19ac1e509e6 0x63432f433b8eba 0xd860c78734869f) (w 0x88e14684bd0445 0x1a8a1b2c28f0e69 0x91c42c436f8306 0xe161a9834a8707)) (q (w 0x98613082a50711 0x1102152ca8b0e3d 0x181433c861d063a 0xe1e0f284d5012e) (w 0x17521c9c1e50ba1 0x7942eb439583ca 0xe7e0f283a8872f 0x182a1d0c1e50ed5))) (q (q (w 0x7942e543a783ca 0xeb60f285ce8753 0x25721dbc1e50c71 0x79429743bb83ca) (w 0xf4e0f28aca878b 0x22121ebc1e515a5 0x79415543e183ca 0xf8e0f286788557)) (q (w 0x1b921f2c1e51265 0x7941ba43e983ca 0xfae0f2863486eb 0x1a82061c1e50185) (w 0x7942cf43ed83ca 0xff60f284b287df 0x28da1ffc1e50c5d 0x7943a6440183ca)))) (q (q (q (w 0x103e0f28806881b 0x6620f0c1e503c1 0x79417f419983ca 0x1fe0f2807e85ff) (w 0x9ba04bc1e5012d 0x27431341e583ca 0xe005800284df 0xe8220dc34706f9)) (q (w 0x23b4406441d8752 0x79c39f44258fce 0x5be0b7886e8857 0xd3221ac3e30ba5) (w 0x1b4221cc34b009e 0x1f2c45084418ffe 0x1f2c41f871e889f 0x1c7c1ad873488ab))) (q (q (w 0x11a61d485d288b7 0x2a3a1b2c29306c9 0x18c3f2446d90b6 0x18e5c2817f0d82) (w 0x190424f849b1089 0xf04324844b00ee 0x107e1e0841e88e3 0x16c204cc0991321)) (q (w 0x114430d41fb83f6 0xda443c84cd009a 0x23436c44518d7a 0x53c386447382f2) (w 0xe1c23944798e5a 0x40a1c3c17702f2 0x50c1d04103875a 0xcd425483a08287)))))) (q (q (q (q (q (w 0xe1a23fc31d07c6 0xe1e216842f0862 0xd541ab81f30bed 0x7ce1648ac10fbe) (w 0xa1614282831385 0xb5e085803705ad 0x20fa240c83504bd 0x7921e8c2af07a2)) (q (w 0x20fc3f6835d0432 0x796017802904f6 0xa40f2835f107d 0x2dc23641e5805e) (w 0x2de5c2817f051e 0x6245c281410cdd 0xea428185d28283 0xabc10b82190b16))) (q (q (w 0x121648c846d8356 0xaac1f282170ba5 0xbc01482af03ca 0x122e1d6860e8557) (w 0x5f2246c2450d45 0x732247c27b16d2 0x6ea0e6c9790d92 0x5f20ddc10b0006)) (q (w 0x574093449787c6 0x4cc0ac813b01ce 0xf419c82fb0376 0x5040e6829b05ea) (w 0x2d8c0a040e782fe 0x53c41f8000824f 0xdac1b68b9513a6 0xbc014812706a6)))) (q (q (q (w 0x42c448412781ce 0x57655b82e082b3 0x2c425e816301a6 0x38408382fb026e) (w 0x12f415d815c8163 0x2c40df8003026e 0xbc19980e102b2 0x53c0f280008163)) (q (w 0x34e2ff81a7163e 0x1db400680070022 0x5040e680b113a6 0x105c14a80e702fe) (w 0x34a058c127051e 0x8ec4e9876d000e 0x105c058836b0142 0x39c093828f052a))) (q (q (w 0x34e0c181808163 0x75421280e905d9 0xbd456280d281cf 0x49e058814102fe) (w 0x2c406989770281 0x90c14a858081a7 0x1232093c12701a6 0x2c40a081830636)) (q (w 0x409380d3052a 0x34c19988e481a7 0x91400041278282 0x34c19982dd0fea) (w 0x60c093836f0282 0x34c199838d0162 0x125a058c17f0282 0x7440e985d307ca))))) (q (q (q (q (w 0x94c12a8219042e 0x504058863281a7 0x3c0098014824f 0xe4003400f8012) (w 0x5201cc10b037a 0x2d840a081070006 0xce41e441598162 0x12ec1f3849482bb)) (q (w 0x6040ae80428303 0x564058814102fe 0x18e0318b608087 0x12640a988670001) (w 0x4cc09a8303067a 0x5040bf81590086 0x2ce40b140438162 0x49c01c836d047a))) (q (q (w 0x10c0588b6102fe 0xe41b6838f0282 0x5fc5b081270086 0x5201cc0b10282) (w 0x18a021c007001a 0x6ec46740638162 0x57625e891d067a 0x4ec24a80270421)) (q (w 0x9c001806c804f 0xcf448e815d0086 0x49c007817f097a 0x2d840a0803901b6) (w 0x42c0ac40038162 0x824050400f8282 0x36c00a8391071a 0x4ec0588b610072)))) (q (q (q (w 0x560a0817f001e 0x2884013c06f0085 0x36c093817f002a 0x2c45b081410072) (w 0x16741ae82ca802b 0xe406d802680db 0x5040588b61024e 0x40f6864c804f)) (q (w 0x1be0c6817302e2 0x34c1f4830700d9 0x94c0d582550c9a 0x2cac1a7806f087e) (w 0xe4424c815304d2 0xc00a802f0052 0x105c058803901b2 0x5fc0a08027064e))) (q (q (w 0x6343ee401580c6 0x54c23d80e70ca6 0xbc0148495069e 0x4c4181800f0006) (w 0x10c035841700c6 0xe406d80150672 0x2c45b081270282 0x1c1e688228007)) (q (w 0x2403a807301a2 0xdc20280b4800f 0x260c00189c302fe 0x38c003400f8006) (w 0xdc16b813b026a 0x3c0a0810b1386 0xc1c0800302fe 0xdc17e80b4800f))))))) (q (q (q (q (q (q (w 0x24089807502fe 0x1c00189c30702 0x4f2003c0031306 0x261328267040e) (w 0x2540b480e10155 0x2cfc12a400f80ce 0x9e24c828c802b 0xde41f83771515)) (q (w 0x191a01cc09b082d 0xecc056406385ee 0x13c43d8406b853e 0x15842c9806b06c2) (w 0x11f412f85fb104e 0xa7c1b0406b8006 0x1ac24c84bb0f62 0x5042c988270ac2))) (q (q (w 0xc2fd825f08fa 0xcdc008406b8002 0x36c40781370bce 0x281c03184bd020e) (w 0xe040038a330732 0x260c25e80bb1386 0xa2036c00302fe 0x3a408683031516)) (q (w 0x5841ac82050b7e 0x10241d8803f11a2 0x1c000806d09fe 0x260c25e89c30702) (w 0x1faa036c00302fe 0x2a2c181846f0a96 0x814074810d0052 0x1162037c4bd000e)))) (q (q (q (w 0x36c407898d0ff6 0xe04003806f020e 0xc4c184bd1386 0x34406a8b3c80df) (w 0x41c06d880f0926 0x1bc519806300e7 0x2ec4e18381000e 0x17940368983097a)) (q (w 0x18e035800302fe 0x25405581550171 0x2035c06700aa 0x1464106406380c6) (w 0x2943f983430abe 0x4405582370172 0x35406b816305aa 0x124c24a8137007a))) (q (q (w 0x18c003817f0b0e 0xc06d81070016 0x1b618185b2807b 0x10c41b082931011) (w 0x1be00187bd098e 0x272c2d780d3129d 0x8cc1ae835b0d6a 0x47441a82690a02)) (q (w 0x105c05280b910ce 0x12f412f859300de 0x1ef4000803d0932 0x179403a84110816) (w 0x1c001817f01a2 0x203c00580130232 0x1fea005c4d300c6 0x20fc014403d8976))))) (q (q (q (q (w 0x104c1f8807080df 0x11f412f80011052 0x1cc0b284bd027e 0xf4068800b00ea) (w 0x41c009800302fe 0xc4e180db101e 0x1ba005c0030702 0x53c240851d0ebe)) (q (w 0x17941ad84d308fa 0x4e00180630002 0x2342218a9b02f9 0x1cbc35a8201099a) (w 0x400984790006 0xc263847d09a6 0x2702009c063051a 0xf6031828d0006))) (q (q (w 0x5b424980e308b9 0x20fc01b835301d2 0xa401e814f02fe 0x2c32380670bca) (w 0x4c4e18381000e 0x1aa01bc00308fa 0x38c09b805505aa 0x5fc086849308ba)) (q (w 0x2c32389c30702 0xf60098003000e 0x5543004037806e 0x1ae14c851f0b02) (w 0x15409f8353107d 0x2a1c006405582ca 0xdc035805501c2 0x191c03385e502fe)))) (q (q (q (w 0x270c1c080070016 0xa403180130006 0xa8a006c001007a 0x5fc10f816d02aa) (w 0xfaa009c9c30702 0x14042248431085e 0x58c09f811d099a 0x131c269817f025e)) (q (w 0x12ec2c981210f7a 0xc25e825f0702 0x8040108014806f 0xd6c35a84790f46) (w 0x105c08e88350a02 0xdc05a807b0126 0x4843de84c70002 0x18c0bf801309a6))) (q (q (w 0x97c23e85e50976 0x2c3238067097a 0x344e18381000e 0x134c41a40138006) (w 0x540078328802b 0x3e4e1838102fe 0x12ec06881550002 0x12f412f80bb096e)) (q (w 0x34003800b0c8e 0x5600983530006 0xe0403380570825 0x56c00740379386) (w 0x4bc0008829006e 0x4c1a98015016a 0x191c068825f00ce 0xe044e1847d0176)))))) (q (q (q (q (q (w 0x3425b84bb097a 0x1c001817f0016 0xeda001c0031306 0x6cc4b1842f08ce) (w 0x13644478757030a 0x30a003c90706b6 0xcf4597400b84e6 0x3e47f84cc801b)) (q (w 0x19d44dd401382ee 0x1e9c216847e802b 0xd7c066839e806f 0xf618f87f70bfa) (w 0x127c01e82c312c1 0xffc1ee8486807b 0xeea02ac4e107ae 0xef40f84057811a))) (q (q (w 0x14c17684910606 0x184c434405381d2 0x19e0a4817680c7 0x1ae59782d91155) (w 0x172037c287082d 0x77c20b405d89d6 0x11e43a9872c80e3 0xe5c27c82b680e7)) (q (w 0x101c063409393f2 0x13cc1ee801f0092 0x1dd4243817702f6 0x1c5a04ac9410d8a) (w 0x17a404b40a19282 0x13cc24183dd0572 0x1cd41b2886e814b 0xbc14180c88157)))) (q (q (q (w 0x2c60d18416815b 0x21c0bc8051083d 0x101c21788f90406 0x1463dc84f301fa) (w 0x241c3aa897302f1 0x21c0a5817c816b 0xc3c0ec85ed075a 0x2e61578a8b05de)) (q (w 0x223a063c3370bc1 0x33638b80c985e2 0xe5a069c43f0801 0x241c1ff80f701fa) (w 0x142052c0a50656 0x10438b4051835e 0x2c2c0ab40418cae 0x6ac0d4825681ab))) (q (q (w 0x29414087d881af 0x112c13c86f50f52 0x36407f832a81b3 0x143c225858904f2) (w 0x10e008804281b3 0x105a004c0091321 0x2cac3c540e184c6 0x79c04c800881c7)) (q (w 0x5e4074807b0013 0x434126409982ee 0x13644478a9f0932 0x79c0a78723019a) (w 0x9a402340cd8132 0x33438b88f5123e 0x11fa023c2470062 0x1c6439186f5085e))))) (q (q (q (q (w 0xd9c0fd40cd885a 0x164c4af837f085e 0x1ac416387230592 0x39e23c814f0f52) (w 0x39c085cb2502f1 0x39e02385710a1a 0x1bfc157843303e5 0x1dd438b872d0efe)) (q (w 0x15c402380e70d8a 0x8b41664047848e 0x13441f98827036e 0x179412f844b029e) (w 0x11c001865508fa 0xe9a023c5710a1a 0x223c0d986b90952 0x10bc061826d09b2))) (q (q (w 0x11e438c8723085a 0x23c06b88250fb2 0x6da061c047082e 0x3f41cb862d09ee) (w 0x112c03b802d038e 0xc32a85e504be 0x23c06b850d0186 0x76a016c047082e)) (q (w 0x17b429b85950426 0xe5c1d68631074e 0x2ab2010c26d0042 0x18341ca83f90046) (w 0x8412b83490b2e 0x52c0a3826d04d6 0x10b44128b990836 0x1c5c396877f085e)))) (q (q (q (w 0x35c016877508fa 0x14340238417011e 0x8600084150ae2 0x1892011c35b107d) (w 0xb61ad87a701d2 0x3dc3aa82790805 0x1ffc368844b0ea6 0x1f6403d80850116)) (q (w 0x1b42023c14f0f4e 0x1f6403d87ff0482 0x9c36840c3829e 0x39e35f87d8804f) (w 0x105a086cb1d0845 0x1102089c24b005a 0x44c394411980f6 0x44c3cd837a8227))) (q (q (w 0x84394871306b6 0x91c01680308227 0x4865a186d0805b 0x44e08987a50519) (w 0x32608981210191 0xd6c23585610b89 0x438b877f0b26 0x26aa064c0c90e5a)) (q (w 0x15b414c857f0a52 0x4dc18183230022 0x592089c1050932 0x2a440b816b11e2) (w 0x41440f8133026e 0x44c2ed806d01b6 0x5fc17b864701b6 0xc32a844b1032))))))))) (q (q (q (q (q (q (q (q (w 0x97c2c9898303c6 0x270c23e85e5029e 0x32401084c701ca 0xac213406d8002) (w 0x9dc374817c8057 0x179412f814f0942 0x131c036802901fe 0x324001865508fa)) (q (w 0x26420b40218042 0x53c0c9406d904a 0x2a401684168153 0x1d841b481a4805b) (w 0x2d1c01689e28153 0x10d2064c021005b 0xd5c1aa804b04fa 0xd441f787d90f4e))) (q (q (w 0x1c2c3cb82af069a 0x3960a7878b0dae 0xde01b84ad0669 0x1b3c3c182f3054a) (w 0x10c401080e50e0e 0x39401186fa81cb 0x840648b47029e 0x462064c02113c6)) (q (w 0x1054286817b0656 0x26c00440e58d62 0x3a40ba800b082e 0x1934358871901ca) (w 0x2943684009887e 0x105c03d80850ffe 0x1434004809902f2 0x263588719082a)))) (q (q (q (w 0x29624c828d05e1 0x8438b80090e3d 0x11c20b40098192 0x3240a784150132) (w 0xd6c35d40478012 0x843bd87430012 0x24d42274009808e 0x32401087070e3e)) (q (w 0xb1c49f40478012 0xa3424c80e70e46 0x32420a850d01b2 0x24fa023c0470012) (w 0x1bfc180830d004e 0x84023877f0ef6 0x260c780090192 0x1e9c03680370ded))) (q (q (w 0x1cb439786b50e52 0x1c32013c70d08f2 0x9e39680270186 0x195439c84a10219) (w 0x11e43aa83f10006 0x1cb401380030caa 0x1ce40108735136a 0x9ba004c0010012)) (q (w 0xfb42064021813e 0x9e21683130bb2 0xde10d83950be5 0x5dc06285950561) (w 0x17641f283a9074e 0x22c04283570ba6 0xc5418c84370876 0x1d843e7800b155e))))) (q (q (q (q (w 0x1032023c75b0d7a 0x10b421783a70952 0x79c19d8b2080db 0x27e07d817a8133) (w 0x15e0bd805702ed 0x15c07d80f5072d 0x35c1f2896480af 0x133a062c1790836)) (q (w 0x32638b87650aae 0x11e0a88825008d 0x9442ee860307ed 0x5e2048c4010122) (w 0x53c00340e5810e 0x42e0a7810a81cf 0x1dfc579814f0309 0xfaa086c72306b6))) (q (q (w 0x136444784a9095a 0x1c642c987170227 0x8c436287be8233 0x17143ab831909c2) (w 0x23d448f895f11f6 0x43408c859306b6 0x7842d8410d8ae2 0x164c3d884a9095a)) (q (w 0x1c8c38f871d0a56 0x19208cc7190d62 0x1c2c134879f15ba 0x2c2c06a88f5082e) (w 0x1dea032c78b0f2e 0x49e3ab87790f62 0x65c0198047082d 0x1bfa019c00900be)))) (q (q (q (w 0x10843ba877b01aa 0x49c25086d10066 0x24032859306b6 0xce08680090232) (w 0x176436880f100a9 0xe5403e8178808f 0x1fc07680eb05fe 0xc4c0dc85d30bee)) (q (w 0xef446f405583ee 0x2b5c0fa86f70a2a 0xf4c1eb86710372 0x128425684b10da2) (w 0xf142d885af0932 0x1f8c27084df06be 0x1cbc35a811d0b8a 0x1cb2032c5930e1a))) (q (q (w 0x1ce42c9872f0226 0x1ca203fc5710066 0x1c9420b83e5104a 0x1bdc02f8197002e) (w 0x15941d083a715ae 0x10dc25484ad0da2 0x1cbc35a866500ca 0x1ec424c8a730e1a)) (q (w 0x164c00487330e6a 0xce03f80330e72 0x34202fc43707fd 0x1f0c06840659002) (w 0xce019800080ff 0x1f62075c4d90321 0x512076c7290316 0x3f4196410d89b2)))))) (q (q (q (q (q (w 0x19241e080770f1e 0x1ee4252844480ef 0x107c0b9808d010e 0x21e001865509a2) (w 0x24a089c18f0065 0x6bc3dc83f501fa 0x21c0018655089a 0x128403b842d11f2)) (q (w 0x1d2203bc0030caa 0x13641904087806a 0x5f4449807b077a 0x131c04386f701fe) (w 0x1ad4396847900ee 0x128400487330e5e 0xc32a81130e72 0xb7c03c40338066))) (q (q (w 0x2b8412c8117129a 0xc0c1a981870b7e 0x9a42b5837f06fa 0x14ec11f886f1176) (w 0x1aa03bc0330ee6 0x2a1c2b58235022a 0x1ae3b9823f1176 0x3c408b88f50cdd)) (q (w 0x105c1818b990b7e 0xa4c2b586d106fe 0x21bc45d806b04d2 0xcc03b853b0ee6) (w 0x1b3c3c1838680d7 0x1de4f187cb0ec2 0x70a03cc27d06fd 0x1dc2188713055e)))) (q (q (q (w 0x1c1a03bc95913c6 0x8e3e5871f0046 0xb6035802d00ed 0x278c5a380e70151) (w 0x1e6184807880ef 0x1da043c08d013d 0x110c434406b80d6 0x5ec3688419073a)) (q (w 0x1de44784990f1e 0xf6422f80171089 0xe7424a85a908b2 0x1b4407e8470811b) (w 0x52403b80e9011a 0x10bc24c8473076a 0x1c7438984d9111e 0x61203bc7190d62))) (q (q (w 0x1dc0a7835b09b2 0x23603580010066 0x91c02a81670cf5 0x1dd436287170ae2) (w 0x1b1c376812280ab 0x15408883ab044e 0x15618182690362 0x12f400b83590929)) (q (w 0x9c33d8103062e 0x9ac0a5814701d2 0x15420b88251372 0xb8c23d84330cae) (w 0x7dc3ac87750d8a 0x5e38b891f11ea 0x1b44028849900b9 0x1de43ba8717002e))))) (q (q (q (q (w 0x23403580330eb2 0x53c07540178002 0x14600b8b47004f 0xffc4e283bf0905) (w 0x6c07b8397074e 0x1f6448384d5009a 0x53c59387f90f4e 0x112c2c48279168e)) (q (w 0x5c03580510da2 0x5e000801713c6 0x1463ce828b0255 0x31202ac0770e2d) (w 0x21c48f808f060a 0x1dd43ac86ff02ae 0x241c003845080bb 0x1e9c3ec814f0036))) (q (q (w 0x1152003c05500ba 0x1c218870708b6 0x12c23440558066 0x1fb407a835506ae) (w 0x1af437d8079107e 0x6c02a875b0ec2 0x1c3d387d9029e 0x1c5a389e30066)) (q (w 0x400b806b0066 0x5e07586d0800f 0x6c202ac4b90769 0x2dfc5ca405d865e) (w 0x1e9c057865711c2 0x2e64053841700d7 0x223c0224077888e 0x392046c499097a)))) (q (q (q (w 0x1dd403680570776 0x15e085877f0d8a 0x1bfc37d810b0de9 0xcf4013804480db) (w 0x110c2c685910b76 0x3a4017808d0926 0x1dc07f86d1011b 0x19ba03bc001055e)) (q (w 0xe5c3268199036a 0x26e4033887f082e 0x23e18e86b10e32 0xf5403480cb08dd) (w 0xf2c19e894b0926 0xcd4368866f0932 0x23c07480ff01de 0x1ac438b8713010e))) (q (q (w 0x2e2034c0770e32 0x28c0a386c5003a 0x1e9c5cc82ef16e2 0x1de157817b02ee) (w 0x1b4401380570eb1 0x143403b80ff01f6 0x50a013c0690002 0x33403383a9012e)) (q (w 0x10bc2168087063a 0x1ac439187170e26 0xbc03480270e32 0x9c017806c804f) (w 0x13d402c8222804f 0xabc3ec858f008a 0x1ec43b8443005e 0x107202bc0e90ffe))))))) (q (q (q (q (q (q (w 0x19340a684d5087a 0x3d404d80570e2e 0x21dc221827901f6 0x5e40ee84f3080e) (w 0x126407487ff00f6 0x9c07f86d1051a 0x7ac27a896c80af 0x38c0bc8b7100ae)) (q (w 0x21dc2218499005e 0x1b443ff807b051a 0x15e01380e901fe 0x1ffc36884a10129) (w 0x5ec0bb807b16e2 0x11202bc057004e 0x1ffc25e807b0076 0x3fc07786d1051a))) (q (q (w 0xeec02f877a8077 0x854181801d165e 0x1c5c36284991516 0x1b442c480d9012a) (w 0x5ec0bb807b0ffe 0x1054286802f0076 0x1bfa02bc057004e 0x1434017805f81b2)) (q (w 0x9c156828d082a 0x1bfa013c057005e 0x9c0004057926a 0x1ec01d817a804f) (w 0x20b2034c3cf0852 0x1b63bf867b0b26 0xaa203bc0590ec9 0x112c10740878ee6)))) (q (q (q (w 0x3fc1de82770912 0x1c5c0528940811f 0x1d940a78b948127 0xe441c683d10416) (w 0x8540e7817f0a46 0x195407f8a8b0606 0xbc01380290006 0x1dec16282aa812b)) (q (w 0x25427a8b510b16 0x2a2c0d481d303a2 0x162407f82af042a 0x9c01480030caa) (w 0x23c0498095805e 0x1954017802901fe 0x23e20b80270006 0x118408d84ed0079))) (q (q (w 0x9dc0d481d10912 0x25410a8a8b077a 0x169c20b80ff06e6 0xc32a808f0b12) (w 0xf601780270052 0xf438b84f11281 0x1954017802901fe 0x10a01ec0270006)) (q (w 0xa241478283025a 0xc0c047c17f0722 0x3fc04ac2af05d6 0xc32a802f0052) (w 0x6240cf80b6812f 0x24a04dc08f067a 0xbc01480ff012a 0x24e01380030caa))))) (q (q (q (q (w 0xc9c021828f0245 0x10e0bf86fd12f2 0x9c04d80930079 0x13dc236403d807a) (w 0xe141c4409384a6 0x162a04ac2690492 0x25404984f7058a 0x74c0e883bb0c5a)) (q (w 0x51c18181ad042a 0xabc24782eb02e2 0xa407f817f0a1a 0x9c0018655005e) (w 0x24e01e8b47007a 0xf40138097168d 0xa9a01ec093082e 0xeec10b83950c5a))) (q (q (w 0x20fc21c834b028e 0x24e0e981a9055e 0x24c13d8171068d 0x23c20b8093812a) (w 0x5fc1758303042a 0xabc001865501fe 0x1434013802f0052 0x126400682f0811f)) (q (w 0xa407f80a0801b 0x8e40068655005e 0x9c001803d011e 0xc0c0bf8092801b) (w 0x85415780ff05d6 0xbc01480030caa 0xf60a781c4804f 0xbbc18181cf04c1)))) (q (q (q (w 0x34000408f85d6 0x25e44bb89d2801b 0x193404ac6c90127 0x25e5ac8239031a) (w 0xa401381d50429 0x9e01780030caa 0x136424c80130da1 0x114a009c88f1686)) (q (w 0x26e2c7858b08ca 0x27e1c985df0a81 0x27a051c0ff07a1 0xabc046401d803a) (w 0x23421f806a811b 0x25e41938b1e80d7 0x2b4035806d033a 0x53c3b287cb001a))) (q (q (w 0x1b8400e821480d7 0x1f2c362806b0da2 0x51c0a5814f048e 0x203200ec02f0f52) (w 0x3ec0eb817b003e 0x7600e800080d7 0x6ac025822b006d 0x6c41f87ed01ea)) (q (w 0xdc00b86fe806f 0xbc123817702f2 0x3dc23880b4802f 0x1c0435686ff002e) (w 0x5e400d80370e0a 0x91c006802f02ee 0x5200bc001003a 0x5d402283030342)))))) (q (q (q (q (q (w 0x2f417786db0cae 0x53c3d987cb1042 0xabc0068417005e 0x6e58785d2802b) (w 0x1dfc21b83f710f1 0x2c3c242401d8f2e 0x185c161808d003a 0x85c12783930db6)) (q (w 0x3ec04286d10356 0x228441f87ed01ea 0x54412817702f2 0x400b8417055e) (w 0x124c5348546802b 0x1bfa00bc3b30c6e 0x543d4802f01d6 0x5437f8121005e))) (q (q (w 0x9c20b4015805e 0x23c147803c803b 0xabc01384170146 0xa432a80ff02fe) (w 0x401780150006 0x9e03b8044802b 0xde148825d02f1 0x53c00a802f004d)) (q (w 0x5ec52082ee804f 0x5414882af004e 0x9e00a80370002 0xde013802f0f51) (w 0xbc15684d9001d 0xdc01386ff02ee 0x9457e400f805e 0x10cc09c86fb0aaa)))) (q (q (q (w 0xa44419837105b6 0x239432587fd00b2 0x3a454c802f1302 0xab40078177005e) (w 0x3401380ad002a 0x13ca007c037005e 0x1634229846108c6 0x85c0fb81b9058a)) (q (w 0x75427d89bb0db6 0x188c04d84fd09ee 0x35c1dd83950c5a 0x53c15780fb02ea) (w 0xbba012c1470296 0x92013c4171042 0x105c0a7802701fe 0x196400d4025855e))) (q (q (w 0xb0c1c582a10cc6 0xf8c12786db0606 0x85c1a98ac702f2 0x1fb441f81ab0432) (w 0x3fc368808d055e 0x3c0128015082e 0x940bb802f001a 0x4006800f005e)) (q (w 0x1ec01586fe8037 0x1ea441281790df6 0xbc007801b082e 0x5fc148808e801f) (w 0xa4001865501fe 0xa4157801d005e 0x400a800f005e 0x3d424583c2801f))))) (q (q (q (q (w 0xbb200ac0ff01f6 0x105c15081d5113a 0x87200dc0ff0c9a 0x26ec0278229072a) (w 0x3d407d817509f6 0x241c21d83a0803b 0xf8c032871708be 0x1ec0428b690f86)) (q (w 0x1c64388801d02f2 0x3438f871d0d62 0xbc37a80ff0da2 0x544064027801e) (w 0x1aac30f40158876 0x1c5a015c4bd002e 0x1c8c00a8037829a 0x1c7435884150056))) (q (q (w 0x1b44074871f001a 0x1bd4077866f01fe 0x3c5a3800f005e 0x193404980c8807b) (w 0x1c8c00a807d009a 0x1c7435884150056 0x3fc36880e90e3e 0x2b437a80ef0cde)) (q (w 0xf40bc8027082e 0x2d1c006802f001e 0xa3c3264015801e 0x5e403d807d04ca) (w 0x10dc1d083e3006e 0x2d7c21d87e708ce 0x1ac438c802b0e46 0x3a4006871f0e3a)))) (q (q (q (w 0x3bc33780ff0da2 0xb9c0e78027082e 0xbc00786f5002a 0x34a00ac00f168e) (w 0x3438e86b103ae 0x91c007802f0dea 0x6d40358722804f 0x1ac421f864d0802)) (q (w 0x1c5c03382470e3a 0x5ec0bb8049082a 0x3c37a800d0e3e 0x5a015c015005e) (w 0x1eac032801780a6 0x10fc447864d0932 0x132418886d10e46 0x9c176802b0cde))) (q (q (w 0x12438f86f50e3a 0x1c4438b8067082a 0x3c0bd807b02ee 0x9e00a800d005e) (w 0x1c8c0328115002d 0x19bc26483110da2 0x18417687c3012a 0x2bc013841703aa)) (q (w 0x1bd438e87110e2e 0x540bd807b0002 0x2d1c006802f001e 0x560078097001e) (w 0xa4402c805b03b9 0x1bd4077866f002a 0x186a00bc00f005e 0x5e44838879010a)))))))) (q (q (q (q (q (q (w 0x5c20b801d0e2e 0x3438e86b1082a 0x3c37a80f501f6 0x216c0944017805e) (w 0x20c32681a112ee 0xa4402c81dd00f6 0x3bc33780150e22 0x5c389802f0dea)) (q (w 0x744124027801e 0x5c3898027082e 0x1bd4006871d0d62 0x9d200bc02f001e) (w 0x5c017817b00f6 0x239c0574027802a 0x9c389887f0c9a 0x9940e782ed0606))) (q (q (w 0x1ec00a86f50522 0xbc007801702f6 0x19340af88dc804f 0x105c0ea8b690102) (w 0x5c0bd807b004e 0x3c37a800d0e3a 0x6a00bc015005e 0x6345ac82390086)) (q (w 0x5c0bf80030caa 0x1bd4006871d002a 0x21a2006c00f005e 0x153c45d400f8896) (w 0x5e1128416802b 0x105a00dc221082d 0x27420b402783ce 0xbe3d584168057)))) (q (q (q (w 0x105a01bc995082d 0x255420b403d9326 0x11640284168087 0x105a026c25b082d) (w 0x4a420b404f8bd6 0x16e0f4841680b3 0x105a030cb11082d 0x5bc20b406785a2)) (q (w 0x1b6215841680d7 0x105a03bc0ab082d 0x91c012407d850a 0x860108416804b) (w 0x105a028c051082d 0x26420b405d80ba 0x20e00186548103 0x23627a8b510001))) (q (q (w 0x2282019c00d0065 0x34a047c00d08f2 0x5242258489003e 0x1b8407f80490e2e) (w 0x1054358871f1142 0xb0200fc2e30a1e 0x1c744dd87c70096 0x13f42c5404b8d62)) (q (w 0xc1402540938a06 0x7241398aaf00f2 0x3438c870d0e3e 0x19422f81c08097) (w 0xd8c326802f0072 0x1ac4573837f023e 0x3438687110e32 0x10fc21b809080f3))))) (q (q (q (q (w 0x5ec0bb80490e2e 0x1c7435882e703ae 0x14a42de4049882a 0xef422185150b1a) (w 0xbbc07484950926 0x223c22f83fc8123 0x10ec21b802f00ca 0x5ec03d89e10e2e)) (q (w 0x12f4024809105ca 0x1e4181830b0cde 0x169c003801f08f6 0x3438687110e32) (w 0x7e38f871d0066 0x164424a83c70a8d 0x12f424984430b1a 0x143c00680ef0ce2))) (q (q (w 0x2a2c07482e3116a 0x344e082af0066 0x1963d3872c8093 0x3bc04884bd0ce1) (w 0x23c287806505ce 0x1ccc01982af05c6 0x12403cc303001a 0xabc0498157003e)) (q (w 0x1e4553401f803e 0x8a024c00d0e66 0xb8c02480239616 0x9441240498096) (w 0x96171800d0e52 0xba200fc049003d 0x126041847d029e 0x1e6006804b8bca)))) (q (q (q (w 0x24c0ab401f803e 0x92c3bd4091855e 0x7c00040959616 0x25e3df80c0803f) (w 0x143c396847901d5 0x34171808f0133 0x27608380c68137 0x19e18580ef00cd)) (q (w 0x234409c819b1451 0x203c19b8107013a 0x274c06f80670cde 0x7bc01b805b0d66) (w 0x26c07587650f5a 0x2c438b888f0932 0xde00f803305c6 0x112c450849b00c5))) (q (q (w 0xf7c01b805b8a1e 0xb8c38c8717111e 0x1ec03f4037882a 0x124c359817b08ae) (w 0x3ac02987c5003a 0x75438886b11466 0x223c24c82f70e3a 0xf7c02d80330e2e)) (q (w 0x103c3268717111e 0xb8c3588719006e 0xbba00ec09b082a 0xc1421c81ab086a) (w 0x27240ea826b04da 0x6447a891f06b6 0x7415780930122 0x160200cc0010136)))))) (q (q (q (w 0x762b583fb009a 0x16ec2df85a10a2d 0xde1d7867b022e 0x19bc34b80f30141) (w 0x1c5a026c2e30a1e 0x1e400c400f801e 0x1c38640198002 0x13640764053801a)) (q (w 0x244006872d08f2 0x34025801900a6 0xc2c0798a8a8097 0x12e025800080b7) (w 0x1c00c8053004a 0xf82012c019001a 0x18c429c83a3074a 0x3e40fe8101072e))) (q (w 0x22451f86db05de 0x1ccc39482af03aa 0x3438686b50e5e 0x64025818f0106) (w 0xcc2d3801f0ae2 0x2400cc001004a 0x9801a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,114),(1,1761313),(2,136903090692231),(3,113262583095328),(4,2031671),(5,34155844045687832680071182),(6,193),(7,63227757674554),(8,98967590600851),(9,50031738748954),(10,136905372786915),(11,11476754478),(12,1884215),(13,11611234350),(14,1085493967926698030),(16,8855369480777396781102),(17,72542264309670275994476576),(19,127005875298350),(20,12214255649),(21,113809051181102),(22,8523323609137885487136),(23,113813211979822),(24,127005874454574),(25,248),(26,113811735502881),(27,616566985203982969198405697560),(28,113809185431598),(29,75264155599117902053376023),(30,7157994304219489812526),(32,79172421238849),(33,132506990256174),(34,1040432130646196270),(35,529868563390961732468733132825),(36,864754354333605921),(38,963853890858991671),(39,13892673582),(40,824257697587249198),(41,13824901152),(42,136905372655817),(43,819733751222681632),(44,8892204440823035707438),(45,4243142985858865881113),(46,136901479964718),(47,64684246482195528599126048),(48,1121528813869735982),(50,864726316786909206),(52,75264155635160451490701344),(53,1121528813870317614),(54,9187564043223428407342),(55,132503030833198),(56,1121523314097201198),(57,864754356548460608),(59,75264155531543570503172142),(60,7717969953),(62,97318389268513),(64,69822624248208380157542446),(65,704545),(67,1121528813870309583),(70,1022367149031120951),(71,47833051226144),(72,4243043903368260337696),(73,7718346802),(74,1080899648656629792),(75,2271857679548204512601178414317602),(76,864791189785149472),(80,517962341498175510),(89,13893132430),(93,13087801377),(97,8523328070404704526368),(103,118761685672083),(104,116561924391106),(106,34760786728476947956293664),(108,64684246482195529471737888),(112,96768432914478),(132,34758831188952601950822447),(134,113808983679035),(138,1121515618656944322),(139,1121515617918664857),(146,1121528813870047385),(158,98967926169768),(202,508956790034489376),(210,508957339790303264),(224,34155844131266122412859426),(229,8892375600152152965314),(252,97311141593120),(255,927847086018789408),(264,128102769434758),(279,9187564033879190380738),(282,9187564043223227007144),(287,136905372786861),(293,409863304178425888),(319,9187582042779671871669),(326,127008090284239),(331,136905372663977),(334,9187518998432672481474),(342,14564114486),(345,569517102945257196904988704902),(351,9187311809207695777850),(359,9187564043226314358990),(361,16617195842199553883638065651339493401),(379,13892722827),(380,96768433111086),(415,1121523315305160857),(416,75264192533143952200892568),(418,8855202846491604951089),(442,16617216136990674028007005909680513058),(444,35738087784496),(448,12886179873),(449,8486326530504804843567),(461,100617461899411),(464,1747451636638908488),(468,1751918947952836614),(474,136905372664009),(476,1035945575932575944),(493,8486466158039662133442),(519,3689641574558494621713),(571,55616380669045303061651592),(572,12885426203),(574,12885639201),(593,517963990765346838),(607,75263491412736369298186390),(608,1121523314298642585),(647,14362787926),(670,1121528813869990061),(676,1080992019110232232),(708,1753189),(722,16443408564),(754,12885377057),(803,864771402066083873),(843,117657945448506),(852,9187564043215508561952),(857,80273610948666),(867,80273610948698),(872,1753174),(874,9187564043215508570144),(881,83568924221463),(889,972895731307700371),(930,1121523862846480534),(953,136905372786883),(960,7084369463005371957271),(987,136904768463029),(1004,50031738748942),(1008,47834259185689),(1020,517963990765748283),(1029,15503745190),(1034,657604719695413361),(1039,1695939),(1047,13893214406),(1076,6107578442),(1095,6107627552),(1100,1121530462130856089),(1146,35738087718944),(1167,35738087784480),(1175,1035947225669820618),(1181,1121515068766748853),(1217,12886147105),(1239,8597218683924583137414),(1241,136905372827849),(1248,131955221332032),(1249,12886081569),(1252,35738087735338),(1257,98967590600762),(1264,16107307066),(1283,136905372278929),(1305,136903627759817),(1342,968375087236792467),(1348,136904768422068),(1360,117657945194519),(1370,127008023109827),(1392,1121530463808970936),(1413,508942495980576800),(1414,96768164479022),(1431,1121528813870317752),(1443,16107814970),(1450,977390528264626263),(1468,6107578427)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387158 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x7e1ad810906f1 0xb2012c37506f9 0x64171800d00d2 0x2d5419f402d8012) (w 0x234396404b80e2 0x1d82031c00d0e1a 0x14fc13f40679616 0x342f2805280d3)) (q (w 0x1c6048808e80a7 0x16ea03fc00d0092 0x274c19b85bf00d2 0x1f8433781170096) (w 0x1c5c14e850f0896 0x6400482e30e22 0x1a655a829c8097 0x1a4287807f0095))) (q (q (w 0x12e00c82e30012 0x2d1c00680911381 0x122044c04b00ff 0x224024c053001a) (w 0x24404c404b8096 0x14e171800d00e2 0x270c025802f13c2 0x12e025800d005e)) (q (w 0x1ce00684d900e5 0x12e025804900fd 0x1c3438b802d01b1 0x6428682e3001a) (w 0x3401d8064805b 0x8c004801905c6 0x8e20a802d05c6 0xabc04980d50ef5)))) (q (q (q (w 0x247c24f8024805b 0x13641ad84f30936 0x8e03c8022804b 0x85c1368305012d) (w 0x23d400f84d90d9e 0xb4585842d1392 0x2d1c4e082af00ce 0x1e400fc023001a)) (q (w 0xcfc15f402d8096 0x8bc0268117165e 0x240168773010e 0x1c4287403b8032) (w 0x640168009010e 0x1844e1803b05c6 0x240168019001a 0x223c24c806a8097))) (q (q (w 0x64004802d0e2e 0x24403b81fe809b 0x15c40048019001a 0x136026804b005a) (w 0x1340018015059d 0x2400c802d0096 0xcfc19b8234802b 0x12e3b98117165e)) (q (w 0x1cb433887810945 0x19f43338024809b 0x12c026805b0cf6 0x21c117803b0a1e) (w 0xb43b982e3001a 0x9600a80190012 0x2cbc11a83370681 0x1cb44478499052e))))) (q (q (q (q (w 0xafc337403b8a76 0x12641698297165e 0x1b54279836306ce 0x1c6438b871309b2) (w 0x9401d86a90d62 0x2400c82e3001a 0x260a00ac015005a 0xc3b9822f0096)) (q (w 0xb3c0c78062804b 0x540018083004a 0x2400c800d005a 0xbc03480d8802b) (w 0x1434171871713c2 0x14c20a80090032 0x64004823f0046 0x7c03f4025802a))) (q (q (w 0x64004823f004a 0xe4070401f802a 0x3400d89c300fa 0x8a012c01f002a) (w 0x640048025047e 0x12400f4009802a 0x1a004c0010012 0x65437f4007801a)) (q (w 0x3437b86f50e0e 0x11e400940158012 0x4e006870d0e5a 0xc9415a8a7d0d2d) (w 0x223c01c80510736 0x1438b89e10d66 0x6c1a2837e8033 0x2a2402880110606)))) (q (q (q (w 0x2cc01e810f0e8a 0x1043bd401f800a 0x8e03d80390fb2 0x13c5198549003d) (w 0x137c15e81c0803f 0x10447a81a500a2 0xfc43fc877b0d8a 0x7c3688589084e)) (q (w 0x17400980190046 0x400a8033009e 0xe440a8020802b 0xa3402f40198056) (w 0x143420a8009055a 0xc94040401f802a 0x1145868017027a 0x5e013880b00ba))) (q (q (w 0x4400d81f905f1 0xc9401880270032 0x5c01580810606 0x9c405805d000a) (w 0x40198015003e 0xe41cd80508023 0xd44e189830c8e 0x56014800d009e)) (q (w 0x1b8a008c0090022 0x1bfa00bc17b0fb2 0x6600486f5021a 0x6200dc44b16f1) (w 0x2400cc6f500ae 0x45449d80d0803f 0x1a5c279402180aa 0x8402786b30736)))))) (q (q (q (q (q (w 0x740028059064a 0x1c5c26c871100ba 0x342011c01f0022 0x9602a81150de6) (w 0x10c34b839b13a5 0x1c5c26c855109e6 0x24bc1da83da804f 0xac3598025004e)) (q (w 0x7400287110046 0x7c008803300ba 0x16fc23a80d08047 0x15444d789b30b72) (w 0x1641928021084e 0x8600e80050166 0x1401287d90d8d 0x1d0a013c02b00f6))) (q (q (w 0x9c008402d8fb2 0x37409c4027803e 0x41454485a50422 0xcc408b88990736) (w 0x1400d86c7002e 0x7401680270da2 0x84015803900f6 0x4400f803300ba)) (q (w 0x14f200bc0010046 0x1b402e823500de 0x7c00b80110066 0x62008c009002a) (w 0xe82004c0090052 0x2fc43483a908c2 0xbdc21386b307e2 0x1c64358888f07be)))) (q (q (q (w 0x193403d808b010a 0x1c5c207800b086e 0x1ac438c870d0e3e 0xcc0048005001a) (w 0x254008400b8022 0x342005c00b0026 0x12fc01f82b3105e 0x191c082847701b6)) (q (w 0xc0bf800505ee 0xcc44e180bb0702 0x63c03940039306 0x56006808308fa) (w 0xe0a005c0010016 0x5e002810f019e 0x1b441dc83f1001d 0xed417b86b3002e))) (q (q (w 0x223c20784990c9a 0x1ac438c870d0e2e 0x440048005001a 0x11a007c0330016) (w 0x171401280370b32 0x15ac2b680d10b92 0x160436385430ac2 0xc0c32b82f70b06)) (q (w 0x9ac13686c50eea 0x92c1bd826904e2 0x207c004800511ea 0xd6c019800b0022) (w 0x3e0078013000b 0x1b4455086970141 0x30c002872c8023 0x3400481250022))))) (q (q (w 0xcc005800f010e 0x1edc0b640058002 0x12c11a82df00ea 0x13045978ae10396) (w 0x281c001853b047e 0x260c1c089c30662 0x2c40f8009001a 0x1c002817f0066)) (q (w 0x80150026 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h40 h48 h55 h59 h61 h62 h79 h95 h112 h117 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u53 := (R u117 Z2700 117)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2387158 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z998 82),(R u40 (R u34 Z1906 34) 40),Z3632⟩,⟨(R u15 Z308 15),Z1205,Z2185,Z3934⟩,⟨Z532,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z4042⟩,⟨(R u15 Z779 15),Z1643,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4142⟩⟩,⟨⟨(R u1 Z102 1),(R u117 Z1053 117),Z1997,Z3703⟩,⟨(R Z347 u79 79),Z1228,(R u48 Z2229 48),Z3955⟩,⟨Z593,Z1421,(R (R Z2642 u119 119) u123 123),(R (R Z4062 u93 93) u121 121)⟩,⟨Z820,(R u98 (R u65 Z1695 65) 98),Z3007,Z820⟩⟩,⟨⟨Z186,(R u82 Z1119 82),(R u40 Z2034 40),Z3868⟩,⟨(R u1 Z411 1),(R u18 Z1293 18),Z2269,Z3995⟩,⟨(R u15 Z621 15),Z1441,Z2682,(R Z4083 u109 109)⟩,⟨(R u82 Z906 82),Z1763,(R u62 Z3196 62),(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1177 u95 95) u119 119),(R u34 Z2119 34),(R Z3915 u121 121)⟩,⟨Z497,Z1337,(R u62 (R u48 Z2343 48) 62),Z4021⟩,⟨Z717,(R u62 Z1510 62),Z2753,Z4110⟩,⟨Z951,(R u40 (R u34 Z1811 34) 40),Z3424,Z951⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1008 82),(R u40 (R u34 Z1917 34) 40),Z3639⟩,⟨Z316,Z1213,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3941⟩,⟨Z546,Z1399,(R u98 (R u82 Z2586 82) 98),(R Z4047 u121 121)⟩,⟨(R u48 (R u15 Z784 15) 48),(R Z1653 u95 95),(R (R (R Z2933 u59 59) u61 61) u185 185),(R Z4148 u121 121)⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1077 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3769⟩,⟨Z380,Z1235,(R u48 Z2235 48),Z3981⟩,⟨Z599,Z1426,Z2647,Z4067⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R Z1729 u2 2) 34),Z3085,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1130,Z2070,Z3900⟩,⟨(R u65 Z440 65),(R u18 Z1306 18),Z2283,Z4003⟩,⟨(R u15 Z631 15),Z1464,Z2696,Z4092⟩,⟨(R u82 Z912 82),Z1779,(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),(R u82 Z912 82)⟩⟩,⟨⟨Z276,Z1182,(R u34 Z2134 34),Z3921⟩,⟨Z512,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z2379 u109 109) u112 112) u126 126),Z4026⟩,⟨Z721,(R u62 Z1516 62),(R Z2776 u53 53),Z4116⟩,⟨Z963,(R u98 Z1839 98),Z3495,Z963⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1012 82),(R u98 Z1948 98),Z3651⟩,⟨Z323,Z1217,(R (R Z2217 u111 111) u123 123),Z3946⟩,⟨Z558,Z1404,(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z4052 u93 93)⟩,⟨(R u48 Z790 48),(R (R Z1657 u95 95) u128 128),Z2965,(R Z4155 u121 121)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1089 18),(R u48 (R u40 Z2019 40) 48),Z3800⟩,⟨Z391,Z1254,(R u48 Z2242 48),(R Z3985 u93 93)⟩,⟨Z607,Z1430,Z2656,Z4072⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1735 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2083,Z3905⟩,⟨(R u65 Z447 65),(R u82 Z1322 82),(R (R (R Z2302 u47 47) u61 61) u173 173),Z4010⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R (R (R Z1473 u31 31) u61 61) u157 157),(R u125 (R u117 Z2734 117) 125),(R Z4098 u121 121)⟩,⟨Z922,Z1790,Z3321,Z922⟩⟩,⟨⟨Z283,Z1190,(R u98 Z2152 98),Z3925⟩,⟨(R u15 Z519 15),Z1370,(R u48 (R u40 Z2453 40) 48),(R Z4031 u121 121)⟩,⟨(R u15 Z726 15),(R (R Z1551 u93 93) u126 126),Z2859,(R Z4121 u121 121)⟩,⟨Z970,Z1852,Z3521,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1037,(R u40 Z1962 40),Z3668⟩,⟨Z333,Z1224,Z2223,Z3950⟩,⟨Z565,Z1412,Z2623,(R Z4057 u93 93)⟩,⟨(R u48 Z796 48),(R u34 (R u1 Z1669 1) 34),(R u62 Z2972 62),(R Z4165 u121 121)⟩⟩,⟨⟨Z175,(R u82 Z1109 82),(R u48 (R u40 Z2026 40) 48),Z3848⟩,⟨(R Z403 u104 104),(R (R Z1286 u93 93) u121 121),Z2257,Z3990⟩,⟨Z615,Z1437,Z2673,Z4077⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1742 98),(R (R Z3119 u123 123) u128 128),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1156,(R (R Z2111 u109 109) u121 121),Z3910⟩,⟨Z459,(R u82 Z1329 82),(R u62 (R u48 Z2332 48) 62),Z4014⟩,⟨Z703,Z1503,(R u125 (R u117 Z2744 117) 125),(R Z4104 u109 109)⟩,⟨Z940,Z1795,Z3328,Z940⟩⟩,⟨⟨(R Z296 u66 66),Z1197,(R u98 Z2161 98),Z3929⟩,⟨Z528,(R (R Z1389 u95 95) u123 123),(R Z2513 u53 53),Z4037⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z4127 u109 109)⟩,⟨(R u18 Z982 18),(R Z1877 u53 53),Z3560,(R u18 Z982 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z999 82),(R u34 Z1910 34),Z3633⟩,⟨(R u15 Z309 15),Z1210,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3936⟩,⟨Z536,Z1394,(R u34 (R u18 Z2561 18) 34),Z4043⟩,⟨(R u48 (R u15 Z781 15) 48),Z1644,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4145⟩⟩,⟨⟨(R u1 Z103 1),(R u117 Z1059 117),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3706⟩,⟨(R Z348 u79 79),Z1230,(R u48 Z2230 48),Z3957⟩,⟨Z594,Z1423,(R Z2643 u119 119),(R Z4063 u93 93)⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1719 34),(R (R Z3012 u121 121) u126 126),(R (R Z825 u79 79) u112 112)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1120 82),Z2064,Z3895⟩,⟨(R u1 Z417 1),(R u18 Z1299 18),(R Z2270 u112 112),Z3996⟩,⟨(R u15 Z622 15),Z1442,Z2690,(R Z4084 u109 109)⟩,⟨(R u82 Z907 82),Z1768,(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1179 u95 95) u119 119),(R u34 Z2122 34),Z3916⟩,⟨Z498,Z1341,(R u62 (R u48 Z2345 48) 62),Z4022⟩,⟨Z718,(R u62 Z1513 62),(R u62 Z2767 62),(R Z4111 u121 121)⟩,⟨Z952,(R u98 Z1827 98),Z3488,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1009 82),(R u98 Z1936 98),Z3641⟩,⟨(R u15 Z317 15),Z1214,Z2200,Z3942⟩,⟨Z547,Z1400,(R u98 (R u82 Z2587 82) 98),Z4048⟩,⟨(R u15 Z785 15),(R (R Z1654 u95 95) u128 128),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4149⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1081 18),(R (R Z2010 u111 111) u119 119),Z3773⟩,⟨Z382,Z1236,(R u48 Z2236 48),Z3982⟩,⟨Z600,Z1427,Z2652,Z4068⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1730 98),Z3087,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1132,Z2076,Z3901⟩,⟨(R u65 Z441 65),(R Z1311 u154 154),(R (R (R Z2297 u47 47) u61 61) u173 173),Z4005⟩,⟨(R u15 Z632 15),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2697,Z4095⟩,⟨(R u82 Z914 82),Z1780,Z3317,(R u82 Z914 82)⟩⟩,⟨⟨Z277,Z1184,(R u98 Z2145 98),Z3922⟩,⟨(R u15 Z513 15),(R (R (R Z1364 u31 31) u59 59) u155 155),(R u48 (R u40 Z2446 40) 48),Z4027⟩,⟨Z722,Z1538,(R u117 Z2782 117),Z4117⟩,⟨Z964,(R u98 Z1840 98),Z3496,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1021,(R Z1955 u104 104),Z3661⟩,⟨Z329,Z1218,(R (R Z2219 u111 111) u123 123),Z3947⟩,⟨(R Z559 u79 79),Z1406,(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z4053 u93 93)⟩,⟨(R u48 Z792 48),(R u34 (R u1 Z1663 1) 34),(R u62 Z2966 62),Z4156⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1094 18),(R u48 (R u40 Z2020 40) 48),Z3813⟩,⟨Z400,Z1259,Z2247,(R Z3986 u93 93)⟩,⟨Z612,Z1432,Z2664,Z4073⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1736 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2086,Z3906⟩,⟨(R u65 Z449 65),(R u82 Z1323 82),Z2329,(R Z4011 u121 121)⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),Z1500,(R u125 (R u117 Z2735 117) 125),Z4099⟩,⟨Z934,Z1791,Z3323,Z934⟩⟩,⟨⟨Z287,Z1191,(R u98 Z2154 98),Z3926⟩,⟨Z522,Z1375,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z4032⟩,⟨(R u15 Z729 15),Z1606,(R u40 Z2871 40),Z4122⟩,⟨(R u18 Z971 18),Z1854,Z3524,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1046 u53 53),(R u40 Z1965 40),Z3670⟩,⟨Z336,Z1225,(R u48 Z2224 48),(R Z3951 u109 109)⟩,⟨Z584,Z1413,Z2624,(R Z4058 u93 93)⟩,⟨Z814,(R u98 (R u65 Z1689 65) 98),(R u62 Z2977 62),Z814⟩⟩,⟨⟨Z176,(R u82 Z1113 82),(R u48 (R u40 Z2028 40) 48),Z3849⟩,⟨(R Z404 u104 104),(R (R Z1287 u93 93) u121 121),Z2258,Z3992⟩,⟨Z616,Z1438,Z2678,Z4080⟩,⟨(R u82 Z901 82),(R u98 (R Z1745 u66 66) 98),(R (R Z3120 u123 123) u128 128),(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1158,(R Z2112 u109 109),Z3911⟩,⟨Z486,(R u82 Z1331 82),(R u48 Z2333 48),(R Z4018 u93 93)⟩,⟨Z707,(R u62 Z1504 62),(R u117 Z2745 117),Z4106⟩,⟨Z941,Z1796,Z3382,Z941⟩⟩,⟨⟨Z300,Z1199,Z2170,(R Z3930 u109 109)⟩,⟨(R u15 Z529 15),(R (R Z1390 u95 95) u123 123),(R Z2538 u121 121),Z4038⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4129 u109 109)⟩,⟨(R u18 Z983 18),(R u117 Z1881 117),Z3582,(R u18 Z983 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1000 82),(R u34 Z1911 34),Z3635⟩,⟨(R u15 Z314 15),Z1211,(R (R (R Z2193 u47 47) u59 59) u171 171),(R Z3937 u121 121)⟩,⟨Z541,Z1395,(R u98 (R u82 Z2577 82) 98),Z4044⟩,⟨(R u15 Z782 15),Z1646,Z2922,Z4146⟩⟩,⟨⟨(R u65 Z117 65),(R u117 Z1065 117),(R (R Z2006 u104 104) u111 111),Z3726⟩,⟨(R Z352 u79 79),Z1231,Z2231,(R Z3958 u121 121)⟩,⟨Z595,Z1424,(R (R Z2645 u119 119) u123 123),Z4065⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 Z1720 34),(R (R Z3016 u121 121) u126 126),(R (R Z828 u79 79) u112 112)⟩⟩,⟨⟨(R Z191 u66 66),Z1126,Z2065,Z3896⟩,⟨(R u1 Z421 1),(R u18 Z1303 18),(R Z2271 u112 112),(R Z3997 u109 109)⟩,⟨Z628,Z1446,Z2691,Z4089⟩,⟨(R u82 Z909 82),Z1769,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),(R u82 Z909 82)⟩⟩,⟨⟨Z244,(R (R Z1180 u95 95) u119 119),(R u34 Z2125 34),Z3918⟩,⟨(R Z509 u66 66),Z1344,(R (R (R Z2376 u109 109) u112 112) u126 126),Z4023⟩,⟨Z719,Z1514,(R u62 Z2768 62),Z4112⟩,⟨Z960,(R u98 Z1828 98),Z3489,Z960⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1010 82),(R u98 Z1937 98),Z3642⟩,⟨(R u15 Z318 15),Z1215,Z2205,Z3944⟩,⟨Z548,Z1401,Z2594,(R Z4050 u93 93)⟩,⟨(R u48 (R u15 Z786 15) 48),(R (R Z1655 u95 95) u128 128),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4150⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1083 18),(R u48 (R u40 Z2013 40) 48),Z3774⟩,⟨Z385,Z1247,(R u48 Z2240 48),Z3983⟩,⟨Z605,Z1428,Z2654,(R Z4069 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1731 98),Z3091,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1135,Z2077,(R Z3902 u93 93)⟩,⟨(R u65 Z443 65),(R u82 Z1316 82),(R (R (R Z2299 u47 47) u61 61) u173 173),Z4006⟩,⟨(R u15 Z633 15),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2699,Z4096⟩,⟨(R u82 (R Z916 u66 66) 82),Z1781,Z3318,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z281,Z1187,(R u98 Z2148 98),Z3923⟩,⟨(R u15 Z517 15),(R (R (R Z1366 u31 31) u59 59) u155 155),(R u48 Z2448 48),Z4028⟩,⟨Z723,Z1540,(R u117 Z2783 117),Z4118⟩,⟨Z966,(R u98 Z1841 98),Z3500,Z966⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1023,Z1958,Z3663⟩,⟨Z330,Z1222,(R (R Z2221 u111 111) u123 123),Z3948⟩,⟨(R Z560 u79 79),Z1407,(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z4054 u93 93)⟩,⟨(R u48 Z793 48),(R u34 (R u1 Z1666 1) 34),Z2968,(R Z4162 u121 121)⟩⟩,⟨⟨Z139,(R u82 Z1103 82),(R u40 Z2021 40),Z3816⟩,⟨(R Z401 u104 104),Z1264,Z2252,Z3987⟩,⟨Z613,Z1433,Z2665,Z4075⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1737 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2088,Z3907⟩,⟨(R u65 Z450 65),(R u82 Z1325 82),(R u48 Z2330 48),(R Z4012 u121 121)⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),Z1501,(R u117 Z2736 117),Z4100⟩,⟨Z935,Z1792,Z3325,Z935⟩⟩,⟨⟨Z288,Z1192,(R u98 Z2157 98),Z3927⟩,⟨(R u15 Z524 15),Z1381,Z2488,(R Z4034 u93 93)⟩,⟨(R u15 Z735 15),Z1617,(R u40 Z2875 40),(R Z4125 u109 109)⟩,⟨(R u18 Z972 18),Z1867,Z3545,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1048 u53 53),Z1971,Z3691⟩,⟨Z342,Z1226,Z2226,Z3953⟩,⟨(R Z588 u140 140),Z1415,Z2630,(R Z4059 u93 93)⟩,⟨Z815,(R u98 (R u65 Z1692 65) 98),(R u62 Z2978 62),Z815⟩⟩,⟨⟨Z184,(R u82 Z1114 82),(R u48 (R u40 Z2029 40) 48),Z3854⟩,⟨(R Z405 u104 104),Z1288,Z2259,Z3993⟩,⟨Z617,Z1439,Z2680,Z4081⟩,⟨(R u82 Z902 82),Z1746,(R Z3121 u123 123),(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1161,(R (R Z2115 u109 109) u121 121),Z3912⟩,⟨Z489,(R u82 Z1332 82),(R u62 Z2339 62),Z4019⟩,⟨Z714,(R u62 Z1507 62),(R u125 (R u117 Z2746 117) 125),Z4107⟩,⟨Z948,(R u40 (R u34 Z1800 34) 40),Z3384,Z948⟩⟩,⟨⟨(R u15 Z302 15),Z1200,Z2174,Z3932⟩,⟨(R u15 Z530 15),(R Z1391 u123 123),(R u34 (R u18 Z2551 18) 34),Z4039⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R Z2907 u119 119) u128 128),(R (R Z4130 u109 109) u121 121)⟩,⟨(R u18 Z985 18),Z1882,Z3585,(R u18 Z985 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1007 82),(R u40 (R u34 Z1916 34) 40),Z3637⟩,⟨(R u15 Z315 15),Z1212,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3938⟩,⟨Z542,Z1398,(R u98 (R u82 Z2583 82) 98),Z4046⟩,⟨(R u15 Z783 15),Z1649,Z2932,(R Z4147 u121 121)⟩⟩,⟨⟨(R u65 Z118 65),Z1076,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3756⟩,⟨Z353,Z1234,Z2233,Z3959⟩,⟨Z598,Z1425,(R (R Z2646 u119 119) u123 123),Z4066⟩,⟨Z830,(R u34 Z1723 34),Z3071,Z830⟩⟩,⟨⟨Z194,Z1129,Z2067,Z3899⟩,⟨(R u1 Z424 1),(R u18 Z1305 18),(R Z2275 u112 112),(R Z3998 u109 109)⟩,⟨(R u15 Z630 15),Z1455,Z2692,Z4090⟩,⟨(R u82 Z910 82),Z1777,(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),(R u82 Z910 82)⟩⟩,⟨⟨Z275,(R (R Z1181 u95 95) u119 119),(R u34 Z2131 34),Z3920⟩,⟨(R Z510 u66 66),Z1349,(R (R (R Z2378 u109 109) u112 112) u126 126),(R Z4024 u109 109)⟩,⟨Z720,(R u62 Z1515 62),(R u62 Z2773 62),(R Z4114 u109 109)⟩,⟨Z961,(R u98 Z1829 98),Z3491,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1011 82),(R u98 Z1938 98),Z3644⟩,⟨(R u15 Z320 15),Z1216,Z2211,(R Z3945 u93 93)⟩,⟨Z554,Z1403,Z2598,(R Z4051 u93 93)⟩,⟨(R u48 (R u15 Z787 15) 48),(R (R Z1656 u95 95) u128 128),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4154⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1087 18),(R u48 (R u40 Z2016 40) 48),Z3794⟩,⟨Z387,Z1248,(R u48 Z2241 48),Z3984⟩,⟨Z606,Z1429,Z2655,Z4071⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1732 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1141,Z2080,Z3903⟩,⟨(R u65 Z446 65),(R u82 Z1319 82),(R (R (R Z2300 u47 47) u61 61) u173 173),Z4009⟩,⟨(R u15 Z634 15),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u125 (R u117 Z2731 117) 125),(R Z4097 u121 121)⟩,⟨Z917,Z1789,Z3319,Z917⟩⟩,⟨⟨Z282,Z1189,(R u98 Z2151 98),(R Z3924 u93 93)⟩,⟨(R u15 Z518 15),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u48 (R u40 Z2450 40) 48),Z4030⟩,⟨(R u15 Z725 15),(R (R Z1548 u93 93) u126 126),Z2795,Z4120⟩,⟨Z967,(R Z1850 u104 104),Z3517,Z967⟩⟩⟩,⟨⟨⟨Z88,Z1025,(R u40 Z1959 40),Z3665⟩,⟨Z332,Z1223,(R (R Z2222 u111 111) u123 123),Z3949⟩,⟨(R Z564 u79 79),Z1411,(R (R (R Z2620 u55 55) u59 59) u179 179),(R (R Z4055 u93 93) u109 109)⟩,⟨(R u48 Z795 48),(R u34 (R u1 Z1668 1) 34),Z2969,Z4163⟩⟩,⟨⟨Z172,(R u82 Z1107 82),(R u48 (R u40 Z2025 40) 48),Z3823⟩,⟨(R Z402 u104 104),(R Z1282 u93 93),Z2253,Z3988⟩,⟨Z614,Z1436,Z2670,(R Z4076 u121 121)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1739 98),(R (R Z3118 u123 123) u128 128),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2094,(R Z3908 u109 109)⟩,⟨(R u65 Z452 65),(R u82 Z1328 82),(R u48 Z2331 48),Z4013⟩,⟨(R Z694 u142 142),Z1502,(R u125 (R u117 Z2743 117) 125),Z4103⟩,⟨Z937,Z1794,Z3327,Z937⟩⟩,⟨⟨Z293,Z1196,(R u98 Z2160 98),Z3928⟩,⟨(R u15 Z525 15),(R Z1388 u95 95),(R Z2511 u53 53),Z4035⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z1618,(R u40 Z2878 40),(R Z4126 u109 109)⟩,⟨(R u18 Z981 18),(R Z1875 u53 53),Z3546,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1052,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3697⟩,⟨Z345,Z1227,(R u48 Z2228 48),Z3954⟩,⟨(R Z590 u140 140),Z1420,(R (R Z2641 u119 119) u123 123),(R Z4061 u93 93)⟩,⟨Z817,(R u98 (R u65 Z1694 65) 98),Z2989,Z817⟩⟩,⟨⟨Z185,(R u82 Z1115 82),(R u48 (R u40 Z2031 40) 48),Z3866⟩,⟨Z406,(R u18 Z1290 18),Z2265,Z3994⟩,⟨Z618,Z1440,Z2681,Z4082⟩,⟨(R u82 Z903 82),Z1754,(R (R Z3122 u123 123) u128 128),(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1176 u95 95),Z2117,Z3914⟩,⟨Z491,(R u82 Z1334 82),(R u62 (R u48 Z2341 48) 62),Z4020⟩,⟨Z716,(R u62 Z1509 62),(R (R u117 Z2749 117) u119 119),Z4108⟩,⟨Z950,(R u40 (R u34 Z1810 34) 40),Z3385,Z950⟩⟩,⟨⟨(R u15 Z305 15),Z1202,Z2179,Z3933⟩,⟨(R u15 Z531 15),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),(R Z4040 u109 109)⟩,⟨Z777,(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R Z2908 u104 104) u119 119),(R Z4131 u109 109)⟩,⟨(R u82 Z997 82),(R u117 Z1894 117),Z3613,(R u82 Z997 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
