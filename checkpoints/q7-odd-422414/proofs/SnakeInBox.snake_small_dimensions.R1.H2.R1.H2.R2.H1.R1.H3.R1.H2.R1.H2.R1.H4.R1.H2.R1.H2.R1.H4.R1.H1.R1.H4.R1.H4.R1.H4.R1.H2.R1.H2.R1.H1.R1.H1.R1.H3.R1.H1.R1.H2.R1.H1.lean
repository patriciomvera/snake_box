import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13825851470) (lf 90119) (lf 90119)) (lf 11879686315) (lf 102157552558725185994768402) (lf 1711436585126035516)) (node (node (lf 113810124955783) (lf 16241279077) (lf 113810124955783) (lf 113810124955783)) (lf 12148170901) (lf 120960977617050) (lf 3440955)) (node (lf 50029725442067) (lf 68723570860085) (lf 1908841) (lf 3211625)) (node (lf 319523) (lf 7047159881) (lf 1990771) (lf 119856968712216))) (node (node (node (lf 4765048839) (lf 126456051843126) (lf 4765048839) (lf 4765048839)) (lf 11745452175) (lf 6241820693) (lf 3326211)) (node (node (lf 5570256915) (lf 138554706460786) (lf 5570256915) (lf 5570256915)) (lf 1396146124410372118) (lf 139103053766869) (lf 3342661)) (node (lf 120407194820755) (lf 1532087) (lf 1080992019110232232) (lf 3391859)) (node (lf 1368103) (lf 99739700883462732043010058) (lf 2007157) (lf 126454307012636))) (node (node (node (lf 5033287691) (lf 704579) (lf 5033287691) (lf 5033287691)) (lf 797232803100295312) (lf 12617996333166656798742) (lf 3522845)) (node (lf 99516339658901) (lf 8120639541) (lf 761889) (lf 3277139)) (node (lf 8117414157133615890572) (lf 614467) (lf 1941613) (lf 3375485)) (node (lf 3825541159) (lf 1695823) (lf 134706483601589) (lf 126454441230366))) (node (node (node (lf 1171471) (lf 15435874390) (lf 1171471) (lf 1171471)) (lf 133602945163411) (lf 136903761928345) (lf 3162411)) (node (lf 100615582834835) (lf 1414163272302936090) (lf 1892455) (lf 3277149)) (node (lf 2214846493) (lf 56630687883271) (lf 131957302050988) (lf 11678122000)) (node (lf 10994520700901422022666) (lf 647185) (lf 1693419987324829752) (lf 14630469667)))) (node (node (node (node (lf 1204359) (lf 15436464230) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 120410819158163) (lf 139104597409980)) (node (node (lf 1187857) (lf 131956831289446) (lf 1187857) (lf 1187857)) (lf 16443187381) (lf 1810525) (lf 3350935)) (node (lf 32437673615371) (lf 8389107765) (lf 66528037642281) (lf 3359083)) (node (lf 1368227) (lf 15638143177) (lf 63228563054643) (lf 133051108442136))) (node (node (node (lf 11208351879) (lf 136351656640566) (lf 11208351879) (lf 11208351879)) (lf 7583703085) (lf 14295916693) (lf 3514795)) (node (lf 10403111059) (lf 12282388647) (lf 138553297944788) (lf 3342663)) (node (lf 120409073868939) (lf 1499295) (lf 1630362445917470794) (lf 3178869)) (node (lf 10847144904496058220550) (lf 129206509461643) (lf 68727329415253) (lf 136349911810076))) (node (node (node (lf 10403029131) (lf 16643981379) (lf 10403029131) (lf 10403029131)) (lf 63225878454323) (lf 66526426882133) (lf 3490079)) (node (lf 30238650343447) (lf 136901614297269) (lf 63229100089443) (lf 3424599)) (node (lf 17044242358287) (lf 696393) (lf 68726792478797) (lf 3539325)) (node (lf 7046897705) (lf 43435743043599) (lf 139104664330421) (lf 136350046027806))) (node (node (node (lf 43432789794827) (lf 16643981398) (lf 43432789794827) (lf 43432789794827)) (lf 8929061900174174208146) (lf 136354006106264) (lf 3244337)) (node (lf 31338296188951) (lf 103916399648939) (lf 1612345848116297798) (lf 3440993)) (node (lf 2214846481) (lf 113812943986823) (lf 7584194665) (lf 9664503824)) (node (lf 129204361715851) (lf 925769) (lf 136905574121656) (lf 15704809578)))) (node (node (node (node (lf 1335443) (lf 16644423800) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 133055135768722) (lf 3129438)) (node (node (lf 792721505079378060) (lf 131957099724906) (lf 792721505079378060) (lf 792721505079378060)) (lf 9002857885867424759956) (lf 6241869853) (lf 3506497)) (node (lf 85231410240267290920763402) (lf 95509714816837451367415836) (lf 132506789404873) (lf 3244397)) (node (lf 434217) (lf 1663051) (lf 1666395090623021106) (lf 10469269532))) (node (node (node (lf 13356032135) (lf 119859250413626) (lf 13356032135) (lf 13356032135)) (lf 11216124826914660876304) (lf 16443416725) (lf 3244303)) (node (lf 14161240211) (lf 3825655861) (lf 778271) (lf 3342667)) (node (lf 85837127663781805736280084) (lf 4094107681) (lf 130307900334283) (lf 3252619)) (node (lf 127005875364007) (lf 128657491845258) (lf 112434528969722038816768052) (lf 11678236702))) (node (node (node (lf 11476787339) (lf 126457662455886) (lf 11476787339) (lf 11476787339)) (lf 63225878437907) (lf 66526426882121) (lf 3227941)) (node (lf 47830836371475) (lf 136901614182553) (lf 133606435250403) (lf 3293529)) (node (lf 10551960966121102950414) (lf 1630279) (lf 62129722466349) (lf 3441023)) (node (lf 15637749927) (lf 13893189774) (lf 1135043461982617780) (lf 12214255651))) (node (node (node (lf 113809185431691) (lf 128657491050586) (lf 113809185431691) (lf 113809185431691)) (lf 4094074931) (lf 12765570287955625001034) (lf 3326259)) (node (lf 7969822190145161576596) (lf 102816351084699) (lf 128108608643271) (lf 3162467)) (node (lf 270365) (lf 126457260597382) (lf 1657386792527921200) (lf 138548129792016)) (node (lf 1417261) (lf 1728595) (lf 1121530463204868280) (lf 16241680498)))) (node (node (node (node (lf 2617368583) (lf 113261912113206) (lf 2617368583) (lf 2617368583)) (lf 11879702695) (lf 7852433491) (lf 3227907)) (node (node (lf 1812127763) (lf 133057014022256) (lf 1812127763) (lf 1812127763)) (lf 11437233557518980268054) (lf 8389369933) (lf 3195205)) (node (lf 102814874558611) (lf 139100905971869) (lf 136905372803273) (lf 3375473)) (node (lf 1417385) (lf 58829979639883) (lf 134156727894226) (lf 113260167282716))) (node (node (node (lf 1138699) (lf 131953878499386) (lf 1138699) (lf 1138699)) (lf 132503030849705) (lf 48934106488855) (lf 3277083)) (node (lf 46731190542357) (lf 8120639543) (lf 6376054863) (lf 3211601)) (node (lf 8117288054694580748428) (lf 175925887434784) (lf 129758144512170) (lf 3449251)) (node (lf 8486285992611741450374) (lf 761933) (lf 136905641320661) (lf 113260301500446))) (node (node (node (lf 13624500363) (lf 136353267253326) (lf 13624500363) (lf 13624500363)) (lf 133602945179827) (lf 5973286937) (lf 3162407)) (node (lf 47832447049751) (lf 33539064422427) (lf 827491) (lf 3490139)) (node (lf 10671546511) (lf 56629748359175) (lf 139104396091627) (lf 83572547584016)) (node (lf 15637749897) (lf 7583948877) (lf 66527500640313) (lf 13825064995))) (node (node (node (lf 113810124972175) (lf 138553095848026) (lf 113810124972175) (lf 113810124972175)) (lf 4094074901) (lf 121510733439179) (lf 3506487)) (node (lf 1269787) (lf 4094124077) (lf 127558852821158) (lf 3359079)) (node (lf 88521357631633) (lf 5973286983) (lf 132506990739632) (lf 100065759117336)) (node (lf 4094042157) (lf 63228026216531) (lf 68727329235005) (lf 16912769148))))) (node (node (node (node (node (lf 155659) (lf 1425494) (lf 155659) (lf 155659)) (lf 12684992683) (lf 102158438002440724053245970) (lf 139104664527069)) (node (node (lf 113811198697607) (lf 16643981413) (lf 113811198697607) (lf 113811198697607)) (lf 16443154611) (lf 120960977551514) (lf 3506491)) (node (lf 50031738724379) (lf 68723570860077) (lf 66528037642343) (lf 3260777)) (node (lf 352291) (lf 14564270279) (lf 64329148555347) (lf 10201374744))) (node (node (node (lf 11208302727) (lf 128655075131446) (lf 11208302727) (lf 11208302727)) (lf 792729753094504590) (lf 14564368595) (lf 3350935)) (node (node (lf 5570453523) (lf 138555109113976) (lf 5570453523) (lf 5570453523)) (lf 12416639155) (lf 121510733455517) (lf 3162439)) (node (lf 120407194820747) (lf 1532079) (lf 1117020816129196200) (lf 3424627)) (node (lf 56628540153895) (lf 99740291179273090748661770) (lf 68727597867123) (lf 128653330300956))) (node (node (node (lf 2885902347) (lf 15704342595) (lf 2885902347) (lf 2885902347)) (lf 1466419) (lf 12617996332616565440534) (lf 3359007)) (node (lf 117108525703317) (lf 3825541145) (lf 729121) (lf 3342675)) (node (lf 1302559) (lf 680003) (lf 68727060930667) (lf 3391869)) (node (lf 7046766631) (lf 5302214727) (lf 139104933028053) (lf 128653464518686))) (node (node (node (lf 17043571204107) (lf 15704342614) (lf 17043571204107) (lf 17043571204107)) (lf 133603213598867) (lf 136354006204616) (lf 3244331)) (node (lf 87421443301511) (lf 1414162721943142426) (lf 57731273482311) (lf 3318163)) (node (lf 2214846493) (lf 98530627489893313900199942) (lf 138554371817644) (lf 100065222246416)) (node (lf 10994736873683535806474) (lf 7583948817) (lf 136905641238745) (lf 15435874339)))) (node (node (node (node (lf 1335431) (lf 15704899690) (lf 1335431) (lf 1335431)) (lf 11879686285) (lf 133604958691475) (lf 139104597278908)) (node (node (lf 97316511015053) (lf 133056342933606) (lf 97316511015053) (lf 97316511015053)) (lf 12685058197) (lf 6241869909) (lf 3375425)) (node (lf 50029859659787) (lf 4094009373) (lf 108807456308923179341512744) (lf 3391851)) (node (lf 1400995) (lf 14564270217) (lf 1666395641519816786) (lf 136349643374616))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (lf 3288670225) (lf 14832836821) (lf 3547567)) (node (lf 12013723795) (lf 12282290327) (lf 121510666338460) (lf 3162443)) (node (lf 6862900449933387776138) (lf 1433759) (lf 1630362445917470762) (lf 3277173)) (node (lf 127005338443943) (lf 129207314768011) (lf 68727329415221) (lf 138548935098396))) (node (node (node (lf 11476770955) (lf 13825130574) (lf 11476770955) (lf 11476770955)) (lf 32439284424723) (lf 5973401673) (lf 3522847)) (node (lf 47830836387863) (lf 136901614297257) (lf 106993846205060452603936802) (lf 3473751)) (node (lf 10551681742394114621454) (lf 11953940565911115726914) (lf 68726792478765) (lf 3359103)) (node (lf 11879653543) (lf 12322848423038629232654) (lf 1135043461982863540) (lf 138549069316126))) (node (node (node (lf 43432789794823) (lf 16912449622) (lf 43432789794823) (lf 43432789794823)) (lf 8929061901273685835922) (lf 1794139) (lf 3162419)) (node (lf 84628054252200188107210772) (lf 12550824107) (lf 1612345848116297766) (lf 3490145)) (node (lf 2214846481) (lf 127007083520135) (lf 62129722695729) (lf 131951059927056)) (node (lf 129205167022219) (lf 598033) (lf 136905573990584) (lf 16107044899)))) (node (node (node (node (lf 89070240874630) (lf 16912859260) (lf 89070240874630) (lf 89070240874630)) (lf 15906218125) (lf 1744981) (lf 3162371)) (node (node (lf 792721505079378056) (lf 133056611369066) (lf 792721505079378056) (lf 792721505079378056)) (lf 1499191) (lf 68725718605853) (lf 3522881)) (node (lf 85232590831888008332066826) (lf 139100906021045) (lf 132506789404841) (lf 3309933)) (node (lf 10773348927599370633250) (lf 50033081294923) (lf 134706483716307) (lf 11678220316))) (node (node (node (lf 84122371432583) (lf 12483076154) (lf 84122371432583) (lf 84122371432583)) (lf 97318524526737) (lf 9003002018649834406036) (lf 3162391)) (node (lf 14161436819) (lf 66524279136309) (lf 6376087639) (lf 3457359)) (node (lf 85837127663781805736280076) (lf 4094042145) (lf 130307900334251) (lf 3375481)) (node (lf 127005338427527) (lf 630859) (lf 112434676543674628493180980) (lf 100066161770526))) (node (node (node (lf 13624270987) (lf 128656685744206) (lf 13624270987) (lf 13624270987)) (lf 92484965266054652776169490) (lf 66526426882073) (lf 3260709)) (node (lf 47832446984211) (lf 833265998702641304) (lf 128658297348258) (lf 3359067)) (node (lf 10551960965571011592206) (lf 47834058006599) (lf 110016382146554406048989228) (lf 3473791)) (node (lf 12416589993) (lf 13893157006) (lf 2039929) (lf 12215148598))) (node (node (node (lf 87420906365063) (lf 131956025983066) (lf 87420906365063) (lf 87420906365063)) (lf 7852171315) (lf 12765570287955625000986) (lf 3359031)) (node (lf 7969822186296669536392) (lf 846779546229620890) (lf 128108608643239) (lf 3228003)) (node (lf 270361) (lf 126457663250566) (lf 132507057856689) (lf 86871619387416)) (node (lf 3288703019) (lf 50033618231379) (lf 2072701) (lf 16643981347)))) (node (node (node (node (lf 4764852231) (lf 12214517814) (lf 4764852231) (lf 4764852231)) (lf 97318524477583) (lf 7852466261) (lf 3260675)) (node (node (lf 3422740499) (lf 136355548954736) (lf 3422740499) (lf 3422740499)) (lf 1396146674501828646) (lf 6241755165) (lf 3227973)) (node (lf 120407060603027) (lf 139100905906333) (lf 136905372803241) (lf 3457393)) (node (lf 1482921) (lf 50033081278475) (lf 134156727894194) (lf 10469687324))) (node (node (node (lf 1006739467) (lf 133053390143546) (lf 1006739467) (lf 1006739467)) (lf 132503030849681) (lf 47834326425623) (lf 3293467)) (node (lf 86321931657363) (lf 66524279136297) (lf 6376054815) (lf 3244369)) (node (lf 8117414157133615939732) (lf 175925887369248) (lf 1062978719843958954) (lf 3506553)) (node (lf 8486322021408760414342) (lf 893005) (lf 136905641320629) (lf 10603905054))) (node (node (node (lf 86321394720907) (lf 138552290541646) (lf 86321394720907) (lf 86321394720907)) (lf 133603213615283) (lf 8120901657) (lf 3211559)) (node (lf 47832446984199) (lf 32439015923739) (lf 860261) (lf 3539291)) (node (lf 720663361889681550) (lf 56630687948871) (lf 132507057873069) (lf 85771570872336)) (node (lf 1400875) (lf 647241) (lf 1693419988130267224) (lf 13825761358))) (node (node (node (lf 113811198713999) (lf 15435874405) (lf 113811198713999) (lf 113811198713999)) (lf 7852236853) (lf 120410684874907) (lf 3522871)) (node (lf 17044376608779) (lf 4094124061) (lf 1044962122311188646) (lf 3424615)) (node (lf 88521223381137) (lf 7047028807) (lf 16175169712) (lf 102264782405656)) (node (lf 3288702989) (lf 50033618214931) (lf 1711436585663037532) (lf 12215238710))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14631157850) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11611234445) (lf 102158438020455122562727954) (lf 139104127525053)) (node (node (lf 113811198828687) (lf 16912449637) (lf 113811198828687) (lf 113811198828687)) (lf 12685090997) (lf 990912328639266970) (lf 3522875)) (node (lf 32437673615379) (lf 68723570860061) (lf 66527500755017) (lf 3309929)) (node (lf 417827) (lf 15638012103) (lf 64329148555315) (lf 126454038577176))) (node (node (node (lf 13355786375) (lf 131953610063926) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 14832804051) (lf 3449251)) (node (lf 12013707411) (lf 101717107957927) (lf 139103053766813) (lf 3211591)) (node (lf 120409073901723) (lf 1532063) (lf 1117024664621220008) (lf 3506547)) (node (lf 56628540137479) (lf 129207314800843) (lf 66528306159701) (lf 131951865233436))) (node (node (node (lf 5033385995) (lf 16107044931) (lf 5033385995) (lf 5033385995)) (lf 32439284441139) (lf 1777753) (lf 3408159)) (node (lf 117110136316053) (lf 8120639529) (lf 1585318752055656480) (lf 3359063)) (node (lf 18144022454295) (lf 811075) (lf 62129722712141) (lf 3416479)) (node (lf 3825606697) (lf 5302214671) (lf 139104933028021) (lf 131951999451166))) (node (node (node (lf 17043571204103) (lf 16107044950) (lf 17043571204103) (lf 17043571204103)) (lf 6863008549520194945170) (lf 119311240331416) (lf 3309867)) (node (lf 819742003734659206) (lf 12685107379) (lf 57731273482279) (lf 3375457)) (node (lf 2214846489) (lf 98531217785703672605851654) (lf 138554573168812) (lf 102264245534736)) (node (lf 129204361732267) (lf 925773) (lf 136905641238713) (lf 15436374118)))) (node (node (node (node (lf 1204363) (lf 16107552880) (lf 1204363) (lf 1204363)) (lf 15906250925) (lf 133605361344659) (lf 139104060407996)) (node (node (lf 720655664502898824) (lf 136354877866086) (lf 720655664502898824) (lf 720655664502898824)) (lf 16443220149) (lf 6241869901) (lf 3408193)) (node (lf 50031738740763) (lf 8389107757) (lf 108807751488355205353373736) (lf 3457387)) (node (lf 1466531) (lf 15638012041) (lf 1666395641519816754) (lf 138548666662936))) (node (node (node (lf 11208417415) (lf 113262180548666) (lf 11208417415) (lf 11208417415)) (lf 7583703081) (lf 16443449557) (lf 3383707)) (node (lf 14161207443) (lf 828762948696850582) (lf 778331) (lf 3195211)) (node (lf 1286173) (lf 102266796621982) (lf 1630362445917274154) (lf 3309941)) (node (lf 127005875314855) (lf 119860593516682) (lf 68727597867093) (lf 10603487262))) (node (node (node (lf 13624254603) (lf 119860592590926) (lf 13624254603) (lf 13624254603)) (lf 63225878470707) (lf 8120901719) (lf 3178789)) (node (lf 47832447000599) (lf 136901614297241) (lf 106994141352965631956762658) (lf 3490135)) (node (lf 10551960966121102983190) (lf 1745097) (lf 68727060930637) (lf 3383707)) (node (lf 12416524455) (lf 13893189830) (lf 1117027414004367540) (lf 1425443))) (node (node (node (lf 9961593089371192508422) (lf 14630559834) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1482805) (lf 51133398278219) (lf 3277107)) (node (lf 6789122479188201341064) (lf 12550824091) (lf 1612345848116068390) (lf 3514795)) (node (lf 270367) (lf 127007486173319) (lf 7584194609) (lf 133050571571216)) (node (lf 6862972516324592599178) (lf 925713) (lf 1121530463204868280) (lf 16107462768)))) (node (node (node (node (lf 1105927) (lf 102266795671606) (lf 1105927) (lf 1105927)) (lf 8707709976289488486540) (lf 5973385299) (lf 3187075)) (node (node (lf 792721505079361672) (lf 136355146301546) (lf 792721505079361672) (lf 792721505079361672)) (lf 31339772796967) (lf 8389369941) (lf 3547567)) (node (lf 85232590957988797898440714) (lf 139100906021037) (lf 136904835915977) (lf 3342701)) (node (lf 1417379) (lf 58829174317131) (lf 134706483716275) (lf 100066027552796))) (node (node (node (lf 92919001391241) (lf 126456320278586) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849709) (lf 48934106587207) (lf 3375385)) (node (lf 7748434236364146507923) (lf 3825655849) (lf 6376087631) (lf 3490127)) (node (lf 121506572181645) (lf 3825606689) (lf 130307900137643) (lf 3408249)) (node (lf 127005875298439) (lf 6241755211) (lf 112434676557187076642734132) (lf 102265185058846))) (node (node (node (lf 11476885643) (lf 131955220676686) (lf 11476885643) (lf 11476885643)) (lf 92487031301390908245950482) (lf 8120901717) (lf 3309861)) (node (lf 30238650327047) (lf 33539064487979) (lf 133056343859362) (lf 3391835)) (node (lf 10805829775) (lf 56630151028807) (lf 110016824868412175078228012) (lf 3506559)) (node (lf 15637815465) (lf 113813011087502) (lf 66528306077753) (lf 12482723875))) (node (node (node (lf 96216999387271) (lf 133055537627226) (lf 96216999387271) (lf 96216999387271)) (lf 4094107701) (lf 12765570287955624935450) (lf 3408183)) (node (lf 7969822190145161576584) (lf 1548349) (lf 128108608413863) (lf 3309923)) (node (lf 270353) (lf 1646665) (lf 16175169768) (lf 10200834072)) (node (lf 4094009387) (lf 63227757764691) (lf 68727329366109) (lf 16644333688)))) (node (node (node (node (lf 2617434119) (lf 119858981978166) (lf 2617434119) (lf 2617434119)) (lf 11879702671) (lf 5973385237) (lf 3285391)) (node (node (lf 5570224147) (lf 138554572243056) (lf 5570224147) (lf 5570224147)) (lf 1396146674501828630) (lf 8389369885) (lf 3260741)) (node (lf 120407060603019) (lf 851282596235411612) (lf 132506789159081) (lf 3482023)) (node (lf 1482925) (lf 58829174300683) (lf 134156727763122) (lf 119857237147676))) (node (node (node (lf 1812062219) (lf 136351925076026) (lf 1812062219) (lf 1812062219)) (lf 132503030833297) (lf 12617996333166656897094) (lf 3391773)) (node (lf 99516071190675) (lf 66524279136281) (lf 6375989279) (lf 3260753)) (node (lf 8117414157133615939724) (lf 175925618933792) (lf 129758144315562) (lf 3187075)) (node (lf 1384489) (lf 630797) (lf 139104664576213) (lf 119857371365406))) (node (node (node (lf 95118293082253) (lf 14630469718) (lf 95118293082253) (lf 95118293082253)) (lf 133602810945683) (lf 103972048106303450790821912) (lf 3309863)) (node (lf 84022336846697872777953286) (lf 1414163272303001642) (lf 893029) (lf 3178845)) (node (lf 1318945) (lf 47834057990151) (lf 139104127639725) (lf 86871082516496)) (node (lf 58827831877675) (lf 7583948873) (lf 1693419988130267192) (lf 704547))) (node (node (node (lf 113810124955787) (lf 15704342629) (lf 113810124955787) (lf 113810124955787)) (lf 12416622771) (lf 120960977617098) (lf 3359035)) (node (lf 32437673631771) (lf 8389107771) (lf 127558852591782) (lf 3457383)) (node (lf 88521290481808) (lf 729161) (lf 16175136944) (lf 113259898847256)) (node (lf 7315267629) (lf 63227757748243) (lf 1711436585663037500) (lf 12483674170))))) (node (node (node (node (node (lf 1138823) (lf 1425509) (lf 1138823) (lf 1138823)) (lf 15906218155) (lf 133605361361107) (lf 139104597410012)) (node (node (lf 7600842271574514024582) (lf 128658296356966) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 12416622741) (lf 120410617757850) (lf 3277117)) (node (lf 50029859659795) (lf 4094074909) (lf 66527500754985) (lf 3342697)) (node (lf 811043) (lf 13490512009) (lf 64329148424243) (lf 131951596797976))) (node (node (node (lf 10134610055) (lf 133053121708086) (lf 10134610055) (lf 10134610055)) (lf 3288702993) (lf 16443416787) (lf 3482023)) (node (lf 14161191059) (lf 12416639143) (lf 139103053717661) (lf 3293511)) (node (lf 120409073868947) (lf 1499311) (lf 1925227) (lf 3539315)) (node (lf 10846928731713944436742) (lf 120410416439435) (lf 66528306159669) (lf 133051376877596))) (node (node (node (lf 5033517067) (lf 16241279043) (lf 5033517067) (lf 5033517067)) (lf 63225610018867) (lf 5973401685) (lf 3440927)) (node (lf 1237015) (lf 8120639513) (lf 1859683) (lf 3408215)) (node (lf 18144022421519) (lf 630857) (lf 62129722712109) (lf 3441021)) (node (lf 7046832169) (lf 5302181903) (lf 136905641074869) (lf 133051511095326))) (node (node (node (lf 43432789811215) (lf 16241279062) (lf 43432789811215) (lf 43432789811215)) (lf 8929061901273753084066) (lf 136354006204568) (lf 3211569)) (node (lf 1253401) (lf 12685107355) (lf 57731273252903) (lf 3408225)) (node (lf 2214846489) (lf 127007486189767) (lf 1974385) (lf 9664380944)) (node (lf 129204227498123) (lf 630801) (lf 136905574121688) (lf 15704342563)))) (node (node (node (node (lf 1335435) (lf 16241770610) (lf 1335435) (lf 1335435)) (lf 12684992653) (lf 119860996235410) (lf 1139544861982818492)) (node (node (lf 792713258540826760) (lf 138553901154406) (lf 792713258540826760) (lf 792713258540826760)) (lf 16443154581) (lf 8389369947) (lf 3440961)) (node (lf 50031738707987) (lf 8389107741) (lf 136905372803303) (lf 3178861)) (node (lf 1859747) (lf 1044953874296258696) (lf 1666395641519685682) (lf 86871887822876))) (node (node (node (lf 13355901063) (lf 12482953274) (lf 13355901063) (lf 13355901063)) (lf 7583703057) (lf 16443482325) (lf 3211535)) (node (lf 12013756563) (lf 1515577) (lf 778327) (lf 3244363)) (node (lf 33537319477275) (lf 4094107697) (lf 1630361895557480490) (lf 3342709)) (node (lf 127004935774343) (lf 128656686538890) (lf 68727597867061) (lf 10940039198))) (node (node (node (lf 10403045515) (lf 13825253454) (lf 10403045515) (lf 10403045515)) (lf 63225610002451) (lf 5973401625) (lf 3195173)) (node (lf 30238650327059) (lf 136901614280857) (lf 106994141370980030466244642) (lf 3539287)) (node (lf 10551960966121102983182) (lf 1736904) (lf 68727060930605) (lf 3408255)) (node (lf 11342766217) (lf 113813011087502) (lf 1135041812513849524) (lf 1425571))) (node (node (node (lf 96216999387275) (lf 126458467762266) (lf 96216999387275) (lf 96216999387275)) (lf 3825639475) (lf 51133398278171) (lf 3309875)) (node (lf 7969714099905612644488) (lf 12550758555) (lf 1612345298024710182) (lf 3539297)) (node (lf 2214830105) (lf 113263121064070) (lf 7584161841) (lf 136349106503696)) (node (lf 8633913990596238000266) (lf 12396716463577138528272) (lf 136904768684216) (lf 16241279011)))) (node (node (node (node (lf 1543626759) (lf 12214362166) (lf 1543626759) (lf 1543626759)) (lf 11879702699) (lf 6241820755) (lf 3195139)) (node (node (lf 1204243) (lf 138554169589866) (lf 1204243) (lf 1204243)) (lf 31339772796951) (lf 6241820701) (lf 3178821)) (node (lf 120407194837147) (lf 139100906021021) (lf 136904835915945) (lf 3285391)) (node (lf 1482915) (lf 58829979623499) (lf 134706483585203) (lf 102265050841116))) (node (node (node (lf 110511187435657) (lf 128655343566906) (lf 110511187435657) (lf 110511187435657)) (lf 97318524493969) (lf 48934106587159) (lf 3244315)) (node (lf 15944596496403) (lf 3825655833) (lf 6376087583) (lf 3178833)) (node (lf 6936696433977169445004) (lf 175925887434800) (lf 129758144512202) (lf 3424633)) (node (lf 6715398561535624495238) (lf 7315497035) (lf 139104933028083) (lf 10603749406))) (node (node (node (lf 13624369291) (lf 133054732320846) (lf 13624369291) (lf 13624369291)) (lf 92487031319405306755432466) (lf 8120901705) (lf 3326245)) (node (lf 47830836371463) (lf 33539064487963) (lf 133056612294818) (lf 3440987)) (node (lf 10671579279) (lf 56630687899719) (lf 110016824881924623227781164) (lf 3539327)) (node (lf 15637881001) (lf 647245) (lf 66528305946681) (lf 12483584058))) (node (node (node (lf 113809185431687) (lf 136354072559706) (lf 113809185431687) (lf 113809185431687)) (lf 7852204085) (lf 12765570287405265141786) (lf 3424567)) (node (lf 7969822190145161560200) (lf 4094124085) (lf 127558852821190) (lf 3342691)) (node (lf 88521357631641) (lf 598087) (lf 132506990739632) (lf 11678187544)) (node (lf 7315234859) (lf 63228026200147) (lf 68727329366077) (lf 16912449571)))) (node (node (node (node (lf 4764917767) (lf 12214640694) (lf 4764917767) (lf 4764917767)) (lf 11745452199) (lf 7852499029) (lf 3293443)) (node (node (lf 3422773267) (lf 136355683172466) (lf 3422773267) (lf 3422773267)) (lf 1396146674501730326) (lf 105181121517887267174711324) (lf 3293509)) (node (lf 120409073885339) (lf 1135011022429913260) (lf 136904835670185) (lf 3359091)) (node (lf 98967590600866) (lf 58829979607051) (lf 133605831098546) (lf 10469810204))) (node (node (node (lf 2885804043) (lf 138550948364346) (lf 2885804043) (lf 2885804043)) (lf 132503030800529) (lf 12617996333166656897046) (lf 3490077)) (node (lf 117108257235091) (lf 3825639449) (lf 761945) (lf 3162451)) (node (lf 8117414155484147122316) (lf 581699) (lf 129207784521898) (lf 3219847)) (node (lf 3288670247) (lf 7315628109) (lf 139104664576181) (lf 10604027934))) (node (node (node (lf 94567664820362) (lf 827478) (lf 94567664820362) (lf 94567664820362)) (lf 133603213631667) (lf 136903762026649) (lf 3326247)) (node (lf 87421443301523) (lf 1414163272303001626) (lf 958565) (lf 3244381)) (node (lf 18144022470681) (lf 56630151012359) (lf 139104396091565) (lf 10939924496)) (node (lf 58827831861259) (lf 925775) (lf 1693419988130136120) (lf 1335382))) (node (node (node (lf 113811198697611) (lf 16107044965) (lf 113811198697611) (lf 113811198697611)) (lf 12685058227) (lf 990912328639266970) (lf 3391803)) (node (lf 50029859676187) (lf 33539064504349) (lf 127008761233574) (lf 3178857)) (node (lf 1335331) (lf 860233) (lf 132506990739632) (lf 10201251864)) (node (lf 7315365933) (lf 63228026183699) (lf 1711436585662906428) (lf 1425475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21622aac4dd0aa9 0x13aa452c89b07be 0x1be2453c181030e 0x1d3432146f98e9a) (w 0xf42454c68b0c87 0x1d3434548ab80a2 0x22be086814c915b 0x1f2441e84ad02da)) (q (w 0x1ec1e848b190ee 0x1a4e31586929167 0x1ce439b48b5867a 0x13da45cc68f116f) (w 0x1ce437448bb89a2 0x140c2ed48bd8e6e 0x21bc0868834917f 0x18b43a586109183))) (q (q (w 0x23163a687329187 0x1b94463c74d0e95 0x1be439948c98c22 0x140c45f84e90df3) (w 0x23363a6867c9197 0x233e3e283ed0eb9 0x64c34f86e30ca9 0x189c37e48d18696)) (q (w 0x4a46ac4ef11a7 0x231c39948d784c2 0x22fc46cc611118f 0x23164628672917f) (w 0xf3246dc3a508f9 0x74429248dd86a2 0x13e02783d091bf 0xf4a470c62b0c95)))) (q (q (q (w 0x1d5430848e38052 0x1844315875691cb 0x364457464b8c96 0x1e92473c4af02da) (w 0xd441e948e985f6 0x23b61a8843c91d7 0x23aa477c07907a5 0x4340a748eb80c2)) (q (w 0x1ef2479c16d11e3 0x4a47ac4ad0962 0x19aa47bc18d04c6 0x954326866b8e7a) (w 0xae414d42558326 0xe1427a852291f3 0x23f617e833691f7 0x54247fc2890ba1))) (q (q (w 0x992480c1670192 0x81c304490384fa 0x233434549058406 0xbf419c82dd120f) (w 0x15642ba490982da 0x24360d884f89217 0x1b9a487c5b70b39 0x179a488c7430e8a)) (q (w 0x1f7c00949138a32 0x1bae37686ea922b 0x1c7435949178d22 0x1ad637686b48d67) (w 0x1a3233bc6250ced 0x4a48cc7430e8a 0x1b4a48dc11b023a 0x18a4341491d8e9a))))) (q (q (q (q (w 0x19fe3a2867e923f 0x247c36c49218c8a 0x248e48e8740923f 0x4a492c7f90025) (w 0x1d4430847d78fae 0x24a62578802924f 0x24ae3dc84bb1095 0x24ac25e84b90f75)) (q (w 0x24b63a686729257 0x1a2a497c8b90bbd 0x90c16f4931925a 0x24d631486789267) (w 0x1b2249bc649053e 0x24ee32389398e72 0x1d34362493d8882 0x191a4a0c733127f))) (q (q (w 0x2a407249438cee 0x1f4e3e98012928b 0x21a24a3c71d0ea5 0x20a24a4c81b0572) (w 0x1d0a4a5c81b089a 0x18a4324494d8e8a 0x95c30e866c8c53 0x1f7c0cf461d8ca6)) (q (w 0x1f7e34b834a8c93 0x195a3fcc7f9033d 0x17aa311c1930c46 0x245c19d46578b6e) (w 0x25460578012929f 0x14e24a9c5b70b35 0x1d1436a495589a2 0x25662db85e692af)))) (q (q (q (w 0x6ac4adc51309f9 0x257e1d3847c92bb 0x258617e82fb0f55 0x184419d88ad0e95) (w 0x204a4b1c30f115b 0x4a4b2c793061e 0x1f6c00949678f9e 0x12bc25887ba8fb7)) (q (w 0x25ae26487c292d3 0x6240dc496d8f8e 0x72c0e8857c8373 0x1d56376875492df) (w 0x15f24b8c64b02a1 0x189c38d49738712 0x200c22688108c4f 0x25d6288838e8e37))) (q (q (w 0x25de10182110a79 0xf4a384c74d0e11 0x14042be497986da 0x25f61f8848692f7) (w 0x1c7a391c7390e45 0x15042bd471f8e9a 0x17fc48c833892ff 0x1c843a286749303)) (q (w 0x261639985e09307 0x1cca4c3c3ed10c9 0x18943a34989919a 0xf4a312c7370bfe) (w 0x241c16f4747805e 0x184a4c6c3391317 0x14326898f8e7a 0x14042ee49918326)))))) (q (q (q (q (q (w 0x265622d85de9327 0x1c824cbc5a30f91 0x15042ba47218e8a 0x266e15c88949333) (w 0x124cbc9970f95 0xa72309c6150c26 0x163a30ac62d0ce6 0x23142f0499d8b46)) (q (w 0xae43c548c5853e 0x241c170499f856e 0x268e15c87fa9343 0x2652315c62b0d09) (w 0x63c26a4995857a 0x2696466874089ab 0x14fa4d3c3a507a1 0xcf24d4c05100a6))) (q (q (w 0x140c4c249ab8572 0x26b62ac8538930b 0x26324d7c5a10c0d 0xbd4305498d85f6) (w 0x156430349b18b42 0x26d64c387669367 0x11f44dbc4a1069d 0xce4498829c9373)) (q (w 0x162c2a089ae9377 0x26f62d0860a935f 0x181a386c71d0e19 0xb7a38ec60d051a) (w 0x1d1438549bf849a 0x270621384108e17 0x4a4e1c36707a5 0x14ba4e2c0e301be)))) (q (q (q (w 0x18ac16e49c78992 0x272e28885749393 0x15f24e6c5410a51 0x10bc30649cf844a) (w 0x1afe39e86be93a3 0x1cf435549d38d2e 0xd2c1d086970d57 0x275e2d1885a93ab)) (q (w 0x2766040808512cd 0x182a4edc3a5090d 0x150c30049dd8b86 0x27864e1834e93bf) (w 0xd3a4f1c7390df5 0x75429149e58856 0x12020eac5750af6 0xd3a4f3c34f0856))) (q (q (w 0xa242e749e98706 0xc724f5c5e70bde 0x26bc29449ed84fe 0xabc28085ee935f) (w 0x27c613e82d293df 0x179c2f581d70a41 0x27d6386852c93e7 0x18b631687410c01)) (q (w 0xd2c002898f0d2d 0x9141258990931f 0x27e617a860c93ef 0x11f24fdc42d0c0d) (w 0x12e440149fd8846 0x18ac16f44b99002 0x200c259880493ff 0x1fec15b87769403))))) (q (q (q (q (w 0x28161c1836e9407 0x16624a7c94f0989 0x101c2408a07885e 0x282e1d283cc9413) (w 0x28362f381d70bd5 0x64a507c60b1025 0x14c42b0461d8c3a 0x182c30385990422)) (q (w 0x12ec065814c9423 0x28563a286449427 0x5a416f8921029d 0x231c2ef4a1785fa) (w 0x28662d188c78c22 0x1d3a50dc8c90989 0x18442388a1d92ae 0x2886256848f143f))) (q (q (w 0xe6e1c9839b131d 0xeba511c4d10b31 0x2896240847d00ae 0x289e14e894302a1) (w 0x181c1428211033d 0xce2514c5eb141a 0xb6c2c8492f925e 0x18b43694a2b8a5e)) (q (w 0x16842ed4a2d88e2 0x150c2944a2f8a02 0x28ce287857c9463 0x11d44578a150da9) (w 0xfcc4c74a15821a 0x8944bd4a3587f6 0x28de163833d0bc2 0x28e61cc80ff08e9)))) (q (q (q (w 0x15f42ba820d0ac5 0x1b6437688e49477 0x131419885de947b 0x290607e814c947f) (w 0x13a521c48f08e9 0x28fc2ff404f80ae 0x1ac251fc44d0b46 0x141d186210d12)) (q (w 0x29161f687608d63 0x16e40cf855b0a49 0x24d43664a478b82 0x29264a1829c926b) (w 0x156c0cf4a4b829a 0x28344f9827d149b 0x3343bb4a4f8bd6 0x294e1ef880c94a3))) (q (q (w 0x53252ac8130ab2 0x13e249ec0d9127a 0x123c52a4a578a26 0x1b3252cca1b14ab) (w 0x11043aac6110eaa 0x297632588ae94b7 0x286a52fc74f0c21 0xc5c3c94a61893a)) (q (w 0x123c248881314c7 0x283e2478a0f14cb 0x1ddc533c0c701e1 0x29ae2478a1a94d3) (w 0x1d3a507c489141d 0x1844536c7430e8a 0x123c538c5fb14df 0x29ce2d085bd1026))))))) (q (q (q (q (q (q (w 0xf5c350c6a10695 0x14140d3865f0d12 0x1bec27484ef0a0e 0x16643a884c70e72) (w 0x1f343ff8a730c22 0x197e1ad8413100e 0x3a40ae80f10eed 0x177c2628441055e)) (q (w 0x1d1439a86e70d8e 0x204c24785fb0e86 0x168421685bd0862 0x295652a84c481d3) (w 0x1d3453ac7410bf9 0x15940d78a5694ef 0xc427c4a57833e 0x295c0cc8a4709ee))) (q (q (w 0x13442cc85c10b7a 0x18444a386fc94f3 0x203428186fd89d2 0x283452689f2928f) (w 0x29ee48185ea949b 0x29f653d825b1499 0x140c27486f90bc1 0x180237cc809101a)) (q (w 0x5cc19c89199232 0xbf43fe4a7f85fa 0x2a0e1b883cc9503 0x296625a817314b1) (w 0x111422f8a510881 0x1bec27485010bce 0x18443a887390d92 0x20241ad84b50ff6)))) (q (q (q (w 0x146c2f44a518b72 0x294c2ad819f0546 0x16e43e78a5104b2 0x16e42cc859d098e) (w 0x1b3637686cc94a3 0x18b252dc0d914b5 0x18443fe874b05fa 0x2a163d8862d864a)) (q (w 0x12d43fd8a8794b6 0x20342ac8813091e 0x2a262a0835b07be 0x192c06b806b02a5) (w 0x12d43d8810d0cbe 0x180232fc7fd0a82 0x197a536c61114da 0x2a24149825f0652))) (q (q (w 0x150425a8a730b3a 0x7ae0f588f68cbf 0x2044401871b0cbd 0x1d2c17e8a769513) (w 0x184253bc7fd0c22 0x251c40447538ea6 0x43417e89fe928f 0xca430887b10eae)) (q (w 0x200c5288a8893ff 0x20244028a831002 0x2a0e315875694a3 0x1802544c61105c6) (w 0x1ff418282df134a 0x90c05780130252 0x1f3c48d879301f2 0x128421788130b3a))))) (q (q (q (q (w 0x2944243847d0912 0x10ec15041298a82 0x11c43fd80e909ce 0x1b4c13080ab0bb6) (w 0x1d3400987350cea 0x1d0c3a083a90e8a 0x123c32f85fb1002 0x16841c885410f9e)) (q (w 0x16e4408859f0486 0x14c42cc85bd1026 0x197e45f880c89cf 0x20223a1c3250f61) (w 0x280438d880509ce 0x200c29885990b72 0xeac4a8848089cf 0x16642cf842f09ce))) (q (q (w 0x4a609485310f9e 0x19ea273c3df1001 0xa743ab867b8d2a 0x33415e891b8c22) (w 0x29462a08a72934b 0x1ff2545c1731435 0x1674121825f13fe 0x27fe4028a0114a2)) (q (w 0xae1e8802b0799 0xac400835b150d 0x27fc3fd8541091e 0x4a440288031402) (w 0x1f3c53e49ff9012 0xb342f54a518b72 0x16e43bb859d14a2 0x200c004871b089e)))) (q (q (q (w 0x27fe4ff84450252 0x29463d883251501 0x1564406802b09cd 0x27fe4ff88130252) (w 0x14c42cc8a0114e5 0x27fe2a0880513fe 0x1c176862d0255 0x12bc40985410012)) (q (w 0x29ce18282de8c5b 0x10bc2ce862d1005 0x11f424484a30942 0x4a64ff8129090e) (w 0x204c25c82ed14ed 0x167c50485a10b7a 0x4a429883a50b32 0x235a094c54113fe))) (q (q (w 0x13e41b781b70752 0x81c523853f09ee 0xa82316c4d10332 0x17ec06387490cf6) (w 0x1fec38d848f01d2 0x13e41a881a1035a 0x15940cf851309ee 0x20144018a010c5a)) (q (w 0x16843e78a790a82 0x20442cf82430b82 0x16642de88130b72 0x2542074c12909a2) (w 0x3a4504847d00ae 0x29e42cc859f085e 0x3a63e7812909a2 0x1d84094c0790f61)))))) (q (q (q (q (q (w 0xf3401583708c5b 0x4c0388a448e93 0x235e3e783d10056 0x14602881eb03d9) (w 0x1d3439989a30bc1 0xd3a3a5c6110e96 0x5b43d840e981d2 0x27fe166877692a3)) (q (w 0x2916406874909cd 0x20043bb844f14b1 0x17ac5268749059e 0x1e4a523c8030f9e) (w 0xbd407c812f0276 0x2954300847302ba 0x1ce437287410dae 0x10f436286c90e9a))) (q (q (w 0x1c6c3a4880106b6 0x109c2128803148e 0xd3c24784290846 0x150452285591026) (w 0x12b440480e907e2 0x109c21189f2825f 0x9dc2d946c581d2 0xd4426788cb0df2)) (q (w 0x1b8c1e986f50e5a 0xd2c3b0869f00ee 0x1ffc1f483ed07ca 0x203440488070f9a) (w 0x20041d480131442 0x1b14408871b07be 0x149c2c087cf101a 0x102c209839107e2)))) (q (q (q (w 0x1ec2362c0e9069e 0x1dc040876102d6 0x20041d483d30026 0x131421e835106b6) (w 0x1b943638a4f0e36 0x1b4c36a874d0e8a 0x1564409848f08e2 0x109c401859b0d8a)) (q (w 0x14c41a7840b0846 0x1f3c256812f0722 0x20640480e907e2 0xd3a097c0d90299) (w 0x1b16402816b880e 0x10f2040c0e90102 0x1cf434b46f98eaa 0x1cb234bc34b0de2))) (q (q (w 0x16cc34f88cb8dc6 0x140c2744a458696 0x1ba449c843e948f 0x293e15185ea949b) (w 0x145c27c81cd0bdd 0x29660f6853e94ab 0x29de28b81ad09f1 0x108c2128a290c15)) (q (w 0x1fea514c5b7069e 0x232c35349ff93fe 0x9ec00f83650b62 0x10f421f83df07d2) (w 0x1d143a086c70bf6 0x28b436986d50e9a 0x81c29f839108e2 0xd3c20985651006))))) (q (q (q (q (w 0x201c3ff84ad091e 0x3a41f885410b02 0x203404084d109c2 0x204c36285f30ba6) (w 0x1a9e3e780e91452 0xd2a34dc69b0695 0x1cac38b869d07ca 0x1d042fd827b0b62)) (q (w 0x28b4369874d1197 0x112c29f839108e2 0x104c2b28803040e 0x1ffc256848f069e) (w 0xfc42a08581100e 0x174c406808109a2 0x3a451488130d4e 0x1a9e07486c50f9e))) (q (q (w 0xc400983a906dd 0x149429f84f709f2 0x6da362c199040e 0x13dc27c825906da) (w 0x2032514c525033e 0xc41b748d791ae 0x29f627b8a7989f2 0x6bc540c36d09fd)) (q (w 0x28a446b83a90026 0x109c2cd880d09ce 0x3a41a7840b0d8a 0x1f3c04084d10d4e) (w 0x14602883d0835f 0x1a9e27b88df09fd 0x14fa362c50f0bcd 0x134400983a900a2)))) (q (q (q (w 0xdb447184fe80a3 0x146268805111af 0x13fa46fc3ad14b1 0x237c003836f036e) (w 0x144c0cf825904b6 0x14246fc4d114fa 0x166c46f855b0f9e 0xd3c2058407084e)) (q (w 0x3a43e781af0ab6 0x1d22028c08109a2 0x1ce436b84710722 0x43452840818d92) (w 0x6be2db860681d3 0xb8a273c4e71019 0x1ff246fc7fd021a 0x16842ff4a29864a))) (q (q (w 0x2a1e086847494b3 0x166234fc69f0695 0x2a3e2d08a8d898e 0x16642cf82830ba1) (w 0x236646c85e09523 0x1432549c1630989 0x2a5627484ef0386 0x18b60b681750c59)) (q (w 0x43407f8a630ff9 0x274e4e9834a952f 0x1ddc409848f1515 0x1114215845f035e) (w 0x1fea545c5b913e6 0x3ba54cc7fd0642 0x27140618371004a 0x1ddc3c983d308be)))))))) (q (q (q (q (q (q (q (w 0x1ec40b981710c5a 0x27163e7815d02da 0x1b4c14e843708e1 0xcf4345874d0ce6) (w 0x17ac15782a30ff6 0xea44e28a6b088a 0x15ec3a482250722 0x200c54582430b72)) (q (w 0x123c028846b1402 0x1b4e22f85ea8ce7 0x13a44e2c5010ae9 0x18443a887390df6) (w 0x2a2c339880106b6 0x11ac50088091006 0x1bb436c467380a2 0xb7c48f84748df7))) (q (q (w 0x1ff44bb81030722 0xb945068793033e 0x10ac25382f504fe 0x1f3c0d786090912) (w 0x204a545c2430b72 0x28040288a8b0ce6 0x16742cc84c708d6 0x29ea339c34f0b72)) (q (w 0xbac057842b149e 0x293e29e848708fa 0xb7c22080cb14a1 0x1a5439c86850d92) (w 0x1ff430887570ea2 0x12043bb80f905da 0x90c222842b08be 0x1a163a187fc85db)))) (q (q (q (w 0xbb42f385010df9 0x1b2625081ae85db 0x20041ad84b905d9 0x1f3c4018a4f074a) (w 0x2a0c30842ed9012 0x1b2417688128dfb 0x16740288673100a 0xd3c2dc8599098e)) (q (w 0x19ce28084e885db 0x2032364c0d90539 0x1d4640083df03aa 0x2022527c1d5128d) (w 0x1c6c0ea865f8cbe 0x1684176881100a2 0x280446d84b894f7 0x29ee1a7842f14f6))) (q (q (w 0x90c0ed82eb11bd 0x1ec40858a3491bf 0xe4403c8a211486 0xf943a483d30ec2) (w 0x1d3c3a286d507da 0x18441a8835706c2 0x1f343ff880d128e 0x1b564018809100e)) (q (w 0x237c3fe8a5105b9 0x1d3e12181db05d6 0x204402881d50da9 0xd6c52788108dab) (w 0x40c34248df9012 0x30c219468581fe 0x237c36a8800949f 0x166426382ed00a2))))) (q (q (q (q (w 0xb7a36ac80314f6 0x1ff434286fd8dfa 0x129c17a82e50f26 0x1b5440986070c12) (w 0x1674121834f00a2 0x67413246d594f6 0x2bc09581ed0652 0x14f424382eb00aa)) (q (w 0x4ae46d83a50946 0x1d4246fc4a10c0d 0x1f3c36a88050256 0x1674176834f00a2) (w 0x4ac50042ed94f6 0x29ec2ce82ed0972 0x4ae1a780510f9e 0x14dc176c0590759))) (q (q (w 0x18b41e844b98a72 0x1d4645c83388dab 0x204a3e7c3a50e91 0x12242478a7b8c0e) (w 0x184450e84729507 0xba410181ec943b 0xbc417187fc85d3 0x90c0ed8a0901f2)) (q (w 0x1c6c28085da9517 0x2a2a54dc81114fa 0x2a6c39b87390d02 0x16642dc859f0b42) (w 0x290a340c059075a 0x1d0436c85ff01d2 0x19f4341874d0dda 0x12b4175874f0ffa)))) (q (q (q (w 0x1a041d28805091e 0x16844aa85bd1026 0x14dc1c885990b3e 0xd3c095805109a2) (w 0x4ae287857481d3 0x1ff233ec067029d 0x63c269468185c2 0x9a60c6826889a7)) (q (w 0x135a0dbc189036d 0x62c0f644d7831e 0x7be0c581ee83db 0x9aa0ddc1890375) (w 0x634133426b831a 0x9960c6826484cf 0x276236cc18d1205 0x634174407d80fa))) (q (q (w 0x78e0c181e285d3 0x16ca285c4db0a15 0xd041d145b389be 0xe861a083a08747) (w 0x16d2286c4db0a19 0x137c2d845b589be 0x95e0c282568b63 0x69a129c18504a5)) (q (w 0x13742ab41a78302 0x154e26e85528aaf 0x1002202c3430809 0xd0c20144018686) (w 0x7860c181e08807 0xd920d4c1810351 0xcfc1b14365867e 0x13360c384cc86c7)))))) (q (q (q (q (q (w 0x133a265c1870995 0x12c448044cf830e 0x1ce61b389748e6f 0x290a3a6c4b7115d) (w 0x12c4479474f895a 0x9560c28254915f 0xe6a358c3410d61 0x12b4535439b8682)) (q (w 0x24061a18a3491e7 0x12481c00b14ad 0x1884002461f8c3e 0x185e30b80048c43) (w 0x1230cc6190009 0x19340c940058c36 0x193632781928c37 0x64a327c6510325))) (q (q (w 0x19540c946518ca6 0x194e34c834a8327 0x18421a5c69d0695 0x1d1431e46118eae) (w 0x18fe376863e8c7b 0x1bc2320c6950c81 0x1cf435146558e7a 0x18ce39e86328d2b)) (q (w 0x198232cc73d0cb1 0x1cfc35646618e7a 0x185e39f86168d33 0x194a326c73f0c99) (w 0x1cc437946538e7e 0x186639886188d3b 0x1a6a327c7310c9d 0x1c5c35e469b8e62)))) (q (q (q (w 0x1ab638b87028d47 0x1942002c7170009 0x1c5c1a546518e2e 0x18ee371863a8697) (w 0x187a35ec6e30da1 0x1b8c34f461f8dc6 0x19c634486708d3f 0x4a310c6890c41)) (q (w 0x65c00941898312 0x63e0c78012832f 0x4a0bfc17f0025 0x634009418b8316) (w 0x6560ca8012831b 0x4a344c7af0025 0x1fc400946d18fca 0x1bb63f680128dc7))) (q (q (w 0x4a378c7f50025 0x1d7c00946f38fd2 0x2e005819e8027 0x67a007c00f033d) (w 0xd1426640118022 0x132e1a284ca833f 0x67a266c345099d 0x1364265419f89b2)) (q (w 0x133626c84cc8997 0x4ba267c1d111f5 0x12dc50a412f8976 0x1c5e25d8a5a8e07) (w 0x10f422884490d3d 0x110c0a483ca8893 0x255c49c86b308ee 0x114652f89270ea6))))) (q (q (q (q (w 0xb7a398c1b504c9 0x148c2be473d8cfe 0x1cfe2b1820d0332 0x16623a2c10314e5) (w 0x2c0c6475789a6 0xbec19c475f801e 0x103c059859a8f5f 0x1fa61be88d08fcb)) (q (w 0x1fb6282850711a1 0x1ec23f8c8c30d15 0xca43fd47f58652 0x3344bac7b111f7) (w 0x187c33749d98196 0x177c4a0843e942b 0x28d607e82de9283 0x1cf43224a4385f6))) (q (q (w 0x295e01e89008e7b 0x167a503c425140d 0x1ec252dc59b084e 0x14c1d84a6b829e) (w 0x2a2e1e983cd14e7 0x2034518870d0ea5 0x8442b04a9d9016 0x3443104a9f8c16)) (q (w 0x2a8e0a88aa181ae 0xf42552c30d0c45 0x248c23a4aa78722 0xc1424981030c02) (w 0x248e1a886a68927 0x2aa61ae8353131d 0x14a2555c3f11519 0x1fc419e4aad898e)))) (q (q (q (w 0x2ac648c833a955f 0x23b2559c1c70c45 0x192c0a648ed87e2 0xcf445c85e0956b) (w 0x15ec2ba82250a02 0x2ade31086c29173 0x3c008800b12cd 0x2aee1f8859c9573)) (q (w 0x31c0ad4abd8486 0x2b060ee88d0957f 0x29b2517ca2f0ae9 0x29b6405880d0a86) (w 0x2ac2561c50f1475 0x15d42be8541044a 0x150c4064ab18a1e 0x2b1e2ba880c958b))) (q (q (w 0x14ac564c0470741 0x2b361f884809597 0xe6a567c3210ff9 0x29bc2ff4ad187fe) (w 0x2b562a085fa95a7 0x250256bc6930671 0x1fc419c4941819a 0x8944bf860095b3)) (q (w 0x2b6e52f8963129a 0x14c003837107a5 0x2b763a483b100a7 0x112256fc5870bfd) (w 0x132c35386f506a2 0x1c84366858b098e 0x11262708a5f11ca 0x182c3c984310275))))))) (q (q (q (q (q (q (w 0x2b8607c8a9701fe 0x1592525c24d1495 0x14dc571c53f040e 0x2b9e066843e95cb) (w 0x1c4a4a0c2bd1281 0x7fc574c5530d3e 0x1934380850a95d7 0x13c015896695db)) (q (w 0x1534468404f88f6 0x4844b3447b8a9e 0xa1455c41238246 0x181c305855d0a9b) (w 0x2bbe2e18a0d0bd6 0x2bc631086a906c9 0x170c579ca9f0c0d 0x2bde07c848095eb))) (q (q (w 0x181a4ffc12f13fd 0xe4423e4af98b86 0x2b9257ec3f115f7 0x3e40974ae5874a) (w 0x2c062d085ea95ff 0x29ee2d085a314f5 0x1732581c28d0c19 0x27142ed4b05851a)) (q (w 0x181c582860c938b 0x67c1ab843c960b 0x64c32a83f10d3e 0x131c160861b0b32) (w 0x1ff4296852903ba 0x12345418a0f0a82 0x203c3e687ff100e 0x134c270850a960f)))) (q (q (q (w 0xfc432985990e02 0x2c1c238837f07ae 0x7241a784130b7a 0x22dc4ab870b0bb6) (w 0x249c52f88c71272 0x1ffc403880b0732 0x159c40788051002 0x14426881d4960f)) (q (w 0x2c1c584c0510972 0x2c1e401880f1022 0xb7c21e810f1551 0x296c2cc824307e2) (w 0x14a41a781df098e 0x15043fe82f50a5a 0x107c5418a0f0c16 0x1ffc4038489091a))) (q (q (w 0x2aa61cc85a10f9a 0x2c2e29481f70aad 0x131c3888b0d8a5e 0xf6c1eb85990d36) (w 0x2aa423883f107e6 0x18ac49c89570e16 0xe64308892714be 0x159c40987ff100e)) (q (w 0x2c244054aa98b42 0x20044018b071552 0x2c1e4078813100a 0x253a584c5411559) (w 0x274c2014b0f82e2 0x2c4e58384e69623 0x29962448a650c19 0x11dc02180990c41))))) (q (q (q (q (w 0x1a8458ac3990a5a 0x11c41a9835d091a 0x255c385843d087e 0xe644938a5f1272) (w 0x15641a7880b0826 0x1f343ff88070a82 0xb1c534843e962f 0x249c4638939055e)) (q (w 0x2a0c5828a7b0862 0xfe458b85810912 0x287a534c8011022 0xf0c2384a1f8732) (w 0x297c49c8957087a 0x139c5348b17924e 0x29a6400880307f2 0x23e428081a109f1))) (q (q (w 0x268c3fe824d0bc2 0x1ec419483250ff6 0x2c6e035898e9633 0xd441e583db007e) (w 0x160c2ed850109ee 0x2c64570847707fe 0x14b41a784c91012 0x1ffc40385410a52)) (q (w 0x149c26b83990f9a 0x15644058ae18b02 0x2c760e4850a9633 0x2c864638b1f8bb6) (w 0x249c45b84c90b06 0x1a6c3808711161a 0xe6450f83f70ca6 0x1fea586ca5f0e16)))) (q (q (q (w 0x2c8e19487fd049a 0x2c5a534ca691025 0x29a45894b2587f2 0x129c1a74a69900a) (w 0x2c9e1c884709627 0x3a426883f10a6e 0x29a638d8a689653 0x2b82595c6230e29)) (q (w 0x19ec45b870b07ae 0x249c52f86b50df6 0x104c21588e50c22 0x204c2ac834f1016) (w 0x1822570c811088a 0x5c42d087930632 0x8f42808ab90bb6 0x1d842bd8575047e))) (q (q (w 0x249c50d88b707c2 0x10ac4fd4b2d9026 0x20445708b2c93f7 0x2a342944ae1888a) (w 0x2a361cc8a5f0e16 0x2a32597c1730989 0x202c1a785bd0846 0x2ae2546c54100a2)) (q (w 0x27ec2314b31847a 0x2b844078a8d1667 0x29a427388131002 0x1c2c58c4a8d900a) (w 0x1ad437d867b116e 0x2394308892714be 0x2c664fd8b0495c3 0x1114408858115c2)))))) (q (q (q (q (q (w 0x2b842228b0695c3 0x2a34244848d0916 0x20144008a6909ce 0x28ac23b44e79026) (w 0x2a360b9877694d3 0x2b861ed83d71619 0x17ea583c1730671 0x5b45284b0d8a86)) (q (w 0x17fc0ff8552966b 0x1c442a94b378bf6 0x2cee28884f69673 0x2cb640985591659) (w 0x176c2fd85011331 0x22dc59685a31333 0x2cb652f894d124e 0x9d40e4854b0325))) (q (q (w 0x1a7c2ed85fb0bfe 0x2b841fb85a31432 0xf5c596880b143e 0x22dc4a6871b07b6) (w 0x1ffc403892714be 0xf7c40688110f9a 0x2cb60bb896495c3 0x1dda59ec4bf15c1)) (q (w 0xf843b0817b146e 0x2c12273c4e702ba 0x2c544054b3f869a 0x1f343ff85410ab2) (w 0x2c5459f84e6962b 0x10f41ae83530d42 0x1c2c40183f9087e 0x1b3437d8693116e)))) (q (q (q (w 0x2394308892714be 0x11ac1e087ff100e 0x123424488110b02 0x204c24887930916) (w 0xf7c4068ae1091e 0xe142ba4353967a 0x2b86186819289cf 0xd3a58ac2250679)) (q (w 0x13445484b3d8826 0x11d401e83ca967f 0x13bc00e839b0c26 0x1f7c37a84cd0882) (w 0x255c35a83d70d3e 0x297c472893913c6 0x2c5c1f983fb124e 0x2d0e4048b4186b6))) (q (q (w 0x1441a68375167e 0x1ffc40385270ab2 0x20341a9880f0f9a 0x200c58b83f107be) (w 0x5c1e54b458e36 0x24045a3c35d0882 0x14b402183db07ae 0x255c38586b508ea)) (q (w 0x249c52f88e51272 0x15045a2880b0732 0x200c58b87cd100e 0x13444044b458e36) (w 0x3a41ba84b91682 0x1f343ff88070a4e 0xfc4407846b0782 0xd6c0cf4b41962e))))) (q (q (q (q (w 0x10c5a4c3cb0a5e 0x1bd45a38613007a 0xf6c1eb869f0fbe 0x255c38586b508ea) (w 0x249c52f88e51272 0x2d145a0880b0732 0x200c58b83fb07e6 0xd4c3e687ff100e)) (q (w 0x5b43fa4b418e36 0x2d2e2688536968b 0x16ca5a6c4bf1681 0x13f25a7c5e104ee) (w 0x2d3c2ed4b51835a 0xdd45548a9a969f 0x131c0cf86f50d3e 0x156440583990a52))) (q (q (w 0xf043ff88070a82 0x123c409848b091a 0xf7c4068809101e 0xd4c5a08b4d1006) (w 0x297c3858927116e 0x268c2738b509553 0x2ae4463834f0a26 0xc6c18c85a10b7a)) (q (w 0x1224554860d1506 0x204c40784910f26 0xf7c4068809091e 0x20441a98b41169a) (w 0x1564296880a86a7 0xbd43404aa98a82 0xfc554860d14ca 0x2d1c1e583db1202)))) (q (q (q (w 0x1ad421e846d08de 0x239431589390e16 0xd6c308892714be 0x200c1ef880d06a6) (w 0x123424487cd100e 0x2d345a0848f1026 0x1a062df859a86a7 0x2d061e085591449)) (q (w 0x1ffc40383db0695 0x9d434f8ae0969b 0x176c2fe81c90a0a 0x1b0420285a31432) (w 0x2d044098499169a 0x1f343ff88070a82 0x253445b8489100a 0x27420b83f114be))) (q (q (w 0x249c49c843d0882 0x28bc3034ae186b6 0x168c4e24a2f9022 0x1b042028a2f1026) (w 0x27457083b9169a 0x22dc21e8441082e 0x20441ad89271272 0x1c6c401848906a6)) (q (w 0x7242d988c6938b 0x1cb45a7850b0322 0x22dc329869f0e02 0x2ab427b4191924e) (w 0x2ab628883510786 0x104c20b834f087a 0x159c3ff88070322 0x1c2c49389391012))))))))) (q (q (q (q (q (q (q (q (w 0xb140c94ae194be 0xcec19e826d0616 0x201c112823f1572 0x16142954b418f9a) (w 0xb1411881f305ba 0xbd418987fd0676 0x178455c85a10c16 0x15f428085130bb6)) (q (w 0x199c36f849f1682 0x201c329869b0d3e 0x1d842b384890ffe 0xd4427b4b418be6) (w 0x105c1a7843d0a22 0x160426b8b410826 0x157c2ac880b15c2 0x18ac34988090be6))) (q (q (w 0x249c45b89390c22 0x2b862a08a5f0e16 0x28ec59f88ed1175 0x1012476c34d0a22) (w 0x2d0621e8441013a 0x14440585290786 0x2024407819f11da 0x2c7c50c48ed8a82)) (q (w 0x1bd435f88ed0b46 0x194c34f87df0e02 0x13045708813092a 0x201c1ed83d707c2) (w 0x200c1a988110ffe 0x24e44e285670e36 0x297c3858927116e 0x34c068897491db)))) (q (q (q (w 0x1ec408b815a92eb 0x144445d4147828e 0x14a44054ae180a2 0x2d041a883c315c2) (w 0x1f7c37a86bf033e 0x1ffc40383db0d3e 0x2b8640785411012 0x8942ed85f90675)) (q (w 0x13042ba857b0a02 0x249c45b86110d26 0x249c45b8b20963f 0x57403081469643) (w 0x45c2414147818e 0x201c58f8190969b 0xee43ff83db0ace 0x194c3808b20963f))) (q (q (w 0x204c24c85a307b6 0x1ffc4038b1f145e 0x159c38d84891022 0x23b449388b7138a) (w 0x12545178812938b 0x249c45b88ed138a 0x22ea476c71b0912 0x2ae41a7851309ce)) (q (w 0x2554101828d0b7a 0x27162ac860d0c0e 0x2c7e08e83ab0905 0xd2a4e9c9d31681) (w 0xfc436080e906ea 0x1ffc403843d1682 0x101c0744b51901e 0x45c2404b53869e))))) (q (q (q (q (w 0x176c58e85de96ab 0x2d5e3298701163b 0x127a5acc3191571 0x166236fc69b0dbe) (w 0x131c27b4b5b87e2 0x23b45294b5d8b16 0x162c051840091db 0xc5c3fe4b5f8b1a)) (q (w 0x1684310860b03be 0x1ffc4038b570d42 0x14445ae4b618f9a 0x2d8420985a5069e) (w 0xf0c404852d12ea 0x10fc1a8835b06ba 0x28943c983f1087a 0x15042ac880b02e2))) (q (q (w 0xf5c51f8813145e 0x1c2c4a686eb07b6 0x286c49c8723116e 0xf044938a5f11ca) (w 0x200c1a988051022 0x25d647683df101a 0x1e4a517c5111215 0x2d862528b5d82e2)) (q (w 0x25343758a3f1026 0x297c4728a1b116e 0x20144088975124e 0x25d6476880306a6) (w 0x9d40e4837515d9 0x176c2ef8a9b03fe 0x1f3440385fb0bfe 0x2d4a51fc8091022)))) (q (q (q (w 0x2d4254dc8bb0a22 0x2a6c51f83510b5a 0x200c402881109a2 0x28fe4068809101e) (w 0x1c1c2a582750c45 0x17ec2ff85db0392 0x249c45b88c71642 0x178254dca5f129a)) (q (w 0x64c2ba8501058a 0x2d041e185290a96 0x1f7c37a86bf033e 0x16bc2d68ae10d3e) (w 0x201c51f880b1536 0x20441e087cd0ffe 0xf7c406880306a6 0x249c45b893912ea))) (q (q (w 0xf6c52f894d0e16 0x17fa51fc8ed07ae 0x297c4a688c70662 0x2a6c2d689d29537) (w 0x1ffc4038a3f06b6 0x25d440183531022 0xf6c49389391436 0x268a51fc8ed07ae)) (q (w 0x231c3fac16d0fea 0xd3c2a08aac9537 0x168420c8607087a 0x2714209880b1536) (w 0x1ffc40388090322 0x249c49c8a1b101e 0xf5c1ed8a5f0e16 0x6461ef880d1026)))))) (q (q (q (q (q (w 0x1e4c0a38afb0795 0x10f422083f102e2 0x24e450d819106b6 0x2d8447286b5124e) (w 0x25d450d8a3f1026 0xd4c40288111006 0x1fd42ef419191da 0x1fd6301857486a7)) (q (w 0x23b62ff89110989 0x244659f834d01d1 0x25d634f8713166d 0x2c320c8c71b0321) (w 0x2b8c5a549c58b46 0x1cc0ad4a3f89a2 0x1e4c3b080e3022e 0x5cc0b881750eee))) (q (q (w 0x13e2039c7b102ba 0x1312071c4ff070a 0xbec5874a4d949a 0x1ec424e8a929537) (w 0x49608f81250f26 0x12e2549c069131d 0x242c5294aad89a2 0x2bee1c4890a95c7)) (q (w 0x1042586c68b0679 0xcea587c4830162 0x2c8619487b102c2 0x12042ce80f91265) (w 0x2d8617e88ac967f 0x2d8e1d6800d081d 0x10f25b2c0d70735 0x25bc0db4b6786b6)))) (q (q (q (w 0x2dae1f8843c96d3 0x2d925b6c5d70bfd 0x11cc2218471020e 0x2b5656a857496cb) (w 0x11ec162822d066d 0x18042ff85af0b5a 0x2dc62888a3a96df 0x2dce24083f10b1d)) (q (w 0x26664a688b71331 0x120a5bac3910905 0x104400680b1075e 0xc5455c4b77944a) (w 0x231c4d8833896f3 0x14c45a687929363 0x2ac453e8575093a 0x299c2214b4d8a1e))) (q (q (w 0x2ae422f8583018a 0x146c2fe834f09d2 0x15f42a0855b0a02 0xce411282af0af6) (w 0x278c4a686930676 0x249c52f86111272 0xbf45a6880906b6 0x3163d881910782)) (q (w 0xd3c22f84270d89 0x29445a64a678902 0xfc45aa4b4d8f62 0x24e424e843d0f26) (w 0x2dee1ad89271436 0x113c5bd8b4d1011 0x1ec41e080c50eee 0x33430a40c58322))))) (q (q (q (q (w 0x280c3bb868b049a 0xca4230833b0ff6 0x204c3d889eb14a2 0x89430ac34d101e) (w 0x3140c885190afa 0x1ec4514880f1026 0x1e4c24e8ada818b 0x113c3bb8b2d02ee)) (q (w 0xf045a6880916f6 0x5de0c888130f62 0x6443d886151451 0x3140bb8519139e) (w 0xf2a062ca530322 0xfc41c88443028e 0x48c3c984810906 0x1acc3d8807302e2))) (q (q (w 0xd6c49387531272 0x11841a689ea828f 0x1cc3bb812314ce 0x51c404850f02e6) (w 0x31452987b10322 0x2944157833880e7 0x25d42d080c58bd6 0x1114223844b07ae)) (q (w 0x184450d894d0d26 0x1ffc403856714be 0x51e52985270322 0x128c1a7846113d5) (w 0x5cc0b887770f26 0x76c16e41778a1e 0x1fec2a0824d0a72 0xc941948a850ffa)))) (q (q (q (w 0x297c33f87b114a2 0x25d6251834e8c2b 0x5dc30ac4d50c29 0x204c24481470322) (w 0x1ce0398a53101e 0x51e327866303c5 0x4aa039c0731005 0x64452981778ab2)) (q (w 0x15ec112833a9453 0x299e2ac860d05ea 0x1fec12682fb05bd 0x2b6e19283290ffa) (w 0x18443498a6714a5 0x5c453181ec94cf 0x14dc29c83ab0406 0x135452985590c1a))) (q (q (w 0x298e4028a671452 0xf7c40685191215 0x298e53189b714cf 0x1ce402819100e6) (w 0x13e4194803116d1 0x14a2596c50f09ee 0xfc41c8858b0bea 0x1e4c08b84810906)) (q (w 0xc40db4b4d893a 0x16441f88a2496d3 0x2c8e1928b2296f7 0x120c1f88391135d) (w 0x2c8c5bd49af8902 0x202426489270e46 0xf041ef880d165a 0x13da5bdc1911016))))))) (q (q (q (q (q (q (w 0x203a5b4c4f916d2 0x1ec440284d716f6 0x2b0c4064b7b80e6 0x3125bec19107be) (w 0x18443498a1b088a 0x253452885ff0b42 0x11841c740c594be 0x25d41b98519006e)) (q (w 0x5d43bb87930ec2 0x1c062817302e2 0x3e41f88487075e 0x29b43fe82df0b22) (w 0xf0452883251646 0x132424487b10322 0x297c33f89270e46 0x204c5be880b1012))) (q (q (w 0x2da41c18a54818b 0x64428a832909ee 0x2dfe22285ea86e7 0xce450d8b81855e) (w 0x163417d81710b42 0x1c8c1928b230ffa 0x2e0e3088693124e 0x180c1578b150afd)) (q (w 0x203428c85e70bde 0x122450d83df088a 0x2c5630886930322 0xdcc40484c91705) (w 0x3144db84a50f26 0x202c26b8b7b0912 0x1ec4407819100e6 0x28144f54073900a)))) (q (q (q (w 0x13e401889670812 0x109c4f540c589ee 0x15d21b9c50f0d8a 0xeac0628b7b8a62) (w 0x31628784810906 0x29542f782a716d1 0xc45028b8389f2 0x11f2502c4f709f2)) (q (w 0x143c502837316f6 0xcf415785e8970b 0x2c42118410970f 0x2e145028b7b08fa) (w 0x6441e0850f018a 0x34422140c594a6 0x16a459b4a0587fa 0x184c38987df092a))) (q (q (w 0x1a40358a050c3e 0xd6c1e583db07ae 0x201c23e83911006 0x1c4e29387cd0ffe) (w 0xa0c00481b90559 0x109c2e789c10a36 0x1fec16685eb0bde 0x113c06380d90eee)) (q (w 0x200c1ad843d0886 0xd3a0dcc3f11012 0x6e438949c18a32 0x159c4048813101e) (w 0xf6c1eb8a928e27 0x281421e83cb07ea 0x10f2549c35b168e 0x200c1ad8a9315fa))))) (q (q (q (q (w 0x1ffc4038713088a 0x294c404880f0f9a 0x24e44a686b3018a 0x6444938a5f0ea6) (w 0x7b2062c80500e6 0x10d42c5471380aa 0x2cde28a84f695fb 0x2dee27b838314f9)) (q (w 0x2e16230845f069d 0x1a458d4b898eee 0x281454983cb088e 0x2a4e1eb83db06b6) (w 0x27ac58dc4451435 0x5b455889650946 0x64428784891026 0x1b1421789ea92cb))) (q (q (w 0xbbc3894b8b8a1e 0x14fc243855b05df 0x6e454983910a6e 0x1f343ff88071006) (w 0x6e626a8809101e 0x1c4e1a6851913d5 0x249c49c81b90321 0x6e64b287530d66)) (q (w 0x11144b2c16d0989 0x122447286eb0372 0x201403980c514a6 0x6e6587847c818b) (w 0x25de2ae89770c19 0xbbe4bb82ef0a7d 0x20140c88a630189 0x25de17e8338818b)))) (q (q (q (w 0xcea531c11b0901 0x143c5bd4b0f85fa 0x13a41ad8802971b 0x2e462878b82971f) (w 0x2a4e36686b51525 0x121407c8a1313fd 0x162c1f88a930722 0x14042f785e70b42)) (q (w 0x1ffc403835b09d2 0x64440186290f9a 0x249c39189e311ca 0x2e44404816d0992) (w 0x1cc4078a530322 0x2014062880b09ae 0x171416485e893ff 0xf045c68a529727))) (q (q (w 0x187c32e4b958322 0xe740e1801d034e 0x13bc50287170882 0x201c1ad8a9309d2) (w 0x1b3426487cd0ffe 0x70e20b86a0834f 0x249c4f181a71005 0x11145ca880911ca)) (q (w 0x135c039880f13fe 0x2a524ffc0c51016 0x112c223869f0e0a 0xd6c54981a7072a) (w 0x13243e687ff100e 0x249c2b389e31006 0x2df44048a5311ca 0x202c40781910ba6)))))) (q (q (q (q (q (w 0x1e4c0b18b14834f 0x27fc0d389b7094a 0x1ce0398805018a 0x3162e283130c15) (w 0x120a0d3c65b0351 0x15b430042ef85de 0x186c33081e0872b 0x249c391858a8cc3)) (q (w 0x132c591859093ff 0x1bd430a852709c2 0x288439183930d3e 0xfe43ff8807124e) (w 0x123c59284470896 0x18563d8880f00e6 0x11cc1ae81070735 0x185436686fb16ca))) (q (q (w 0x1f3440388e51442 0x2c94223844b07f2 0x203c0398813091e 0x18560e9857c86bb) (w 0x2a4e2ba855b1572 0x2ae21aec35d1005 0xc6c3064b1594aa 0xd725b2c55d164b)) (q (w 0x28345ac4a299452 0xb2c2f74b598c16 0x15dc0e985ee96fb 0x3d25cac5590a36) (w 0x242a5cbc2d1006a 0x156425c4b998a02 0x28a426a8a531737 0x1cc23583c106ba)))) (q (q (q (w 0x1ddc06687fa86bb 0x263a5cec2cb05a2 0xd7c1aa80430a92 0x1324274852f0a52) (w 0x1d3c529850f1012 0xffc37d89e30e16 0x23944938a5f07ee 0x1f343ff8807143e)) (q (w 0x202c1cc880f0322 0xd562808073091e 0x2b1a1afc50f14a5 0x16842fd85410a86) (w 0x64446187410bce 0xd54039848f1016 0x294a1aac35d1026 0xc6c55c4b9f8aea))) (q (q (w 0xd7c0c84ba18632 0x77c1ff86209747 0x299435087fd14d2 0x1ffc403848d0916) (w 0x14a42a0852f0f9a 0x20242648b8e94d3 0x203c49389e31746 0x2e3e280835d1016)) (q (w 0x2e7c529855f1629 0x2e7e2f385c5162b 0x1fec1668b070eed 0xabc2c682d5049a) (w 0x1ff42f385ef0b42 0x14a4297854114ca 0x1c2c5cf88090992 0x249c52f868b0e46))))) (q (q (q (q (w 0xe6426b880f1186 0xd54039835d1016 0x2c525cfcb8f0322 0x179c2e2835d09ae) (w 0x2c561aa8191171e 0x18ec54b86850221 0x1ff40f0866505e6 0x16842c6824305b6)) (q (w 0x76c0fb80430bce 0x11d4294852f01f2 0x1bec391870b07fe 0x23944938a5f143e) (w 0x2e7c58a88090992 0x203c0c88355171e 0x1cc1ae880b0732 0x7861fb8ad08223))) (q (q (w 0x12242488b650f25 0x4441e08b7a85e7 0xd5651484d71746 0x200c1aec3f916cd) (w 0xd5440488e50d9a 0x4444078073088a 0x4463aa835c80e7 0x2dea1aac723124d)) (q (w 0x8f43b0468589a2 0x2da23aac3e10af6 0x13445c14a2994aa 0x14540288aac95a3) (w 0x2c564db81ae955b 0xbf45584b6780a2 0x182c5d087929563 0x2d725c7c4890922)))) (q (q (q (w 0x3240a64b9f9742 0xf6c1eb8a569747 0xe645a3874f0796 0x1ad436686fb06b6) (w 0x3a447288091016 0x1f3440383890a1e 0xf7c40680730322 0x123c4018b1707e2)) (q (w 0xdd45a14a57888a 0x201c29380e90d0a 0x16041e087cd0ffe 0x111458b83f100e6) (w 0xf437a8b489687 0xf5c480869f0086 0x1c2c5a3874f07b6 0x297c35a86cd0df6))) (q (q (w 0x2d0c405839911ca 0x200c58b83f314ae 0x1f343ff8807091e 0x295e22280730b02) (w 0x166258bcb531009 0x2024269835b16d6 0x1b341ef880d0a1e 0xe242f18b1711ca)) (q (w 0x1cc52b84450322 0x27643bb4b179006 0x11041f880e908c2 0x2e1a4ecc445087a) (w 0x2ae43bb85bb02e6 0x156c112823f08c2 0x15d42be876100a2 0x2764367869307c2)))))))) (q (q (q (q (q (q (q (w 0x20241ad83df101a 0x1cc0c883c10d0a 0x2b82342cb171006 0x2dc41eb8575167a) (w 0x200c22285811012 0x2b563a08ad493b3 0x12544e94b3d9186 0x16841ed83d7167a)) (q (w 0x134c21e83f10b32 0x20344ec84e106b6 0x297c366870b07be 0x200c58b868511ca) (w 0x1ffc403881314ae 0x1a1622280730b02 0x1b2c26388d309d1 0xd6c059843d0b36))) (q (q (w 0x20241f88423081e 0x14041c48aad01d2 0x200c2db84450782 0x1cc342819115c6) (w 0x299c5b346cb88d6 0x1a140c886cb100a 0x5cc5c446cb80e6 0x295e22289d99436)) (q (w 0x2af421f4a678322 0x1a2c496893f053a 0x1ddc3fd81730672 0x2ae41688b9d0596) (w 0xd7c2f482af050a 0x6bc30582f50422 0x16dc2228a670912 0x64403986851006)))) (q (q (q (w 0x16641f886f886bf 0xd7c40484d306b6 0x1a142db86cb1006 0xd7e0c88073088a) (w 0x1684461848f15a9 0xf7c406850f0d8a 0x287a342c35f0322 0x1b2e40584d316b6)) (q (w 0x17ec55c85410ea9 0x2a32533c5a10b76 0x13a2546cab9059e 0xe4429b84c70786) (w 0x3a402883f108e2 0x1cc52985190d96 0x239437d848f0322 0x1a14404892713c6))) (q (q (w 0x20321e1c5011026 0xf0c2dc83df1382 0x2cc21e1c19100e6 0xf842bf876103a6) (w 0x17ec2a083df101a 0x179c2f785a10b76 0x230c3a083c30aff 0x123c1af819100e6)) (q (w 0x14645a943c39026 0xf0c402819114a6 0x5ac2cc468580e6 0x299c03983c3100a) (w 0x143c28d851909a6 0x64434283df101a 0x230c3a0881300e6 0x1cc46187410afe))))) (q (q (q (q (w 0x15fe409835f0322 0xd6c1ed84bf13a5 0xf7c406850f1012 0x1b342c087ff100e) (w 0x204c24c849511ca 0xf0c0c8857f1006 0x2b842ba468580e6 0xd2c3608b4106b6)) (q (w 0xf7c40683db097e 0x125424c88030d0a 0x297c2bf86cd0e16 0x16043ff880711ca) (w 0xf0e03983c31026 0x2a4a2bfc16d0e85 0x1a162f385ef0b76 0x2e7c3a1c55f0c11))) (q (q (w 0xa145bc49d3951a 0x203428786ca94a7 0xd7c2db85e707be 0x1b2e0c883c300e6) (w 0x156430487550a99 0x5ac36588048eab 0x14643aa84d30b32 0x28341ef880d0a1e)) (q (w 0xf0c2db85eb0bce 0x5ae0c8807306be 0x6bc30582110a99 0x28342f5816b0912) (w 0x1cc1af83c30b6e 0x1f942cc40738322 0x6461c888dc82d7 0x24741afc43d08e2)))) (q (q (q (w 0x13c457243c3927e 0xe943a483cd0a1e 0x3e40ab8a6a8a9b 0x24fc21e83f1090e) (w 0x131437786e511c2 0xf441a8862d00c2 0x1b2e0398801079a 0x1d223aac04713a9)) (q (w 0x236a3f2c3cd0706 0x1bec1af48dd8846 0x1cc40088e50d9a 0x29aa4eac3f906bf) (w 0x29aa533c06100fa 0xfc424380f90246 0xac1a88061087a 0x7b2535c3cd07a2))) (q (q (w 0x6fc4684a93840e 0x8c43268666955b 0x2af62e189f28ccf 0x2af256ac4a715dd) (w 0x1c44b34abd869a 0x1aac1d14ae180ee 0x149c1d98ae38fbe 0x2c5e02287ff100e)) (q (w 0x1ec430980db11f5 0x1842218aa30132 0xf341e886d506a2 0x1cc40087cd0ffe) (w 0x164413985b48133 0x26435048fb8b16 0x2c5c40583970fbe 0x112c03987ff100e)))))) (q (q (q (q (q (w 0x27543668629088e 0x11c423980450722 0x203c1fc88e50df6 0xe5e2278b2e8133) (w 0x2a345cf855d0c11 0x26604c880293ab 0x2a364db8aef0371 0x27ac217842711b5)) (q (w 0xd9c546854d0bce 0x2b9a217c3a5079a 0xa9c0db454d889e 0x1cc2178800854f) (w 0x10be52b8099100a 0x2a362f782cd1451 0x16ac573c22d0c45 0x15c42fd86a103f2))) (q (q (w 0x2034536854307ca 0x1ddc54685010a1e 0x201c2258447089e 0x1c643a087cd0ffe) (w 0x15c2577c80b1186 0x203453685430666 0x1ddc54685010a1e 0x1c645778a1b02e6)) (q (w 0xd3a199c80b1186 0x2bbe4db8a8d95ea 0x135c5c185150a1e 0x2bd4199881295eb) (w 0x203c401842f09ae 0xcce04c880514ae 0x16842fd8a3b1589 0x10be409880b0bce)))) (q (q (q (w 0x6e42f3860313d5 0x1d241e6834d070a 0x27ae26a83a50a6e 0xcec50d85f715f9) (w 0x15042bd82250c5a 0xf4c1c88a9d0a52 0x14042748351079a 0x1cc4008813085e)) (q (w 0x230c3a0868b0992 0x1c2c493872313c6 0x10be407880b14be 0x17de4db8af9069d) (w 0x15b417a8b9f0675 0x2b162a0868b0c12 0x18843d8804302a5 0xff421d8b230d42))) (q (q (w 0x16842c5858d07ea 0x147c4068545158a 0x14bc2a085f70a32 0xf4c1c880610a52) (w 0xd441b08357079a 0x1ffc403850109d2 0x132403988010f9a 0x1c8c4f188e50c52)) (q (w 0x230c52f870b124e 0x68c01e89908a8b 0x2ad414f8971034a 0x91c3d880d902da) (w 0x1fec1fe8b2303e2 0xb442c5858d1572 0x16842e282af059a 0x1ddc2a285e70bde))))) (q (q (q (q (w 0x1ffc403842f072e 0x230c37284c90f9a 0x202c49387230cee 0x230c5624247901e) (w 0x200c4f58246885f 0x1cc40088051012 0x91e52b80990666 0xd92199c9750905)) (q (w 0x151621f843d003e 0x1ba204cc0991009 0x14fa373c6e71332 0x27ae1d489999156) (w 0x295e2ac8afb1665 0xf3246ec42b11b9 0x1b2c4014ac586ce 0x20041d2871b0d97))) (q (q (w 0x266123809900e6 0x120c027c0b1009d 0xf4a57cc3a511b6 0x24e421e835114e6) (w 0xfe41c884710dae 0xf0c37284c50daa 0x20141fc80731002 0x203c40186cb14e7)) (q (w 0x2bf631683d28d97 0xfc4240811b16b9 0xd9c21e8967136e 0x204c57e835106da) (w 0x23943a086cd138a 0x202c4068a1b1186 0x271653980731002 0x1ddc07c80bf0169)))) (q (q (q (w 0x22dc3d88a37029e 0xaa4194869311c2 0x1bbc37484090556 0x13141a78967036e) (w 0x74428880610052 0x13fc27b83d315fa 0x294205fc0731002 0x1cd44a685ff12ca)) (q (w 0x168c28086e70bb6 0x2642154c8131476 0x71412481fb0076 0x2a6c16f81330672) (w 0x5340a780d705f6 0x1a4c47086410c56 0x1ec40b184c50dde 0x49c09087930ffa))) (q (q (w 0x26dc24080f90236 0xd3c04b84090552 0x2fc1b6836712ce 0x201c36583a7138a) (w 0x1cc40087cd0ffe 0x203c26b880314e6 0xaa62d185fe817f 0x91c408871b017d)) (q (w 0x22f426240bf8132 0x15c40f9852a8557 0x1a7c0e081930a8e 0x16942d385e109d6) (w 0x197c28183e907ca 0x1f343ff8807101a 0x230c39987190992 0x297c385892713c6))))))) (q (q (q (q (w 0x11c4c746419012 0x1504294852b0766 0x7428085050aea 0x110427483f507fa) (w 0x2bf41a884ef087a 0x200c38d8a1b0c82 0x20043e687ff100e 0x239436684c900e6)) (q (w 0x297c385892713c6 0x203c40588111012 0x1b2e32986a48c83 0x91c04c80bf0c81) (w 0x2fe1148ae68133 0x91e28381a309d5 0x19063d880f9029d 0x542373c5870539))) (q (q (w 0x144594473581b2 0x25961b380e8917b 0x3a44e2c40b069d 0xdb41b38967146f) (w 0x145451b8ae094e7 0x27ac53988bb07a6 0xd442744a3789a2 0x18b454283d30ad2)) (q (w 0x1a7c37a84cd02da 0x1ffc403835f07e6 0x1cc40085270b02 0x278c1f483e5098a) (w 0xe9436a4a85924e 0x204c4018a85100a 0x1d8451b8809098a 0x264464880d07da)))) (q (q (w 0x11c236ac0731002 0x16c251bca311556 0xf4a542c69f0e5a 0x10fc1a880d90252) (w 0x9ec5428419087a 0x23943a086cd0bf6 0x2d143fd8a6d1186 0x1cc40087ff100e)) (q (w 0x200c406880b0a86 0xfb41f283e90ec2 0x204c36a88c9098a 0x204440680990b02) (w 0x253 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(21,13893189767),(39,986404330763829403),(40,1094505017351143598),(41,1035941727373426827),(57,11677712463),(62,113810124980367),(64,849296387822251527882794557522),(76,133052584673372),(95,15089945614031377539106),(98,1139547609687875765),(113,127008761258150),(116,1094503916161794222),(136,34760417766588171598618703),(145,986383986577334406),(146,871575983245397609599373918296),(148,76171181856569330760384600),(149,136905372827879),(151,10551929453568162258970),(163,262473513392650549699564290058),(181,1099011914909565140),(187,1139547611097555175),(191,80273610948643),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,13892149319),(201,14905419600110310195234),(202,95117554827398),(203,99515601338502),(207,194621209362531),(211,1765467131706925062),(212,1324114368224616454),(215,1139547611231781084),(219,819750800968704134),(220,1089992070801293514),(221,1035927981128999046),(225,123314123368387317909225538),(234,1117025214578606280),(240,2332724719933924086383570313297926),(241,1342130966025822218),(245,8966176068551625236614),(246,837765199746654346),(247,1053944578930204810),(291,13208413748962376736809),(297,11289668611578937106450),(298,282280554095039643588122443794),(299,11289920815357093109778),(306,837769598330101906),(307,1089973376620331187),(308,1089973376486105234),(309,1089973376620322962),(339,833261599850815622),(340,14020088512500852293692),(341,1697908742739918880),(372,851278747542053002),(374,119860593516715),(375,76473229078274415552708782),(377,9335110942878587396187),(409,986399382491603098),(421,14794739153262386675778),(425,13872735236292984111137),(426,3039326),(430,846785747288966696202599587919),(431,52591741555503425898864722),(433,12027664488512367419398),(434,12027736546106405347334),(441,76171514204273961841918163),(458,14020088508101262016561),(459,1585318752055648281),(461,2028466290842674116885172300431366),(464,12175256455500821782538),(465,12175328513094859710474),(481,1022601037829291431183266799698),(512,12470404365078758055954),(513,12470512451469814947858),(514,12470512453668838203410),(535,76473560885451967284748382),(548,185597557002297008916354344728745088194669207035150402),(552,232760233658150531925342208031),(573,20771479616325677961960456857401491490),(585,37782916783065480691146781),(604,1062978719844090062),(613,194620672491619),(614,194621209395299),(615,136355079839911),(617,15705358563),(618,16242229475),(619,16242262243),(627,132506990485703),(645,13282160193960348811304),(646,13282196226605859799080),(674,6937391252185562137352696987500616),(678,12617996332616565317657),(681,13429734148749316948012),(682,13429788191944845393964),(683,13429788193594314162220),(703,12550783009),(728,13724918087124272185396),(729,13724936101522781667380),(730,13724936103172250435636),(763,1139547610761879752),(776,3539038),(777,14351864145614343323654),(778,132506721919145),(779,14499438098204019736582),(780,14647012050793696149510),(781,14315123789751604543522),(782,2312442300355490579888528234397714),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,1697925786780794940),(787,3481969),(788,3514655),(789,3547451),(790,113811131588641),(793,3186967),(797,3318043),(798,3416349),(799,3514653),(800,86444616281037596499640334),(801,3383583),(804,98967590600790),(805,2351198),(806,14499591230488700059682),(807,14647165183078376472610),(808,14794739135668052885538),(809,14499591248083033849922),(810,3187043),(811,1139547611231617208),(812,3186983),(815,72544035462844520277459032),(816,247605539200120032794440384522),(819,277328793864097631546246447120),(821,3186995),(824,3350835),(825,1612416766616289350),(827,3449143),(829,3547447),(830,86441664446133808216096785),(831,3416379),(832,1139544311555596466),(834,75264598474127207351124142),(836,711649014735487006),(841,3547457),(842,3187015),(843,13097638698481107927106),(844,3219787),(845,14647165200672710262850),(846,3252579),(847,14942313105852063088706),(848,15052993570294320398402),(849,3285329),(851,9150666051479267770566),(853,3187019),(854,3285353),(856,262466865186225991416331452422),(857,3481935),(858,3514703),(862,3318105),(863,3187027),(866,1121530463808970968),(868,11437373169657520209951),(869,12064621030353373036610),(870,3514711),(872,1035908187906162790),(873,1121530461929537689),(876,837771247731761298),(879,2515266406971510306941989988876316),(881,1089951383434608754),(883,93696068076206599713513494),(885,3514721),(886,1080944184179867760),(888,1116972981198831736),(889,1053922586415644778),(892,423386749323591750),(893,3514715),(894,423371354281492506),(897,27808651491856696322809878),(900,3383659),(901,3416427),(902,3481963),(905,9298280542513911234761),(907,396364600662482975),(909,16644423769),(910,139104060407989),(911,3383667),(912,3416435),(913,3449203),(920,69822329082286605218234503),(922,86441664482175249685929998),(923,1288059732078305294),(924,8892371093803075444872),(926,1292566082363998234),(927,76171477306280015973630152),(929,1139544862318100653),(930,11585118278274758623261),(931,113809588076679),(932,126457730384072),(933,6715398535692872826968),(934,10551947470165694996502),(935,1558314196654440474),(936,207261968826400),(937,3473502),(938,2028463814962558657141726528421931),(939,1099011915446534354),(943,810746350761476242),(983,1441184320109936669),(999,1058472370967797960),(1001,819735405792378934),(1003,837749804301860922),(1005,927821796849270862),(1007,14315123807345938333762),(1010,126458401513674),(1012,2028461339082406254356239355281442),(1014,20106703344301110340738612848971055138),(1016,2629726),(1018,1139545412074275037),(1020,1135006073687965820),(1106,136355549659256),(1107,196819561537571),(1108,2629919),(1109,113813010866315),(1110,51681073430560),(1111,1288079525166702606),(1112,86447346669393529881427990),(1113,113813010899089),(1114,238048025903136),(1115,3449209),(1116,8892393559566422835232),(1117,1094503917638443206),(1118,7018315432755485860436457040871515),(1119,4464634545523806421080),(1120,8486484160886587252763),(1121,3383390),(1122,36573843362457421347078166),(1123,544999332895195192),(1124,2891870),(1125,4594123672021501247663737600843443452057763901),(1126,3383611),(1127,131951999713310),(1128,2028448957264014187371642338213922),(1129,3481959),(1130,1914086473058533414),(1131,127008761307271),(1132,544992735825428536),(1133,1058466873409683663),(1134,1058466323519676623),(1135,1139544861982810325),(1136,3547423),(1137,113812742398087),(1138,3506270),(1139,10551947485560669921311),(1140,1080949679992578107),(1141,13892116495),(1142,37783211930971210739318816),(1143,113812742332561),(1144,86441664500191847218667534),(1145,68725584363552),(1146,14631026783),(1147,1094477525801844870),(1148,1396182408629731366),(1149,921139219441970303187357958226),(1150,1441220604195176496),(1151,1135043461982617785),(1152,2028466291749516060052333485178886),(1153,76171071432868347151483015),(1154,139104596893867),(1155,2629947),(1156,4611951761595084128287),(1157,139104396075240),(1158,1044962122311065775),(1159,1139547611231568050),(1160,76171477315286115515252910),(1161,1121530463808848073),(1162,80273610948694),(1163,2892097),(1164,1445724207111176252),(1165,423369154989801494),(1166,3383643),(1167,2842939),(1168,2580767),(1169,9150666051479267770439),(1170,1134987379708313724),(1171,3440734),(1172,1425503),(1173,13825720415),(1174,3383607),(1175,4464634531777025081376),(1176,2629943),(1177,1414228693312036890),(1178,2810167),(1179,1292563883072208918),(1180,3449175),(1181,2810143),(1182,232759326963731764560974307354),(1183,3383639),(1184,299616551824215101230518034457),(1185,2547999),(1186,819742004003135622),(1187,72544035462844519069499462),(1188,136351656362041),(1189,136351656386614),(1190,3416445),(1191,3468402265405652336672),(1192,11678236705),(1193,1139547611231699122),(1194,1094504467595583658),(1195,3416411),(1196,1139547611231748312),(1197,1085494517078237350),(1198,1085494517078286505),(1199,990912328639307915),(1200,138548934582331),(1201,563001633689305117),(1202,73450914551750342389325998),(1203,95667310641286),(1204,1294431),(1205,8633787858466026315806),(1206,8929278060856559296542),(1207,16174620839),(1208,423355959239426062),(1209,132505715417264),(1210,121510733349021),(1211,1441220604195176480),(1212,127007485706375),(1213,16174678121),(1214,120410080493651),(1215,16174678125),(1216,4612208486565724749856),(1217,3039543),(1218,15200662114420902264888),(1219,16106831889),(1220,3088699),(1221,1445688469694595098),(1222,2176968029766798254106),(1223,2028448957264014187361744988487686),(1224,2028404384168011861222355525255174),(1225,1693481561117065272),(1226,1693419988129865753),(1227,9298275992726473170974),(1228,1058470171139195019),(1229,1117021357562339383),(1230,13651153631026661179442),(1231,136349642858551),(1232,1445688469694529562),(1233,100067236061241),(1234,4464535452035131523097),(1235,129207314800782),(1236,129207784038539),(1237,1441218404903419936),(1238,1139543212648317098),(1239,7505387898412236316570225952514146),(1240,792358097817846380900806754336),(1241,1139544862318485724),(1242,16107307094),(1243,139103053766856),(1244,1139531116342493384),(1245,2213861520664204410902),(1246,139102986403957),(1247,11585073225236054728730),(1248,136905372803284),(1249,127007486189710),(1250,133604824383635),(1251,13355960682153647882282),(1252,1950091627960090666),(1253,132506990731465),(1254,1630433364417462346),(1255,16175136817),(1256,1139545411738575036),(1257,626472924513770006962043682849),(1258,626472924513742985364279459873),(1259,9298086821201158496334),(1260,9187455925490316705880),(1261,1058466323049865370),(1262,1139547609688088764),(1263,14020088508102268911676),(1264,127007821783182),(1265,3449191),(1266,14832836808),(1267,986407629500252314),(1268,14564360391),(1269,129207784562827),(1270,851282596168302748),(1271,136903694032953),(1272,833265998635532440),(1273,9187577558973267247304),(1274,1914089222441615402),(1275,16616688732438838669006218255830958086),(1276,139104060407869),(1277,139104060383445),(1278,990912329109119178),(1279,522480785271013458),(1280,14631157855),(1281,100067236315193),(1282,103367400751573946060759059),(1283,133605831188693),(1284,1094498968963555482),(1285,129207314800838),(1286,136905573990569),(1287,1098981125093302363),(1288,76473561196239931173388491),(1289,10551929440923711389721),(1290,11326598117525976858630),(1291,309513421755047010233657466894),(1292,4612231017210527285304),(1293,51683221241888),(1294,423388948615282714),(1295,3948026620722459328591),(1296,68725584314442),(1297,1099011915513651410),(1298,1053963273782313166),(1299,232749654376493142173167042574),(1300,75264192600716640590938286),(1301,7505387856700126030729720984199195),(1302,309517654286876930768894509116),(1303,1139543212648358089),(1304,13356005721448725102666),(1305,136905372786864),(1306,11584825526706189361181),(1307,492786361361846212639671108527951201394762),(1308,856686849419560108616812060701),(1309,138554640253160),(1310,2842718),(1311,9298253519816232853706),(1312,86441664356061815668711446),(1313,1414162721943052317),(1314,2515308503280075497729613917339700),(1315,13208413754460270772294),(1316,1292563883072307222),(1317,2332709854981049872613224501952534),(1318,28413151358217949630693398),(1319,73752592536779443454320793),(1320,95665900724254),(1321,9334903784443359903912),(1322,1121523315976634537),(1323,1139547061341741273),(1324,1711502556964552764),(1325,133605831123122),(1326,3468397745861227175958),(1327,3407966),(1328,563001636373659677),(1329,990912328638898323),(1330,9335115453625107456091),(1331,708164270802527116120000036890),(1332,276899940508884174517193856664947793233092460054904838),(1333,56830298131232104515808902003234103328),(1334,72544183036799307500716092),(1335,3121246),(1336,563013732344250460),(1337,73450914551748692584808586),(1338,1855551773738893372),(1339,1121523315976364201),(1340,8560329705973794537671),(1341,8707854090374562619507),(1342,1044962122311254216),(1343,4612172457768638677017),(1344,1040455772629418119),(1345,1099008063128182875),(1346,2434178864865468816033824912195636),(1347,104575551798932479471476767),(1348,423370803921633306),(1349,128657491878086),(1350,9335174029561348980936),(1351,133604756594787),(1352,9298276039463033012434),(1353,1067455377946534026),(1354,7302553858654636807934968194465862),(1355,9334903777290224918555),(1356,11677417526),(1357,3468402265405585227805),(1358,72544183036799307769167946),(1359,9335151511563413569756),(1360,123615875086320927760375818),(1361,67962582286409492337299852447543574538),(1362,123617277192007761833295906),(1363,13892698187),(1364,109417121813123051345756202),(1366,16617053857906804222948496783695994914),(1367,51680804995104),(1368,75264524642054433703157792),(1369,123616539322239865447612450),(1370,423355959239458838),(1371,12507189738243388162054),(1372,98967724851368),(1373,134156727500883),(1374,9335174029561080512725),(1375,720663361889615895),(1376,145657470096019569166547312004427082432546),(1377,1135044011470176487),(1378,127007486197961),(1379,129757942759536),(1380,12175256455500821782571),(1381,7343049349592778218679346689310795),(1382,120960977158227),(1383,12282347578),(1384,75264598447103960252350638),(1385,563013731404709948),(1386,76473745627638676640350365),(1387,238048294404128),(1388,51681073496096),(1389,11585338992043653046298),(1390,1053968771273318600),(1391,114852565067372739238002739),(1392,932340790176391311),(1393,2150183031385254387290908018622474),(1394,9298240006267967594703),(1396,2271899778577775247328590166507564),(1397,2271899778577775247328590166507581),(1398,2271889873848535090615370251567138),(1399,9335174029561348972744),(1400,2068998919981883390543564107759622),(1401,1139544862251368668),(1402,626472924439951530761601613998),(1403,120960977616923),(1404,1058466873409659054),(1405,1139543212648243401),(1406,113812742455329),(1407,10552235715936553009183),(1408,136903694680181),(1409,1139545411738632373),(1410,9335169527061367455956),(1411,175925887434777),(1412,1630433372470599754),(1413,7383693401798483610300883088785451),(1414,226503153811488),(1415,1441220604195110944),(1416,2312442308819152052944432278290450),(1417,139103053611165),(1418,9335174031210750632136),(1420,9335169527061367455961),(1421,119303320600608),(1422,931039717331005828323848421448),(1423,1058466873409249419),(1424,11806740461567460376605),(1425,95668182868019),(1426,1139540462862180509),(1427,12766061181414587195474),(1429,13466573562360965169186),(1430,9187564043226314031263),(1434,95665900724257),(1435,1121523315976511686),(1436,14610325769466728251436),(1437,1085494518957547718),(1439,777500098112323837167787278395),(1440,6937420966373282454330931436748870),(1442,12282347553),(1445,1094504467595583690),(1446,503678055072470576503757586962286996373597),(1447,931043344219167655751412547668),(1448,465545327549641549699088304010208299548742),(1449,1094503916765773998),(1450,990912328638914717),(1451,511804786775564539325184919369362346410050),(1452,626472924513675448412299165853),(1453,134156727894099),(1455,916177787583101432530488442964),(1456,563001634427633696),(1457,981901281160970443),(1458,1139539913106366621),(1460,8560329705972183711912),(1462,114852565094394337404878905),(1463,517282369375258677201055587897399556145186),(1464,1135039612953878729),(1465,111833755868118619438080050),(1466,120960977158219),(1467,8929278094949205311694),(1469,1044962122311344334),(1470,1121523865061089449),(1471,136905573728345),(1472,136905572950073),(1474,16711884953),(1477,76171514204273961841959128),(1478,9187564043226314383566),(1479,9335151475274898186331),(1480,9187564043226314375342),(1481,1139547610493149365),(1482,9335174030111171870889),(1483,75263602025646816876478609),(1484,139104396075113),(1485,9335137998015014060238),(1488,1139514621251879069),(1489,86441664338047417159204889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e142f58a0d13a9 0x232426281730eee 0x1841e946d58b6e 0x2aae00d836493ab) (w 0x36438b810d02a6 0x179a573c8e50c52 0xd9c2788a1113ca 0x1ec403c83d307a2)) (q (w 0x166432986a515ce 0x201c1af83f107e6 0xfa41f285b70ffe 0x1d845a287fb09c2) (w 0x15fc3fe880d07da 0x232426280731002 0x2c5e0a1832c95cf 0x2ca61e9836715dd))) (q (q (w 0x201458b87b100f2 0x20045a2857f15ce 0x1d8426286d500e6 0x15fe40688c907da) (w 0xf4c37cc3510df1 0x6ba573c0731002 0x2a7e2db8479153e 0xfc40598ae115cd)) (q (w 0x15fc26985990b36 0x1b5440183ed0ec2 0x200440881290b6e 0x4a6406809900e6) (w 0x200c48883f106bd 0x110406b87b08aff 0x188436ac35100f2 0xe441cf83cd07a2)))) (q (q (q (w 0x16843b086a1146e 0x17ec1f683e507d2 0x1d0436686fb0e16 0x239452f83f307f6) (w 0x202c2a1835f1186 0x1f343ff88070afe 0x1cc4008813101a 0xe9451f457f9006)) (q (w 0x67c5658a9c946f 0x16b43ef86550d56 0x1c2c2fd83e507d2 0x150c4618a5f0e82) (w 0x15fc4028a371016 0x20043ff880709c2 0x174c406858100e6 0x15fe04c81291026))) (q (q (w 0x64c30081f90ae1 0x13ac34f81c108f6 0x178426383e507d2 0x1ccc3a089e30b32) (w 0xfcc2d085af0e32 0x197c461892707e2 0x1f343ff880706be 0x2b2e40688090a06)) (q (w 0xf941e6835116a1 0x197c47285ad0d9a 0x200440283a5101a 0x10345704b1780e6) (w 0x2c5e2c08b16965f 0x17840fc81c50c45 0xf941f486a10ae2 0x16bc2d687190e66))))) (q (q (q (q (w 0x150c32f88c314da 0x200c5658b171016 0x204c2bf88090a06 0x2643e687ff100e) (w 0x10f22bfc129101a 0x5ac1f8834d1246 0xd9c45e49238b32 0x16842ed85011176)) (q (w 0x24fc48e88b71246 0x1cc40086e50dd2 0x134423585d31006 0x27ac5398afc917b) (w 0x200426888bd098a 0x1b5448048bd80e6 0xe441cf83cd07a2 0x67c5a785690a52))) (q (q (w 0x1f7c1a586550e56 0xfb41f283e90ec2 0xfcc39986cd0e16 0xd7c46188e514be) (w 0x1ffc40388bd1016 0x17cc40685810f9a 0x200c039880109c2 0xe945628b5286bf)) (q (w 0x1e4c2528a6287e7 0x1e420687b102c6 0x2bc24046d595c2 0x16f4203859d117b) (w 0xe9c4db834f12ce 0xf4c1e8836d06ce 0x13141f687610daa 0x20041af88051192)))) (q (q (q (w 0x15fc094880d00e6 0x2d143a5435f8132 0x202428188c9098a 0x2a3c4a3457f901a) (w 0xd7c2bf46d58cbe 0xfc451041298252 0x29cc45d851501d2 0x28dc1c883a9100a)) (q (w 0x232a1afc813147e 0x202c2a18a6d1186 0x16043ff880706be 0x200c223844b101a) (w 0x1cc40088111026 0x9ec20d8a8486bf 0x18042fd83e50aff 0xea41e8474b87d2))) (q (q (w 0x1662464cae112ce 0x15fc2fd48cb8b72 0x2884402457f8c02 0x10d41e68391074a) (w 0x1bd426684e906a2 0xf942bf869f0ad2 0x112c29387ff100e 0xda44644923888e)) (q (w 0x3ba464cae107a6 0x278c491494781be 0x160446189270e82 0x1cc4008809101a) (w 0x4a4409835f1006 0x1d043a5435f8132 0xd7c40585431186 0x16043ff88071026)))))) (q (q (q (q (q (w 0xd7e094880d0132 0x1440b58425035d 0x145426883f31446 0x98419644258b6e) (w 0x1dc03c859d11ee 0x11c43b083f115c2 0x200447286fb07da 0xe941d4880500e6)) (q (w 0xe141e683d30722 0x1cc400842513e6 0xd7c2db85e7101a 0x204409484450132) (w 0xa6c06d81a8884b 0x188c32e8271053a 0x8b419c869f0d42 0x19dc2b884c307ca))) (q (q (w 0x249c217868b0e32 0x1f343ff88071186 0x112c2f38501055e 0x7c416687fb088e) (w 0x113c3bb82cf1572 0x200c2228a0d0bd6 0x16dc094880d09c2 0xb36408809906be)) (q (w 0xe4454f84711009 0xfb43b08ae1079e 0x1cc40088e50df6 0x166c05983f1101a) (w 0x27cc26983850b32 0x16dc2f38425059a 0x111404c881106be 0x174c38d42cd8252)))) (q (q (q (w 0x3a2094c129059a 0xd9c1a782cd8846 0x108c1a7435f9176 0xd3c28c8a3a879f) (w 0x10be2878ad0884b 0x1b941e9862d0989 0x20421e83c306a2 0x2d4c1f888051006)) (q (w 0x10bc342851901d2 0x1662040c0731002 0x1d2402983b1080e 0x134c212834d0b72) (w 0x200404083c39586 0x4a404c89d900e6 0xcf459a83368103 0x17ac36d82af0d26))) (q (q (w 0x16e41c8822508e2 0x1d241f8857b100a 0x3a40288b53069e 0x200421786850a32) (w 0x111440983c300e6 0xf0e03988011022 0x202217c09f0c25 0x4a440880990786)) (q (w 0x2bec4fd834e8103 0x22d437743c38ab2 0xabc0b983970987 0x11842f482250eee) (w 0x17a21cbc51912e6 0x2ae428786858c2a 0x16642af827f09a6 0x108c4fd860b0b3a))))) (q (q (q (q (w 0x16dc1e1834f0856 0xe5e2db8803072e 0x17ac50689d31435 0x182236dc3970b6e) (w 0x2ae42af857b0412 0x200c2278777059e 0xe5c2f58a0d0db6 0x26440880810b6e)) (q (w 0xa427f40818252 0x3643a6420992ce 0x185c0df81a6872f 0xe406d88f9067a) (w 0xc8447b87fb1346 0x69e12187cd0ffe 0x108c36dc38908c5 0x2b821afc91106be))) (q (q (w 0x13c41e98a8b117a 0x10ac211859d0b32 0x2dc4231474b885a 0x28ec0ba87610e96) (w 0xb34231435f86be 0x1d2e1c18afc859b 0xb3421684230ead 0x2c6c1af874b08c6)) (q (w 0x4a404c80731002 0x752166c0810ba6 0x8241e9435f8e7e 0x27ac1a78a730816) (w 0x8260ea80e909a2 0x174c039880100a2 0xd4e312835280a3 0x16842cc84f11475)))) (q (q (q (w 0x204c0b68a5106a6 0x14044e7833686a7 0x268c0b685e114a2 0x1b3c49f86930e66) (w 0xd441a983f1087a 0x200450d8b4515fa 0x174c38d880300e6 0x174c1af881300a2)) (q (w 0x36454c405180a2 0x53c0a88805021a 0xf4c1e68061074a 0x174c38d8a1a86a7) (w 0x1ec405e89468c4b 0x156c0b6823f1572 0x2bf41c284e70afa 0x1ddc01b815d1192))) (q (q (w 0x2f60ba876102e6 0x2a441e98b2f1515 0x2f451d84d3070a 0x1d843bb80370e72) (w 0x18941a6817502e6 0x4a404c82cd00a2 0x2042e980731002 0x2f62ac820880a3)) (q (w 0x167407c80af14cd 0x2a2c20389b70902 0x8261a785bd07a6 0x1e4c166c4a70c15) (w 0x1ff419d8a9b05ea 0xdb42be81a7044a 0x167426984f109c2 0x11041f8809d0b32))))))) (q (q (q (q (q (q (w 0x16f41048351087a 0x1cc40080bd069e 0x19ec47086931006 0x1314372893f0dde) (w 0x25420d3c5d30e36 0xb32104c3d300f2 0x5c455c879304fe 0x15d42be855f047e)) (q (w 0x16f42ce859909e2 0xf444ab8b26859b 0x10f457088050d8e 0x1b1e1f8840b080e) (w 0x1b1c2cc82cd09a5 0x8241a8834f0b7a 0x1d8405e88030e36 0x20042e981a702ea))) (q (q (w 0x9742ce40bd80e6 0xa455c89670b7e 0x15d427e855f12de 0x15642bd41a78a22) (w 0x16fc5ad8ae68413 0x134c11f8ab90c5a 0x1c6c485857d0abe 0x2bf41c284e71006)) (q (w 0x1ddc3b080370e72 0x18940b9874b02ea 0x2042e98051017a 0x26403988010252) (w 0x20634f872c80a3 0x1c2c29583e90ea9 0x201c2648a5f153a 0x20342a180730ffe)))) (q (q (q (w 0x2aac4b840999016 0x2f649389390882 0x4242968041029d 0x2a8405e412983be) (w 0xfa435087df0d2a 0x2f624c8495097e 0xd4427485011475 0x122457c42cd87a6)) (q (w 0x14424788050c4b 0xf52316c0731002 0x49456646c786da 0x1a541b287fd087a) (w 0x2f43ef80010252 0x1f343ff880707d2 0x201424c84950912 0x150c0398051091e))) (q (q (w 0x1b3431488c30dca 0x12fc52f870b11ca 0x200c57c880b0132 0x12240398801101a) (w 0x123c4028499092a 0x6409880f00a2 0x1cc400862500a1 0x176c1bf8b568133)) (q (w 0x1202092c733017b 0x53c4b380f90812 0x14440308029069e 0x4a627b83d309fe) (w 0x10f44b383f114c5 0xe9c094835106da 0x12743c9848914d6 0x1cc400848f100a))))) (q (q (q (q (w 0x168c092893f0c86 0x125424c856709c2 0x204440387ff00a2 0x18b426b88031586) (w 0x189640780011026 0x13a4309837f0fbd 0x53c06b843b007e 0xfc424080f9156a)) (q (w 0x17d42c6858b0146 0x29ac1c8852f0a52 0x1b34385872113c6 0x239452f89270c52) (w 0x201c31288090992 0x125424487cd0ffe 0x14424788050932 0x200c40580731002))) (q (q (w 0x17d640788130c5a 0x25c455a803d085d 0x10d421c83610b22 0x249c39089e3152a) (w 0x2e4440484c914be 0x112c3ef869f0e0a 0x17d4222844d0e36 0x18b440584d71006)) (q (w 0x1ffc40380010ace 0x14424c84950f9a 0x2032000c813101e 0x77c297442f87da) (w 0x5e455f843e8873 0x23943b086cd00f2 0x45c0398801085e 0x2c8c2c74179900a)))) (q (q (q (w 0x20442d181250e3e 0x1ffc40384e1165a 0x200c0bc856709ae 0x120c1d2848107e2) (w 0x20044028489022e 0x203c00087b100e6 0x125424c849d0f26 0x5e64098051091e)) (q (w 0x297c38587211699 0x120c1d2880b0992 0x122424e8793022e 0x2004028848f100a) (w 0x12fc0bc442f80e6 0x43d8842f1012 0x60288813101e 0x67c53583911539))) (q (q (w 0x18a4039880109c2 0x298a0bcc8e50d9a 0xdb427e442f881a 0xfa434b81788beb) (w 0x5e63ff8807101a 0xdb428888e309f9 0xe9c2038967069e 0x2cfa312c4830902)) (q (w 0x204409285a10bf2 0x190c27e867f0a1e 0x13c53380290c8a 0x13843ff880707a6) (w 0x47c3fe80f90ace 0x189408e896706da 0x1604401809902f2 0x421784950932)))))) (q (q (q (q (q (w 0x123c402849d0f26 0x200402884891026 0x424567417980e6 0x1ec406c8aa30ff6) (w 0x1a84030807d14ce 0x10f41a8835707a6 0x1f343ff8807087e 0x90c01f8a888c5b)) (q (w 0xd3c3608a5b000a 0xd441b4809d1682 0x1ec41e9814d029e 0x47c08b8a670ffa) (w 0x18b41f8848101f2 0x29ac1d38967002a 0x134c47286290d9a 0x1ffc0bc88090132))) (q (q (w 0x160424c84950f9a 0x2004000842f1006 0x201424e879300e6 0x1442448813091e) (w 0x2a62000c051097e 0x4ea0bcc8f10e6e 0x1ddc54b80bb02f6 0x1e43d88179029e)) (q (w 0xea40f6417980c2 0xbcc53285370a72 0x12fc028462d8ab2 0x145c2f18b8e8d2f) (w 0x280c56b87268e6f 0x2e842d081ad0b16 0x14c43068a8305ea 0x1cdc27b84fd098e)))) (q (q (q (w 0x12443c98489170a 0x2ae40e784fc8e6f 0xd3c2e28515071e 0xbcc39b8ad516b2) (w 0x1cde24887930912 0x24fc2d087330bb5 0x14040e88545171e 0x1f7c27f84f70d2a)) (q (w 0xd3c58283750a62 0x123424487ff100e 0x138440783f90916 0x29ec224473f9022) (w 0x1cfc1a686a70a62 0x123424487ff100e 0x203c40183f900a2 0x40398527100a))) (q (q (w 0x20041e687371022 0x201440183f900e6 0x11260288001101e 0x2b8403c864102f1) (w 0x1a542a2417980c2 0xbd419d46418fbe 0xfe437c84488e6f 0x1126402880f1006)) (q (w 0x1cda39fc3e90c81 0x15dc349874b844a 0x2e842c585130e4e 0x26cc263860d0b42) (w 0x1224224862d0ab2 0xfe402884910f26 0x2004402880f1006 0xf4a224c00100e6))))) (q (q (q (q (w 0x10f43b0835102f2 0x239431486cd07da 0x112426a862d101a 0x424480731002) (w 0xfe402884910f26 0x1126402880f1006 0x203447286cd0e7d 0x1cfe03987ff100e)) (q (w 0x83455c8b93036d 0xdb42be85750396 0x1d5628784f709f2 0x1cdc3abc513139d) (w 0x4942d0860b171e 0x10f4367893f0d26 0x1ffc4038a8b06a2 0x1d5440885670912))) (q (q (w 0x123424584e10e7e 0xfe422484d700a2 0x4401880f100a 0x2ae2367c0731002) (w 0xd3c30685c90abe 0x144c2888ba1171e 0x1cfe24887930912 0x1a84534839f0c41)) (q (w 0x164400f83570136 0x1c2c390843f087a 0x239452f86cd0df6 0x202c36788090992) (w 0x1f343ff88070892 0x144245848d0002 0x2014407880307f2 0x145c16885ee873f)))) (q (q (q (w 0x14425f839e8893 0x2cda367c099073f 0x25bc153475586ce 0x13dc27c85e906da) (w 0x2a341a7850f0b86 0xbec17042a78eaa 0xc8431087fd03be 0x4bc0a687fb01ae)) (q (w 0x1a8436f8adb0f62 0x18a433f83b907d2 0x201c40688e514be 0x11ac2f987cd0ffe) (w 0xff41fa86cf1016 0x120407c880f1006 0xe7c028848907e2 0x161c16f48138002))) (q (q (w 0xbec24d867f024a 0x1ff43c986450c86 0x1ec4190811b029e 0xa40ab81b712ce) (w 0x13843ff880700c2 0x257c407880307ea 0xa9c408848101f2 0x159c028848907e2)) (q (w 0x7441cf80011026 0x1cc40084f709fe 0x20041e986cf09ae 0x161c497412580e6) (w 0xbec15682df055e 0x22d63fe88cd065a 0x178415782ad0659 0x140426788b50e66)))))))) (q (q (q (q (q (q (q (w 0xa9c40880f9101e 0x49c09186cf09ae 0x46c3c980af0152 0x257c092836d12ce) (w 0x200424483f10902 0x1441cf800100e6 0xb7c2c380bc8247 0x1a2c34788cd116e)) (q (w 0x2da411282fb1642 0x1ffc40381230afa 0xa9c40883f509c2 0x126c409856709ae) (w 0x46c3c981270ffa 0x4941b6895f12ce 0x12241f8848101f2 0x203c367800100a2))) (q (q (w 0x1cc400839f1006 0x144c4b784f8817b 0x135c40980bd0247 0x4843d840bd8d9e) (w 0x18407c8a67029e 0x158410889bc824b 0xd343998b050bb6 0x13dc28086a71186)) (q (w 0xddc1dc8640855b 0xd3c49c8413087a 0xab409485110c8e 0x20440db83290f62) (w 0x13dc15381d10052 0x12243ff880709fe 0x200c270800100a2 0xf4c05e86cf09ae)))) (q (q (q (w 0x1cc40083cd074e 0x72c0db4129873e 0x200c37c8128854f 0x2bd438d40bd817a) (w 0x436780bd088a 0x15a456340bd873e 0x15041a884e90a02 0x278c092852907a6)) (q (w 0x297c49386290e16 0xe4440584c911ca 0x122423e848111b6 0xe7c039880100a2) (w 0x4a640780bd1012 0x26ba156c3a505dd 0x297c3858721009e 0x1224156880b0992))) (q (q (w 0x20041cf800100a2 0x2f440484d500e6 0xf4a05ec129101e 0x19040bc83f112ca) (w 0x1b341f683e90ec2 0x1ffc40388e50c52 0x1e4c245848d0912 0x18b440684e10922)) (q (w 0x14400080bd09a2 0x201440180731002 0x16dc36a88108253 0xf441e98a1106a2) (w 0x20341f6876102f2 0x2f424480731002 0x14424887930002 0x15d428e8ba0855b))))) (q (q (q (q (w 0x3a415685590c1a 0x1e4c00080bd0912 0x4e2074c0510922 0x55c0aa807d014e) (w 0x5e41d487b100be 0xd441e983cd06a6 0x200c07483f1087a 0x200447286290d9a)) (q (w 0x12443c9848900e6 0x4a4000805105e6 0x1cdc306407d900a 0xe4429485410ada) (w 0x5e432a83d1033e 0xfb41f487610fbe 0x297c314868b0e16 0x201c40688e51186))) (q (q (w 0x122403988010ffe 0x123400080bd0b02 0x14424887930916 0x24cc2ce40e99016) (w 0x24fc21e83f108de 0x1cdc3fe868b119a 0x16f43058a0f05ea 0xd441b38225069e)) (q (w 0x1cc4008a8b0afa 0x1384074873f0912 0x440280bd00fa 0x200a074c80300a2) (w 0x5e41e98351087a 0xab41f683f10ec2 0x12443c98489101a 0x1cc40080510002)))) (q (q (q (w 0x9d40fa86228253 0x89446381bd0676 0x204455c846d0a5a 0x10f42a0855f0afa) (w 0xe142d085b70b7e 0x5ac350835109ce 0x2b741a683751516 0x1a2c38581291006)) (q (w 0x230c52f86290d9a 0x201c07484d311ca 0x1cc40087cd0ffe 0x122c2468001017a) (w 0x201403e880b00a2 0x16dc32f881080fb 0x1a5c03e40e98b42 0x17842b7833c80fb))) (q (q (w 0x249c46188b70d16 0x5561f98af28253 0x1034240864b0249 0xf4c1f6876115c2) (w 0x144244834f06ce 0x1cc400807d017a 0x122440681550b7a 0x1f405e800100a2)) (q (w 0x256a092c0731002 0x99455c836d036a 0xb9c057827f12ce 0x5564af84810b3a) (w 0x554206804f0c49 0x13e303860b0abe 0x13dc1d38593034d 0xd9c28883cd07a6)))))) (q (q (q (q (q (w 0x49402785bd069e 0x1f400080510912 0x13e05e80731002 0x230c2be868b0e95) (w 0x9fc1a78ab90a3a 0x15842cc859b080e 0x1224303860b0422 0x2f404c84d300a2)) (q (w 0x496027807d0002 0x2f4092804f01d1 0x70c21e40e98002 0x14a40ee84e30c46) (w 0x14042ba85411552 0x29ac2ed83910772 0x22dc38582c50582 0x297c46386290d9a))) (q (q (w 0xc843fe88e5124e 0x20043e687ff100e 0x200c04c880b00e6 0x20442d0880900fa) (w 0x16f41a783750b6e 0x2f402780e9024a 0x231a027c0510002 0x20442d0804f1346)) (q (w 0x405e81250b6e 0x1ce1b483d2809f 0xb3c52982110639 0x17ac3bb860b1742) (w 0x113c2db81af141a 0x13c40184450e36 0x1442448001017a 0x10fa000c0510982)))) (q (q (q (w 0xfe421e404f87f2 0x1f62d1892e80a3 0xb8204cc8c31309 0x160438940bd923e) (w 0xe0c57d8a8a81d3 0x55630185e6824b 0x182a0abc5c50bd5 0x16fc30441798b8a)) (q (w 0x69e31582e0833f 0x11ea0dac42d0b9d 0x1a820e1c5af0b5a 0x40c23942ad87ca) (w 0xbbe26886a685cf 0xbce01680ad0311 0x20aa1a9c3e11031 0x1d8a1b4c795093a))) (q (q (w 0xf7c40c439f87da 0x11b61ef882487e7 0x20a2267c3e10ec5 0xd4c3b14569858e) (w 0x164e268853e86a7 0x20922e7c7f111f9 0x2464587462587e6 0x19061cf88248c5b)) (q (w 0x1882325c3a51039 0xce232fc1050212 0x17fa34bc2c10612 0x1a9e184833904ee) (w 0x1b3e17e89a1161d 0xafe17b82bf0671 0x1f4a36ac4a713b9 0x13f237cc011001e))))) (q (q (q (q (w 0x1ec1cf471b8432 0x86c153439f8ff6 0x2c37c40298052 0x10b421185988437) (w 0x103a37cc4d1054f 0x10435847378846 0x1d2e19587b28e7f 0x1d8624180b108f9)) (q (w 0x13e23c9c3190c15 0xbf403e47cd8356 0x1ff604283d28fe3 0x119e233834d08d1) (w 0x4ea040c081169d 0x6ea08cc3170232 0xe241a741bb83a2 0x134437c8b7b08d3))) (q (q (w 0x96c2dd859a900b 0x2026182878e900f 0x1632405c9b70901 0x193c357480d849a) (w 0x14040d088c49027 0x15ea45ac4f709fe 0xadc4dd48bd846a 0x2ae055818c918b)) (q (w 0x167c2cc828304c9 0x238e2a585fc9193 0x6da488c32b12d1 0x246627b84ff03a2) (w 0x248e29f8a930a6d 0x13ba4a3c38909f9 0x1b2c1b1495186a2 0x1c842c746cb867e)))) (q (q (q (w 0x257e126829a92b7 0xd161a284d91321 0x24a24b2c7210b21 0xe141e949119222) (w 0x143c27c49299476 0x91418082dc92cf 0x19ce33985e68603 0xdc24b4c38506e1)) (q (w 0xcac47a43718706 0x2dc09849859402 0x13242c640b78202 0x268628c85748203) (w 0xbac29c855d0ebd 0x17ac50686d904fa 0x182c23c816a9347 0x166c17582e50a7e))) (q (q (w 0x17a2172c5b70b32 0xb94234c6d908d2 0x166c2cc80b31346 0xc5430442e58b6e) (w 0x1b6413e875f0aba 0xb9223cc5eb141a 0x16640598479054e 0x1592172c5b70b36)) (q (w 0xb4c0cc81d30afa 0x2e141a783890bd2 0x11a417588070a72 0x166c2cc80b305ca) (w 0x36421f42d3854e 0x11a61ef87b885d7 0x1e6223cc3df1111 0x268e41687b901fa))))))) (q (q (q (q (q (q (w 0x20e43e280fd0f49 0x26ee2ad8538935f 0x289a4dec4690f89 0x244400049d381b2) (w 0x1b644eec32313b3 0x166405982d30bd6 0xd6c1e542d38b36 0x184236cc8551112)) (q (w 0x1b8a4e4c2fd1392 0x1f5a371c00f0016 0x2806008800f0016 0x44005800f0d11) (w 0x283e1f1875c9407 0xdba155c2ab0bbd 0x134427f4a1181c6 0x28de26884f8944f))) (q (q (w 0x20b22e6c9d10b99 0x22f24e8c76507c2 0x157429c4a518abe 0x17342e54a5383ca) (w 0x1e941f6875a8b97 0x20e41f687648b9b 0x21341ef88728eb7 0x299e248879694cb)) (q (w 0x121a534c5590aed 0xf843b743af875e 0x275e4eb885694d7 0x2062536c5b70c11) (w 0x13244104a7386b6 0x2a0e01a809294f7 0x1822547c5a11575 0x1bc34445618ac2)))) (q (q (q (w 0x8d45014a9380ea 0x7944dd4a978472 0x9d41dc87e89533 0x17f42fd81f9038a) (w 0x1dc34442758ae2 0x1a5430d407180e2 0x156458189b28fd3 0x2a7628785769537)) (q (w 0xc4e2e283130c11 0x14a40fc83b31559 0x1c3419e833909d6 0x1d4c22c869311a6) (w 0x1dcc0b88a1b0c22 0x17ac4b682af059e 0x1efc3db87ad100e 0x14043e1891104da))) (q (q (w 0x1b143e084d30bce 0x11ac25584130856 0x1ef43c7812d0912 0x15f428c89b71626) (w 0x15642a080c50b8a 0x130c26244598626 0x2e14157877302e6 0x24442f385e9088a)) (q (w 0x15cc255c4890b8a 0x3141898459044a 0xc4e28d8614818b 0x146c18987f50bd1) (w 0x130e28d868488b3 0x108413c83b911a1 0xcf407584c503f2 0x1a2c31a86e50672))))) (q (q (q (q (w 0xadc06681731186 0xd3c3dd877306ea 0x1efc3db87ad170a 0x3ae3d98911088a) (w 0x3aa13cc3550b19 0x6f426185c30642 0xd5611c857c81d7 0x3ac210c6150bdd)) (q (w 0x3160628a030a36 0x1f04126896d04f1 0x73416584f90f66 0x146c5ca85ef09ae) (w 0x1ed42db87c70b42 0x3ae5068911018a 0x2c4213cc5c50bcd 0xef405c837d089e))) (q (q (w 0x4cc09884c5049a 0x1bac16f82e7016e 0x1a44466891d0c7a 0x40c19c868b0d1a) (w 0x2c4c3de878f05f6 0x5cc3058489136e 0xb243b987b31222 0x1edc1578285059e)) (q (w 0x2de28c85c50f7e 0x17aa05cc5590c11 0x280c2e28279016e 0x2de06287b501d6) (w 0x774161835711a1 0x234c295833909d2 0x286c1dc870b0d16 0x5bc52f88c30ea6)))) (q (q (q (w 0xbd418c896d0f1e 0x1dcc209860b054e 0x15045c2834f0f76 0x1efc3db87ad0c0e) (w 0x24441368501088a 0x26cc3e184d30a32 0x279428787c10bc6 0x1ed428d85191406)) (q (w 0x12aa05bc0b7018a 0x280a062c57d044a 0x31605b80c508b2 0x2dc2be8a970f61) (w 0x182c14285e881d7 0x2dc06280eb0b8a 0x31608f8480816f 0x2cc15187370bd5))) (q (q (w 0x3ae29882d30b36 0x131413cc48f0f79 0x1ed43c786eb018a 0x177c17e830f0e76) (w 0xb0e0b982c7125e 0xb2e1c483831175 0x6ac132800d1245 0x6ac3d84459835a)) (q (w 0x1be41a744ab9406 0x280a2f1c3670987 0x13442dd861594aa 0x1a2426889ea8c6b) (w 0x178c31a859b0166 0x1a222f1c36d09a2 0x178c0f38635938a 0x18d22f1c36706da)))))) (q (q (q (q (q (w 0x13442f1853f0752 0x13e22f1c36706da 0x16e41a746358a2e 0x13442f185990d0b) (w 0xbd409f45e386ce 0x19fc08182dd0f1e 0x12c3da8a5f1512 0x14fc0ed81eb00aa)) (q (w 0x1ef447a86890752 0x281c20384290816 0x1562688a5b0486 0x280c289845909f1) (w 0x14fc51f820703d6 0x176a0f5c4d11696 0x1e3c28087451312 0x664102813f16d2))) (q (q (w 0x1ed412181ed05d2 0x280c289857885d3 0x14d41748a99152e 0x26ec0918a0285d3) (w 0x48e1d4844d05d2 0x84c108813f0f1d 0x1f2c2a085650926 0x7942928b6885d3)) (q (w 0x116c16144598332 0x75c0ec80f30ee6 0x280c0f681ab09f2 0x48c174895508b2) (w 0x2ac13080af0f6a 0xe441d4868911ee 0x1ef447a87cb03d6 0x16842e084310b7a)))) (q (q (q (w 0x296c02a859911b6 0x1f241a78a070df2 0xdb41b387bb0bc6 0x1f14234805589a2) (w 0x7b40d584f90a26 0x48e02c84d11406 0x7945b4838506dd 0x97413081230332)) (q (w 0x48e02a84d10012 0x7660cc832703d9 0x20220f5c05505d9 0x3e416e82c3827e) (w 0x80c52f8a890cfe 0x1f2c0ec8a03040a 0x170421885bd04ca 0xd3c50384070b32))) (q (q (w 0x1a241b5892b03d6 0x15426887b50246 0x48e121805903b6 0xeb42688a09069d) (w 0x48c47b82f106d6 0x1a22091c05900aa 0xd3c1b584b9081a 0x164091859f14b6)) (q (w 0x48e02a84d10a6a 0x76620683ab0d11 0x157425541eb96c6 0x16642cf8a910506) (w 0xd341b580e303d6 0x1344091853900aa 0xbb6004836e840b 0x29f40cc89bb0a49))))) (q (q (q (q (w 0x16f417686891206 0xeac20385990b82 0x8141a7853900aa 0xdba091c4d10246) (w 0x81409183ad000e 0xf7c3e2412380aa 0xaf42478a7e840b 0x1ed43d980f30ee6)) (q (w 0x96c12c827d0502 0x81c2a087cb1206 0x296c37c853f1696 0xf6404042ed89a2) (w 0x10f449f873307ba 0x10a4079877308a6 0x14942cc81d707e2 0x17cc2ac85bd0f8a))) (q (q (w 0xd3c20986f905da 0xdbc2808025005e 0x1ef425a87bb14fa 0x13442c087bf0f6e) (w 0x1f2402a87b906a2 0x240a012c1231696 0x101c2cc85c10b7a 0xbb60478a0e805f)) (q (w 0x1541b7802f069d 0x48c29f8b4b040e 0x1f12012c02509a2 0x23c3ae83e30afa) (w 0x14fc0f487b0805f 0x1212047c4d10246 0x167c54880af0c06 0x2502178c40d0b32)))) (q (q (q (w 0x29c079877308a6 0x98c2cf83f105e6 0x6b40d587b31246 0x81c2df8a03039a) (w 0x1684268853f1696 0x6c41908922835b 0x1dcc22989410f66 0xfc417980a701e6)) (q (w 0x16840d68a9111fe 0x23c34482f102d6 0xe1c07187bb1256 0x941a6838306d6) (w 0x13443e481231696 0x81c30a402580aa 0xdac0f58b4b0a7e 0x16e402a84d10706))) (q (q (w 0x16e41a780250b76 0x984344408f804a 0x29e27c8b690062 0xb0a091c6850049) (w 0x1d042fd85fd0912 0x230c2a082130422 0x66405381e50a72 0x2943da861509a2)) (q (w 0x24ac34488f7015e 0x48c1c1851506d6 0x16842dd808f0b3e 0x1f2c012805509a2) (w 0x166c12c82d2811f 0x17aa091c4d1014f 0x2cc13282a30986 0x66626885990b36))))))))) (q (q (q (q (q (q (q (q (w 0x48c0cc825f05a5 0x166c059868906d6 0x94268808f0b32 0x15744828954811f) (w 0x166c12c8a771406 0x48e26885b705ca 0x14fc1d580eb0b31 0x48c04781e70a72)) (q (w 0x17ba075c4d1004a 0xe0c28a80e3054a 0x280c07585b9069e 0x1344012825914ee) (w 0x14541918a2881c7 0x16ec132834f0706 0x23c00684d10b72 0xb4c07180250246))) (q (q (w 0x38e01284d101c6 0x280c0e581cf005d 0xbe3dc82070096 0x1c02a81eb0a7d) (w 0x167c0128123011e 0x12e26880e314b6 0x2d2c4d48055005d 0x280c28b84f900b2)) (q (w 0x48c047804b03ce 0x94071859b0b76 0x14441a7402589a2 0x12e2df8a3f005f) (w 0x280c12c859b14b6 0x1640f481e71232 0x134427f81d1000e 0x1a2202ac0251176)))) (q (q (q (w 0x166c0f680b30366 0x23e2dd88070b32 0x96c34481b303d9 0x38e2cc859b0166) (w 0x280c07185c10095 0x13fc0e882070a6a 0x15401288bb09a2 0x6c419081ec8097)) (q (w 0x666247847081d7 0x1b5c45b82b90bb9 0x7643de88f50332 0x3ac3d987b10366) (w 0x16fc54887cb07e2 0x38c3e485a10b82 0x134427f819d011e 0x15401288bb0a02))) (q (q (w 0x12e0258b4b0722 0x246202ac7310d11 0x13fc02a800904c2 0x280c0f287b080ab) (w 0x134427f81d10096 0xbb2025c0251176 0x230c38c8571044a 0x1343de87b9096a)) (q (w 0x1a240ec89a90752 0x16fc2cc87b10366 0x1f142928a03071a 0x140409185590aba) (w 0x9445d84ff03a2 0x12c29c85410a7e 0xc8c132408f89a2 0x1ec4071c19d0362))))) (q (q (q (q (w 0x14941a685d10b36 0x9445d84ff03a2 0x14e40478565033a 0xb4a075c4d10096) (w 0x22ec28a834f0b72 0xba2091c4d1004a 0x97c3da805500ae 0x10a44c287bd0246)) (q (w 0x296c2cc80e3080e 0x14541a785b9140e 0x22ec2b2819d01d6 0xe4429c802509fe) (w 0x23c268804b0a7e 0xaf406688b480ab 0x8c0798773089a 0x1ecc27f8919005a))) (q (q (w 0x15c09f402d8f76 0xb40d98689009a 0x1ef447a84930f1e 0xa042cc87b5080e) (w 0x96412d827f04fa 0x281c37c8a5b0b82 0x26ec01787c91406 0x23c3e580550a1e)) (q (w 0x9445d84ff03a2 0x14e42a0853f0722 0x296a016c4d10096 0x26ec0178a0304ba) (w 0x9445d84ff03a2 0xbe01684d10096 0x1361a685b905dd 0x1345488515069d)))) (q (q (q (w 0x9742cc8a030aba 0x22ec27f81d10166 0x13440258539004a 0x1742016c02f005a) (w 0x1592026ca030aba 0x1454026819d0b7e 0xb42cd8a5b069e 0x7440258539005e)) (q (w 0x134401288bb09fe 0x2c4c18d860e804b 0x5cc15b8aae805b 0x132446a8752805f) (w 0x1134227878a8097 0x15622d877e809b 0xa0c2cb80b304d1 0x13402a886880af))) (q (q (w 0x15601287c6809b 0x1d72047c15f1745 0x3da071c16d02ea 0xd9c50540eb8182) (w 0x57e2e4834e8247 0x6665c282cf01d5 0x148c1c4838d01ed 0x1c603c8070835b)) (q (w 0x2a1a0d8c5bd11bd 0x443af41cf896e 0x79e25d82ea83b3 0x28e2027c4b3009d) (w 0x12f433e41eb896a 0x96e25b88f084b3 0x281212fc4b506b9 0x12ec39a42638976)))))) (q (q (q (q (q (w 0xa0625888e484d3 0x2a12151c1870689 0xd0457142a589be 0x44625a8110857b) (w 0x70a161c4dd08f5 0x136c3f641c389ba 0xbae25d8aa285d3 0x1532176c4bd08a1)) (q (w 0x12cc02842ef895e 0xbc625a8a1e80a3 0x1b2179c2fb1159 0x166a190c6190c62) (w 0x22ca1a0ca5b0ba2 0x12242404345874a 0x22ec2688a7886bb 0xdbe26484ea86d7))) (q (q (w 0xc601884f50375 0x13320ddc3e10ee1 0x140c45143878dee 0x1640f6438d911e) (w 0x17a20f6c5390a6e 0x159429c43ab851a 0x3c00886f087b3 0x284427f43dd8016)) (q (w 0x10a61cc852e87c7 0x162a218c3a50055 0x172c3a1445187f2 0x440c744538abe) (w 0x62222cc00b001e 0x1944343445b8022 0x11ee2d1882888d3 0x1b1a242c5030bb9)))) (q (q (q (w 0x29642f544938106 0x12be390858c8957 0xaa21aec3f106b9 0x2a3c2ff44b394de) (w 0x1bec3a084b788e6 0x15f225ec8e51186 0xd6c3dc44c38a26 0x1f1c01287c289eb)) (q (w 0x13fe126829c804b 0x1bca292c32b0eed 0x1536008800f0016 0x165e008800b0315) (w 0x44007800b0fb5 0x172607e879c8b83 0x17222e5c5b70bd1 0x179430445c9821a))) (q (q (w 0x364064877e8ba3 0x4ec024805e8bc7 0x4343c740498282 0x32c40d41038206) (w 0x1b420a0c5e30ef2 0x178e00780110016 0xa7a2f2c0110dc5 0x3f4047460f81b2)) (q (w 0xadc0b28338811f 0xb7c02181e28c2b 0x9dc0c9463185ba 0x182a33ec4df0382) (w 0x21ac42e879b094a 0x1a1e2d08b7e8d0b 0x1702363c2b9155d 0x11d2368c2cf05a2))))) (q (q (q (q (w 0x50452540bd817a 0x83404846d79036 0x125434f40918426 0x1cc61848aa48dc7) (w 0xe5239ac0bf0e5d 0xa921cac8c30e82 0xce424c849504ee 0x1cde2a189df0bfa)) (q (w 0x1cee24c84950d41 0x286c1f2841b0549 0xc2405f873b14e2 0x1a2c3a083e90e6e) (w 0x16c239bc5431186 0x1b8a39ac2770e6a 0x6cc54046e38932 0x1d7e4a483388e8b))) (q (q (w 0x269a3bbc01d0351 0xd143b3478b80c2 0x21741ef83ed1096 0x1de03b89788f63) (w 0x2fc5b783b90d41 0x17842d785ad06f2 0x253445b8a470bba 0x297c49388d30d26)) (q (w 0x140c17e87530c22 0x186c32c81a88fb7 0xab605f82ac8fdb 0x1d823fac70d0a55) (w 0x72c5b44807874a 0xdf40fe8ae88397 0x131430084150766 0x1bec375874108e6)))) (q (q (q (w 0xb8405e8683119a 0xbf4247810d0d9e 0x100a05ec16d0962 0x1b0c23984c5082a) (w 0x123c05e86cf017e 0x1bac37d84b102da 0xbf408682e10d06 0x1b3e0848612817b)) (q (w 0x173c05f83870fb5 0x173e28785e8870f 0x25242bd838710c9 0x1f7442f884110d2) (w 0x14821c3c86104da 0x17a42f583890af6 0xe1e0cd84b1070e 0x2b62290c4b11391))) (q (q (w 0x1f6e0b684b105fa 0x1f6c1578217070d 0x166c26885330b02 0x1ec4432438790c6) (w 0x17a4125851b017a 0xabc4a482b10a42 0x21041c386490fb6 0x76c40d87dd10be)) (q (w 0x2f62c0886303ca 0x35414f801902a1 0x24b446682e10cbe 0x115c345873b0c86) (w 0x252449783391302 0x1f7442f884110d2 0x5b425882fd1036 0x14860d58634870f))))))) (q (q (q (q (q (q (w 0xbf4247810d0979 0x1ac4c844bd8962 0xb840a881fd0212 0x18ac12582970bfa) (w 0x27245b086290e82 0x212c14088c30c22 0xbf43ee885f1082 0x14ce158816d0962)) (q (w 0x21742998221134d 0x218c0ed87db097a 0xe1c2dd8649037a 0x76c40d80bd0b42) (w 0x2ce205ec86303ca 0x9344e441bd8c9e 0x206c25880bd10ce 0x1d4a05ec7bb03b6))) (q (q (w 0x14aa25ec5430fea 0x85c3a9870d12fe 0x1842299c4c703b6 0x14cc43241a7834e) (w 0x14ce26381db097a 0xf444bc80591229 0x24ac47a840d0442 0x167429384d30a66)) (q (w 0x14ce41780bd0b36 0x1cdc2fe897f10c9 0x230c5b08741044a 0xbf43ee885f1082) (w 0x174c31ac16d0962 0x16842c081db070e 0x20bc3dd80bd0a66 0x12c40b68ad8817b)))) (q (q (q (w 0x14ce48889c8870f 0x219c126882f03b6 0x2f6417881b017a 0x1f6e17e83870f75) (w 0x156c45e48099292 0x16ec28d8649116b 0x1dfc5c285eb0bde 0x22f63ed82af056e)) (q (w 0x11140b688f30f61 0x13ac14a86308f63 0x14e432784c70cc6 0x234c2fe85410a9e) (w 0x18443a987410c56 0xac415a82fd1186 0xd3c1c28a0a8a9f 0x14042a7892b11ea))) (q (q (w 0x17ac2f785a10b72 0x21943ed82af0f62 0x1f7442f8861117a 0x230a2a7c8630f76) (w 0x17f43aa87411256 0xb4c52d85a1069e 0x153c4aa84d10a82 0x218c17e881b1012)) (q (w 0x193c33186308a9f 0x5b43158b6103e6 0x217c48886111392 0xac4318c2fd0fba) (w 0x9343dd87db056a 0x153e2a7881b10ce 0xae42cd85a10c69 0x149c40d84d30fb6))))) (q (q (q (q (w 0x28ea31ac7bb0b02 0x16c2331c50f0be6 0x2fc2fe84950e5e 0x198c4328543072a) (w 0x217c4618b610e82 0x160429382fd0fba 0xac415c816d1222 0x206c31a87db1292)) (q (w 0x10021cac54f0f76 0x164432885a90d82 0x774082810d0b1a 0x297c4e486fd0e42) (w 0x51419c45a985fa 0x230c37e891b0d16 0xa8400c89708c6b 0x77408282a301aa))) (q (q (w 0x16a40b6867b03be 0x244430889c90dfa 0x93417e87dd10be 0x1f6c15a82b10b53) (w 0x2f42a7839510ce 0x2f63dd882f1036 0x217447a810d0df9 0x2144d343958f76)) (q (w 0x167c52d840e8a9f 0x2f619580bc881f 0x12de4a68957096d 0x1842331c5110af9) (w 0x202634987b19222 0x35430948bd8676 0x354032897091ab 0x89c158861b0c26)))) (q (q (q (w 0xbf45b083870456 0x23c60ed822291bf 0x237c33487370461 0x41408486310c9e) (w 0x7cc15c82b50562 0x2d844e483870dfa 0x206c3ee885f1082 0x90c258858105fa)) (q (w 0x5b441787bb017a 0x16a431842318f76 0x219c3ed82b50562 0x90c40d87bb0462) (w 0x2f6195882f017a 0x8c618c831b0c91 0x261a2d4c51314d1 0x18c643582310472))) (q (q (w 0xa4416786c710d1 0x8e432485bf0182 0x18c44c38225046a 0xa4605e886b1036) (w 0x15f2327c5a11325 0xfb43b3451d8a3a 0x8e411b89b48cd3 0xa423edc2310e6f)) (q (w 0x16fc30584a511ea 0x8d411c87670c92 0x237e05e886b0476 0x83432482370cd1) (w 0x19a6305860d0b7e 0x8dc01b81990c91 0x1b1c3b388690466 0x129458988f50522)))))) (q (q (q (q (q (w 0x1f6c46f88650cd2 0x2f4435881b044a 0x1f6e4a483868cd3 0xe1c22a82f70559) (w 0x25242d088c70d8e 0x2104536860910d2 0x237e40d87dd10be 0x21ac47bc5b70fb5)) (q (w 0x20bc3cd82fb017a 0x1a4c2db875e91ff 0x1d7e48886110c16 0x8c411b86310ecd) (w 0x2654434463190d6 0x182c481c5a10b6e 0x1d3442e84a50c62 0x1a2c3478643116e))) (q (q (w 0x89415b886b067a 0x21a402688c68c63 0x241648885a10b6e 0x250655a82d71235) (w 0x244404788a9160d 0x1d9a4aac2fb056e 0x19a40bd89110522 0x19a603088f08523)) (q (w 0x1d9c0bd80370125 0x14c429488628ecf 0x25e62a084c70722 0x3e4086848310b9) (w 0x26164888ad892ff 0x2e142f5498785ea 0x25244c9c5b71313 0x17724c3c987055e)))) (q (q (q (w 0x230c30d8733038e 0xbe408486130d8e 0x250406a80cf05ee 0x100c2468472932b) (w 0x19440c986c10d3e 0x115c22a85dd038e 0x297c463873312ae 0xd3a201c6c71186)) (q (w 0x1a448a884b00e6 0x18430d86130072 0x23842ee814f038e 0x1b1c46186110e66) (w 0x10bc3ee885f1082 0x3544ca840310ba 0x21044888941019e 0xbe42c087dd10be))) (q (q (w 0x21a44a4875f05ee 0x182c2d085b70b7a 0x167201cc7bb1036 0x28f423983f111ee) (w 0x1eec42e810d11ea 0x16741f88a1c8807 0x15ec46f886491ef 0xdd408688f70c06)) (q (w 0x1294589885d11ea 0xa444c380390912 0x2f443587bb105e 0x206c31887ba8073) (w 0x166c4bc86068523 0x22dc0a6897f1206 0x1a2c34786430e12 0x241430546319222))))) (q (q (q (q (w 0x18c430a82f50e13 0x206c3bf82b70282 0x20bc05e87bb10d6 0xfc4487804c8c63) (w 0x255c3728473098a 0x4343a686450c86 0x1224252885d11ea 0x20bc01c81410c62)) (q (w 0xe605e886b0f76 0x1f6a026c2fb1179 0x84418e82851312 0x1e6c17d875f0c0e) (w 0x23fc41780bd10d6 0x263a18ec7bb0072 0x35401d841d077a 0x4cc09884c5019e))) (q (q (w 0x18f43758a41029e 0x1a2c34686910c86 0x11842f5413181fa 0x4c419c82af1292) (w 0x244420189b706ea 0x206c3ee885f1082 0xef624482fb0f76 0x217c42089110261)) (q (w 0x22dc2ee83810fba 0x252449783390d1e 0xef42d085b710d2 0x21ac40d831d0912) (w 0x1e6c17d87bb017a 0x1dfa098c82f0072 0xe43cd813112aa 0xe63dd881b105e)))) (q (q (q (w 0x186a098c4190b69 0xfc309431d8cb2 0x96c54480cf01aa 0x19221dec10d0e9a) (w 0x1714306820d0e6e 0xad430d83bd0d0a 0x18a43498869067a 0x244414086110d8e)) (q (w 0x21ac3ee885f1082 0x4b440d8867049a 0xbdc17c82f5044a 0x89445687bb0807) (w 0x26244a4441d9222 0x219c1268635055e 0x3e45b945b59036 0xe5452f86fd0e42))) (q (q (w 0x9343dd85b50b42 0x2444417881b10ce 0x88c0d0829a872b 0x186c03081db056a) (w 0x4341de825b1512 0x184433d88e50c52 0x68415a895e877b 0x18401f82230546)) (q (w 0x53c06780d503b6 0x120407c8ab51512 0x163c1f883bd10ba 0x1c84314867b0b1a) (w 0x210452f88e50c22 0x219c12687dd10be 0xbe417b860b0b42 0x244420e839505ea)))))))) (q (q (q (q (q (w 0x2f4435881b105e 0x297a1dec0390f76 0x16d633f841d9222 0x1eec07e861185be) (w 0xbec40d8867049a 0xe41de879b0c63 0xa0c30543bd905e 0x252431a463d84fe)) (q (w 0x18d6121881b105e 0x182c1188b851419 0x24441ca86350b6e 0x2f41de87bb10d6) (w 0x3f44a4898c8463 0x182c10889ec872b 0x18c41ca85b7035e 0x1eec43582310f36))) (q (q (w 0x20bc05e83bd0486 0x4fc0bd805e8463 0x2bc052819d0276 0x9ae1358267001a) (w 0x4fc0bd821300bd 0x3405780a50276 0x18342ca80571192 0xbec3cd826b0c16)) (q (w 0x20bc1de823105ea 0x219a02bc0bd10d6 0x20bc121824d0072 0x50446240399036) (w 0x17e3dd877f1036 0x23e07e873d011d 0x1eec0a082910805 0x17c17d879b0efe)))) (q (q (q (w 0xadc384886a827f 0x17c17a881b0efe 0x8c605e803900ae 0x88a135caf70dad) (w 0x1840ed88610366 0x52c17189150992 0xe9407c811b10c6 0x24ac240847d074e)) (q (w 0x9ac3dd874d10ba 0x16842c6858f07e2 0x1c843a6885d0c16 0x19e433a86290cfe) (w 0x4fc118886709fe 0x17c17a82fb0f36 0x15c3bf8141056e 0x2f4435881b105e))) (q (q (w 0x263a02bc0390f76 0x10402fc4150766 0x11cc26280cf01aa 0x1bac3a6825b039e) (w 0xb7c34186290df6 0x2c4c42e8375021a 0x217c4208911094a 0x4fe24487bb0fba)) (q (w 0x184a0a5c0fd1315 0x53c06780d50076 0x7ec30d80fd1482 0x1a0c31f86290266) (w 0xce415a82b105be 0x1f7442f88410676 0xee07e84891036 0xea099c5190af9))))) (q (q (q (w 0x206c09f879b0296 0x17a01dc9110f76 0x131406780d5007e 0x53c17181cf08e6) (w 0x233448e86eb029a 0x43434586910c86 0xb8c48f81ce80bf 0x354309803f0082)) (q (w 0x4340a6814f019e 0x13141fb845c827f 0x190c4ab86e508e6 0x195c433813f0c8a) (w 0x118430d81930d7a 0xabc4a482b9056a 0x206c3ee885f1082 0x39e086837501ce))) (q (q (w 0x18430d822b0ecd 0x217c420814f027e 0x4fe112810d0fba 0x78c115839907dd) (w 0x19940c980bf0d72 0xecc34f86a10ca6 0x11cc2628047082a 0x255c37282e3039e)) (q (w 0x4fc32286430cfe 0x43402f80e7067a 0x1294589885d06ea 0xbe417d82f70f36) (w 0x1f7442f88410076 0x244424487bb1036 0x77 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425502),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(18,1040418382992457758),(20,100067437764751),(21,13893189767),(22,9335151509361906786461),(23,51680737886233),(24,128106460790951),(28,56221766015139888880836640),(29,5131996854233191408031105603223584),(36,66497856829283426775498896),(37,4243233078744483151910),(38,32438814507037),(39,12618090910408166268950),(40,12618090910408166268998),(41,1035941727373426827),(42,1058472916629209118),(43,66497783087351374614806560),(47,29322491764172624257720449784463397181794545827871),(56,932325396946477086),(57,113812943519879),(59,127007485730951),(62,37783396492985339107278880),(64,511805285337479959051515661745160391819330),(71,232750863449909237285759721497),(72,1067448230181216398),(76,4464621029226762141752),(83,9187577560622870315189),(85,98416425255046),(91,9335174030106943537182),(92,1139544862318485692),(94,837769597994115158),(95,15089945614031377539106),(98,990912328639144093),(113,10604380193),(116,9298280541962477576307),(117,65288783476248604570755208),(128,13651113095330943262770),(129,711654509138894875),(136,4243215057748501389391),(140,76472675500278829288685715),(145,1058472920723611849),(146,9335137988668561154249),(148,4464621024278556901408),(149,136905372827879),(151,10551929453568162258970),(152,13724936103172250427444),(153,136905372541104),(160,100065758928919),(163,262473513392650549699564290058),(170,9335174027911947329752),(171,1139547609419415733),(175,139104664223925),(181,1099011914909565140),(187,1139547611097555175),(188,1139547609687883957),(191,80273610948643),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,13892149319),(201,14905419600110310195234),(202,95117554827398),(203,99515601338502),(204,9187293788211378331784),(207,1139544312226742453),(211,423371354281426970),(212,1324114368224616454),(214,614088687900872197106937569428),(215,1139547611231781084),(216,1139544312226996437),(218,1135041812513890484),(219,819750800968704134),(220,1089992070801293514),(221,138548129792079),(222,2271899778577775211286597128749090),(225,2535600817311215543840439949131810),(229,70126220951324129169359015),(231,12765561280205473407007),(234,1117025214578606280),(236,98968060395688),(240,2332724719933924086383570313297926),(241,1342130966025822218),(243,12617969311018801094687),(245,104576031414278396255133725),(246,8707921672960638042284),(247,1053944578930204810),(258,131951999180830),(260,139104396075184),(269,819754099772031030),(291,13208413748962376736809),(297,11289668611578937106450),(298,282280554095039643588122443794),(299,11289920815357093109778),(300,10551893412126692425745),(301,10551947470165694996494),(303,103367400792108542938767439),(305,12618090908207934595091),(306,837769598330101906),(307,1089973376620331187),(308,10551929453568162258958),(314,34714767393885933500583382057903757640672481845282),(316,981871588574732318),(320,3506207),(337,29922832695026112912244742),(338,297140974714950986839901093940),(339,133605831155925),(340,14020088512500852293692),(341,36574286111356581564579872),(342,279804675123363607700318855202),(350,262473514573395310948597170186),(351,1441184319908610073),(353,2535581007851665260734022372622370),(357,1094503917571219657),(358,886441239347352598115571785826),(361,9187577560622870315190),(370,9335174031210683580598),(371,104575551798932480008347677),(372,2454431560583041301546289728946210),(373,8296213655892576140887563882840074),(374,27506272499040244306853919),(375,1540278906819895321),(376,481935743771099215),(377,423370803787333661),(384,11585118260682304167978),(393,136905372410025),(398,10884029392041627942946),(400,193138594659002634868287946758),(409,986399382491603098),(416,9298276039463032750258),(418,1058466322848276625),(421,14794739153262386675778),(425,113261912653878),(426,132506721837225),(430,120406858768467),(431,9298276038364058403016),(433,12027664488512367419398),(434,12027736546106405347334),(436,1135007172125237302),(437,8966176093294126809288),(439,13208386729564038815782),(440,126458401448070),(441,76171514204273961841918163),(451,4026990623),(454,9298276032309361516649),(459,86441553801713007995387935),(461,2028466290842674116885172300431366),(463,932345188021313590),(464,12175256455500821782538),(465,12175328513094859710474),(469,1121523863249158325),(471,8634062630277010899082),(481,139104396075225),(487,14564352200),(492,9298240006267967209642),(494,1116991675178483832),(497,1040455772562309254),(505,113261912399926),(512,12470404365078758055954),(514,12470512453668838203410),(519,1094498968896159890),(526,416),(528,1121528813937426601),(530,1135044011470176468),(532,13355924648408021327914),(535,1094495670428213395),(536,129207314800775),(540,13355924648406880313355),(548,1121523315305160857),(552,13651113095330339184727),(553,76473708765689468830515373),(556,124806650757288),(557,6641602578041531351174),(563,16644776088),(564,11695686131284848214050),(566,131953609793590),(572,131956831207503),(573,9150404784419448447030),(578,13872496542763753201720),(585,1040445326933483655),(597,114857140314817161924935740),(599,1878064824006230066),(601,4612231017210527318076),(603,8458366497383650343857979038072858),(604,1062978719844090062),(606,4612194984015730294826),(609,132506654736553),(613,194620672491619),(614,194621209395299),(615,100065222451254),(617,15705358563),(618,16242229475),(619,16242262243),(627,132506990485703),(634,7600770183740147687454),(639,11437499272096421175318),(645,13282160193960348811304),(646,13282196226605859799080),(654,132504641470633),(656,1121523315976298665),(658,10671554584),(665,68723436568618),(674,6937391252185562137352696987500616),(678,1053941280395296874),(679,1058466322848276639),(681,13429734148749316948012),(682,13429788191944845393964),(683,13429788193594314162220),(688,9335151511563211866284),(692,1116992766971658265),(703,517249969341432039186687935647780430217282),(713,1094503917571096746),(715,810742502403670154),(724,9335137998015349260457),(728,13724918087124272185396),(729,13724936101522781667380),(730,315),(736,927840490828922958),(740,981870484633411611),(741,1139547611231748280),(742,131951865495580),(743,1121530463808970936),(744,9335174027362258354361),(753,1035926881885814886),(754,1089970077414260850),(762,1044962121035858055),(763,1139547610761879752),(775,11437373169657520111647),(776,32989308665882),(777,14351864145614343323654),(778,1441184869798633497),(779,14499438098204019736582),(780,14647012050793696149510),(781,14315123789751604543522),(782,2312442300355490579888528234397714),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,131955221250102),(787,3481969),(788,3514655),(789,3547451),(790,37782916774041237999452192),(793,3186967),(797,3318043),(798,139102986346675),(800,131953610326070),(801,3383583),(805,8670902071378999722038),(806,14499591230488700059682),(807,1693488165703065656),(808,14794739135668052885538),(809,14499591248083033849922),(810,3187043),(811,1139547611231617208),(815,123615100291544634567647238),(816,247605539200120032794440384522),(817,132506654941360),(819,277328793864097631546246447120),(820,792729752825061391),(821,3186995),(824,3350835),(825,108208048433055081740124230),(827,3449143),(829,3547447),(830,14905496164052754554914),(831,3416379),(832,1139544311555596466),(835,136901546647641),(836,711649014735487006),(841,3547457),(842,3187015),(843,1441220608355901472),(844,3219787),(845,14647165200672710262850),(846,3252579),(847,14942313105852063088706),(848,15052993570294320398402),(849,3285329),(851,14020966716625668972576),(853,3187019),(854,3285353),(856,262466865186225991416331452422),(857,3481935),(858,3514703),(863,3187027),(866,1121530463808970968),(867,544987235649716256),(868,11437373169657520209951),(869,247614002861602096447494873094),(870,3514711),(871,963137300016918435382201303046),(872,9187406391946964574286),(873,1121530461929537689),(874,1139547609218121885),(876,6774919088359350094984720541106190),(877,136355079987412),(879,2515266406971510306941989988876316),(881,14942425704639981224002),(883,93696068076206599713513494),(885,3514721),(886,1080944184179867760),(888,1116972981198831736),(889,1053922586415644778),(892,1094503917571219669),(893,3514715),(894,423371354281492506),(897,27808651491856696322809878),(901,3416427),(902,3481963),(905,9298280542513911234761),(907,396364600662482975),(909,1044962120431968431),(910,139104060407989),(911,3383667),(912,3416435),(913,3449203),(920,15089999657227509891106),(922,2434178864865948503441732438204450),(924,8892371093803075444872),(925,15053106169082238533698),(927,262466865186225991416331493382),(929,1139544862318100653),(930,1040455772629491847),(931,113809588076679),(932,126457730384072),(933,100067302621214),(934,10551947470165694996502),(935,1558314196654440474),(936,207261968826400),(937,3473502),(938,1121523315976560841),(939,132506654679089),(941,131953878761530),(944,120960977551507),(955,1324114368224616471),(965,129207314800655),(969,1139544860908757149),(983,1441184320109936669),(984,432),(998,1044962122311000233),(999,1058472370967797960),(1001,819735405792378934),(1003,837749804301860922),(1007,14315123807345938333762),(1010,126458401513674),(1012,12064621012759039246370),(1014,252569993078367505851036745734),(1016,37783396492985339040170016),(1018,1914089222441812010),(1020,1135006073687965820),(1022,113812742463647),(1026,1094503917571219662),(1027,1058466873409659027),(1028,321),(1029,1139531116342476954),(1030,13651113095330338922551),(1033,12212194965348715659298),(1106,136355549659256),(1107,196819561537571),(1108,2629919),(1109,113813010866315),(1111,1288079525166702606),(1112,86447346669393529881427990),(1113,113813010899089),(1114,132506923163821),(1115,3449209),(1116,8892393559566422835232),(1117,1094503917638443206),(1118,4026925088),(1119,4464634545523806421080),(1120,8486484160886587252763),(1121,3383390),(1123,544999332895195192),(1124,8966135548799832473746),(1125,1121529913046376658),(1126,3383611),(1127,131951999713310),(1128,2028448957264014187371642338213922),(1129,3481959),(1130,963137299869344482792256454666),(1131,127008761307271),(1132,544992735825428536),(1133,1058466873409683663),(1134,1058466323519676623),(1136,3547423),(1137,14020088509751536091181),(1138,3506270),(1139,10551947485560669921311),(1140,1080949679992578107),(1141,13892116495),(1142,37783211930971210739318816),(1143,113812742332561),(1144,792729752825872427),(1145,68725584363552),(1148,1396182408629731366),(1149,921139219441970303187357958226),(1150,1441220604195176496),(1152,2028466291749516060052333485178886),(1155,2629947),(1156,4611951761595084128287),(1157,139104396075240),(1158,1044962122311065775),(1159,1139547611231568050),(1160,95),(1161,1121530463808848073),(1163,2892097),(1164,8523413684433464967302),(1165,423369154989801494),(1167,2842939),(1168,2580767),(1169,8670987639222433071242),(1170,1134987379708313724),(1171,3440734),(1172,9298244509316563935374),(1174,3383607),(1175,4464634531777025081376),(1176,2629943),(1177,1414228693312036890),(1178,2810167),(1179,1292563883072208918),(1180,3449175),(1181,2810143),(1182,232759326963731764560974307354),(1183,3383639),(1185,2547999),(1186,819742004003135622),(1187,1040450824424702118),(1189,136351656386614),(1190,3416445),(1191,3468402265405652336672),(1192,1612398074918617126),(1193,1139547611231699122),(1195,3416411),(1196,1139547611231748312),(1197,1878064824006098994),(1198,1085494517078286505),(1199,11437499272096421175334),(1200,138548934582331),(1201,563001633689305117),(1202,1878064273109434418),(1203,1121528813870399654),(1204,128108541304966),(1205,8633787858466026315806),(1206,8929278060856559296542),(1207,16174620839),(1208,423355959239426062),(1209,132505715417264),(1210,121510733349021),(1211,1441220604195176480),(1213,16174678121),(1214,120410080493651),(1216,4612208486565724749856),(1217,3039543),(1218,4026990624),(1223,2028448957264014187361744988487686),(1224,2028404384168011861222355525255174),(1225,1139547611231355033),(1227,9298275992726473170974),(1228,1058470171139195019),(1229,1117021357562339383),(1230,13651153631026661179442),(1231,136349642858551),(1232,136905372827849),(1233,7600896314770914394139),(1234,4464535452035131523097),(1235,129207314800782),(1237,1441218404903419936),(1238,1139543212648317098),(1239,8855274911783164182555),(1240,792358097817846380900806754336),(1241,1139544862318485724),(1243,139103053766856),(1244,1139531116342493384),(1246,131955221053470),(1247,11585073225236054728730),(1248,136905372803284),(1249,127007486189710),(1251,13355960682153647882282),(1253,132506990731465),(1254,1630433364417462346),(1255,16175136817),(1256,113262181089338),(1257,232759023588511171590498803726),(1258,13893156879),(1259,9298248997517256466510),(1260,174),(1261,1058466323049865370),(1262,187),(1263,14020088508102268911676),(1264,127007821783182),(1265,3449191),(1266,14832836808),(1267,986407629500252314),(1268,14564360391),(1269,129207784562827),(1271,136903694032953),(1272,833265998635532440),(1273,9187577558973267247304),(1274,1914089222441615402),(1275,16616688732438838669006218255830958086),(1276,139104060407869),(1277,139104060383445),(1278,990912329109119178),(1279,522480785271013458),(1280,837768498281513018),(1281,810742502202261534),(1284,1094498968963555482),(1285,129207314800838),(1286,136905573990569),(1289,10551929440923711389721),(1290,11326598117525976858630),(1291,309513421755047010233657466894),(1292,4612231017210527285304),(1293,51683221241888),(1294,423388948615282714),(1296,68725584314442),(1297,1099011915513651410),(1298,1053963273782313166),(1299,1094503917571063974),(1301,7505387856700126030729720984199195),(1302,309517654286876930768894509116),(1303,1139543212648358089),(1304,13356005721448725102666),(1305,136905372786864),(1306,11584825526706189361181),(1307,1094503917638443174),(1309,138554640253160),(1312,86441664356061815668711446),(1313,1414162721943052317),(1314,2515308503280075497729613917339700),(1315,13208413754460270772294),(1316,1292563883072307222),(1318,28413151358217949630693398),(1319,73752592536779443454320793),(1320,139104395583661),(1321,1139539913509036205),(1322,1121523315976634537),(1323,1139547061341741273),(1325,133605831123122),(1326,3468397745861227175958),(1327,3407966),(1328,563001636373659677),(1329,990912328638898323),(1330,131956026753114),(1331,837755298839748666),(1332,1139543212648366256),(1333,136349106503759),(1334,1139547611231781052),(1336,563013732344250460),(1337,7600878270131204579382),(1338,1855551773738893372),(1341,8486321992267675230262),(1342,1044962122311254216),(1345,6494015110253986848910),(1348,423370803921633306),(1349,128657491878086),(1350,9335174029561348980936),(1352,9298276039463033012434),(1353,6457072074813548388382),(1354,7302553858654636807934968194465862),(1356,1085496717980590253),(1357,1139543212648267957),(1358,1121528814205984944),(1363,13892698187),(1366,16617053857906804222948496783695994914),(1368,75264524642054433703157792),(1369,123616539322239865447612450),(1370,423355959239458838),(1371,12507189738243388162054),(1372,98967724851368),(1374,9335174029561080512725),(1376,145657470096019569166547312004427082432546),(1377,1135044011470176487),(1378,127007486197961),(1380,12175256455500821782571),(1385,563013731404709948),(1388,51681073496096),(1390,1053968771273318600),(1391,114852565067372739238002739),(1394,9298240006267967594703),(1396,2271899778577775247328590166507564),(1397,2271899778577775247328590166507581),(1398,2271889873848535090615370251567138),(1399,9335174029561348972744),(1400,2068998919981883390543564107759622),(1401,1139544862251368668),(1405,1139543212648243401),(1407,10552235715936553009183),(1408,136903694680181),(1410,9335169527061367455956),(1412,1630433372470599754),(1413,7383693401798483610300883088785451),(1414,226503153811488),(1415,1441220604195110944),(1417,139103053611165),(1418,9335174031210750632136),(1420,9335169527061367455961),(1422,931039717331005828323848421448),(1423,1058466873409249419),(1426,1139540462862180509),(1428,626472924366164554466763333774),(1429,13466573562360965169186),(1437,1085494518957547718),(1439,777500098112323837167787278395),(1440,6937420966373282454330931436748870),(1450,990912328638914717),(1455,916177787583101432530488442964),(1456,563001634427633696),(1458,1139539913106366621),(1462,114852565094394337404878905),(1463,517282369375258677201055587897399556145186),(1464,1135039612953878729),(1466,120960977158219),(1467,8929278094949205311694),(1470,1121523865061089449),(1472,136905572950073),(1474,16711884953),(1477,76171514204273961841959128),(1478,9187564043226314383566),(1482,9335174030111171870889),(1483,75263602025646816876478609),(1484,139104396075113),(1485,9335137998015014060238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131417c84151559 0xcf41d984730532 0x19dc3728615057e 0x191c321805f12ae) (w 0x4343a687030c8a 0x1294589885d06ea 0x12243ee885f1082 0xbec0474047856e)) (q (w 0x1dfc0a080470f36 0xe402b89110076 0x2f4435881b105e 0xe63dd816d0f76) (w 0xe201dc5b70c15 0x23344df40398656 0x5542bd40478d16 0x248a02bc51912e6))) (q (q (w 0x143202fc3a51332 0x23e27584ef06f6 0x1b3a01cc0391005 0x39e30d80bd820a) (w 0x13aa09fc0cf11a9 0x4c42c8414b899a 0x1cbc26581318b1a 0x55630d86230caa)) (q (w 0x16320fdc4d105c9 0x1bd40c984cb0b4e 0x9ae4db860a8463 0x1eea148c0b304c9) (w 0x43425b42998282 0xafe0868933091e 0x200a172c9c10af9 0x18221bdc039064e)))) (q (q (q (w 0x16421cac289050a 0xe2458943bd8992 0xfde32b85cb0076 0x16ca079c03701e5) (w 0x100e2ee85e10836 0x155a22ecb2b0aad 0x89410443b7876e 0x14361c184fc896f)) (q (w 0x14ba2cac5c50ac1 0x16ce2648a5f0e16 0x2a32304c707011d 0xae43ca46318eaa) (w 0x95e50a82568c6b 0x18fe451848f10ed 0x45630c86370229 0x18de10d851b1049))) (q (q (w 0x95e0c2809f04ad 0xad4324c22b0679 0x364524812e8cab 0xc4623483108cb3) (w 0x123c2ff446984e2 0x1af611d8a328d0b 0x17ba367c2b10c35 0x263a28fc34f0a3e)) (q (w 0x1b5e1ed83d7088e 0x1c26410850f1049 0x119239bc51709f9 0x17ac2f4842b0712) (w 0x1cf62478ad288cb 0x1d7e44e83df10b5 0x15a64cf85690ef1 0x1d9e0a080cd0ee5))))) (q (q (q (q (w 0x17aa2cbc00f0b2d 0x5aa3bfc5c5059e 0x10dc239416b8b6e 0xd4402844378df6) (w 0x239421b8ab48f37 0x11bc21f44379436 0x239450d8ab50d9a 0x1dbc15c876288df)) (q (w 0x1f7622688b88fb7 0x1d3a13cc2790f95 0x184c387481b878a 0x126c24b86a090d3) (w 0x22b615785ee8937 0x176a21bc10d086d 0x2b6245cc4df09b6 0x23163e487b30572))) (q (q (w 0x207246ac50f0bdd 0x2baa42ec85d01b2 0x17ee2fd85ff0776 0x11d246fc2cf08b1) (w 0x123452f89570766 0x23de02e813c91eb 0x76247fc7310e75 0x43440a49038506)) (q (w 0x23de18d88f6920b 0x24562ae831b14d9 0x1cea060c0c101e1 0xdfc15240f187b6) (w 0x248e11f84c2923b 0x1bf2495c23f0a39 0xf7c41c46fd849a 0x11d40f084729267)))) (q (q (q (w 0xb3c2dd85ea83c3 0xae422685e09283 0x25561ad84ee9293 0x1ea24bcc03f0c3d) (w 0xae442c46358c6a 0xae41ee497f9032 0x24cc41649878436 0xb4428b85e89313)) (q (w 0xc6c18c8a008a2f 0x2c00886ec9317 0x5c43cc498d801e 0x9341fc8590932b) (w 0xbce0b882f29333 0x1fac43f884511a1 0x85602e8214908b 0x4e618f820f0271))) (q (q (w 0x1162107cb090aed 0xfd44c7431f85a2 0x1e6e222879a91a3 0x165a0f5c49103d5) (w 0x7ac3cb42018402 0x121441e41eb906e 0x103a242c8351072 0x96c3e5440f83b2)) (q (w 0x58c520499f907e 0x26d60b987869353 0x26ee0b681730ee5 0x32e22780cb08dd) (w 0x103e0088459081d 0x254a0abc2c902ad 0x11e4428446f83b2 0x20620f808088f3)))))) (q (q (q (q (q (w 0x21e20f6c55903d9 0x43443c499f933e 0x47423f49c5907e 0x3c005845a823b) (w 0x2726533883088b7 0x1ccc1f283e90101 0x140c4618a1b117e 0x27b61f687708103)) (q (w 0x14fa502c54314e1 0x113c4324a078316 0x84c2b24a0f8f0e 0x19f60c0867c8427) (w 0x262a3b3c2930ecd 0x12c44d44317862e 0x114e0ce84528963 0x2ba2330c1830cc1))) (q (q (w 0x12ec4e9498b89ba 0x6f626e81bc9353 0x117225dc4bb1279 0x6144fb445d89ba) (w 0xb364d382cc927b 0xb9215fc4ad057d 0x12b439e49d3847a 0x78625a81e0895b)) (q (w 0x26dc0afc15f0c15 0x13d627a87c0896b 0xf6239ec50f139d 0x113441749f78422) (w 0x21ae226886a905f 0x1b2e27580210d95 0x28d213ac2c304e9 0x11344324a11860a)))) (q (q (q (w 0x20bc41e4a159136 0x287e0c583d8905f 0x2514c05d0129 0x210c1614a35864e) (w 0x122452648438fce 0x28e6243848307e2 0x28f605d817b01d9 0x23dc09d83190021)) (q (w 0x2ec01a80371626 0x5c40b6878e91ef 0x29260b687b8947f 0x1f02525c4a50901) (w 0x5b43444a4d82da 0x296601b808c8d13 0x25e2533c06307dd 0x1c0a4bcc193002e))) (q (q (w 0xbe43114703954e 0x29de25287a894df 0x164253cc3271021 0x22aa53fc185030e) (w 0xfe41de48ab80b2 0x19261628648877b 0x7b44d6820308a5 0x6344d6834083db)) (q (w 0x6360c7818b032e 0x80e461868b1361 0x9521a0c5a311d9 0xb14333425583e6) (w 0x6195800091db 0x167a024c17d0091 0xf4a057c0af0162 0xff446840b180f6))))) (q (q (q (q (w 0xa663b3829882fb 0x25bc10c8023036d 0x14442be84fd071e 0x6de2a188428047) (w 0x287a1c7c4071449 0x1c1d844fd832a 0x13f60c784fc800f 0x17ac50689f10b35)) (q (w 0x231648888c49087 0x1ef43dc82f10f85 0x2444086847285e3 0x26c617e89de91a3) (w 0x812462c2fd1189 0x5b43de420582da 0x287e0b687c293e3 0x2272102c2051491))) (q (q (w 0x244450d4a8187be 0x64888000950b 0x2a1e4888a3512fd 0x12a2547c91116c1) (w 0x16ec36244a9869a 0x28d64888a34952f 0x286c1c3894d16d9 0x12aa50dc91114be)) (q (w 0x146c5be44ab855e 0xaec0d1829e94bf 0x191433f82be953f 0x13be14a84ee857f) (w 0x532461c9111185 0x198a49bc911126e 0xb0430d46638476 0x1be03786889543)))) (q (q (q (w 0x1e92344c10305bd 0x8fc5004aa382e2 0x6ac39b4aa5847a 0x1cde48889268357) (w 0x2002363c9110d8d 0x1a7438849278646 0x1c460b687c88d3b 0x2872554c16d0f65)) (q (w 0x11642374a1d9222 0x275e4eb885888df 0x89403081a10445 0x19ec19e8151053e) (w 0x2aae488869311c2 0x532155c9110555 0x24440a8414d9222 0x10f6488843c82a3))) (q (q (w 0x53a262c9110989 0x24440a9414f9222 0x11d6488847482a7 0x11c2239c91108e5) (w 0x244422044719222 0x110e48884428883 0x11da21fc911087d 0x24441e544779222)) (q (w 0x25c648889708797 0x28b24b1c91112c5 0x24444a74a2d9222 0x285e4888a16929f) (w 0x290250cc9111431 0x244448d4a419222 0x269648889a49237 0x2392463c911118d))))))) (q (q (q (q (q (q (w 0x24443a948e59222 0x2a264888a888ea7 0x2ad2556c9111681 0x24442a24aaf9222) (w 0x1b6648886d88a8b 0x12a173c91105cd 0x24444ff404b9222 0xbe488802e93ff)) (q (w 0x29c245fc911117d 0x24442594a719222 0x12f648884bc8967 0x10da2d9c9110b65) (w 0x244447a44379222 0x69e48881a691eb 0x32a179c91105e5 0x244437e40cb9222))) (q (q (w 0x20648880808dfb 0x281204cc9110131 0x244446c4a059222 0x29864888a6091b3) (w 0x4a21a0c9110681 0x244452e41299222 0x28e64888a3894bb 0x1102101c9110405)) (q (w 0xa643d949118d9a 0x8d44ec42998282 0x2aee10b89d8956b 0x208255fc93b0885) (w 0x218643087c11352 0x17924d4c39108e1 0x53a2e3c34f0b8e 0x8ec3b64ac781fa)))) (q (q (q (w 0x105c050898e9597 0x2b3e2e186c4959b 0x836095820d1465 0x5b43e3832b101d) (w 0x2b4e31488e495a3 0x1d045b74ad582a6 0xbf43d888c30d26 0x2b664a6841c95af)) (q (w 0x282a1e6c4f10799 0xfe450e44f18706 0x2b86366805095b7 0x1f22571c3f908ed) (w 0x8e44ec4ae7816e 0x155e434855695d3 0x21a616882cf0b2d 0x28cc2be851915b9))) (q (q (w 0x15cc2e84add8412 0x93441c457395ba 0x2b7610e89d88ba3 0x1f92575c23b13b1) (w 0x1e5458371000e 0xdc60ef81dd0aad 0xb822abc21913b1 0x20920ffc1ff03ee)) (q (w 0x93415047e5864e 0x29f62878a7c95eb 0x135a57bc55f1649 0x146c4ac8a55172a) (w 0x2bf64d0834e95f3 0x171457c820d0b81 0x1d541a74b038d8a 0x1714581820d08b2))))) (q (q (q (q (w 0x2be63628acf15f2 0x5d4581c8c31619 0x2ae411d8013160f 0x1714008800f0016) (w 0x8942af82af0626 0x15f42ba85ef0bce 0x13a40c885288627 0x1cdc20e89e30e16)) (q (w 0x178c4a985e50992 0x156422c81d90a9a 0x146c28085410abe 0x5a405b41918626) (w 0xa541a8833d0ffa 0x1c8c27584e90b1a 0x230c39b868b13c6 0x17ac2d083270c6e))) (q (q (w 0x254c2f284c90a02 0x2c3798ab903b2 0x442cb8459135a 0x15362b3851b001e) (w 0x4c2a682af160d 0x2c2f18ab90476 0xc4c28d8011001e 0x3e0c8857b044a)) (q (w 0x3c009cab50af5 0xfe4239400f8322 0xa1413585728323 0x146400785c50bd6) (w 0xfe4221400f8626 0x65c20484328627 0x2be400741978516 0x17045288800801f)))) (q (q (q (w 0x55e0078a5f02ae 0x13a448d843b1095 0x179c2f58501055e 0x16442d0873713c6) (w 0x1c8c428824d0b1a 0x2be40ab88190e6e 0x273c581428b801e 0x14644ca85f1055e)) (q (w 0x20b2204c00f136e 0x3c42b828b124e 0x1d0c18a82648517 0x166c3bf86d10166) (w 0x195c2db88430b32 0xa2a0abc00f02ae 0x134c0ab88570992 0x2be400788510a4e))) (q (q (w 0xeb4252840882af 0x156429b80591366 0x3c0ab8853135a 0x1642e18afc80b3) (w 0x3c0ab88530ab2 0x1164016899480b3 0xe5428c82f50672 0x25642db8a6d055e)) (q (w 0x16426a8b950cae 0x1a2c0ab88530ab2 0xb657c800f1186 0x110a02cc35709d1) (w 0x256c20e41578d9a 0x60c0c3852e8517 0x54c1e48442862b 0xcc049415388ee)))))) (q (q (q (q (q (w 0xc943dd403380ea 0x1d4a1d6c16d06f6 0x123c26243c993ea 0x10ce01380ee8813) (w 0x1d4a1d5c2850755 0x230c53a443b8e1a 0x18722a6c54308e7 0xa6c14f82710136)) (q (w 0x8a4349867b0672 0x15ce58187b1045a 0x16522e0c2710c39 0xc8c401419d833a) (w 0x71c57640398072 0x178e14a808e8b2b 0xa627d802907a5 0x11da1e4c3990791))) (q (q (w 0x208c1fc84fb8732 0x18022f2c81d1032 0x1044c745e795b2 0xb9c0e7809d082a) (w 0x53c00b86fb11ea 0x3f455788e50c52 0x2642173ca8506fa 0xb8401f801703ba)) (q (w 0x23943148aaf029e 0x1a822f8c41d0cfe 0x239231bc4470896 0x1d0e1ad86d19222) (w 0x29c22f3c2fd0bcd 0x8ac55047bb8b46 0x1ff619d8339044e 0x1f7a400c9010879)))) (q (q (q (w 0x1eba401c3e707d6 0x10ec297484382c2 0x110442e87bc8877 0xae441e484b80a2) (w 0x1f1c56882689203 0x43441c4911904e 0xefc0de492790e6 0x256e1268a88877f)) (q (w 0x13fa490c9211421 0x263e0668441126a 0x25da4c8c3c30059 0x7ba498c4ff1262) (w 0x88c45582070a6a 0x228424489b083df 0xfc44498a4b0902 0x21d422187a7134e))) (q (q (w 0xe5c06c80f901fa 0xcac41387c7025e 0xf4c1a88ad1064e 0x110c20a8404840f) (w 0x28cc44c45358882 0x1a2c587822507be 0x3643a1888b1186 0x203c193882710ce)) (q (w 0x111456880010f8e 0x202640489769117 0x22ae2fe841f0b61 0x230c3a082fd0bce) (w 0x23843668206932b 0x230c3d888e50e82 0x25c2103c83b13b2 0x203c193882701b2))))) (q (q (q (q (w 0x1f1c568820700c2 0xf7c42b42078002 0x1b22103c867040e 0x2f449e861b0562) (w 0x2444097806900d6 0x2b443f78881108e 0x244641380010f8e 0x7ba4d8c2f70325)) (q (w 0x15ec1e883d30062 0xc9c11d807b0afa 0x7be569825a8063 0x81c44c803113b1) (w 0xbe4073814e93eb 0x238406a82b1056a 0x1ec44b88b03117a 0x227c5c288d481cf))) (q (q (w 0xabc15b82b90f12 0x25c406c88668f13 0x284600087c715a2 0x4fc16f82f70c35) (w 0x2f43674a518292 0x24f45288aaf1236 0x22f2367c7b10c56 0x1954367822705f2)) (q (w 0x18c03288c30d16 0x1fbc44088471422 0x209c00087c715a2 0x1db441d89d9064e) (w 0x7a429f476d93ea 0x2a642e341e98752 0x17bc2f584d50a36 0x227c445871311aa)))) (q (q (q (w 0xc9c41382af0572 0x2b4445088091142 0x87642b821d0412 0x3e453482591595) (w 0x109c2ee880b0a02 0x2b444db89b30b42 0x1a2c32180010f8e 0x219a1d4c68f116e)) (q (w 0xea443a85c7872e 0x27ec3c48acf113e 0x209c00087c715a2 0x15644d684d5064e) (w 0xea61a7868b0c86 0x139c10485110e35 0x8944d547138ab2 0x13cc2878223113e))) (q (q (w 0x135438983a91216 0xc9c4138ad1135a 0x85e10b82088753 0x87610e88570752) (w 0x17f42ff81fd077d 0x227c44585eb0b42 0xabc0e282b10572 0x1a2c3a08b0f12ee)) (q (w 0x230c17e8ad10fde 0xc9c413821d1142 0x276429388571132 0x215c4888866843b) (w 0xea63d8867b11c2 0x14b407c8b7510e9 0x7cc0fe82e10792 0x1c2c3d8862b03f2)))))))) (q (q (q (q (q (q (q (w 0x183c43343bf883a 0xefc1d481bf038a 0x224c42b80010f8e 0xea641387b10cf6) (w 0xad4034806b0d9d 0xcec19e80e705f2 0x1e9a073c8c30d16 0x43407e88750946)) (q (w 0xefc0978866877f 0x39c3d888e10752 0x43e38857104e 0x211c44087ef15a2) (w 0x1f1c56885c68753 0xb5419c43bf8002 0xf260df81c50536 0xea41df8b7710e9))) (q (q (w 0x23844078327104e 0x1db4103821d0f62 0xae442145c79076 0x15c252889f0f4e) (w 0x171c24485e71142 0x15ec2a083bf10ea 0x39c11283a9069e 0x23844078327104e)) (q (w 0x87446187b10d16 0x81c44c876d10ae 0x2b443f78881108e 0x15e41d80010f8e) (w 0x17a42e189e90bdd 0x36455f8268840f 0x2a141ae843e843b 0xc4a1aec7371272)))) (q (q (q (w 0x404438431386b6 0x25b4257841c8203 0x10da1d4c7c70f82 0x16ec2e743bf891e) (w 0xc9c41442c98592 0x113c0668440895f 0x171e49c8736889f 0x1a12389c9211481)) (q (w 0x253416f88d10b0e 0x434322867f12ae 0x10f212dc48f04b6 0x146c1aa471b87e2) (w 0x130e11c84c28edb 0x1e261a685c304d5 0x1c6a3d3c44d0989 0x292c51f471b86b6))) (q (q (w 0x16662db85988f8f 0x51a029c0530e91 0x136c2ca41478306 0x32e0b380ca8b2b) (w 0x2b320cbc28d032d 0xd0c0be428d8686 0xdc60c1837082fb 0x45608a803d04d1)) (q (w 0x1d261e983510885 0x1eca155c44d0555 0xc0c47147ef8572 0xbf415f88ae8607) (w 0x4e609c813a857f 0x1ee4426810d1059 0x13ee08684fa904f 0x20ee49383df104d))))) (q (q (q (q (w 0x4f60ae813d147d 0x2052423c7ef0f91 0xae444d48579202 0x12441734867904a) (w 0xec10881ae85cf 0x21d615880be8423 0x21dc445c2b912ed 0x1f14117875c9127)) (q (w 0x227e247885a9133 0x25843cb830f107d 0x1e4e2df8792861f 0x10f244fc89f1099) (w 0xbf431648af86b6 0xaf61d982bc8c5b 0x23462a286950dfd 0xb8c17e824d1141))) (q (q (w 0x3643e048a185c2 0x3343c248e39042 0x2406457843f1042 0x1672053c5bb014d) (w 0xf3e2df863d079e 0x76422c8a5b069d 0x36452041d9879e 0x79c53988e2879f)) (q (w 0x10f427a843f087a 0x3c607884c483cf 0xb7402181f3028d 0xbec344491185be) (w 0x8dc50146898f1e 0x27945c542378466 0x258619587c49243 0x3be07a828701dd)))) (q (q (q (w 0x20c407f81030f2d 0x16dc50640f58b92 0x40e17d879881ff 0x18a440c82590ec5) (w 0xa1e55788e501b2 0x11ba2e4c9051039 0x8e42d4490581fe 0x1f140b087a492db)) (q (w 0x1b2e36584e882c3 0xece1d983bb0a51 0x13ae0e481c109d5 0x195c07f828508dd) (w 0x134405740ff8076 0x20dc2648834815f 0x26ae53d8822850b 0x13c646e84f1069d))) (q (q (w 0x27621e5c6b50795 0x84407f40838106 0x16dc4c9846481ff 0x1dac0b487c488cb) (w 0x1be4165834e8d6b 0xfe408684768597 0x2204228885e8df3 0x114626f84d910da)) (q (w 0x1f043de83bd0f85 0x9e01387468f87 0x179a3a3c0bd1425 0x12b242fca8f0ada) (w 0x175e4c28a850bae 0x8761a880610439 0xb0416285d904e9 0x17664fb853884eb)))))) (q (q (q (q (q (w 0xa5c40f88170be1 0x8ac13781830136 0x26140d38611155e 0x259a440c2fd151e) (w 0x13e246ec45b08b2 0x146c21041cb8396 0x61c21487e68843 0x1cbc4ca451b8306)) (q (w 0x14cc05f85851327 0x1c342a183010a56 0x15343d8862b0ea6 0x2fc4c9499585fa) (w 0x18440a2829c9327 0x1a4c158824512ee 0x51617e87b10cf6 0xee405f83e90d41))) (q (q (w 0x15c2122c1450bce 0x14cc4ca8585123a 0x1c3431383010a56 0x107c3d8862b0ea6) (w 0x179c1dc82fd0a9a 0xdfc56043018a86 0x15c415a83b90602 0x1a4c3a9862711fa)) (q (w 0xbf42a6841f0f62 0x1f22180c5430bce 0x276412286278656 0x220c42487f30602) (w 0x179c17e854d083e 0x91641e88950a86 0x9140a286271021 0x19405e4145907a)))) (q (q (q (w 0x15a122c151029a 0x27423b40578646 0x239437d8107155e 0x2abc16b829c813b) (w 0x189e3d8867b0192 0x54a02bc057101d 0x80a0a9c3fb01a2 0x9dc4c243fb8912)) (q (w 0x9de05f87310a9a 0x203e39882b91309 0x2a12408c37f0b29 0x64c371869f08aa) (w 0x192411383eb07ce 0x2126461868b0d2e 0x2abc4c282d71235 0x26562ea8984923b))) (q (q (w 0xfc424183911455 0x27a607c8a4b094a 0x153208ac1150299 0x1cb447d49f58b46) (w 0x8bc0b48a8e8e5b 0xbf4255897693ef 0x284651380568957 0x284e245848d0fbd)) (q (w 0x23ba292c5251375 0x15042f348ef86a2 0x1d8c0338818944f 0x1dbc03388589457) (w 0x1e1c066882480cf 0x294637f808e9483 0x15a1afc92906bd 0xe14545459f8b3e))))) (q (q (q (q (w 0x24f416e45238a46 0xbfc12482de9253 0x24f606c803885ff 0x1432487c90f00ad) (w 0x58445e450d8a2a 0x2b7a52fc83911d2 0x230c3088a1d0e82 0x83454b88dc94d3)) (q (w 0xf161e2847494e3 0x276223acaeb0af5 0x5b411b476d8eda 0x29ce26085e6846f) (w 0x29d63e588fd0f69 0x27fa53dc1fd0379 0x54a550c3f90b46 0x291c41a4153820e))) (q (q (w 0xac44884ab99072 0x47255fc1c5049a 0x29a08ec3a712ea 0x97402b4ac189a2) (w 0x16ee2dd805684bb 0x15a2dfc5bf00ad 0x167402b459b8b36 0x134626880568b3b)) (q (w 0x15a26bc58109ad 0x16f402b45b78b6e 0x101e20380568b7b 0x1042205c40b00ad) (w 0x103402b44118b02 0x99e2c08266881b 0x15a2dcc5b900ad 0x160426a426184c2)))) (q (q (q (w 0x2826504805689ab 0x15a548ca9100ad 0x160458241af835e 0x22ee45d80569597) (w 0x15a52dca5b00ad 0x16045c541b18362 0x2b3e2c08b76959b 0x6e2568cb3f00ad)) (q (w 0x160458c41b98b02 0xa9e153805695bf 0x15a217c42f00ad 0x254c02b42d385a6) (w 0xdae1b5805692a7 0x15a229c58108a5 0x1a0402b4a6d94da 0x172e2e580568d03))) (q (q (w 0x15a464c8c900ad 0x16040da4aed962a 0xee01d8056836b 0x15a32bc65700ad) (w 0x7ec02b43f787ee 0x164e2c9805683f7 0x7b2511ca2300ad 0x63402b41ed8b02)) (q (w 0xe3e1c78056831b 0x15a48ac91500ad 0x16044eb4a97952e 0xdce2c0837293af) (w 0x15a207c40f00ad 0x166402b416b82d6 0x25664ac80568b33 0x15a51bca3700ad))))))) (q (q (q (q (q (q (w 0x16041d442c98592 0x232e46580568753 0x15a108c21100ad 0x241402b446f88de) (w 0x1e4e3c98056920b 0x2282053c0a700ad 0x76402b48a18b02 0xafe15f805683b3)) (q (w 0x2482232c46500ad 0x2bc02b49218b02 0xb2e1658056815f 0x15a228c58108a1) (w 0x201402b40ff81fe 0x67e0cf80568b03 0x15a402ca7100ad 0x2b0402b49419282))) (q (q (w 0x23a6474883880af 0x10a2079c46101e5 0xadc4c244618992 0x1d4c26487f494e3) (w 0x2b0622688768feb 0xdba57cc2fd0bf9 0xfa41564afd8a06 0x27264e48a84855b)) (q (w 0x2a12582c24d1235 0x2982583c4450912 0x2c263ca844502e2 0x2b3a4fec9fd0371) (w 0x10f2586ca250846 0x126c2ed83770b06 0x7cc2be86230a02 0xcec2968529044a)))) (q (q (q (w 0x182c4dc82f50722 0x1ccc1a6842d0846 0x1c3447286cd1186 0x80c16082c50ea6) (w 0x26aa2c1c489088a 0xe0c4b985290052 0x6e41a786db0722 0x1a4c3868b0d0b06)) (q (w 0x208c26b87b10ea6 0x20a456f8a570a82 0xe440b87d1103e 0x1e54248881d0912) (w 0x26844d589cc8053 0x6e41a783910eaa 0x26aa2c1c4d71046 0xe4429482251466))) (q (q (w 0xbd44dc85410676 0xd343c4842313f6 0x1d4c345870d0b06 0x2c3427888231186) (w 0x207441280290786 0xa624487950922 0x15b430682f51179 0x26ac1c885290a82)) (q (w 0x2a341a687550372 0x1c3426b88230ace 0xc2c45e41b98ea6 0xb1416082ad0c46) (w 0x13c40dc88290252 0xf7c1f488190936 0x205c3e8881f0052 0x207424b8489088a))))) (q (q (q (q (w 0x1e540b887950922 0x1e540b88a848053 0x20aa014c4450052 0x13a014c0291612) (w 0x5041ae404f8b8e 0x11143bc81670072 0x28620a0c029023e 0x464076882b055e)) (q (w 0x104423180bb0716 0x122406380c50846 0x47c2228a8506ba 0x46641480390052) (w 0x5045c2814102da 0x5060208ae2823f 0x284c309810b029e 0x34406b8a8506ee))) (q (q (w 0x239437d8629009e 0x1b34425816d02cf 0x1f4440f803911ca 0x20743d98445102e) (w 0x2c1a08fc7b3023e 0xdea0dcc7b302da 0x1a9435084170a8a 0xcec17c864d0c46)) (q (w 0x209445f83df0ade 0x205440b87d1103e 0x239436688c30d16 0xdfc2228a850772) (w 0x20a42ea82c50582 0x1a84537833a8617 0x20721c5c3e9055a 0xb74086858513d2)))) (q (q (q (w 0x10460ee82f9034e 0xddc235884b06f5 0x188c37086a1093e 0x26cc41184110ca2) (w 0x168c415838b104a 0xb0416285a10b4a 0x1f4440f85e10bb6 0x2054014812d102e)) (q (w 0x1b34399868b1052 0x18ac39b872311ca 0xee43a9870d0f62 0x5b44618445150a) (w 0x2acc58144118f66 0x26542ea86a105f2 0x26aa248c5a50b4e 0x20ac27089ff1216))) (q (q (w 0x1a8439d8b1d082e 0x207c32686230e02 0x1ccc22288170fa2 0xcea24dc5671186) (w 0xc2c24d82f9139e 0x124446382c1058a 0xee4208850106fe 0x230c345816d150a)) (q (w 0x205c3e8881f1052 0x47c40a87b3088a 0xcac3fd411f8372 0xa6452e41b99552) (w 0x20aa208c1b90f66 0x126e40a81b91012 0x2c0a2c1c74b0ff5 0x25342fe4585855e)))))) (q (q (q (q (q (w 0xf843ed45a58d1a 0x4e2af80128b8f 0x2cea2eac31b08a5 0x234c3a944e789ce) (w 0x183c4af87b48d4b 0x1c1c2f181308db7 0xad432886230e56 0x1d442ee45e38562)) (q (w 0x1ddc14d46e18572 0x7bc3d9429b853a 0x13a386c815103a 0x28f41d68445018e) (w 0x5741ca819f01d6 0xbc2075c319006e 0x9742ce419f82da 0x180c0cf83f107f2))) (q (q (w 0x27c424480eb0ab2 0x38c58983ad094a 0x22c2be40eb9376 0x2a409b83d10a46) (w 0x66409280ef0e72 0x157c30283b10022 0x2ec252800d0ab2 0x22e589892b006e)) (q (w 0x8f40d683950021 0x272c2bd85751342 0x2c4c0ae892b0116 0x3ac4dd80bb01c6) (w 0x2a611e8a288117 0x22c054892b0021 0x38c4dd8b13006e 0x38a008ca3f02ba)))) (q (q (q (w 0xd3c4b9808b95d6 0x21a054ca3f094e 0x16c0388a930866 0x2bac04a8093026a) (w 0x38c4dd80370152 0x5b41a7801102ba 0x262008ca3f094e 0xe0c4a3405b889a)) (q (w 0x21e33d87b080e3 0x83446a81cd0435 0x53a04aca9712ce 0x1afc0348aad1276) (w 0x1a843ef865f0c42 0x20aa054c0d101ae 0x104c24a834f145e 0x1e9c1ed83b90152))) (q (q (w 0x6e440b87d1103e 0xd3a075c03908d6 0x13442ac81b109ce 0x14041a6836a81df) (w 0x168407785db1522 0x22dc21e83f11446 0x3ac37286e9127e 0x160404a88291296)) (q (w 0x2561e0803909a2 0x252c1ed83d70151 0x6e440b87d1103e 0x19ca054c03908d6) (w 0x117c46585b9098e 0xa6420984070152 0x3ae39b89e30286 0x2a43d38417115d))))) (q (q (q (q (w 0xe40dc88291296 0x2a647286eb0d9a 0x6e42f782af12ed 0xd3c0548519170a) (w 0x20ac3d8869301d6 0x25441081430532 0x3ae40a83df104a 0x2bb42db8afb1225)) (q (w 0x3ac05481358ab2 0xf7c41280951042 0xf1c5634095902a 0x2454c89188153) (w 0x296c51188c91206 0x11b4288834f080e 0x134450888bb03a2 0x2541a8835b1042))) (q (q (w 0x242c25440958072 0x1c1458e40eb93ca 0x1dc53187d2826f 0x108c08e83ed0ec6) (w 0x2a142448029069e 0xe8208ec1b9088a 0x26ac3fa852903be 0x31440a811d1042)) (q (w 0x11ac014834f0846 0x122427888230a86 0x1f7c355841d0e16 0x2a141dc849507d2) (w 0x207c1e084450372 0x2b24294411d902e 0x208c41089ab0fea 0x1f7c41286ab0a86)))) (q (q (q (w 0xd341ba8755084a 0x20642f98817103e 0x1f7a0cfc4d71046 0xd5c1b087b30e8e) (w 0x26ac16684e9010a 0x28ec280850f0e12 0x209406287fb102a 0x67c1a7811d0846)) (q (w 0x1f4440f881909e2 0xee42448029102e 0x1074385873713c6 0x1de401c88e50c52) (w 0x2a1424a85f3170a 0x6e422288f3103a 0xa6408b89e6810b 0xe401488210e86))) (q (q (w 0x8942c240c5888a 0x108c0628a330b9e 0x20745c2834f085a 0x2141ef882511e6) (w 0x1fea062c4450372 0x2d5414c411d8cc6 0x2084480874307e2 0x20943b180c5023a)) (q (w 0x207404283df07c2 0x2a14244802911e6 0x1cdc49c84450372 0x1b7a042cb850072) (w 0x2084480825f07ea 0x135c5c68817103e 0xf7c1ed88250786 0xa409684450782))))))))) (q (q (q (q (q (q (q (q (w 0x20ac01c8b850772 0xabc2e285ce818b 0x72c3e6833d0436 0x83428784d7044a) (w 0x230c34583c31466 0x4760dc80851056 0x1eca0cfc4d70c61 0x2074065805111de)) (q (w 0x1d8c0cf80cb89e2 0x122408e882507da 0x20ac5c287790072 0x24e404280c51032) (w 0x6e42228a850e6e 0x1de40658038823b 0x2140628819170a 0x111454287371272))) (q (q (w 0x11ac00340cb8372 0xfd420f89fe800f 0x1a7c1fc872c833f 0x32c4d5819f0dbe) (w 0x207c1f483ed0ec6 0xee4014812d102e 0x1c8c22281b9150a 0x21401c85d30e6e)) (q (w 0xdfc02c40cb823a 0x26ac0cf86df00b3 0x32c41283c3000e 0x31440c811d1042) (w 0x207c01c80851056 0xee4014812d102e 0x24e422281b9150a 0x94a003c73713c6)))) (q (q (q (w 0x9bc1fe82e90606 0x19bc4ff858d0bb6 0x1b7c34f847b1432 0x20844d5819f00b2) (w 0x4b440b87d1103e 0x6e454283b90052 0x1c8c4f188b7088a 0x20a420e894d0e6e)) (q (w 0x23fc4fa40599046 0x72434f8705163a 0x11ec50c85db06fe 0x205c3e8881f092a) (w 0x21641483b9088a 0xe4062c3f90a89 0x11ec09b40cb89c2 0x20a440b881f0dc6))) (q (q (w 0x20741e08b0c823b 0x11140dc8a850912 0x105c4688b1c826f 0x1a54065419f883e) (w 0xe40cf86df0fbe 0x1cdc45b89390772 0x138422285f3150a 0x4b40dc8817103e)) (q (w 0x472065c5670052 0x20ac5428737116e 0x138422285670196 0x208a065c8290372) (w 0x23cc40e84f1010a 0x6e4542881909c2 0x1c39b88b7088a 0x107c18585da810b))))) (q (q (q (q (w 0x207c40e86df0232 0x1cdc45b812d102e 0x5ec09483e90772 0xa41f6876308ce) (w 0x6e44128829150a 0x1a540624119888a 0x207c01c81191426 0x1cdc49c8a85102e)) (q (w 0x209422281b907d2 0x4662708007010a 0x14418c84b51039 0x1d8c49180390436) (w 0xdd41f583770baa 0x46449c882b0196 0x111439b8007010a 0x32e09b80858052))) (q (q (w 0xf6c1e1811d1055 0x1cdc00380cb116e 0x1384222846b150a 0x32e2b380850372) (w 0x774128810f05c5 0x1a7c319819301ba 0x7c1bb88231426 0x209402780510786)) (q (w 0xb14160838b0072 0x205c3e8881f058e 0x1cdc49c848d0916 0x230c345841d0cfe) (w 0xc9440a81431052 0x2a1400388f31056 0x7e40e81b9088a 0x2364463837f0921)))) (q (q (q (w 0x205c3e8881f003e 0xc9440a8829091a 0x6e42228a85000e 0x59c425401f903a) (w 0x24e400f87b30072 0x207c222881d0e6e 0x7e0dc88170fa2 0x16206ec007023d)) (q (w 0x206402cc08509e2 0x3740bd876307c2 0x11ac014803908ce 0x162042c007003e) (w 0x1c00f846b0782 0x208438d8480800f 0x20641ef88250196 0x2a142448039000e))) (q (q (w 0x1cdc49c81b9088a 0x7c0428029022e 0x7e13f8266800f 0xa64af89831331) (w 0x237202cca3308c5 0x8d446a86c50512 0xae419c40858472 0x3761fc828a8197)) (q (w 0x43e3d88693066d 0x154a08bc37f0bb5 0x3a208cc4cb0d3a 0xa2a074ca7d171a) (w 0xfe437e8adb0bf2 0x2b644ef411f849a 0x32c48b87a6826f 0x67e2a187f482cf)))))) (q (q (q (q (q (w 0x4a20d6c5070bb9 0x1d220d8c2b9089a 0x25c20e4c7371272 0x55c47241cb93aa) (w 0x2b401380e482af 0x21ac4514027946a 0x3961948026815b 0x31c1a884430071)) (q (w 0x18f413241cd87e2 0x239436681cc83a3 0x9c072815907a6 0x17842d180ac804f) (w 0x2adc20240e58bba 0x1d0c0ab84150142 0x2abc01e806b06b6 0x107c39a415992e2))) (q (q (w 0x153409b8985117a 0x10fc1f8890e839b 0x239448d86cd0486 0x48c4ba421b819a) (w 0x8d644c833a8247 0x4ee4ba811b0275 0xbf44bb8abf161d 0xae425b833c847b)) (q (w 0x99606c815684bf 0x1ffa137c5b9069d 0x9943db42898656 0xd0c19f88410512) (w 0x2bc20689da84cb 0x99419388168513 0x128454642658ffe 0xb3622284aa858f)))) (q (q (q (w 0x2762171c9650839 0x42c0a741b38366 0x16845c042f180d2 0xa2e145891b009e) (w 0xc2e0a688a90671 0x5a611781691605 0x17842ef85a70b29 0xc96146843e845f)) (q (w 0xab20b5c2a702d5 0xbdc22a82a784ca 0x12342458a44855b 0x1c5c01c433784ca) (w 0x5bc3d7433f86a2 0xd0e327859a82df 0x209444d888b1071 0x9ec06e4361913a))) (q (q (w 0x6c57840dd84e2 0x55c225803d020e 0xfe40278971155e 0xde42ed436b84ca) (w 0x8521bcc50509d2 0x25543f142158636 0x284a1c5c181030e 0x18a41ed82f1027e)) (q (w 0xe5613288e5150a 0x101614e89430299 0x261220ac41508e1 0x25e4563442391d2) (w 0x18a412481f3038a 0x18440d3842314be 0x21fc3f588e5155e 0x23a43d288390f8a))))) (q (q (q (q (w 0x2aba216c26502c2 0x1842219c86501b2 0x20e45578423052e 0x2764193882511d2) (w 0x5843e2812701f2 0xd72090c1210236 0x21940908a41141e 0x9941228802824f)) (q (w 0x74c105898c88c7 0x24c046819901ee 0x118c3b5817b006e 0x1844d789750176) (w 0x25c45578629088e 0x21fc3f588e5150a 0x1f145c288390912 0x49c00087c501b2))) (q (q (w 0x219420681210902 0x5b43e2408d904a 0x234093c0010127 0xbf4525889c811b) (w 0x1f140b6816711d2 0x103409084810912 0x66644d88651072 0x59c105ca4b11d1)) (q (w 0x1bbc349882506c2 0x12241b0c89b0f4e 0x1034090848108c7 0x292c551808d10ca) (w 0x1b62233c40d0242 0xebc26887530d66 0x56c03080791522 0x26d40ba80df0ed6)))) (q (q (q (w 0x340ae8aa30946 0x103424383910902 0x227417e89850242 0xa4c41c886708ce) (w 0x17fa03cc8650332 0x167417e85a115b2 0x37e44e840d04c2 0x1e6412808d00f1)) (q (w 0x2a12046c0df1071 0x1224046890f142a 0x1e413081210902 0xca4049408d881a) (w 0x1e64ee8079011a 0x2152046c3c70da1 0x1e9206fc76b07c2 0x56e0ae817b0e26))) (q (q (w 0x5d63d281610e25 0x56c07680370276 0x3405580a50486 0x118a01bc7c50012) (w 0x292c24080f302c2 0x36401b889d1016 0x48406f832b0f8a 0x2400680ab014a)) (q (w 0x7c41288390166 0x276403c826704fa 0x279a004c865146a 0x226c2f485eb0712) (w 0x2cc1218121134a 0x219400488250f0e 0xc9c03c826704fa 0x69430f400993b2))))))) (q (q (q (q (q (q (w 0x36436482a10cfa 0x1f143f2800d84ca 0x19dc4ec858d0656 0x1cdc0ef81dd0e42) (w 0x22242d984c9083a 0x20e412187eb012e 0x219403c89db1122 0x48405984870722)) (q (w 0x2960ba87c4806f 0x25d43aa816d06c1 0x12042448839014a 0x28d441287c501b2) (w 0x219c18540a590ca 0x67410587c7135e 0x364052889d1496 0x99c4ec832b0f8a))) (q (q (w 0xdc51a8825003e 0x244ed84d70486 0x219403c80b30242 0x7e4d7842c8013) (w 0x21941f880d90391 0xde3f2832b0f8a 0x1ad44b840a580c2 0x36401b807b014a)) (q (w 0xcac3e28327104a 0x282a01bc9d910ca 0x25c2052c9a7043a 0x19dc150801902da) (w 0xac430d80bd0e6e 0x1f1443f87eb056a 0x93458282651072 0x20e44ed889103ba)))) (q (q (q (w 0x31c2da82df05ba 0xbf40008079049a 0x48401b8a4b113a 0x59449840b39072) (w 0xa0c13340c98192 0x322004c0790012 0x2d405d8787056e 0x1f1441c80790166)) (q (w 0x227414980090002 0x7c09080371496 0x2603c80970002 0x2400fca351049) (w 0x290a004c9d90646 0x23201bc6450cfe 0x25c4084806b0dae 0x5f203cc265155e))) (q (q (w 0x5b403c40b387ae 0x215443f87eb012e 0x3644ee88390012 0x12c205ac7c510ca) (w 0x2d400f4037806e 0xadc0b7401f8002 0x249c1268404816b 0x2c2c21440c99072)) (q (w 0x17452c40df8732 0x10ca02ec07b02f6 0x1f1451a882502da 0x9cc19b40ed8002) (w 0x1b942ef84c50812 0x191c3218377116e 0x48609784bb0cb2 0x1024139837f066d))))) (q (q (q (q (w 0x1b942ef85e1098a 0x10143238643116e 0xbc4533413b829a 0x284c34d813f0d76) (w 0x18620a6c2650916 0x994002415b84ca 0x586132861e800b 0xbaa0b2c2650c41)) (q (w 0x99436f416f84ca 0x666132834a82eb 0x1f7a0e4c2650d3d 0x994350420b84ca) (w 0x9861328652843b 0x185a133c2650c25 0x9942bf427384ca 0xa9613282a48507))) (q (q (w 0x70a161c2650585 0x99432f41c384ca 0xba613282e885d7 0x1b8a185c2651315) (w 0x99439d432984ca 0x4fe132813e8657 0x17ea05ec2650179 0x99412b433784ca)) (q (w 0x206132808084af 0xdc21a5c26515ad 0x9942f8436184ca 0xe2613286ce86e3) (w 0x18da073c26501cd 0x99417343af84ca 0xc86132832085cf 0xc02078c26501e1)))) (q (q (q (w 0x99413a430184ca 0x916132824484eb 0x4521e3c2651091 0x99447f411584ca) (w 0x10b613289288853 0x562219c2651425 0x1fc4ec415984ca 0xc6191803080ff)) (q (w 0xb9a07ac14301e9 0x1fc1e8416382c6 0x3f40d3407f874e 0x20dc445889484cb) (w 0x281a173c8971046 0x1fc0c7807f100e 0x7e42ca43a78ec2 0xe1c58183db04f6))) (q (q (w 0x118e0b688c711b2 0x119e41582b90fee 0x1f2a236c2670415 0x1a941b7447182da) (w 0xddc1dc828c86df 0xae437385de88f7 0x2360468970890f 0x186a248c0851465)) (q (w 0x22f4581830d058a 0x1286461868b0d2e 0x25821cec39d0871 0x20e417b861b027e) (w 0xb7a21cc7eb10fe 0x2aba16fc2dd0086 0xcea253c611052e 0x1c8c2f14047808e)))))) (q (q (q (q (q (w 0x2c0c26482f911a6 0x2a3c45e87530e6e 0x1fac43f88910d8e 0x12a632c837a8677) (w 0x12c64938839049a 0x2b4c25ac12f06f5 0x3b649380ec896f 0x1ae4031806907dd)) (q (w 0x1234219826104ce 0x99c30d42618916 0x10c41d283a6891b 0x8e1b380228863) (w 0x1ed2037c07500dd 0xc8c09c44bb82da 0x10ac1e180e1128a 0x30e06180f7147a))) (q (q (w 0x5744dd8a8301c5 0x30c03740e18472 0x66c0eb80e100ea 0x38c51f89bb006a) (w 0xd3a01ac35502ba 0xd611c80350a3a 0x1be170891f0321 0xbb422584470735)) (q (w 0xd6c08883f902a6 0x239437d86cd0c52 0x30e1eb83ae80eb 0x3861ad83cb11c9) (w 0x9e207bc5d11049 0x2762088c4890c1a 0xf843334139916a 0x26fc48380ca8323)))) (q (q (q (w 0xf6c09f84328337 0x1fdc442862905e2 0x16542ee41d7891e 0x1041ff86b08473) (w 0x216c44f874f143a 0xb8647286fb0fb2 0xbb618c8b1302bd 0x7860a7806b03c1)) (q (w 0x21fa1aac6950415 0x5340f0439b87be 0x82a0a6caaf029e 0xbc409f839508aa) (w 0x5320f0c8e50c52 0x18a41eb83db07be 0x199a0a6c8e50df6 0x23e417b82f9037e))) (q (q (w 0x38a1e1c0cb0d8e 0x21c4af42338466 0xf2e0868a68810f 0x23621ffc3290325) (w 0x514451442b92f6 0x1bf41988b04828b 0x88e11189d8898b 0x2762273c07b13b1)) (q (w 0x168c57c45058062 0x276419381b88a33 0x148e311821c8a3b 0xa9211bc23713b1) (w 0x175c35383db0836 0x123c479868514d2 0x10744a688f505fa 0x18022a9c8c30d16))))) (q (q (q (q (w 0x15c40c984c103f2 0x16b41f281c30392 0xaec15985db07d2 0x23644a687190e66) (w 0x70e226841d1186 0x782159c001143d 0x297215dca5d07ae 0xddc220457581b2)) (q (w 0x15fe24c832b075e 0xeba2c0c0f906b9 0x1ac175459582ca 0x167622688628b37) (w 0x16d600c801b0095 0x10ea1a3c3470741 0x12aa2e8c043008a 0x14544db44ab897e))) (q (q (w 0x27622eac0ff12b2 0x56443741ab8356 0xbf453845d78fc2 0xfee1fd8a848bb7) (w 0x2e6a2f4c3d70391 0x22dc45c45f189a2 0x1d3408686470276 0x24e4243843e8277)) (q (w 0x822243c8b70cee 0x77c13345f995d6 0x17462e8814e8bf7 0x6c01e83b90649) (w 0x25c454286cd06ee 0x21b447286d1155e 0x11ea027c04f0fc2 0x234542884f0fb2)))) (q (q (q (w 0x2abc4b8803d0036 0xc9647286cd087e 0x110221fc4071195 0xc9647286cd064a) (w 0xddc06286950865 0x239454286cd00a2 0x2ab435f820a80a3 0x24e41dc849507b6)) (q (w 0x1b42062c737150a 0x382219c32509ea 0x5f4034814f008a 0x24e41dc83db115e) (w 0x1cdc54280d711c2 0x1972022c7430f62 0x20c20bec1a902c2 0x16342c5824d07f2))) (q (q (w 0x2b8c39f814e88f7 0x239437d862911ea 0x18161978abe8c07 0x8ec3ae461389fe) (w 0x1ee44de83e11466 0x30616780c08c2f 0x2bd230cc4450921 0x1da403c461f81b2)) (q (w 0xe2c26780d907c2 0xa1c39b810513c6 0x211c09487c4850f 0xfb419046218f92) (w 0x34406b81648c63 0x1441b588f5075e 0x1f44022881880a3 0x18ce06c881f01b2)))))))) (q (q (q (q (q (q (q (w 0x99c37f46378866 0x10cc31984788c87 0x230c345823c8867 0x20fa11ec41d0cfe) (w 0x11e643c882b072e 0x5040f743238646 0x1bec40a85c900a2 0x10743908a7f11ca)) (q (w 0x3641b5405187f2 0x1c842288a7f00a2 0x14601c83f9083a 0x1792005c00b07c5) (w 0x58c3ca4141825e 0x217440f87d1102a 0x3d41bd8aaf01b2 0x1796226808088a3))) (q (q (w 0x20a2319c2b90241 0x206410881f0102 0x70a322c2fd0399 0xbf409b41c38a06) (w 0x217a327c47104f2 0x197e3e5865384f2 0x1dba339c4a50f25 0x1a1641e87c9142e)) (q (w 0x205441186451049 0x206234ac81f0fa2 0x216204ac0d9012a 0xa6a34dc3df0f4e) (w 0x364267431d863a 0x1a7646287ca899f 0x133626681650ded 0x207234fc8b91105)))) (q (q (q (w 0x1f4440a879502c6 0x28fc2284163903e 0x11b2350ca350286 0x10ac4b8845500d6) (w 0x2c0c1ed822503c2 0x20cc3ea8857107a 0x43408385c907ae 0x1a96472862905e2)) (q (w 0x1aae57b871d08b1 0x1aac2448adb06f5 0x1aae2ac8b9b12da 0x20f440a83db03c1) (w 0xe520f0c3d71066 0x12fe4418829097e 0x1c3c26c80df10f9 0x1ac612683c281bf))) (q (q (w 0x1aac0a0c14106f5 0x10744ab83c10d4a 0x1a8419388e50c52 0x8e618682388d67) (w 0x168c34b8b0307b6 0x1f5442b883d0196 0x1a4c08685c9138a 0x1ad646187330f62)) (q (w 0xf1424781d71055 0x2394314814f155e 0x138435986b503af 0xc9c20e89570ace) (w 0x1ad61f083c28d67 0x20c443b881d049a 0xc9c35987e110da 0x1ec433d86930ace))))) (q (q (q (q (w 0x2a840ff81188d67 0xe4c35584710a32 0x43427d8477143e 0x27c425d871107f2) (w 0x159c27086b3075a 0x255c33f86a10782 0x27640a1841d129a 0xe6404e82668233)) (q (w 0xbc440f88230416 0x37a0ffc8e50c52 0xf6c0ff82bb027e 0xf5c1e284bf0916) (w 0x1ac55782f10a36 0x37e4728629029e 0xc9c3528aaf03c2 0x146c4ab85f30ace))) (q (q (w 0x4642f8841d0e16 0x1a920ffc9d90782 0x255c19381d7064e 0x75e4ec81ff083a) (w 0x8fc4ec820f0f99 0x287c20783990a26 0x442f8879315ee 0x107438580e30782)) (q (w 0x206c56a40118286 0x255c08681b901b2 0x276419383ad083a 0x75c25d801108e2) (w 0x4608c86a10286 0x207415c885d1239 0x21dc4188a350233 0x46008814313e2)))) (q (q (q (w 0x26fa0dcc3271029 0x75e41488a305fa 0xdea0ffc2fd0335 0x1384028420f81b2) (w 0xe4e51a8011047f 0xbe40df81df0711 0x1b1c4ad895f01aa 0x25fc52e81ef0336)) (q (w 0x209c42c88531032 0x50c42787d9105a 0x216a1e2c7b10cf6 0x20b442c88191116) (w 0x215c50c883e897f 0xbe44d844fb907a 0x99c0b087fd0c92 0x146e107891c8a27))) (q (q (w 0x20b451a881912fe 0x9c412b45f18022 0x2abc48d806300ca 0x8a350c98512e2) (w 0x1a02011cb13024a 0x1d14207818d04ba 0x13444b68a9903d2 0x28d40118450824b)) (q (w 0x28d422840238be2 0xbb457b840e831b 0x2a2c1b384c3031a 0x50c19681250046) (w 0xe4c011c5f1146a 0x6364178408824b 0x1b244a481c70c39 0x19ec45b830d067a)))))) (q (q (q (q (q (w 0x59c08385af0d26 0x48415586ef0dd2 0xdec417818d091e 0x215c41e87d51066) (w 0x4941c9883f102a 0x18cc4154121946a 0xefc4518885015a 0x28d41bd8125021a)) (q (w 0x8ba090c3930242 0x1f84560894906fe 0xcf417c88770572 0x24b434587330196) (w 0x159c270837b0d92 0x207412688770572 0x8c0908831146a 0x8c40488788047))) (q (q (w 0x21dc51a881d0572 0x2922011c1211062 0x38c00885050286 0x186a008c0230286) (w 0xfc1168023827e 0x7bc52e82f905ee 0x9343088a8901ce 0x220c3f988291136)) (q (w 0x115c1ca4121821a 0x219c06481258576 0x48441287eb10fe 0xdea0c6c3df0022) (w 0x97640c822f8362 0x26240c6885510b2 0x445328011146a 0x209443384b0831b)))) (q (q (q (w 0x20f442b81288557 0x6341e0823e8577 0x20bc15d418d946a 0x21cc117881c847f) (w 0x28d4008818d10ee 0x83c52e418d82da 0x4960928a5c86cf 0x20e442a8a35104a)) (q (w 0x226c439887f0fd6 0x20b21c9c3df0022 0x28d41c9881906ce 0x20e21c9c01114ca) (w 0x28d4008823f847e 0x83c50a813a872b 0x4444d882510ce 0x4ee1ca818d146a))) (q (q (w 0x28d4204c3671051 0x5ec47b4451872a 0x31c41587db147a 0x2974479816307da) (w 0x252c2b482b9055e 0x28d415c87d3015e 0x1d14228813b072a 0x634268839303d2)) (q (w 0x7a64a58128815f 0x90c51b88b70685 0xe5c32c81a10c8e 0x13440f4820f126e) (w 0x2762121c37b021a 0x4ec2288243015e 0x2be51a818d072a 0x2741bd85c10d91))))) (q (q (q (q (w 0x8b43b288b30722 0x5a44ec867b0452 0x20e43d886c7130a 0x1f5441e881510ae) (w 0xe4c0c680111066 0x29bc1b84011946a 0x122c1f480d1043a 0x208c21b8a5d11ea)) (q (w 0xb04162881f0fa2 0x7a20c6c10d0572 0x10241bd818d0aea 0x440578a350276) (w 0x20c408c88768023 0x460b68a350022 0x12ca057c33f13a9 0x20fc3cb830f093a))) (q (q (w 0x4ee2658b5e8233 0x63628583290e09 0x90e58185c712fd 0x15642bd8225146a) (w 0x2a3c363882a867f 0x21621c9ca6b0687 0x9121c9c3930686 0x186c3148245827e)) (q (w 0x89c30282b10d06 0x584332422b8456 0x242406a81e383c6 0x424082822b1262) (w 0x228c12682270d0a 0x1fcc414876f00ce 0xa6a033c1431106 0x8ae32e82311306)))) (q (q (q (w 0x8aa118ca3506a5 0xe040c181f30652 0x1f44c084db038e 0x93415c86e11212) (w 0x6ec17e85a30462 0xcfc1c9806709c2 0x19e2938a3513a2 0x20640ddc23d10b5)) (q (w 0x28d42938067109e 0x2802033c33f13a2 0x26dc54d8aa50b52 0x8c62ac80131396) (w 0x8e214dc6c71079 0x261439984570612 0x215c3ea88c309f6 0x8e641e883f0b46))) (q (q (w 0x1b8422b81c70319 0x6362d1807d1302 0x205411882390535 0x28d42b3801109c2) (w 0xf6c194423180ce 0xfc42c884cb0dea 0x8e629384890902 0x106c0fb83db0615)) (q (w 0x8e44a785ff0c5a 0x1c7c4a682dd07ae 0x1a2c34680f9119a 0x9342938b0f008e) (w 0x149c11e404785fa 0x7de41488a31106 0x113437a86c10275 0x125408e83290332))))))) (q (q (q (q (q (w 0x22dc15483d707b6 0x1a34347871f129a 0x4ee2d1881f0d16 0x71433381fd08e5) (w 0x4ec34b8b0f12ee 0x1f4441582fd0b46 0x149c23584e1103e 0x666364837a8277)) (q (w 0x93419e868b125a 0x6fc04342398572 0x159c17c82f70cce 0x22143fb82b90112) (w 0x7cc0b0822a810f 0x13fc16e801d037e 0x1a2c49688cd11f2 0x42408280870196))) (q (q (w 0xae4126852709c2 0x78a043c8850fee 0x19fc0a788a100d2 0x257c33c86750c52) (w 0x33c06a8667037e 0x66c20282f905ee 0x1fdc4428239010e 0x93404485670a4e)) (q (w 0x59419540878572 0x60c06a845709b6 0x1b844c08109020a 0x7fc484893100fa) (w 0xae404382fd0b46 0x17e40fb813b049a 0x28d403380890462 0xa32043c0110ace)))) (q (q (q (w 0x3544ce84570932 0x1c7c03e89810212 0x93417e81ff1262 0x25fc4eb885b0d16) (w 0x213c3ec84bf1032 0x8c42fc81f7010e 0x2624033ca3500ce 0x1bdc26582e280fb)) (q (w 0xfc4376801505d6 0x26bc52584a5163e 0x1fac293814301f2 0x209443384a9003e) (w 0xf7c270801101ee 0x7e03e8067146a 0x21e4ec832704b9 0x19c00f885510b2))) (q (q (w 0x20a411e88a2803f 0xbf40c6413b9106 0x2094433889d008e 0xf7c293813b10fe) (w 0x19c00884e1146a 0x2062023c01f00fa 0x216c4ec8327047a 0x149c00f8047109e)) (q (w 0x8b418e401f80fa 0x118a023c2f905ee 0x159c4178a3510ae 0x24cc41e87d509c2) (w 0x1ac17580c280cf 0x1f64b8808d155e 0x232061c8830fe6 0x28d404a80c3089a))))) (q (q (q (q (w 0x19c00f801106f6 0x1a4035838880cf 0x39c4b88229045a 0xee41aa85448187) (w 0x17843d383f106fe 0x24fc45b86eb1446 0x1a3c34885a10b5a 0x13844bb892f0d16)) (q (w 0xdec543844d05fa 0x213c00880ef10b6 0x2152077c859105a 0x19c42c80ef010e) (w 0x25d4218401f803e 0xdec06c80370f52 0x28d441e8829049a 0x7c00883a5158a))) (q (q (w 0x28e43238afe80cf 0x20541bd80d9090e 0x10c2043c3a5105e 0x3e432c40ef936e) (w 0x20ac199824d0572 0x20aa0c6c2fd061e 0x634226834102ce 0x59c244843082cf)) (q (w 0x28d404380ef06f6 0x7c00883a5158a 0xfc4052406780ce 0x29606c8486810f) (w 0x17c3a282890315 0x1fc03384d10b26 0x7e008801f074a 0x2472033c5591595)))) (q (q (q (w 0x11c2077c0d90572 0x25d425283750696 0x7a0b3ca3f0912 0x20bc542401f82da) (w 0xf3c3d4418b8912 0x18a454287a71296 0xdec46188e50dca 0x75c259882a831b)) (q (w 0x18ac31a80fd137e 0x62a0cdc7b1130a 0x62e51a8489031a 0x135c288890d13b1) (w 0x7de41784fa831b 0x20a40ffc0d900f9 0x1e9c115c8830fe6 0x230c34586e5097e))) (q (q (w 0x6341bd81f70463 0x1a6c44d418d803e 0x230c372837b0f4e 0x62c2528975031a) (w 0x62e0b684890022 0x290a0c6c3af01e1 0x20f441487a9049a 0x66c06583688473)) (q (w 0x230c345830f0232 0x4663d8862b0472 0x25fc42b80a90c69 0xdec2268203087a) (w 0x8e408c8a2507e2 0x1b34314818b0022 0x28d43d8862b11ca 0xa9803e)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,159),(2,1805962143481282566),(3,119309226369078),(4,1080984320984899696),(5,69823804938906642385535142),(6,421969577030705656456758333513648002187274),(7,9335174030109896728654),(8,1117019715812147231),(9,16980517037),(15,1117021915707818015),(17,2028377149487147582856308617043978),(18,1040418382992457758),(19,14161666199),(20,284755831075917288663650066470),(21,13893189767),(22,1139547611097399374),(23,3691380761),(24,132505044115601),(25,6494042131851751071879),(26,8892389085659046068257),(27,265739867886166038),(28,1491030),(29,1139547609687883890),(34,2332732150294427396269865938714655),(35,421968912396457542649912455943330197807138),(36,544750443145480824945900683408),(37,517972787932479526),(38,32438814507037),(39,65890700316498841330507798),(40,4422025862301046316902538906173471),(41,126457730367627),(42,1058472916629209118),(43,1121525515335147634),(44,8892371094353166794928),(45,544997684231725112),(46,62569327544399744113778833),(47,8670987648569691291822),(51,76473708761182572816007283),(55,284754017687187867269845041178),(56,127008157278374),(57,113812943519879),(58,2332732150294538076734308196016134),(59,127007485730951),(60,2028456385810464504892163100950546),(62,247614304908503967882344128534),(63,14698537099),(64,5030607089134385638533765167235104),(65,13892706439),(66,9187564043225642967215),(67,581898014938210922210647080991),(69,132503030710305),(70,3247018813573319352342),(71,891425031574052344718489354278),(72,1067448230181216398),(73,131951999451169),(74,4766908536861892264854642502131735),(76,544997684231733304),(78,409868250168680467),(82,127243907144467899847467039),(83,1121525514999603314),(84,614088082552527674853455822879),(85,98416425255046),(86,138555109113945),(87,7637771750030138662927),(88,113812742463633),(89,2332724718724998266767289320816646),(90,1441184320042803225),(91,9335174030106943537182),(92,1139544862318485692),(94,14351832620417824284678),(95,15089945614031377539106),(96,75263602079690012673384598),(97,2292159897098957734867316498489366),(98,2535583481011882170359681764605984),(100,39881261899389527615064919489227513878),(101,1441218405239021600),(110,517963990765641781),(111,33070332911130015918315110412044522329498324295706),(112,463918595677175822),(113,10604380193),(114,113648325319747527796129848),(115,247611886318976968973818789919),(116,76171514199764864320782451),(117,8892389116998617612505),(118,1080983769819512863),(119,4464503911444576993311),(120,123323420671525002253295648),(121,75263048690874751508447377),(122,981886983817388059),(123,8855274924974552252467),(127,1139547609688113266),(128,916146359274931756155043266610),(129,927827290380279867),(135,4026990640),(136,8707845090874372104222),(138,3189129079498501617188107814150684140422447110),(139,1693419988130136137),(142,511825889608668849076150633834767496839222),(143,37783175023969513712836634),(144,41210936098283714778547633101478297631),(145,8671010167668145250461),(146,2454419177555686444891673930760223),(147,16107044897),(148,544997683224838176),(149,136905372827879),(151,10551929453568162258970),(152,921139219441970303187357696050),(153,136905372541104),(154,9335174030111171895410),(155,563012083009683516),(156,16175161517),(157,623996739915803103572584259616),(158,8117414156033902870561),(159,14351814606019314769930),(160,470998320466051795553928791458663744397338),(162,76171477274726773384159287),(163,32040223802813787805122570),(165,108211921663782136115421222),(166,2332724719933776404322046907244570),(167,1288047087694594062),(168,1288047087694561294),(169,856757880895007686586643243027),(170,4125806661722910743014263376384913609589063714),(171,47834259308566),(172,2312449737668424247267662166745110),(173,1787947744971800582),(175,1139531665427103925),(176,1823976541990764550),(177,8043618185734082969631),(178,1841990940500246534),(179,4482954787901260656058175896961057),(180,62126165319697),(181,9335174021863693820018),(183,1012721393541430119660534218762),(186,307039356319764441765379637276),(187,1139547611097555175),(188,1139547609687883957),(190,30829084315358019092299782),(191,80273610948643),(196,91819019944070),(197,74961924207277842474360863),(198,1010265462141132817909242495008),(199,124804368777350),(200,277328794860235325074491899938),(201,14905419600110310195234),(202,95117554827398),(203,544759813944144032382082695302),(204,11437819026020629889055),(206,9335174029561348718773),(207,4612203994514123972650),(211,32989308600346),(212,1324114368224616454),(213,136904701427881),(214,13872496542763081728041),(215,1139547610761887858),(216,544997683157721120),(217,15503515783),(218,1135041810835865715),(219,579393721486876025016562384936),(220,102266325909558),(221,5111677286176934997575028611407904),(222,277331515939561726010775109666),(225,2535600816101920748820185536020513),(228,1824012830304206920),(229,932353976664580118),(230,2535598340524442599377111775199264),(231,12765561280205473407007),(232,9335043395481851289746),(234,1117025214578606280),(235,777502516148259315945191202842),(236,76472675635408809349152882),(240,41209840848156351547838317052777717783),(241,32038157726939636452900870),(243,846820507706706249576388157522),(244,74960115975947520185909280),(245,856725236208822013031818412063),(246,626472622171607639805522198643),(247,409860003831472142),(251,9298276008123998036026),(253,9335174026812368273522),(255,247614304908503979427350446111),(256,98967926169768),(257,9335043359741414146080),(258,131955221053473),(259,1139547610493280440),(260,139104396075184),(261,1747451636638908488),(262,136905372786861),(263,102258272624663),(264,1139547609687761010),(265,138554573168781),(266,76473265746556739791331473),(267,1139543212647899307),(269,626472919716927443170583044121),(270,1837523629186318408),(273,96768433111182),(277,614073270037951516269957349407),(279,837736058728144928),(280,41875712414894073561953036660923170847),(281,797233352923136033),(282,96722920717973624549802014),(283,810745250310135841),(284,777501304935043455967577399327),(286,37783175091530654948974624),(287,9150666026737302192160),(289,9150512902148398120992),(290,7890565455356656166736593024065546),(291,13208413748962376736809),(297,11289668611578937106450),(298,2312442299146564760276648040136722),(299,34456525915544701768908806),(300,10551893412126692425745),(301,309519769796236659144075239438),(303,96723400707168341942788128),(304,18611220412233540413656943559159439366),(305,12618090908207934595091),(306,270248416054075421),(307,1751918947952836614),(308,10551929453568162258958),(309,1139544860841803964),(311,136905640968306),(313,1769933346462318598),(314,4237642504136567911247601883830629527078772770),(315,8295815047059457006195102043095072),(316,1135026963468754974),(320,3506207),(321,63140865398124028221031242144504447048),(322,8634112156672665083962),(323,4665464295147507620796584285175839),(325,616528899539132577154924429334),(328,950361788171845811),(332,100066162573335),(337,29922832695026112912244742),(338,36272091640008665385730100),(339,4169414566804074143778),(341,5030631858817791425181941489729567),(342,299615645351215808447584280610),(345,15704342561),(349,74960263824619689279438880),(350,32040223946947669726396426),(351,4612199478816646881294),(353,309519165997517732022256468002),(355,76473745650166570784825544),(356,9187564043223428407410),(357,129208120189042),(358,940931153109499728501596971040),(361,9187577556224219463794),(367,1414163272303001611),(368,343040851497652246729789856361617949843462),(370,136905372631216),(371,792357796619918102712984354848),(372,299613227610234533879222730786),(373,15089702383366206349318),(374,139101644169373),(375,1540278906819895321),(376,10551947481160811274251),(377,3959816221),(383,11585073224685896048666),(384,20771621603098540048358049804645171234),(385,14020088509751536082989),(391,138550948626493),(392,2515266397298923014271456770277404),(393,103367400792108542871592982),(394,199018785882147),(395,1139514620849135674),(398,51509653890049997393332488773183012898),(399,9187500967539676381337),(400,23575307942155871548686342),(401,5801393134317350144945693674176543),(402,7600454922966447415318),(404,1824026575273435208),(405,1837537374155546696),(411,7707625169460437423101979533148232),(413,4868357695575536308212293714706464),(417,9297978734806208741408),(418,1058466322848276625),(419,12175256455500754657290),(425,113261912653878),(430,8080367507011749019670),(431,76171477306278366437564558),(432,2515296122368783587787465577086982),(433,12027664488512367419398),(434,12027736546106405347334),(435,6862598655425328185375),(437,2332729671694228797331117286088726),(439,517972787999858726),(440,145657469609199642671983077534381105168402),(441,76171514199764863649734771),(444,113652235457531251960594505),(445,1523798),(451,4026990623),(452,136122750940485778154724214206602305159174),(453,1612415116274950179),(454,9298276032309361516649),(455,8634067138824910782578),(459,86441553801713007995387935),(461,16106954831),(462,13355924648407215857675),(463,932345188021313590),(464,12175256455500821782538),(465,12175328513094859710474),(467,8670960626971927199878),(468,70730646661362233630933022),(469,136904768463029),(470,704545),(471,1837523629521952844),(473,199018786078797),(475,13429788193594314154028),(478,111829881547431942942285874),(479,4612095893826194112543),(481,435612939698086789559169020407340656230416),(482,337598992326523045658965520909663547424799),(483,37783396425409902474952721),(484,792375319070627035314632597536),(485,37783175028475312430604319),(486,1049465722005741770),(492,9298240006267967209642),(494,1116991675178483832),(497,1040455772562309254),(505,113261912399926),(507,9335174000970690699378),(509,1139477232084254752),(511,309515236398254119927551426594),(512,12470404365078758055954),(513,931043344219167655751412285492),(515,120410819158130),(517,117112149532786),(518,120410684416114),(519,981883686357368946),(520,6715326495140392427574),(522,12765561280206480253002),(526,416),(528,136905372663977),(529,8855274910680699306016),(530,1135044011470176468),(532,37782621630646255477915682),(533,1085464275340427320),(534,52174227224088951577941800193437548550),(535,990912325082046578),(536,129207382008015),(537,39881505337842624211369948195810705439),(539,3394610784961363705887),(540,39880612835046621321395870992745816074),(541,58830449360938),(542,1540279456911474758),(543,1121520566727778418),(544,1540279456911376406),(545,1540278906820018198),(548,1121523315305160857),(551,1540278906014588953),(553,9335169526508390031475),(556,124806650757288),(557,98967590600871),(558,307042983687456028022492430370),(560,109412029908202684592807978),(561,299615343193543387380904640543),(562,1139547609754959986),(563,5111617867775685849833351997415455),(564,2515266397298923009767857142906908),(566,247613398103517339262421909510),(567,9335173996571838972018),(568,138549069316129),(570,16175169681),(571,1558295504352788506),(572,5801393134317497750423480742182943),(573,916141522391061676920597569591),(578,931005871798895159290219675704),(582,247603725516224686323537100806),(584,1121528813870317743),(585,1040445326933483655),(589,1135009372893020214),(592,117270416733627991049125920),(595,18136064266755552825303066),(597,940931153109909574209629544480),(598,68727262109756),(599,136351186878518),(602,10552375309931271938074),(603,837699769408413722),(604,1062978719844090062),(605,102265185058849),(606,563012083009732650),(607,792357796619792001923417751584),(609,132506654728361),(610,4243016879569996300310),(614,34458297014635613919461382),(615,6715263409010675802135),(616,129208120270962),(617,15705358563),(618,15436898419),(619,15705333875),(627,13892722831),(629,1612345298024603689),(631,108202661326179745518772275),(632,129207314882767),(634,8486430102296889712670),(637,76171477058551791911370810),(638,9298240006262598221958),(639,11437499272096421175318),(642,16174932113),(646,1121523315372531878),(649,53171574250564517535711672885842100230),(651,1121530463137374361),(652,14020088512500852424763),(653,6862454538587984887839),(654,442401),(655,1121515068699639977),(656,1121523315976298665),(657,247613398103517349159771635746),(658,10200817688),(665,68723436568618),(666,846853145309220564801958363154),(678,563013732679901244),(679,1058466322848276639),(681,4612095889428147601434),(682,13429788191944845393964),(683,1450151),(688,9335151511563211866284),(697,2312474499490454489182211777249312),(703,123323051736643528397873174),(704,8080070268882895724566),(705,12214255646),(706,12415533088),(714,247614909666638241569009909766),(715,98967590625448),(716,1139547610090717298),(717,123615579906890551015989263),(718,128650981490777),(719,124258908258418),(722,1445724207648178236),(728,13724918087124272185396),(729,517972787932512298),(730,517972787932028935),(731,139104933027954),(732,136905641074802),(733,136905640812658),(734,139104664330354),(735,139104664068210),(736,2312442301262406305528384630046738),(740,8043618185727237677083),(741,1139547610493157490),(742,131951865495580),(743,1121530463808970936),(744,86442144147048117584379915),(746,9335174024612539990130),(747,4665493985154719288114523450630166),(748,9298240006267967348906),(749,562982392705581081),(753,33801217365467661710479232388333880489371964375074),(754,307045703955184262902748733472),(755,68726725247035),(756,1824012830304231496),(762,1044962121035858055),(763,1139547610761879752),(765,117571983826490480880926726),(769,156547502900490542402913964823707813822470),(770,777461105199692869254003482673),(772,1010267275345448851108805279782),(775,11437373169657520111647),(776,32989308665882),(777,6369444173131509922946491580030998),(778,1441184869798633497),(779,9187518993482722295838),(780,1121528813869981785),(781,14315123789751604543522),(782,2312442300355490579888528234397714),(783,93695994163116321102151711),(784,74962256073004388922425374),(785,15089887040847405711394),(786,131955221250102),(787,18438295717155610491609113),(788,3514655),(789,3547451),(792,34155032249321056817463302),(794,1116992773615460380),(795,38219483505852614703060040131673325599),(797,3318043),(798,139102986346675),(799,1135043460169924701),(800,131953610326070),(801,1625818158386462726),(802,2535598340524442599377111708090400),(804,1441218403963764753),(805,8670902071378999722038),(806,14499591230488700059682),(807,623987672086680748717123051550),(808,14794739135668052885538),(809,623987672086734795211186372638),(810,1441182120080048145),(811,1139547609419415666),(815,76170370127768642862186526),(816,30225285546889652440727562),(817,1085494517279613073),(819,277328793864097631546246447120),(820,792729752825061391),(821,3186995),(824,3350835),(825,1139531114395967602),(827,3449143),(829,3547447),(830,1819518574713471015),(831,3416379),(835,136901546647641),(836,94906506713487256041439262),(841,3547457),(842,4868357717036552249655011769237536),(843,1441220608355901472),(844,3219787),(846,76171477040524195503800350),(847,206724829847640),(848,282267860447734166629275320337),(849,3285329),(851,14020966716625668972576),(854,3285353),(856,435612939698094220827694842564069046878224),(858,435612939698086789559906908187437400604704),(862,1121528813869981841),(866,1121530463808970968),(867,66524144861216),(868,11437373169657520209951),(869,59485062437019639940397353020015870024),(870,3514711),(873,1121530461929537689),(874,1139547609218121885),(877,767579045237236939775961128998),(885,3514721),(886,1080944184179867760),(888,1116972981198831736),(889,1053922586415644778),(892,104576326557677776622018591),(893,3514715),(894,517946946456313882),(897,512550096525354522710328467478),(901,3416427),(902,65893320177534707198853134),(904,136350046027809),(907,396364600662482975),(912,3416435),(913,3449203),(920,15089999657227509891106),(923,420),(926,136905372786737),(927,262466865186225991416331493382),(930,1040455772629491847),(938,1121523315976560841),(939,132506654679089),(941,131953878761530),(943,138554572914812),(944,120960977551507),(947,711652309847171095),(950,16712081577),(959,1139547609419391129),(965,129207314800655),(969,1139531664151781490),(973,12618550336945597931607),(979,1585333595462623264),(983,1441184320109936669),(984,432),(989,563016481593196636),(993,7505070978810781734718419558088734),(995,9335038905074752634913),(998,1044962122311000233),(999,1058472370967797960),(1001,819735405792378934),(1003,837749804301860922),(1006,8892393559566355726368),(1012,12064621012759039246370),(1014,252569993078367505851036745734),(1015,819742001720664094),(1016,37783396492985339040170016),(1018,517973337956999210),(1020,1135006073687965820),(1022,960738189015586722443776229393),(1024,465522895143708307142464802077541291606022),(1026,9187564043225642893426),(1027,1058466873409659027),(1030,13651113095330338922551),(1031,1012672735531866478068896120864),(1032,33853797224860848480419874),(1033,12212194965348715659298),(1047,136351924822074),(1053,72543592885137676270034971),(1057,1441184320109928477),(1058,594245071879327059109264850984),(1059,1116992773749678110),(1061,846816880043695580120248672326),(1067,1116994974383554617),(1070,981884780364947479),(1071,563012082002780192),(1072,569507430025697917324937658382),(1075,1117024661197946937),(1076,1121498023584948377),(1082,123616834470147793982201890),(1088,450647957179610338971116322833),(1093,11806479223651947700256),(1097,792356586586802898517040226336),(1100,1080950781651591198),(1104,94909974516707936260407322),(1106,136355549659256),(1107,196819561537571),(1109,7708236714560222679029069828816948),(1110,136904768684089),(1111,12618036865563303231567),(1112,86447346669393529881427990),(1113,113813010899089),(1118,4026925088),(1119,544999334170386520),(1120,8486484160886587252763),(1121,413),(1123,66528238829624),(1125,1121520566325100658),(1127,131951999713310),(1130,1121528813870317752),(1131,127008761307271),(1132,66527433523256),(1133,1058466873409683663),(1134,9187564043223227007144),(1135,9187500967539139477657),(1136,3547423),(1137,8486322015906839584791),(1138,428),(1139,10551947485560669921311),(1141,13892116495),(1142,2454448890835900699883448677187600),(1144,792729752825872427),(1145,68725584363552),(1146,6107537434),(1148,1396182408629731366),(1149,921139219441970303187357958226),(1150,1441220604195176496),(1154,9335174016363585175666),(1157,139104396075240),(1160,6368939089060312379133258705018920),(1162,9335174026808475754610),(1165,30790016974870),(1166,2176968032515577339926),(1168,76171514199764863985188979),(1169,132506654679185),(1170,1134987379708313724),(1171,8855419042361449373723),(1173,132504641413265),(1178,2810167),(1182,100059249369111),(1184,1121515066619011186),(1188,1693419987324821559),(1189,136351656386614),(1192,1612398074918617126),(1193,1139547610090455154),(1196,1139547610493419634),(1197,517946396431958042),(1198,1085494517078286505),(1199,11437499272096421175334),(1201,68722698223645),(1203,1121528813870399654),(1204,128108541304966),(1205,8633787858466026315806),(1207,16174620839),(1208,17594266599438),(1210,121510733349021),(1211,1441220604195176480),(1213,16174678121),(1214,120410080493651),(1215,1117005969499996217),(1218,4026990624),(1219,9150404814659709632569),(1220,131955221282874),(1223,284752808613717738307371589657),(1224,1139547611097555022),(1225,20771621605576233810990787261303758882),(1227,9298275992726473170974),(1228,111829881506892948957519927),(1229,1117021357562339383),(1231,708177872841491411418101317646),(1233,7600896314770914394139),(1235,129207314800782),(1236,1558357077675171922),(1237,8634112154473641828406),(1238,1139543212648317098),(1241,1139544862318485724),(1245,10604445729),(1246,131955221053470),(1247,11585073225236054728730),(1248,136905372803284),(1249,127007486189710),(1250,9298140900131283918875),(1251,13355960682153647882282),(1252,8043618171435868438560),(1257,1121528812594897041),(1260,174),(1261,1058466323049865370),(1262,187),(1263,14020088508102268911676),(1264,127007821783182),(1265,3449191),(1266,14832836808),(1269,129207784562827),(1270,138548129792113),(1271,136903694032953),(1272,119857371365409),(1273,9187577558973267247304),(1274,4612231017211802509372),(1275,563012079787958289),(1276,139104060407869),(1278,990912329109028979),(1279,63779392733266),(1280,837768498281513018),(1281,810742502202261534),(1282,563013732679901276),(1284,1017933926604423282),(1285,129207314800838),(1286,136905573990569),(1292,563016481593032760),(1293,4612231004563861405727),(1295,128653464518689),(1296,68725584314442),(1298,1053963273782313166),(1299,130300517253179),(1301,7600878292668978028559),(1302,37782916774058281973399612),(1304,13356005721448725102666),(1305,136905372786864),(1306,183),(1307,1058473471284396146),(1311,10604478497),(1315,13208413754460270772294),(1316,113260301500449),(1317,1139531116342124698),(1318,126454441230369),(1319,73752592536779443454320793),(1320,960749673774033640112840310822),(1321,1139539913509036205),(1322,1121523315976634537),(1326,409860003831472150),(1328,68725382578205),(1330,131956026753114),(1334,1139547610761625714),(1336,32989040082969),(1337,68726724976673),(1338,96723363565939879458504734),(1339,9335169515515353694236),(1340,16644497528),(1341,277331515939561726011110653986),(1344,138554572243023),(1346,6174736416),(1348,32438948806682),(1350,9335174029561348980936),(1351,68723436552224),(1354,7302553858654636807934968194465862),(1356,1085496717980590253),(1358,1121528814205984944),(1359,11437526317883373985814),(1363,13892698187),(1365,1072108970797892674968132771862),(1367,17594266632214),(1368,75264524642054433703157792),(1370,16174686381),(1372,886437612163849164542370693178),(1373,1450155),(1374,9335174029561080512725),(1377,1135044011470176487),(1378,127007486197961),(1382,76171514199764863985320051),(1383,8634067138824843673715),(1384,777500097263769101223275757627),(1385,287),(1389,517964540790104090),(1390,1450127),(1392,15827824379233628250182),(1394,9298240006267967594703),(1395,9335137963375833579550),(1396,16174686377),(1397,16174686353),(1399,9335174029561348972744),(1401,1139544862251368668),(1403,1139543211641249949),(1406,108203325485551235583762470),(1408,136903694680181),(1409,3758489632),(1415,1441220604195110944),(1417,139103053611165),(1422,931039717331005828323848421448),(1428,626472924366164554466763333774),(1458,1139539913106366621),(1464,1135039612953878729),(1474,16711884953),(1483,75263602025646816876478609),(1484,139104396075113),(1485,9335137998015014060238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71415881dd0321 0x93407389770a66 0x1fcc41e88291146 0xb9c25f85671106) (w 0x28d400f88c30d16 0x1fdc44286b08233 0x1f4447641919056 0x25dc34b8303103e)) (q (w 0xf840c885a31116 0x19dc46187410d16 0x261a0cdc3430e6e 0xbd44c288bd0eae) (w 0xd3421382ed0c16 0x97657b8a25159e 0xb9c08c819b03ed 0x1a2c054825d097e))) (q (q (w 0x442b38a351186 0xc72054c18b003e 0x257c17c82f7037e 0x219c07b86c70196) (w 0x1a2c3f5887f104a 0x46639b86771186 0x11a0c5c4e107be 0x20641c3833d049a)) (q (w 0x62c42787d912fe 0x1cdc33b88c30d16 0x32a08cc4e10232 0x4644c44047808e) (w 0x5b40548a35114a 0x87422a80f08153 0xb72078c3d707b6 0xe2417c811983ba)))) (q (q (q (w 0x1b240848019056a 0xdec30f812f04d2 0x93431486770c56 0x20a447287370f62) (w 0x1fcc41e8895146a 0x20420c5c01f1106 0x231c46c81f90b4e 0x205442b86c70196)) (q (w 0x66e27087d5105e 0x1c0417683751639 0x19343ca89870b42 0xbe417d84530c16) (w 0x1f4434f856705ea 0x65a0fbc2c1058a 0x261c1a7815f0e8a 0x15ec2be855f0a22))) (q (q (w 0x130c0fb88bd044a 0x1ccc03f84d709c2 0x276410180071186 0x230c37287a70912) (w 0x1cdc1bd844d014a 0x168c08b811c82bf 0x1134052815f1056 0x1cdc2b384e10f4e)) (q (w 0xdec46187330dca 0x1ec43498a350336 0x7c00885670316 0xfd421e41178152) (w 0x1a7c1e9817506a2 0x1e9c22683e507d2 0x1b3446187330dca 0xd94221411d91ca))))) (q (q (q (q (w 0xd7435483f10896 0x6407c82eb1496 0x36430f812f04d2 0x226c4148239028a) (w 0x239436686290fe6 0x1ec431587370cee 0x2c3c179811c82bf 0x11ac4f08413054e)) (q (w 0x1ccc226869f0d16 0xb043b184e71186 0x1f4441281e907da 0x57c39b844d014a) (w 0x45c1bd8a35047e 0xf0400f801109c2 0x210a052c16d0152 0x1a2c07e82fb094e))) (q (q (w 0x8ac1bd40a99186 0x28d441e81430e22 0xdb44ae411790b2 0xcb421783dd0de2) (w 0x1fc00984a50f26 0x17fc1dd82a4823b 0x230c3a082fd0bce 0xa94181862282bf)) (q (w 0x111c0af84990afe 0xad4158835d0896 0x24743a086cd01f2 0x36446188e5155e) (w 0x1ea408e88a302bf 0x220c0a1837b0152 0x7c44a883d0fe6 0x20a208ec0111052)))) (q (q (q (w 0xd9429a418b8152 0xd7435486c30896 0x5407c810505d6 0xdec37880d9025e) (w 0x129431486cd085e 0x62c3d4814511ca 0xf0403f811d1136 0x20f451a8829022e)) (q (w 0x13840a187f30e22 0x44052801f08d6 0x215c4178462822f 0x45c27087d5105a) (w 0x54208ec567146a 0x198c1a7418b81aa 0xe3c10182b906a6 0xdec2268a850912))) (q (q (w 0x29408b801f146a 0xbac1b841978022 0x1a5c19587d1058a 0x34406b82fd12ee) (w 0x23423383db01b2 0x1ccc25f82e70d3e 0x138411888c30d16 0x45c1bd844d146a)) (q (w 0x159c08e8197003e 0x23651a8143065a 0x3bc312411d9312 0x28d408b811d06f6) (w 0x2aba046c16d011a 0x215c1fd411d8b02 0x28d408b8197905e 0x157c2df89868337)))))) (q (q (q (q (q (w 0x1ff20fbc60d0c16 0x7dc17a8371017a 0x122416282c10986 0x35c3e888230ec6) (w 0x1e9c1fd869f01a2 0xdec226811d01de 0x230c34586e50e66 0x7c196819b0062)) (q (w 0x28d404681170286 0x1d8a077c011014a 0xd0c1e389d90062 0x36440a87d11056) (w 0xdec226811d0d3e 0x4407788c30e66 0xc651a808d022e 0xbd430585bd069d))) (q (q (w 0x66e2038ad081df 0x1e5420982a705e5 0x1f4c03d842f13c2 0x12243b1807713b2) (w 0x7a454283ed0582 0x205440f87d1104a 0xdec226803100fe 0x44052808d146a)) (q (w 0x113408e4031822e 0x45c1bd803101b2 0x2aba008c16d0022 0x2782018c9710b36) (w 0xae40a2407780f6 0x27c190408d90ce 0x2bc4b840a5807a 0x20c40f5882c815f)))) (q (q (q (w 0x7a651a8814822f 0x207440c85c901bd 0x1bec38581e9146a 0x13545cd88e5083a) (w 0x7ae2b385f30022 0x4426a832703d9 0x87617d82648407 0xbd452580f9034d)) (q (w 0x19c4d9860d084e 0x80c10e8795094a 0x7b44d681db0372 0x7ac00884d50ab2) (w 0x7cc12c88ec80cf 0x3f442182ff043a 0x230c345879505e6 0x1ec431588e50c52))) (q (q (w 0x1f44414881f1032 0xb1416d83708373 0xbd42a083870fea 0x9242d0860b0c0e) (w 0xfc42c8858b04a2 0x26ac0dc84a5144a 0x207c41487d11046 0x1c8c0f48a351042)) (q (w 0x440f580670e6e 0x8ec12140678ace 0x19c1498209044a 0x6e600884d503da) (w 0x60c3ce879f0249 0x26fc4ad80a90206 0xa4c07a81170472 0x1ec431588e50df6))))) (q (q (q (q (w 0x246c0f9846881eb 0x1b1c0658461048e 0x215c41a828503c2 0x1f54416883d106e) (w 0x1a2c14988311066 0x1c2c39b89e31186 0x3d40968011083a 0x1bec08680de81eb)) (q (w 0x1ad443b40df91ca 0xa4c06f87e110da 0x1cdc33b88c30d16 0xf1442640df849a) (w 0xa4c07a80df0207 0x64a06fc41d0e16 0x163207ac3070bd2 0x3d418885a704e2))) (q (q (w 0xfec12381f908aa 0xa1436380cb07b6 0x20b441e8857106a 0xa4c2f988330faa) (w 0x1c8c4f188c30d16 0x33c24640f58e6e 0xbe40d181a5073a 0x23e4264891d05ee)) (q (w 0x1e443cf86350196 0xa4c11c87a10f46 0x1cdc33b88c30d16 0x2a412687b10c56) (w 0x266c264888c822f 0x182c17a89850196 0xfc42c8858f0b42 0x1c8c461868b144a)))) (q (q (q (w 0x45c3cc41258e6e 0x9340548125094a 0x107438580df01ea 0x17cc00880670372) (w 0x85c4d640678ace 0x3d600884d503da 0x45e41e8a35032d 0x10ec294809d06c1)) (q (w 0x2a9c52e81ef002e 0x107447a80610e16 0x4340f784c9024b 0x4443b888d112a) (w 0x49438641978ace 0x20742e488231356 0x17cc0088143146a 0x45c07a80670ace))) (q (q (w 0x6e647889d8824b 0x7bc0f0c95b00c2 0xae428d41e9821a 0x3d403385f3032e) (w 0x120a092c117024a 0x65e07c80fd14ee 0x1abc1a883471529 0x99c0ad83d50dfe)) (q (w 0x35c06880610082 0xdec0cb8aaf029e 0x11ac1e085670722 0x239431487f31106) (w 0x26120adc73713c6 0x8e42f184a513f2 0x29e40ee85411052 0x1c2c0ad843b0a52))))))) (q (q (q (q (q (q (w 0x10744f187230c56 0x225426487370f62 0x4444187f3111a 0x208a0adc5670be6) (w 0x16cc1b241eb946a 0x127c0ee843d0692 0x1b7430d86a907e2 0x3f405e82eb0902)) (q (w 0x7b6244846b01f2 0x117430d85fb0a59 0x3440f6837105f2 0x47416082c501ae) (w 0x1e9c1dc869f07f6 0x17cc18a837b089a 0x1ccc37283c10ace 0x7ac47286cd1186))) (q (q (w 0x1d8451a87d283d7 0xdec3d384890056 0x1b9403f81eb0722 0xae40cc402b9186) (w 0x19dc385802b049a 0x4940ad8737083a 0xae03380f5022e 0x121422a85a7054d)) (q (w 0x205442b82bb0d8e 0x230c3998a3500cf 0x20cc3ea883d1072 0x20a207ac02b0022) (w 0x50c41d4125946a 0x2764193862482b7 0x48442c41eb8056 0x19a44ad412190ee)))) (q (q (q (w 0x8940d0815b029e 0x276409086c711f2 0xac0f58293049a 0x1cdc33b88e50c52) (w 0x56e06886028243 0x33c01f82f903c5 0x28d4414895b0dfa 0x22c408681ef002e)) (q (w 0x18a40a187f310ee 0xde436541eb91ca 0x2a2424585890b0e 0x10401f81cf08ee) (w 0x239437d88c30e66 0xe8a0e7c73713c6 0x1b404e862f0d32 0x5c0ad81cf0642))) (q (q (w 0x7bc52e88f507da 0x20742e488250a06 0x44410881f0fa2 0x2f4436861a80db) (w 0x7840a7415b821a 0x60400e81bf02b6 0x247417b82f90342 0xae406588f9044a)) (q (w 0x28d4036824d0d8e 0x18a4461868b03d6 0xf0439b867711ca 0x3441da873e803b) (w 0x1b600b8adb0df2 0x149c015801d0241 0x1a40a7401d81ea 0x65c3c5814e81eb))))) (q (q (q (q (w 0x239431488a5074a 0xac4c44121907a 0xfb41a28764832f 0x135441c819700be) (w 0x65e008802b003a 0x68c12c81090871 0x24744af83c305f2 0x219c07b89d90196)) (q (w 0x21fc4448a35104a 0x230c34588550fd6 0x1cdc33b88e50c52 0xbdc3f641cf8022) (w 0x23e4114822d01aa 0x93436380c30196 0x214443d87e31042 0x1cdc33b88c30d16))) (q (q (w 0x32c156812883c3 0x213c40c897f0d8e 0x78428188a707be 0x4840e789d9064e) (w 0x230c345802b003a 0x440cb873713c6 0x1ec25285cc8243 0x76c10e89a70862)) (q (w 0x48402f83a50a7e 0xac00e84d5032e 0x37c412401d8022 0xf7c00e802b0be6) (w 0x1ee00e8a350206 0x1f5441e80671071 0x19e46187331066 0x77c19086550711)))) (q (q (q (w 0x354067895b03ba 0x22c4414810d03de 0x220c3f98877112a 0x18a4461868b0286) (w 0x23ac52340df91ca 0x50c41089ab0e1a 0x37c155873713c6 0x1ec1e08a3500ce)) (q (w 0x40e0158011003a 0x256c0a781df0641 0x354067859d02b6 0x8b409482f70302) (w 0x32c47c829d0452 0x40c12686c70572 0x19c06f82ab07da 0x1a2c03d83c1146a))) (q (q (w 0x19dc47286291186 0x44015801d0e6e 0xe7417c843880cf 0x132448e8985048e) (w 0x22244488867104a 0x1c2c39b89e310aa 0x1ee00889d9083a 0x229403d822f07e5)) (q (w 0xac00e8a351312 0x9ec3f4836280f7 0x121422b80210452 0x91c36380cb0362) (w 0x215c15d8ab915fa 0x20e441a8285102a 0x20cc3ea883d106e 0x278c46187330d16)))))) (q (q (q (q (q (w 0x3e425a40218e6e 0x12942c883f10902 0x20a411c84c9049a 0x2394314888d112a) (w 0x1ec431587370e46 0x1b1c15c804681bf 0x21ec3f18821049a 0x19dc461868b1112)) (q (w 0x66441240478e6e 0x1cdc33b886701ee 0xd4405889d881ef 0xfb43b189ab148e) (w 0x4439b89e3008e 0x8406f80f7045e 0x7403d83c1146a 0x7603380110056))) (q (q (w 0x205442b81ad101d 0x20b42d180f1146a 0x1f5441e883f106a 0x230c39986e51066) (w 0x17f2010c011003a 0x2f412c402b94f6 0x6940df86670c36 0x32c47c82f705f2)) (q (w 0x20ac44287f7049a 0xb1453d4067911e 0x25dc34b85fd0fa2 0x168c44583d705fa) (w 0x12fc09d834300ce 0x1a2c2b38021146a 0x239431488c30e82 0x149c00e87370cee)))) (q (q (q (w 0x18fc1e540218022 0x12ba033c8a310ee 0xbf4033805f047a 0x149c441883d1146) (w 0x115422b833680bf 0x230c3a0848f11e6 0x1eec283842880cf 0x150422b80cb0bba)) (q (w 0x14dc27d881510ae 0x19c41883a5146a 0x1f5441f88350b46 0x1a2c29384d51066) (w 0x8a033c8c30e66 0xbdc17c803f0792 0xd0c41580cb1142 0x1fdc4cf8a5d146a))) (q (q (w 0x50c43c89c5110a 0x239431488c30d16 0x1ec431587370cee 0x7f43f081bc8047) (w 0x17f425682c50932 0x2a3c4bb86971436 0x1a2c01185a305fa 0x186a03dc8c30e82)) (q (w 0xbdc06a80b1817a 0x184c4508649044e 0x1fdc41581910196 0x15040ed8519110a) (w 0x28d429b853f0686 0x17c033807b074a 0x1d04345852709aa 0x18ac39b86771186))))) (q (q (q (q (w 0x159c00e80110f62 0x9d42ee40218042 0x1ccc3a0845508ae 0x168c46188bf0e32) (w 0x20e441f88350a06 0x17e41987d5107a 0xf7c42d8ae50045 0x17c26a88a3113a)) (q (w 0x220c11e81248047 0x1f4422b827480cf 0x219c15c88bf103e 0x11c38c8741092a) (w 0xbf44618a1b130a 0x8c0338a350b46 0x149c00e801100be 0xf1c1f740218042))) (q (q (w 0x3c425087bb0a92 0x19c433586a30652 0xba2011c66d0cde 0x177418684550766) (w 0xa4c15c80cb09f6 0x1634051802304a6 0x1c8c385869706f2 0x1a4c375873313c6)) (q (w 0x230c39b841d0ace 0x1ec42d188e513fe 0x20fc41a828500be 0x20cc3ea883d106e) (w 0x7a436184008047 0x68406784190c46 0x16442c682f705f2 0x91c112891b0d92)))) (q (q (q (w 0x93415c80cb12be 0x1c8c51a882b0686 0x1cdc349867b13c6 0x1fdc44b87b10992) (w 0x8c44788a3110a 0x11e008801d0042 0x17e0ee854b0a55 0x42430d82450ccd)) (q (w 0xc9c41481d70562 0x1c2c0e2805f13b2 0x2a3c4c286290c56 0x239426487b1083a) (w 0x220c3f9888d112a 0x8c02382fd0ace 0x19e008801d0042 0x126416082c50055))) (q (q (w 0x2a3c50d89850e82 0xae3f382fd1186 0x207c3e883790a45 0xb1418189ab1042) (w 0x126424a82b90582 0xac399874113c6 0x230c39b8a1b130a 0x19c51a85a305fa)) (q (w 0x840118567008e 0x392015c011003a 0xe3451a882b0572 0x230c39988a3113a) (w 0x9dc1f4832a808f 0x225444d89df00cf 0x230c3a088830fe6 0x28e2b6889080f7)))))))) (q (q (q (q (q (q (q (w 0x222442284c906f1 0x12540fe80a313ea 0x1a5c50d85fd0932 0x25dc0e2807b0b46) (w 0x278c02382fd151e 0x1cdc34587330e82 0x44011802b1186 0x10ea00ec021003a)) (q (w 0x4c416a852b076e 0xbe431187150e5e 0x8639b872305ee 0x8e0ee81fd0a55) (w 0x840e381bf06dd 0xae26489851606 0x10ec00b804102c1 0xb5c16a8aaf029e))) (q (q (w 0x64c397813104a2 0x18a417b82f90c46 0x10639b872311ca 0x20aa023c063029d) (w 0x169419c407b946a 0x9241b840a38a82 0x37e55786110136 0x2712072c2250371)) (q (w 0x28d42e440f1822e 0x56c0d188f881ef 0x7e417b82d701aa 0x1b1c15c80cb123a) (w 0x230c345810d0fc2 0x21bc07b87370cee 0x44078810d10ee 0x3de08b883e81e3)))) (q (q (q (w 0x1841a883d310b1 0x364134815902ae 0x11ac4ec83271052 0x2394314888d0fe6) (w 0x1ea452583f106f6 0x40e07e80f91146 0x247416b814910c1 0x50c41082b90196)) (q (w 0xfba08bc8c30d16 0x10f417c83570ffa 0xfc435b861b115e 0xb1424087d1017a) (w 0xee406c80d70582 0xd741fd869f0912 0x45c1bd844d0f4e 0x1b9434580f9146a))) (q (q (w 0x239436688c30e66 0x36448e41178ace 0x45e00881168243 0x2b41ae80d900f5) (w 0x40c08b80f906f6 0x4400e80f101ee 0xc9c040886680f7 0x5d420f88c713b2)) (q (w 0x12041f8843d06ee 0xd7424483b901b2 0xdec22687a70d3e 0x1ccc37280fd08d6) (w 0x40c47286cd1186 0x7407880f901ee 0x100a03dc07b0022 0x20a2056c6230e5e))))) (q (q (q (q (w 0x3c603d8a35096e 0x200207bc38503a9 0x1a44a588f507b6 0x207c3e8881906b6) (w 0xdec42e812f11c6 0x53c00b86cd0286 0x28d455788e50c52 0x18c28940fd8022)) (q (w 0x156407b890a8207 0x14c1ba826081ef 0xf4c07b83b10f4e 0x34440f87d107a2) (w 0x3f41bd885d025e 0x18a40a78061002e 0x230c4728aaf0dca 0x14e0088567146a))) (q (q (w 0x4bc22680811049 0x3c4029801d06f6 0x28d4472862900f6 0x11e41bd40538022) (w 0x23943148a350103 0x83c40a405380a6 0x3de107882881e3 0x1a41ed841708d9)) (q (w 0x1e9c0a1897f03ce 0x3bc49581f681fb 0x269c411837105ea 0xee416082c501fa) (w 0x252c3d383fb0912 0x207c3e881030ec6 0x1b941bd812f01a2 0x53c00b80610d9a)))) (q (q (q (w 0x3c407b88e50c52 0x1ec55788c30d16 0x4400e8053146a 0x207c2f2882480a7) (w 0x14c1bd812f11c6 0x18a400e814301ee 0x4451a8aaf11ca 0x83c415405380f6)) (q (w 0x1ec51a8aaf00a6 0x20a4253898480a7 0x42c0d2825680f7 0x215c097860f0d92) (w 0x4441a8831102a 0x43444940d1803a 0x1a5c06840ef8b92 0xefc40e40d1907a))) (q (q (w 0xdec06880ef025e 0x1cdc34586290cee 0x14c51a88c311ca 0x137c26e85fc81a3) (w 0x27c54f85c081df 0x261448d8677061a 0x14c1bd80d90e6e 0x20f43ea8833003a)) (q (w 0x215c40a8011106a 0x28d440a84b7146a 0x269c1af808c813f 0x9a40ac806110b2) (w 0x1fcc446882901b2 0x2394314846b0be6 0x27c17e898506f6 0x3440088053146a)))))) (q (q (q (q (q (w 0xddc21e40f7803a 0x12040b783f10656 0x1e9c1ae84890292 0x3dc44587d11296) (w 0x1b9434580f90212 0x3bc47286cd0c52 0xbf41bd88c30e82 0x14c0688a35013e)) (q (w 0xb0404d825481a3 0x129c30881a7155e 0x1d0407780d100f6 0x2a3c4618985038a) (w 0x14c51a809f05fa 0x1e2c134401d803a 0x1ee247870280a7 0x11ac0ac8a350129))) (q (q (w 0x760b6801c8137 0x12204fc34513b1 0x3ac5c281b5051e 0xbd418785ef0b9e) (w 0x89458188bd055e 0x50c485820d1466 0x28ca024c01d0a1e 0x7402480d195d6)) (q (w 0x25bc10c82408093 0x259c075c20d1466 0x34400e804909ae 0x156c22d4049803a) (w 0x28dc16584b914aa 0x15e287805709a2 0x74c03889e503b1 0x25641068a3301d6)))) (q (q (q (w 0x2012038c50f0b96 0x15c56140f78842 0x15e024801d00e2 0x8ec46e82c90659) (w 0x50c1068a331246 0x12602b801d0092 0x53202bc5c3069d 0x249c42a87eb10fe)) (q (w 0x14431283df14ca 0x138453289d9064e 0x8b419e40fd8092 0x209417e86fc8207) (w 0x45e493889d1072 0x189453283671311 0x40a094ca35024b 0x1ac0c54103856a))) (q (q (w 0x12602481288277 0x2394366831306f5 0xdec06b80748253 0x1f5441a882d0252) (w 0x111425540759066 0x5360b580fe8253 0x21e203ac0751061 0x56e436881d047a)) (q (w 0x23d417085530101 0x29740f7810d002e 0x149c5cd807502b6 0x56e472862909aa) (w 0x3b60ad83df01d9 0xbdc17c803f0919 0x40c4df895b019e 0x213c42a87d91032))))) (q (q (q (q (w 0x7bc086801701da 0x18ac461868b14ba 0x2624532815b0f62 0x3b651a804902b6) (w 0x3640a985950649 0xf5c178813b06f6 0x239431486cd0df6 0x1f54418882d102a)) (q (w 0x15640d741539066 0xefc21b882b0912 0x21742eb415b91ce 0x2394314815b02d7) (w 0xd9c40c415b86f6 0x1240a9815b109a 0x494076801d146a 0x4340a040ed946a))) (q (q (w 0x1d447286fb0c52 0xdec1fe800c824b 0xe7401181010b22 0x21c4073824d0992) (w 0x1f84436884d103a 0x19dc03a812510de 0x107438587370e46 0x8e0768a350092)) (q (w 0xd6c06c83af0881 0xbc409d816506f6 0x18a4366809d07ae 0x205441b88e50732) (w 0x20cc3ea8835105a 0x18a40a6847880eb 0xefc21b88e50912 0x1d6269807506f6)))) (q (q (q (w 0x1d4426816b06f5 0x12400e80ed0046 0x122423f4023946a 0x35c175818c8093) (w 0x21fc44e807d07ae 0xa9a03ac3df0fd6 0x11204ec4950b56 0xbac43f8045875e)) (q (w 0x25c40a783df01ae 0x3b6472862907ae 0xf7c43f83d70089 0x3b4035806902ca) (w 0x2394366835b04c6 0xfc422388fa808b 0x2f452583250e52 0x50c07c89a30292))) (q (q (w 0x1cdc39187d9105a 0x1cf4547406b8be6 0xf84068876481db 0x28ca080c01d105a) (w 0x242c26b89670432 0x2a72092c50f065a 0xbf415785a10146 0x20ac46a86c5010a)) (q (w 0x1af43b84085800e 0xcb4076885b07c2 0x40400e8143024a 0x55c03480b28147) (w 0x364134813b0896 0x20b440a863706b6 0x50c41987d5106a 0x13a2034c8e50c52))))))) (q (q (q (q (q (q (w 0x26ac1ad802b13de 0x208440f80071046 0x1cdc4f1838b0ba6 0x1e426c81308167) (w 0xc408282b10e5e 0x93406c812f0d92 0x1c8c33b88e50c52 0x82405980798e6e)) (q (w 0x174c1c582870476 0x17cc39b89e30ace 0xb422286368167 0x2762076c14310a2) (w 0xdec03480ed0166 0x28d4051841d0e16 0x8f444b40b3803a 0x3bc03e40ed90fa))) (q (q (w 0x1d0406c807905fa 0x3d40b240799186 0xebc13180d705d6 0x18dc1ad83d700fa) (w 0xe2c03c8821103e 0x239436686290286 0x39203ec73713c6 0x2a3c29980610342)) (q (w 0x216c12682690c3e 0xdec034807d1032 0x1cdc31486770166 0x742e980a311ca) (w 0x28e4c4807d946a 0x5f2059c39b01cd 0x4140c081c10032 0xf44c4861f123a)))) (q (q (q (w 0x189406c8269025e 0x239439b86290cee 0x1f451a84e106f6 0x16342d08af281af) (w 0x20643e8804481cb 0x15442b840459042 0x139415183af0c26 0x214442788550992)) (q (w 0xac40b2807900d6 0x4140c081c10032 0x4bc30f891d007a 0x1a402280d904d2) (w 0x19dc315837b0866 0x1cdc3d887190c52 0x50c06b88c311ca 0x28d4011801d0ba6))) (q (q (w 0x1f4312404580fa 0x4142464069946a 0xb7c15a82b103e6 0xbf44bb85330dfa) (w 0x1fac43f889d0166 0x1ec431588c30d16 0x93447286290276 0x1f9c25e87f680d7)) (q (w 0x1aa059c183030e 0x11403480a307be 0xac4153406b80fa 0x217c5478977092a) (w 0x20b43ec885b10aa 0x230c345806b109e 0x1a6022807d00d2 0x262430f818100f1))))) (q (q (q (q (w 0x19a035c7370cee 0x19e42f8a8f0206 0x28e01e81050c61 0x20642678a2b12e1) (w 0x36430c811c81af 0x50c19686bd01ae 0xdec00e8023146a 0x1e54157884281af)) (q (w 0x2622073c4a508ca 0x1b9406c8aaf00ea 0x21d42bf40759186 0x215448e8a8f10be) (w 0x213c41687d910b6 0x111436685d500ea 0x189406c811d11ca 0x28d4011837b01ae))) (q (q (w 0x74203ac01d00d2 0x39c2cc8953081a 0x4a406240d7902a 0x207c23580d71056) (w 0x1d04345837b102a 0x56404a84d31186 0x20643e8837b06b6 0x5f204ac46b1042)) (q (w 0x41415081c10302 0x72a062c24d09fe 0x16e436940d786a2 0x9c055859e81cf) (w 0x13c41b988da8157 0x3d61d28ac51242 0x1b22080c4a5147d 0xfc40244125855e)))) (q (q (q (w 0xb641c8859113be 0x26ac0cf8a3105b6 0x28a024c0f91042 0x78a051c10d02b2) (w 0x33c0c1803f03ea 0x5e00b86fd12b6 0xeb201fc1870999 0x21c4ed41298386)) (q (w 0x11e07d8046810f 0x17fa07dc3f91441 0x12741828a610d0e 0x16620a0c8c30e82) (w 0x20320a4c9530522 0x1ed43e0896b132e 0x54e0f289d8829b 0x27620adc21f13b1))) (q (q (w 0x22cc4ec41658442 0x5be54c89d882d7 0x27620bacaab13b1 0x198c4ec417d8a42) (w 0xce01989d8830f 0x27620c5ca5313b1 0x1744ec418d8f9a 0x64624889d880bb)) (q (w 0x27620cbc61713b1 0xc8c4ec41998466 0xd601a89d8833f 0x27620d3c54f13b1) (w 0x2144ec41ad8926 0x1de03b89d8810b 0x1efc3d681290f95 0x6be1fc828a8253)))))) (q (q (q (q (q (w 0x15e28a80570bd5 0x1342005c4590015 0x64a0d8c4c71332 0xf940e4822904f6) (w 0xcf408185dd0196 0x1ccc1d6845508ae 0x230c02d80990d16 0x1f1428187bf0f5a)) (q (w 0x1f243e08293108e 0x22c1044099803a 0x1f24461868b04be 0x2612045c099003a) (w 0x1ed43e582fd0252 0x130451385788133 0xeb411289490a02 0x230c4c2810f0e66))) (q (q (w 0x1f2c17e80990f8a 0x1f243e088470116 0x400e82930f6a 0x8a417b80ac8117) (w 0x1b1c4c28733045a 0x236204cc2b91186 0x53a056c44d1732 0x250448240cb802e)) (q (w 0x694052410f922a 0x5a409782690d92 0x23843da88351072 0x2960c087b10cf6) (w 0x1b5450188690a3d 0x2e1427380c10446 0x31c3b3889902f6 0x1ebc27f86c90f1e)))) (q (q (q (w 0x1b6c0d080a5049a 0x261458182f5044a 0x1ec433d88c30d16 0x6c31841298782) (w 0x20c408383f902ae 0x36401e8061134e 0x1ed441c812f04d2 0xf043d888e10faa)) (q (w 0x249a083c2930072 0x644d3832107da 0xf408280610302 0xf0409782690c3e) (w 0x212a0b4c2930072 0x15c427384e3134e 0xebc0988555119e 0x1944311872b0e2a))) (q (q (w 0x18141f288bd05f2 0x1eb43df87c10f8a 0xac4083824d02d2 0x62c01c8129056a) (w 0x174c293829309aa 0x1074390867f0be6 0x19ec47088c30e32 0x22c47286cd0f62)) (q (w 0x20e405285728253 0xa9a052c7d51066 0x1f14542817b888e 0xbdc09087ad0f7e) (w 0xbd401d8489014a 0x1c5a052c9851606 0x1dca06bc0d901ae 0x195c22280d7170a))))) (q (q (q (q (w 0xe405282af056e 0x22c14983c10252 0x6d602287b48253 0x6e609480451379) (w 0x129405283df0845 0x111432b80ff055e 0x26f401180d9064a 0xa4c09481b90072)) (q (w 0x2e5c50140a58116 0x6bc4f840c18182 0x9c26280f90f8e 0x5745c280c1018e) (w 0x26f40c5824d075a 0x26ec07184d502da 0x22c0528a3f0976 0x3065c2810e804f))) (q (q (w 0x2944dd8a3f004e 0x1632013c0010116 0x1492052c4df09b2 0x11145c282af0436) (w 0x31e1d689590b96 0x2c207fc0010f69 0x187c09780190302 0x41c03440b184d2)) (q (w 0x32a083c0010f6a 0xbdc06a861b017a 0xe1c581891d03f2 0x1c8c05287b111c2) (w 0x1a2065c24d0e6e 0x29411e87cb02d2 0x1cdc470867b0e46 0x93401385270f62)))) (q (q (q (w 0x14ea06ac001020e 0x179c0ed83910a82 0x43413c85331442 0xeb44f883f9023e) (w 0x4f2083c24d08e2 0x150410985e70912 0x76c07c85390bb2 0x11c417e85330dfa)) (q (w 0x135401384bb049a 0x2aba06ac00101aa 0x1f2c4cf89c5002e 0x238439180a5047a) (w 0x5e12687b10e6e 0xa4c087c0530071 0x105208fc8e50c52 0xf4414182c30722))) (q (q (w 0x123c1f483e50d4e 0x1d6c41884e711e6 0x1f5406a85d3023e 0x20fc47286fb1066) (w 0x1a2c0818741004e 0x262441c808b1186 0x43c3e541298f6a 0x43e3d888e10526)) (q (w 0x282a09ec78b12e1 0xa5c09e87c112a2 0x7141588911052a 0xbf4547897701de) (w 0x149c57284c7021e 0x18ac46187410d16 0x4f639b89e30f62 0xa4c01380810f95))))))))) (q (q (q (q (q (q (q (q (w 0x13b2040c7b111c2 0xc842b581af8036 0x249c46083ed1326 0x278c4b884a7007a) (w 0xbf40778a8f0e6e 0x1a2c4bb82b10e82 0x194c3e241b99186 0xa5414b824b0372)) (q (w 0x7141588911030a 0xbf4547897701de 0x149c1e0813d0102 0x4a406a80270ba6) (w 0x18ac46187410d16 0x2142040c08b0f62 0x30c190856b035e 0x1cdc4f189f71326))) (q (q (w 0xac43a080ef151e 0x25dc253810912e2 0x30e17e88c30d16 0x4ec018803f0c11) (w 0x424061888910aa 0x1cdc4f188e1094e 0x92c14b8295030a 0x1ec431582b11222)) (q (w 0x1a2c4bb8a8f038a 0xbf4461874101de 0xc6293875f137a 0xc2061c0231379) (w 0x22c01385d30102 0x264a018c12901aa 0x401840818ada 0x404f80e28063)))) (q (q (q (w 0x283402e8a02813f 0x5b425685a113e6 0x27c45c282fd1282 0x12ec23880e31376) (w 0x27c0458027147e 0x9e00080d50062 0x401382050061 0xc61e08990804f)) (q (w 0x111c510810b0579 0xdf401c83f9025e 0x20c4018883f11e6 0xa4c41987b5023e) (w 0x23841e080270a4e 0x43a02ec08b0f62 0x5c11e83c11322 0x29401380310a4e))) (q (q (w 0x22c39b8723049a 0x23ca018c00100ba 0x1d04345848f059a 0x47c3da405d9186) (w 0xc340fe88bc813f 0xdf41f38283037a 0x20c424788f30d4e 0x14143b28655013e)) (q (w 0x1a2c2b385d30a4e 0x20cc3ea88c30e82 0x9c0458991107e 0x27e01880010782) (w 0x1f2c087819f0071 0xf044c887b111c2 0x356149808b004e 0x17ac3b9844501ad))))) (q (q (q (q (w 0xb942dc80e70072 0x2a3c4bb8225055e 0x230c34580d50bb6 0xc4149808b004e) (w 0x28b2018c001013e 0x14fc29c83910a82 0x4ca06ac1db013f 0x35e4d387cf15ba)) (q (w 0x39c085c9c10bdd 0x4e4207410f970a 0x2e144a0810f05a2 0xafc030807a823f) (w 0x141400080e280f7 0x20fc07d88308253 0x9c094803081f7 0x1f603e87b48063))) (q (q (w 0x80417a85c50171 0x76c10482dd15d2 0x1fdc03c40b9935a 0xe411e885b0f96) (w 0x18ac39180a50172 0x149c14987b10e6e 0x1f412684d50ba6 0x1e601380310116)) (q (w 0x76c29c854114e5 0x2bac10484710a66 0x1e425d80e3049a 0x6ea03cc4d5004e) (w 0x93439b8723014a 0x1e600080788173 0x20b43da809b0071 0x26e00087d5106a)))) (q (q (q (w 0x1df4094c2af021d 0xc442d85db12ee 0x9c09a88c30d16 0x25dc3fc41338116) (w 0x5bc08782af05a2 0x56209cc135014e 0xe2c3e5888f01b2 0x13ba09ec73713c6)) (q (w 0x7fc48887c109ea 0x25dc07782b50562 0x131c09e82fd151e 0x149c01c838b0272) (w 0x18ac46187410d16 0x11ac39b89e30f62 0x4d4018809b0266 0x22c01380010526))) (q (q (w 0xbc3c6413980f2 0x189c30a402f951e 0x1a2c3e5878d056e 0xa5452841599186) (w 0x42408280bd007e 0xac4253813b1222 0x1dd43c18773056a 0x176c17e89770f0a)) (q (w 0x149c09c802f02b2 0x230c34585670ba6 0x278c3d8862b11c2 0xc404d81330e6e) (w 0x9c0008293026a 0x2da017c0790116 0x1ef201fc0130046 0x8c3da87cb00ba)))))) (q (q (q (q (q (w 0x4018802f007e 0x18e2017c08b004e 0x34c06d8113000a 0x18ac48d861105be) (w 0x5bc50140058f62 0x237a01fc001014e 0x14042bb810f0ab6 0xd401f84c709d2)) (q (w 0x278c575800102da 0x26ec524835b0e6e 0xbc1d68a4d01c6 0x22c01380790002) (w 0x113431040278062 0xe4000802f8f92 0xc61498027003e 0xbdc0df81810639))) (q (q (w 0x2614581895f05f2 0x1c8c05287b10cf6 0xb7a01ac24d0e6e 0x196c139864d05f2) (w 0x14242d386db0352 0x19fc33d80db01a6 0x1ec448d88d9118e 0x201a01fc24d083a)) (q (w 0x113401f40798246 0xc41d684e1007f 0x1f1414987c90fde 0x7c3df87ad0f6a) (w 0x1f72018c001004e 0x11343f887cb0ab2 0xa4c3e487ef0072 0x2b450c87ca8117)))) (q (q (q (w 0x1fbc04583ad089a 0x7c3da82930f92 0xc60008031004e 0x9c00f800100a9) (w 0x24d414f401f8062 0x11431480528063 0x2e143bf40458502 0xa4c022803880ab)) (q (w 0x26e01a87b48117 0x29e01384e10116 0x20cc41880dd02f5 0xe1c581804f0faa) (w 0x36401384e1006a 0x36406482930072 0x29c04d82930072 0x1dca027c02709c2))) (q (q (w 0x11404dca0300aa 0x9c0c5817d0072 0x20c2022c293003e 0xf0433d805102d2) (w 0xa0407e87b10c52 0x29e01384e10526 0x13c15b80450136 0x7c013817d0316)) (q (w 0x14542ae85f6808b 0x26e2708034809f 0x11242f7804f08b1 0xadc3b98055170a) (w 0x22c3da809b055e 0x13e022801f004e 0x15c2f7408b814e 0x1e6c2244057970a))))) (q (q (q (q (w 0x26a429e409b8356 0x15740a9831b0222 0x1dcc02a809b08b2 0x1b3437d868905de) (w 0xfe439387250c56 0x1ef412680390362 0x114027808b0f6a 0x5dc149801f004e)) (q (w 0x1160008027003e 0x26ec02a816d1405 0x7c000817d0316 0xc7a027c045004e) (w 0x154080805716ca 0x15740a982148117 0x1c94366809b08b2 0x8dc04589f10362))) (q (q (w 0x38c4dd8a3f00aa 0x9c00f80010976 0x1160278045075a 0x13e39b872308f5) (w 0x174c3da806b1059 0xad40aa4055803e 0x8f417c80350fee 0x15412680a505ba)) (q (w 0x174c01384e10a4e 0x1c8c3d8862b008a 0xa4c01c801f0e6e 0xf8a045c04515ca) (w 0x57407189bb0066 0x2aec2cb826d0116 0x76c000817d02b6 0x11400f8ae507b2)))) (q (q (q (w 0x3d40744033804e 0x9c022801f0066 0x164407c897c8067 0x1cdc391824d12b6) (w 0x26e03487b48117 0x14e3da84bb00a5 0x14f40ed808b034e 0x22e3d888e1074a)) (q (w 0x1f2a02ac4bb00a9 0x149c05c823d00d6 0x93405280450ba6 0x7c39b872300aa) (w 0x1e603c8a3e80d7 0x168422488df0bd5 0x9344dd858d170a 0x22c000805500d6))) (q (q (w 0xcc01c8565098e 0x1c8c1498027008a 0x26a02ac01f0e6e 0x2b3423e406b8976) (w 0x3ac286408b86e6 0x22c4fe89e5030e 0x7c02a812b0a62 0xce0198027008a)) (q (w 0x11400bc527002d 0x41a045c00100ab 0x44f840a78002 0x9c04580a70362) (w 0x22e39b8723008a 0x13c2d083cd0bd9 0x1dec2638b8510d2 0xe4417785370a7a))))))) (q (q (q (q (q (q (w 0x22c41880fb07f2 0x159401988e50d9a 0x7c0138039008a 0x425d404f8526) (w 0x11400b89888117 0x13c01980178002 0x2b6000806a814f 0xeb408381b113e1)) (q (w 0x1cdc39180010193 0x2b40228033004e 0x2a02027c04f014e 0x2e439180a5047a) (w 0x322053c24d0e6e 0x11401387370e46 0x5e00b80ad0002 0x642056c03300a9))) (q (q (w 0x20fc41888f3088a 0x7c0278033008a 0x2ac2019c0ad004e 0x401940ad891e) (w 0x406880e28067 0x9c02780330173 0x2b4c0294033803e 0x46c01b87aa809f)) (q (w 0x179c3e5808701b2 0xe4244804f049a 0x15040008195074e 0x1fc1d2853d035a) (w 0x54c02280270526 0x1443da40378066 0x138414988310002 0x13e01b83c1004e)))) (q (q (q (w 0x4027803700a9 0x262429380a6806f 0x7c1068045006e 0x65201bc033004e) (w 0x1fc0d6800100f2 0xdc0198027074a 0xac415a8146809f 0x14cc30880050086)) (q (w 0x11c43d687bf05fa 0x11ac1d685270002 0x2624126816d02e2 0xdc01981f1008a) (w 0x9c00f820d009e 0x22b401440438066 0x68404f84c709e6 0x139c17e8b850446))) (q (q (w 0x11c40cc827907f2 0x54c1d689f101c6 0x40b9852502da 0x11400f80270116) (w 0xa602180370066 0x8340148043002d 0x5e013801f0066 0xb4a014c40b1195)) (q (w 0xa41a7403384de 0x1d5446b89eb09fa 0x7c014c1fb09a2 0x1d401380170526) (w 0x9c00b8527004a 0x5b401240378002 0xdc01380170a4e 0xb2c07b40258002))))) (q (q (q (q (w 0x9c00f8017004a 0x740178038802f 0xd34163401f8526 0x1342b784e8804b) (w 0x1294542878f086a 0x1f144f180e50912 0x1cdc391896b0b22 0x5fc03386f2804f)) (q (w 0x230c34589250dda 0x5d41588660805f 0x10ec29481db0a8e 0x18401e83d10722) (w 0x40c06c8269025e 0xa1441b88390f6a 0x2384461868b1066 0x5c20e870b0f62))) (q (q (w 0x1ca01bc2930072 0x25a410340438106 0x1b2403082af07a6 0x116149803904d2) (w 0x10c02280270f81 0x19ec4708025069e 0xe400f80170f62 0x9601b824d0526)) (q (w 0x3141c881dd138d 0x42400c83d10712 0x9a4097861f00c2 0x1ec433d88e101b2) (w 0xa4c01c841d0e16 0x1cdc391824d014a 0x17c1f483fe804f 0xea43e5885f0b56)))) (q (q (q (w 0x9c022c7c112d6 0x2405980ed0206 0x1c2c461868b005e 0x934052807f083a) (w 0x4c2004c7370e46 0x1ca41c484c900be 0x2f408480c50562 0x364134812f0d92)) (q (w 0x1c2c3d8867b11c2 0x1c8c12680a5083a 0x40c022804d8e6e 0x1c2c461868b0166) (w 0x1c8c12680a5083a 0x132022c0ed0e6e 0x1f1419d85330792 0x1143f58889113a))) (q (q (w 0x19ec461868b01da 0x22022c24d0f62 0xdc0128045002a 0x174c00b82930072) (w 0x1a44de4009803e 0xcbc37e40098012 0x224419d89270056 0x107438587eb1112)) (q (w 0x1cdc391824d014a 0x1344384025802e 0x187c1cb80190302 0x94081803904d2) (w 0x2384461868b0526 0x174c00b87b10cf6 0x1f0c01c40258be6 0x2400f8293004a)))))) (q (q (q (q (q (w 0x1cdc3918037049a 0x40c0134025802e 0xa4c07681170166 0x2400b88c30d16) (w 0x1f12013c025006e 0xdc01280270cbe 0x2600480c30012 0x60400681090989)) (q (w 0x1ec433d80d90c3e 0x12012c24d075a 0x1eb417e8301066a 0x17c2d580250f8a) (w 0x266420e870b0b46 0x16441fe80a50b1a 0x93439b87230992 0x4040724027875a))) (q (q (w 0x26644f8802708e2 0x28fc264824d025a 0xeb450f8a4d0116 0x5c39b87230012) (w 0x2c401c40098002 0x1f2c17e8234804f 0x74000814c806f 0x312022c7370e46)) (q (w 0x9a409781090032 0x3fa026c61f01b2 0x20c2027c0090022 0xf043aa836b15de) (w 0x135c3da809b01b2 0x1f5400484e1002e 0x13c00082930072 0x440008846809f)))) (q (q (q (w 0x14e27080350526 0xe402680570ee5 0x1ec433d88e10526 0x138401a82b7055e) (w 0x4004804f00a6 0x1eb401f87c4809f 0xa4c0088711108e 0x2941d6800909c2)) (q (w 0x1c8c027808b049a 0x2c4c54640118e6e 0x135c51f80110eaa 0x4600b804f0012) (w 0x40088205009d 0x2814214854c8023 0x6c15081570b0e 0x1f5c04b83210032))) (q (q (w 0xf4418844b00fe 0x9a4097836b015e 0xf0446b803901b2 0x135c149806b07da) (w 0x1ec433d88e109c2 0x20fc41b88330faa 0x1a2c41c81030022 0x243da80171186)) (q (w 0x26f403a80088033 0x27842d086d28037 0xbf42a184e70bfa 0x1f2c01b87730f8a) (w 0xa4c00d8039009a 0x238446187410d16 0x5c07687b10cf6 0xd415b82af0022))))) (q (q (q (q (w 0x2400c805309c2 0x27d40a240098002 0xbf400b82b30126 0x4400484710116) (w 0x14235864e8033 0x16ac18083350d92 0x1ec433d83ad0a9a 0x4b439b8723014a)) (q (w 0x14cc0c182fd147e 0x174c049824d08e2 0x4400b82b30032 0x2600080090116) (w 0x672008c01d01fd 0xa4c4a9814904fe 0x1dea00cc009002e 0x261453882af00ae))) (q (q (w 0x119409280388037 0x198201bc2930076 0x9c42e0852b0006 0x158401b854103e2) (w 0x1f5400d82f514da 0x1ec433d88371066 0x1a2c081841d0e16 0x134c26385b71186)) (q (w 0x5c41c80110032 0x16c2001c0ff0012 0x6e5028a850836 0x1cbc00d83e90851) (w 0x174c0e683090e62 0x40c41987d50022 0x20fc00488c30d16 0x5c41b88390006)))) (q (q (q (w 0x145406340038116 0x140c04c40119626 0x1f043e487ad0f7e 0xc2f9801d0002) (w 0x43e2401b8012 0x6e00d801d006f 0x1f04388884700b5 0xa4c000803b875a)) (q (w 0x7401b801b003a 0xee01d87c48037 0x2bca00fc001003d 0xf627389c31626) (w 0x11344de88c70b42 0x28fc0718711108e 0x6c00083ad0526 0x6e00e8017003e))) (q (q (w 0xfe14981210071 0x24f4057404f8006 0xabc32b8053888a 0x1d40048293009e) (w 0x6c00b801909a6 0x1dcc0738076809f 0x1e3c3d780b5055e 0x230c34585b7007a)) (q (w 0x446781970002 0x642698003009e 0x13e00d8009002e 0x13cc18d83190015) (w 0x842005c5cb07ee 0x2c167846f0022 0x38c4dd803d0a2e 0x16dc000804f147e)))))))) (q (q (w 0x6c00c84d30012 0x43e5400b802e 0xa4c000803a8023 0x1da00cc01d003e) (w 0x38c17e81670336 0x1ec431584710c9e 0x1a7c2ef85a10002 0x1ccc15983ad089a)) (w 0x2cc149808d1186 0x7400f8019028a 0x5c00480030016 0xcc01f024e))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,159),(1,131953878057015),(2,14955579670786459701862723332285382684),(3,119309226369078),(4,131953878523959),(5,139104328564791),(6,421969577030705656456758333513648002187274),(7,9335174030109896728654),(8,16912449566),(9,16980517037),(11,15772106807),(12,1117024662876274743),(14,16644522015),(16,4036603680928788265304912132200573380002644002),(17,981897980946939935),(18,2373326680968297895664625150844946),(19,3457004819042273769357336025763192772302733343),(20,75264487766638966628335730),(21,4036603680928788265304912242890043921801691168),(22,1139547611097399374),(23,41875550224929795667250474030251565088),(24,1544765462204956694),(25,9187537018878025973874),(26,4243210536554540228640),(27,16107044894),(28,1491030),(31,265743168031686687),(32,1382809556954843590091062144868479267229663263),(33,13893181575),(34,76171477274750967069171767),(35,10551681742394315907083),(36,284383559821217172344920345452291851139774541633863707),(37,517972787932479526),(38,6288255113594869910498122584555551),(40,4422025862301046316902538906173471),(41,8006819273172060471327),(44,8892371094353166794928),(46,1121465032799379488),(47,13356005718149585920045),(52,927843785537486879),(54,3858185466848698294028083097479201133080797199),(55,284754017687187867269845041178),(56,9335174030110902845554),(58,1040444776102756383),(59,127007821783185),(61,512544959402277899779556237334),(62,72845381528096175938813984),(63,14698537099),(64,2535598340524442567829373858488354),(66,5111783787106088913473426736726048),(69,12482723873),(71,891425031574052344718489354278),(72,1067448230181216398),(74,41376886865294350178043729655256842271),(77,7600896314768162766880),(78,309520375144828895321053863970),(81,1271296301061668944706532631699759013868724230),(82,203417369485362),(84,265742616732360733),(85,8338860649461973041266),(86,75264524642054433636048928),(89,138554169499683),(91,9335174030106943537182),(92,136905372786721),(95,15089945614031377539106),(96,9335174026807401980018),(99,9335174025155248054305),(101,2332739565541992721744220328820767),(104,136905372786833),(106,581900127385037355377347756075),(107,9187564045425606090959),(111,19109822904841900322993826641530314778),(112,463918595677175822),(113,10604380193),(118,76170960229920369300398112),(119,208915598712892),(120,837769590141607959),(121,75263048690874751508447377),(127,12482723870),(133,1121528812863652024),(135,1121528810715684978),(138,3189129079498501617188107814150684140422447110),(140,11585037196439035723821),(142,8080070268882895757334),(143,9187564045424800243826),(144,3209999211993493667871),(147,16107044897),(148,1121528808634990649),(151,10551929453568162258970),(152,921139219441970303187357696050),(155,563012083009683516),(158,41875347212660223201518671245464756256),(159,14351814606019314769930),(160,9187307279762229297181),(163,32040223802813787805122570),(164,76473745587089785239273586),(165,108211921663782136115421222),(167,1288047087694594062),(168,1288047087694561294),(172,76168156491464247265910816),(175,2442101760363296099647841984705103359971164191),(176,1823976541990764550),(177,8043618185734082969631),(178,1400975),(181,13893189777),(188,1139547609687883957),(190,136904701657257),(196,91819019944070),(198,127558852821161),(199,124804368777350),(201,14905419600110310195234),(217,15503515783),(218,76472158986940063462932512),(219,579393721486876025016562384936),(259,1139547610493280440),(261,1747451636638908488),(263,102258272624663),(290,7890565455356656166736593024065546),(301,309519769796236659144075239438),(308,10551929453568162258958),(309,1139544860841803964),(320,3506207),(322,8634112156672665083962),(332,100066162573335),(345,15704342561),(367,1414163272303001611),(395,1139514620849135674),(402,7600454922966447415318),(445,1523798),(453,1612415116274950179),(462,13355924648407215857675),(463,932345188021313590),(464,12175256455500821782538),(469,136904768463029),(470,704545),(473,199018786078797),(478,111829881547431942942285874),(509,1139477232084254752),(515,120410819158130),(520,6715326495140392427574),(526,416),(530,1135044011470176468),(533,1085464275340427320),(534,52174227224088951577941800193437548550),(535,990912325082046578),(539,3394610784961363705887),(543,1121520566727778418),(551,1540278906014588953),(562,1139547609754959986),(568,138549069316129),(570,16175169681),(572,5801393134317497750423480742182943),(589,1135009372893020214),(595,18136064266755552825303066),(616,129208120270962),(617,15705358563),(618,15436898419),(619,15705333875),(627,13892722831),(629,1612345298024603689),(642,16174932113),(654,442401),(665,68723436568618),(678,563013732679901244),(683,1450151),(705,12214255646),(706,12415533088),(730,517972787932028935),(731,139104933027954),(732,136905641074802),(733,136905640812658),(740,8043618185727237677083),(741,1139547610493157490),(743,1121530463808970936),(744,86442144147048117584379915),(749,562982392705581081),(753,33801217365467661710479232388333880489371964375074),(762,1044962121035858055),(770,777461105199692869254003482673),(781,14315123789751604543522),(782,2312442300355490579888528234397714),(788,3514655),(789,3547451),(797,3318043),(798,139102986346675),(800,131953610326070),(801,1625818158386462726),(802,2535598340524442599377111708090400),(805,8670902071378999722038),(808,14794739135668052885538),(810,1441182120080048145),(819,277328793864097631546246447120),(825,1139531114395967602),(829,3547447),(830,1819518574713471015),(842,4868357717036552249655011769237536),(846,76171477040524195503800350),(848,282267860447734166629275320337),(854,3285353),(866,1121530463808970968),(868,11437373169657520209951),(893,3514715),(894,517946946456313882),(901,3416427),(904,136350046027809),(913,3449203),(920,15089999657227509891106),(923,420),(926,136905372786737),(938,1121523315976560841),(950,16712081577),(984,432),(1018,517973337956999210),(1020,1135006073687965820),(1033,12212194965348715659298),(1059,1116992773749678110),(1071,563012082002780192),(1088,450647957179610338971116322833),(1109,7708236714560222679029069828816948),(1118,4026925088),(1121,413),(1123,66528238829624),(1130,1121528813870317752),(1134,9187564043223227007144),(1136,3547423),(1150,1441220604195176496),(1165,30790016974870),(1171,8855419042361449373723),(1188,1693419987324821559),(1193,1139547610090455154),(1199,11437499272096421175334),(1201,68722698223645),(1203,1121528813870399654),(1204,128108541304966),(1205,8633787858466026315806),(1210,121510733349021),(1211,1441220604195176480),(1213,16174678121),(1218,4026990624),(1223,284752808613717738307371589657),(1224,1139547611097555022),(1225,20771621605576233810990787261303758882),(1235,129207314800782),(1237,8634112154473641828406),(1246,131955221053470),(1252,8043618171435868438560),(1257,1121528812594897041),(1262,187),(1265,3449191),(1270,138548129792113),(1272,119857371365409),(1280,837768498281513018),(1284,1017933926604423282),(1305,136905372786864),(1306,183),(1311,10604478497),(1316,113260301500449),(1318,126454441230369),(1319,73752592536779443454320793),(1337,68726724976673),(1338,96723363565939879458504734),(1346,6174736416),(1351,68723436552224),(1367,17594266632214),(1368,75264524642054433703157792),(1370,16174686381),(1374,9335174029561080512725),(1392,15827824379233628250182),(1395,9335137963375833579550),(1396,16174686377),(1397,16174686353),(1399,9335174029561348972744),(1401,1139544862251368668),(1408,136903694680181),(1409,3758489632),(1415,1441220604195110944),(1428,626472924366164554466763333774),(1464,1135039612953878729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x7400c80011379 0x117c2038a4e8033 0x6e03b85b90946 0x2ac3b880bb01e5) (w 0xd3c00a8065005e 0x3e403f8a090146 0x4840978479055e 0xa4c01c826901b2)) (q (w 0x238426980090032 0x22143fb888f0f62 0x56405487ab113a 0x5c00580030286) (w 0x11ac09e8038802b 0xa4c00a802310b6 0x560a1800b0012 0x221c0d2835909d9))) (q (q (w 0x51c21681b70ad6 0x8a44c98645092a 0x1ec431580b310be 0x3bc547873713c6) (w 0xad4158874105fa 0x7e461868b12ee 0x2244493815f06f5 0x129c084801f0fd6)) (q (w 0x5417e897701de 0x642e980030012 0x2c46187410d16 0x2c0088015802e) (w 0x221c14a814a805f 0x191416f856b0dee 0x2cc00f8993017e 0x1cdc4f187b10c56)))) (q (q (q (w 0x1d0417e80ef151e 0x230c34589770562 0x642e9802f006e 0x5c00480030016) (w 0x6c4f64015802a 0x5643d5803908f2 0xa4c0a180750152 0x5400c80030012)) (q (w 0x2c44e87b111c2 0x202008c00b0022 0x3bc54785d30166 0x5617e88c30e82) (w 0x24253815f124d 0x3bc4c280190ba6 0xc17e88c30e82 0xdc00b88910fd6))) (q (q (w 0xac400a82930072 0x2400c82fd130a 0x5c00580030022 0x4600084708013) (w 0x49c17e84c1026d 0x2c00482b30022 0xe2001c003002e 0x1f2414983fb089a)) (q (w 0x400e8293108e 0x1134575842a8013 0xeb442387c901c6 0x7414980090002) (w 0xc5c0bc40098006 0x2a14244876d1402 0x4c1e0800f088a 0x522005c0030012))))) (q (q (q (q (w 0x2c04d80230ce6 0x134c00482930f6a 0x3a005c001002e 0x1ed403a83c100a6) (w 0x400480030526 0xe2005c00b0023 0x125c105813f023a 0x2a1402383b307d6)) (q (w 0x141422287651392 0xa140da83c1001e 0x20dc41987d50526 0x2c3cb8003002e) (w 0x107438587b111c2 0x18f2005c7b50012 0x254c0a4827d08ca 0x3c000800a801f))) (q (q (w 0x2400b829309a6 0x1cf4581400b8022 0x562e582af0023 0x2da00cc0a10225) (w 0xac065401b8002 0x257c01a81810346 0x107438587b10cf6 0x1cdc391824d014a)) (q (w 0x22f417c8026803f 0x19ec47082930c0a 0x93405287b10c56 0xad415887370e46) (w 0x2c0098ae7003e 0x159c2f980090ba6 0x4642f140278006 0x18ac26480410057)))) (q (q (q (w 0x93405289e30f62 0xbe15a87370e46 0x2384149804d0071 0x4c57387b10cf6) (w 0xc00485d30016 0x1cac356808e806b 0x132401781310302 0xac415a8027006a)) (q (w 0x17cc2b38ae7003e 0x1c8c4f185d30026 0x93400480030e6e 0x8401540278016) (w 0x278c3d8862b0992 0x934052841d0e16 0x8615a87370e46 0x134c0078001004d))) (q (q (w 0x9e00480170526 0x17144af82af0b9d 0x5f427c88dd0342 0xae287801309ae) (w 0x5c013850f002a 0xc00587b10cf6 0xc4227400b8012 0x1e0200ac77b019a)) (q (w 0xac4c7867915c2 0xb3c1358039002a 0x173c2228383055e 0x23742e283ab0d8a) (w 0x13dc0c681a106a2 0x5c14984d709f2 0xc004850f0026 0x9e045800a802b)))))) (q (q (q (q (q (w 0xc00986c90035 0xeb400487b10cf6 0x4e013824d0016 0x40c180211499) (w 0x934009833105ba 0x159c3d8862b004e 0x242e985f30006 0x3c00580170566)) (q (w 0x2400b829309a6 0x143c06380150027 0xc004800b0026 0x2e00b80450013) (w 0x1ec447080630ba1 0x4fc127891a8027 0x1c1c04781a502c2 0xc3439881930c36))) (q (q (w 0x230c34583390612 0x258a00ac73713c6 0x16d408a800d044e 0xef406c826907fa) (w 0xa4c2c685910072 0x1c8c3d8867b11c2 0x190a006c0130e6e 0xa540a8808f0b6a)) (q (w 0x54006824f052e 0x14143b286550026 0x1a2c2b387b500fa 0x278c3d888e11186) (w 0xc00585d30e6e 0xa1441b88330faa 0x2441f8835002e 0x7c3e5400d8002)))) (q (q (q (w 0x56461868b12ee 0x6e3fb8021111d 0x1740a080190b21 0x18ec12287c112d6) (w 0x7cc0c9861b0cce 0x14cc37e82df0306 0xad400d82fd151e 0x3b400a82af0562)) (q (w 0x1ec431588e10ace 0x1c8c12680a50ba6 0xc00680010e6e 0x2e00580170012) (w 0x18ec089400d8116 0x1402586fd0cfa 0xe741ad82fd004a 0x164452483fd0716))) (q (q (w 0x4b4282805f0b1a 0x28fc07184c9077a 0xc0008471149a 0x278c00582b3075a) (w 0x107438587370e46 0x3412680170012 0xa4c3648038800b 0x1872005c7b10cf6)) (q (w 0x1a2c32a86a1019e 0x3c414f400d9186 0x2c00686670346 0xce45818309061a) (w 0x1a2c00285670526 0x1f543d8867b1186 0x2441f88351066 0x22ac300400b8006))))) (q (q (q (q (w 0x15ec32885410e56 0x1d0445e8225044e 0x1dea006c5d31186 0x2c15782b7021e) (w 0x3fc00e8003000a 0xa4c00e869c8017 0xfc00540158012 0x1408780028033)) (q (w 0x240ac8019055e 0x1d6200cc00b002a 0x14140878775001a 0xabc461874101de) (w 0x42a006c2b50562 0x83c01c8325088a 0xa4c00680231412 0x176c002800309a6))) (q (q (w 0xbf425380f9055e 0x5c461868b12ee 0x2c00a80190016 0x25dc0948772801b) (w 0x5400687cb0bb6 0x24461868b000a 0x2e00080030016 0x152c539400d8116)) (q (w 0x71c46385af0cce 0x2244a4844d11fa 0x1c4442387ad0f7e 0x159c14980e308e2) (w 0xeb446187330d16 0x2400180010566 0x3400e800b002e 0x11d44e98562801b)))) (q (q (q (w 0x158a00cc0e3087e 0x3842bd80610122 0x292400c89f10732 0x38c526850515d6) (w 0xacc1d6815d09a6 0x2400280030002 0x16006800b002e 0x400e80150f69)) (q (w 0x1ccc4bd89488017 0x29d411283ad1186 0x7414988470f92 0x2400188c30d16) (w 0x28ca005c0010016 0x5c26b89670aae 0x3600580050006 0x2c00280110005))) (q (q (w 0x2ad45748a008023 0x2dc42dc85bb00b2 0x4415788d50b9e 0x140058009002e) (w 0x1fe200ac00d0006 0x89455a8ae9151e 0xabc2e785bb1466 0x2c00480150022)) (q (w 0x2e400680050006 0xe0058003000a 0x259a002c1b30be9 0x25d4217818f0312) (w 0x143c002807f16e2 0xc51a87b2800b 0x217a004c001003a 0x2094415881d091e))))))) (q (q (q (q (q (w 0x1d8a005c003102a 0x20941d283ed02d6 0x53c0368038801b 0x342e4881d155e) (w 0x1ecc14086290df6 0xf0400188150fa2 0x460008a350a4e 0x161200ac4e70c81)) (q (w 0x25a427482070ad6 0xf4c39b89e306a2 0x1c2c1e883910a52 0xd3c0218015083a) (w 0x208c0038825157a 0x4400188211356 0x13ac06f40158012 0x2c24d82fd0092))) (q (q (w 0x1f443d980151056 0x26ac4118825103e 0x205441088c30e82 0x1cdc39189e30006) (w 0x4008841d0e16 0x3042084011946a 0x20544d3881d02c6 0x4400784d30f66)) (q (w 0x20941cf80090006 0x269c00540158006 0x242e98695002a 0xc00a882b0022) (w 0x28d40018825073e 0x2742a6400b8002 0x20ac17e8a8f10be 0x135c411875515de)))) (q (q (q (w 0x209440f87d1001a 0x34028881c801b 0xf0400188150f66 0x28d400584e10012) (w 0x1224579400d8002 0xdec594881d086e 0xe7c2db8003102a 0x2c0068029104a)) (q (w 0x20aa008c0030012 0xa42e980110d2a 0xc004800b001a 0x2651a80030b06) (w 0x22005c0030a39 0x1ba004c0030a3a 0x17241fc848f01aa 0xbf41bd89a7103a))) (q (q (w 0x264426a88151056 0x2400e80030782 0x96c325853e801b 0x1354006806102ca) (w 0xf044c8882b05fa 0x205400487b3003a 0xa6403d400d8006 0x3406b881d023e)) (q (w 0xf044c8882b102a 0xc00487b3003a 0x1d54019400d8002 0xf044c8808509a2) (w 0x3400188150012 0x4600e8582801b 0x204a006c003001a 0xb742a483a10492))))) (q (q (q (w 0x5602f87f50a5e 0x5416d8b010b19 0x220415781c5021a 0x1c8c3858b0f05fa) (w 0x1a2c415849b0c56 0x1ec439b841d0026 0x1c4d588c3005a 0x208c40f87d1102a)) (q (w 0x4e00e80031042 0x3e42e48a090849 0x4c007882b1102 0xf0400e85050ec6) (w 0x134c41188150012 0xc2c1800d0006 0x1c0168084801f 0x205400483c10022))) (q (q (w 0x1c4003c00f0006 0xc3d9801d01a2 0x1e52008c00f0012 0x2ac440e849d000a) (w 0x24008882b015a 0x1c007800d102a 0x400187b3003a 0x16001851d146a)) (q (w 0x1400180690f65 0x8c03a8094800f 0x1400187b3003a 0x1651a80068007) (w 0x2c0028a350005 0x9dd0002 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h40 h48 h55 h59 h61 h95 h97 h102 h107 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4022 u23 23),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1103 82),Z2086,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z344,Z4147,Z344,Z344⟩,(R u82 Z1322 82),(R (R Z2325 u111 111) u125 125),Z3593⟩,⟨Z625,Z1507,Z2647,Z3794⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),Z2912,Z3930⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4044,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u95 Z1169 95),(R u34 Z2135 34),Z3327⟩,⟨⟨(R u1 Z424 1),Z4166,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1367 u31 31) u59 59),Z2361,Z3641⟩,⟨Z657,(R u127 (R u95 Z1592 95) 127),(R Z2696 u114 114),Z3835⟩,⟨Z917,Z1874,Z2965,Z3955⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4081 u107 107),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1229 u96 96),(R Z2195 u59 59),Z3458⟩,⟨Z497,(R u32 Z1407 32),(R u48 (R u40 Z2450 40) 48),Z3703⟩,⟨Z723,(R u34 (R u1 Z1666 1) 34),Z2753,Z3873⟩,⟨(R u18 Z972 18),Z1958,Z3001,Z3975⟩⟩,⟨⟨⟨Z300,(R Z4118 u107 107),Z300,Z300⟩,Z1277,Z2269,Z3517⟩,⟨Z541,(R (R Z1471 u31 31) u61 61),Z2594,Z3746⟩,⟨(R u32 Z780 32),Z1766,(R (R Z2802 u102 102) u114 114),(R Z3900 u23 23)⟩,⟨(R Z1044 u23 23),(R u48 (R u40 Z2020 40) 48),(R (R Z3096 u59 59) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4028 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1113 82),Z2097,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z353,Z4154,Z353,Z353⟩,(R u82 Z1329 82),Z2329,Z3613⟩,⟨Z632,(R u32 Z1513 32),Z2665,Z3801⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1839 98),Z2932,Z3937⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1197 32),(R u98 Z2152 98),Z3337⟩,⟨(R u65 Z443 65),(R u95 Z1378 95),(R (R Z2376 u102 102) u112 112),Z3651⟩,⟨Z664,(R u127 (R u95 Z1598 95) 127),(R (R Z2721 u55 55) u61 61),Z3842⟩,⟨(R Z940 u23 23),Z1894,Z2971,Z3959⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4099,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1242,Z2226,Z3465⟩,⟨Z518,Z1424,Z2499,Z3719⟩,⟨Z735,(R u34 Z1720 34),Z2761,Z3879⟩,⟨(R u18 Z985 18),Z1971,Z3010,Z3979⟩⟩,⟨⟨⟨Z315,(R Z4122 u107 107),Z315,Z315⟩,Z1286,(R (R Z2274 u107 107) u112 112),Z3547⟩,⟨Z571,Z1478,(R (R Z2615 u55 55) u59 59),Z3760⟩,⟨(R u32 Z785 32),Z1779,(R u40 Z2871 40),Z3910⟩,⟨Z1065,(R u48 (R u40 Z2028 40) 48),(R (R Z3119 u123 123) u128 128),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4032 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1120 82),(R (R Z2114 u97 97) u107 107),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z403 u104 104),Z4158,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1337,(R u48 Z2333 48),Z3618⟩,⟨Z639,Z1525,Z2679,Z3813⟩,⟨(R u18 Z891 18),Z1852,(R (R Z2938 u59 59) u61 61),Z3941⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4055,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1205 u23 23),(R u98 Z2163 98),Z3385⟩,⟨(R u65 Z450 65),(R u32 Z1395 32),(R u63 (R u48 Z2392 48) 63),Z3670⟩,⟨Z694,(R u32 Z1618 32),Z2732,Z3854⟩,⟨Z961,(R (R Z1903 u97 97) u102 102),Z2989,(R Z3963 u23 23)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4108,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1254,Z2231,Z3491⟩,⟨Z525,Z1440,Z2525,Z3730⟩,⟨(R Z749 u31 31),Z1746,Z2769,Z3883⟩,⟨(R u82 Z1000 82),(R (R (R Z2008 u104 104) u111 111) u119 119),(R Z3017 u114 114),Z3983⟩⟩,⟨⟨⟨Z330,Z4128,Z330,Z330⟩,(R u18 Z1293 18),(R Z2297 u61 61),Z3561⟩,⟨Z614,Z1490,Z2623,Z3765⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R Z1796 u97 97) u107 107),(R (R Z2881 u55 55) u64 64),Z3917⟩,⟨Z1076,Z2064,(R Z3123 u128 128),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4038,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u95 Z1160 95),(R u34 Z2125 34),Z3321⟩,⟨⟨(R u1 Z417 1),Z4162,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1362 u31 31),(R u48 Z2343 48),Z3633⟩,⟨Z650,Z1545,Z2690,Z3826⟩,⟨(R u82 Z906 82),Z1866,(R (R Z2959 u123 123) u125 125),Z3949⟩⟩,⟨⟨⟨Z194,Z4061,Z194,Z194⟩,Z1215,Z2179,Z3446⟩,⟨Z472,(R u32 Z1401 32),(R u63 Z2399 63),Z3690⟩,⟨Z719,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2748 u119 119) u125 125),Z3861⟩,⟨Z966,(R u40 (R u34 Z1916 34) 40),Z2994,Z3969⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4112,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1265,(R u48 Z2241 48),Z3498⟩,⟨Z531,Z1455,(R u34 (R u18 Z2551 18) 34),Z3739⟩,⟨(R u95 Z767 95),Z1756,Z2781,Z3895⟩,⟨(R u82 Z1012 82),(R u40 Z2014 40),Z3091,Z3993⟩⟩,⟨⟨⟨Z335,Z4132,Z335,Z335⟩,(R u18 Z1305 18),Z2307,Z3578⟩,⟨Z618,(R u32 Z1502 32),(R (R Z2642 u119 119) u123 123),Z3784⟩,⟨Z805,(R u34 Z1801 34),(R (R Z2908 u104 104) u119 119),Z3923⟩,⟨(R u18 Z1087 18),Z2076,Z3196,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4023 u23 23) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1107 82),Z2088,Z3220⟩,⟨⟨Z345,Z4149,Z345,Z345⟩,(R u82 Z1323 82),(R (R Z2326 u111 111) u125 125),Z3595⟩,⟨Z628,Z1509,Z2652,Z3797⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),Z2920,Z3932⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4045,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1178 u119 119),(R u98 Z2145 98),Z3328⟩,⟨⟨(R u1 Z426 1),Z4167,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u95 Z1368 95),Z2362,Z3642⟩,⟨Z659,(R u127 (R u95 Z1594 95) 127),(R Z2697 u114 114),Z3837⟩,⟨Z926,Z1875,Z2966,Z3956⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4093,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1235,(R Z2196 u59 59),Z3460⟩,⟨Z498,(R u32 Z1411 32),(R u48 (R u40 Z2453 40) 48),Z3706⟩,⟨Z724,(R u34 (R u1 Z1668 1) 34),Z2755,Z3874⟩,⟨(R u18 Z974 18),(R u40 Z1959 40),Z3003,Z3976⟩⟩,⟨⟨⟨Z302,(R Z4119 u107 107),Z302,Z302⟩,Z1280,(R (R Z2270 u107 107) u112 112),Z3521⟩,⟨Z543,(R (R Z1473 u31 31) u61 61),Z2597,Z3756⟩,⟨(R u48 Z781 48),Z1768,(R (R Z2804 u102 102) u114 114),Z3901⟩,⟨(R Z1046 u23 23),(R u40 Z2021 40),Z3111,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4029 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1114 82),Z2100,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z382,Z4155,Z382,Z382⟩,(R u82 Z1331 82),(R u48 Z2330 48),Z3614⟩,⟨Z633,(R u32 Z1514 32),Z2670,Z3803⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1840 98),(R (R Z2933 u59 59) u61 61),Z3938⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4049,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1199 32),(R u98 Z2154 98),Z3339⟩,⟨(R u65 Z446 65),(R u95 Z1384 95),(R (R Z2377 u102 102) u112 112),Z3661⟩,⟨Z665,(R u127 (R u95 Z1599 95) 127),(R (R Z2722 u55 55) u61 61),Z3847⟩,⟨Z950,Z1898,Z2972,Z3960⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4103 u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1247,(R u48 Z2228 48),Z3467⟩,⟨Z519,Z1429,Z2511,Z3721⟩,⟨(R Z745 u31 31),(R u34 (R Z1729 u2 2) 34),Z2762,Z3880⟩,⟨(R u82 Z997 82),(R Z1984 u55 55),(R Z3013 u114 114),Z3980⟩⟩,⟨⟨⟨Z318,(R Z4123 u107 107),Z318,Z318⟩,Z1287,Z2276,Z3553⟩,⟨Z588,(R u95 Z1484 95),(R (R Z2616 u55 55) u59 59),Z3762⟩,⟨(R u48 Z786 48),Z1782,Z2872,Z3914⟩,⟨Z1069,(R u48 (R u40 Z2029 40) 48),(R (R Z3120 u123 123) u128 128),Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4033 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1121 82),Z2117,Z3317⟩,⟨⟨(R Z404 u104 104),Z4159,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1341,Z2339,Z3619⟩,⟨Z640,Z1533,Z2680,Z3816⟩,⟨(R u18 (R Z900 u2 2) 18),Z1854,Z2946,(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z172,Z4057,Z172,Z172⟩,Z1211,Z2166,Z3422⟩,⟨(R u65 Z452 65),Z1398,(R u63 Z2394 63),Z3684⟩,⟨Z695,(R u32 Z1620 32),Z2733,Z3858⟩,⟨Z962,(R u40 (R u34 Z1906 34) 40),Z2990,Z3964⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4109,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1256,Z2233,Z3493⟩,⟨Z528,(R Z1441 u96 96),(R (R Z2537 u97 97) u114 114),Z3733⟩,⟨(R Z750 u31 31),Z1751,Z2776,Z3884⟩,⟨(R u82 Z1007 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3071,Z3984⟩⟩,⟨⟨⟨Z331,Z4129,Z331,Z331⟩,(R u18 Z1297 18),(R Z2299 u61 61),Z3572⟩,⟨Z615,(R Z1498 u125 125),Z2624,Z3769⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R Z1798 u97 97) u107 107),Z2898,Z3919⟩,⟨(R u18 Z1077 18),Z2065,Z3177,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4039 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1161,(R u34 Z2131 34),Z3323⟩,⟨⟨(R u1 Z420 1),Z4163,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1363 u31 31) u59 59),(R u48 Z2344 48),Z3635⟩,⟨Z651,Z1546,Z2691,Z3829⟩,⟨(R u82 Z907 82),Z1867,(R (R Z2960 u123 123) u125 125),(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4062,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1218,Z2185,Z3447⟩,⟨Z486,Z1403,(R u63 Z2401 63),Z3691⟩,⟨Z720,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z2749 u119 119),Z3863⟩,⟨Z967,(R u40 (R u34 Z1917 34) 40),Z2995,(R Z3970 u107 107)⟩⟩,⟨⟨⟨Z275,Z4113,Z275,Z275⟩,Z1268,(R u48 Z2242 48),Z3500⟩,⟨Z532,Z1464,(R u34 (R u18 Z2557 18) 34),Z3741⟩,⟨(R Z772 u111 111),Z1763,Z2783,Z3896⟩,⟨Z1023,(R u48 (R u40 Z2016 40) 48),(R (R Z3092 u59 59) u64 64),Z3994⟩⟩,⟨⟨⟨Z336,Z4141,Z336,Z336⟩,(R u18 Z1306 18),Z2320,Z3579⟩,⟨Z620,(R u32 Z1503 32),(R Z2643 u119 119),Z3787⟩,⟨Z814,(R u34 Z1802 34),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3924⟩,⟨(R u18 Z1088 18),Z2077,(R (R Z3198 u61 61) u64 64),(R Z4017 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4024 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1108 82),Z2089,Z3223⟩,⟨⟨Z346,Z4151,Z346,Z346⟩,(R u82 Z1325 82),(R Z2327 u125 125),Z3596⟩,⟨Z630,Z1510,Z2655,Z3799⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),Z2921,Z3934⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4046,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,(R u98 Z2148 98),Z3333⟩,⟨(R u65 Z440 65),Z1369,Z2365,Z3644⟩,⟨Z660,(R u127 (R u95 Z1595 95) 127),(R Z2699 u114 114),Z3840⟩,⟨Z937,Z1892,Z2968,Z3957⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4095,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1236,Z2223,Z3462⟩,⟨Z501,(R u32 Z1412 32),(R (R u48 Z2458 48) u64 64),Z3716⟩,⟨Z725,(R u34 (R u1 Z1669 1) 34),Z2756,Z3875⟩,⟨(R u18 Z981 18),(R u40 Z1962 40),Z3004,Z3977⟩⟩,⟨⟨⟨Z305,(R Z4120 u107 107),Z305,Z305⟩,Z1282,(R (R Z2271 u107 107) u112 112),Z3524⟩,⟨(R Z564 u107 107),(R u95 Z1474 95),Z2598,Z3758⟩,⟨(R u32 Z783 32),Z1769,(R (R Z2805 u102 102) u114 114),Z3902⟩,⟨Z1053,(R u48 (R u40 Z2025 40) 48),Z3112,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4030 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1115 82),Z2109,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z401 u104 104),Z4156,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u82 Z1332 82),(R u48 Z2331 48),Z3615⟩,⟨Z634,(R u32 Z1515 32),Z2673,Z3806⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),(R (R Z2934 u59 59) u61 61),Z3939⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4053,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1200 32),(R u98 Z2157 98),Z3341⟩,⟨(R u65 Z447 65),(R Z1391 u123 123),(R u63 (R u48 Z2385 48) 63),Z3663⟩,⟨Z671,(R (R u95 Z1600 95) u96 96),(R (R Z2724 u55 55) u61 61),Z3848⟩,⟨Z952,(R (R Z1900 u97 97) u102 102),Z2977,Z3961⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4104,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1248,(R u48 Z2229 48),Z3488⟩,⟨Z522,Z1430,Z2512,Z3722⟩,⟨(R Z747 u31 31),(R u98 Z1736 98),Z2767,Z3881⟩,⟨(R u82 Z998 82),(R (R (R Z2005 u104 104) u111 111) u119 119),(R Z3015 u114 114),(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4125,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1288,Z2281,Z3559⟩,⟨Z612,(R u95 Z1485 95),(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨(R u48 (R u32 Z787 32) 48),Z1791,(R u40 Z2875 40),Z3915⟩,⟨Z1070,(R u48 (R u40 Z2031 40) 48),(R Z3121 u123 123),Z4010⟩⟩⟩,⟨⟨⟨⟨Z88,Z4034,Z88,Z88⟩,Z1126,(R u34 Z2119 34),Z3318⟩,⟨⟨(R Z405 u104 104),Z4160,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1343,(R u48 Z2341 48),Z3620⟩,⟨Z643,Z1535,Z2681,Z3817⟩,⟨(R u82 Z902 82),Z1855,Z2947,Z3944⟩⟩,⟨⟨⟨Z184,Z4059,Z184,Z184⟩,Z1212,Z2172,Z3432⟩,⟨Z455,(R u32 Z1399 32),(R u63 Z2396 63),Z3686⟩,⟨Z715,(R u32 Z1623 32),Z2736,Z3859⟩,⟨Z963,(R u34 Z1910 34),Z2991,Z3965⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4110,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1259,(R u48 Z2235 48),Z3495⟩,⟨Z529,Z1452,(R (R Z2538 u97 97) u114 114),Z3735⟩,⟨(R u95 Z758 95),Z1752,Z2778,Z3885⟩,⟨(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),Z3086,Z3985⟩⟩,⟨⟨⟨Z332,Z4130,Z332,Z332⟩,(R u18 Z1299 18),(R Z2300 u61 61),Z3574⟩,⟨Z616,Z1500,Z2630,Z3773⟩,⟨(R u48 (R u32 Z797 32) 48),Z1799,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3920⟩,⟨(R u18 Z1081 18),Z2067,Z3194,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4040,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u95 Z1163 95),(R u34 Z2132 34),Z3324⟩,⟨⟨(R u1 Z421 1),Z4164,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1364 u31 31) u59 59),(R u48 Z2345 48),Z3637⟩,⟨Z653,(R Z1547 u96 96),Z2692,Z3830⟩,⟨(R u82 Z910 82),Z1868,(R (R Z2961 u123 123) u125 125),Z3951⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4063,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1224,(R Z2191 u59 59),Z3452⟩,⟨Z488,Z1404,(R u63 Z2402 63),Z3692⟩,⟨Z721,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2750 u119 119) u125 125),Z3866⟩,⟨Z970,(R u40 (R u34 Z1918 34) 40),Z2997,Z3971⟩⟩,⟨⟨⟨Z287,(R Z4114 u107 107),Z287,Z287⟩,Z1271,Z2247,Z3505⟩,⟨Z533,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3742⟩,⟨Z777,Z1764,Z2788,Z3897⟩,⟨Z1032,(R u40 Z2017 40),(R (R Z3093 u59 59) u64 64),(R Z3995 u107 107)⟩⟩,⟨⟨⟨Z341,Z4143,Z341,Z341⟩,(R u82 Z1316 82),(R (R Z2323 u111 111) u125 125),Z3589⟩,⟨Z621,(R u32 Z1504 32),(R (R Z2645 u119 119) u123 123),Z3789⟩,⟨(R (R Z828 u96 96) u112 112),(R u40 (R u34 Z1810 34) 40),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3928⟩,⟨(R u18 Z1089 18),Z2080,(R (R Z3199 u61 61) u64 64),(R Z4018 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4026 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1109 82),Z2096,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z352,Z4153,Z352,Z352⟩,(R u82 Z1328 82),(R (R Z2328 u111 111) u125 125),Z3602⟩,⟨Z631,(R u32 Z1512 32),Z2656,Z3800⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),Z2922,Z3936⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4047,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1196 32),(R u98 Z2151 98),Z3335⟩,⟨(R u65 Z441 65),(R u95 Z1372 95),Z2374,Z3649⟩,⟨Z663,(R u127 (R u95 Z1597 95) 127),Z2700,Z3841⟩,⟨(R Z938 u23 23),Z1893,Z2969,Z3958⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4097,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1239,(R u48 Z2224 48),Z3463⟩,⟨Z512,(R u32 Z1413 32),Z2488,Z3718⟩,⟨Z729,(R u34 Z1719 34),Z2757,Z3876⟩,⟨(R u18 Z983 18),(R u40 Z1965 40),Z3007,Z3978⟩⟩,⟨⟨⟨Z309,(R Z4121 u107 107),Z309,Z309⟩,Z1283,(R (R Z2272 u107 107) u112 112),Z3546⟩,⟨Z565,(R u95 Z1476 95),Z2604,Z3759⟩,⟨(R u48 Z784 48),Z1778,Z2859,(R Z3907 u107 107)⟩,⟨Z1059,(R u48 (R u40 Z2026 40) 48),(R (R Z3118 u123 123) u128 128),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4031 u23 23),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1119 82),(R (R Z2112 u97 97) u107 107),(R Z3229 u128 128)⟩,⟨⟨(R Z402 u104 104),Z4157,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u82 Z1334 82),(R u48 Z2332 48),Z3616⟩,⟨Z637,(R u32 Z1516 32),Z2678,Z3810⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1850 u104 104),(R (R Z2935 u59 59) u61 61),Z3940⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4054 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1202 32),(R u98 Z2160 98),Z3384⟩,⟨(R u65 Z449 65),Z1394,(R u63 (R u48 Z2388 48) 63),Z3665⟩,⟨Z674,(R u32 Z1617 32),(R (R Z2726 u55 55) u61 61),Z3849⟩,⟨Z953,(R (R Z1901 u97 97) u102 102),Z2978,Z3962⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4106,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1251,(R u48 Z2230 48),Z3489⟩,⟨Z524,Z1436,Z2513,Z3724⟩,⟨(R Z748 u31 31),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),Z2768,Z3882⟩,⟨(R u82 Z999 82),(R (R Z2006 u104 104) u111 111),(R Z3016 u114 114),(R Z3982 u23 23)⟩⟩,⟨⟨⟨Z329,Z4127,Z329,Z329⟩,(R u18 Z1290 18),Z2283,Z3560⟩,⟨Z613,(R u95 Z1487 95),(R (R Z2620 u55 55) u59 59),Z3764⟩,⟨(R u32 Z789 32),(R (R Z1794 u97 97) u107 107),(R u40 Z2878 40),Z3916⟩,⟨Z1074,(R u40 Z2034 40),(R (R Z3122 u123 123) u128 128),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4036,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u95 Z1157 95),(R u34 Z2122 34),Z3319⟩,⟨⟨Z406,Z4161,Z406,Z406⟩,Z1344,(R u48 Z2342 48),Z3632⟩,⟨Z648,Z1536,Z2682,Z3823⟩,⟨(R u82 Z903 82),Z1860,Z2948,Z3945⟩⟩,⟨⟨⟨Z185,Z4060,Z185,Z185⟩,Z1214,Z2174,Z3445⟩,⟨Z460,(R u32 Z1400 32),(R u63 Z2398 63),Z3689⟩,⟨Z718,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2747 u119 119) u125 125),Z3860⟩,⟨Z964,(R u34 Z1911 34),Z2992,Z3967⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4111,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1260,(R u48 Z2240 48),Z3496⟩,⟨Z530,Z1453,(R (R Z2539 u97 97) u114 114),Z3737⟩,⟨(R u95 Z764 95),Z1754,Z2779,Z3886⟩,⟨(R u82 Z1011 82),(R u48 (R u40 Z2013 40) 48),Z3087,Z3986⟩⟩,⟨⟨⟨Z333,Z4131,Z333,Z333⟩,(R u18 Z1303 18),(R Z2302 u61 61),Z3575⟩,⟨Z617,(R u32 Z1501 32),(R (R Z2641 u119 119) u123 123),Z3774⟩,⟨Z804,(R u40 (R u34 Z1800 34) 40),(R (R Z2907 u119 119) u128 128),(R Z3922 u23 23)⟩,⟨(R u18 Z1083 18),Z2070,Z3195,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4042,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u95 Z1166 95),(R u34 Z2134 34),Z3325⟩,⟨⟨(R u1 Z423 1),Z4165,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1366 u31 31) u59 59),Z2354,Z3639⟩,⟨Z654,(R Z1548 u96 96),Z2693,Z3833⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1872,(R (R Z2964 u123 123) u125 125),Z3953⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4064,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1227,(R Z2193 u59 59),Z3456⟩,⟨Z489,(R u32 Z1406 32),(R u48 (R u40 Z2446 40) 48),Z3697⟩,⟨Z722,(R u34 (R u1 Z1663 1) 34),(R (R Z2752 u119 119) u125 125),Z3868⟩,⟨(R u18 Z971 18),(R u34 Z1922 34),Z2998,Z3973⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),(R Z4116 u107 107),(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,Z1274,Z2265,Z3506⟩,⟨Z539,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3745⟩,⟨Z778,Z1765,Z2794,Z3899⟩,⟨Z1043,(R u48 (R u40 Z2019 40) 48),(R (R Z3094 u59 59) u64 64),(R Z3996 u107 107)⟩⟩,⟨⟨⟨Z342,Z4145,Z342,Z342⟩,(R u82 Z1319 82),(R Z2324 u111 111),Z3591⟩,⟨Z622,Z1506,(R (R Z2646 u119 119) u123 123),Z3793⟩,⟨Z830,(R u40 (R u34 Z1811 34) 40),(R (R Z2911 u104 104) u128 128),(R Z3929 u107 107)⟩,⟨(R u18 Z1094 18),Z2083,(R (R Z3200 u61 61) u64 64),(R Z4020 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
