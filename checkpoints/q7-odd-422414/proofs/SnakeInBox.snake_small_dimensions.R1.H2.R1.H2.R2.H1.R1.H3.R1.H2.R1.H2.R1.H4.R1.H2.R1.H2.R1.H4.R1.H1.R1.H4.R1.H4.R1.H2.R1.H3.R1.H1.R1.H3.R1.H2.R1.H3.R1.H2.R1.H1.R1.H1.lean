import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2577041 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14630666330) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315365933) (lf 16443482325) (lf 3408175)) (node (lf 43432789794823) (lf 12416622771) (lf 121510733389981) (lf 3457387)) (node (lf 1269787) (lf 811075) (lf 130307900137643) (lf 10201374744)) (node (lf 352291) (lf 14832738507) (lf 206715971502168) (lf 11677466670))) (node (node (node (lf 4764852231) (lf 131957099724906) (lf 4764852231) (lf 4764852231)) (lf 97318524510351) (lf 12691792317210304249880) (lf 3473723)) (node (lf 10035389090457605750796) (lf 1531963) (lf 6376087583) (lf 3342709)) (node (lf 102815008792731) (lf 1026937276964864194) (lf 110016824881924623227781164) (lf 10469810204)) (node (lf 1026919682631073954) (lf 1712209) (lf 139104060407996) (lf 119859250413626))) (node (node (lf 110511187370119) (lf 62126769446957) (lf 121510733439131) (lf 3162439)) (node (lf 10403111059) (lf 103366643761306) (lf 827491) (lf 3383707)) (node (lf 1286173) (lf 15638012103) (lf 62129454063665) (lf 10604027934)) (node (lf 15637815465) (lf 132506252353741) (lf 3514795) (lf 16107044928))) (node (node (lf 15944059559947) (lf 63225878454323) (lf 68725718605853) (lf 3342681)) (node (lf 2080579607) (lf 68723839311901) (lf 925801) (lf 123154966773776)) (node (lf 87421510402190) (lf 58829174300683) (lf 1666395641519816786) (lf 1335374)) (node (lf 129205167038635) (lf 120410819158163) (lf 3408159) (lf 1597554)))) (node (node (node (node (lf 1597575) (lf 128657893703776) (lf 1597575) (lf 1597575)) (lf 15906218155) (lf 1728711) (lf 3211569)) (node (lf 96216999387275) (lf 12685090997) (lf 139103322218701) (lf 3309933)) (node (lf 50029859676187) (lf 1859779) (lf 129207784521898) (lf 10201481240)) (node (lf 1400995) (lf 15906611405) (lf 2072701) (lf 119858445107246))) (node (node (node (lf 9597689991) (lf 138554572243056) (lf 9597689991) (lf 9597689991)) (lf 96768768688294) (lf 15101272217) (lf 3375425)) (node (lf 14027202705) (lf 32439015923739) (lf 1585320401457348696) (lf 3424633)) (node (lf 102814874558603) (lf 12027628456416746422278) (lf 139104127639757) (lf 10469916700)) (node (lf 319495) (lf 62127843434569) (lf 3187075) (lf 128655343566906))) (node (node (lf 1812062219) (lf 62126769446929) (lf 990912328639266970) (lf 3162443)) (node (lf 14161436819) (lf 35738222026797) (lf 1876195) (lf 3506559)) (node (lf 10478164998020038557708) (lf 14027399305) (lf 1657386792259289136) (lf 10604134430)) (node (lf 1400875) (lf 132506252353681) (lf 3244303) (lf 1597518))) (node (node (lf 1171471) (lf 7717937171) (lf 53332555702301) (lf 3293533)) (node (lf 10256524826167014998022) (lf 139100906021037) (lf 7584161865) (lf 138548129792016)) (node (lf 10671562897) (lf 129207314768011) (lf 2007157) (lf 15033720928)) (node (lf 129205167022219) (lf 5973385299) (lf 3522847) (lf 15033172046)))) (node (node (node (node (lf 1335443) (lf 15704342629) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 1777753) (lf 3359031)) (node (lf 96217938911371) (lf 9002857885867424759956) (lf 139103053652125) (lf 3441009)) (node (lf 50031738724379) (lf 1679555) (lf 62129722712109) (lf 10940022812)) (node (lf 1384611) (lf 44535523106831) (lf 1711436585663037532) (lf 128654538260526))) (node (node (lf 11208351879) (lf 1450033) (lf 1794139) (lf 3522881)) (node (lf 1812127763) (lf 1414162721943142426) (lf 15101305041) (lf 3187075)) (node (lf 120407194820755) (lf 5436416071) (lf 139104127393965) (lf 95668115193886)) (node (lf 1384489) (lf 62127843434513) (lf 3260675) (lf 548928))) (node (node (lf 5033385995) (lf 132503030849705) (lf 1810525) (lf 3440975)) (node (lf 46732801187861) (lf 68723570860085) (lf 7047241799) (lf 86871082516496)) (node (lf 17044242358287) (lf 8560262142083443769480) (lf 132506990739664) (lf 12482723875)) (node (lf 58827831894059) (lf 1728595) (lf 3277077) (lf 1876035))) (node (node (lf 43431850270727) (lf 102266662445218) (lf 105181121517887267174711324) (lf 3514795)) (node (lf 10671546515) (lf 1135011022027194524) (lf 128108407095464) (lf 10939990040)) (node (lf 15100780697) (lf 1679437) (lf 68727329415253) (lf 15704809578)) (node (lf 8633913991695749628042) (lf 7852466261) (lf 3309861) (lf 16107044942)))) (node (node (node (node (lf 1006706695) (lf 933989) (lf 1006706695) (lf 1006706695)) (lf 1360113478899417102) (lf 6510288969) (lf 3522871)) (node (lf 783705509597364358) (lf 20804059158) (lf 6510338139) (lf 3359091)) (node (lf 50029859659787) (lf 1876169) (lf 68727060930637) (lf 13087506460)) (node (lf 1876137) (lf 12322785372643846045710) (lf 139104127525053) (lf 12482773050))) (node (node (lf 7305658333200028598407) (lf 35737416622097) (lf 12765570287955625000986) (lf 3227973)) (node (lf 5570256915) (lf 102816351084699) (lf 7718396003) (lf 3416479)) (node (lf 120409073868947) (lf 7047094345) (lf 9298240007367613317292) (lf 13087522846)) (node (lf 7046766601) (lf 62128917192777) (lf 3350935) (lf 15033172032))) (node (node (lf 13624270987) (lf 1080961228892078224) (lf 53332555816989) (lf 3162451)) (node (lf 1237015) (lf 35738221977629) (lf 196819561496614) (lf 9664200720)) (node (lf 1288081172555022350) (lf 58829979623499) (lf 1085497268139327664) (lf 1597475)) (node (lf 90068884478223274941366282) (lf 12470404363979179180050) (lf 3375389) (lf 15705071722))) (node (node (lf 25840603750411) (lf 4094074901) (lf 123709890977949) (lf 3457383)) (node (lf 48929945346057) (lf 1597507) (lf 1630362445917470794) (lf 10201096216)) (node (lf 123155906789520) (lf 6241787981) (lf 139104664330421) (lf 1335410)) (node (lf 7315234859) (lf 16443416787) (lf 3260715) (lf 14630559834))))) (node (node (node (node (node (lf 1138823) (lf 138553095848026) (lf 1138823) (lf 1138823)) (lf 7315234829) (lf 16443416725) (lf 3440943)) (node (lf 43433863536647) (lf 12685058227) (lf 139103053766813) (lf 3506539)) (node (lf 17044376608787) (lf 1630403) (lf 129758144512202) (lf 15369175064)) (node (lf 417827) (lf 15906480331) (lf 25233883240) (lf 11677491246))) (node (node (node (lf 2617434119) (lf 15704408170) (lf 2617434119) (lf 2617434119)) (lf 97318524477583) (lf 15101272277) (lf 3522875)) (node (lf 10035389090457605734408) (lf 33539064487979) (lf 6375989279) (lf 3252619)) (node (lf 120407194837147) (lf 1630279) (lf 139104396091627) (lf 15369207836)) (node (lf 1368103) (lf 53331750412365) (lf 1139544861982818492) (lf 123157785346106))) (node (node (lf 900812294115631238) (lf 35737416572945) (lf 121510733373595) (lf 3211591)) (node (lf 12013723795) (lf 102816283967642) (lf 860261) (lf 3408255)) (node (lf 51131384569869) (lf 13490512009) (lf 1657386792527921232) (lf 15369224222)) (node (lf 15637881001) (lf 123709085556881) (lf 3547567) (lf 933952))) (node (node (lf 24740957921293) (lf 63225475784723) (lf 68725987057749) (lf 3391835)) (node (lf 1677910023) (lf 95509714816837451367415836) (lf 7584161865) (lf 128652524994576)) (node (lf 10671595673) (lf 99740291179273090748661770) (lf 1666395641519816754) (lf 14630469667)) (node (lf 102816082649227) (lf 14698569875) (lf 3440927) (lf 16912449603)))) (node (node (node (node (lf 1204363) (lf 131956428636256) (lf 1204363) (lf 1204363)) (lf 12685025453) (lf 1728663) (lf 3277107)) (node (lf 87420906365063) (lf 16443187381) (lf 123709890863261) (lf 3342701)) (node (lf 50029725442067) (lf 630857) (lf 1941613) (lf 138548666662936)) (node (lf 1466531) (lf 44535523139655) (lf 68727329366109) (lf 123156980039726))) (node (node (node (lf 11208302727) (lf 16912449650) (lf 11208302727) (lf 11208302727)) (lf 96768768688270) (lf 14564270233) (lf 3408193)) (node (lf 7674638247921714299016) (lf 1414163272303001642) (lf 1585320401457348688) (lf 3449251)) (node (lf 120407060603019) (lf 13490512007) (lf 139104127639725) (lf 138548935098396)) (node (lf 96218610196615) (lf 44535523123217) (lf 3195139) (lf 131953878499386))) (node (node (lf 2885804043) (lf 91882494582086001678942224) (lf 120960977617050) (lf 3244363)) (node (lf 7748434236364146507923) (lf 35738222026781) (lf 1908965) (lf 3539327)) (node (lf 12684861595) (lf 15638143177) (lf 13577312604388730732592) (lf 138549069316126)) (node (lf 58827026571307) (lf 1008921229187940496) (lf 3375377) (lf 14630469699))) (node (node (lf 17043571204107) (lf 63225878437907) (lf 68725987057693) (lf 3318163)) (node (lf 10268893331) (lf 139100906021021) (lf 7584161833) (lf 85772107743256)) (node (lf 15100797081) (lf 981896882577490058) (lf 8389566579) (lf 1876003)) (node (lf 6862972516324592599178) (lf 6241820755) (lf 3178789) (lf 827470)))) (node (node (node (node (lf 1597587) (lf 15705350250) (lf 1597587) (lf 1597587)) (lf 26941189349391) (lf 6510288981) (lf 3408183)) (node (lf 96217938911367) (lf 3422871575) (lf 8265136760400524181660) (lf 3457393)) (node (lf 32437673615379) (lf 1745091) (lf 68726792478797) (lf 95667980976156)) (node (lf 1482915) (lf 52232104534087) (lf 1711436585663037500) (lf 131953073193006))) (node (node (lf 13355835527) (lf 35737416622125) (lf 52233044189267) (lf 3547567)) (node (lf 3422740499) (lf 103916399648939) (lf 15101272273) (lf 3219847)) (node (lf 102815008776331) (lf 5973286983) (lf 9298240007368016167116) (lf 102265185058846)) (node (lf 3288670247) (lf 62128917192781) (lf 3285391) (lf 1597504))) (node (node (lf 5033517067) (lf 132503030849681) (lf 53332555817045) (lf 3457359)) (node (lf 10182981059645284720658) (lf 33539064438813) (lf 7047241767) (lf 10939924496)) (node (lf 52228882915351) (lf 1663051) (lf 132506990739632) (lf 12483584058)) (node (lf 58827026554891) (lf 63228026200147) (lf 3277079) (lf 1597541))) (node (node (lf 25840603766799) (lf 98968060313746) (lf 123709890978005) (lf 3342691)) (node (lf 10671546503) (lf 21475369020) (lf 1925227) (lf 95667712540696)) (node (lf 15100780689) (lf 5436448843) (lf 68727329415221) (lf 16107044899)) (node (lf 3288703019) (lf 7852499029) (lf 3326245) (lf 933966)))) (node (node (node (node (lf 4764803079) (lf 1876082) (lf 4764803079) (lf 4764803079)) (lf 1360113478899384334) (lf 53332287234073) (lf 3359035)) (node (lf 1187857) (lf 170427658059798) (lf 6510338127) (lf 3391859)) (node (lf 50031738740763) (lf 1745101) (lf 68727060930605) (lf 10469621788)) (node (lf 1482925) (lf 12322848423588720623630) (lf 139104597410012) (lf 12482797626))) (node (node (lf 22541666230281) (lf 62126769446959) (lf 12765570287955624935450) (lf 3260741)) (node (lf 5570453523) (lf 846779546229620890) (lf 106994141370980030466244642) (lf 3441021)) (node (lf 120409073868939) (lf 99135754527527676485877768) (lf 1974385) (lf 10603839518)) (node (lf 11879653543) (lf 53331750363153) (lf 3416479) (lf 827456))) (node (node (lf 11476885643) (lf 1466419) (lf 68725718605909) (lf 3277139)) (node (lf 17044108140563) (lf 68723839311925) (lf 196819561267238) (lf 13087408144)) (node (lf 10671579287) (lf 58829040082955) (lf 64329148555315) (lf 1335363)) (node (lf 90068884532266470469812234) (lf 12470512450370236071954) (lf 3391773) (lf 16107044931))) (node (node (lf 43432789794827) (lf 7852236853) (lf 139103053766869) (lf 3359083)) (node (lf 1261056275853262868) (lf 581699) (lf 1630362445917470762) (lf 13087473688)) (node (lf 123155772539024) (lf 7315529805) (lf 138554908639412) (lf 16912449571)) (node (lf 4094042157) (lf 14295916693) (lf 3309867) (lf 15369715802))))) (node (node (node (node (node (lf 1204359) (lf 15033213024) (lf 1204359) (lf 1204359)) (lf 11879686315) (lf 1777875) (lf 3457327)) (node (lf 43433863667727) (lf 12148170901) (lf 139103322218709) (lf 3178861)) (node (lf 17044376608779) (lf 1663171) (lf 129758144512170) (lf 128653061865496)) (node (lf 811043) (lf 14832771277) (lf 25233883224) (lf 13087653934))) (node (node (node (lf 4764917767) (lf 138554169589866) (lf 4764917767) (lf 4764917767)) (lf 96218744414351) (lf 14564368537) (lf 3277117)) (node (lf 11879456911) (lf 33539064487963) (lf 1843297) (lf 3375481)) (node (lf 102814874558611) (lf 5302198343) (lf 132507057873101) (lf 128653330300956)) (node (lf 335911) (lf 62127843434573) (lf 3129438) (lf 12483076154))) (node (node (lf 900812294652559497) (lf 62126769446953) (lf 120410684874907) (lf 3260743)) (node (lf 12013756563) (lf 1548349) (lf 893029) (lf 3441023)) (node (lf 10478020865789331144716) (lf 14564335817) (lf 1657386792527921200) (lf 128653464518686)) (node (lf 15637749897) (lf 132506252353737) (lf 3383707) (lf 16912449600))) (node (node (lf 9887797121270329483274) (lf 3959840787) (lf 53332555767837) (lf 3490139)) (node (lf 2080563219) (lf 103916399665309) (lf 860233) (lf 131951059927056)) (node (lf 10671595665) (lf 99740291233316286277107722) (lf 1666395641519685682) (lf 14631067738)) (node (lf 129205167055019) (lf 981901281160872082) (lf 3473695) (lf 16913031292)))) (node (node (node (node (lf 1335435) (lf 15033319520) (lf 1335435) (lf 1335435)) (lf 15906250925) (lf 1630359) (lf 3309875)) (node (lf 96216999387271) (lf 16443220149) (lf 139103322218653) (lf 3285391)) (node (lf 32437539397643) (lf 11953940565911115726914) (lf 68727060930667) (lf 86871887822876)) (node (lf 1859747) (lf 52232238784587) (lf 68727329366077) (lf 11677769774))) (node (node (lf 13355786375) (lf 96768768655502) (lf 123709622493337) (lf 3440961)) (node (lf 1204243) (lf 1414163272303001626) (lf 1585320401457315920) (lf 3473785)) (node (lf 120409073885339) (lf 109964519030918) (lf 139104396091597) (lf 10603487262)) (node (lf 92370185240710) (lf 62128917192783) (lf 3219847) (lf 12483182650))) (node (node (lf 5033287691) (lf 132503030849709) (lf 120960977551514) (lf 3359055)) (node (lf 15944596496403) (lf 68723839311931) (lf 1941733) (lf 83572547584016)) (node (lf 14832607389) (lf 14564270217) (lf 132507057856689) (lf 11677319203)) (node (lf 58827831877675) (lf 1080978823225868432) (lf 3457297) (lf 14631329882))) (node (node (lf 43431850270731) (lf 92487031319405306755432466) (lf 68725718556701) (lf 3375457)) (node (lf 10671562903) (lf 139100905971869) (lf 132506789159081) (lf 86871619387416)) (node (lf 15100797073) (lf 1053954476615417994) (lf 7852679253) (lf 1335397)) (node (lf 8633859947400709554314) (lf 7852433491) (lf 3195173) (lf 1876046)))) (node (node (node (node (lf 873787397950750854) (lf 16107044965) (lf 873787397950750854) (lf 873787397950750854)) (lf 26941189316623) (lf 53332287332377) (lf 3424567)) (node (lf 6420178585566483398790) (lf 20804157478) (lf 9298154428528259072156) (lf 3482023)) (node (lf 50029859659795) (lf 1679561) (lf 68726792478765) (lf 102265050841116)) (node (lf 1417385) (lf 43435743043599) (lf 1711436585662906428) (lf 11677876270))) (node (node (lf 11208417415) (lf 35737416622121) (lf 51133398212635) (lf 3178821)) (node (lf 5570224147) (lf 103916399648923) (lf 123709823844560) (lf 3375485)) (node (lf 120407194820747) (lf 7047028807) (lf 8855504637150434525356) (lf 10603724830)) (node (lf 3288670217) (lf 53331750395921) (lf 3293443) (lf 639040))) (node (node (lf 10403045515) (lf 132503030833297) (lf 53332555817037) (lf 3490127)) (node (lf 86321931657363) (lf 68723570860077) (lf 6644359207) (lf 95667175669776)) (node (lf 1288081172555055126) (lf 50033081294923) (lf 132506990543024) (lf 524323)) (node (lf 58827831861259) (lf 63227623530515) (lf 3375385) (lf 1876163))) (node (node (lf 43432789811215) (lf 1482805) (lf 123709890977997) (lf 3359079)) (node (lf 1253401) (lf 175926223011888) (lf 59930564976683) (lf 102264782405656)) (node (lf 15100747921) (lf 6241755211) (lf 8389566517) (lf 16107462768)) (node (lf 4094009387) (lf 6241820693) (lf 3162411) (lf 16912449614)))) (node (node (node (node (lf 1543626759) (lf 16912449637) (lf 1543626759) (lf 1543626759)) (lf 1360112928808026126) (lf 6510288921) (lf 3391803)) (node (lf 10035244958226898321416) (lf 12416614552) (lf 6510338079) (lf 3424627)) (node (lf 50031738707987) (lf 1876173) (lf 110016382146554406048989228) (lf 119857237147676)) (node (lf 1876141) (lf 12322848423588720590862) (lf 139104597409980) (lf 13087752250))) (node (node (lf 40133852274697) (lf 62125695688721) (lf 12765570287405265141786) (lf 3293509)) (node (lf 10403094675) (lf 103366643826858) (lf 125359560868002) (lf 3539325)) (node (lf 6862900449933387776138) (lf 14027399367) (lf 62129722695729) (lf 119857371365406)) (node (lf 15637749927) (lf 62127843385361) (lf 3449251) (lf 1876032))) (node (node (lf 13624369291) (lf 3959857203) (lf 51133398294557) (lf 3293523)) (node (lf 1677910035) (lf 35738221912093) (lf 196819158614054) (lf 9664315408)) (node (lf 10671579279) (lf 58829979639883) (lf 64329148424243) (lf 1597603)) (node (lf 102816082665643) (lf 14698586323) (lf 3490077) (lf 16107724912))) (node (node (lf 43433863536651) (lf 7852171285) (lf 121510733455517) (lf 3391851)) (node (lf 1261056275853262856) (lf 614467) (lf 1630362445917274154) (lf 10201186328)) (node (lf 1335331) (lf 7315628109) (lf 134705476960436) (lf 16912769148)) (node (lf 3288702989) (lf 14832836821) (lf 3326251) (lf 128657491050586))))) (node (node (node (node (node (lf 1335431) (lf 15369764960) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 1777863) (lf 3522863)) (node (lf 81605370723237347941498886) (lf 16443154611) (lf 123709890928797) (lf 3244397)) (node (lf 32437673631771) (lf 1728707) (lf 129758144315562) (lf 131951596797976)) (node (lf 1368227) (lf 15906513101) (lf 25233784920) (lf 11677581358))) (node (node (node (lf 4765048839) (lf 16107061360) (lf 4765048839) (lf 4765048839)) (lf 792729753094504590) (lf 15101272265) (lf 3350935)) (node (lf 14026940559) (lf 33539064422427) (lf 53332555800657) (lf 3408249)) (node (lf 120407060603027) (lf 5302181895) (lf 132507057873069) (lf 131951865233436)) (node (lf 385063) (lf 53331750412361) (lf 3162371) (lf 15369453626))) (node (node (lf 1138699) (lf 62125695639569) (lf 120960977617098) (lf 3424585)) (node (lf 14161240211) (lf 35738222026805) (lf 958565) (lf 3473791)) (node (lf 10478164998020038606860) (lf 15638077641) (lf 1657386792527724592) (lf 131951999451166)) (node (lf 8560118009301034123400) (lf 123709085524113) (lf 3178765) (lf 639043))) (node (node (lf 918828892453707914) (lf 7718002739) (lf 68725987057741) (lf 3244381)) (node (lf 2080563207) (lf 139100906021045) (lf 860201) (lf 9664610320)) (node (lf 15100797085) (lf 129207314784459) (lf 1666395090623021106) (lf 15033172003)) (node (lf 129204361715851) (lf 1744981) (lf 3490079) (lf 14630469710)))) (node (node (node (node (lf 1597579) (lf 138553498501216) (lf 1597579) (lf 1597579)) (lf 15906349229) (lf 118761350283414) (lf 3391797)) (node (lf 96217938927759) (lf 16443154581) (lf 139103053717661) (lf 3375473)) (node (lf 50029725442059) (lf 1646787) (lf 62129722712141) (lf 10469269532)) (node (lf 10773348927599370633250) (lf 44535523139599) (lf 68726792364093) (lf 15369355310))) (node (node (lf 10134610055) (lf 96218677297294) (lf 123709622395033) (lf 3473729)) (node (lf 1812111379) (lf 1414163272302936090) (lf 15101305049) (lf 3539321)) (node (lf 102815008776339) (lf 1646665) (lf 139104396091565) (lf 10940039198)) (node (lf 95668720124038) (lf 53331750412305) (lf 3227907) (lf 138550948364346))) (node (node (lf 2885902347) (lf 97318524493969) (lf 120410617757850) (lf 3408207)) (node (lf 29139004497941) (lf 33539064504349) (lf 2007269) (lf 85771570872336)) (node (lf 1302559) (lf 15638012041) (lf 132507057660081) (lf 11678277678)) (node (lf 32438747488267) (lf 1080987069898653840) (lf 3178773) (lf 15033983072))) (node (node (lf 17043571204103) (lf 102816485367955) (lf 68725718491165) (lf 3490145)) (node (lf 10268893319) (lf 851282596235411612) (lf 131957033566376) (lf 10200834072)) (node (lf 10537345169) (lf 8634058123378647646346) (lf 7852679221) (lf 15704342563)) (node (lf 8633913990596238000266) (lf 6241853525) (lf 3260709) (lf 15704342606)))) (node (node (node (node (lf 1105927) (lf 16108003440) (lf 1105927) (lf 1105927)) (lf 1360113478899417126) (lf 5973385241) (lf 3473719)) (node (lf 711647915559436422) (lf 20804157462) (lf 9298167940976408625308) (lf 3539313)) (node (lf 32437673615371) (lf 1745097) (lf 59930564993069) (lf 10469507100)) (node (lf 1482921) (lf 12322848423588720623686) (lf 1711436585126035516) (lf 138550143057966))) (node (node (lf 13356032135) (lf 26941189333009) (lf 12765570287955625001034) (lf 3195205)) (node (lf 3422773267) (lf 103916399583387) (lf 1859683) (lf 3391869)) (node (lf 120409073901723) (lf 5973352521) (lf 9298226494919463764140) (lf 10603749406)) (node (lf 7046832169) (lf 62127843418129) (lf 3326211) (lf 14630469696))) (node (node (lf 11476787339) (lf 132503030800529) (lf 68725987057755) (lf 3539279)) (node (lf 954862087519248530) (lf 68723570860061) (lf 196819561496646) (lf 102264245534736)) (node (lf 1288081172555055118) (lf 58829174317131) (lf 132506722107568) (lf 1335360)) (node (lf 90067113590792198824411146) (lf 63228026183699) (lf 3244315) (lf 15704342595))) (node (node (lf 43433863553039) (lf 4094074931) (lf 139103322218715) (lf 3424615)) (node (lf 13745439023113) (lf 21475369008) (lf 58830516477995) (lf 10201071640)) (node (lf 123155906789528) (lf 7315497035) (lf 112434676543674628493180980) (lf 933923)) (node (lf 3020251149) (lf 14832804051) (lf 3244331) (lf 123159932829786)))) (node (node (node (node (lf 2617368583) (lf 16913309820) (lf 2617368583) (lf 2617368583)) (lf 97318524510375) (lf 5973286937) (lf 3440955)) (node (lf 10035389073414974177288) (lf 12416516248) (lf 6376087631) (lf 3539315)) (node (lf 85232590957988797898440714) (lf 1876181) (lf 110016824868412175078228012) (lf 123155772080156)) (node (lf 1876149) (lf 12322848423038629232654) (lf 139104597278908) (lf 12482887738))) (node (node (lf 110510650499207) (lf 35737416605713) (lf 121510733439179) (lf 3342661)) (node (lf 12013707411) (lf 103366643826842) (lf 1876069) (lf 3359103)) (node (lf 8043492070650799079562) (lf 14564270279) (lf 62129722499121) (lf 123155906297886)) (node (lf 11879653513) (lf 62128917192721) (lf 3482023) (lf 15704342592))) (node (node (lf 13624500363) (lf 7717953587) (lf 51133398229021) (lf 3342675)) (node (lf 17044108140551) (lf 68723839311917) (lf 1908841) (lf 119856431841296)) (node (lf 10671546511) (lf 50033081278475) (lf 63228563054643) (lf 639011)) (node (lf 129204361732267) (lf 14295916691) (lf 3359007) (lf 933955))) (node (node (lf 25840603750407) (lf 11363716799950764785684) (lf 139103053766861) (lf 3441003)) (node (lf 7969822186296669536392) (lf 680003) (lf 1630361895557480490) (lf 119856968712216)) (node (lf 319523) (lf 14027432139) (lf 7852597337) (lf 102266258800686)) (node (lf 7315267629) (lf 16443449557) (lf 3359023) (lf 131956025983066))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20b611e82490f01 0x20b436a823b0db1 0xbec18084d6905f 0x5fc0c284d89063) (w 0x20d61a283209067 0x19d241bc82f0a91 0x1b042ef46758d82 0x20e635586028bbf)) (q (w 0x1c1a41dc6c10c51 0x18c241ec80b083a 0x20fe17b86318b86 0x18b4420c6ab0d51) (w 0x1aa435586909087 0x211612482f68d53 0xc82423c11b0f45 0x1b042ff48498856))) (q (q (w 0x213627085809097 0x213e2e286bf0b49 0x19b4428c6c10d7d 0x215625688538b4a) (w 0x17c242bc6c10c35 0xc340c7863d0cd6 0x216e355862c90b3 0x137442ec5bf0cf1)) (q (w 0x214642886a490bf 0x87417b883b0bfd 0x79415e48618476 0xc14184850290c7) (w 0x219e360868e90cb 0x170c2f448698d7e 0x18e4351868690d7 0x8ba28fc30d0a3e)))) (q (q (q (w 0x69c10b486d83ca 0x21c60e482c090df 0xbda439c84b0d1d 0x116439348758476) (w 0x1b242d248778ffe 0x16942e186ca8d93 0xb2c39345e98bd2 0x21ee08d815690f3)) (q (w 0xbda41bc4e1106d 0xb442c9487d8c52 0x1aa42a245758aea 0xcf419646a98b0e) (w 0x8ac02c850690ff 0x81c104859c9103 0x221642b86289107 0x1edc3dc84770f89))) (q (q (w 0x22262918550910f 0x1e62445c5230a05 0x1ad2446c7c505d6 0x19c4337488f8b8a) (w 0x194e34a86529123 0x185232ac6710ca9 0x1ae431548938b7a 0x4ac00a48958d6e)) (q (w 0x1ae430e412b824e 0x1d4c09587a0912f 0x1d9400a48998f3a 0x494094889b8f9a) (w 0x52094c899025a 0x5244cc77d0fca 0x5244ec7b30eae 0x5244fc7690f9e))))) (q (q (q (q (w 0x1692450c79d0ea6 0x121419046c58d8a 0x109442448a38912 0x21262df8604884b) (w 0x4f2452c62f0436 0x52453c00f0026 0x111a454c131026a 0x1fea455c305060e)) (q (w 0x1842456c8070932 0x210c2c248af8d82 0x22ce45786289163 0x133c2cd48b58532) (w 0x224c2f148b7899a 0x181434a86c68bc7 0x22e610d86058b4a 0xc82303c5c30c0d))) (q (q (w 0x1ae435b48bb88fe 0x179e2e085e6917b 0x17062e0866f0955 0x17bc13685b30c15) (w 0x19be31a830c8c17 0x22fe26684cf0b39 0x1df640f877d0341 0x16e60c785b90be5)) (q (w 0x1e1a2f9c13702c1 0x4bc44d48c18122 0x52461c1370266 0x1932462c133025e) (w 0x198a463c66d0d82 0x194c2f248c98d72 0x20e641c86149197 0x128c39848cd8436)))) (q (q (q (w 0xb2c39548cf8f0e 0x20ec35f48d1859a 0xb8435fc5a505ea 0x1ca416587ac9077) (w 0x1c4c170879691a7 0x1c94170882491ab 0x236627084da91af 0x1d3e3a787850029)) (q (w 0x236e3e487610029 0x1d2446ec4b90e89 0x238625c880891bf 0x155a471c1e30455) (w 0xd1c278487f90fe 0x562472c5550aa6 0xd2c2ab48e78bd2 0x16fc34948e9868a))) (q (q (w 0x203c23087f691d7 0x13842a148ed8e3e 0x19ee360867a91df 0x65c14e48f18d4a) (w 0x8e417b429d853e 0x8e445282f6853f 0xc8c1e8840e914b 0x23d6355869c91e7)) (q (w 0x8a41c382090a6d 0x202c3c585570aa6 0x137c27081a3034e 0x1a943098583052a) (w 0x1a6434d85c50b76 0x202425c88070ac6 0x103a47bc80f0ad6 0x1b0434c48f98822)))))) (q (q (q (q (q (w 0x154a47dc6290d83 0xe041b648fd8a16 0x2406225844f11ff 0xc1c20749038fce) (w 0x12643f349058606 0x225417949078936 0xb84485c5951213 0x2292487c46b121b)) (q (w 0x19ec35a4911834e 0x1a6c35c86129227 0x16544478698922b 0x223e13382d70ac6) (w 0x22ac2278123092d 0xc1418383110626 0x125e35285868627 0x113c225805711fd))) (q (q (w 0xf443cf81370586 0x158c2b0825b04ce 0x3c400a48ff8f92 0x133429b491781e6) (w 0xa0414482be9233 0x164445e86a69237 0xbcc44282ac923b 0x87441c8294923f)) (q (w 0x7b241cc26703a2 0xafc1618921840e 0xb0c02b89209247 0x127c3fb4921857e) (w 0x248409b89258fd2 0x1ac42d349278ed2 0x63c00085eb1253 0x24b60e581d31257)))) (q (q (q (w 0x1fa2497c9110f71 0x249c498c73f0946 0x1a440688390f46 0x1612493c25b0422) (w 0xc3420a89338ada 0x3a40e984ff06b6 0x18d42d585d30002 0x19142d485ad0b66)) (q (w 0x9419486410c86 0x137426182fb066a 0x185433b829909b2 0x16ec2de86a50cfa) (w 0x17fc30086030b8a 0x3a625c849d0936 0x4dc461808b0dbd 0x12643cf82c30e76))) (q (q (w 0x24b21adc49d0936 0x84439b8095002e 0x60c161805502ba 0x1e643f581c904b6) (w 0xd6c04d88a5046e 0x3a410e821b0392 0x1a441c826904be 0x127424d825b0306)) (q (w 0x256493849b0fe6 0x2024074c49b0fdd 0x161204ac095046f 0x23dc406435b883a) (w 0x16f4301821b0462 0x1a404a82950c2a 0x15ac25c88fe8b5b 0x1a6c3fa87f30fce))))) (q (q (q (q (w 0x126c24c86130b76 0x3a404a82950b5a 0x15ac2b140e98b5a 0x3a43a588df0e92) (w 0x16ec34d85ad093a 0x25604a82950c26 0x3a624d849d0e75 0x24c22d6c6b90d35)) (q (w 0xf8c48045b381d2 0x24c3fb889f0262 0x1fa43c5849f0122 0xf8c48145d38f9e) (w 0x1e1c04988db0262 0xc4c322c8c10fce 0x174c24c849b0fce 0x25604a87378b66))) (q (q (w 0x23062b18915052d 0x25604a81a70e6d 0x191639d87c90c89 0x239bc56b0e95) (w 0x159247bc5a90b4e 0x8140f748ff8ad6 0x8ba481c22f045a 0x240c493c1870312)) (q (w 0xbcc44282ae9207 0x243c38d4885859a 0x243e2b5849b0f6a 0x203449ac49b0fe5) (w 0x1fd424d880e926f 0x24ee09b844a9273 0x99c1e884510f46 0x1adc2b185610b2a)))) (q (q (q (w 0x18ac2e285bb0d32 0x12e417082f30c52 0x243c40487b90e3e 0x230249ec9370ad6) (w 0x1e8c49fc4b904ce 0x24fc3cf49419012 0xb044a0849b0fde 0x534240836d00be)) (q (w 0x364205844b089e 0x15ac49e812302c2 0x17c227493d926e 0xc4c49e8938927f) (w 0x241c4924095812a 0x13fa04ac095120f 0xb140e485951226 0x21c2489c2bf0586))) (q (q (w 0x19fc2ca84ff058a 0x1a742e285bd0d6a 0x244c12d85630d32 0x112c227845106a6) (w 0x21c620885848cff 0x1ee2489c1a70531 0x24c2492c23105ee 0x25604a80e9012a)) (q (w 0x87249ec2670561 0x170c3114941834e 0x188e2b585948b87 0x250e23582d70b29) (w 0x1c6c0b1835b0df9 0x1ad449c856b1286 0x126c30d85c50d4a 0xb343da494581d2))))))) (q (q (q (q (q (q (w 0x252624d8939128f 0x252e205893f0029 0x99c4a289490555 0x59448749458392) (w 0x24e43cf81e50132 0x1400580f102c2 0x3a44a2849b012a 0x1bf40b1890e9293)) (q (w 0x1714352890f86b6 0x1e1c0d3821d0bfe 0x5449c80930ad6 0x126c0b0806900ae) (w 0x3a418981890392 0x3cc4a5494d9292 0xc4c0c48949129a 0x4dc3cf494981d2))) (q (q (w 0x2514074849b1292 0x252606c8160928b 0x126c24c89450fcd 0x69c26e4945926a) (w 0x63426484bc9297 0x16ec353890e897b 0x112c22885910d6e 0x15ac282850b07c6)) (q (w 0xc4c25e89390936 0x24d404a894501d2 0x86c11c87b4921f 0x126c35a85c50bfe) (w 0xb044a3879e929b 0x69c4a68593058a 0x22c04986dd0f0e 0x142c034890f002a)))) (q (q (q (w 0x15ac3b083690a0a 0x12f428489390936 0x2544a280e90626 0x1d8448b8161126a) (w 0x12f428483690936 0x3a41898095128a 0xab442b86b48627 0x1c6c13382d71286)) (q (w 0x40409b81230f3e 0x126c49c856b0626 0x3a6483893501d2 0x1e8a189c5bf0c2d) (w 0x243e12d82670586 0x24d602d805d0a11 0x24e62c184d30529 0x1a94309869d0ac6))) (q (q (w 0x187c2e285bb0b7a 0x99c156861b0c3a 0x20324a1c0e9101a 0xb5c4a189458ad6) (w 0x4dc09187a30e3e 0x40448380e9101e 0x1e2a4a1c0e91262 0x22c04986e1125e)) (q (w 0x1a422783e3113e 0x250c3f484a30e7e 0x155a497c0e9120e 0xc8c1cc83a1124a) (w 0x137c270840f1016 0x18ac353858310e2 0x1adc2e285bb0c9a 0x114421f85910d6a))))) (q (q (q (q (w 0x245c407894500d2 0x1fa4251873f0ed2 0x24bc1a980e90f9e 0x243c4064871920e) (w 0xa5448a8564921f 0x24c3c581a7121e 0x112c1e883e3113e 0x2514285850110e2)) (q (w 0x128c39f880d101e 0x25448389430fd2 0x154a438c92f01d2 0x13843c5880b0442) (w 0x180c2c1821d09be 0x18542e285bd0d4a 0x24560e480690c22 0x171431482f30f71))) (q (q (w 0x1e2c162821d0bfe 0x99c3d181e5057e 0x1a448a829504b6 0x250c406880f128a) (w 0x25443885050392 0x245607487cf097a 0x154c2aa83470795 0xe6426a8562924b)) (q (w 0x1a942e2864d0d32 0x202c1d884e10b06 0x1b843d18267124a 0x1e2c04781e50442) (w 0x21c42828915034e 0x1a4497835306ce 0x12f4406880f128a 0x241c3f484a30e7e)))) (q (q (q (w 0x135607480950f9e 0x21c602b80590a11 0x1f3c04a84bd09aa 0x102c0b044d581d2) (w 0x24be0748930922b 0x241c498c40b089d 0x250c26a892f02c2 0x25141b48916928b)) (q (w 0x250c26a892f02c2 0x3a43e78769120e 0x21cc10d4095812a 0xefc0d3854b01d3) (w 0x24c36e8787047a 0x1356034849b0116 0x8ec17b88b30529 0x152e3c381a70f6a))) (q (q (w 0x16fc31788450f69 0x1b741df85430d26 0x1e7c133854b011e 0xf8c22585990582) (w 0x1fc427084d511b6 0x126c282850b0a46 0x152e16587b489ab 0x1a3c2e2861b0556)) (q (w 0x9243da48738936 0x13841df88730a92 0x1e7c49282670fe2 0x23c0f282210dba) (w 0x125a492c1c90936 0x10743f885c509c2 0x87437e85550bfe 0x69c0b480a5014e)))))) (q (q (q (q (q (w 0x1c6c49287870132 0x236c1f1844b0906 0x1a424d8937012a 0x13842c349258392) (w 0x69c45287b4925f 0x22c04986dd0f0e 0x1a426a8501124a 0x126c3b0891702c2)) (q (w 0xda418284bd012a 0x141226ac93706ce 0xec447748a58a46 0x249628585231016) (w 0xec42e2864d0731 0x148c492880b0d1e 0x1524433864c9287 0xec427082490732))) (q (q (w 0xcf44a185511016 0x10ac20783230682 0x11ec241832102f6 0x24c44f83e30896) (w 0x1b843dc89110f16 0x201c1b38353012a 0x245c0b080690fd2 0x135418283690ed2)) (q (w 0x10ae2df862e82f7 0x15540e488611015 0x8ec46648618a0a 0x148c487880b052a) (w 0x1e2c0d388610a02 0x23c05280a70f72 0x245c0b0806902f6 0x2541b484d50ed2)))) (q (q (q (w 0x2964838305097a 0xac40d181c9045d 0x5ee308861b052a 0x1ee426ac2cb123d) (w 0x186e3d1871f04ce 0x203408081370246 0x23362d980a510c3 0x1e2a48fc4e10a89)) (q (w 0x99c0bd8295034e 0x10ac34949438c22 0x1a4e46689068857 0x23362b482c50b3d) (w 0xe41a681bf0089 0x13543da4045880e 0x6fe3cf871b04ce 0x241c49b81370246))) (q (q (w 0x294349849b0202 0x148c2cd40a58b66 0x251613384d48d27 0x22ea4a3c2670acd) (w 0x253622388bb88f6 0xcac4a7c8a9089d 0x21cc2a149518812 0x1b742708267077e)) (q (w 0x1fa438d87f10f3e 0x2494433894290e7 0x21cc24d86e10f46 0xd3401c821f0156) (w 0x7ac00a840f068a 0x4dc098815b00ce 0x24dc2278101026a 0x14ac28581c90906))))) (q (q (q (q (w 0x133419089510a46 0x25423f847b0a06 0x241c25e85090312 0x110448a4067814a) (w 0x1f3c24d87c88157 0x241c055806690cf 0x126c30d406790ce 0x48c09b8101126e)) (q (w 0x241c0528067089a 0x40409b8123037e 0x29449b8067089a 0x65c1394067920e) (w 0x7ac1a882bf09de 0x22c0498029079e 0xf742cc80150642 0x14a4204840507c6))) (q (q (w 0x15c266852b0a46 0x140c227844d0312 0x19c25e815d0a12 0x241c052809510ce) (w 0x15f444140678b66 0xffc2be40a58336 0xbcc4598296837f 0x120c095844a879f)) (q (w 0x1094075840e8257 0x137c1a844ef8026 0x186e0d3883886a3 0x9ca41cc0a503d9) (w 0x2484160887385ce 0x24562b4859e9167 0x4e4225492588a2 0x1a0634a86809287)))) (q (q (q (w 0x74449e84ff0c42 0x166a310c80d0f46 0x8aa4a9c5a1051a 0x8aa4aac2070416) (w 0x25660d689578376 0x8bc0dd80350359 0xa1c2be41bb8456 0x1da424c876492b7)) (q (w 0x240c02d822e8ecb 0xa54189867892bb 0x25743c5431389ba 0x25860d181a712bf) (w 0x201c4b1c9510641 0x258a3b4c3030ed2 0x1da424d87610fda 0x241c223847b08fe))) (q (q (w 0x102418185b3012a 0x166c146857c8ec3 0xc6c3b4c3830b42 0x241c1b687ed0886) (w 0x258e02e8067012a 0xdbc18d83810ed1 0xdbe0338095115a 0x1d843b4c49b12c5)) (q (w 0x16cc20681610606 0xdc310895e915b 0x2024406889f0972 0xdbc09888ad026e) (w 0x4043b0835300ba 0x19c181840d02c2 0x21842d946218b66 0x218613382ac8ec3)))))))) (q (q (q (q (q (q (q (w 0x1741b787690ec1 0x6e400d892c86df 0x13fc26e827d019a 0x3ec07e835b0b0e) (w 0x1754352867d0cf2 0x185c2e285bb0b7e 0x69c14c86110c26 0x1bf43c384b9083a)) (q (w 0x1fbc3af87c70fd6 0x241c095871b126e 0xd4c03380950936 0x6ec076840b01b2) (w 0x3cc078801500be 0x6e2d9836f02c2 0x16743d188730585 0x13e427f850b03a2))) (q (q (w 0x184c2b485bb0cfa 0x1e2c25c82971182 0x6c404880d121e 0x25400a805f0376) (w 0x3c406c835300ce 0xdbc2d9816101e6 0x33635c867c8037 0x74414c84ff0c26)) (q (w 0x12e43a78753034e 0x1dc43bc89270586 0x6c00681890316 0x58406c80f101e6) (w 0x16cc033835306de 0x4ae49881608037 0x6e644f849b11b5 0x15bc27381cd031d)))) (q (q (q (w 0xd6c2c3893d0bd6 0x1904352861d0b52 0x184c19485c50b76 0x68c14a83130c22) (w 0x1bf4197834d0072 0x11fc20884250642 0x5c223840f07fa 0x1fb43f587c70ebe)) (q (w 0x9f6133849b0972 0x16f430f854b0559 0x9f41e885670d3a 0x1e7c38d84b904ce) (w 0x19c04a849b0fde 0x48c09b8101126e 0x4d409881b901e6 0x6c48385b30256))) (q (q (w 0x15a42ce41b98c42 0x13e42b182c50a16 0x187433e869b055a 0xc4c30983930b76) (w 0x12e41338961052a 0x6e440487e90f46 0x24dc0958101026e 0x19c04a801b120e)) (q (w 0x14d200dc8670b66 0x170c15541b98a9e 0x324480890684fb 0x2c10880671246) (w 0x126c3cf80130022 0x4c446187a08627 0x142d984990626 0x185442d82f28627))))) (q (q (q (q (w 0x243c16282950f72 0xc4c3d188c50582 0x4c0088005034e 0x126c3d143138b66) (w 0x4dc161435b8f3e 0x16cc0c587650ea6 0xd6c09b88b286df 0x16cc0338095120e)) (q (w 0x24021adc36f0036 0xdbe009800b00ce 0xc4e108831306b5 0x20822dfc1c903a2) (w 0x16fc11b46178aae 0xf8c1b745bf80ce 0x187e30d880c86df 0x187c24c861b1001))) (q (q (w 0x1ff230fc01b00d2 0xdbc30f88090932 0x1264400436f80ce 0x16ec30e893d101a) (w 0x40409889410c02 0x6c03485b306de 0x1682189c3130b7e 0x824052836f8802)) (q (w 0x7b40ce82071106 0x25400580110626 0x9ca04ac21100ce 0x7b409b89210336) (w 0x2960c4805703e2 0xc4e1828307089d 0x1a411b861b126d 0x6c48380a506b6)))) (q (q (q (w 0x25410880670b66 0x2963588658812b 0xc341ec82378c6a 0x126424d864486b7) (w 0x53c03380950ba6 0x192200dc01b0b66 0x15ac3fa40678d62 0x16ce2ab87c0812b)) (q (w 0x16fe3c982390dc9 0x16fa2e9c2110476 0x14342cb45bf905e 0x158c48e89388c3f) (w 0x12f4282856b0a16 0xf8c22584510f86 0x1ed400a849f0f6e 0x1ecc049815d0122))) (q (q (w 0x188634c86110eae 0x113406381351139 0x15443e04645888e 0x196617882be8c93) (w 0x1cd43db844502c1 0x137233cc4a3093e 0x19f433b84ff0726 0x180430185bb0b7a)) (q (w 0xe4e25c81d1043a 0x3a641780e9106d 0x19da300c50d0a8d 0x11d419046038d56) (w 0x19f616b87168cef 0x111a34ec475088d 0xd401b840f095e 0x1cd43dc87b7129e)))))) (q (q (q (q (q (w 0x1ed4251849b093e 0x1ed23a9c7570f66 0x2aa3b0c7b7093e 0x191444e81af0122) (w 0xf8c25187350eae 0x1d4c3da849f0f6e 0x15a42cf87c48ecb 0xab42b282c505ae)) (q (w 0x184c2dd861d0d36 0x1e6438b8267052a 0x2ac08081370246 0x1f0c3b280310256) (w 0x128c24f87350f6e 0x1d4c1e881a30f6a 0xdc45481608257 0x6ba34dc7b30eae))) (q (q (w 0x103434d475392b2 0x128c24f87350f6e 0x14e4282440d8f6a 0x112c43f84bd08ee) (w 0x894111819506da 0x6bc0d683150682 0x16400a83e3065a 0x1ee43db8131006e)) (q (w 0x128c24d849f0e6a 0x103402c87b5002a 0x1d5c3de87b3006e 0x128c3da41af8256) (w 0x103c257844a8447 0x1ee43db83e30262 0x245c3da849b093e 0x16400a82230e6a)))) (q (q (q (w 0x6bc09587570f66 0x1a6e0988160881b 0x5420689170ec2 0x1cd23b2c7b30eae) (w 0x1d963b282238446 0x4ac3b2805f0ea5 0x1922206c757081a 0x1a942c3892f09be)) (q (w 0xc8430883830b8a 0x108c21384b3052a 0x1e6420782670822 0x5843e18137088a) (w 0x127c39a87b90f6e 0xd43da84a30936 0x4ac0d7840d0062 0x4ae3de87b30346))) (q (q (w 0x69c03b83930f7d 0xc843c083670f6a 0x1141a68423045a 0x4ac3de8039081e) (w 0x1b64454816b0f86 0x6c3ab87b302da 0x1160b081370f32 0x72403b822f0f01)) (q (w 0x1874328893d0732 0x184c30a85bb0b7a 0x5120d7c7c30256 0x18c16980a301ee) (w 0x169c2d485eb031e 0x193c1cc806d0002 0x68430e82750b76 0x9442e585d9127a))))) (q (q (q (q (w 0x17140e481df0462 0x1e040bd822f045a 0xa5c0d281a701ba 0xf341b681af052a) (w 0x1ed425a83a106fe 0x114191832b080e 0x1bdc00b879904ce 0x110c09b86d90e2e)) (q (w 0x5ac080805d1152 0x1ecc0b0816d02ce 0x1ec43aa87570f7a 0x6c1a9812b0f76) (w 0x1163b082230f86 0x11602286790f69 0x15442aa81c109e1 0x108c213832080db))) (q (q (w 0x10fc0d7c40f02f7 0xd3628586488447 0x1adc1cc85910762 0x1a9c2e285bb0c9a) (w 0xb0c3cc43938d4a 0x1714310825b04ce 0x142c28085910d6a 0x160c27087c10aa2)) (q (w 0x1b6404c856b0726 0x5b4228888706da 0x112c18a833d0682 0x102401988a9065a) (w 0xd4c3ab87b30646 0x1cd4022805900d2 0x1edc24d87b90946 0xe4e3da87c3093e)))) (q (q (q (w 0x112a111c3810445 0x1f021ccc22302ba 0x1e041e281a701d2 0xdfc05380930642) (w 0xf8c25a889d0742 0x88c1cc840507ba 0x1cd43dc87b70726 0x1ed4251849b093e)) (q (w 0x1ecc022806900b2 0x57401c40458f7a 0xd2425187350c8a 0xc8425a844d0f6a) (w 0x4ac3de87b302f6 0x1dc30d4059808a 0x4dc3cc89030f02 0x1cd43df815d026a))) (q (q (w 0xf0c25185030db2 0x113425e87b5070e 0x4ac3d98405096a 0x1141ee80590f86) (w 0x1d8400d8045088e 0x137c270834c80b3 0x1a9435a85830b22 0x7944a08780814f)) (q (w 0x1efc3cc85090392 0x15842b284b904ce 0x29c2e285ff0d32 0x12f403484b10ad6) (w 0x6bc1e880ab0f86 0x1ee43db888708ea 0x128c24d849f0e6a 0x1143de87b30f6a))))))) (q (q (q (q (q (q (w 0x19da02cc05908a2 0x1edc4a880a788e6 0x1ecc251849f0e6a 0x16402287570f7a) (w 0x101c25a40e98f6a 0x111a074c05901d2 0x1d8402c80450812 0x11600d80e90962)) (q (w 0x113a02cc4b90f7d 0x3cc45480e986d2 0x127c39a87b7122e 0x102c3ab87b30946) (w 0x1e62095c7b5008a 0x15ac33f8717111e 0x114444384790886 0x6c25280450816))) (q (q (w 0x113c3db87c30972 0x1edc07988a90896 0x1ed4251849f0e6a 0x1d5c3d9812b0f7e) (w 0x13f2022c0450816 0x1bc400a412b8d02 0x127c3fd41af8df6 0x24a431a42238fda)) (q (w 0x24aa1a4c30d0002 0x52132c25d04ca 0x127c46d41918322 0xf14190434d9136) (w 0x1bf424f86fe8727 0xffe1ff859a8733 0x63a203c4770b3d 0xe04225440d8c16)))) (q (q (q (w 0x1ae42f045a7889e 0x169442885848b53 0x12a22dec56b0b77 0x232436145c590a6) (w 0x10de2d284370bc3 0xd561aa835f0691 0x112c223805d06d9 0xd7e17082f280bb)) (q (w 0xf322ffc8b105e5 0xc6c18b84b502e6 0x14de1c485368c17 0xaa627f82a90acd) (w 0x552308c50d09f1 0x16a433146138236 0x10bc21683208b53 0x8c426f8556885b))) (q (q (w 0xe4a217c2f70b0e 0x42421d43938782 0x83429b461586ba 0xaf230dc5570aa2) (w 0x55230ec287051a 0x255c1174621820e 0x191629485028c6b 0x150a324c2c50581)) (q (w 0xe9c256464d875a 0x194636185a48c9f 0x1b0a331c4570b89 0x19de2d286b70d72) (w 0x18fc18646798b22 0x19fe35a85928c7f 0xac434cc5c30d95 0x18cc30c46b78b4a))))) (q (q (q (q (w 0x169414b86cb0c33 0xe241c384b48c67 0x1bc643485a48d87 0xc323a9c4e109ad) (w 0x235417946398c72 0xac608d82b08eaf 0x10ea34ec3670d39 0x18f418647618236)) (q (w 0x147e0ff851e8c7b 0x199211bc2370619 0x1a642d246658ce2 0x140c02f836a8d33) (w 0x1a6415647658a0a 0x16942f084388d33 0x1da603a81568bc3 0xe7441bc0750da9))) (q (q (w 0x12f2428c3a10792 0x133c2be44bd8612 0x9ce0c582728afb 0x7aa1f2c30707c9) (w 0x6240f741eb8312 0x7b60c481ec83df 0x6b21b5c30506d5 0xc0c19641ad830e)) (q (w 0x15ee267857a865b 0x7c2138c18b04e1 0x133429a41f18312 0xdb6182836c8a6b) (w 0x14ca29cc4cd0a71 0x132c2784533899a 0x6fe26781be89e3 0x762429c4cf12b5)))) (q (q (q (w 0x131c2bb41d98302 0xd9617e83648aef 0x76a1b1c2fd06c5 0x60c13641db8302) (w 0x1486262852084db 0xf6228ec4c50a39 0xbfc1ed43d985fe 0x75e0c081d687b7)) (q (w 0x12ea194c2fb0651 0x13340dc44bb830a 0x184e25086128373 0x182a0ddc9270375) (w 0x604496460b890e 0xd5617e835490b7 0x21fa24cc4990cc5 0x62441c43038606))) (q (q (w 0x16d62da80008cc7 0x22dbc5b70001 0x16bc00045ab8b56 0x62d880008b5f) (w 0x63a2d8c5eb031d 0x17bc0c745eb8bda 0x63e2f8818e8bdb 0xc3213fc60f04fd)) (q (w 0x18ec18645ef8c6e 0xcee323833a861b 0x16922f8c6cb0b49 0x1ae42ed45a58d8e) (w 0x9fe35c827e8bb7 0x173219dc6ab0675 0x19c42ee45cd8d2a 0x183e35886408bbb)))))) (q (q (q (q (q (w 0x16aa2fac6b10be9 0x1acc2f545ab8d66 0x17be35985ee8bd7 0x18e22d7c6a30b5d) (w 0x1a342fc46378d46 0x634680008bf3 0xc322f6c68d0bd9 0x19ac32e430d8d1a)) (q (w 0x18ee33586688c73 0x18f22dac66b0b69 0x189c2fe463d8cd6 0x16de31385b68bfb) (w 0x520c3c1870029 0x63400a41938326 0x5f60be8014831b 0x520c4c1890029))) (q (q (w 0x1d6c00a418b8316 0x19063b680148c4f 0x52323c72f0029 0x1dd400a465d8ef2) (w 0x19ae38880148cd3 0x52338c7710029 0x1c0d040158da6 0x3600681a0800f)) (q (w 0x682008c0110341 0xc0425d41a18eba 0xfe442944bb8982 0x636184818c8d1b) (w 0x189a0bec75902f9 0x1f4c32042f985f2 0x6863ea81a08c4f 0x191a0dcc3870371)))) (q (q (q (w 0x1f8432e46418e72 0x19763ee86688c8f 0x19c2334c7190cd5 0x1b6c00a466b8fb2) (w 0x6542788556802b 0x1b4338c919041a 0x34003818a8d2b 0x1aae08884d48d47)) (q (w 0x2162358c2cb05e5 0x7b2359c4e509ce 0x81c0f6405b80b6 0x31c35cc2c3057e) (w 0x213c31446c78016 0x1b4e37885468d97 0x1b2388c5b50c19 0x83448c472f8a5a))) (q (q (w 0x14d23adc5510aae 0x16e23aec59f041e 0x20dc1cd476d85be 0x151a3b8c3a10792) (w 0x16dc339477591d6 0x1de636582f68ce7 0x137c17b88430b0d 0x20de2aa85510462)) (q (w 0x3400880070e9d 0x214e28686d29073 0x111a433c3d10895 0x179c0aa486986fe) (w 0xc9c1ce48738d92 0xf5c1aa407180e2 0x127c21c843b10ff 0x235433b85949107))))) (q (q (q (q (w 0x1e043188756911f 0x1e4c27085830d5e 0x1e5c3ca856b090e 0x1e143c78321090a) (w 0x164444a835e9153 0x22a403687810a16 0x121c38984510962 0x12143cb87950ad6)) (q (w 0x22563c2878f0642 0x1552454c6cb05e5 0xfe42cf48ad8a16 0x142c2d088d49163) (w 0xbcc2a182c50c16 0x138442786290d1e 0xc8425a83a10f02 0x1e4c44a87850f1e))) (q (q (w 0x230601881869167 0x1e3c19084231165 0x17a40ab48c58f0a 0x1cc438980750212) (w 0x1a22480c16b02e2 0x804481c51d0c7a 0x59c3b88730920f 0xd7c038871306aa)) (q (w 0x213c36486290caa 0xf5c3a6878d0f02 0x12d41d083c90daa 0x1e5444a878707ce) (w 0x243e3c2878f0642 0x160c3c884d109f1 0xe5c2b4850b0a46 0xb141aa859f0b42)))) (q (q (q (w 0x33432a82f300e2 0x194436486290d4a 0x1e344878797109e 0x1b543c083d70e9a) (w 0xf9c25a83a10792 0xc843ca88950f0e 0x1b12487c7850f1e 0x107c27283250676)) (q (w 0x2404379890f007a 0x12d41e486d50742 0x1cc201ec8950f0e 0x15840b384d110a2) (w 0x16242b588d50b06 0x158425c87908677 0x167c2d085690a46 0xbcc162833b0f2e))) (q (q (w 0x18a435285ad0caa 0xf442786510d92 0x22543c384b50f02 0xc8446284230f2a) (w 0x184201ec7850f1e 0x15ac25c884d11e2 0x1dc446587688677 0x22a23b8c3c90daa)) (q (w 0x1c4c3c0877f0596 0x1dc43988167026e 0x111c22583530202 0x22cc25a878707ba) (w 0x22543c2878f0642 0xc84211803d0f12 0x1e1a01ec7850f1e 0x1dfa3b8c789093e))))))))) (q (q (q (q (q (q (q (q (w 0x4dc3898781128a 0x213608088cf02ce 0x214627780ef0e9d 0x1e543b8884d0895) (w 0xc8401e877107ba 0xf644a87850f1e 0x2162426c56b0f2d 0x1d3a28cc51b0a32)) (q (w 0x17fa44ac1350262 0x1bc42a148b3859a 0x1d763ae859a8de3 0x7aa462c353088d) (w 0x10ac2a448cb856e 0x20bc17b442b85ee 0xa342d048f18f02 0x243e146857c9203))) (q (q (w 0xafa478c17311e1 0x243c2d0491784b6 0xe04281490f8b36 0x13e40fc8520923b) (w 0x20e63c788389243 0x10da491c23707b5 0x12e427c443786ba 0x142c291879106ba)) (q (w 0xb141798780924f 0x24b622885a11253 0x123e24784910641 0xffa248c5b90d15) (w 0x95441c43ff87fa 0xffc487425584ae 0xffe275858284af 0x21f2345c50d0b21)))) (q (q (q (w 0x1bcc0b78781105e 0x12b422c841d0e26 0x1b24448884f0956 0x12f43b24839875a) (w 0x1654100851c8ecb 0x74441451d8b22 0x1cc4084887302ae 0x1b540b781690e26)) (q (w 0x1d343c684ab075e 0x1064209841d0de6 0x1b2444886650bce 0x249c3cb48838b8a) (w 0x24b43cb492788ae 0x18c4066892708ae 0x1e4c44185f10ca2 0x196c1ed48399072))) (q (q (w 0xd0419e855087b7 0x15541a385529107 0x20e641c8794868f 0x15442a982550795) (w 0x137c48783170636 0x166c2b4828d0b02 0xe0c1b642558b42 0x166c1fc890e851b)) (q (w 0x18dc33384708797 0x158405d83d88ccf 0x1341b249278ac6 0x1e521b2c39d072e) (w 0xfc01c439d8b7a 0x2254079808b0656 0x13740ab81a30e62 0xebc1c5838f0daa))))) (q (q (q (q (w 0xd4c2268101095a 0xf7419084b909f2 0x148c296879100ba 0x1e3c3c282550a16) (w 0x17c44358451094a 0x33436288410c06 0x1e5c36488910ca2 0xfe41c8789073a)) (q (w 0xfc3c983ad0959 0xfe3ca86c91122 0x12e41b284d10b05 0x1e3431b864b094e) (w 0x119c20c84130f06 0x210432a89270ad6 0x29436286c911ea 0x1e34233856b0cde))) (q (q (w 0x22e20984190f06 0x150c2a4837d0a3d 0x232c225425589c2 0x14141fc820706d2) (w 0x1a4c48785a10a06 0x13cc12a87930a46 0x1e5c22887830f1a 0x24a42cf4365897a)) (q (w 0x19bc05289270ad2 0xe7625c87830f1a 0x13461be837509f1 0x23d42f886310739) (w 0x12e426887910d8a 0x33447583650f22 0x22c3cb86510b4a 0x106441c878908a2)))) (q (q (q (w 0x1e5401f84a70826 0x1472045c5c5007f 0x12aa1b2c63d0d12 0x1e3427983650746) (w 0x14ec20984190f06 0x8dc49343658ad6 0x1e4425c8513046f 0x22f4448859106ca)) (q (w 0x1b1432886c911ea 0x1e0c3c687950ad6 0x20e401f84130832 0x81c0f543658116) (w 0xe7622585a1056e 0x22ec4418851081d 0xe763c78785073a 0xe741ee843f121d))) (q (q (w 0x140c282836706d2 0x13e21cec523097a 0x14762d883570a2e 0x13fc28b804b03ad) (w 0xe8c1ab839b09f2 0x99c32d85f9061a 0x1e0c3c68563124e 0x147628e866e8a2f)) (q (w 0x1d3c134804711ed 0x36407580ef0c66 0x243a28fc74d0f06 0x13e4161850b0882) (w 0x1dfc02383610cc6 0x96c134826711ee 0x103c1e883dd0ace 0xc9c0d2851d0a3e)))))) (q (q (q (q (q (w 0x15bc26b84d90646 0x195425c85170afe 0x1b2430188f5019a 0xe743c886c50ca2) (w 0x1e0c3c6878f0f2a 0x104c20c84110e9a 0x1e24045841d0de6 0x22e1b287971072)) (q (w 0x1b221b2c56b0d15 0xeb401f839d8b82 0xafa01fc08b0f26 0xa0c139408b825a) (w 0x147616182c10a2f 0xd161a2834b1111 0x15621a5c2cd0d7d 0x324363451f8a16))) (q (q (w 0x17063ab87808ab3 0x14e22fcc241031d 0x23c42e041e183c2 0x14240f085028b83) (w 0x192e20885bc83c3 0x12d41e283c10079 0x198c2e087928cc7 0x1e2c2f886310c96)) (q (w 0x17063cb8795007e 0x17042288479111d 0x15ac3c0803f0f16 0x147a325c7970f2a) (w 0x160c2c8823109be 0x18c442088bd05ee 0x12c42f886c50ca2 0x1e542b5803f0f16)))) (q (q (q (w 0x1d9228fc4510f2e 0x1e4446a850b0916 0x22f41b285950b22 0x114428f87930ca2) (w 0x1e542b5864b0b82 0xfc3c587970f0a 0xd4c226451f8f02 0x18f42b785f88b83)) (q (w 0x13a449985bb05ee 0x1e343c0849709d6 0x2104427874d0f06 0x10442f886310d8a) (w 0x14b41c38793096a 0xfc3c5851f121e 0xdc61b8831b0f2a 0xf22fcc52d121d))) (q (q (w 0xdc601f878b06e2 0x192e2b482c5080d 0x243c285882f0da5 0x198c3c983a1062e) (w 0x147c21384b5078e 0xdc601f878b06e2 0xbca331c5230ec9 0x1e0427f81c90c92)) (q (w 0x404088877f0972 0x199406686310876 0xd7436486510be2 0x1e24246871308a2) (w 0xfc3c5837108ee 0xd52324c7950a3e 0x5541e983d701be 0x1bcc08484390876))))) (q (q (q (q (w 0x1e340b681750e62 0x20b42a443558e9a 0x13841aa86d50762 0x16942f3866511d6) (w 0x1e4433187930d92 0xcbc38987890c92 0x228c244848d08ee 0x1e3c3c2837108a2)) (q (w 0x1e5401f878b0a3e 0xd5646682f2807f 0x11f419043718b76 0xe1441a447d8902) (w 0x14942a8448187fa 0x192616682f28a3f 0x9ca1b3c3670c89 0x191615e82c1018a))) (q (q (w 0x17d62d885f503ad 0x1a2e36288f50ac1 0x155a363c3d310fd 0xe4c28f46d38742) (w 0x1c4e07081548a3f 0x1cc61c48383088d 0x7aa3a6c52f0b39 0x17ac304474f8412)) (q (w 0x19c1b1424b8496 0x11f422640678cde 0x15cc12f856286c7 0xc84294890e88fb) (w 0x17ae34685a28a53 0x16e22f7c5ef0c85 0x1362304c241048a 0x1e1a3b2c4e7034a)))) (q (q (q (w 0xe0c2a8403f807e 0x19c61c186708eff 0x1b23bfc77f0eb5 0xce426b46718ce2) (w 0xf861f0844a8f03 0x13fa3c2c267079d 0xc6c2fc478783aa 0x1e2618d85348bf3)) (q (w 0x12b42c3854105ed 0x213c44888410c52 0x15223c5c6c90d8a 0x15ac2ff478d89c2) (w 0x1e4621384b48f1f 0x1a0a294c8a30a51 0x170c15746838caa 0x20d630c8298905b))) (q (q (w 0x20e627484eb0a31 0x214608981170b6d 0x16c243fc2db05e5 0xc82444c233046a) (w 0x12d4243c48b090e 0x223e1bd85208917 0x63a44ac2c705e5 0x113a465c233046a)) (q (w 0xa0c16148f1826e 0x1682496c2c11253 0x20fc35e4931890a 0x24de09682c08d7b) (w 0x8b249cc2eb0b41 0x94c1154941811a 0x25460f282c0929f 0x8aa4abc4bd0a11))))))) (q (q (q (q (q (q (w 0x6b41174959849a 0xa0c2cf495b8c6a 0x257e292817a8507 0x1424282838306d5) (w 0x258e0de81ac92c3 0x259616080c50579 0x259e08484a102ad 0x112a4b4c1a3045d)) (q (w 0x99c2b1496b9176 0x25be143827292db 0x25c60ca824d11c9 0x1a6a4b9c611101d) (w 0xb2c1e7469b81e2 0x22d645a82f6879f 0x160a061c0c30315 0x78c28e49759082))) (q (q (w 0x6240c3822e92ef 0x99c33984ba92f3 0x7440e7801d0166 0x86c14c829509ba) (w 0x212c4578675042e 0x8e40d382f70c52 0x12ee1c48538839f 0x19ce284874f0a05)) (q (w 0x96c13382c30f3d 0x25ee07881ae8e9f 0xca24bec4b90ac1 0x15922f7c2fb0bde) (w 0x181c10b497f8b5a 0x260e13382949303 0x261618084c11255 0x14e24c3c2f30089)))) (q (q (q (w 0x22c44b54989841e 0x11ee189831708f6 0x22c6400856b1005 0x24aa1e7c267079d) (w 0x158a030c06100c6 0xe0c28440638972 0x21436843838a0a 0x1cc36e498b80ee)) (q (w 0xfa039c98b0e76 0xec42a4498b919e 0x263e04288e6931b 0x1c6a4c8c2e10e3d) (w 0x264e3cf873b020e 0xe6a4cac5270a09 0x26241604997875a 0x17c24c4c3830a0a))) (q (q (w 0x1cd213ec2cd04fa 0x17ea4ccc7b5010a 0x191a4cdc1d70b6a 0x267640d800d000e) (w 0x3400381890451 0x3400381870342 0xc40d6499f8342 0x7744d0c22b0452)) (q (w 0x8a402a88c09347 0x23064b280558456 0xb024cfc011133d 0xfdc1f248c19182) (w 0x4444e43f78882 0x26963de8007001a 0x25d635d84e112e9 0x24624d3c0931139))))) (q (q (q (q (w 0x26a62a98557070e 0x64e04880930325 0x22724d3c091134d 0x113a4d5c12f0266) (w 0xa2415e49ad8192 0xba61748644935f 0x26c622785a706d9 0x25c21b7c36f0af9)) (q (w 0x14ac28249b38a5e 0x255416049b583be 0xa044d7495583ba 0xdbe1b7857a935f) (w 0x15ee1d783bf0fe1 0x26de22b84590e55 0x1bfa4dcc41d0dd5 0xe4c2ab49bb883a))) (q (q (w 0x26fe2918552937b 0x5824e0c35d072d 0x26c24e1c0f30126 0x270c0c489c587c6) (w 0x7940f181370626 0x272609b82c0938f 0xafa4e5c03302c1 0x3cc4e549cd84e6)) (q (w 0x246e48d89cc9397 0x26dc38e846b1005 0x273604a87f2936f 0x1b9a4e7c56b1045) (w 0x14d24e8c6e90ad6 0x7944b049d38712 0xc5418b849492c3 0x23b64db88ec892b)))) (q (q (q (w 0x274e2ce89d30b3d 0x6ac4a049d58516 0xf0c1e383209283 0xbc01a822c8787) (w 0x228c45d849293af 0xe16200848f070a 0x12aa200c1df1329 0x15c0f7448f875a)) (q (w 0xbac49b4493845a 0x148c4808692926f 0x16741c285a09203 0x1b2432a839a870b) (w 0x12d24cac49f06ba 0x33427d49d98726 0x27761ae873c93b7 0x112a4efc35d0875))) (q (q (w 0x143437849e1825a 0x278e0e884fa8de3 0x16824f2c4570e79 0x217c2d249e788a2) (w 0xc6c1e6485f8972 0x15c11449e9862e 0x22060f3888093d7 0x1ca4f5c9eb0459)) (q (w 0x6f411640738792 0x24447149ed8382 0xb040f180c293df 0x11d40bd49f1857e) (w 0x27d62bc832093e7 0xfda0dcc20d0371 0x133429b43f7818e 0x1d8625087608a6f)))))) (q (q (q (q (q (w 0x26ca351c0110d45 0x77c4ac49b3833a 0x185624f861483bf 0x21ea3b4c4a30ed1) (w 0x6144c2487b8942 0x2616455805c92b3 0x19a491c2ff1245 0x6044cd406785fa)) (q (w 0x11ee18f847a9337 0x198a28cc4c50a31 0x130c41c4663861e 0x1ace26186b29073) (w 0x140c282805f06d5 0x1a8e0d086a293ef 0x123a4cbc49b132d 0x6744b8448f8936))) (q (q (w 0x25de005897692e3 0x198a21bc49f086d 0x82429a4663862a 0x16bc2e4808693f3) (w 0xc002813c810f 0x172648687ae827b 0x13624fdc0691291 0x143c42c49fd8972)) (q (w 0xebc37449ff8a22 0xebc38d4a018fea 0xc5448c4a038d9e 0x132c26685529233) (w 0x246648c84f0940b 0x1414281805f03d5 0x1b841d887e883d7 0x14141c18538940f)))) (q (q (q (w 0x282600889788a73 0x13fa505c35d0879 0xc5c1964a0d86ba 0x284625a87b8941f) (w 0x1d32472ca0511c9 0x207a3a6c52f06de 0x2672509c81b0ad6 0x3400888990ad6)) (q (w 0x61a4ceca13000e 0xec43f94a158022 0x15ac4134a178dce 0x7d42fa4a199052) (w 0x17b62f686249437 0xa461fd83f90521 0x160a1fdc0c9057d 0x26b415f462589c2))) (q (q (w 0x79446049ad8272 0xc1418881e0943b 0x40c2db41e18612 0x4b42264103820a) (w 0x28864758600943f 0x18fa032c0650291 0x66c4ea4a238c12 0x28961b7859c93ab)) (q (w 0x1a3634683f70b3d 0x274c51287890af9 0x151628585448f13 0x289e29c820d0a09) (w 0x113a48cc9191351 0x19dc3114a2986a6 0x28ae09c80548cef 0x1baa516c267052d))))) (q (q (q (q (w 0x1bdc0b3856b121a 0x6a517c01b0e12 0x28bc3854a318962 0xe6425184770dda) (w 0x28be228801b0dfa 0x19aa4bdc0f312f5 0x204c008800d000e 0x28d60ee89649467)) (q (w 0x28de00880070311 0x21ec51cc1070e39 0xd743fb4a3b82ae 0x46c51c4a3d8fd2) (w 0x28fe03b87f29473 0x19a444f84591135 0x44408d870c9483 0x127c250873a9487))) (q (q (w 0x291608487148943 0x1c4a4c0c9810be1 0x8c42a24a47820e 0x292611d82f48a8b) (w 0xaac156804f03b1 0x3ac077818883b3 0x174c41787c08557 0x20be1d888528ba7)) (q (w 0x18f2429c1ab0459 0xb6c3b64a4b88c6 0x293610788c08edb 0x18fa350c6090d41) (w 0x1422527c46708c6 0x10643274a5186d2 0x292e2338a4a8c9f 0xd6e21983eb06b5)))) (q (q (q (w 0x13ea1f5c08911c5 0x45c47b44338d02 0x143421985a491c7 0x294e1e485548867) (w 0x22a2416c82d0be1 0x137c47e449d893a 0x29561ec856691fb 0x10ea4c6c2491319)) (q (w 0x8b252bc59709ea 0xcf42ab4a5980d2 0x297607388f694b7 0x288a52fc599068d) (w 0xd1c45d4a238766 0xc6018896294c3 0xbba1fac3f501a5 0x215c4304963840e))) (q (q (w 0x17a43b44a638c52 0x23a41c483208bd3 0x44c47143898aaa 0x2972471c5b10227) (w 0x1e42da4a5d81ca 0x148c2aa4a6580fe 0xe261fe838894cf 0x15da1fec2310da5)) (q (w 0x15de2c1858707e2 0x21ea248c4910a41 0x13b41904587810a 0x2456246891494d3) (w 0x18ba535c64b0b05 0x15ac3954a219442 0x1c441364a6d8e52 0x29be0ee89a88e23)))))))) (q (q (q (q (q (q (q (w 0x47e2d785d7023d 0x68c10a822d007d 0x1c422d7c23100d2 0xbda2ebc183016e) (w 0x17b417147118486 0x1c6a2f6c27705c7 0x20408f4a7185c2 0x26644734a7380f6)) (q (w 0x1b9253ac735007e 0x15ee2bd86dd075a 0x1f9a53bc07511cd 0x12b422b8a79875e) (w 0x3451b4a7b8952 0x69c45c4a378342 0x1b4e26f86d29173 0xa3602f85010519))) (q (q (w 0x29f63da80770db1 0x35a53fc23b1331 0x1b7a05ec0bd0806 0x1d2a06bc6e908ae) (w 0xb8441449e593ca 0x4243ff4a818e4e 0x23dc3424a838e4e 0x11a4232863e950b)) (q (w 0x11a615580fe88cb 0xbfc3e584370fad 0x2a2608d8872950f 0x2a2e26384c30b01) (w 0x241a546c5e712cd 0x241e2c8859506f6 0x2a3e0018005027d 0x1b3a548c76d149d)))) (q (q (q (w 0x8ec3bc4a938596 0x2a5e1338698952b 0x10e621d86c70871 0x2a663f7850d0fe1) (w 0x1fe43b187cb10b1 0x20543ed88589537 0x223438b4a9d8ee6 0x2a7e12d829a911b)) (q (w 0x1c5a158c1d10561 0x116430a4aa188b2 0x7041028a369547 0x1ea455187148383) (w 0x2a960d389fc9547 0x1cca553c6250f55 0x642554c79f010a 0x26920c8c30506d2))) (q (q (w 0x107437e42ed85da 0xebc20e86cc9557 0x2ab625484ab1556 0x1bd2557c41d0e15) (w 0x115c5004ab1883a 0x2aba559c4ad0952 0x2ace5598aad08ae 0x12ac55583ad1079)) (q (w 0x1fd2555c4a50952 0x148c0f54ab59532 0x2ade1d6885483d7 0x35c40189bb14f5) (w 0x209a4ddcaad1566 0x285253dc8290b7a 0x285600681a1000e 0x138424bc84f092d))))) (q (q (q (q (w 0x14c41fc89849567 0x14c62cf85a10afa 0x2ae638a81090f41 0x209c4108a1900c5) (w 0x273e28689ce9577 0x280a300c3bf0c01 0x1b9a55eca0108d6 0xa3c05e4a3f947e)) (q (w 0x174e10885d2817b 0x2752076c0ed12f5 0x127c4e0497b8512 0x147e18e851e9383) (w 0x1d3224dc49b0c9d 0x6042fa464f8336 0x1d360c08a1a8beb 0xd6a481c4c51205))) (q (q (w 0x1314248435b85fe 0xd8e18983628923 0x263a132c18304c9 0x128c2f4498f8946) (w 0xc46188851e8bd3 0xe2228fc49f13bd 0x127c21c4389940a 0x27561d7839a8873)) (q (w 0x22ec2cf85f913e9 0x8140f649df833e 0x27d62868808840b 0x27e04e83fd013d) (w 0x12d21fec4770969 0x101c0df857d13d2 0x23b433b41bf88ee 0x14e22bec80d101e)))) (q (q (q (w 0x7844604539841e 0x246447241e183ca 0x286e5598a7a9233 0x1aca1dec3bd0c79) (w 0x9c2f74abf84ee 0x12e4412402789b2 0xede1db83bc8bdf 0x8a21dec9b90e3d)) (q (w 0x33c13f44938926 0x85c53f821c819f 0x4bc0908668842f 0x15de350857684ff) (w 0x1eda350c1e714a1 0x120c22549b99542 0x1edc50587b494a3 0x1b2c14f4a0b8f7e))) (q (q (w 0x60c0c285668d97 0x1f0c42f87be94ff 0x1cbe39783209543 0x7ac45282070c9d) (w 0x81e293897083d7 0xdc6427862906e1 0xa0a4b8c59914c1 0xd0c07f4283850e)) (q (w 0x11ac38b4287867e 0x29e436f433f8f8a 0x1d1428f873a94c3 0x2b0625c8a0c94f3) (w 0x1edc3df8ac38f6a 0x1cf425187e6958b 0xbbc0df44a18942 0x1d0c25187ec837f)))))) (q (q (q (q (q (w 0x1d1c25187f0958f 0x1ffc24f87f09593 0x2b3624f86de9597 0x22c64e6849f1161) (w 0x236a2e4c5c90e29 0x1fd2567c6410946 0x242a568c74b0946 0x10aa569c5c911a2)) (q (w 0x228c25a4ad589c2 0x2a4c36b4ad78036 0x14c2549c2f3108a 0x243c29a819b041e) (w 0x6c23b805d07ba 0x14c625187f2841f 0x19ec30888df0972 0x237e28685430d1e))) (q (q (w 0x2b663a284a30fdd 0x25f2298c5310e91 0x111c3608adb87a2 0x237c2a183530d1e) (w 0x2b6428684e10ad6 0x9244e848df8a62 0x2b762708ad50b06 0x1cba1f0c13107c1)) (q (w 0x1dfa397c423084e 0x1a52338c6710996 0x2b4a34ac75b0996 0x191c0c482c30ad6) (w 0x15423bfc18b1132 0x17fa265c4cb099a 0xd041964adf85c2 0x2b8e24f87a095c3)))) (q (q (q (w 0x127c3fa4ae58f3e 0x1aac3cf4ae79006 0x250a355c7e70e36 0x4c5674ae987c6) (w 0x128c3994aeb801e 0xec436f4aed8f3e 0x2b3436e4aef893e 0x1c6c24f871c959b)) (q (w 0x1b7425186d095e3 0x26141b484468947 0x5ec1c3825686d3 0x2bae0048aea870f) (w 0x25f41e88671088d 0x15ac2c286a50d82 0x109c20885f915a2 0x12d45638aeb02f6))) (q (q (w 0x2bce2988ad90036 0x262a484c9090b25 0x21a402e4af583ca 0x243c361820e90d3) (w 0x231419d420f8036 0x2bcc20884051592 0x2b64298801b096a 0xf741c98ac88677)) (q (w 0xcec1d0886911be 0xcee5758ac70036 0x5ec12b84050e61 0xe4c10748c58036) (w 0x12d443483dd041f 0x6c19d8ad1118a 0x1a7219dcaeb158e 0x103a34ec17b080a))))) (q (q (q (q (w 0x237e1968acf0182 0xb34531ca6305e5 0x112567c101008a 0x1ce46780731222) (w 0x128c2a785011456 0x2bce575801b0792 0x2bcc28281e500e5 0xf242518acf15da)) (q (w 0x6c223844b096a 0x2b3e0d3821680e7 0x24f457681e5119e 0x150c28585050392) (w 0x1ab430385c311d6 0x2b2427085830d5e 0xe84225810100e6 0x1ce2b5801b096a))) (q (q (w 0x8f45768af50a09 0x150c2a482670a16 0x1ab436088eb11fe 0x128c27085830d4a) (w 0xf741c983c31592 0x2b1c2b5807307a2 0x6c25a83a115d6 0xadc0a5813c80e7)) (q (w 0x148c45288df0b42 0x218209ec01b078a 0x1a442e1884114d6 0x258a0a5c01b0d2e) (w 0x166c2d0860b0af2 0x150c285890f0a0a 0x12d41d082a10296 0xb144c3414b8036)))) (q (q (q (w 0x21042c185690b3e 0x8f634b86910c62 0x1414305c2b70b41 0x2bb411e85430a16) (w 0x4f456484e10296 0xe8422583690202 0x1cc5688367096a 0x6c5638aeb0d3a)) (q (w 0x4f619d84bd0a62 0x1a5c31888450089 0x128c28584e10a86 0xe4c1e1890f1592) (w 0x1cc568813d07ba 0xcec34e84b50742 0x2b1c2988aeb097a 0x69c45a40738036))) (q (q (w 0x8c417b8044827b 0x1ce03984a08297 0x1644285814b0aa9 0x1abc3538631117a) (w 0x114430d84df0b06 0x52e5688ac700e6 0x52c564897506c9 0x11dc56884510ad6)) (q (w 0x14c400d807315b2 0x164435e80448297 0x155c2a882310a16 0xcee0398451047b) (w 0x103c35780d91069 0xcec26f83410b06 0xb14431433b834e 0x28b42ca825b15da))))))) (q (q (q (q (q (q (w 0x36430c88bd052e 0x160c20786af0d4e 0x262c11e84df0682 0x15ac03984510676) (w 0x160c26f823c8677 0x142c2c886bb1082 0x114419d843f0a06 0x2b1c0bd84730642)) (q (w 0x2b442b5847515d6 0x8f6039801b08ee 0x24f416b81530e19 0x262c0f28aed145a) (w 0x142c28281c9159e 0x170c45e85950b22 0x1abc35386070c32 0x8f456484e10b06))) (q (q (w 0x11e4228856b097a 0x52c23b8ad10a62 0x6c258801b00e6 0x17fa039c4a100e6) (w 0x1140b38a191502 0x2a4a0a5c01b00e6 0x59c0a5892f1086 0x6c039804502da)) (q (w 0x8f6039813702a7 0xcee12483b115a9 0x209c39389450f55 0x6c039804502ce) (w 0x2b9c4588ade86cb 0x3c009834c8787 0x14b441b443f8012 0x9243ba44a1808a)))) (q (q (q (w 0x27344e8862f0762 0x20da251c5ff05e6 0x104400d84cb12be 0x108c45b85288a63) (w 0x2314036823c8a53 0x10444c2831d0e62 0x8f6202844b1156 0x114208853102a5)) (q (w 0x112c09b823d0a52 0x6c03984051156 0x138412486a882a7 0x128412b8acb0a16) (w 0x2bc4566817b0786 0x1140a98223087e 0x1044039816702da 0x127c3fe41538036))) (q (q (w 0x95e54387c6847b 0x54a11ec23d0fdd 0x128a0a9c01b095e 0x5b417085ff139e) (w 0x27fa250c01b00e6 0x161449985470ade 0x210447584eb09d2 0xec4316862f0856)) (q (w 0x1ba43fa8249108a 0x20943bd87e3103a 0x5b40a584a11056 0x150a250c01b00e6) (w 0x160c4e7856b142e 0x12be12f82948947 0x92442283b11441 0x1cac38d86cf0e4a))))) (q (q (q (q (w 0x12d400d44e98e4e 0x284c486453182a6 0x17fe022881f0e46 0x228433480d9079d) (w 0x24143f083131186 0xc84004800f0026 0x10c402280730bfe 0x114423a847308f2)) (q (w 0x11d60a9801b0a62 0x11d41fec3fd0035 0x97c067447582a6 0x1f2c3b188010a32) (w 0x105c20f846109d6 0x22c41e185950b06 0x210431588bd05c2 0x1466573835f0c5a))) (q (q (w 0x2bc417088b11215 0x2b9c2988451090e 0x11d4111843f15ae 0x54e00d8153008a) (w 0x2744374890d0d9d 0xcac079840e88eb 0xc5c03983e5069a 0x28fa298c01b084e)) (q (w 0x69c48884dd0972 0x1fcc24f88008bff 0x7341c6879e8d23 0x9d4030818f0142) (w 0x16d44b2801100d2 0x14c0e48251045e 0x130c0d1817f0352 0x1d9427c84fb0ee2)))) (q (q (q (w 0x17342ff84d709ba 0x18a431786750cf6 0x834285859905ee 0xd0418188830462) (w 0x12e456683190646 0x28605680050d22 0xe363a7826715c5 0x1a7c3d086310d61)) (q (w 0xe343558567093e 0x297a1c6caf103de 0xe3416182bf0442 0x3240b080991366) (w 0x28420783d1018e 0x1cc298800501e2 0x2bc424a801b084e 0x1a4425c845104ae))) (q (q (w 0x24411740a1847a 0x13ec3b881a30392 0x19d433d85ff09ba 0x8c428582f70c52) (w 0xc8c1a083031106 0x1a4425c8acd00e6 0x8e409e42578006 0xf3c57289770ee2)) (q (w 0x95c20780d902b6 0x8f4050800b07ca 0x2b3457883170cc6 0x5b40b384950d22) (w 0x109c0228073096a 0x63a050c01b02a6 0x12e428882578eca 0x142c1db89f7047a)))))) (q (q (q (w 0x247c3f584170ade 0x20cc418892f0b06 0x19d442088eb15de 0x18a4316862f15aa) (w 0x2b2c422824909c2 0x2b3425e86910142 0x1cc0b5839902da 0x6c0a98045062a)) (q (w 0xe3648887928143 0x20a45408a190b29 0x209c1e787aa876f 0x127e4268794892b) (w 0x18b44208583027a 0x127c485453185ee 0x14c411c879711aa 0x1dfc227805f0376))) (q (q (w 0x3cc205815b02be 0x5b423a80d901e2 0x17e00d807302ce 0x59c04880930efd) (w 0x14c600d807308a2 0x1d5a24fc911093d 0x160c3578631053e 0x2ac0348531093e)) (q (w 0x17c20783e30882 0x59c228816d08ea 0xd0402fc01b00e6 0x6c213830f09be) (w 0x6ec49f877e893f 0x3cc205815b02be 0x6c039816701e2 0x2bf))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,1835103),(19,7261360159862230801419726171471943),(24,15637733519),(30,1013422079767593006),(31,11677712430),(34,778304),(42,7158129430352400441490),(44,128650578780224),(45,1053937981860438171),(46,8634067138824709439682),(47,5111714455814243594076388405796929),(48,16616688715103144019930474951534026758),(49,1666395641519890482),(50,47193029763942231168648880212066566154),(51,262473514573395310948597170186),(54,1085497267870892232),(56,12322848423588720156679),(57,1294431),(67,1582191371073917348503010435743750),(69,986391685037965469),(74,138546317779022),(79,82215848109282772222312456),(80,14631436383),(82,3187027),(83,8412728729038447247554),(85,995415928333394062),(94,134700644655253),(97,873796744135131270),(102,3416427),(103,126034796609695310135140377),(107,9298140877039728304144),(116,1058466323049431179),(118,87421308977176),(129,123615100178952994481725446),(137,117570471193471488694116358),(143,1825580289944514897476308764278790),(148,707150362641645626),(149,1914089222441615402),(158,35737349513238),(165,1135039055009669208),(169,13960282207),(175,623987975646580473050073628737),(189,1026944424662892738),(190,80273610948643),(195,873790146729820294),(196,873792345753075846),(197,873796743799586950),(198,124804368777350),(199,14905419600110310195234),(200,8670956114573656211590),(201,7158151948349799022735),(208,107214464712872),(214,11275657350),(215,684627416971264024),(220,130307833077937),(223,5132043908952887464786280297234576),(224,1049464069583937707),(231,21158637106240154744668177),(235,10994520702001000833034),(236,777516413555760094553181634604),(237,10994736881380184383498),(239,1085496714558021774),(240,76171182131326297667141807),(245,9335137998015013798062),(246,1053937981860438154),(247,1053944578930204810),(248,1053944579064422538),(258,1053939631262097546),(259,132506923163821),(263,344404639867812962963477542464111693545567),(267,11142545051387255144486),(273,15369715807),(283,61479147849322818512665291973406031938),(286,128657491050591),(293,2271877479334687806636249575604240),(298,61147003104703472063191119724500549698),(299,122114716100248164981112866),(306,247607957310045204831870730246),(310,11289920815357093109778),(312,12483723443),(313,12081062034),(318,4612109392530448465962),(319,6899798441129537486876),(321,139102986346675),(323,7416487435122425118868),(326,15906463915),(328,7859263338288086687922),(334,1515672),(335,175926222905361),(340,7505387856700126030729720984199195),(341,873792346222944394),(344,94904624852840169098043423),(369,2515266397298923014271456770277404),(372,1139513522142945450),(374,9334903776195881705536),(380,80273610948675),(385,1085495066901217414),(390,14794739153262386675778),(392,8892389116998885998797),(393,14698438810),(404,1468216364308684806),(406,13423403142),(413,62127709102097),(415,1134992874514653248),(418,1139543212648243401),(419,132506990485680),(420,2028448957264014187361744988487686),(421,563001634830377008),(422,981864992377716831),(424,7969930299079226622057),(426,1441290983744380993),(429,30226650790620134361333778),(431,175930249584669),(433,8412701696994047139994),(434,1080966172667273242),(435,1139539913509396685),(436,990912328639283339),(437,119860459298954),(438,128656552321162),(439,134706013634740),(440,1139531658312745025),(449,129207784546474),(450,76473265980763713637466300),(451,76472970819353783857455298),(452,8892326058356624605360),(454,8855220843292760612878),(457,8892357587952331268290),(460,119856968753176),(462,53332622934096),(475,114857251103352601203933249),(478,1008892088639234076),(481,9298140850101089214493),(485,139104060408019),(487,517949695235170326),(492,1522266157712302098),(493,1801502528748806162),(496,990912328840241299),(498,119860996235410),(501,842269899086766219),(506,10183021592041931055122),(507,14832787611),(509,950362888018804883),(510,1139531116745195615),(511,206715971575849),(512,1085496717980590253),(515,1139544861244612796),(518,2312442300355490579888528234397714),(530,1026940025743884441),(533,508963937866752048),(534,8412728726838417309849),(535,13873392827815451885633),(537,4612194984015730294826),(539,481935743771099215),(540,57491443542417847953778846112267059206),(543,14631329887),(562,123314123386407213708361757),(564,534848736662707607055363031176),(570,9297861653862495559696),(573,1139531116543705242),(574,1666400589322141749),(576,1026942225639678146),(579,8412728729037172129949),(581,68917073725758914401157277),(583,1585329197751697487),(584,307042983687456028022492430370),(585,8633913992795529773222),(586,8855274886488289157142),(587,6980091992),(588,68725987041368),(589,193520556695625),(590,53330676514847),(591,76170923813875914319323201),(592,76171182126771564104392733),(593,113652604901334878683799656),(599,170432020258854),(605,1135039063399309484),(606,227),(613,16175112400),(616,1630361895557636173),(618,292766414727782426),(628,76171182126805102967136284),(631,8412661165696778182803),(632,15638003880),(651,12685041810),(652,623987670426455761088086777881),(654,102815746965650),(655,12765628834750780792858),(656,13429788193594314162220),(660,76473229073770815791104194),(664,5111714448256944390286142614528065),(665,1135039063399416012),(666,1080994218401956012),(667,1135037413930541228),(668,76171182140359338062487722),(674,1657454966879428712),(677,42885047607325),(684,1053958323832209555),(698,1711436585125765173),(699,62476231102966383782455480275463184418),(701,131951059804241),(702,76170591758937147002568764),(707,10551947481162623344671),(722,3473502),(723,120410617782426),(724,2842911),(725,14499438098204019736582),(726,3416435),(727,51680335159311),(728,14315123789751604543522),(729,1044949474571321408),(730,14942159955973048975366),(731,15089733908562725388294),(732,15089887040847405711394),(733,7785398360),(734,68727195025496),(735,1080959577744744497),(736,120960977158219),(737,3547451),(738,53332622934104),(740,76169189527142377678446650),(742,3481873),(745,131951059410991),(747,282270278373146871828672757766),(749,3416349),(750,3514653),(751,3383583),(752,423388948615282714),(753,2547999),(755,3514655),(756,43432789884945),(757,9335115471769533120691),(758,2515266397298923009767857142906908),(759,1135035757280256099),(760,3539038),(761,986391133402873998),(762,247605539200129040543652315146),(764,139104395952333),(766,3350827),(767,108204173999726186885144593),(768,111225787599529899735777297),(769,3449191),(770,2482270),(771,3547439),(772,123616834470152191827386402),(773,9335115471767922368667),(775,3187015),(776,13356005721448725102666),(777,1288079525166702614),(778,104576031414278396255133725),(779,8634121175970641477738),(780,3547447),(781,76171219020335037466517712),(782,134702725243050),(783,14020088508102268911676),(784,10551960980964509982742),(785,1711436585595797564),(786,25233883249),(787,80273610948709),(792,3547457),(793,6308642838),(794,96218677321870),(795,14647165200672710262850),(796,3318099),(797,3318109),(798,14942313105852063088706),(799,15052993570294320398402),(800,711649014735487006),(802,103366643843242),(803,80273610948722),(804,175930249584699),(805,1139534415480660029),(806,13577312604388730871887),(807,139104395690157),(808,3407966),(809,3481935),(810,3514703),(812,76169226528751006384357530),(814,1080944184179867760),(817,1139543212648251593),(818,3514715),(819,2515266406971510306941989988876316),(820,702641815480746012),(821,1053922586415644778),(823,14315123807345938333762),(824,9298244509316631060680),(825,8670987639222433071242),(826,3383655),(827,563013181648896060),(828,563013732344250460),(829,3383659),(830,702630265642000443),(831,1855551773738893372),(832,3481963),(833,2974031),(837,522480785271013458),(838,1139526716819398811),(840,14630666335),(841,1139544862318485724),(842,9298244509316631068872),(844,423371354281492506),(845,120407194755214),(848,1058470171944280203),(849,1026919683100868776),(856,175926223003677),(857,31737402160198258094604322),(859,423370803921633306),(860,8633918497494601515146),(863,51681409073200),(864,3383667),(865,130307229155533),(866,3440734),(867,2332724719933924086383570313297926),(868,3506270),(869,51681408966673),(873,132502963167313),(888,4612194984016132948048),(904,175926222856209),(905,1288081172555055129),(919,76473450448213247966970050),(920,130306826453197),(923,1134993975368638494),(934,247606446115881703097323814922),(937,196820165476422),(941,9298244509318241714380),(942,9335151511563212128460),(944,12765561280205473407007),(946,24025776169),(948,1288072926217846801),(950,123617277192009961460531234),(952,119858445148206),(956,6308765744),(958,1135006073687965820),(959,5111647588009252894128029431464001),(960,1612342548104814662),(962,517949695302524950),(963,13355924648406880313355),(964,9335133493863080427692),(965,508960090515767361),(966,202317723467824),(967,563013181246021692),(968,123709823779017),(1046,423371354281426970),(1047,37783101309054662545375249),(1049,24025825315),(1050,29058449430),(1052,309519165997612314212440637474),(1053,563001634830286877),(1054,1080987066072694873),(1055,29058670640),(1056,3449209),(1057,3088705),(1058,175929444278289),(1059,8264979067335235330075),(1060,3481903),(1061,3383599),(1063,3383390),(1064,123615100291544634567647238),(1065,792729753027199111),(1066,53332622901328),(1067,3383611),(1068,2028448957264014187371642338213922),(1069,2170465435547780508135207559380998),(1070,3481959),(1071,517972787328499750),(1072,1414193508939948058),(1074,15839617219),(1075,120960977158227),(1076,8634067138824709480642),(1077,3547423),(1078,1058448728514674830),(1079,166029477404714),(1080,129207784038539),(1081,51679127093270),(1082,175929444278319),(1083,8855419025868775497821),(1084,8855139778499468304443),(1085,1288079525166702606),(1086,27649384496),(1087,175930249584693),(1088,1062978716488294539),(1089,132506990485703),(1090,562985691508981786),(1091,995363693812990016),(1092,117269494144196338226946082),(1093,1139543212648317130),(1094,851248503589388316),(1095,13429788193594314203180),(1096,3514721),(1097,3449143),(1098,175926223003701),(1099,3416379),(1100,1134987379708313724),(1101,981864992377716826),(1102,80273610948672),(1103,1008886590141939808),(1104,837749804301860922),(1105,9335079445721964413122),(1106,1139543212648317098),(1107,878304192523108507),(1108,6308765756),(1109,14765744323),(1110,132505111232621),(1111,3383607),(1112,138553095790687),(1113,563013731001835579),(1115,16980418780),(1116,51680268115982),(1117,9335079443522806939842),(1118,3416445),(1119,16980418748),(1120,7158183480145401471146),(1121,842260551895662682),(1123,2892111),(1124,3416411),(1125,122105197422654854925770786),(1126,139102985822269),(1128,1134992872366907451),(1129,837755300248821821),(1131,9298212941231439749181),(1132,196820165247014),(1133,80273610948686),(1134,1053929181941620766),(1136,1053965465825337440),(1137,16616688732437931716369072554770653190),(1138,132506990280872),(1139,51679127060494),(1140,132505715417264),(1141,3481969),(1142,1135030266030686301),(1143,202317723697232),(1144,986403780672577695),(1145,118757322809415),(1146,3449203),(1147,14351864145614343323654),(1148,115462009700441),(1149,3039553),(1150,132502963200105),(1151,1666400589322010674),(1152,1139543212648267957),(1153,277331515939597768003812868140),(1154,14497112214),(1155,517249969260297448407461202620828797698114),(1156,563013732344012860),(1157,563013731270271036),(1158,563013731270271005),(1159,139104060408020),(1160,35737282158606),(1161,20804132886),(1162,1139534413400612981),(1163,103366643630131),(1164,9298244509314483323048),(1165,846779546699251858),(1166,1062978719844114637),(1167,202317723697200),(1168,7383693401798483610300883088785451),(1169,34458075586179676921987090),(1170,139100838338653),(1171,111838108835827811588194388),(1172,851283146058317978),(1173,2028404384168011861222355525255174),(1174,102816485294234),(1176,1139540463198052540),(1177,206715904262229),(1178,129207784136843),(1179,1139531114798727325),(1180,1139540462862295197),(1181,990912328639144095),(1184,792729753027223687),(1185,990912328639144083),(1186,517949695235170330),(1187,1666395090623021115),(1188,87421510336535),(1189,196819158614063),(1190,76472970792326687528386754),(1191,1085463728873414798),(1192,1058449279075868826),(1193,139104060407989),(1194,842269349196808334),(1195,15772237994),(1196,29922832695026112912244742),(1197,96218677100678),(1198,8633913992245169840270),(1200,8670987648018593210506),(1202,103366643761299),(1203,1288079523287638030),(1204,96218677100583),(1205,76472970792326687394119834),(1206,1666395641519816763),(1207,16443138194),(1208,626470506071744914045481230512),(1209,896344759033901351275193958474),(1211,102816082509963),(1212,7158124910807975280774),(1213,1139542662825058485),(1214,1666395641519890514),(1215,1878064824006098994),(1216,423364756406353958),(1217,170432020308006),(1218,1053963273782313164),(1220,76171182131347188388020378),(1222,13577312602188029632529),(1223,43433863667734),(1224,8264843975289668640829),(1225,837756402579128347),(1226,481935193277063182),(1227,12322934001327489499150),(1228,86865713946639),(1229,163425616307353245215308726278),(1230,1135006073687965813),(1231,8412526042313250930856),(1232,96768768688296),(1233,842269899086995624),(1234,98967590600768),(1235,788217355763310656),(1236,9298244509318241452204),(1237,842260551895662656),(1238,986399381686542483),(1239,102816753819818),(1240,1053962723422060682),(1241,139104395583661),(1242,1139539913509036205),(1243,1135026963334570077),(1244,981870487184056384),(1245,106394770266968808303108190),(1246,72846340947976033335263408),(1247,1139543212648366256),(1248,12322906976431257542726),(1249,96217939001479),(1250,1053962719663906954),(1251,986391134476787871),(1252,986391685037899935),(1253,109412078534791),(1254,16912392270),(1257,9335151511563211866284),(1258,100948885029553636389298190),(1259,96768768532615),(1260,72846193360509896266252482),(1261,1878060425422848042),(1262,8043492043707663343646),(1263,76473450407667105881620661),(1264,990912328639144093),(1265,13355929156955920621615),(1266,9298140884736309698590),(1267,139104060145757),(1268,131955691233424),(1269,96768768655499),(1270,128104850071694),(1271,842269899086880907),(1272,58639839069350577686372486),(1273,8412728729038447386818),(1274,8634085101539662078048),(1275,1062978719844090060),(1276,1080994218401956011),(1277,87421509361679),(1278,1612351895698735142),(1280,1134986279256858705),(1281,702640713217220636),(1282,16175112368),(1283,1008885488952279121),(1284,4624869764775942602002249773301894),(1285,104580717454728320998965274),(1286,13355924648408021327914),(1287,14295818374),(1288,990910679236739136),(1289,16913309813),(1290,1026919682631073959),(1292,138554572185712),(1293,138554571997272),(1294,8670843516337842946223),(1295,990912328102273181),(1297,153824247165813226898073070772647151149090),(1298,139104060145844),(1299,9298240006267967250602),(1300,120410617364555),(1301,66195846802871445708161179),(1302,170432020307990),(1303,121506236194840),(1304,14832771167),(1305,1053941280395296874),(1306,846779546028318867),(1307,1026919682631098536),(1308,981870484633411611),(1309,86446239585475346231975950),(1310,1008926170479853643),(1312,67707889381477186628796509),(1313,711654509138894875),(1314,6862891406993494630427),(1315,10551960980964509982745),(1316,1441214007528095791),(1317,122408351372412926619615298),(1318,71636012991137276994363562),(1319,123315045737123898500644930),(1320,1139531116342124698),(1321,1085497267669303441),(1322,916177787546131378790954582034),(1323,63145347823023719496319548222385512474),(1324,96768768655375),(1325,1085495067035623600),(1326,14351864145615215845386),(1328,981863890114265169),(1329,517949695302524954),(1330,122406174417886809864421391),(1331,1139543212648169648),(1332,72846377841457033391915177),(1334,138548935041052),(1335,623994626214584604382704558251),(1336,702630266581557309),(1337,14955417426364607916704153666395979791),(1338,783713202889818134),(1339,423381797762678801),(1340,104580717184511244448808986),(1341,1135039055009661016),(1342,79169132552207),(1343,203417369329699),(1344,9298239962829606625341),(1345,8855419025868774957083),(1346,13466420430076284846086),(1348,423388396711567382),(1349,25233760344),(1350,1932094270001618958),(1351,981871590655615111),(1352,20771215915288153484462613428554760226),(1353,11806753962476375515201),(1354,62128715735087),(1355,517965638221127706),(1356,1080992561818869838),(1357,539769061058762446553242501160),(1358,594245071879327059109264850984),(1359,170436315103254),(1360,1053893994549346342),(1361,7018293135022669957784852675117087),(1362,1612351895698735151),(1363,1693485413769838650),(1364,837756396002205711),(1365,12987588775371487297628),(1366,12987192454206232182876),(1367,1134990677303369817),(1368,837753100084912186),(1369,7584071768),(1370,1135039063197065294),(1371,508960090515767375),(1372,8043618171433854951451),(1373,13651725653608265285682),(1374,9297861653862831333457),(1375,259992798496344135259270774818),(1376,13355960682152842616874),(1377,13355960682152842493994),(1378,13356496671533005537322),(1381,131956025983071),(1382,119856431882256),(1385,76169189527147327091605569),(1386,62127776210992),(1389,1666447868389384299),(1390,13873086529708101337153),(1392,15637995654),(1394,119859250454586),(1395,138553095848031),(1396,120960977428627),(1400,119857237188636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577041,get4 s2577041 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577041 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4d44ae832b030d 0x1a6c0558161081e 0x109c18780730be6 0x271429840ab8036) (w 0x57c055815d0122 0x2ae0398451061e 0x247c270898d1569 0x18ac45e8475076e)) (q (w 0x16fc17b862f11d6 0xc6424f861b0156 0x1cc0b6816707fa 0x109c25a8451008a) (w 0x2ae0a980a10036 0x102c0ad80e90efd 0x1cc0b380f101e6 0xcac20740e98036))) (q (q (w 0x4c40ae844112f2 0x6c213830f00e6 0x16441708a6c82bf 0x3dc0a441878b2e) (w 0x38c0d28061013e 0x1861e782cb1306 0x1843d7826f0585 0x1f8c40e872b1056)) (q (w 0x22f42e681870ef6 0x18bc13a88af0bb6 0xbdc00886290c56 0x142c280823104a2) (w 0x113c1a088830606 0x24c05683e3081e 0x57c0b0853100d2 0xc6418786a10802)))) (q (q (q (w 0x5ac23a8a2f084e 0x1cc0b3816d08a2 0x110c33940618036 0x17a04fc137026a) (w 0x264195802906a2 0x5b404f816110e2 0x1cc05580e9097a 0xff402284b508a2)) (q (w 0xc3c050801b084e 0x92456a402982a6 0x273419d8a1880bf 0xb144e382c0813f) (w 0x3de039890b15a6 0x3dc3fa833b1051 0x1a84030815f013e 0x12f40b684750052))) (q (q (w 0x1cc05580e902ce 0xff402284b508a2 0xc3c050801b084e 0xb8430f402982a6) (w 0x286170890880c3 0x17e01483a100bd 0x260a055ca310051 0x1f2c11b40e98346)) (q (w 0x131428984610d82 0x2434314841f082e 0x1141af83c30142 0x1cc00d816715e2) (w 0x12e44588ae70d22 0x5ac00d40f78d22 0x1b0452a413580e6 0x1d8c2db86290cbe))))) (q (q (q (q (w 0x44408682f30f96 0x251416580dd01c6 0xd320a9c267079e 0x57e03980f101e6) (w 0xcb41a683df081d 0x6e4305418782be 0x17fc3b8822d045e 0xc8c4e58033006e)) (q (w 0x2ac11e802900e6 0x1543b841b9959a 0x72417e82c310b6 0x142c2a784fb09f2) (w 0x131c2b7825b04d2 0xfe42b085670b36 0x1d940dc840f07a2 0x2b9433a867b0d82))) (q (q (w 0x2b2c1c983e702a6 0x1140b68acd00be 0xe1c039816715e2 0x6c0148223087e) (w 0x12e405581350732 0x5c0028691047a 0x214c2bc899e80ab 0x8c404989b30b3e)) (q (w 0xbcc17b8771058a 0x61c02a8629053e 0x17c565839302be 0x1cc022816d159a) (w 0x88c21f80f7070e 0x4d41cc801b0052 0x4f202ac23d0156 0x1dc411c891113f6)))) (q (q (q (w 0x2b9402a813312ee 0x2b2c1c983e702a6 0x2bc4566804500be 0x4d41cc816702da) (w 0x1cc00d86910972 0x10fc111823d0052 0x2b2c02f804480ab 0x1541e38acd078a)) (q (w 0x251202ac01b0052 0x243439140f78222 0x4f600d845108f2 0x28644be88fb06bd) (w 0xe4c41088270e4e 0x22ac43483d107ba 0x1cc00d84b102ce 0x21a20a9c0550052))) (q (q (w 0x20a41c9847307ba 0xa400d81530fca 0x23ec17b415380aa 0x4f443483d112fa) (w 0x281440d8a130462 0x1f54409881f102e 0x11402a802902a6 0x5b427084a2827b)) (q (w 0x18b4420801b00e6 0x13a41af862f11d6 0x6c039816d02ce 0x145c16141538a76) (w 0x54c09e415f9392 0x97c16c80ce82a7 0x1444287863f0b72 0x23ac275857f0a8e)))))) (q (q (q (q (q (w 0x105c315862f0856 0x1284422841f0492 0x5b4395870b0dd2 0x1cc00d816702d6) (w 0x209429d80290742 0x20ac40e87e30ef6 0x54e0a98044819f 0x1140a980cf0279)) (q (w 0xf741c3820e819f 0x11dc45588b710d2 0x154014801b019e 0x1b041ad88fe80ab) (w 0x37420f84c508de 0xf0c0508ad30c52 0x2b9c578835f079e 0x2b9434882671162))) (q (q (w 0xe64039801b02ce 0x38c1a440cf808a 0x434236846f083e 0x52c39384950162) (w 0x1f6c40a8365076e 0x6c03981670ee6 0xb34179862b117a 0x5b401483a115ba)) (q (w 0x18b4420801b00e6 0x73a09ec2cd05e6 0xf443086e70fbe 0xc8c1968037045e) (w 0x221420781810392 0x112c080815d02b6 0xf141e0839307ba 0xbcc3148857027a)))) (q (q (q (w 0x2ac06788ab059a 0xa4259807302da 0x3e4051403d8036 0x240c14c823f0406) (w 0x2944938add09a6 0x17341be866f0b06 0x107c45786c11082 0x18bc2e48909082e)) (q (w 0x15ac3c786290c5a 0x1c543d682e106be 0xf43d2879b0dae 0x15427980290742) (w 0x5b40b380cf0862 0x27a01ec01b00e6 0xf441ee85650726 0x404314844b0d82))) (q (q (w 0xb2c133894505e6 0x1ba439587af1056 0x6c0b3816d007a 0x33c455802900e6) (w 0x4342db403d8156 0x37407184d50c7e 0x1c8c20b841f06fa 0x22cc48589090f0a)) (q (w 0x12fc039801b02ce 0x99c16687d10ed6 0x207c50987a71036 0x23fa01ec045007a) (w 0x1b04080809f90ce 0xbcc375862909aa 0x1cc00d82cd02ce 0x1bd4384804504ce))))) (q (q (q (q (w 0x2ac067803d0e16 0x27dc25b8926807b 0xc3436083c10cb6 0xdf43148acb0f96) (w 0x142c262851908c2 0x24341af8417083e 0x59c57883c30142 0xa4039801b008a)) (q (w 0x22c43488ae700aa 0x17c3c940a18732 0x18a442582190daa 0x79403485bf05ee) (w 0x102c4c485f30392 0xc4c0148393097a 0x15400d8073026e 0x9cc32c40a387ba))) (q (q (w 0x114051819f033a 0x1cc09b816702da 0x4dc22583e30036 0xf405080ab00e6) (w 0x148c4fb403d826a 0x17c56583c10143 0x15401e8029097a 0x1cc022816d159a)) (q (w 0x102c225405f8036 0x6c23b807302b6 0x26cc17740a3807a 0x240429181eb06de) (w 0x29602a803d0d26 0x2a4c31788eb11dd 0xa41d0810106ca 0x59c052804502da)))) (q (q (q (w 0xf400d847700e6 0x6c0df803c8157 0x151c1c686e4819f 0x16fc17b862f11d6) (w 0x58403480cf0326 0x14ac20780ab07c6 0xf34487833d0a16 0xe1c1d080a513d2)) (q (w 0xd9c0b681670052 0x28c0398045097a 0x15423b88b71156 0xa602f801b007a) (w 0xf8c487850102bd 0x4dc226844b07ba 0x11dc02a80730052 0x6e01e801b00be))) (q (q (w 0x147c4014029909e 0x1ba201ec8250fea 0x16a428f404580ea 0x69c302821c80ab) (w 0x69414c405f8036 0x28e4fa880a80e7 0x1ffa052c0770029 0x1842055c7e7075a)) (q (w 0x161c39f40cf86ba 0x6c31940f98fee 0x4d62918346821b 0x4f639d83ad0e8d) (w 0x1f020a5c01b0b89 0x29c43fa415390f2 0x6c02a815682b7 0x57e128885280ab))))))) (q (q (q (q (q (q (w 0x1fd43f78a9909f5 0x28e051880e830f 0x6220c9c1211385 0xb1446041b983c6) (w 0x6ee17b82f30462 0x1d120dfc01b0bc1 0xe1403641cf93ba 0x552101c8bf0a46)) (q (w 0x6c0ac41558036 0x83e00d84ac82b3 0x55a10cc01b0951 0x6c21d41578036) (w 0x8de00d84aa8447 0xe6a11ec01b0879 0x6c1cb42ef8036 0xd3600d839e8677))) (q (q (w 0x20ea1a8c01b11cd 0x6c2de435b8036 0xd9e00d862086cb 0x17c21b7c01b0b75) (w 0x6c36243878036 0xe5e00d8650871b 0x16921ccc01b0d91 0x6c35b439b8036)) (q (w 0xede00d8872873f 0xfa038c01b00e1 0x6c1a5403f8036 0xf0e00d88548697) (w 0x1bc213ec01b04f9 0x6c42f43c78036 0xf7e00d868a879f 0xe721fec01b0ef1)))) (q (q (q (w 0x6c389439d8036 0x107e00d86788803 0x19da215c01b1475 0x6c34c443b8036) (w 0x10fe00d8a46887b 0x10ca220c01b105d 0x6c52b44338036 0x11be00d86be88db)) (q (w 0x22a223ac01b1301 0x6c45c44958036 0x128600d85ae893f 0x20b2251c01b14e9) (w 0x6c53b44a98036 0x12b600d8aac8957 0x2a52259c01b1555 0x6c54b44b78036))) (q (q (w 0x13a600d8a1a89ab 0x29ea275c01b1565 0x6c2be45018036 0x146600d89d48a27) (w 0x125a295c01b1375 0x6c36544978036 0x15f600d8aa08a63 0x2ada2c3c01b1415)) (q (w 0x6c3c545a58036 0x16be00d8a888b53 0xe6200dc01b06e1 0x19941cc4371951a) (w 0x8a4018822a8b77 0x5543098a448063 0x16fe03a81588b7b 0x171620a841b0c7d))))) (q (q (q (q (w 0x8da1f4c3e91245 0x1ca22e4c3a308aa 0x1b9a2e6c82b05c2 0x41c0ab45db8492) (w 0x17c646382368bc3 0x36c07d80af02a9 0x17ce4358386815f 0x18d22ffc8bd072d)) (q (w 0xec436c460583ca 0x184e2b587c48c17 0x78c4aa86350019 0x8dc46385188c3f) (w 0xfdc2074621875e 0x141429389888c57 0x3cc078889c8a4f 0x46c084888c8c5b))) (q (q (w 0xa26144859e8c5f 0xdaa319ca850a41 0x21ac0ab43818702 0x1c50446358cae) (w 0x360ef8007801a 0x1eaa0efc9af0c89 0x734319465184ce 0x7e4157463383aa)) (q (w 0x12242fc46578402 0x19660fc84908913 0x16e232dc45f0cdd 0x198c4514675847e) (w 0x18d4177467788ee 0x25ac1a981010c6b 0x4c00a4679888e 0xe841774015801e)))) (q (q (q (w 0x17942288653096a 0x1561ae815700aa 0xf8619088bb07c1 0x1ee43d186b10e3d) (w 0x148c43283848bcb 0x140c1bf89f68cf7 0x1a4647a838c8d17 0x114411b46978ac6)) (q (w 0x1a760f281ba8d33 0x15a42c6859d0fe9 0x151a34fc2c50a16 0x25fc1cb46a78492) (w 0x4ae095839a8d53 0x19fa355c6810735 0x274a33fc50d0052 0x9ca356c2c50ad2))) (q (q (w 0xefc11b46af8192 0x9dc059840c877f 0x186417982950532 0xe1c12282410c62) (w 0x9dc20646b787fa 0x18061248600881b 0x1876173861d0b39 0x26a235dc1e51149)) (q (w 0xe6235ec553149a 0xd7409546bf8caa 0x56407381028257 0x16c15e46c182ae) (w 0x29bc35e405b857e 0x17fe2ff85968d7b 0x12c00e81cd1255 0x179c1db8157055e)))))) (q (q (q (q (q (w 0x1b161cb88970732 0x10be31486a5085d 0xe961d483a50c7d 0xe721d4c5f302ad) (w 0x11641ce46c988d6 0x44416584a88d97 0x1bc61d783c28dab 0x640fd82791255)) (q (w 0xbdc05780fb036a 0x17fa00cc15901fa 0x15ac20f40af859a 0x3f61e280a681f7) (w 0x1e220dac4270a51 0x64179427992f6 0xf1635584fe8033 0x1eaa213c3fd0e69))) (q (q (w 0x2392294c7ff0236 0xe7a297c1950a5e 0xb1c2d845ff84ce 0x4340a88a5d055a) (w 0x9961c385c304ca 0x26c2156c19b05d1 0xba600581390ab2 0x3fa2acc483143d)) (q (w 0x8bc01f40418082 0x299c09a867a8d57 0x1c4e042834c8cf7 0x1a8a1c4c4810711) (w 0x12e434b4481849a 0x200403187fc8d2f 0x1d5e1fc83e48e9f 0x1ee23b8c9e50e7d)))) (q (q (q (w 0x281c40547759322 0xb84367457b8af6 0x1dfe0f285048ef3 0x1e161cb84b913b5) (w 0x21ea3c5c8410719 0x1a5c3e1478f8be6 0xadc51546978f7e 0x1e5e14182728f27)) (q (w 0x17e23e5ca691379 0x5ec4ec45f988fe 0xab429a47d588ee 0xf744b5453593f2) (w 0x3bc02047e3862e 0x207e43a803e81df 0xc42045c2eb0115 0x4cc13f43118636))) (q (q (w 0xe26502838884ff 0x186a3f1c31f0fc5 0x132c036461b8996 0xe1645f838480db) (w 0x14ca003c1a1000d 0x4cc30f41a18a6a 0x14d60c086328a67 0x14ca30fc8bb0cf1)) (q (w 0x79429345338122 0x12400f85d68a4f 0x18ce1188a58803f 0x1f52136c0e504d9) (w 0x824472467987ba 0x8f42af8a0c8fab 0x117c22e863c8abf 0x116022874a905b))))) (q (q (q (q (w 0x20be1e18abd0295 0x1542418c2830d45 0x149434585550382 0x46c3cf41c18706) (w 0x55a292c73b0fce 0x25a215c42b1572 0x4aa2a8c0050016 0x1fdc3f488090146)) (q (w 0x20ee1d7839c906f 0x202a05cc0b907d1 0x1e2c31243e98c4a 0x7060e080a08f17) (w 0x21410984fb0fdd 0xe6406685e702ae 0x22441cc4845872e 0xbba259c4b31097))) (q (q (w 0x1b42341c4f90d06 0x1e3a368c7470492 0x1ed436c879900ea 0x1fc2426c7350f6e) (w 0x32a427c747010a 0xb843d740cb81d6 0x1202075c8d10e2a 0x1a402f448184a2)) (q (w 0x1b63c8806c90ab 0x215e0b080d91225 0x217e3e083ad0f69 0x1eaa00cc0490031) (w 0xe9c5274863875a 0x522433c219041e 0x17442dc80d303fa 0x1efa069c30d0c7e)))) (q (q (q (w 0x1e343e0414985ee 0xc361fe87b683fb 0xbba2e8c5bb0a3d 0x290c38a478d86ba) (w 0x1ef445148698212 0x1c6445147bd8f66 0x1e82391c48d0e46 0x207a434ca3910d2)) (q (w 0x1bec37b87070d3a 0x152e2a5871a903f 0x13e2438c1d10951 0x1efc1ae839b0d02) (w 0xec435348738f6e 0xc46188817a8d4f 0xa22013c02709ad 0x116453042898516))) (q (q (w 0xa2e0a583c31406 0x79418483050a11 0x13e243dc69d10f3 0x1ea2441c37306f6) (w 0x74443748858972 0xfc0e4805e911b 0x22a603489a70a3a 0xd74457c4b90789)) (q (w 0xfc4b087b50f7e 0x1962458c43100be 0x13e43b2837b0762 0x15bc2b580cd0c06) (w 0xe341ae84b9132a 0x1b643df8697072e 0x1d5404789610f6a 0xdee03488b10862)))))))) (q (q (q (q (q (q (q (w 0x69c1c386190529 0xb0c12d837b007e 0x22a400588b10392 0xdee0b08069097a) (w 0x28232cc5fb03b5 0xd22454c523123a 0xf4c506804f064e 0xd34441833107ae)) (q (w 0x1e3421b84b90a3e 0xe6c340865306ba 0xe721a4c3990cca 0x211439a48b1874e) (w 0xba428e8101026e 0x74427a87b70f32 0x14243df835d0972 0x12f43e1849f06a6))) (q (q (w 0x1ed4108805f0392 0x137c27085b285d3 0x1bdc07087348b67 0x1ee40ba816d0946) (w 0x128e108885f0ba6 0x160420884a71421 0x1f1407d856b08a2 0x141428584a3114a)) (q (w 0xe842d98aa50f7e 0x1f0c25e82e905de 0x17c24f81c90462 0xe6c42e86530f6a) (w 0x215a174c0290d4a 0x117432d44a3826e 0x9a421c871711ee 0x1edc14a81010242)))) (q (q (q (w 0x260c3cc84a310ae 0x1a403e89990106 0x1ec43dd87b505d2 0x19940d387c30eaa) (w 0xba61c386190732 0x217419284e509b5 0x1ed40d3839b05d2 0x8e611c883e85d3)) (q (w 0x202c40488e112e5 0x16ce45b88308947 0x2ba32dc7370c49 0xd2e1a5839d0a7e) (w 0x1e2a418c38b09f9 0x9241fe48458ad6 0x14e629c850490af 0x27c429981e31251))) (q (q (w 0x1b8c12487be8a67 0x614506876e9167 0x6544d148b58302 0x20242e887e8832b) (w 0x1f563ea80309173 0x5640aa806f0225 0x22fe114803e80df 0x176e0b985db0f85)) (q (w 0x1252462c89511c5 0x59c39488c785c2 0x289c0f048cf9056 0x12f40f0c1e50a72) (w 0x24c04886468a73 0x23564e3851c91a3 0x1aca46fc41d0e11 0x125c13d81fb07e6))))) (q (q (q (q (w 0xde424a83fd06de 0x1ddc4258219041e 0x1c2420e87c30fbe 0x114c1d3863e841f) (w 0x17242e2814b0786 0xff21f9c3991122 0xff43e145c5846a 0xa7c0b686e69097)) (q (w 0x1e541c386310f86 0x1252471c20f101a 0x41447b888905b2 0x36c06f81730e52) (w 0x2144c7883f02ae 0x1d2411c86e710d6 0x1ddc3ef881911c6 0x1c24107880d070e))) (q (q (w 0x83e3f987950f86 0x1e5414f81750dcd 0xa4314820f0f86 0x1e5425b87c28473) (w 0xedc05a823c91c7 0x23961cc8665022a 0x192473c16f041d 0x232c2e380d105b2)) (q (w 0x16d447b863f08ca 0xcc401283a30206 0x8cc042871305de 0x34a032c1050162) (w 0x21fc170859507e2 0x87427b84dc81a3 0x22ec09a8823034e 0xe8c1c580d11056)))) (q (q (q (w 0x11440a5839d1162 0x20040328353089a 0x2c447387290212 0x55c11882350202) (w 0x1fcc042898f107e 0x180c42488bd0c52 0xe1c2ee85e70caa 0xe341cd83970052)) (q (w 0x20643ef87770732 0x3d43ca87e11036 0x83c11c87c3101a 0x19647188270136) (w 0xd4c22885f105dd 0x111a04dc44f0896 0x177c1a9866d0d32 0x26c08081570c6a))) (q (q (w 0x1b9c29887c28137 0x83a032c79500ca 0x196032874902d2 0x1f0c03285310dcd) (w 0xc4ad40658f2a 0x15da048c09103ce 0xb1c17b88190eee 0x28742a2877e81a3)) (q (w 0x1f8427080d10f5a 0x14ca068c2c500ca 0x34e03287e11036 0x1f0a07ac2f50f85) (w 0xbc436410388de 0x3641db4105806a 0x83e09987490202 0x1b9c3f985bf0e91)))))) (q (q (q (q (q (w 0x8e603283eb13de 0xcc60d180d9153d 0xcc415d82c50205 0x1d241a88069045e) (w 0x186411c823101a6 0x3641cc83870bce 0x34e107806503c6 0x27c416284950f85)) (q (w 0x34c32380c100ca 0x7c0aa40c18fc2 0xff200fc7df02b2 0x1944eb80d38462) (w 0x245a060c0c10f86 0x8c407a41038202 0x142c129855481eb 0x8e64b88692841f))) (q (q (w 0xd1c15dc3850aa9 0xe160ee82ac8663 0x1adc070801f052d 0xb2c16c816d0e92) (w 0x5d42ed87090e52 0x92444985e70dce 0x1ddc1fe838d0732 0x724113401f9032)) (q (w 0x166c2b48624844f 0x210427085430a16 0x1144014868f071a 0x13841e343eb873a) (w 0xfae41183eb1056 0x28740c782d10f59 0x14f42c982c503f6 0x1f8440c8777036e)))) (q (q (q (w 0x97441c42d180ca 0x146c29c87ad03b2 0x1f7c3bb85470b1e 0xa434780650422) (w 0x13cc29d8397112e 0x15fc16843f19056 0xfbc01486b507e2 0x292c2fd83eb0786)) (q (w 0x20ac40c839d0fbe 0x1eb412e81d885a3 0x13cc03282110a72 0x16e20ecc397112e) (w 0x7fc2c581d907fe 0xb442a185490b1e 0x1ddc5258a4f0bf6 0xe3442088190fbe))) (q (q (w 0x14ec1ce80290d1e 0xf0c20c882b07d6 0x20643ef825483b3 0x162427980290d1e) (w 0xfbc1f581d90832 0x1eb20ecc3c3073a 0x1943f0869d0c92 0xa431487c304bb)) (q (w 0x100c23488a485a3 0x220448784bd0386 0x1a4c46f84f1038a 0x20ac4df8523026a) (w 0x104403287e105a2 0x209c1ce84510786 0x23342c141c383b2 0x71626f87c305e6))))) (q (q (q (q (w 0x134c1ba8abf0529 0xa52168c4fb09fa 0x23040d187ad0546 0x160c16881c90452) (w 0xb140fd859f0ad2 0x1f7c3bb83fd05e6 0x224c42080650fc2 0x1a040148629071a)) (q (w 0x142c3e184510736 0xe3442081c50aa6 0xfbc22880290c52 0x209c0e18823073a) (w 0x12520e1c3c303b2 0x9b414a41c58eda 0x71403981a50c92 0x224c40c877710fe))) (q (q (w 0x1f0c0148629071a 0x293c0b1860d0e92 0x107420c87091496 0x70c41586c90e52) (w 0xe741e188190fbe 0x1fca0e1c7c301a6 0x8944d041d9875a 0x72441887f284db)) (q (w 0x6f426d826d0456 0x142c1cd868100ca 0x209c2ab84df0aaa 0xe841c6860303b2) (w 0xe2c3f9426d8386 0x72427e84db05a3 0x1a04032826d0452 0x208c2aa850b0736)))) (q (q (q (w 0x209c2ab84df14ce 0xe841c6860303b2 0x9b61fe82310386 0xcdc209827b10b1) (w 0xbcc24b858303f6 0xa4314838d1082 0x72427e83730717 0x9b40d181b30452)) (q (w 0x155c285882309be 0x764413855514ce 0x19440c87df0eee 0x70c1d0839b0d02) (w 0x47a114c3fd0462 0x208c1af864906ba 0x1f7c3bb825d01ce 0x2b40ab835100a2))) (q (q (w 0x1fcc3238749069a 0x194044808d011e 0xe6c32980290c52 0x8a441583990bce) (w 0x104c0a5408980d2 0xed40c78a4b0c7a 0x21fc388823f0776 0x136a046c0290c52)) (q (w 0xbcc0fd824b036e 0x844044822d0346 0x14ec118838d0c06 0xa4314887f00ca) (w 0x8a4415808d0dce 0x1f7c40c81c307fa 0x12c4cd40898eee 0x163408184fd02ae))))))) (q (q (q (q (q (q (w 0xa5414c80e701ca 0x6dc0d987490b06 0xb140fd824b02ca 0x192417987290f5a) (w 0x1ddc12e882306be 0x19410888190fbe 0x1a041c688931082 0x21fc1cc85e70736)) (q (w 0xb4437380290c52 0x1ddc29d808d0112 0xff40e188190fbe 0x209a044c2291056) (w 0x1f0c0e1808903b2 0x1254152810c8113 0x121c2e6408d876e 0x20343f0881b1146))) (q (q (w 0x8c442541c38112 0x209c42b86e683b3 0xb1408142298f86 0x10fc179810d0f5a) (w 0x1ca438480e10802 0x5b40b981750e92 0xa43148089101a 0x2002081c38710d6)) (q (w 0x234c468836d135a 0x59c11689eb0f1a 0xa643a481a30942 0x22440680650956) (w 0x19541c386191046 0xb141fe87f30732 0x4ac400423f892a 0x6ec28581c9138e)))) (q (q (q (w 0x59c46788d31262 0xb1411f80e10e92 0x1943f08709092a 0x18a44118089101a) (w 0x200211fc7f30052 0x259c17781010b82 0x1ca43a480750ed2 0x1fcc11f817102d6)) (q (w 0x1b9c11483930782 0x21ac32a84b10206 0x7643e183870732 0x20343f0881b0742) (w 0x3d445641038112 0x228c0e1882b0b2e 0x20343f0881b08a2 0x104421740f58112))) (q (q (w 0x18a435a80f5096a 0x22440681030052 0x1843e140f58f86 0x1ca441580290d6a) (w 0x12d424584511146 0x22440687e11036 0x3d441381031046 0x100400c81588207)) (q (w 0x5d43a4870901c2 0x21ac12486e702da 0xe1c1fe86290baa 0x40c20887c30052) (w 0x203440c87df0eee 0x6607a88270112 0x224406801f0929 0xfdc1fd83e4803f))))) (q (q (q (q (w 0xd044ec840f08ee 0x234c2ab88e90182 0xff424a8231058a 0xc5c00f88270726) (w 0x1f84044880d0032 0x12343c840c19036 0x7c41383930182 0x2244068019062e)) (q (w 0x2462060c81b0fc2 0x13b41fe82310faa 0x209c1c980c10eb6 0x1943f0881b003e) (w 0xc5c18a8089101a 0x125200cc7c30032 0x1a943e1825d01a2 0x12f401486290d1e))) (q (q (w 0x19ec415401f8032 0x18a411882c504ba 0x1f0c01483fd092a 0x7c41380191036) (w 0x7e2a680308033 0xaa2018c1110e2d 0xf44226806586a6 0x159a044ca510906)) (q (w 0x23dc31b826307aa 0x148424886850d0e 0x840ff81b70a7a 0x87423a8335009a) (w 0x21741c3860713fa 0xddc1cb85ad0736 0x19fa060c4b9078a 0x104424b40d18ad6)))) (q (q (q (w 0x40e38384e101eb 0x108c08183930e5d 0xdba081c7030df6 0x15ac00c41c38822) (w 0x40c38581c303b3 0x121c06983468207 0x165428582e10dd6 0x1bec38184510b22)) (q (w 0xd8408f42298e16 0x12ac177878d0162 0x59c37680750ed2 0x21ac37c86ef0282) (w 0x2c61cd8653070e 0x1c4058835f0dd5 0x1bf41d083c90d9a 0x1ad43298229096a))) (q (q (w 0xe1c014839b0c62 0x76437b82a10206 0x2302038c70b0e0a 0x114416284b50a9e) (w 0x142c35a841f0b26 0x643bf856b0052 0x40c37d81e5097a 0xd4c4ab40b18e16)) (q (w 0x1dc02f82ef0392 0x1bf41d083c90d9a 0xe6c3298103096a 0x155407e868a80ef) (w 0x14140e4886f0462 0x1dc22885910a16 0xe1c01486070d6a 0x1c2c37d8703097a)))))) (q (q (q (q (q (w 0x1c2c0ec80b10de6 0x192437b407180e2 0x1bd438583870c62 0x1afc4e0407180e2) (w 0x8c41fe86f680ef 0x228c19583410606 0x1bec381810313b2 0xf4421b40b180e2)) (q (w 0x25dc29886f281fb 0x3b437a86cd0dee 0x1bb4080811102da 0x103c2dd86150446) (w 0x1c141ae80b101fa 0x228c22886fd0cc6 0x123437584770dfe 0x1bec381810313b2))) (q (q (w 0x24e437a40b180e2 0x42408d850b0dd6 0x12e41ae80550d06 0x6437f80a10e0a) (w 0x1d41d0831b097a 0x12d41e486cd0dda 0x1c405884850dfa 0xf7430f40558206)) (q (w 0x1c0c376807500aa 0x1bf41d083170df6 0x121425a83c90d9a 0x15608180710162) (w 0x7ac480815f0019 0x24ec02e815d035e 0xf743f1836907c2 0xc5c25e86fb0e06)))) (q (q (q (w 0x1c405884850636 0xb643a6400d80aa 0xf14121804b0596 0xff44ca8531092a) (w 0xf2436683a10e02 0x1bdc0b386eb096a 0xd7400c84b900aa 0xc6c25e80a10e0a)) (q (w 0x1c405884850dfa 0x3600686ff0206 0x1c1c0b688570d99 0x189202ac6f7001a) (w 0x1a94375870b122a 0xa416282cb059a 0xbd202ec6f709aa 0x274c33082c50c12))) (q (q (w 0xfc19983850842 0x1c1425c8aa509ae 0x1bdc25287010dde 0xe6c42e84eb09c2) (w 0x15bc2b483870c62 0x18942b5870b0ada 0x34383838d1082 0xe1c318881f0032)) (q (w 0x192c3854071801a 0x192431286ff092a 0x17431486a50236 0x6403886f50052) (w 0x1bb437b800d0e0e 0x12e4067400d80aa 0x114c22a866e80ab 0x1c6062896e80bb))))) (q (q (q (q (w 0x286134825f10b5 0x3fc143802d0085 0x384006402d881e 0xc5429682ba801b) (w 0x2c623b844a8087 0x2ba2062c4771155 0x1e0403b40cf8b32 0x266c2fb83270c6e)) (q (w 0x180c1ae83c503ae 0x3443e040ed871a 0x109a068c7c50f7e 0xea207ec7350da2) (w 0x13844104103810a 0x47e3a987c08213 0x1f22052c0a511b5 0x52a0aec739010a))) (q (q (w 0x76620e836f124a 0x8f20a9c1530f55 0x1fdc4048a3d0b76 0x2a02114c1370202) (w 0x12541ce815b075a 0x1eda0adc8ed106e 0x5241fe823f9586 0xa41cd86290d02)) (q (w 0x21b40e4823104bb 0x64049822f045a 0x157a117c9c3026e 0x1174359426386ba) (w 0x1f1c38d89fd08be 0x13ea131c18304c6 0x92412184d10922 0x1c7436f82e10972)))) (q (q (q (w 0x9b60fd818304c6 0x13fc27d83570921 0xb8425c82490486 0x7ec38e87e70dbe) (w 0xd6435985828553 0x88c17f83d30aba 0x1a9413682a9037e 0x21741cc86650052)) (q (w 0x7ec0c1839b0d02 0x103c14883e484db 0x28cc410804302f6 0x9b440988b311ae) (w 0x7240ee821f056e 0x4040dd83fd092a 0x6401486290346 0x7e4359404384b6))) (q (q (w 0xf4c28f84d110e6 0x1ed425c89fd047e 0x1ec43db87bf0b0e 0xa540c1825f0086) (w 0x140b5816d053a 0x3cc08081930012 0x8bc0d580370346 0x1a0442e83990cca)) (q (w 0x641c688930736 0x147a021c9c3026e 0x1ee43da82bb9372 0x8ac11881bb061a) (w 0xc7c1488a1485a3 0xce454d429187ca 0x8641e1826306f2 0xe6433280290cda))))))))) (q (q (q (q (q (q (q (q (w 0x8a41cd868110ba 0x125c499855d036e 0xa4420784110b0a 0x7ec1368169053a) (w 0xadc11f83fd092a 0x2416881c903ba 0x1a9431481ab0202 0x1a041cc86650052)) (q (w 0xa5412f825b0736 0x64c04980370086 0xe34449800501e6 0x8bc0d189c3026e) (w 0x126c21c40378032 0x1ff439287ef08b2 0x60c01b88111012 0x64c00b8043052a))) (q (q (w 0x19b411781a30202 0x224c1cc86650052 0x270c09b8019071a 0x4dc00184bd12c2) (w 0x2abc40740039386 0x10e51e84a2806f 0x26aa0c9c4610ba1 0xb140d5c003092a)) (q (w 0xc4ad4229857a 0x167c2288348845f 0x8bc034801900e2 0xad40d582e11132) (w 0x230c13f89ab0452 0x236c31382f902fa 0x63409b89610cd6 0x1c6001812f0266)))) (q (q (q (w 0x6ae0e488af0031 0x230c46d835d00e2 0x63409b89610cd6 0x1c6001812f0266) (w 0x1c41ae81ab0a39 0x226a114c00311b6 0x1c4001822911aa 0x19ac0f2851c8453)) (q (w 0x8a603880030452 0x1dfc443850b0b2d 0x114425e83530c42 0x1b643db8ae911e2) (w 0xa435a849506f6 0x3c40b0808f00d2 0x1abc1148965058a 0x8be038892d0586))) (q (q (w 0xb1411784950f69 0x1efa117c22912ca 0x2594162822f092a 0x6c412422f8452) (w 0x98e208838906ca 0x103c1968ae114b5 0x524459882104c6 0x4c00180290c52)) (q (w 0x3c40b08221011e 0x79411487bf00e2 0xb1424a4263845e 0x324148c2bf04db) (w 0x8bc0f287bf04c6 0x8be00c80710452 0x1eda131c56b0b05 0x1a7c27d42d186f6))))) (q (q (q (q (w 0x50415484b9141a 0xdbc1b2856f05c6 0x1a0401486a51516 0x6cc0bf81fb0736) (w 0x58c0b5815a8553 0x1a8c3c481c7053a 0xcb418c83430606 0xa541548411081e)) (q (w 0x724112825b04de 0x6ec11882bf146a 0xb4424a83fd058a 0x23c00982a11362) (w 0x18a40b080190006 0x3c41c688930052 0x8bc27980710452 0x32414882d082b7))) (q (q (w 0x640ad83e3038f 0x56e038822901e2 0x3c41f181c70031 0x3d420741c780e2) (w 0x71c26f800315c2 0x25dc11480f102b6 0x11b4157400380e2 0x1c6088846105ae)) (q (w 0x620adc83b0f69 0x1e143f741c78bfe 0x8a61e787a8844b 0x8be3a288dd13c5) (w 0x1ea2148c4e113f9 0xee4511429d954a 0xabe13386968553 0x1eac3d185a50f3d)))) (q (q (q (w 0xb5e285859285a3 0x14ba17cc4570739 0x1f3a105c64f0416 0x114423b88bb046e) (w 0x1efc07b87a88607 0x1eda07bc7fd0e4a 0x210c17940318062 0x232c1fe430d8b06)) (q (w 0x20c03e85b5062b 0x72413682bc8637 0x9a43d4831b00be 0xa544c1825b04be) (w 0x186440887d7034e 0x28414a431b870e 0x130c0d384b90eca 0x137417d8327154a))) (q (q (w 0x186425c81a7141a 0x1a041c68603070e 0x1a0445a831b0736 0x19f43e240a18736) (w 0x11dc45b431b81d6 0x67c1fe89a4863f 0x2814118819d0332 0xe344208625102e)) (q (w 0x67c0ce8199133a 0xd06001803e8673 0xc4d280a1007d 0x147c3a181110f4e) (w 0x67c1cb88c90c2a 0xc64391819d0332 0xc7c3fd88b708a2 0x27dc3f688130672)))))) (q (q (q (q (q (w 0xc7c266831d0992 0x1672050c0190672 0x269426684cf04da 0xc660ce819f0332) (w 0x1e2a18ec50d0f09 0x6740cc8319133a 0xe842658817033e 0x7142738582863f)) (q (w 0x210420c863f0673 0xe341e1846308ce 0x1dac25f899d073a 0x1df405088070fa2) (w 0x67c0cc89a50632 0x2782050c31f033a 0xaa41ce419988f2 0x67e214800c833b))) (q (q (w 0xc6645384791155 0x3ae18d80eb0f31 0x1cd218dc1d100bd 0x284190431f892a) (w 0xd0e05088a28643 0x13ba1acc0a10849 0x2840bd43698142 0xdbe050839282f7)) (q (w 0x421b9c0a10859 0x2844a640118142 0xe26050896a86f7 0x26f21c9c0a113b1) (w 0x28451b43a98142 0xd8e05083628777 0x29a1e0c0a112e1 0x28400340a78142)))) (q (q (q (w 0xf560508676800f 0x19e21f0c0a10f95 0x28418843eb8142 0xfbe05084808623) (w 0x8e20e0c0a10381 0x28433d42398142 0xc0e050830287e3 0xfc2050c0a113e5)) (q (w 0xbdc1798231058a 0xbfc180894687ef 0x1ec217fc0190d22 0x7c2ab823107fa) (w 0xbfc3cd81e50efe 0x1afc19d42ff897a 0xe8417e82fb0f8e 0x21741cd42ff85fe))) (q (q (w 0x1e0c0d384dd07f7 0xbfe18082fb05fe 0x135c26f80d30aa5 0x142c17d838d0c06) (w 0xc041cd868109f2 0x1ec417e82ff0fae 0xbec1fd875285fb 0xbee17e87db0602)) (q (w 0xc5c23b83450725 0xbdc319815885fb 0x55a17fc63110d6 0xf12180c07b0232) (w 0x159a1a2c4f300b2 0x8da1ffc4d711e6 0x18140d644038746 0x24b4003441f90da))))) (q (q (q (q (w 0x1e0f2860512aa 0x672210c41d0295 0xb8c22c819d85f6 0x1eaa211c241048a) (w 0x109641487c10c92 0x23da216c4b70fe1 0x10be17d808300fa 0x72415182bd0f55)) (q (w 0x9dc444842f043a 0xa541fe825b0166 0x20543b981a70532 0xe34449842d096e) (w 0x1254162839b1092 0x135c1998580885b 0x22a4480442f89ca 0x7a60f488a48873))) (q (q (w 0x17221fc28d121d 0x179c1d3830114ba 0xbec1cc83c30296 0x1741998076888f) (w 0x70203bc2fb094e 0x178c0aa41c18872 0x54c24a4439852e 0x6944c1445d8f82)) (q (w 0x39c02588f70b62 0xb4c16783b70bc2 0x10f42ff85e71126 0x2b41338399071a) (w 0x1d1c08088150ee6 0x1c9c09c87ab0262 0x49e00c82fb024e 0x10440bd82191015)))) (q (q (q (w 0x1a6c07087468263 0xd3414380690e0e 0x4c42078323065a 0x112c1a98451052e) (w 0x4c00285a7089e 0x195444981270fe2 0xa41cc838d0cda 0x2fc12d82710502)) (q (w 0x1400580130186 0x21ec01f40bf8192 0x26c4014842d0c52 0x3243e081270016) (w 0x12543e040bf817e 0x2fc09382bf058a 0x86625c88208263 0x1d1c38380e10219))) (q (q (w 0x35422e40e184ce 0x1eac09380e10196 0xf8c05f80190262 0x4c40b1845c817f) (w 0x20f437840cb817e 0x5940b386e51016 0x174c1fe40d58fe2 0x35439340e18f82)) (q (w 0x18a406587c10d62 0x2fc09887ab0052 0x202c2bd86ca817f 0x5a40b1816b0e4e) (w 0x260a065c0bf0ffe 0x19d41f940d5834e 0x202c1fe8711112a 0x5940b386e50f82))))))) (q (q (q (q (q (q (w 0x20543b980290c52 0x2fc3ff80cb0e0e 0x1f02093c2fb0fe2 0x1c9c01486290d62) (w 0xb7454e4127824e 0x105420d83a305b2 0x52c1ce85c5092a 0x59439388770f82)) (q (w 0x2c00287f10132 0x58405f80cb0e0e 0xc01f80f1025e 0xe40581270f56) (w 0x1eac0b680e10681 0x245a001c003024e 0x38608680cb84da 0x1eac29482670871))) (q (q (w 0x49c09280e0824f 0x209c0b8800d0f82 0x38605f80030e8e 0x1d1c0708a83076d) (w 0x32092c0bf0006 0x1d1c092812782ea 0x1d41b841258006 0x1ffc3f881250dca)) (q (w 0x1d1c05f80e10e4e 0x248450640bf8006 0xbec42d40e186ba 0x617d8000824b) (w 0x16da138c2fb0b69 0xbec12a428185f6 0xa1e17d866684ab 0x18f2167c2fb0c6d)))) (q (q (q (w 0xbec337441585f6 0x10e617d863e8837 0x16aa225c2fb11ed 0xbec428444f85f6) (w 0x118617d899a88bf 0x2992234c2fb0d65 0xbec52e446d85f6 0x44e17d81128903)) (q (w 0x241a232c2fb08c9 0xbec2eb448785f6 0x123617d8a728917 0x1b12250c2fb0a69) (w 0xbec13244a785f6 0x12c617d86c084cb 0x20b21d2c2fb0749 0xbec04344bf85f6))) (q (q (w 0xaa617d82a8810f 0xd22264c2fb10cd 0xbec1f9434985f6 0x132e17d88c487e7) (w 0xe2a037c2fb00dd 0xbec060438b85f6 0x3b617d80ec8183 0x172266c2fb1521)) (q (w 0x20d41c3405d85f6 0xb7c23442fb834e 0x135e0a78868899f 0x6d217ec0c505f9) (w 0x3141f540a18142 0xfae4da8526836b 0x1e6438b85f30bc1 0x137626a879889b7))))) (q (q (q (q (w 0x283427c81f908c1 0xfec4fe44ef86ba 0x13c623b890087f7 0x1c1a27bc3610f0d) (w 0x112c3a380dd02c6 0x54c16385b10902 0x146e3b988150f56 0x1f02293c44b0b61)) (q (w 0xeb404d452984a6 0x14b606087848137 0x1f720f8c67303e1 0x11d426f853d0aa6) (w 0x8143c283fb0412 0x6240e4866b03da 0x3ea102c03f034e 0x226c0b6889f08ae))) (q (q (w 0x17c0ae80a511e2 0xfc183888b1132 0xc140c685030a16 0x8ee11d87b28413) (w 0xfc0d3803f08ea 0x72410282090cba 0x6340c4830503e2 0x40418941f18032)) (q (w 0x1f240c4420582ae 0x11d608d85fe8413 0x2b043ec81e51142 0x6240e4839b0d02) (w 0x6444d820903e2 0x14be20889048a07 0x58c14083f3035d 0x227c4a4829b0352)))) (q (q (q (w 0x474088866902ce 0x17fc13381010092 0x2b043ec81e51142 0xe6c1c686811126) (w 0x72428187390032 0x1a4104862702fa 0x1260c481f11136 0x66444c88c70cd1)) (q (w 0x13f208ec307018a 0xe841c787dd041e 0x22ac2288303091e 0x224434088c70fca) (w 0xc3c0e483990736 0x47444f866b0cd2 0x7c403a86db10f2 0x62410480490c82))) (q (q (w 0x4740948312823b 0x12444e82a10862 0x364297411d8312 0x40422883b70296) (w 0x12432083131156 0xc6418941298312 0x12408e81290f9e 0x4040e3411d8312)) (q (w 0x23c445081c90626 0xc14183811d0253 0x4a2024c1890092 0x4760c48305060e) (w 0x812094c10102ad 0x190402483990bce 0x6aa024c189023a 0x21e4335820906ba)))))) (q (q (q (q (q (w 0x12444d81f10312 0x5f623a8640823b 0x142c35381650db5 0x63444588650cba) (w 0x99c13e41ab860a 0x1b5433481ab1132 0x2b043ec817d113a 0xe6c34786810032)) (q (w 0x72408e88a10052 0x624024889b0412 0x5f62698562823b 0xe7200dc4510035) (w 0x19541d182ef06ea 0xc9c1a641ab8732 0x46c3cc41af8102 0x112c02e41c78f6e))) (q (q (w 0xcec17780210666 0x1761808115086a 0x120422384130835 0x7c61cc85e70602) (w 0xb1c16481b30495 0x81617983fd052a 0x1c9a104c44f0c85 0x1d1a107c72b108a)) (q (w 0x3ac26a427d8cb6 0x8c42aa85d28607 0xc4e3188386861f 0xfa18cc5b90871) (w 0x17240f8433b84a6 0x10d6014866d0b5e 0x125a227c08108bd 0x209222fc3c30da6)))) (q (q (q (w 0x11442b4856b0b3e 0x249c269898288eb 0x1054232845505c6 0x125e0c785b90c72) (w 0x125c12f817d0529 0x11d42c181b7099a 0xa435288110ede 0xe1c30c83970b5a)) (q (w 0xb143df84130832 0x150430b41b783f6 0xe84118858309be 0xa542ad84d888eb) (w 0xe3430183870c32 0x69c12544978afe 0x125c0d9838b076a 0x11d42bf856f033a))) (q (q (w 0x12540fd81b7073a 0x1dbc20987bf0292 0xa435286291022 0x7760ee803e836f) (w 0x52a23ac605007d 0x6ec01f401b8036 0x1e003803e8377 0x142224bc8470fed)) (q (w 0x134e0098305023a 0x13f639a85a90e8d 0xf0a0cac24d0329 0x18a4324424d8772) (w 0x5fc10e43b98052 0x8ac01f421d8302 0xe741c782228457 0x7c624d81f08a07))))) (q (q (q (q (w 0xe6444885c90f4a 0x130407088108a5f 0x99c10245338d0a 0x14be29787a28a6b) (w 0x126c21a84810a65 0xc0445a88910b92 0x14ce1cc85e7076e 0xf6a29cc1c90951)) (q (w 0x75413240018002 0x260c07382c90366 0x1e3c53183fd0bfe 0x1e7c29287ef0b5e) (w 0x53c3da87eb0ebe 0x1fd21edc3870c32 0x14963da879f0c92 0x16c22a0c3650f5d))) (q (q (w 0x106422345458902 0x5cc2de4435886a 0x21f2223c175001a 0x16a43d145478492) (w 0x10d621a85ae8a9b 0x156e1d18467046d 0xc8411c83f90711 0x4d62fc83f1026a)) (q (w 0x1c54075846b0875 0x20413242398f5e 0xd44120824500f6 0x3ac311426587fa) (w 0x114423c8477110e 0xe721c4c4a50862 0x1e7c3d187ab075a 0x1dec40e853487f3)))) (q (q (q (w 0x130c262864c88f3 0x10e420984c88a6b 0x1202264c55b0936 0x106c2f0836700f6) (w 0x18a43584367850e 0x39c0ac455b8052 0xd4422783b682b3 0x39c0728280889f)) (q (w 0x2a8c3d1444f889e 0x1fda2aec7a10f3e 0xc4c1fb455f9172 0x1c7439084348627) (w 0x17fc2ad854b0302 0x135c2ae85e510c2 0xe6433280290c52 0x17b221ac3870b86))) (q (q (w 0x2b043b2810d03e6 0x221429783fd05e6 0x1e943a8879f0f52 0x180c01486290f42) (w 0x5041cb80cd071a 0x46c2994435886a 0x20ec0d5836689af 0x81424d856d00ea)) (q (w 0x135c3b187f90e9e 0x179c014866d0c52 0xe3447a88930732 0xf6c3f341ab84ce) (w 0x1ff4042831a87b7 0x8120d5c4d70356 0x1d9c40280f90ed2 0x99c1ed81ab092e)))))))) (q (q (q (q (q (q (w 0x179c0148629086a 0x3341c688930732 0x100a07cc14f072e 0x63c2dc841508ca) (w 0x9dc2b141ab85b2 0x104c0d582e30ade 0x126c00d876503f6 0x1e8c44283fd05e6)) (q (w 0x16243d287510f3e 0x180c014866d0c52 0x149a18dc38d11ea 0x6940d484f701ca) (w 0x12e404682c70592 0x1c3c39082f3052a 0x224c01486290e4a 0xf6e2ad8267071a))) (q (q (w 0x1592201c2c505e5 0x18a44c283d106aa 0xd561c688f50052 0xd5424183db0e35) (w 0x17e418d82670ab6 0xc4c1cb80cd01f2 0x128207cc53b0b12 0x741e284f911ca)) (q (w 0x1d841be85af0f1e 0x89c01f431b89f2 0xac42ff806906ab 0x170c133811b0f1e) (w 0x15fc1ff42b1870e 0x1961e8806487b7 0x40408380890e3d 0x104c2b784228113)))) (q (q (q (w 0x15341fe82f3154e 0x1e8401486290d4a 0x1e943a887a30f56 0x16c2211c0f90b12) (w 0x10d608d81130ff2 0x17fc034821506a9 0x8c0d9843502ae 0xb1c16481a302fe)) (q (w 0xbcc14a8231011a 0xa4314826707fa 0xe3444983990bce 0x106412a44238846) (w 0x169421ac68f0826 0xeb43d2802907f2 0x13cc2c487ab0f3e 0x45c28d449781f2))) (q (q (w 0xb2407381a50ed2 0xbcc0468983040a 0x1dcc40a842d0ca2 0x179c01486290fe2) (w 0x8161c688930732 0x123c24d841304a9 0x135e29a83ad0b4a 0x10640ce82a904a9)) (q (w 0xbcc2d482c70826 0x20cc26b87eb07fa 0x13cc2c4820509c2 0x1a3c336862901f2) (w 0x125c1c686030052 0x142c1d28542833b 0x15b416285a30c12 0xbcc24185690ade))))) (q (q (q (q (w 0x1fa42f283e907fa 0x108c27088050ece 0x1a3c31480f91016 0x6760ce80290d4a) (w 0x104c12081ab050d 0x13441fe82f30eca 0x1e7c1fc82d10936 0x1d443d487ab110a)) (q (w 0xa433686290f4a 0x146a102c38d0c06 0x1d9427b80e70592 0x208425c808d092a) (w 0x3341c686030fe2 0x12e41ff408d872e 0x36420881b70553 0x138413382970b52))) (q (q (w 0x224c2c48205011a 0x3341c688f50c06 0x10c407c819d072e 0x8c4113408d8846) (w 0xe5401f854909fe 0x1a3c3f484b70722 0x55c0d180690052 0x2243a9829109c2)) (q (w 0x238440487a31016 0x23d40668423011a 0xe341cb85e70c06 0x22607c819d0732) (w 0x1e7c2b583390991 0x19b43d287510f5e 0x23604480290d4a 0x92c2d881130ed1)))) (q (q (q (w 0xb240d481b3034e 0x99c1798295058e 0xff4324881d0ef6 0x18a429d808d0a4a) (w 0x224c1cc85e70052 0x203a046c089071a 0x18a404687a30c92 0x121a046c0890052)) (q (w 0xbe424c84130832 0x3e601486b508ae 0x44e3d588450f5d 0x1a3c0cec4d70fe9) (w 0x13cc41480290cda 0x23404481130772 0x1384166830c8227 0x1e8c405880f0ad6))) (q (q (w 0x236044808d0226 0x104c23488830739 0x15042c182df099a 0x21fc21782f30eca) (w 0x18c43528603019a 0x15ac014838d072e 0x1ea43d78885070e 0xf62089c7a50ea2)) (q (w 0xfb42dc82b10cbe 0xb1c16481a301ca 0x8c408685670ac6 0x99c17989830eca) (w 0x186430188f507fa 0xe1c25c838d0c62 0x44c40e877b104a 0x13ea0d9c089011a)))))) (q (q (q (q (q (w 0x6ca102c1cd0a2a 0x22404681130772 0x3641e888f8811b 0x99c08685670b52) (w 0x20a425c87530646 0xe3447a8603104a 0x1e8c1dc880e8227 0x226044808d0367)) (q (w 0x2360e681ff09f5 0x80c2d082fd0701 0x7360f3852310ca 0x132c138806b02ad) (w 0x92c03780df01b6 0x1ba2035c18f0b62 0x36e121806f82e6 0x36c035853100dd))) (q (q (w 0xb240b8870b07fa 0x1ebc29d80eb058e 0xa4314877b103a 0x1ae24a83990bce) (w 0x1aa06dc00d1459 0xe4a06fc0890626 0x17e423b847b06e6 0x1d43b4842b0202)) (q (w 0x1b5c3cf81e782e2 0x1e741cc85e702ea 0x92c25589928407 0xb643b2800d0802) (w 0x179c29d814f0e2a 0x1e941c686030732 0xff40fd86f50ea2 0x9dc08642278422)))) (q (q (q (w 0x5043b2800d05c6 0x1e941c68603044e 0xff40fd88850ea2 0x2612101c2c50406) (w 0x6d62fc8477036a 0x5cc0a78aa90856 0x80c01f85310dae 0x22424a83990bce)) (q (w 0x79c38d40df81be 0x5c438c81750d9e 0x80e0ba86ce83cf 0x36e1c6889301b5) (w 0xb2c1cc85e703ce 0xbcc06f8089058a 0x22403580290c52 0x101c22387a080d7))) (q (q (w 0x2a9c42b85690dae 0x2243d58495058a 0x179c01486a500d6 0x215c10140df8732) (w 0xb2c06d817102a6 0x1ac04480df05e6 0x1ba06dc0290c52 0xbcc41480eb10ae)) (q (w 0x36c01486290112 0x143c2a1406b80d6 0xdd4177406f9106 0x1e7c285807501f6) (w 0x155c2a986d70742 0x105c26f846902e6 0x160c07582df0462 0x1bd424a83fd06ca))))) (w 0x195435280890b12 0x18a443f856b0732 0x36e3a8806b0052 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,34457485285838776661262342),(1,131952066846832),(3,1058448727105191982),(6,123705258926103),(8,98967590600851),(10,107212048482320),(12,114),(13,139094731194433),(15,1085497817961980074),(19,886396503889432470876431417416),(20,413),(22,534853572365972554773314044048),(24,981870484969185307),(27,1135030261601239129),(30,104581381609640741120475162),(31,1425454),(32,65289410679054060817121415),(33,7342856270845887787157871693488224),(34,9297870661063897899023),(36,986382336437338246),(42,109412398879118454434783311),(44,128650578780224),(45,8633923006042299809964),(46,3724613747799689189566023328769629919654436891),(47,3154460686),(48,114852565058373786924490781),(49,1666395641519890482),(50,7505387885717887552917912582316059),(51,262473514573395310948597170186),(53,837737708129886239),(54,1085497267669663952),(55,111234531356220838533414989),(56,940939013525403961419945697309),(57,20804083734),(59,960673812940915499691307376719),(67,193132550029904561722414415878),(68,1008908578830426143),(69,1139531114798792861),(70,13355924648405873598509),(72,129204361617547),(74,138546317779022),(77,66196436765371994835509262),(79,111833755868118620042059826),(80,9335110970919221928130),(81,9298240005718076661856),(82,5387097863744825712655),(83,1013431426891710658),(85,1080983763846643793),(87,563009333223759931),(88,1139534415481421978),(92,34458075608697675058839579),(94,134700644655253),(95,131956496031856),(96,20605366681673886991663950783471468578),(97,873796744135131270),(98,139103322202307),(101,102814672494643),(102,3416427),(103,9335119974817928274067),(104,9298240005710761427004),(105,1450049),(106,170432020308015),(107,9298140877039728304144),(109,72844643505187197370712095),(112,7383693401798483610300884095459404),(116,170435510427707),(117,138550948626493),(118,1193225997353045569094503711557484119368810506),(119,7969898764532966391943),(122,1777768),(123,8634058113479888232554),(124,37783212012043701418991707),(125,68727195140188),(126,131951999713310),(129,43433863667738),(130,1058448728514551943),(132,131957099675753),(134,409622),(137,623994323982643272377933766715),(142,94018043199622),(143,1612420614571212864),(146,264949393471234821048244518918),(147,123704789164055),(148,157240564899854),(149,486447589735653418),(152,1080984319642722416),(154,76473450479735145279914138),(158,1080950778497736734),(164,175937564786736),(165,6510313560),(170,157232243359766),(171,157232243359758),(172,157232243261447),(173,53332488486929),(174,107212987293711),(175,1085463728806281351),(189,123709622419650),(190,13651113095330808610855),(195,109417084915129649931599914),(196,873792345753075846),(197,873796743799586950),(198,124804368777350),(199,14905419600110310195234),(200,8670956114573656211590),(201,4612167953620597448730),(202,132503701938349),(204,1013430326775996573),(206,111234163047349058999763041),(207,123709621002263),(208,1080994218401956027),(213,3925067284006751415210772735297976618002432029),(214,11275657350),(215,1504245711217352711),(217,1135030263882711105),(218,1139543212581200091),(219,1053905541837627481),(220,7158178969948368552070),(221,11806790008317569146926),(223,50583642456090),(224,1139543212648317146),(225,1777780),(226,15089999657227778326562),(227,981886977643372571),(230,626470506330017336679428645035),(231,8634058098081557733406),(235,10994520702001000833034),(236,139100838174745),(237,10994736881380184383498),(238,102815948431406),(239,103366643884202),(240,9298240006267967332527),(244,9335137998015013806219),(245,9335137998015013798062),(246,1053937981860438154),(247,1053944578930204810),(248,7139655797813053854186739188621335),(254,1657456609636909104),(258,13356005718149585920045),(259,132506923163821),(260,1472695771055865862),(261,16980517037),(263,1135039057962623004),(267,11142545051387255144486),(268,1080992561147805795),(270,166029410197518),(273,1558296054712582170),(274,1053905541971689514),(276,8633913959253377761318),(277,96768432914478),(279,896339316432751875460639875102),(283,193520556802128),(284,9297996768449930207290),(285,107209967411247),(286,1558295504352788506),(287,13356424557313581908010),(294,62128917250121),(298,7464233777429623054588759731994696),(299,122114716100248164981112866),(302,1053962167290036266),(305,206716575572072),(306,279804674938864637916332941334),(310,1548353),(312,1823976541990764550),(313,12081062034),(316,9335133493863080468652),(318,13873086582487679655966),(319,842260551895662620),(320,1841990940500246534),(321,139102986346675),(323,307039356319764441765379637276),(324,139102986379445),(325,981870490338205784),(326,15906463915),(328,1612351896101412902),(334,108207494769468566795665455),(335,175926222905361),(340,916183835901705955752220098610),(341,873792346222944394),(342,139100771688618),(343,1053906092197150779),(349,7018253511872661397587113556836378),(359,1787984033285242952),(363,1711498158918238268),(369,2515266397298923014271456770277404),(372,524335),(374,9334903776195881705536),(375,1504246261309063182),(380,68725987041360),(381,385046),(383,15975668589031088971798),(384,1288079526508879883),(385,9297996768449929895962),(391,1062963870932803631),(392,8892389116998886039746),(393,139104396075073),(394,14905419607257672704034),(396,247613398103517349159771635746),(397,60154584830033290340632107588577091615),(398,563013182924087338),(399,10603692062),(400,116561924391106),(404,1468216364308684806),(406,13423403142),(408,9335137998562622144688),(413,132503030603822),(415,1134992874514653248),(416,12550660142),(417,1139534415615557826),(418,517972785986273322),(419,132506990485680),(420,284758551491075350497931313166),(421,4612194978517769265211),(422,1504245711217672206),(424,2080555022),(426,792724803412148267),(428,119310703411353),(429,68723839205405),(431,175930249584669),(433,986399382491603098),(435,3189175360061108328976670991949250698940792863),(436,945868085222645907),(437,119860459298954),(438,128656552321162),(439,1085491219483205826),(440,50029859676174),(445,9335038905077705801922),(448,121510666264714),(449,129207784546474),(450,139100771705005),(451,432),(452,114856254893638867550625856),(453,2109618216107070640649501489299490),(454,420),(457,8892344074404938547394),(459,416),(460,428),(461,424),(462,6510313552),(463,32438948806682),(466,15053052125886106181711),(468,8892375602350840627376),(475,2080587798),(476,8389140539),(477,98967590625448),(478,1008892088639234076),(479,1585329197751697425),(480,76473450416684750496833712),(481,6510280784),(482,58830449360938),(483,563012083009781840),(485,139104060408019),(487,63229099819046),(490,9335137998014946975938),(493,7505377983706775198533783946731570),(495,63779392733266),(496,72846082621489861283414185),(498,119860996235410),(500,1693485416319975520),(501,8670987630975357657242),(503,1085466478256726191),(504,1139543212648005808),(505,15052993577442152669209),(506,10183021592041931055122),(507,1441290985154633793),(509,63229100097574),(510,532528),(511,916183835901705955752018722866),(512,157232243359769),(513,21476384833),(515,1139544861244612796),(518,2312442301262406305528384630046738),(522,1824012830304206920),(525,1747451636638908488),(527,1058448728514478214),(528,6510313497),(530,1441290435331309680),(531,10603593758),(534,16106659887),(535,1693550280258109513),(537,563012083009732650),(538,8356659799990296553244638415888464),(539,481935743771099215),(540,1837523629186318408),(541,68727195009084),(542,32989308665882),(543,1139531666232533163),(544,4612194984014454849553),(549,1751918947952836614),(551,15089792469102850465802),(558,131953878859888),(559,132502963101784),(560,17531121683048928624328710),(562,15052993577442286829597),(564,3874194599632636837922),(566,14942074387581001416719),(567,4362567728),(570,1058448728111824942),(572,53175408002333027677478993962237018128),(574,1666400589322141749),(576,1751918948825358346),(580,139104395993293),(581,34456525915544701768908806),(582,1825612476385536330874805383479311),(583,1585329197751697487),(584,307042983687456028022492430370),(585,8633913992795529773222),(586,532540),(589,193520556695625),(590,53330676514847),(591,3221610510),(592,2515296122368783587787465577086982),(593,896344759624742161511382515786),(595,17780452833154253255857309269266481170),(596,32989308600346),(598,1585350641382596700),(599,170432020258854),(600,15090724700481619468302),(601,131951596675164),(603,7583834159),(605,1135039063399309484),(606,227),(607,14942313110800872046621),(612,15054128499942016950351),(615,309516747223505266433723891746),(616,1630361895557636173),(617,1058470170333364358),(618,63225945612314),(619,111234162470882258912550991),(621,837755296893100046),(622,837732756904968218),(628,16913399896),(629,925784),(631,60149737269758787654810196241998233606),(632,9335137998014946959541),(635,13355924648407215857675),(638,1080950778497794078),(640,138554572144728),(641,104575662479396922064060431),(649,9298167939323382202428),(651,12685041810),(652,12322861933837510909966),(653,39880612679051971493007942666588078086),(654,102815746965650),(655,12765628834750780792858),(656,13429788193594314162220),(659,247603725516224686323537100806),(660,797233351043711040),(661,12987642854854590857313),(662,2515303549404298113320173177192482),(664,4362461201),(666,1657386792058101839),(667,1135037413930541228),(668,94012271190042),(672,1135009368396988474),(674,247603725516224686324409622538),(675,226506979155985),(680,86871284777103),(684,1139531115805499549),(685,4362559517),(687,8634085152665811779610),(698,1711436585125765173),(701,131956428898385),(702,128647558594598),(722,62128917250127),(728,14315123789751604543522),(729,1139531664017686696),(732,15089887040847405711394),(737,3547451),(740,1585320401255915597),(745,131951059410991),(754,1441275038544396384),(755,3514655),(756,43432789884945),(757,9335115471769533120691),(759,1135035757280256099),(762,247605539200129040543652315146),(764,139104395944141),(766,3350827),(767,63225878364186),(768,111225787599529899735916561),(769,3449191),(771,3547439),(773,648580474184785984),(775,3187015),(776,13356005721448725102666),(777,138546317779008),(780,3547447),(781,9298244509318241820880),(782,1139540460647653546),(786,25233883249),(789,995414278193504406),(790,87421308977216),(791,6973427756248078737435),(792,3547457),(797,3318109),(800,711649014735487006),(802,103366643843242),(804,175930249584699),(806,13577312604388730871887),(809,3481935),(810,3514703),(811,1414190210337841178),(812,14905446625006609326090),(814,1080944184179867760),(818,3514715),(821,1053922586415644778),(824,9298244509316631060680),(832,3481963),(838,1139526716819398811),(842,9298244509316631068872),(843,128650645602354),(846,11806974659751723786305),(848,1058470171944280203),(852,63779392602162),(853,93469629595694),(854,9335133493862006169661),(855,14161445043),(856,175926223003677),(860,8633918497494601515146),(861,9335137998015013806255),(862,623994626214584608231733461167),(865,130307229155533),(867,2332724719933924086383570313297926),(868,68725986951197),(869,53332421509149),(888,53332220174353),(904,175926222856209),(920,130306826453197),(923,1134993975368638494),(937,196820165476422),(939,134704805863570),(942,9335151511563212128460),(944,12765561280205473407007),(946,24025776169),(948,1288072926217846801),(950,123617277192009961460531234),(952,9298167939323516395550),(954,1008892086827352125),(956,5756032738067560767504),(959,1062978719843836079),(962,63229167231018),(964,9335133493863080427692),(965,950385),(966,12322906976431257542670),(969,66195846811884692344004763),(971,139102986330258),(990,1139534415615557696),(1047,1134992877668802648),(1049,24025825315),(1060,3481903),(1062,981886983952531520),(1063,1080950779504091151),(1065,792729753027199111),(1066,9596952618),(1067,7583834129),(1070,3481959),(1071,131947905556544),(1073,8855274878243026100282),(1077,3547423),(1080,481918149437284378),(1081,8634058070595042140224),(1082,175929444278319),(1084,129205704024239),(1087,175930249584693),(1089,1630361895557537869),(1090,1053944575104409658),(1091,995363693812990016),(1093,1139543212648317130),(1094,1360145915297792047),(1095,13429788193594314203180),(1096,3514721),(1097,3449143),(1098,175926223003701),(1100,1134987379708313724),(1106,1139543212648317098),(1109,14765744323),(1113,1053921485226065969),(1114,1630431714076123171),(1118,3416445),(1119,96768433111086),(1121,842260551895662682),(1123,8389140509),(1125,122105197422654854925770786),(1132,196820165247014),(1133,80273610948686),(1134,1053929181941620766),(1136,1053965465825337440),(1138,50032745373715),(1140,132505715417264),(1142,1135030266030686301),(1144,986403780672577695),(1146,3449203),(1150,132502963200105),(1154,14497112214),(1159,139104060408020),(1164,9298244509314483323048),(1165,846779546699251858),(1167,202317723697200),(1174,102816485294234),(1178,129207784136843),(1179,1139531114798727325),(1184,792729753027223687),(1185,990912328639144083),(1189,196819158614063),(1191,1085463728873414798),(1192,1058449279075868826),(1193,139104060407989),(1196,29922832695026112912244742),(1200,8670987648018593210506),(1202,103366643761299),(1203,1288079523287638030),(1204,96218677100583),(1206,1666395641519816763),(1207,16443138194),(1211,102816082509963),(1214,1666395641519890514),(1217,170432020308006),(1226,481935193277063182),(1227,12322934001327489499150),(1228,86865713946639),(1234,98967590600768),(1236,9298244509318241452204),(1237,842260551895662656),(1240,1053962723422060682),(1243,1135026963334570077),(1244,981870487184056384),(1250,1053962719663906954),(1257,9335151511563211866284),(1259,96768768532615),(1263,76473450407667105881620661),(1265,13355929156955920621615),(1267,139104060145757),(1270,128104850071694),(1278,1612351895698735142),(1280,1134986279256858705),(1281,702640713217220636),(1287,14295818374),(1292,138554572185712),(1298,139104060145844),(1300,120410617364555),(1301,66195846802871445708161179),(1302,170432020307990),(1310,1008926170479853643),(1312,67707889381477186628796509),(1316,1441214007528095791),(1320,1139531116342124698),(1321,1085497267669303441),(1340,104580717184511244448808986),(1342,79169132552207),(1343,203417369329699),(1344,9298239962829606625341),(1351,981871590655615111),(1358,594245071879327059109264850984),(1362,1612351895698735151),(1367,1134990677303369817),(1368,837753100084912186),(1370,1135039063197065294),(1373,13651725653608265285682),(1376,13355960682152842616874),(1378,13356496671533005537322),(1389,1666447868389384299),(1392,15637995654),(1396,120960977428627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577041 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c0b880eb0929 0x192403580890b12 0x22603580290c52 0xee42b5878b0f55) (w 0x1b62035c06b0112 0x14a4228808982b6 0x148c29d83f10b42 0x1c5c12882ec81b7)) (q (w 0x4040e38107026a 0x72406d82c50952 0x12f40f588a5040e 0x36e03587990f66) (w 0x37e080844d038d 0x37a0a9c45109ba 0x7e432b834506a6 0x9444d2415b8f32))) (q (q (w 0x4040e384f1026a 0x7240e682c50952 0x7ac45282071116 0x7363cc87b3097a) (w 0x37a0f3c8870b41 0x129a101c1c708ee 0xedc21e80b304c2 0x80c03280b0840f)) (q (w 0x1ee2101c101038e 0x36e03580db039a 0x15bc05a827104ad 0x55c34b8567003a) (w 0xa9c0fa82a3076e 0x1d5427c878500a6 0xe642f387990f76 0x3341c688f50c06)))) (q (q (q (w 0x7363df8059072e 0x223c20984150d11 0xe740a58883066e 0x142c10089e7044f) (w 0x14ec3dd82c5039a 0x1641cb80cd0f8a 0x120451641cd8f7e 0x220c19b84130836)) (q (w 0x1eec3aa839d0296 0x14c3cc838d1126 0x1e141cb80cd09f2 0x33427c835302a6) (w 0x14e3df8059072e 0x71c08384830e2d 0x54e3cc865702b6 0x41c23883e7121d))) (q (q (w 0x11443e287990236 0x7413584a08237 0xedc254843d02ae 0x1484344863b0236) (w 0x142c0a9822709a2 0x1e643dd81cd00a6 0x170c1cc85e70a76 0x1641cb80cd070e)) (q (w 0x1ac3e280db0f7e 0x101c43987b480a7 0x1e1415186970ad2 0x46e16287bf00b2) (w 0x8fa0a9c1e70f89 0x54c218831b09ea 0x1e64162811b0a16 0x3341cc86650a76))))) (q (q (q (q (w 0x36c3df8059072e 0x1ac02987b90f8a 0x23d410187988237 0x56e1cb80cd071a) (w 0x1a4273896907f5 0x55c103803f0392 0x46c0ad88710952 0x1643df80530f72)) (q (w 0x1d541cc85e701b6 0x1ac3e287990f76 0x36e22982ce80a7 0x1f043dc84d70f69) (w 0x46e014868f0cda 0x56e03584f300a6 0xe4436c817309b5 0x14c3e087b50762))) (q (q (w 0xfa0e6c15b00d6 0x1a410a81e7845a 0x8c41cc85e702ae 0x182c3da42018346) (w 0x804083871702e6 0x247c2a181cd11b2 0x1a3c3e084e10f32 0x14c1c686030052)) (q (w 0xf2a0e6c06b02b6 0x4040e380b108ee 0xddc36380668403 0x1d8419783d3009a) (w 0x168422887bd037e 0x1f143dd875502a6 0x142c25283990cca 0x12a40e4850480cf)))) (q (q (q (w 0x55c00e8067058a 0x7342858201076e 0x1e6425e84f302b6 0x1ac1cc85e70f8a) (w 0x294403280de80cf 0x71c08387170906 0xe3447a87990202 0x1ed2032c397019a)) (q (w 0x19b43dd875503e2 0x3343df806f0052 0x164014868f072e 0x104c1b340df89c2) (w 0x1ed42d2848f0936 0x37c3cc87bb0eaa 0xe5c066806f0cda 0x1f0427080290d1e))) (q (q (w 0x1643df8065076e 0x37e1cc85e70f8a 0x278c3c2823106a9 0x49c4264153923e) (w 0x1efc03283b7029e 0x15a42c1412780b2 0x142c09384770b36 0x1a406f87b902a6)) (q (w 0x13640d1806502ae 0x33403380590f7e 0x1a3c35285e70c06 0xe641c6839709c2) (w 0x1f1402987c10052 0x27a029c06b0f32 0x3ec2c98451054a 0x1322032c1010ad6)))))) (q (q (q (q (q (w 0x1d5408b87b5089e 0x19b402987990f76 0x160a033c06b0052 0x119c23182d508d2) (w 0x1d5407d85930aea 0x1ad4352856b0f32 0x9ac140409f8052 0x1ed41cf84c900f6)) (q (w 0x27c28585050392 0x19c1db8157003a 0x1e643dd8755097a 0x179c014866d00a6) (w 0x1b2033c06b0732 0x1ed403a82ef0742 0x113428586d906a6 0xe2438b806502e6))) (q (q (w 0x1e6408081c7020e 0xe6432a80290d6a 0xb5a032c38d11ea 0x94c0b9855501d6) (w 0x1da401f86d90792 0x16240a787b51332 0x19c3dc806502ae 0xa435a80530ad6)) (q (w 0x19603583990bce 0x15ac03286250f81 0x1ac01486a500a6 0x1e64029856b055e) (w 0xa52029c01900d6 0x11642814065834a 0x2033c3990cca 0x147c472823d08b6)))) (q (q (q (w 0x74332807b06ba 0xedc1cc85e702ae 0x1cc20682968003 0x122c03285b080d7) (w 0x45403580e70902 0x11b418a40658232 0x1ae014862910fe 0x4341a880b70919)) (q (w 0x169421a839c80e7 0xde412a409f8052 0x91417b40b78616 0x3ee431879e81bf) (w 0x1122040c08102b1 0x1cc1db410788a2 0x4561dc882480e7 0xf443ae87310b35))) (q (q (w 0x45e2b185670ad2 0x6143b784330ef5 0xf4408341198302 0xd4401088d8820f) (w 0xe3430180e70352 0xecc05b839c8043 0x49e20c824c816f 0x39c07282090651)) (q (w 0x9a412f8124829f 0x224c1a8829b00fe 0x9c432c407f871a 0x17c24f804f03e6) (w 0x13e07280e702a2 0x2de014868f016d 0x1ec0ab8051132d 0x2400784d280a3))))) (q (q (q (q (w 0x67c48241518612 0x11441ce415381b2 0x69c060894a82b3 0xe34301822f0972) (w 0x1cb43a08397019a 0x306399858903a2 0x15ea07cc56b01f1 0x56e259839d02d2)) (q (w 0x4f609e87710739 0x11542298127004d 0x1f9c3f884b909c2 0x9e1c686030fd6) (w 0x1c9a031c09500c5 0x3ec055882900e2 0x19944db839d091e 0xe1c2e183991122))) (q (q (w 0xf12038c0290d6a 0x23d42b383d11452 0x2ae25c8095871a 0x2a943c2823111f9) (w 0x1c6a0cfc1d1111a 0x6fe36783bd0de2 0x6fc557846b0959 0x5f42c141bf905e)) (q (w 0x5f6133856b1306 0x3641ff41c78032 0x186446e8267145a 0xe3447a8603070e) (w 0x237439b896c839b 0x79401f41d18e66 0x24e049803e83cb 0xfa04cc2110131)))) (q (q (q (w 0x8440f641f184a2 0x78e0f1803e83db 0xfa047c08f007d 0x93c01f42018442) (w 0x81e10f803e8407 0xfa104c977007d 0x253c01f421592c2 0x8864eb803e843f)) (q (w 0xfa116c9ed007d 0x28ac01f422f90a6 0x7ae10881ea8497 0x1ae2126c6a1007d) (w 0x254401f424f8422 0x94e1f5803e84a3 0xfa02dc21100b5 0x1aec01f42118efe))) (q (q (w 0x95e35e803e84ab 0xfa130c69d007d 0x1e4c01f415f82be 0xa5e1f7803e84d7) (w 0xfa14dc941007d 0x41401f41e183c2 0xa8e1c2803e820b 0xfa00fc01f007d)) (q (w 0x6e401f42a590f2 0x6560ca803e8373 0xfa048c091007d 0xbfc01f42a78926) (w 0xfe20f803e8563 0x1054120827b031d 0x37c2c182f3016e 0x1a94209841905ee))))))) (q (q (q (q (q (q (w 0x1cb401484eb0c52 0x1d1c27087350e82 0x13cc029873f0b12 0x14c1898734816f) (w 0xee43a540b7816e 0x2dc39a8733059f 0x8c40f340b780a6 0x18644c183fd0346)) (q (w 0x27c3cf42d1870e 0x1e943d187ab01f6 0x1b8404f86dc81f7 0xc3128249098e) (w 0x24c04781890af6 0x8c40a882d1117e 0x13cc21683fd0122 0x68c01486a50b12))) (q (q (w 0x99c1c38619052a 0x2dc279811b01f6 0x8040b040038b12 0x18b42ff8101026a) (w 0x72404881510f32 0x12f40e081eb114a 0x2dc0018313011f 0x2ac40b486d68007)) (q (w 0x1e8c01484eb0a8e 0x62049c7990f56 0x23d40e340038006 0xe1c1c686a50c32) (w 0x27e3cc87c50052 0x67440740fb8006 0xb34336868f1052 0x3ec04984950052)))) (q (q (q (w 0x46e00180b709e6 0x90c09ac1650dad 0x19b407584c9038a 0x1e7c1fe8029092a) (w 0x6763a887a50f5e 0xebc1e18163006d 0x1864014862908f2 0x3ac00c81c1870e)) (q (w 0x46c29d87f5092a 0x2dc00180fb033a 0xc07d819d0772 0x594374411b816e) (w 0x14c424a80eb059a 0xc05b819d0236 0xc07d81b301f6 0xb2c0b9870c8007))) (q (q (w 0xc4c39a849501fa 0x1ccc00182cf0e6a 0x1b5a05bc0530e6a 0x1eac12480fb82da) (w 0xa41fe862907ee 0x3f605b80030f32 0xb1408885390a0d 0x167444384770702)) (q (w 0xec42a1850b0b36 0x5b438b86d90f6a 0x1294312856902ce 0xa4352868f0b12) (w 0x24604887c109c2 0x924088c16d0d9d 0xff435881670e4e 0x3f405b80030122))))) (q (q (q (q (w 0x62048c0290c52 0x18a404883f7011e 0x1172047c0b70052 0x2460b382e9096e) (w 0xc04884bd03d5 0x3aa047c08f016e 0x27c048c49502ce 0xe04780b70006)) (q (w 0x23e26384c10ac5 0x1eda04fc4e30631 0x2de3e2885f05f2 0x16e2044c33f0111) (w 0x22544c182c9034a 0xa431483f3092a 0x23d404783870c32 0x1cfa07ec267071a))) (q (q (w 0x58c37b411b89fa 0x1694365841d0e2e 0x1f0442f87b50f6e 0x14c399419d8f72) (w 0x2de05b87b8834b 0x1d1c20884e10399 0xc02987330236 0x1fba049c0930237)) (q (w 0x19b4404882109ae 0x45a0d9c0290d1e 0x71e1c688f504ce 0x1144241815b0bc9) (w 0x18a40d984b9038e 0x46c04985890052 0xb1c29341c78006 0x5fc0d480b50482)))) (q (q (q (w 0x260c51683fd092a 0x99c04783870c32 0x18a406f838d11ea 0x5fe27b80b58052) (w 0xe3447a8567004e 0x12e41cb80cd04ce 0x126c0468a9c804f 0xff43f887650ade)) (q (w 0x19b40ad84d1004e 0xe5c06686030052 0x12e42b1856707da 0x9e133838d11ea) (w 0x9c405817f0fd1 0x23d40d984b90ace 0x99c1cb80cd071a 0x56e0b2857a804f))) (q (q (w 0x16240e380270339 0x9e049811b0006 0x48e08081230605 0x41e2b38353020d) (w 0x1efc02c8611091e 0x1ee43e287c10f6a 0xe3447a80290cda 0x44a0cec397019a)) (q (w 0x186401486a502fa 0xc1c688f5070e 0x99c08d8123033a 0x44e0498003004e) (w 0x23842518107015d 0x67408980a3101e 0x3341c688f50246 0x99c08d8003072e)))))) (q (q (q (q (q (w 0x1c2a057c0270126 0x200c03880fd02c6 0x3f600181150fea 0xd2c06b816511d9) (w 0x1a3c08c80fd0c02 0x2dc08a811b0052 0x24c0018027015e 0x1c40ad82f881af)) (q (w 0x35c41487f10ffe 0x2bc05b81150236 0x10c0498003004e 0x9c05780b7022a) (w 0xc1cb80cd0126 0x5b442b86d6804f 0x1eac3cc8027034a 0x22cc0b7800c8087))) (q (q (w 0x156c1fe82650e4a 0x23c25c87450fde 0x6141c688f504ce 0x1c92038c00300b2) (w 0x1c40b384b90d62 0x11dc08b80590432 0xe3447a80290c52 0x10c13380270006)) (q (w 0x158c029873680e3 0x138c1e340938972 0xd5c2278439074a 0xabc30884f70ae2) (w 0x1ed439a87bf00b2 0x3343aa87c50f82 0x23d4133808f072e 0x24c08a40af871a)))) (q (q (q (w 0xc1c688f5015e 0x24e038804304ce 0xd5c1e38247013d 0x15cc2b883b10882) (w 0xabc36c82050c22 0x1f043da87bf00b2 0xe5c06687550f8a 0x3340bf8062813f)) (q (w 0x23d425c8567072e 0x27c08a8267071a 0x23c049802702da 0x1c41c688f504ce) (w 0x1c421280430006 0xaba038c0290c52 0xc62049c7c50ad6 0x1d4c3b2856f064a))) (q (q (w 0x159c288850f07da 0x1efc02c82af10e6 0x180c3aa87c10f6a 0xe3447a8267011e) (w 0x3dc0b988b2813f 0xc01486290292 0xccc27b8328815f 0x1d4c27580b50352)) (q (w 0x180c2d8860f0522 0x37c0478397019a 0x12e42b380290c52 0xb1c133838d11ea) (w 0x2b043af40b58592 0x125205bc1810ec6 0xe5c06680b7016a 0x1c4021809f015e))))) (q (q (q (q (w 0x146a013c003004e 0xa5427b8a2d0352 0x864046876505e6 0x9c41083fd0fe2) (w 0x18640148629013e 0x3341c68603070e 0x99c0388003072e 0x1543df40278086)) (q (w 0x1f143e087b50f6e 0x15602981d08087 0xa9a013c0270031 0xc19d807181d2) (w 0x1c2046c0270f32 0x18643cc80030462 0x1a5c02c83da80e3 0x1ed41d783c30822))) (q (q (w 0x1e641338a2d01b2 0x23d430183870c32 0x23436c8003071a 0x9c10583870c32) (w 0x27204fc0190f72 0x112c03485b10076 0x50c0e481d50d56 0x13542ff851f05a6)) (q (w 0x9d40da87b70062 0xa9c0f887b5134a 0x8c06e81a30e2e 0x1b64086898302ce) (w 0x18640388665011a 0xa41c383990b96 0x1efc3dd87550416 0x27c0b586f704ce)))) (q (q (q (w 0x9c3cc80530e6a 0x67a011c0190006 0xe3430183870c0e 0x1efc0118799004e) (w 0xe72011c0190006 0x16e42328439076a 0x97c36b87150e22 0x106414a816902c6)) (q (w 0x117c0d18ab10826 0x186411881fb054e 0xe1c1fe84950c52 0x9c011820b0052) (w 0x1ccc3d287510006 0x147a018c7a300a6 0xbbc08783ab097e 0x1e7c0da83610f42))) (q (q (w 0x11c0f7822b00d2 0x5ac37a80e30896 0x90c17185b1031e 0x9a412f816d0dae) (w 0xa9c0d182950532 0x1954332823103f6 0xe641fe84950c32 0x8c1058589070e)) (q (w 0x1ea43d28751004e 0xc402987330006 0x68c11882a68063 0x82c001829507fa) (w 0x99c1c386190046 0xc600c80270062 0xc02980c10e89 0x12ba01dc0190062)))))))) (q (q (q (q (q (q (q (w 0x1d443d282e3034e 0x186424a858901aa 0xff411a8233070e 0x11e0a080230062) (w 0x119409282270f09 0x97c2dc84e5004a 0x1c5414e82290166 0x1d443d287a9110a)) (q (w 0x69c4c18299052a 0x1864013853b0006 0x3341c68603070e 0xff411a8233072e) (w 0x18a42c480470bca 0x6401180310052 0x11c07d803a808f 0x1ac40b3811080e3))) (q (q (w 0x18a4298803b00e2 0x8c01880470052 0x2ac40b182388047 0xc601185410f46) (w 0x1fd201dc6130d2d 0xb34075880f0382 0xc4133803b092a 0x14c0e880270a76)) (q (w 0xc011838d11ea 0xa7c09a8238804f 0x35401187990f46 0x18a402981d1004e) (w 0x23d41c386190052 0x9e0018023071a 0xc01180930f31 0xc01180548063)))) (q (q (q (w 0x242001c38d11ea 0xc401380030046 0x8e15080038032 0xc28e81290c81) (w 0x9c0678964804f 0x934108803f00d2 0xc600181e5097a 0x92c118891f0f81)) (q (w 0x78401880050a3a 0x12f4108850b03ca 0xe1c347886b0006 0x18a413040318052) (w 0xc601880030052 0x1e2201fc96f13a5 0xbac04584830506 0xb6424840478006))) (q (q (w 0x14e16e83c506ee 0x123c1ca84b108c9 0x1c5c08f849b00ab 0x1ee402c83450f6a) (w 0x1d543dd87c10e6a 0xe1c43580290cda 0x252038c39b10ba 0x23600184b90196)) (q (w 0x12cc15583590081 0x243c1bd845108fe 0x1584285835307a2 0x23d425c8785078a) (w 0x15e405e81c9071a 0x274c3c480490ad2 0x23415b813904f2 0x23600181c9008e))))) (q (q (q (q (w 0x18a41f486ad05e5 0x1c404680918d4a 0x6cc0e48029008e 0xa342f540478b12) (w 0x1564045848314a2 0x22e001812d05d6 0x78c0ee8031008d 0x17f40eb40478006)) (q (w 0x7f42a1846503fe 0x14409384e1091e 0x1ed442f80710e2e 0x1eec3e087350f72) (w 0x21ac014868f0cda 0x8c1cd8653070e 0x1874201864480e3 0xc01486290a16))) (q (q (w 0x9143f5838a811b 0x2342a1891f0c9a 0x1a3c270883300de 0xe6c340885d0052) (w 0x104c0d5406f8972 0x1d9424d801b05ba 0x1fc4393821905e6 0x2440378773102a)) (q (w 0x2174014866d0c52 0x6cc03882ad0736 0x11c00189370b12 0x96c05540478062) (w 0x2094084826280df 0x152046c0290d4a 0x1d4c262874b0ef6 0x1e1418e8187078a)))) (q (q (q (w 0x21ac014866d0972 0xe6c340885d070e 0xe3c2584055824e 0x86426486c9078a) (w 0x20543f887471052 0xa433680550ee6 0x252048c38710d6 0x12e414880730526)) (q (w 0x2174218874b0fea 0x1ce18e80230736 0x1cc10c8a1907bd 0x4b44d883d114fe) (w 0xe3447a8091041e 0x1e12039c003011a 0x23403980938146 0x1ce00181c903c6))) (q (q (w 0x17d204ac2f301a1 0x203c02a80df00a2 0x18c16e82e10e96 0x9d41078071011e) (w 0xaf4322812d04b6 0x18a404a82c50582 0x194c1c3886b0052 0x1cc1c688f50736)) (q (w 0x1460018023011a 0xbcc28e812d1501 0x1cc02881310f82 0xc40148629008e) (w 0x1abc4d840318006 0xc49682c30412 0x14618e874a808f 0xa02ac0931011)))))) (q (q (q (q (q (w 0xb9c001407384de 0x27617280028127 0xa04fc1e50005 0x4e400140a38276) (w 0x2be09680028157 0xa059c1370005 0xae400140b58266 0x2f615a8002816f)) (q (w 0xa060c1210005 0xaf400140cb825e 0x3461608002819f 0xa06ac2bf0005) (w 0xb0c00140d785d6 0x38e01181da81bb 0xa074c1dd0005 0xacc00140eb83c6))) (q (q (w 0x3ee15b800281ef 0xa07ec8c30005 0x259400141079286 0x43610480028213) (w 0xa087c02308c1 0x246c00141119356 0x45610a80028227 0xb8a08bc24b0005)) (q (w 0x9fc00141198046 0x47e0dd80028237 0xa090c24f0005 0x1914001412383be) (w 0x4b612880028253 0xa097c2530005 0x844001405b80b6 0x4ce12a80028263)))) (q (q (q (w 0xa09ac2570005 0x684001413788ea 0x4ee57480028273 0xa0a0c8f10005) (w 0x1474001414384d6 0x56e15680028293 0xa0b1c1e10005 0xa8c0014105820a)) (q (w 0x5ae496800282cf 0xa076c02301d9 0x6e4001416f854a 0x5f60ca800282e7) (w 0xa0bfc1990005 0x1c00141858682 0xe0f48002800f 0x13a0c3c02309dd))) (q (q (w 0x8c032404f8046 0xc601880188047 0x1ee2032c2030535 0xf042264195892a) (w 0x17e41dd836d03e2 0x666075809f0126 0xd8c190837f0ce1 0xeec0f8813509da)) (q (w 0x27c4d883dd013a 0x5f406a819901d6 0xcec2378088813b 0xb1448c80898462) (w 0x65c1784135813e 0x6540cc809d026a 0xc40be80d5058a 0xa3c07f8176813b))))) (q (q (q (q (w 0x18ac015859f0512 0xcac11088e903ce 0x2ac02480fb13be 0xae01880af01d6) (w 0x1d1207fc33b02f1 0xf440ab856912fa 0x18ac20780690b3e 0x3fc11088e90056)) (q (w 0xe1c43589df0656 0x2ac024838d11ea 0x40407d80af01d6 0x1d12015c031013e) (w 0x142c03481570f0a 0xac1dd8a2502be 0x21ac0e4803102fa 0x3ac0558049070e))) (q (q (w 0xae04f810101f6 0x103c39b8adb0e89 0x1a4019841102ae 0x1941178221105e) (w 0x23d41c3886b03e2 0xe3c1ce4033871a 0x1ed419f83c502ae 0x21ac02c87bf0e6a)) (q (w 0x34c48c4065870e 0x5f4015803300ca 0x2ac02481c90062 0x27c08080af01d6) (w 0xd7c3b280528057 0x23840ca871f0f0a 0xac3b388090f72 0xa41cd862910ba)))) (q (q (q (w 0xc429d809d015e 0xae00c809f0392 0x3ac0b980c91361 0xce04f802b016e) (w 0x1014205804102ed 0x3dc089808b13be 0x144d88273050a 0x10604f80b701d6)) (q (w 0x159c020856b0bdd 0xf441c686a911ea 0x27c01880331362 0xac05b825b01d6) (w 0x2243dc402b8032 0x2bc0a1823108de 0x4cc06780dd058a 0x5341784033897a))) (q (q (w 0x5240b580c9020e 0xb40df4041825a 0x20bc01484110cda 0x1fa43b486e08093) (w 0xe1c024886b0e7e 0xcec0f88105050a 0x11140c582730246 0x2bc05580bd022e)) (q (w 0x142401980410202 0x5f425e8133049a 0x2692019c02b0062 0x654044846f0126) (w 0x8c4057817d058a 0xcc023811703e2 0x3ba020c0310056 0x19b40a584ad0822))))))) (q (q (q (q (q (q (w 0x34c3dc40498052 0x277c228804880a7 0x126142817d0b66 0x14c02480d30075) (w 0x33c094825b0316 0xcec0f880410246 0x11c05180ab022e 0x64019802b0062)) (q (w 0xc620180d48057 0x3dc019c0730f11 0x3a401981728083 0x6cc136823e8067) (w 0x1261cd86810b12 0x724024803301a9 0xac08684bd022a 0xcc002803e8067))) (q (q (w 0x72402480d501d2 0xac08684bd022a 0x6cc24a80708067 0xcc06882c501ae) (w 0xac2c4810d022a 0x220c2674033897a 0xbe412f85830826 0x2aec28082191052)) (q (w 0x1a943b987ff1432 0x23d41cd86810052 0x18c404682f3071a 0x2b041434049870e) (w 0x1e14209837d0a1a 0x18c2d2848f024e 0xa43368abb011e 0xe3447a839b0d02)))) (q (q (q (w 0x18e12d80d480a7 0x143428880df0231 0x12402982770306 0xe1c318809105e6) (w 0x13141cd86810086 0x154024c08d0f0a 0x12f401981630392 0xb1406840538056)) (q (w 0x10c1c3863105e6 0x12f40b1839b0d02 0xce015803300a6 0xedc02680e5010d) (w 0x18bc1df89670446 0x1cd44dc87170042 0xe1c43587b70eaa 0xe6433280290cda))) (q (q (w 0x162416280d705e6 0x62026c3870c62 0xbcc4dc40338066 0xb1406b804d091e) (w 0xa433683870c62 0x37c13d8958809b 0x654010830111ca 0xe1c43586310f72)) (q (w 0x18c417987c080a7 0x1361628387009a 0x168a02ac5350fd5 0x160c1ce856908a2) (w 0xa4352853d0a7e 0x2b043f840658a16 0x1941fe40718ffe 0x6cc3c2823f00e2))))) (q (q (q (q (w 0x27c07d80490b12 0xe6c34080330392 0x24d408a40658056 0x42401f80ce80e3) (w 0x1940ad804d010f 0xac01984bd00e2 0x7cc0fa82f4809b 0x39c02580e5021e)) (q (w 0x12402183b702ae 0x1a04038804d027a 0xe1c1cd863110d6 0xcc080802b097a) (w 0x12f403840498032 0x9040298186809b 0x1a0417b830107d2 0x2394318886b0d4a))) (q (q (w 0xa41cd80210f72 0x202c4048a3d070e 0x1cfc02687e90fee 0x8601580330092) (w 0xce038810d0229 0x169424788b500b9 0x19b41c3886b075a 0x1a041cc86550052)) (q (w 0xa434780550736 0x13655a82248093 0xac019c4bd0065 0xdc43bd811880a7) (w 0x1a4263856b04f6 0x137c11681b10b06 0x8c40fd89a91232 0x1cd202ac3fd05e6)))) (q (q (q (w 0xac3db405d838a 0x23940fc810e80cb 0x21cc56083010102 0x1ed43df805906ba) (w 0x1a041c3886b00ca 0x196029802b0736 0x142c3c281b70035 0x47c16281c90662)) (q (w 0x1941c38631093a 0x19200dc0530042 0x6e00d823107fa 0x7e434380db044d) (w 0xd742e484f901c2 0x1cec46e8ac10936 0x6c3a087450e7a 0xa41cd866d0d02))) (q (q (w 0x14c010853b0056 0xa0200dc0190b12 0x1324040830104d2 0x1eec3db87550076) (w 0xe1c43587c50f6a 0x1db201dc0290cda 0xbcc25c84c90eca 0x1d8c3fc87fd1006)) (q (w 0x19b41c386310fce 0x1961cd885d0052 0xe1c318817d00a9 0xec03280290d4a) (w 0x13243b2805c8077 0x1d043a5873b11ba 0x19b4010803b0e5a 0x6c1cd885d0052)))))) (q (q (q (q (q (w 0x6e00c80530056 0x203c16d80230001 0x2b04095850b0662 0xc0411881fb021e) (w 0x186434083fd0102 0x1ee416288e510d6 0x65451e83870736 0x1d9c3fb87e91012)) (q (w 0xac00d873f100a 0x61a000c0530042 0x6e1ae84b9035e 0x61400040218602) (w 0x27c4e281728003 0x12ec10183e08047 0x4404b80b108e6 0x4c409783e30276))) (q (q (w 0x5240b580070706 0x40868023008e 0x10fc2264007897a 0x1bc06a401188ee) (w 0x7240468095058a 0xf7400880290c52 0x52404f89b10002 0x8e0038005021a)) (q (w 0xd3c10082070071 0x29c29b861b068e 0x1024011836f0726 0x44074840b080a) (w 0x43404f89b107ba 0x400380050292 0xbcc56240078032 0x18a4008c0d5058a)))) (q (q (q (w 0x8e1cd86810052 0x42015c1c90082 0x1a0401486290392 0xe601980118736) (w 0xa5c2078a0f07c1 0x1cc06480c30776 0xac244817b0072 0x3a4000803302e6)) (q (w 0x145c01f402b81d6 0xd415840238046 0x1e14207874501b2 0x2b14285832b07ca) (w 0x1e5c2ce8343090a 0x5ec008851712de 0xac00280230912 0xcc1c3839b0d02))) (q (q (w 0x3a40e48001000e 0x8e02887448023 0x354015c2c50129 0xd601980290c52) (w 0xe6401831d0ff9 0x13a420884e10551 0xd412d80c3011a 0x440758173017e)) (q (w 0xe3447a839b10ba 0xd600380010066 0x79a01dcac10119 0xfe4d48919037a) (w 0x294c34a80f50d85 0x137c27685510792 0x44d48919007e 0x5cc01a8ac501a6))))) (q (q (q (q (w 0x1a0400880e90392 0xd600380330736 0x13401d80390ffd 0xcc1cd86810392) (w 0x1cec560873c8073 0x9cc018403b8e8a 0x9741188919032e 0xd40028039158a)) (q (w 0xa41cd86290d02 0xcc0e480e90022 0x843df4011800e 0x12543da87b70e6a) (w 0x52406880ad058a 0xe6432a85e70022 0x1c019839b0d02 0x8c3a340078032))) (q (q (w 0x4e40e186c28023 0x11dc4e985a10ad2 0x1b9418e86e28043 0x34011c175008a) (w 0x179c0ab83b70ed2 0x8402680110732 0x1ed43b486d88023 0x1a401f833b01a6)) (q (w 0x861cc85e702ae 0x2ec12f83610a4d 0x158c1e287650a2a 0x1cec46e878507be) (w 0x1d043a2874b0e6e 0x440da80210e5a 0x40558173002e 0x3ec07481c90202)))) (q (q (q (w 0x23d41cd885d000e 0x1d5a00bc09f071a 0x65c0164031818e 0x1e240ba828f0062) (w 0xc621489d304f2 0xc402687690045 0x3641cc85e702ae 0xec08083b7001a)) (q (w 0xea2011c39b0d02 0xcb4562831701a6 0x1224063836915c2 0x5c40108a8f027e) (w 0xec1db800d0046 0x3ec1cd8681002e 0x72404f80e901d6 0x5e00381010002))) (q (q (w 0x4dc0c8802f081d 0x2a41e68259067a 0x409980a1096a 0x4c410683830a12) (w 0xc4425a4023897a 0x8c0b1801f0a9e 0x4c408b8443088a 0x2ac25e80010a12)) (q (w 0x1ed42f486d8803f 0xedc00682f302ea 0x418f80290c52 0x33c16280070202) (w 0x2ac00084770f2e 0xfd2011c007002e 0x7dc0a381450802 0x112c08785cf03ea))))))))) (q (q (q (q (q (q (w 0x9d400881810096 0x7401581290336 0x40ab83b701ca 0xa42ec86290202) (w 0x5c00f83990bce 0x1c0578023041e 0xa4352802304fa 0x45c11884268023)) (q (w 0x8c008817d0042 0x5c0038101003e 0x1ed4025801a8023 0xbcc56287b70f7e) (w 0x19540148629058a 0xcc1cd86810732 0x179c1db815701ca 0x21c162831f0732))) (q (q (w 0x5c003810102ce 0x10a00ec0110066 0xa43148017023e 0x44019839b0d02) (w 0x5c4547401d803a 0x8ac0f8800d035a 0xedc0ab80690d56 0xe642f381010002)) (q (w 0x1b41d08994801b 0x142c0fc80ed0096 0x11441be83d307ae 0x29e446e823d09f2) (w 0x1cec39e81cf0076 0x7400687410e8a 0xe641cd86650d02 0x400b80110066)))) (q (q (q (w 0x600c80070202 0x1cd43a5835f0e19 0x361628062800f 0x1edc38b81930f89) (w 0x2008c7bf0f6a 0x1dd42894001830a 0x13c0ab4017901e 0xba4000401d86a2)) (q (w 0x8610983fc803f 0xe642f3821d0039 0xa5200ec39b1092 0x69c17482f3001a) (w 0xa4314838d1126 0x151403f400d8002 0x1d9429681d30396 0x207441284b9079e))) (q (q (w 0x12bc1cd885d0ef6 0x8e1c68893034e 0x9c43b284c3031d 0x74c0e584b9154a) (w 0x17c00e80e501ce 0x21744248351043a 0x224c0d384af0736 0x10bc0a7402b871a)) (q (w 0x160a017c0590afa 0x394017806b0986 0xe6c42e80290d4a 0x1e4042856b034e) (w 0xa6414a81830056 0x69c1c688930046 0xae19a814e8047 0x26643f5875f00d5))))) (q (q (q (q (w 0x741db80e50fea 0x3408080010206 0x2bc003401d89e6 0x7241c1850906d6) (w 0x12f4006893500be 0x7400080290c52 0xa541348270800f 0x1f404184271196)) (q (w 0x224c257873b000e 0x1d0439a81a7071a 0x1e000801d0e5a 0x3ec2d084430701) (w 0x229429180031116 0x38a00ec4bd0007 0x266410b8a4903ea 0x213c3af846d0bf6))) (q (q (w 0x3940ab8079034e 0xedc2f386291092 0x741cc80290736 0x3408080010206) (w 0x1d1a017c00709e6 0xa4314887507ee 0x1c000802f0e6a 0x2a9401583ce800f)) (q (w 0x8a015c7ef0ebe 0x492011c001000e 0x15ac3b2856304d2 0xe3447a847d00be) (w 0xa62017c39b10ba 0x1d04449802f004a 0xc60d383cf071a 0xe5427f8213084d)))) (q (q (q (w 0x237434080310e76 0x1d141e7839b0e96 0x40038023034e 0xc629683ce8047) (w 0x55c03c81a70055 0x21ac08083b70206 0x41c68603070e 0x69c01080308057)) (q (w 0x9a401282708043 0x86c46582950532 0x186430384af0042 0xf3c01881d3070e) (w 0x1d1439a8021834e 0x1624015872d0e82 0x1c000800d0046 0x8e0c48148800f))) (q (q (w 0x524139819b03d9 0x10b417440258242 0xbea018c0010057 0xb84501403381b2) (w 0x165c285830e806b 0xe8450182e106b6 0xa435a88ed073a 0xd7c21086f68053)) (q (w 0x23b40a58037077a 0xe64448852b02ca 0x58201bc3870c62 0x52401180570066) (w 0x582011c0070002 0x72400080f310aa 0x1600380050292 0xce1ce843b1401)))))) (q (q (q (q (q (w 0x1eec3db80f90f89 0x147c33540398f72 0xe6444c86650006 0x236c0c68a41118e) (w 0x40407e811b0222 0x2cc06580c1016a 0xcc01a8a008007 0xe411b803702d2)) (q (w 0x224400e88ed002e 0x2cc060853b0732 0x13cc0038031001a 0x1edc15d87be802f) (w 0x8200ec7b90f6a 0xce38087050dde 0xcc24a82c503b1 0xa1401640338b12))) (q (q (w 0x4a4091868d032e 0xa2c162841100b6 0x304019816905e6 0x3cc05983870c62) (w 0x2022016c0b503da 0xb43b388050042 0x7400185890416 0x2cc06083990cca)) (q (w 0x5a401b40038202 0x23b401e855f0052 0xe64332801d0006 0x5c08080b30182) (w 0x1c00680310002 0x3604c81608007 0x5e001816d000d 0x14c424a87790dd1)))) (q (q (q (w 0x32010c2e9003b 0x8c00580f102da 0x140008003000e 0xff453e849e800b) (w 0x3ec283400b8ba6 0xf541b58953144a 0x400584890a46 0x1c00280b3016a)) (q (w 0x82001c003002e 0x400b80030182 0x1e5a001c007000a 0x147c105805b08a2) (w 0x1b8c36e86df058a 0x2c00f8531092a 0x32c08083990cca 0x5c00080030166))) (q (q (w 0x42005c007000a 0xc00b800b003a 0x30405981010002 0x600c8007000a) (w 0xc1c00040038012 0x1e0078000800b 0x2004c0130001 0x1d64000400b860a)) (q (w 0x3e3e98000801b 0x1c00180090239 0x1404d87ce8023 0x8ec24f40138002) (w 0x432e815d0002 0x5e0048003000e 0xeb4009878d0f99 0x22aa009c0010f9e))))) (q (q (q (q (w 0x7600087cf02b2 0x1240aa848100ed 0x743e685a5073a 0x179c32a801300f6) (w 0x1f243e783ad0732 0x5bc3ec87390cba 0x4007800d002e 0x4e0048003000e)) (q (w 0x1f9422880610f65 0x5fc06288ab0e32 0x14000816f0fb2 0x40a98350803b) (w 0x239400d8018803f 0x3341cc86550e72 0x5bc3ec835d072e 0x1f3400f807b0002))) (q (q (w 0x1ce41cb88bd003a 0x1f2400b80130002 0x1c00480010cba 0xac0c240138006) (w 0x54400040138026 0x6e10f8014802f 0x40c08080170049 0x400480070f92)) (q (w 0x9a00ec0010e72 0x4400483990bce 0x6a00fc003000e 0x4c3e4806900ea) (w 0x7c00880030002 0x460008739003a 0x10dc11180b90295 0x19940b28a410692)))) (q (q (q (w 0x543c683a3074e 0xd741cc86550a32 0x1f6400881410f9a 0x3c3e787c9002e) (w 0x240018007001a 0x5600580050002 0xfcc033810b0501 0x5a40b286fb0e32)) (q (w 0x440a087cd0f92 0x4007800d0f9e 0x1f4041800b000a 0x1c3e48015014a) (w 0x5600080090006 0xbc27c88830921 0x27f425c84af09ce 0x180c1c386190a76))) (q (q (w 0x1e341cb80cd071a 0x1f341ae834d064e 0x1f241cc86550282 0x4402f81cb034e) (w 0x3400980170fb2 0x2c0028001001e 0x5b405240018032 0x1c00880150002)) (w 0x440c280090006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h27 h28 h31 h51 h55 h60 h61 h64 h80 h95 h96 h103 h107 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u115 := (R u51 Z2594 51)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have good : Claims4 f s2577041 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4130 u121 121),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1094 18),(R u98 Z2160 98),Z3538⟩,⟨Z318,(R u82 Z1316 82),Z2364,Z3806⟩,⟨Z618,(R u34 (R u1 Z1669 1) 34),Z2736,Z3932⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4158,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1158,(R Z2245 u43 43),Z3594⟩,⟨(R Z377 u16 16),Z1447,(R u63 Z2398 63),Z3849⟩,⟨Z647,(R u98 (R Z1745 u66 66) 98),Z2779,Z3953⟩,⟨(R u82 (R Z916 u66 66) 82),Z2011,(R (R Z3227 u125 125) u128 128),Z4055⟩⟩,⟨⟨Z176,Z1197,Z2309,Z3642⟩,⟨(R u65 Z443 65),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨Z671,(R u98 Z1828 98),Z2878,Z3973⟩,⟨(R u82 Z1009 82),Z2051,Z3337,(R Z4075 u96 96)⟩⟩,⟨⟨Z249,Z1242,Z2339,Z3732⟩,⟨(R u27 Z518 27),Z1516,(R u60 (R u51 Z2652 51) 60),Z3909⟩,⟨(R (R Z776 u95 95) u111 111),Z1868,(R (R Z2933 u59 59) u61 61),(R Z3994 u103 103)⟩,⟨Z1058,Z2097,Z3462,(R Z4098 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4136,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1109 82),(R u123 (R u107 Z2210 107) 123),Z3546⟩,⟨Z329,(R u82 Z1325 82),Z2369,Z3816⟩,⟨Z622,(R u98 (R u65 Z1695 65) 98),(R (R Z2752 u119 119) u125 125),(R Z3937 u121 121)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1948 98),Z3177,Z4024⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4164,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1177 u95 95) u119 119),(R u107 Z2256 107),Z3614⟩,⟨(R u80 Z399 80),Z1464,(R (R Z2458 u16 16) u64 64),Z3860⟩,⟨Z652,(R Z1768 u43 43),Z2787,(R Z3958 u121 121)⟩,⟨(R u51 (R u27 Z937 27) 51),Z2017,Z3318,Z4060⟩⟩,⟨⟨(R u1 Z205 1),Z1202,(R Z2324 u111 111),Z3661⟩,⟨(R u65 Z452 65),Z1502,(R u98 (R u82 Z2577 82) 98),Z3885⟩,⟨(R Z697 u16 16),(R u98 Z1838 98),(R (R Z2884 u55 55) u64 64),(R Z3978 u121 121)⟩,⟨Z1023,Z2057,Z3385,(R Z4080 u103 103)⟩⟩,⟨⟨Z300,(R u27 Z1251 27),Z2344,Z3747⟩,⟨(R Z534 u43 43),Z1535,(R u60 Z2664 60),Z3917⟩,⟨(R u80 Z808 80),Z1898,Z2965,Z4000⟩,⟨Z1069,(R u34 Z2119 34),Z3467,(R Z4105 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4143,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,Z2223,Z3572⟩,⟨Z340,Z1337,Z2375,Z3828⟩,⟨Z628,(R u98 Z1731 98),Z2757,Z3942⟩,⟨(R u82 Z901 82),Z1965,(R (R Z3198 u61 61) u64 64),Z4029⟩⟩,⟨⟨(R u65 Z126 65),Z1182,Z2276,Z3619⟩,⟨(R u1 Z417 1),(R (R Z1473 u31 31) u61 61),(R u80 Z2476 80),Z3866⟩,⟨Z657,(R u34 Z1800 34),Z2799,Z3963⟩,⟨Z970,Z2021,Z3323,(R Z4065 u96 96)⟩⟩,⟨⟨(R u1 Z212 1),Z1215,Z2329,Z3683⟩,⟨Z478,Z1507,(R u51 Z2597 51),Z3897⟩,⟨Z735,Z1850,(R (R Z2906 u119 119) u128 128),Z3985⟩,⟨Z1038,Z2064,Z3417,Z4088⟩⟩,⟨⟨Z307,(R (R Z1283 u91 91) u121 121),Z2354,Z3763⟩,⟨(R u107 Z551 107),(R Z1552 u96 96),(R (R Z2697 u115 115) u124 124),Z3921⟩,⟨(R u80 Z816 80),Z1905,Z2971,Z4008⟩,⟨Z1075,(R u34 Z2131 34),Z3495,(R Z4110 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4147 u121 121),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1153 u31 31) u55 55),(R u60 Z2240 60),Z3579⟩,⟨(R Z349 u103 103),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u63 Z2385 63),Z3833⟩,⟨Z633,(R u98 Z1737 98),Z2767,Z3948⟩,⟨(R u82 Z909 82),(R Z1981 u55 55),Z3223,(R Z4050 u96 96)⟩⟩,⟨⟨Z139,Z1190,(R Z2299 u61 61),Z3635⟩,⟨(R u1 Z424 1),Z1490,(R u51 Z2499 51),Z3875⟩,⟨Z663,(R u34 Z1811 34),Z2805,Z3968⟩,⟨(R u18 Z986 18),Z2028,Z3328,(R Z4070 u96 96)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1234 u96 96),Z2333,Z3697⟩,⟨Z512,Z1512,(R (R (R u51 Z2616 51) u55 55) u59 59),(R Z3903 u96 96)⟩,⟨(R (R Z749 u16 16) u31 31),Z1860,(R Z2911 u128 128),Z3990⟩,⟨Z1046,(R Z2086 u43 43),Z3451,Z4094⟩⟩,⟨⟨Z314,(R u18 Z1305 18),Z2359,Z3789⟩,⟨Z574,Z1659,(R (R Z2721 u55 55) u61 61),Z3926⟩,⟨(R (R u80 Z827 80) u96 96),(R u34 Z1916 34),Z3010,(R Z4012 u121 121)⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),Z3522,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4132,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1095 18),(R u98 Z2163 98),Z3539⟩,⟨Z319,(R u82 Z1319 82),Z2365,Z3808⟩,⟨Z619,(R u98 (R u65 Z1689 65) 98),(R (R Z2747 u119 119) u125 125),Z3933⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z4020⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4159 u121 121),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1161,(R u107 Z2250 107),Z3596⟩,⟨(R Z379 u16 16),Z1452,(R u63 Z2402 63),Z3854⟩,⟨Z648,Z1746,Z2781,Z3954⟩,⟨Z917,Z2013,(R Z3228 u125 125),Z4056⟩⟩,⟨⟨(R Z190 u66 66),Z1199,Z2311,Z3644⟩,⟨(R u65 Z446 65),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3882⟩,⟨Z691,(R u98 Z1829 98),(R (R Z2880 u55 55) u64 64),Z3974⟩,⟨(R u82 Z1011 82),Z2052,Z3339,(R (R Z4076 u96 96) u121 121)⟩⟩,⟨⟨Z261,Z1245,Z2341,Z3735⟩,⟨(R u27 Z520 27),Z1525,(R u51 Z2653 51),Z3913⟩,⟨(R u80 Z804 80),Z1875,(R (R Z2934 u59 59) u61 61),Z3997⟩,⟨Z1063,(R u107 Z2103 107),Z3463,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4137,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1113 82),(R u123 (R u107 Z2212 107) 123),Z3559⟩,⟨Z331,(R u82 Z1329 82),Z2370,Z3817⟩,⟨Z625,(R u34 Z1719 34),Z2753,Z3939⟩,⟨(R u82 (R u65 Z864 65) 82),Z1959,Z3194,Z4025⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4166 u121 121),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1179 u95 95) u119 119),(R u107 Z2258 107),Z3615⟩,⟨Z402,(R (R Z1469 u31 31) u61 61),(R (R Z2459 u16 16) u64 64),Z3861⟩,⟨Z653,(R u107 Z1781 107),Z2788,Z3960⟩,⟨Z949,Z2018,Z3319,Z4061⟩⟩,⟨⟨(R u1 Z206 1),Z1205,(R (R Z2325 u111 111) u125 125),Z3665⟩,⟨Z455,Z1503,(R u98 (R u82 Z2583 82) 98),Z3886⟩,⟨(R u80 Z700 80),(R u98 Z1839 98),(R Z2885 u64 64),Z3980⟩,⟨Z1027,(R Z2059 u103 103),Z3392,Z4083⟩⟩,⟨⟨Z302,Z1254,Z2345,Z3756⟩,⟨(R u107 Z542 107),Z1536,(R u60 Z2665 60),Z3918⟩,⟨(R u80 Z810 80),(R Z1900 u103 103),(R u60 Z2966 60),Z4002⟩,⟨Z1070,(R u34 Z2122 34),Z3488,(R Z4106 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4144,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1132,(R u60 Z2235 60),Z3574⟩,⟨Z343,(R u27 Z1355 27),Z2377,Z3829⟩,⟨Z630,(R u98 Z1732 98),Z2761,Z3943⟩,⟨(R u82 Z903 82),Z1969,(R (R Z3199 u61 61) u64 64),Z4030⟩⟩,⟨⟨(R u65 Z127 65),Z1184,Z2277,Z3620⟩,⟨(R u1 Z420 1),Z1478,(R u80 Z2479 80),Z3868⟩,⟨Z658,(R u34 Z1801 34),Z2800,Z3965⟩,⟨(R u18 Z971 18),Z2025,Z3324,(R Z4066 u96 96)⟩⟩,⟨⟨(R u1 Z213 1),Z1218,Z2330,Z3684⟩,⟨(R Z483 u2 2),Z1508,(R u51 Z2598 51),Z3899⟩,⟨Z737,Z1852,(R (R Z2907 u119 119) u128 128),Z3986⟩,⟨Z1039,Z2070,Z3427,Z4089⟩⟩,⟨⟨Z308,(R (R Z1285 u91 91) u121 121),Z2356,Z3774⟩,⟨(R u107 Z556 107),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z2700,Z3922⟩,⟨(R u80 Z818 80),(R u34 Z1906 34),Z2972,Z4009⟩,⟨(R u18 Z1077 18),(R u34 Z2134 34),Z3496,(R (R Z4111 u103 103) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4148 u121 121),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1154 u31 31) u55 55),Z2241,Z3589⟩,⟨Z353,(R (R (R u27 Z1367 27) u31 31) u59 59),(R u63 Z2390 63),Z3835⟩,⟨Z634,(R u98 Z1739 98),Z2768,(R Z3949 u103 103)⟩,⟨(R u82 Z910 82),(R Z1982 u55 55),(R (R Z3224 u125 125) u128 128),Z4051⟩⟩,⟨⟨Z158,Z1191,(R Z2300 u61 61),Z3637⟩,⟨(R u1 Z426 1),(R Z1494 u95 95),Z2513,Z3876⟩,⟨Z664,Z1824,Z2859,(R Z3969 u103 103)⟩,⟨(R u82 Z997 82),Z2029,Z3331,(R Z4071 u96 96)⟩⟩,⟨⟨(R u65 Z237 65),Z1235,Z2335,Z3703⟩,⟨Z513,Z1513,(R (R (R u51 Z2619 51) u55 55) u59 59),Z3905⟩,⟨(R u80 Z751 80),Z1862,Z2921,Z3991⟩,⟨Z1048,(R Z2088 u43 43),Z3452,Z4095⟩⟩,⟨⟨Z315,(R u18 Z1306 18),Z2361,Z3801⟩,⟨(R (R Z588 u16 16) u28 28),(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u55 55) u61 61),Z3927⟩,⟨(R (R u80 Z829 80) u96 96),(R u34 Z1917 34),(R (R Z3013 u121 121) u124 124),Z4015⟩,⟨(R u18 Z1087 18),(R u98 Z2152 98),Z3524,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4133,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1103 82),(R u123 (R u107 Z2199 107) 123),Z3540⟩,⟨Z320,(R u82 Z1322 82),Z2367,Z3810⟩,⟨Z620,(R u98 (R u65 Z1692 65) 98),(R (R Z2748 u119 119) u125 125),Z3935⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1942 98),(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),Z4021⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4161,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1167,(R u107 Z2253 107),Z3602⟩,⟨(R u80 Z387 80),Z1453,Z2435,Z3858⟩,⟨Z650,(R u51 Z1752 51),Z2782,Z3956⟩,⟨(R u51 (R u27 Z926 27) 51),Z2014,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4057⟩⟩,⟨⟨(R Z193 u66 66),Z1200,Z2320,Z3647⟩,⟨(R u65 Z449 65),Z1500,(R u34 (R u18 Z2560 18) 34),Z3883⟩,⟨(R Z692 u16 16),(R u98 Z1836 98),(R (R Z2881 u55 55) u64 64),Z3976⟩,⟨(R u82 Z1012 82),Z2054,Z3341,(R Z4078 u96 96)⟩⟩,⟨⟨(R Z270 u2 2),(R u27 Z1247 27),Z2342,Z3739⟩,⟨(R u27 Z524 27),Z1532,(R u60 (R u51 Z2655 51) 60),Z3914⟩,⟨(R u80 Z805 80),Z1877,(R (R Z2935 u59 59) u61 61),Z3998⟩,⟨Z1064,(R Z2115 u121 121),Z3464,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4138 u121 121),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1115 82),(R u123 (R u107 Z2216 107) 123),Z3560⟩,⟨Z332,(R u82 Z1332 82),Z2371,Z3823⟩,⟨Z626,(R u34 (R Z1729 u2 2) 34),Z2755,Z3940⟩,⟨(R u82 (R u65 Z866 65) 82),Z1960,Z3195,Z4026⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1180 u95 95) u119 119),Z2262,Z3616⟩,⟨Z406,(R (R Z1470 u31 31) u61 61),(R (R Z2460 u16 16) u64 64),Z3862⟩,⟨Z654,(R (R Z1795 u103 103) u115 115),Z2793,Z3961⟩,⟨(R (R Z967 u91 91) u115 115),Z2019,Z3320,(R Z4062 u121 121)⟩⟩,⟨⟨(R u1 Z207 1),Z1212,(R (R Z2326 u111 111) u125 125),Z3680⟩,⟨Z460,Z1504,(R u98 (R u82 Z2586 82) 98),Z3895⟩,⟨(R u80 Z713 80),(R u98 Z1840 98),Z2898,Z3981⟩,⟨Z1032,(R Z2060 u103 103),Z3395,Z4084⟩⟩,⟨⟨Z304,Z1260,Z2348,Z3758⟩,⟨(R u107 Z545 107),Z1545,Z2692,Z3919⟩,⟨(R u80 Z812 80),(R Z1901 u103 103),(R u60 Z2968 60),Z4003⟩,⟨Z1072,(R u34 Z2125 34),Z3489,(R Z4107 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4145,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1135,Z2236,Z3575⟩,⟨Z347,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2380,Z3830⟩,⟨Z631,(R u98 Z1735 98),Z2762,Z3945⟩,⟨(R u82 Z906 82),Z1971,(R (R Z3200 u61 61) u64 64),(R Z4031 u121 121)⟩⟩,⟨⟨(R u65 Z128 65),Z1187,Z2285,Z3632⟩,⟨(R u1 Z421 1),Z1479,(R (R Z2482 u111 111) u128 128),Z3873⟩,⟨Z659,(R u34 Z1802 34),Z2802,(R Z3966 u96 96)⟩,⟨(R u18 Z982 18),Z2026,Z3325,(R (R Z4067 u96 96) u103 103)⟩⟩,⟨⟨(R u65 Z231 65),Z1224,Z2331,Z3686⟩,⟨Z486,Z1509,(R u51 Z2610 51),Z3900⟩,⟨(R (R Z747 u16 16) u31 31),Z1854,(R (R Z2909 u119 119) u128 128),(R Z3987 u96 96)⟩,⟨Z1043,Z2074,Z3432,Z4090⟩⟩,⟨⟨Z309,Z1288,Z2357,Z3784⟩,⟨Z565,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2710,Z3924⟩,⟨(R u80 Z821 80),(R u34 Z1910 34),(R u60 Z2978 60),Z4010⟩,⟨(R u18 Z1081 18),(R u34 Z2135 34),Z3517,(R Z4113 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4151,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1155 u31 31) u55 55),(R u60 Z2242 60),Z3591⟩,⟨(R Z374 u16 16),(R (R (R Z1443 u91 91) u96 96) u124 124),(R u63 Z2392 63),Z3837⟩,⟨Z637,(R u98 Z1740 98),Z2776,Z3951⟩,⟨(R u82 Z912 82),(R Z1983 u55 55),(R (R Z3225 u125 125) u128 128),Z4052⟩⟩,⟨⟨Z159,Z1192,(R Z2302 u61 61),Z3639⟩,⟨(R u65 Z437 65),(R (R Z1495 u95 95) u125 125),(R (R Z2538 u115 115) u121 121),Z3879⟩,⟨Z665,(R u98 Z1826 98),Z2872,Z3971⟩,⟨(R u82 Z1000 82),Z2030,Z3333,(R Z4072 u96 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u27 Z1236 27),Z2336,Z3704⟩,⟨(R u27 Z515 27),Z1514,(R (R (R u51 Z2620 51) u55 55) u59 59),(R Z3906 u103 103)⟩,⟨(R u80 Z752 80),Z1866,Z2922,Z3992⟩,⟨Z1051,(R u107 Z2091 107),Z3456,Z4096⟩⟩,⟨⟨Z316,(R u18 Z1308 18),Z2362,Z3803⟩,⟨(R (R Z590 u16 16) u28 28),(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u61 61),(R Z3928 u103 103)⟩,⟨Z830,(R u34 Z1922 34),(R (R Z3015 u121 121) u124 124),Z4016⟩,⟨(R u18 Z1088 18),(R u98 Z2154 98),Z3525,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4134,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1107 82),(R u123 (R u107 Z2204 107) 123),Z3543⟩,⟨Z323,(R u82 Z1323 82),Z2368,Z3813⟩,⟨Z621,(R u98 (R u65 Z1694 65) 98),(R (R Z2750 u119 119) u125 125),Z3936⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1943 98),(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4162 u121 121),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1176 u95 95),(R u107 Z2254 107),Z3613⟩,⟨(R u80 Z388 80),Z1455,Z2446,Z3859⟩,⟨Z651,(R u51 Z1765 51),Z2783,Z3957⟩,⟨(R u51 (R u27 Z935 27) 51),Z2016,Z3317,Z4058⟩⟩,⟨⟨Z194,Z1201,(R (R Z2323 u111 111) u125 125),Z3654⟩,⟨(R u65 Z450 65),Z1501,(R u34 (R u18 Z2561 18) 34),Z3884⟩,⟨(R Z695 u16 16),(R u98 Z1837 98),(R (R Z2883 u55 55) u64 64),Z3977⟩,⟨Z1021,Z2055,Z3372,(R Z4079 u103 103)⟩⟩,⟨⟨(R Z298 u66 66),(R u27 Z1248 27),Z2343,Z3745⟩,⟨(R u27 Z529 27),Z1533,(R u60 (R u51 Z2656 51) 60),(R Z3915 u121 121)⟩,⟨(R u80 Z807 80),Z1886,(R (R Z2938 u59 59) u61 61),Z3999⟩,⟨Z1065,Z2117,Z3465,(R Z4104 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4140,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1120 82),(R (R u107 Z2218 107) u111 111),Z3564⟩,⟨Z334,(R u82 Z1334 82),Z2374,Z3826⟩,⟨Z627,(R u98 Z1730 98),Z2756,Z3941⟩,⟨(R u18 (R Z900 u2 2) 18),Z1962,Z3197,Z4027⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1181 u95 95) u119 119),Z2267,Z3617⟩,⟨(R u1 Z411 1),(R (R Z1471 u31 31) u61 61),(R u80 Z2474 80),Z3864⟩,⟨Z656,Z1799,Z2794,Z3962⟩,⟨(R (R Z969 u91 91) u115 115),Z2020,Z3321,Z4064⟩⟩,⟨⟨(R u1 Z211 1),Z1214,(R (R Z2328 u111 111) u125 125),Z3682⟩,⟨Z471,Z1506,(R u98 (R u82 Z2587 82) 98),Z3896⟩,⟨Z724,(R u98 Z1841 98),Z2901,Z3982⟩,⟨Z1037,(R Z2061 u103 103),Z3412,Z4086⟩⟩,⟨⟨Z305,Z1267,Z2349,Z3762⟩,⟨(R u107 Z547 107),(R Z1547 u96 96),(R (R Z2695 u115 115) u124 124),Z3920⟩,⟨(R u80 Z814 80),Z1903,(R u60 Z2969 60),Z4007⟩,⟨Z1074,(R u34 Z2128 34),Z3493,(R Z4109 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4146,Z88,Z88⟩,(R (R Z1151 u31 31) u55 55),(R u60 Z2239 60),Z3577⟩,⟨(R Z348 u103 103),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2381,Z3832⟩,⟨Z632,(R u98 Z1736 98),Z2763,(R Z3946 u96 96)⟩,⟨(R u82 Z907 82),(R Z1979 u55 55),(R (R Z3201 u61 61) u64 64),Z4033⟩⟩,⟨⟨(R u65 Z130 65),Z1188,(R Z2297 u61 61),Z3633⟩,⟨(R u1 Z423 1),Z1481,Z2488,Z3874⟩,⟨Z660,(R u34 Z1810 34),Z2804,Z3967⟩,⟨(R u18 Z983 18),Z2027,Z3327,(R Z4069 u96 96)⟩⟩,⟨⟨(R u65 Z232 65),Z1227,Z2332,Z3688⟩,⟨(R Z510 u66 66),Z1510,(R (R (R u51 Z2615 51) u55 55) u59 59),Z3902⟩,⟨(R (R Z748 u16 16) u31 31),Z1855,(R (R Z2910 u119 119) u128 128),(R Z3988 u96 96)⟩,⟨Z1044,Z2083,Z3445,Z4093⟩⟩,⟨⟨Z310,(R u18 Z1293 18),Z2358,Z3787⟩,⟨Z567,(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),Z2719,(R Z3925 u96 96)⟩,⟨(R (R u80 Z826 80) u96 96),(R u34 Z1911 34),Z2990,(R Z4011 u121 121)⟩,⟨(R u18 Z1082 18),(R u98 Z2148 98),Z3521,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4152,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1156,(R u60 Z2243 60),Z3593⟩,⟨(R Z375 u16 16),(R (R (R Z1445 u91 91) u96 96) u124 124),(R u63 Z2396 63),Z3841⟩,⟨Z643,(R u98 Z1742 98),Z2778,Z3952⟩,⟨(R u82 Z914 82),(R Z1984 u55 55),(R (R Z3226 u125 125) u128 128),(R Z4053 u103 103)⟩⟩,⟨⟨Z174,Z1196,Z2307,Z3641⟩,⟨(R u65 Z440 65),(R (R Z1496 u95 95) u125 125),Z2541,Z3880⟩,⟨Z666,(R u98 Z1827 98),Z2875,Z3972⟩,⟨(R u82 Z1008 82),Z2031,Z3335,(R Z4074 u96 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u27 Z1239 27),Z2338,Z3706⟩,⟨Z517,Z1515,Z2647,Z3908⟩,⟨(R u80 Z755 80),Z1867,Z2932,(R Z3993 u103 103)⟩,⟨Z1053,(R u107 Z2094 107),Z3460,(R Z4097 u121 121)⟩⟩,⟨⟨Z317,(R Z1311 u28 28),Z2363,Z3805⟩,⟨Z615,(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u61 61),Z3930⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),(R u60 Z3085 60),Z4018⟩,⟨(R u18 Z1089 18),(R u98 Z2157 98),Z3536,Z4129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
