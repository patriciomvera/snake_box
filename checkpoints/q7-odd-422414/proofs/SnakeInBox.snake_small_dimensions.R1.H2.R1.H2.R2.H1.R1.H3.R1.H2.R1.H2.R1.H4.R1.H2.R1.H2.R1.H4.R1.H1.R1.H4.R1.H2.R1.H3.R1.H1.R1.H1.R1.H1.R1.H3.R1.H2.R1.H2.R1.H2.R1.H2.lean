import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15436374118) (lf 90119) (lf 90119)) (lf 129205167038635) (lf 7315529805) (lf 139104664576181)) (node (node (lf 95667109314694) (lf 119861129461846) (lf 95667109314694) (lf 95667109314694)) (lf 133602945163411) (lf 16443416787) (lf 3408159)) (node (lf 963870385950048390) (lf 101717107875993) (lf 6510338139) (lf 3162451)) (node (lf 53330676293657) (lf 11806492703664571285536) (lf 1630362445917470762) (lf 102264245534736))) (node (node (node (lf 10134560903) (lf 1425509) (lf 10134560903) (lf 10134560903)) (lf 15906218155) (lf 5033746447) (lf 16712007864)) (node (node (lf 1812127763) (lf 138553095848026) (lf 1812127763) (lf 1812127763)) (lf 12685058227) (lf 6510272597) (lf 3244331)) (node (lf 50029859659787) (lf 33539064422427) (lf 1859683) (lf 3490145)) (node (lf 1417379) (lf 1745097) (lf 130307900154029) (lf 100065759117336))) (node (node (node (lf 1812062219) (lf 136351656640566) (lf 1812062219) (lf 1812062219)) (lf 4362477609) (lf 14027423888) (lf 1139544861982818492)) (node (node (lf 46732801122323) (lf 16912449637) (lf 46732801122323) (lf 46732801122323)) (lf 1396146124410372118) (lf 50033349713947) (lf 3391803)) (node (lf 14832378011) (lf 35738222026797) (lf 1941733) (lf 3375473)) (node (lf 100616656707719) (lf 1646665) (lf 1657395038596497456) (lf 1425438))) (node (node (node (lf 9731940491) (lf 119859653066816) (lf 9731940491) (lf 9731940491)) (lf 63225610018867) (lf 133605361361107) (lf 3195139)) (node (lf 30238650327047) (lf 31339772715033) (lf 68725987057755) (lf 3260741)) (node (lf 18144022454295) (lf 16980091067) (lf 7047274537) (lf 3375485)) (node (lf 11342766217) (lf 6107521035) (lf 2007157) (lf 1425571)))) (node (node (node (node (lf 1335431) (lf 16241680498) (lf 1335431) (lf 1335431)) (lf 8633859947400709554314) (lf 15906480331) (lf 9150688575524852891828)) (node (node (lf 97316511015053) (lf 126458199326806) (lf 97316511015053) (lf 97316511015053)) (lf 8929043885775664726162) (lf 16443416725) (lf 3522847)) (node (lf 101715631349911) (lf 136902151184565) (lf 6510338079) (lf 3424599)) (node (lf 12953329809) (lf 869298094524989600) (lf 130307900137643) (lf 9664462864))) (node (node (node (lf 13355835527) (lf 16241770610) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 1504253957554880526) (lf 68726792364093)) (node (node (lf 5570256915) (lf 15704342624) (lf 5570256915) (lf 5570256915)) (lf 12416622741) (lf 6510272537) (lf 3309873)) (node (lf 10404368998033136959498) (lf 1414163272302936090) (lf 106994141370980030466244642) (lf 3342691)) (node (lf 1876137) (lf 125358554317000) (lf 1067481769849749676) (lf 117657945423896))) (node (node (node (lf 5033385995) (lf 117660227125306) (lf 5033385995) (lf 5033385995)) (lf 106114751783085) (lf 63227757764691) (lf 8658067577)) (node (node (lf 12147957909) (lf 136354877866086) (lf 12147957909) (lf 12147957909)) (lf 100617327796375) (lf 12765570287405265141786) (lf 3277117)) (node (lf 12684845197) (lf 68723839311925) (lf 57731273482279) (lf 3506545)) (node (lf 127005875298439) (lf 7047094345) (lf 64329148424243) (lf 548894))) (node (node (node (lf 918828891648401546) (lf 126456722931776) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878470707) (lf 133605361344659) (lf 3293443)) (node (lf 84023517546404981246148614) (lf 66524816023605) (lf 68725987057741) (lf 3211591)) (node (lf 10551960966121102983190) (lf 139101174472877) (lf 8121032745) (lf 3359103)) (node (lf 15637815465) (lf 129207314784459) (lf 68727329415253) (lf 12483584058)))) (node (node (node (node (lf 89070240874630) (lf 16912769148) (lf 89070240874630) (lf 89070240874630)) (lf 4094009387) (lf 14027432077) (lf 8121131113)) (node (node (lf 114910844559497) (lf 138552827412566) (lf 114910844559497) (lf 114910844559497)) (lf 3825639475) (lf 5839052823) (lf 3260709)) (node (lf 720660063086346376) (lf 136902151184537) (lf 778327) (lf 3359067)) (node (lf 417827) (lf 106115221553312) (lf 7315742797) (lf 128652524994576))) (node (node (node (lf 7305658333200028598407) (lf 105565330604086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702699) (lf 6510223433) (lf 14020102025498287898684)) (node (node (lf 14161191059) (lf 15435874405) (lf 14161191059) (lf 14161191059)) (lf 1499191) (lf 6510256153) (lf 3391797)) (node (lf 12550627467) (lf 102816351084699) (lf 1089999767986790562) (lf 3457383)) (node (lf 1026919682631073954) (lf 6912925767) (lf 15705358510) (lf 15369175064))) (node (node (node (lf 13624254603) (lf 15369453626) (lf 13624254603) (lf 13624254603)) (lf 106114751783057) (lf 63227757748243) (lf 1056889)) (node (node (lf 17044108140563) (lf 138554169589866) (lf 17044108140563) (lf 17044108140563)) (lf 101167352037526) (lf 990912328639266970) (lf 3440961)) (node (lf 12684796045) (lf 106115557187765) (lf 1612345848116068390) (lf 3309941)) (node (lf 1384489) (lf 13490512009) (lf 1666395090623021106) (lf 827422))) (node (node (node (lf 2080514063) (lf 138551351017536) (lf 2080514063) (lf 2080514063)) (lf 92487031319405306755432466) (lf 1089990970819895442) (lf 3482023)) (node (lf 118207768879239) (lf 94300641405253634983526424) (lf 139103053766869) (lf 3195211)) (node (lf 1318945) (lf 9298023808194401697964) (lf 128108608430249) (lf 3473791)) (node (lf 8560118009301034123400) (lf 128657491853515) (lf 66528305913909) (lf 14362632278)))) (node (node (node (node (lf 4764852231) (lf 1425475) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 8707854109071898132620) (lf 16712106216)) (node (node (lf 7674638256168252850316) (lf 126458467762266) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7852204085) (lf 14430126230) (lf 3211559)) (node (lf 1269787) (lf 9150449853405299277976) (lf 6510321697) (lf 3342685)) (node (lf 1466531) (lf 811075) (lf 8389500973) (lf 10200793112))) (node (node (node (lf 110511187435657) (lf 12214640694) (lf 110511187435657) (lf 110511187435657)) (lf 792729753094504590) (lf 663569) (lf 139104597410012)) (node (node (lf 12013756563) (lf 16241279077) (lf 12013756563) (lf 12013756563)) (lf 11437233557518980268054) (lf 12691900401952093700120) (lf 3506487)) (node (lf 120409073868939) (lf 103366643761306) (lf 893029) (lf 3457387)) (node (lf 10846928731713944436742) (lf 118210990497927) (lf 7047094321) (lf 136349643374616))) (node (node (node (lf 11476885643) (lf 136351925076026) (lf 11476885643) (lf 11476885643)) (lf 864788446912544912) (lf 102158438020455122562727954) (lf 1056833)) (node (lf 47832447000599) (lf 66524279136309) (lf 120410617757850) (lf 3547567)) (node (lf 990895282853200020) (lf 12685107381) (lf 1044962122311188646) (lf 3424633)) (node (lf 7046832169) (lf 1663051) (lf 134156727894194) (lf 16241279006))) (node (node (node (lf 96216999387271) (lf 15435874371) (lf 96216999387271) (lf 96216999387271)) (lf 102816485367955) (lf 761941) (lf 3211543)) (node (lf 819738705199775878) (lf 136901614297269) (lf 16980353243) (lf 3408207)) (node (lf 35736342749201) (lf 35738221944865) (lf 59930565173323) (lf 9663922192)) (node (lf 10994520700901422022666) (lf 5436448843) (lf 139104933028083) (lf 1335392))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342563) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102816082649227) (lf 7315628109) (lf 139104933028053)) (node (node (lf 1187857) (lf 14362083414) (lf 1187857) (lf 1187857)) (lf 133603213598867) (lf 14295916693) (lf 3440927)) (node (lf 1253401) (lf 136901614297257) (lf 6510338139) (lf 3277139)) (node (lf 53330676293649) (lf 11806492703664302850080) (lf 1630362445917274154) (lf 105562780467216))) (node (node (node (lf 13355786375) (lf 1876142) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 1504253957957566534) (lf 136905574121656)) (node (node (lf 3422740499) (lf 827488) (lf 3422740499) (lf 3422740499)) (lf 12148170901) (lf 8120885333) (lf 3309867)) (node (lf 50031738740763) (lf 32439015923739) (lf 63229100089443) (lf 3514795)) (node (lf 1482915) (lf 1745101) (lf 139104127393965) (lf 102264782405656))) (node (node (node (lf 2885804043) (lf 138550679928886) (lf 2885804043) (lf 2885804043)) (lf 3288670225) (lf 14027391120) (lf 1139544861982818492)) (node (node (lf 10268876947) (lf 16913309820) (lf 10268876947) (lf 10268876947)) (lf 101717107957927) (lf 12765570287955625001034) (lf 3506491)) (node (lf 10403094669) (lf 68723839311931) (lf 2007269) (lf 3408241)) (node (lf 127005875314855) (lf 598087) (lf 1990771) (lf 12214255646))) (node (node (node (lf 11610988683) (lf 12885688384) (lf 11610988683) (lf 11610988683)) (lf 32439150206995) (lf 133605361377491) (lf 3227907)) (node (lf 47830836371463) (lf 66524279136297) (lf 68725718605909) (lf 3293509)) (node (lf 18144022454287) (lf 12953559221) (lf 66527500755017) (lf 3391869)) (node (lf 15637749927) (lf 7181262859) (lf 68727597867123) (lf 12214255651)))) (node (node (node (node (lf 1204363) (lf 16643981347) (lf 1204363) (lf 1204363)) (lf 8633913990596238000266) (lf 13758980237) (lf 9298262528114529304756)) (node (node (lf 114910844559503) (lf 128657222615126) (lf 114910844559503) (lf 114910844559503)) (lf 8929061900174174208146) (lf 1761367) (lf 3178789)) (node (lf 101715094462601) (lf 136901614280857) (lf 6376087639) (lf 3490135)) (node (lf 106113677861009) (lf 106115490054320) (lf 1062978719843958954) (lf 9664503824))) (node (node (node (lf 11208417415) (lf 16644423800) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 1712209) (lf 14020102025498824900700)) (node (node (lf 5570453523) (lf 16241279072) (lf 5570453523) (lf 5570453523)) (lf 16443187381) (lf 8120885321) (lf 3162419)) (node (lf 10404369013426299748362) (lf 1414162721943142426) (lf 133606435250403) (lf 3359079)) (node (lf 1482925) (lf 1630279) (lf 1925351) (lf 119856968712216))) (node (node (node (lf 5033517067) (lf 119859250413626) (lf 5033517067) (lf 5033517067)) (lf 97318524526737) (lf 63228026200147) (lf 1056893)) (node (node (lf 14295441557) (lf 138553901154406) (lf 14295441557) (lf 14295441557)) (lf 828762948696850582) (lf 121510733439131) (lf 3350935)) (node (lf 14832328845) (lf 68723839311917) (lf 56631493189671) (lf 3391859)) (node (lf 6715398561535624495238) (lf 860233) (lf 1666395641519816786) (lf 14362001438))) (node (node (node (lf 1171471) (lf 128655746220096) (lf 1171471) (lf 1171471)) (lf 63225610002451) (lf 1089990970954121427) (lf 3326211)) (node (lf 100615582834835) (lf 66524816023593) (lf 12839366271999406669900) (lf 3293511)) (node (lf 10551960966121102983182) (lf 16980123837) (lf 108807751456828358694338600) (lf 3383707)) (node (lf 12416524425) (lf 120410282221707) (lf 68727329415221) (lf 12885426211)))) (node (node (node (node (lf 1105927) (lf 12215238710) (lf 1105927) (lf 1105927)) (lf 7315234859) (lf 15906611405) (lf 8121131065)) (node (node (lf 6493974569610265067656) (lf 14630518874) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094074931) (lf 47834326425623) (lf 3309861)) (node (lf 828750302635278484) (lf 136901614182553) (lf 6376054815) (lf 3391835)) (node (lf 811043) (lf 581699) (lf 7315742765) (lf 133050571571216))) (node (node (node (lf 84122371432583) (lf 117659958689846) (lf 84122371432583) (lf 84122371432583)) (lf 11879702695) (lf 663625) (lf 139104664527069)) (node (node (lf 10403111059) (lf 15436914790) (lf 10403111059) (lf 10403111059)) (lf 31339772796967) (lf 8120967241) (lf 3359031)) (node (lf 14698111115) (lf 846779546229620890) (lf 1876069) (lf 3309929)) (node (lf 1368103) (lf 6912794631) (lf 7315726417) (lf 126454038577176))) (node (node (node (lf 10403045515) (lf 126456320278586) (lf 10403045515) (lf 10403045515)) (lf 106114751766673) (lf 63228026183699) (lf 8658034785)) (node (node (lf 17044108140551) (lf 136355683172466) (lf 17044108140551) (lf 17044108140551)) (lf 100617260679318) (lf 120960977617050) (lf 3473729)) (node (lf 14832607381) (lf 106115557187757) (lf 1612345298024710182) (lf 3342709)) (node (lf 3288670247) (lf 15638077641) (lf 134706483716275) (lf 1875998))) (node (node (node (lf 2080497675) (lf 14362001475) (lf 2080497675) (lf 2080497675)) (lf 102816619602099) (lf 696403) (lf 3514795)) (node (lf 118209782161559) (lf 94300641436780481642561560) (lf 14832853205) (lf 3244363)) (node (lf 18144022437905) (lf 1581121) (lf 136904835670185) (lf 3506559)) (node (lf 1400875) (lf 119860459298954) (lf 112434528969722038816768052) (lf 14630469667)))) (node (node (node (node (lf 2617434119) (lf 14362722390) (lf 2617434119) (lf 2617434119)) (lf 11879686315) (lf 5436432455) (lf 136905574121656)) (node (node (lf 7674638256168252850312) (lf 128657491050586) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7852236853) (lf 118211594469526) (lf 3309863)) (node (lf 32437673615379) (lf 1531963) (lf 53332555735073) (lf 3318163)) (node (lf 1859747) (lf 630857) (lf 110016824868412175078228012) (lf 10200834072))) (node (node (node (lf 900812294115631238) (lf 15369420854) (lf 900812294115631238) (lf 900812294115631238)) (lf 1450033) (lf 6510223437) (lf 139104597409980)) (node (node (lf 14161240211) (lf 16242221170) (lf 14161240211) (lf 14161240211)) (lf 1396146674501828646) (lf 1794139) (lf 3522871)) (node (lf 981886983751221386) (lf 102816283967642) (lf 958565) (lf 3178861)) (node (lf 10847144904496058220550) (lf 127008023044231) (lf 1657395038865129552) (lf 138548666662936))) (node (node (node (lf 13624369291) (lf 138550948364346) (lf 13624369291) (lf 13624369291)) (lf 864788446912512144) (lf 120410953392339) (lf 8657838145)) (node (lf 30238650327059) (lf 35737953558569) (lf 1810525) (lf 3178821)) (node (lf 990895282853200012) (lf 139100906021045) (lf 1908841) (lf 3449251)) (node (lf 7046897705) (lf 6107537483) (lf 134156727763122) (lf 16643981342))) (node (node (node (lf 79174434898054) (lf 15704342595) (lf 79174434898054) (lf 79174434898054)) (lf 133603213615283) (lf 958549) (lf 3244315)) (node (lf 963853893275631750) (lf 106115288719529) (lf 16980353237) (lf 3457359)) (node (lf 53328528793617) (lf 35737953509409) (lf 59930565173291) (lf 10939924496)) (node (lf 10994736873683535806474) (lf 6241755211) (lf 136905641320661) (lf 1876003))))) (node (node (node (node (node (lf 1138823) (lf 15704809578) (lf 1138823) (lf 1138823)) (lf 129205167055019) (lf 14027432139) (lf 139104933028021)) (node (node (lf 26940249612303) (lf 14362124374) (lf 26940249612303) (lf 26940249612303)) (lf 6863008549520194945170) (lf 16443482325) (lf 3473695)) (node (lf 84122774184073) (lf 136901614297241) (lf 6510338135) (lf 3293523)) (node (lf 10805780625) (lf 106115557171377) (lf 1630361895557480490) (lf 117657408552976))) (node (node (node (lf 10134610055) (lf 15436464230) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 1504253957957566478) (lf 2072701)) (node (node (lf 5570224147) (lf 1876064) (lf 5570224147) (lf 5570224147)) (lf 16443154611) (lf 6510272585) (lf 3326251)) (node (lf 50031738707987) (lf 1414163272303001642) (lf 106993846205060452603936802) (lf 3539297)) (node (lf 1417385) (lf 1876173) (lf 1135037413930598604) (lf 105563317338136))) (node (node (node (lf 5033287691) (lf 105565599039546) (lf 5033287691) (lf 5033287691)) (lf 4362477585) (lf 1728595) (lf 1056863)) (node (node (lf 117108257235091) (lf 128658296356966) (lf 117108257235091) (lf 117108257235091)) (lf 101717107957911) (lf 12765570287955625000986) (lf 3522875)) (node (lf 12684845205) (lf 68723570860085) (lf 1892455) (lf 3457393)) (node (lf 100617059360903) (lf 7047028807) (lf 64329148555347) (lf 12482723870))) (node (node (node (lf 11611021453) (lf 12885729344) (lf 11611021453) (lf 11611021453)) (lf 63225878454323) (lf 120410953375891) (lf 3260675)) (node (lf 47832447049751) (lf 66524279136281) (lf 68725718605901) (lf 3342661)) (node (lf 18144022421519) (lf 139101174472885) (lf 66527500754985) (lf 3416479)) (node (lf 12416589993) (lf 58829979607051) (lf 66528306159701) (lf 12215148598)))) (node (node (node (node (lf 1335435) (lf 16644333688) (lf 1335435) (lf 1335435)) (lf 1417261) (lf 14832771277) (lf 9298276040562678857908)) (node (node (lf 97316510998665) (lf 133055269191766) (lf 97316510998665) (lf 97316510998665)) (lf 8929061901273685835922) (lf 5839151175) (lf 3195173)) (node (lf 101715094446217) (lf 106115288604825) (lf 778331) (lf 3211609)) (node (lf 319523) (lf 106115490054304) (lf 1941613) (lf 15369109520))) (node (node (node (lf 13355901063) (lf 16912859260) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488486540) (lf 6510223437) (lf 14020102025498824900668)) (node (node (lf 10403094675) (lf 16643981408) (lf 10403094675) (lf 10403094675)) (lf 16443220149) (lf 8120885273) (lf 3277107)) (node (lf 12550627475) (lf 103916399648939) (lf 1053968771944571042) (lf 3408231)) (node (lf 1876141) (lf 6912811079) (lf 1925295) (lf 10201333784))) (node (node (node (lf 10403029131) (lf 12483035194) (lf 10403029131) (lf 10403029131)) (lf 106114751783081) (lf 63228026216531) (lf 8658067553)) (node (node (lf 954862087250813074) (lf 133056611369066) (lf 954862087250813074) (lf 954862087250813074)) (lf 101167352135846) (lf 121510733373595) (lf 3375425)) (node (lf 12684894349) (lf 11658900734477227950124) (lf 1612345848116297798) (lf 3424627)) (node (lf 8486285992611741450374) (lf 14027399367) (lf 1666395641519816754) (lf 14630469662))) (node (node (node (lf 17043571204103) (lf 133053792796736) (lf 17043571204103) (lf 17043571204103)) (lf 63225878437907) (lf 981902380739747986) (lf 3350935)) (node (lf 118207768879251) (lf 66524816023577) (lf 12839492372788973043788) (lf 3342663)) (node (lf 10551960966121102950414) (lf 16980091061) (lf 136904835915977) (lf 3408255)) (node (lf 15637881001) (lf 129206375243915) (lf 68727597867093) (lf 12886237248)))) (node (node (node (node (lf 1543626759) (lf 12483674170) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 14832738445) (lf 8121032761)) (node (node (lf 7674566190327676371080) (lf 14630559834) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852171315) (lf 12617996332616565440534) (lf 3326245)) (node (lf 828750302635278472) (lf 7084382990303170461848) (lf 778271) (lf 3490139)) (node (lf 1368227) (lf 614467) (lf 68726792478765) (lf 136349106503696))) (node (node (node (lf 92919001325703) (lf 119858981978166) (lf 92919001325703) (lf 92919001325703)) (lf 11745452199) (lf 794705) (lf 139104664527037)) (node (node (lf 12013723795) (lf 15704342629) (lf 12013723795) (lf 12013723795)) (lf 31339772796951) (lf 6510157849) (lf 3408183)) (node (lf 14698373275) (lf 103366643826858) (lf 827491) (lf 3342697)) (node (lf 56628540153895) (lf 98531217821732469624815622) (lf 7315726385) (lf 128653061865496))) (node (node (node (lf 11476787339) (lf 128655343566906) (lf 11476787339) (lf 11476787339)) (lf 106114751733905) (lf 102157552558725185994768402) (lf 8658034753)) (node (node (lf 30238650343447) (lf 138554706460786) (lf 30238650343447) (lf 30238650343447)) (lf 1515577) (lf 120960977551514) (lf 3506497)) (node (lf 846764701211852940) (lf 12953559227) (lf 128108608643271) (lf 3252619)) (node (lf 3825541159) (lf 15638012041) (lf 134706483585203) (lf 15435874334))) (node (node (node (lf 2080497671) (lf 14630469699) (lf 2080497671) (lf 2080497671)) (lf 100617462112403) (lf 6241820755) (lf 3547567)) (node (lf 118209782145171) (lf 106115288719541) (lf 139103053766861) (lf 3342667)) (node (lf 35736342749209) (lf 35738222010417) (lf 1049465172316979368) (lf 3539327)) (node (lf 58827831877675) (lf 128656552321162) (lf 112434676543674628493180980) (lf 14631067738)))) (node (node (node (node (lf 4764917767) (lf 14631157850) (lf 4764917767) (lf 4764917767)) (lf 12684992683) (lf 5436432399) (lf 16712106168)) (node (node (lf 7674638256168252833928) (lf 133055537627226) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 93091568025198314593337364) (lf 14430027926) (lf 3162411)) (node (lf 50029859659795) (lf 33539064487979) (lf 6510223393) (lf 3375457)) (node (lf 10773348927599370633250) (lf 11953940565911115726914) (lf 139104127639757) (lf 10939990040))) (node (node (node (lf 900812294652502150) (lf 126456051843126) (lf 900812294652502150) (lf 900812294652502150)) (lf 4362477613) (lf 6510223433) (lf 139104597278908)) (node (node (lf 14161436819) (lf 16643981413) (lf 14161436819) (lf 14161436819)) (lf 1396146674501828630) (lf 51133398278219) (lf 3211577)) (node (lf 10805797005) (lf 1548349) (lf 1876195) (lf 3244397)) (node (lf 100617059377319) (lf 126458200129735) (lf 1657395038865129520) (lf 286750))) (node (node (node (lf 13624500363) (lf 12885450816) (lf 13624500363) (lf 13624500363)) (lf 1466419) (lf 133605092925651) (lf 3162371)) (node (lf 47830836371475) (lf 35737953558553) (lf 53332555817045) (lf 3195205)) (node (lf 990895282450497676) (lf 12685107373) (lf 8121032807) (lf 3187075)) (node (lf 11879653543) (lf 7181279307) (lf 1099011914909499570) (lf 16912449566))) (node (node (node (lf 95667176464522) (lf 16241279043) (lf 95667176464522) (lf 95667176464522)) (lf 102816619585683) (lf 7852499029) (lf 3277083)) (node (lf 963870386017198226) (lf 106115288719513) (lf 16980353229) (lf 3490127)) (node (lf 53330676293663) (lf 11806492703664571351088) (lf 58830516477995) (lf 11678122000)) (node (lf 102816082665643) (lf 7315497035) (lf 136905641320629) (lf 1876131))))) (node (node (node (node (node (lf 1204359) (lf 16241279011) (lf 1204359) (lf 1204359)) (lf 129205167022219) (lf 14832738507) (lf 9298276040563618513076)) (node (node (lf 44533509398543) (lf 15369683030) (lf 44533509398543) (lf 44533509398543)) (lf 8929061901273753084066) (lf 14832803989) (lf 3490079)) (node (lf 101715094462613) (lf 106115288703129) (lf 794719) (lf 3342675)) (node (lf 12953329817) (lf 106115288670369) (lf 15906726115) (lf 119856431841296))) (node (node (node (lf 11208351879) (lf 15704899690) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 1504253957957533710) (lf 68727329366109)) (node (node (lf 3422773267) (lf 15435874400) (lf 3422773267) (lf 3422773267)) (lf 12685090997) (lf 8120967255) (lf 3211569)) (node (lf 10404224882845061103626) (lf 1414163272303001626) (lf 106994141352965631956762658) (lf 3309923)) (node (lf 1482921) (lf 1876181) (lf 1135037413930598572) (lf 10201096216))) (node (node (node (lf 2885902347) (lf 12482797626) (lf 2885902347) (lf 2885902347)) (lf 11215908654132547092496) (lf 50033618231379) (lf 25636634718)) (node (node (lf 12147925139) (lf 133056342933606) (lf 12147925139) (lf 12147925139)) (lf 101717107859607) (lf 12765570287955624935450) (lf 3178813)) (node (lf 14832328853) (lf 68723570860077) (lf 57731273482311) (lf 3482023)) (node (lf 127005875364007) (lf 663625) (lf 64329148555315) (lf 12885426206))) (node (node (node (lf 13758505101) (lf 15369502784) (lf 13758505101) (lf 13758505101)) (lf 32439284424723) (lf 133605092909203) (lf 3285391)) (node (lf 47832446984199) (lf 35737953542169) (lf 68725987057749) (lf 3162439)) (node (lf 17044242358287) (lf 12953559213) (lf 8121032777) (lf 3539325)) (node (lf 11879653513) (lf 99740291233316286277107722) (lf 66528306159669) (lf 12482723875)))) (node (node (node (node (lf 1335443) (lf 16912449571) (lf 1335443) (lf 1335443)) (lf 3288703019) (lf 15906513101) (lf 2039929)) (node (node (lf 114910844559501) (lf 136353804124246) (lf 114910844559501) (lf 114910844559501)) (lf 1482805) (lf 5839151127) (lf 3227941)) (node (lf 6789122479188201341064) (lf 136902151184553) (lf 6376087583) (lf 3293529)) (node (lf 352291) (lf 106115489988768) (lf 8389501035) (lf 126453501706256))) (node (node (node (lf 13356032135) (lf 102266795671606) (lf 13356032135) (lf 13356032135)) (lf 97318524510375) (lf 663629) (lf 14020102025498824769596)) (node (node (lf 12013707411) (lf 16912449632) (lf 12013707411) (lf 12013707411)) (lf 9002857885867424759956) (lf 8120967253) (lf 3309875)) (node (lf 14698111123) (lf 103916399583387) (lf 1089997568963535010) (lf 3424615)) (node (lf 1876149) (lf 56629748359175) (lf 1892527) (lf 10201374744))) (node (node (node (lf 11476770955) (lf 12483076154) (lf 11476770955) (lf 11476770955)) (lf 97318524493969) (lf 50033618214931) (lf 8658067521)) (node (node (lf 1237015) (lf 136355146301546) (lf 1237015) (lf 1237015)) (lf 101167352135830) (lf 120960977617098) (lf 3408193)) (node (lf 14832607393) (lf 11658900736126696718380) (lf 1612345848116297766) (lf 3178869)) (node (lf 8486322021408760414342) (lf 15638012103) (lf 1666395641519685682) (lf 786462))) (node (node (node (lf 1140973575) (lf 136352327729216) (lf 1140973575) (lf 1140973575)) (lf 92487031301390908245950482) (lf 1089988771796639890) (lf 3449251)) (node (lf 100615582834823) (lf 94298575369917379513745432) (lf 12839492374438441812044) (lf 3162443)) (node (lf 10551960965571011592206) (lf 16980091053) (lf 136904835915945) (lf 3441023)) (node (lf 15637749897) (lf 129207314768011) (lf 68727597867061) (lf 14362001443)))) (node (node (node (node (lf 2617368583) (lf 12886327360) (lf 2617368583) (lf 2617368583)) (lf 7315267629) (lf 15906480269) (lf 13872528070710125199416)) (node (node (lf 7674638247921714299016) (lf 15369715802) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094107701) (lf 14430126278) (lf 3162407)) (node (lf 828750302635262088) (lf 9150418326558640242840) (lf 6510321745) (lf 3244381)) (node (lf 1400995) (lf 680003) (lf 8389501005) (lf 138548129792016))) (node (node (node (lf 92919001391241) (lf 12214599734) (lf 92919001391241) (lf 92919001391241)) (lf 11745452175) (lf 6510223377) (lf 139104664395965)) (node (node (lf 14161207443) (lf 15705350250) (lf 14161207443) (lf 14161207443)) (lf 30239992635415) (lf 8120967193) (lf 3424567)) (node (lf 120409073868947) (lf 103366643826842) (lf 860261) (lf 3391851)) (node (lf 56628540137479) (lf 127008023060679) (lf 7315529777) (lf 133051108442136))) (node (node (node (lf 13624270987) (lf 133053390143546) (lf 13624270987) (lf 13624270987)) (lf 797232803100295312) (lf 102158438002440724053245970) (lf 1056865)) (node (node (lf 47830836387863) (lf 138555109113976) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558581) (lf 990912328639266970) (lf 3522881)) (node (lf 990879889287708812) (lf 139101174472891) (lf 128108608413863) (lf 3375481)) (node (lf 3825606697) (lf 1044949476249747592) (lf 134156727894226) (lf 15704342558))) (node (node (node (lf 96216999387275) (lf 1876035) (lf 96216999387275) (lf 96216999387275)) (lf 133602945179827) (lf 7852433491) (lf 3383707)) (node (lf 118209782145159) (lf 101717107974297) (lf 14832853197) (lf 3359055)) (node (lf 53328528793625) (lf 35738222010401) (lf 1925227) (lf 83572547584016)) (node (lf 58827831861259) (lf 1679437) (lf 112434676557187076642734132) (lf 786467)))) (node (node (node (node (lf 4765048839) (lf 1425504) (lf 4765048839) (lf 4765048839)) (lf 11611234445) (lf 5436399631) (lf 136905574121656)) (node (node (lf 1204243) (lf 136354072559706) (lf 1204243) (lf 1204243)) (lf 12416622771) (lf 118211594469526) (lf 3195179)) (node (lf 32437673615371) (lf 33539064487963) (lf 106390194929471084095471648) (lf 3408225)) (node (lf 1384611) (lf 1679561) (lf 139104127639725) (lf 11678187544))) (node (node (node (lf 1138699) (lf 128655075131446) (lf 1138699) (lf 1138699)) (lf 3288702993) (lf 6510223377) (lf 139104060407996)) (node (node (lf 7748434236364146507923) (lf 16644874360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501730326) (lf 51133398212635) (lf 3359035)) (node (lf 12684894363) (lf 35738222026805) (lf 1908965) (lf 3285391)) (node (lf 96218610196615) (lf 126457260597382) (lf 1657395038864932912) (lf 1335326))) (node (node (node (lf 7453250302387237781643) (lf 117660629778496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 32439284441139) (lf 118211795902611) (lf 3187075)) (node (lf 47832446984211) (lf 66524816023607) (lf 53332555817037) (lf 3227973)) (node (lf 990895282853150860) (lf 139100906021037) (lf 7047274569) (lf 3219847)) (node (lf 12416524455) (lf 7181393995) (lf 133605831098546) (lf 1425443))) (node (node (node (lf 95667176464518) (lf 16643981379) (lf 95667176464518) (lf 95667176464518)) (lf 133603213631667) (lf 14832804051) (lf 3359007)) (node (lf 963870386017198214) (lf 136902151184567) (lf 1135028616763703500) (lf 3539279)) (node (lf 53328528744465) (lf 11806492703664571351072) (lf 1630362445917470794) (lf 100065222246416)) (node (lf 102815948431499) (lf 6241787981) (lf 139104664576213) (lf 15435874339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x166a46cc463092d 0x91440b48db8a72 0x10d421148dd8efa 0x1406456889f0a02) (w 0x16ec2e082170b35 0x10d4283842291bf 0x237e29c88de91c3 0x238e1c983990a99)) (q (w 0x23960c681930a9d 0x19fa473c2450f29 0x23a6366867f8ed6 0x23ae453855d1159) (w 0x1574476c4b70f65 0x23c63b586cc91df 0x5f4479c12302d1 0x227c3ed88590a06))) (q (q (w 0x1b5e33a86d691eb 0x23b646488ed114d 0x1a1c1c186730da9 0x1d663ad875891ef) (w 0x48c42648f98da2 0x23f62ae882491f7 0x23fe44c812310a5 0x191a480c67f0e39)) (q (w 0x1da233bc6770ed2 0x241638e89038ed6 0x1dac35f49078c8e 0x242621f878e8d7f) (w 0x674371871b0d25 0x19c4398490b873a 0x1d5a487c553121b 0xb3a481c6471206)))) (q (q (q (w 0x1dac3a0491185aa 0x245633a86889227 0x166c36f87550e79 0x1dcc323459b873a) (w 0x191c33a87748ee7 0x33c16746898d12 0x2466078849c922f 0x1e2248dc12302d5)) (q (w 0x170248ec17d02f2 0x1d041c1891f8c2a 0xa0c00849218d9a 0x1d7435549238332) (w 0x674137868b0d57 0x249e16f82ba924b 0x1832494c34306f9 0xd14316492b8556))) (q (q (w 0x1272496c6490bde 0x244c395492f879a 0x3540b6472b8b76 0xa7c142493182ee) (w 0x874110863a9267 0x24de35f86cc926b 0x1b7a49cc18710c5 0x13ac1ce87170eaa)) (q (w 0x24f62fc85da9277 0x24fe1c088e902d9 0x2506438835510b5 0x21124a1c3070361) (w 0x25064a0836b06c2 0x1f724a2c7f10021 0x1c824a3c7c706d6 0x1d1c37d49498e46))))) (q (q (q (q (w 0x1bf24a6c7711297 0x19bc35b46fd8e46 0x1ade480851e8cdf 0x253e3b187650d9d) (w 0x254609781330021 0x1c74388c76b0e21 0x255633986c292a7 0x1a04360c7650d81)) (q (w 0x25564aa871492af 0x25664268361115d 0x256e422865b1099 0x212a4aec64f115d) (w 0x424a8c7e912a2 0x4b409887f58fea 0x1d824a8c951026a 0x2044008495f8e22))) (q (q (w 0x1fb63f6801092c3 0x424b1c7f90021 0x1dbc32347e98fd2 0x250e186894292cb) (w 0x259e28685111101 0x25a628a85110f95 0x1ff61d487fd0021 0x1b34359c76b0d65)) (q (w 0x25b612e832692d7 0x25be2a085430c71 0x1a0a4b8c75b0e11 0x1f9400849738cde) (w 0x25d6124838e8fcb 0xb7c447497786d2 0xb4a4bcc85f1066 0x13d41d4497b838e)))) (q (q (q (w 0x20cc253884089eb 0x1d943b1497d906e 0x19ce339868692ff 0x22b2343c1e30361) (w 0x260641b886305be 0x67435e875f0d19 0x230c40889429307 0x6c24c2c35306ae)) (q (w 0x204441689878492 0x199c35649899186 0x20b2333c69104e2 0x6c24c4c989049a) (w 0xe723f8c8870fe2 0x66419a498b8db6 0x150c31d498d832e 0x26344a1898f8a82))) (q (q (w 0x230c40881b09287 0xc1c18689431023 0x26461b4838e931b 0x19b60ce866d0d29) (w 0x261a34ac5f90c39 0x17f43434987849a 0x65430e86210a86 0x264e2a185d88d0f)) (q (w 0xd5c19b49958a7a 0x207c1018962932f 0x6540cc82d29333 0x26762fc85d89337) (w 0x1c744cfc76b0ded 0x268e3b287129343 0x2696327864910dd 0x21ba4d3c5f90c31)))))) (q (q (q (q (q (w 0x1a124d4c6510cb2 0x26b621389ab9296 0x26be32886571159 0x207c0d889871321) (w 0x1fe63fc88a5115e 0x188415681e90361 0xb324c8c2230c3a 0xb324d8c1950332)) (q (w 0x26c44c382330542 0x26c628a87c0930f 0x191c1c088f10ed1 0x2184226886c91e3) (w 0x26d62ae85509367 0xbc247bc8f702d9 0x424dbc8bd1306 0x266c00849b98fc2))) (q (q (w 0x26ee29187d69337 0x148c45449bd8fb2 0x14f42a185d6937f 0x270e22f84989383) (w 0x5b20e6c1950399 0x9cc19a49c58d12 0x150c30d49c786a2 0x9f416749c98a7e)) (q (w 0x19c43a249cb81d6 0x206c253882a939b 0x6940d58316939f 0x1d363ad874c93a3) (w 0x13e02780550125 0x134c26c840707e9 0x274e4a7837e80ab 0x275614f82a7066d)))) (q (q (q (w 0x1a2c4ebc75d0cb9 0x1d2a4ecc19d0006 0x1d9439649db8eca 0xb7c435472d8e96) (w 0x1974001474b919e 0x25fc3a1465d8cbe 0x27762f185ce8cbf 0x1ee24efc21b0415)) (q (w 0x205a4f0c2dd05be 0x1b124f1c81305be 0x14f429746758cea 0x1afc3b0452f8336) (w 0x27962a482ba8d8b 0x1bda4f3c2df0705 0x19c436946f79226 0x141c28a87ce8ce3))) (q (q (w 0x27a62f086389227 0x2132338c6710e89 0x10fc2e049eb84d2 0x27be16f87c693db) (w 0xaf2278c4f109e9 0x27a227ac37f12d6 0x1ce24b5c5cb0b1a 0xab430447398e8e)) (q (w 0xc9a4f4c63f0c72 0x1d9439b49f184d2 0x27ce12a80928e6f 0xc924fac58d0c7d) (w 0x121431f49f78cea 0x1c063ae870093f3 0x156c2a649fb8db6 0x1bbe3ae86ee93fb))))) (q (q (q (q (w 0x18c24ffc23b0b7d 0xb944374a018b1e 0x281623184d89407 0x1cba503c58f0b7d) (w 0x9741694a098eb6 0x28360d283189417 0x182a507c40709a5 0x284630c86210556)) (q (w 0x96612d81a504b1 0x21aa12dc5ad102d 0x15fa509c8690a46 0x178430c496b92d6) (w 0xa7c18a4a158ab6 0x18740f68574862b 0x7a43104a178c32 0x286e39c85829433))) (q (q (w 0xe423cec79d0021 0xa9c1c74a1d8476 0x275c36d4a1f8722 0xe3236dc39d0006) (w 0x275e49982850542 0x28862d785ad0a59 0x99e12f826713b1 0x288e31b82ad0c19)) (q (w 0x18e031836702a9 0xc5a0cfc19f0021 0xc5e1c7838d03ca 0x289630c85431421) (w 0xb4a1e9c3d30751 0x156c30d4a2784fe 0x28ae13f833a9453 0xe32516c3530671)))) (q (q (q (w 0x18fa517c3910446 0x14f42964a31867a 0x193432d88708a5b 0x28d639187489467) (w 0x175a51bc4630931 0x11842698a39890a 0x28f62b986189477 0x7b630c81ed0c39)) (q (w 0x67251fc63d1059 0x105404b46678cce 0x283c26c4a41881a 0x144c06b8168941f) (w 0x291613f85de9487 0x1db2523c7650d01 0x191c2618a499346 0xf6c1f086da9497))) (q (q (w 0x255e4ab8328949b 0x134c267805b07e9 0xaf44b9816c949f 0xa942ea860894a3) (w 0x295632c864694a7 0x295e2c283230ba1 0xf252cc58f0afd 0xf60f5802307a2)) (q (w 0x1c4a52dc1870719 0x131c4798713948e 0x111c36d4a478246 0x15840dc4a5d889e) (w 0x191a52fc5530a9a 0x298e3a38a618ee2 0xab419a47318e62 0x116c1f94a65854a))))))) (q (q (q (q (q (q (w 0x13842634a678752 0x1c8651a872094d3 0x16ea51ac27f0bb1 0xaf2535c55f087a) (w 0x29b60b4897392e6 0x17a537c4350b75 0x9541c8405f80c2 0x29ce0ee81cc94e3)) (q (w 0x191a53ac1770f3d 0xd844164a778eda 0x138451f8a7989c2 0x70418082d0947f) (w 0x28fe26d8a3e94f7 0x1db253ec35514b5 0x191c53fc7630eca 0xe72541c62b1503))) (q (q (w 0x44c3cf46e58dca 0x1574398854c950b 0x2a1e079879e8e63 0x1532544c94f0c61) (w 0x161c2eb472b8e56 0x1c8c3854a8b8bf6 0x191c53f86308e17 0x2a2c4e7881e951b)) (q (w 0x1dd2545c3bf092e 0x191c1958a8f8cea 0x1aee36c86ba9523 0x1b6632382bd0eea) (w 0x2a4e24b802d0931 0x17ec54ac823142d 0x2a66182861c952f 0x2a2c5498a97139d)))) (q (q (q (w 0x29fc3164a8b903e 0xb541c84a7f8c8e 0x238437b85ba9537 0x16ac54546f7886a) (w 0x2a7632b881e9517 0x16ec54fc55b0c41 0x295440b830f086a 0x2a4c1df849694ab)) (q (w 0x8ec04c877c9543 0x16fc035808502e2 0xec421a84270a3e 0x1be43a18aa11036) (w 0x18ac3b187650e3e 0x20b432585d70bc2 0xc0c3104085904a 0x16342c380849547))) (q (q (w 0x13842818417081e 0x2a2c1d4859d105a 0x732042c81f1046 0x2a9616682cf0056) (w 0x2072395c55b0e55 0x104c2048085099e 0x16ac4118a8b0752 0x2a2e2ea8a94810b)) (q (w 0x1d943b6874314a9 0x17f431581b10ec6 0x195c41187e10bc2 0x161c54585d88ec7) (w 0x161e042858d0ec6 0x1e7a3b1c9530a3d 0x13842c3476d860a 0x140c2ce85a1105a))))) (q (q (q (q (w 0xea42408a168b0f 0x161e04288230b0e 0x16ec3a2ca630e89 0x195c281843512a7) (w 0x161c415855d0b1a 0x1caa2c3c825103e 0xc4c39386210a52 0x17f437181b10e36)) (q (w 0x128450b879f073a 0x10d41d884a50952 0x20843f087df1032 0x16342bb85c31046) (w 0x3940b4472b904a 0x118c395881a94ab 0x20b432685a107ee 0x207423083a90b3a))) (q (q (w 0x207c41180850b0e 0x161c40e8463139e 0x1532042c085103e 0xbec16645878aba) (w 0x1cae3b688128b43 0x18aa36fc6df0739 0x16ea32fc5bb0cbe 0x16ac042476d8ab6)) (q (w 0x298e2fc8638810b 0x3b453aca750f81 0xe42545c7e10022 0x205c1888a5b1322) (w 0x5c40bb817d0f3e 0x1da43b5871d0a3e 0x208c3f084e10c8e 0x293406f84948ed3)))) (q (q (q (w 0x14a42a981b714ba 0xe74371871b0e4e 0x238425284a107c2 0x1d1c384872f0df6) (w 0x14143b787710eb6 0x1f7c40c86470762 0xea41fb85771042 0x141440988251046)) (q (w 0xcc04a47099036 0xfa427b84ce8ed7 0x208c1d48709103a 0x2a7455085c3103e) (w 0x297c00b85528e13 0x1c6c393869b0a52 0x1294250839d0dc6 0x1d1c39786fb084e))) (q (q (w 0x20643b787710eb6 0xec428288210fbe 0x78c2ba46fb886a 0x191a397c62103c7) (w 0x170c37d881b0a0a 0x208c1d483f70aee 0x209454e8aa11036 0x18ba282c7090562)) (q (w 0x141440f46fb8bc2 0x1c2609184c68a0b 0x191a371c6e30739 0x14842eb47478a1e) (w 0x177c152860c8a43 0x85c2cd475b8bae 0x1dbe0be87c08b37 0x1c421289a10a3d)))))) (q (q (q (q (q (w 0x1f864fd839c8ee3 0x141238ac7230e29 0x2a3c3234505952e 0x264607282bc8e47) (w 0x14162828aa1139d 0x207a398c7311049 0x1c8c19345058a0a 0x278c1768a868e47)) (q (w 0x18e441649e3902e 0x147a4fdc4db09c2 0x1d1e2708747120a 0x1312482c33d0715) (w 0xcda524c6471492 0xec42114a5f86aa 0x2a3e1d888e0950f 0x141254ac6c50c5d))) (q (q (w 0x6cc2a745058b56 0x2a9e03889c4952f 0x5aa4a6c94d0c8d 0x26b40b54aa980e2) (w 0xbfc30e49ad80e2 0x14b60cd852c9557 0x72a145c1990515 0x150c30441cb832a)) (q (w 0x182e2a1860a8c13 0xa22298c19b0a61 0x65c10542898332 0x8260cb82088417) (w 0xa320e7c195039d 0x150c303428d8332 0xa1e0cc82868c0f 0x24aa142c1990509)))) (q (q (q (w 0x150c306492b8a86 0x16a62a085a88c1b 0x16922bac53f0ae9 0x15042d345a58a82) (w 0x24ce0cc89328b4f 0x277a556c37311b9 0x66c51049df832e 0x294e2a18a529443)) (q (w 0x7ea511c4851445 0x14ec2fa41fb831e 0xed61c983b48beb 0x15aa1f3c39507cd) (w 0x14ec2fb456b8a6e 0x17ce29d85f28bef 0x9ba138c19104e1 0x6340dc426f8322))) (q (q (w 0x11661cb84588373 0x115a22ac39708a9 0x63c0fc4457872e 0x6ee0c681ba83f3) (w 0x1492293c1930a4d 0x64c29445258326 0x24c628489308a53 0x23ca4e1c0ed1385)) (q (w 0x3bc53d48f38a1e 0x29a62818a6894f7 0x275a4c2c9851319 0x644492498d8332) (w 0x26de40589b6924b 0x293237bc6570ded 0xe5c52e49d7872a 0x26b628a89ac949b))))) (q (q (q (q (w 0x24823a3c5090e8d 0x5cc47949218caa 0x19a6334800294bb 0xa335c66b0005) (w 0x198c00146618cc2 0xe33280028cc7 0x672332c68b0339 0x1a3c0ce468b8d1a)) (q (w 0x1a3e348819c8d1b 0xa720cec6930339 0x1b741ce429d8d62 0xe76370839c8d23) (w 0xa72323c7750c8d 0x1d74373429d8eca 0x1a5e3ae86968d27 0x1a7a34ec75d0d39))) (q (q (w 0x1d7c378469f8ebe 0x19863af86608d63 0x1a42345c75f0d15 0x1d5433146918ebe) (w 0x1a363aa868c8cc7 0xa36ec7550dbd 0x1cfc34740038e7e 0xe7639f839c8d1f)) (q (w 0x1c1236fc71b0dd5 0x1c6c38746e18e36 0x19a638d86688dcf 0x1a92371c71b0dc5) (w 0x1b2c33546a58d96 0x6560ca80108cd7 0x420d1c1a30021 0x65c008419b8336)))) (q (q (q (w 0x6660cc8010832f 0x420d0c1a10021 0x200400846cb8f7e 0x1bc640480108dd7) (w 0x42382c80d0021 0x1dec008470f900a 0x2600481b08023 0x6c2006c00d0361)) (q (w 0xe64293400f801e 0x14961cc85248363 0x6c2293c3990a51 0x14d429241b18a6a) (w 0x149e29a85268a4b 0x2882294c53d0a61 0x120452945318a7a 0x1cfe2a18a228e37))) (q (q (w 0x24a23aac40f0b51 0xd5c4a1475d8c9e 0x1d962898a548ebf 0x291a1c2c385130d) (w 0x19343a347758a1e 0x12ac25186e28e8f 0x12540b384288ef7 0x268c4b8894b0992)) (q (w 0x1efe53b896514c2 0x1be2400c3df150d 0xb1449946f99346 0x20261ba8616900b) (w 0x25fc3ab85bd0c5a 0x298453b8677139a 0x24a605e85d8901b 0x250e00680090331)))))))) (q (q (q (q (q (q (q (w 0x24a62eb892908d9 0x29da4c3c3df0991 0xf7c5254a219346 0x291e1e3890a9447) (w 0x822525c58f0c55 0x19dc366420980b2 0x1d163a285be94a7 0x1aba338c6710b7d)) (q (w 0x11fc51c4a558cd2 0x176424085de9473 0x26ae4d5816a950f 0x1ce452c4aaf8852) (w 0x16a2558c82714c2 0x19aa559c63d0452 0x2ad60b680e301ba 0xe3a55bc34b0cd9))) (q (q (w 0x11142904ab986ce 0x25364a684248a43 0xe0a338c6710701 0x19ac3834abb94a6) (w 0x3c00489b8957b 0x11142ed4abf801a 0x2b0e34481689583 0x1c421c89ab0849)) (q (w 0x2b160fa890a9357 0x2442546c58f1519 0xd5c31f491184ba 0x241616a8904958f) (w 0x20523a2c58f0e89 0x7741664ac9826a 0x2b3622284d29597 0x2b3e03783b3084d)))) (q (q (q (w 0xdfa568ca810c5d 0x278c1bf4ad38dae 0x2b5e2d5882695ab 0x2afa56cc2d50719) (w 0x2b6e4118309061e 0x18ba56eca5306fd 0x16344ff4adf8b92 0x287650e85be93ff)) (q (w 0x1f02536c26914d9 0xd8431e4ae182d2 0x278c1768a8495c7 0x12724f1c81705aa) (w 0x97448b4a85819e 0x16ac47e85ba922f 0x2b962f085ca91fb 0x275a399c6e30e65))) (q (q (w 0x16ac4124ae781ba 0x2a4c05989b895d3 0x134c02d8aeb8932 0x2bbe22d8aed899e) (w 0x2aa253fc58f14fd 0x165c48546898d12 0x163c2dd4af18b32 0x2ace559863895e7)) (q (w 0x4642694af58c06 0x1cae3b2872a95ef 0x111457cc3d9099d 0x25c437e84950846) (w 0x12624b8c9650ee6 0x178430e4afb888a 0x197e2f0865e95fb 0x182257fc34311e1))))) (q (q (q (q (w 0xeac24f4b01855a 0x18e4580863e893f 0x2afe4118abe9603 0x130a3f0c7e108ad) (w 0x29e431f4b0387be 0xec45744a7989b6 0x2c1600c83b495d3 0x2c1e21a842511c2)) (q (w 0x205419e820f0651 0x179c51f863d033a 0x136c3ef88210bc2 0x28fc25e85ca947f) (w 0x2c1c1ef84bf0a4a 0x1a4437186e90e4e 0x16fc2ae85690ace 0x137c40c88210b76))) (q (q (w 0x191c33a843509ba 0x1dcc37e89650e9a 0x1b6a51fc6770e82 0xdfc40b4b0980ea) (w 0x122419e836b13c6 0x20ac4fd8b010c7e 0x163451f448989b6 0x170c32386d70912)) (q (w 0x129c4e785191056 0x19ac37644899056 0x114c02386ed8032 0x131c4708425160e) (w 0x268c1ef8a230b06 0x1dcc37e8a770e6e 0x10437649e3886a 0x23842128b0708a6)))) (q (q (q (w 0x1bb621a84c3098e 0x1d4213801d02dd 0x114c26089d70f82 0x1b8c39385250b96) (w 0x15744f186ed07b6 0x206441085bb0c22 0x12bc25384b30fbe 0x25943a68647122a)) (q (w 0x1dcc37e8a771346 0x7621a86770e82 0x130627d84fd0751 0x5f440b836b0c7e) (w 0x16344f1c7c11046 0x252421a851f003a 0xc3455f4a3f8ee6 0xe3c1b483650722))) (q (q (w 0x17043b7823b102e 0x2c0621a855d0a3e 0x20ac40e8489147d 0x147c0b187c0947f) (w 0x1bf44a484c7084a 0xf7c53b87731346 0x10d4042882702c7 0x25244f1851e9617)) (q (w 0x10d458589e38ee6 0x20b451f8829103a 0x23842a385ba9617 0x1bf43a0857f160e) (w 0x29dc3b986770e6e 0x21441383df160f 0x21625384b30b1a 0x191c24e86d715a9)))))) (q (q (q (q (q (w 0x149c2d587310756 0xdac40b833d0aee 0x67256ac4db0c7e 0x1b5c2c9837f05d2) (w 0x209c1ef8647160e 0x2afc40b81d115aa 0x180419e836b06de 0x1f7c04289fb0c7e)) (q (w 0x146426d8829094e 0x1c9c34886e90a2e 0x206441084df0dc6 0x28fc58584b3095e) (w 0x2074415881f139e 0xf7c56b4085905a 0x28fe52b84c893f7 0x109421186e91609))) (q (q (w 0x2b5625985170d22 0xdfa56bc1810f3d 0x75c30b4b078302 0x1492585c5690b82) (w 0xa5c2e686170aba 0x1c9c585819d0526 0x18bc2cc85970dc6 0x273425984af0c56)) (q (w 0x29843a6875912fe 0x10d42f1896514ee 0x13842f18a4b161b 0x212587ca7712fe) (w 0x1f7c4158b0f0976 0x2482042c8211032 0x61c0c2881711ba 0x23760b884b70f3e)))) (q (q (q (w 0x172c588c445092d 0x18444128525076e 0x236c10b85c10aba 0x1b74371873d0e4e) (w 0x85e1e088191042 0x238426183ab1621 0x10d410b83db0e7b 0x58c41589cf095e)) (q (w 0x25943a687150dfa 0x208440c87df161e 0x1dcc33b88dd010a 0x29844e6801d086a) (w 0x1224416401d9056 0x208440c87df161e 0x20ac21a867711ba 0x74c0ce401d803a))) (q (q (w 0x125c05b8470810b 0x23f44134217893a 0x10d45308163139a 0x23f658088248913) (w 0x23744138b018b56 0x19dc0b18949139a 0x12dc3cf877314c2 0x2376415882d086a)) (q (w 0x6742f782d90c2d 0x153c2e081d30372 0x2094398855d0766 0x1d6450487df1042) (w 0x16ac53089cd12ca 0x1b8c34c87270a4e 0x12242cc85970d22 0x20644108163104e))))) (q (q (q (q (w 0x20ac00e84af0966 0x108a0b1c8dd086a 0x2462244c425160a 0x27ec56a47318776) (w 0x27342dd855d104a 0x129c3b98a610dfa 0x137c40c88210a2e 0x9ba46ec58d09ba)) (q (w 0x83c1948325024a 0xe0417482df033a 0x191c36b867506fe 0x205440b8abf03a2) (w 0xcf41b7836b06da 0x1f7c46e863f14f2 0x1464270882d09b6 0xe7435686e3003a))) (q (q (w 0x2064410882b0966 0x760b184dd09be 0x4962ff845d0bad 0x17620b1c0f30939) (w 0xfec211439d8c02 0x5433548dd87fe 0x27ee2138423008a 0xe3a582c40907e9)) (q (w 0xdb455f4b0f8312 0x1b7438b84ec9627 0x172c0558454962b 0xfbc5754b178b9a) (w 0x26e2575c4cf09a6 0x133c26a84650266 0x2c6e1b1800c9633 0x109c211804507cd)))) (q (q (q (w 0x2c7e2058094963b 0x29d654580f114e9 0xea44dc83b71231 0x2a2e41183e907de) (w 0x2b541ec87311631 0x122c40c8821104a 0x136c25b879f095e 0x246423289b88e63)) (q (w 0x2c62590c3ef15d6 0xeac24e8b2101e2 0x1cc42918827163a 0x208436e86f30a2e) (w 0x1e7c25984af1032 0x13a440e84db096e 0x1dcc3a686fd162e 0x178c4c5870112ca))) (q (q (w 0x122c40c882109d2 0xed2398c4af0966 0x1bcc1f38b1d0002 0x1a4436e8ad50dd2) (w 0x628b84af0966 0x23741d589191631 0x2bac2328a8b0002 0x122c40c88210aee)) (q (w 0x209457784b70f3e 0x2b82000c4db103a 0x15f454843b5819e 0x2b0c4fd826d0ba2) (w 0x26e409c87c1102a 0xed424e83ab0776 0x135422284650232 0x1b9456a83d9099e))))))) (q (q (q (q (q (q (w 0x136c3ef88191042 0x146425784b30916 0x1d3432389150a2e 0x20943b986fd12ca) (w 0x67413281f8876b 0x10c10785cf0d3e 0x18442b486e90dbe 0x10942448583088a)) (q (w 0xfec52785bb0b7e 0x209c1da83f70806 0x122c3ef88210002 0x25943a685170966) (w 0x1dcc37e8a770e6e 0x273c4158a61139a 0x600e881d09b6 0x16ec2e084030b35))) (q (q (w 0x15dc1f3c55d076b 0x15f641588191042 0x15342cdc3ab0939 0x100c1fd857e8d3f) (w 0x17042c980848dbf 0x179c308854f0b76 0x1b8c4c58701162e 0x15f441385230dbe)) (q (w 0x1d3439b89cd0002 0x259453b8a611412 0x1f7c40c88210e62 0x12cc00e89cf0916) (w 0x64158517095e 0x20a2042c46315d9 0x136c4e780850002 0x1cd2000c01d103a)))) (q (q (q (w 0x4cc502457d8cda 0x1cc61db84968dd3 0x20b239ac3ef0dd1 0x20842bb8b0d1602) (w 0x12dc3cf87df1032 0x5c453089cd1056 0x43b989490a3e 0x292a545c829086a)) (q (w 0x13c457c4ad58bc6 0x125c1d583b711c2 0x13e4030815a95c3 0x205c3be813906ae) (w 0x9a40be817b102a 0x3cc53a88130f82 0xf6458c4aeb82e2 0xeec1db88e109e2))) (q (q (w 0x173a576c8230756 0x2bac40986d90c26 0x2bb424e80cf01e6 0x273c4118ae1088a) (w 0x12dc3cf801d103a 0x147c37e89650e9a 0x20b421a87731292 0x20a4545882715aa)) (q (w 0x20ac0008a7712fe 0x209c56a882d11fa 0x12dc3cf88291516 0x273453b897f1056) (w 0x252428f817114c2 0x23f621a80010ee6 0xeac47083d90dd1 0x118c24c849714ea))))) (q (q (q (q (w 0x1bf44a4851f11fa 0x273c00084350ee6 0xce2000c01d103a 0x175419b401d86ae) (w 0x4d419b46e98c7a 0x273e156860c91fb 0xce4545c2a10511 0xee424e4ae18676)) (q (w 0x2bb635b816895d7 0xce257cc25d0579 0x81e1038b018262 0x26e2586c6cd0705) (w 0x11ba591c0f101da 0x275a592c4d50176 0x184c3174b2781c6 0x2cae2c788269653))) (q (q (w 0xdf2596c23d0339 0x17b457882eb0482 0x17b6318862f0bde 0x2cbe1c68153022d) (w 0x10bc598c5970b75 0xe841db82169667 0x2cde0678afa966b 0x2ce626984450b9d)) (q (w 0xe3a59dc3d909a9 0x440f4b3d86aa 0x2cfe1fa84d48003 0x293c237800b0176) (w 0x2d0e13f82cc9683 0x2d1627b84f30751 0x2d1e34686a103f5 0x10d4483c9070a3d)))) (q (q (q (w 0x2c74377898a9693 0x12941d883fb1697 0x2d3623c8435151e 0x2cbe01c8311165d) (w 0x13a4399c7330ad5 0x147c0ec83cb09ce 0x27344a485bb0b7e 0xe2a5a7ca610ee6)) (q (w 0xb5457e4b5185fe 0x25aa5aac62f16a7 0x134c26a844507b2 0xb4414f828a92d7) (w 0xb5430e4b5785a6 0xb541c14b5986fe 0x2d7621a851e96b7 0x2d7e22880dd0929))) (q (q (w 0x109c0b28b4d0a3d 0x252c2bb83b112e2 0x10d43b9894914c2 0x173c135865c92e3) (w 0x12c431388131316 0x29d44dc851f01ee 0x12743cf844508ca 0xeb40398b21092e)) (q (w 0x25c25b0c3ab0766 0x2d8e40e88191042 0xfbc2128b610845 0x1f7c40c882107b2) (w 0x18a41948ac896c3 0xc441c84ac98232 0x5f43cf881716cb 0x2b2428f817102ee)))))) (q (q (q (q (q (w 0x2d8426a858b03e6 0x1704599858d0476 0x208c508855b0b76 0x1b044b2874d105a) (w 0x29844e6894b14ee 0x10d441487731292 0x2d8c40d800115de 0x14bc40e87c1103e)) (q (w 0x2c22564c5ab104a 0x2d7c21484a100e6 0x2c2621684310762 0x1e7c40b8b2f1689) (w 0x5ec0bb817d0efa 0x1dcc4a4851f02e2 0x207c0008823086a 0x20743e08ac909b6))) (q (q (w 0x2c9659284ce9593 0x205c1b583110719 0x5c40bb817d0f3e 0x151c5728618965f) (w 0x147c25883b50ab6 0x12743cf844514ea 0xeac1d68b21092e 0x20841ec83ef0846)) (q (w 0x2c8621a85771032 0x1cec1e588df14d5 0x2c7437986ef0dba 0x11e424e83ab11ba) (w 0x10d40b4851f019e 0x2c8426a8119165e 0x206441089711036 0x25943a686250aee)))) (q (q (q (w 0x19cc53089cd1296 0x440e87731292 0x237e18886208ddf 0x20a42d586ef1049) (w 0x13e456487c1103e 0xdfa377c81d1592 0x76439949718686 0x2b2609784d28e67)) (q (w 0xfac4dc8b2188ca 0xd0c1c04b199632 0x19dc3a08a1c965f 0x5f43cf88170622) (w 0x10d4000817102ee 0x151421a858f169e 0x430788191042 0x197250ec82d104e))) (q (q (w 0x271456180a700e6 0x17ac13285cc969f 0x2084352866d03f2 0x17a43154b618fbe) (w 0x15845b086e509ce 0x16042dd85bf041e 0x163c1f183dd14d6 0x20644108ab1086a)) (q (w 0x19dc3b087410a46 0x29dc39b89650e9a 0x20b450e8825104e 0x1f0440f8a1d9052) (w 0x2c242114ab18dde 0x2c261d8870b0dfa 0x135c08c8a430e55 0x172c2228b0907b2))))) (q (q (q (q (w 0x156c31086190bc2 0x206441083b10a9a 0x1532395c6730fbe 0x11141d585cb142a) (w 0x2b0c0678499093a 0x1cac40d896b0232 0x1d3450487730002 0x148c53b873712ca)) (q (w 0x16ec2c88b148e57 0x189440c88210ab6 0x206c2528479086a 0x168c518837e9487) (w 0x180c55f88171682 0xb5415583110626 0x209c52186210c32 0x12a43cf8001103a))) (q (q (w 0x1d04366881f1036 0x1c7455884350a3e 0x28c640f86ef0cee 0x1814521c36f157d) (w 0x16ec2c686390c7e 0x72a584c55b0ade 0x156401581df058e 0x2c641d441cb893a)) (q (w 0x18840e583bb076e 0x208c5188aef1612 0x2ac421a86770e82 0x207c40e86ef0a52) (w 0x16343b641cb8002 0xdac188863f0c42 0x5dc0be879f102e 0x1d0400081cb058f)))) (q (q (q (w 0x1f0455884350cee 0xb1c39541cb903e 0x1d0421a81cb104a 0x1f0440f88290cee) (w 0x2ac400086ef104e 0xdac31f41cb903a 0x181417c861a858f 0x72c27c8a1c8777)) (q (w 0x1f0440f881d0dde 0x1bbe1ec8b248397 0xcd419c80b90511 0x1db62d5852e8e57) (w 0x1cc03a866b0de9 0xec45af8427163a 0x199434e81f88deb 0x25943a685ca943b))) (q (q (w 0x1f0421a87689463 0x72c3b4c81f105a 0xab43054ab18002 0x2c2608c8ac295df) (w 0x2c662cf836f0c7d 0x2c4e31e81ed1625 0x18841dd8303157d 0x16342cf85bb0ab6)) (q (w 0xa4c4f285cc8777 0x60411e837f033a 0xc4c187879f102e 0x1b8c2ad862105aa) (w 0x29ac2df85bb1026 0x2064410858d0776 0xca21ddc1d10fbe 0xf8425f869d03f6))))))))) (q (q (q (q (q (q (q (q (w 0xeb446d88e10e76 0x18842ad83b50b76 0xdfc1c082d5047a 0x137426f88191042) (w 0xdc08a43b5886a 0x205c3b783b48e77 0x18fc40a833d06d6 0x2afc21a83bb14f2)) (q (w 0x2c6458985e10c0a 0x15dc26d84df09ba 0x2ac40008625103e 0x1bf433b87410d9a) (w 0x25943a6866f0ee6 0x20a40e58a770d82 0x27ea1dac5ab104a 0x2841ed86e5086a))) (q (q (w 0x130c24a84a50942 0x208422683b1098a 0x1c2c37e87df1032 0x20a40e587730e2a) (w 0x205c1898ad68777 0x181456d8abf11b7 0x16ec2ad86190c42 0x278a4f2c58d0b3e)) (q (w 0x278e21a80010ae6 0x278c3108adb11b5 0x1c7421a851f157e 0x236e00086050cee) (w 0x278e2ba83cf042d 0xe3c1ec821b0b15 0x1dbc1d5881711c2 0x180c46d836f042e)))) (q (q (q (w 0x27940b887730dfa 0x14bc21a871d0a3e 0xed41dd881b0976 0x20940e586770e82) (w 0x440f8ab10b56 0x285c1d089e28a5f 0x206c297861903da 0x16ac41283b50776)) (q (w 0x12ec0008823103e 0x69c30543b58396 0x178452543bb8aea 0xdb4521452f8c32) (w 0x208e26d863f0edf 0x288c22683c30dd9 0x23842dd858d1046 0x20642a2856f086a))) (q (q (w 0x207c1ef80010fbe 0x19dc3a0855b1562 0x209c3b987150dfa 0x1bb641481cb076a) (w 0x28fc0fb84530cd5 0x137453c86e5102a 0x1f7c40c882109be 0x236e2bf858d0b0a)) (q (w 0x206c46d8b111445 0xeac1d883b3075a 0x1bb441285230a9a 0x1c54504874d0e6e) (w 0x20a43b9896514ee 0x72c1da882707be 0x1bb62ad8ab1103e 0x16fc2dd83c50e65))))) (q (q (q (q (w 0x20842c6843511c2 0xf162a2860f1032 0xeac41181df0ab1 0x137c31083c511c2) (w 0x2c1c40b43c589ba 0x204c18282ff0f3e 0xb542e6831d04d2 0x205430c86210bc2)) (q (w 0x15fc2c2858d14f2 0x1cdc1e288250a46 0x1b343a086fd0e9a 0x19dc3b9896514ee) (w 0x209c1ef85291052 0x2ac440f81cb076a 0x206a1e2c6ed0002 0x1bf438a844d0e7a))) (q (q (w 0xf7c41487731446 0x207c0e583b5104e 0xf3c24b41cb878a 0x274c31743b58a0a) (w 0x9fc1008334878b 0xcf41a188150403 0x2afc3cf8181078a 0xbfc1818305102e)) (q (w 0x118c1da452985aa 0x156623485de876b 0x1cf2376c2290c79 0x18ea399c99f0e22) (w 0x1024267473d8b1a 0x163c32f48158826 0x2a8421a85550bae 0x20b4413855b079e)))) (q (q (q (w 0xcda32fc49709b6 0x10d4579482384fe 0x1da63b4800091b7 0x118c04283b50cbd) (w 0x6dc5a7898a876b 0xafc21687c10962 0x204c28f879f057a 0x29d459183c1104a)) (q (w 0x1cd428285ab0a52 0x20b43ef88191042 0x126406789650cde 0x18642fe85e108c6) (w 0x20741da862105aa 0x207c33b871d0ed2 0x18ac59580010396 0x41da86190bc2))) (q (q (w 0x1da440e882d103e 0xed633b87610396 0x1b743798ae91639 0x2ccc2508505894a) (w 0x20644108577086a 0x1d043b4882d103e 0x206c3b986fd0cee 0x209a294c55b076a)) (q (w 0x207c2ad852911b6 0x14a633b8741105a 0x178431585971695 0x10d425084a50c32) (w 0x207c00088191042 0x19dc3b08769105a 0x2ba42bb87730dfa 0xed61da881b0a52)))))) (q (q (q (q (q (w 0x1d84416852f0001 0xed441385290cee 0x16ac5a68824876b 0x206441088db104e) (w 0x19dc3a0882d103e 0x21440d87730dfa 0x1da440e83b509b6 0x1412294c55b0396)) (q (w 0x141640c88210aee 0x205c10a83490cd9 0x18842f083110c5a 0x1b940ec879f0c32) (w 0x163c1e585bf0952 0x10d4282882711b6 0x1d043ef88191042 0x1dcc37e86770ec2))) (q (q (w 0x207c41684e909ce 0xed426d80851036 0x72c3b4881d0002 0x19404940858a52) (w 0x16ec3b7873c876b 0xd8431d45058e82 0x19dc28245298bf2 0x156c0f6881f086a)) (q (w 0x2140e585f90c32 0xd4c1c540018002 0x72e0e9890a810b 0x285a282c68b0d4d) (w 0x17da297c3a10c06 0xa562e585d1052a 0x5522cbc59f0c75 0xea232fc18500ca)))) (q (q (q (w 0xb5430f46a795ea 0x2d1426a46f38bc2 0x31606280be8e7b 0x19b23b4c5e30c5d) (w 0x153a3b7c23d0482 0x5b22b2c565036a 0xa4449247df81ca 0x20960c4838c9043)) (q (w 0x20b637187510be5 0x12624e9c29b08f6 0x175a4f1c46701ea 0x28fe22e89e58bf6) (w 0x274e31889d30c55 0x290e234813709b1 0x292e33280a70cb9 0xa1253ac0e511e5))) (q (q (w 0xa0c19d4a798542 0x2afe1e4854c9563 0x2b2256bc1f70b09 0xe8c2d44ac988d2) (w 0x2ba6491833695b7 0x1872579c36302a9 0x181431e4af58c0a 0x2c4606a8a50960f)) (q (w 0x2589c6750651 0xc3c3104001953a 0x2c66112863a953b 0xce2591c9810c2d) (w 0xbb44204b2b8406 0x2a265448b2e969b 0x2d3e08d811f0cd5 0x2d86174834906fd))))) (q (q (q (q (w 0xd241bf82990c5d 0x474090866896c7 0xcfc173837e96cf 0xce4150833a96d3) (w 0x3c00687e496d7 0x4d419c4b6d9076 0x2db60048b6c96df 0x133a5b8c0ab1249)) (q (w 0xcd25b9c4d50176 0x20ec5b64b7584f6 0x954186839096db 0xd8c183838c96ef) (w 0x2ae61298ab896f3 0xcda5bdc2511025 0xd8c1c64b7d8506 0x2e0632d877296ff))) (q (q (w 0x2e0e1b3836316d9 0x2b60ad80ad02bd 0x2e163f289230ab1 0x2e1e13d85fd0bb1) (w 0xcd2290c52114b1 0x2db25c4c3390172 0x153a5c5c307061a 0xeec50b4b8d9412)) (q (w 0xa9414443bb9422 0x1cb639685cc9423 0x13d25c7ca59115d 0x66227ac64505ba) (w 0xa941424645816a 0x18b25c8c5df0bae 0x119424c4b938b2a 0x2e5e23185de972b)))) (q (q (q (w 0x118c2eb82a50bbd 0x2e6414285de9733 0x80c5704b9b88c6 0x2e7e21f8784973b) (w 0xb3a5d0c3b70751 0x7340d381df0516 0x272445f41cd96ae 0x2e964ed85ce9747)) (q (w 0x27625d3c2690575 0x12725d4c3990a6a 0x18dc5774bab879e 0x2eb62f1861695df) (w 0xc925d7c5f90bad 0x282a5d8c25f068a 0x163c3164a0b8366 0x2ed62fc8a349767))) (q (q (w 0x250c2cf835f0c75 0x1864499829f0a7e 0x175c05e861d03da 0x22cfc5f90bb2) (w 0xec421349b19362 0x2ee621c85c0976f 0x218c3e3817b0f05 0x2ef62d689b09777)) (q (w 0x1f543e783b10ded 0x39452846f78f96 0x2f0632585ba977f 0x29ba5e1c4350849) (w 0x27dc3234a6f8cae 0x19a435149f78686 0x94443646a383f2 0x243784bc58f26))))))) (q (q (q (q (q (q (w 0x225e3c8bb001a 0x250a5e4c24d0492 0x82a5e5c24d0492 0x1f4c0074bcd843a) (w 0x3400487e8979f 0x243654bd190a2 0x2f3e5e787d3001a 0x2f4e11c85af039d)) (q (w 0x65a5e8c00f17a1 0x11c25eac3390406 0x1fb25ebc4cb08fe 0x219c004800d001e) (w 0x71407782d297b3 0x1764543892a97b7 0x205e2d7881697bb 0x2f7e43483b110bd))) (q (q (w 0x1caa5f0c2a70669 0x11fc2364be386be 0x27e64fc860897cb 0x18ec5f3c4130b51) (w 0x2fae49a8be98c7a 0x121431f82210b51 0x18e25f6cbeb0746 0xa7c5f046ed8dda)) (q (w 0x7940ef823897c3 0x27e64fc860697df 0x1eaa5f8c5310bb1 0x108a5f9c89f096e) (w 0x119c24c4bf587be 0x2fe61d5842897ef 0xb4a5fdc2370671 0xa2419b4bfd838a)))) (q (q (q (w 0xe8c238849897ff 0x300e0ff83389803 0x23325ffc9d517fd 0x17e431d4c058bc6) (w 0x3026291883c980f 0x2932605c3510719 0x2f9a606c3e107b6 0x2f9e31e863b040a)) (q (w 0x2b02607c2ab17c2 0xc3c1c84ac18bc2 0x304e2c787d69823 0x303e1a88c0f0719) (w 0x305624c8a9301f1 0x305e03c80770d95 0x93c0df80790471 0x182c1d0872e9833))) (q (q (w 0xffc523472f8c3a 0x16ec10a81d7052e 0x192c2de862d0c56 0x306e09984d4948f) (w 0xe7c2214c1d87de 0x15742de44418882 0x307e01c81108887 0xe2a610c36116dd)) (q (w 0xf7c4a64c2386ae 0xc3c611494d8a1a 0x309e1ef87cc984b 0xefa614c3df098d) (w 0x30ae2388217000e 0x254e325858f12a5 0x18fa616c4e10f99 0x1d4c2fa4c2f89b6))))) (q (q (q (q (w 0x30ce31087da9863 0x30d61e881890135 0x2576519895d10c5 0x2aea519c2ff0599) (w 0x30de0c0865b05ba 0x243e291890f14c1 0x30e642084ad0f41 0x188261dc1b90a9d)) (q (w 0x12b43d64c3d85fe 0x22b2620c4a7187f 0x310662087b90952 0x310e44184b70f51) (w 0xe42622c4b70f31 0xa2a623c24d05f6 0xa942ea8c49817a 0x3104621888e9897))) (q (q (w 0x31361ef88d09887 0xb3a627c2a50599 0x16bc3ea4c519896 0x3156119838a98a7) (w 0x315e24b83cf1541 0x316645484a90f69 0xe2a62ac2ad18a9 0xa2a62dc24906d2)) (q (w 0x317616882cd016a 0x317e0f9806b0471 0x31861b38363179d 0x2f3a034c41700d1) (w 0x188220bc30f0612 0x310a631c497079e 0xd541c64c658c42 0x60c3e74c678622)))) (q (q (q (w 0x16fa0c1c91d0ef2 0x2db248ec4db13ea 0x45a5b6c25304aa 0x8943aa4c698192) (w 0x2bbe2428aee8eab 0x78a5ebc0bb17ad 0xbf45c541e38a7e 0x2eee0c18bba9717)) (q (w 0x2dda5bcc18716f1 0x61c6334c6b8316 0x2cbe3278b2e98cf 0x281a384c50f0e11) (w 0x3c4a14a078c96 0x1da632487689287 0x2ff2500c64b1401 0x14344004bfd81ee))) (q (q (w 0x2aa628a8aa89003 0x2d7a48dc50f1235 0x19245b04b5f8a26 0x1f7e28987de96c3) (w 0x2ea25c0c5091701 0x195c5ae4ba98326 0x1d6e4e0875a98db 0x14ba3f0c3970fc1)) (q (w 0x14ec416452f874e 0x236e32b88da905b 0x303a351c18f0d45 0x9424c4c0f8356) (w 0x31c62d68a4e98df 0x2c2a4d5c5151355 0x193c1e24b0b8ca2 0x2bc629c8af0878b)))))) (q (q (q (q (q (w 0x2ad25b1c64f16c5 0x14543df4ab58a26 0x2036324880c8f7f 0x1fa37ac5150de9) (w 0x3fa03ec07d000a 0x29aa03fc0fd000e 0x192c59940fd8cae 0x29ae2838bc281ff)) (q (w 0x2b52283c50718d9 0x2c5ce4ad58ca2 0x288e2868a229667 0x27da57fc64f15fd) (w 0x19441f349f78c9e 0x2e760c5807e87cf 0x2f425e1c9d10109 0x18342ec4bd190a2))) (q (q (w 0x7145ab4c6d950e 0x2f365e6823898e7 0x153a63ac5ad1025 0x7c0dc4c778a46) (w 0xbd41b2838a98f3 0x31f621b879698f7 0x232a63fc2f50715 0xefc24e4c818762)) (q (w 0x321601282d09907 0x1c7e38f897f1401 0xbbe34586bd05dd 0x321e465855d11ad) (w 0x1e222b5c57d0ad5 0xa94167457d8872 0x31841c6461b8c36 0x314e2ae8c529913)))) (q (q (q (w 0x322e463855d11a5 0x3236462855d119d 0x2f24006800f0dd5 0x1c12647c24d0492) (w 0x22fc004800d001e 0x92417a82ff1923 0x8cc1684c9383ca 0x325e1ef8584992b)) (q (w 0xcda64cc0b3066d 0xd440d589c70412 0x326e07982ce8413 0x172a64ec27f17b9) (w 0x178c4614c9f889a 0x2f1a650c8bf1176 0x3c38289610bc6 0x328e6508009001a))) (q (q (w 0xb0e11c82c30669 0x24006800f0335 0x9cc4a14ca58a7a 0x32a60078194994f) (w 0x182a655c2490109 0x8bc1c54cad8902 0x2872657c351138e 0x1a3c3644cb18422)) (q (w 0xc3c126838a8d93 0x32d62d7852c9967 0x91a65bc55d0c2d 0x118c2eb45058a0a) (w 0x32ee2318a929973 0x19aa38fc71f0a0d 0x4d426a4cbd81a6 0xce41ae8ca6997f))))) (q (q (q (q (w 0x1db42c54cc18676 0x94c12a8ca68b17 0x330e13f83348edb 0x33161aa812d0665) (w 0x9fc5a1802b059d 0x70465382ce998f 0x1dbc3724cc98056 0x333603c86ca9997)) (q (w 0x18f24fcc9f90c75 0x11b25ebc71b17ae 0x2b6c3044ccf8996 0xaac304cbe913f2) (w 0x33462d68be895b7 0x182a642c0271909 0x153a669c27f04e6 0x3cc3cc472d8e5a))) (q (q (w 0x335e2ae854e99ab 0x3366304822513f1 0xb3a66dc3d909b1 0xcb41c54cdd81ea) (w 0x1924540876899bf 0x1314560862e9503 0x335e4de8cd69583 0x2bc2670c5ef0339)) (q (w 0x9a415e4ce38956 0xbe41818ca499cb 0x33a61ad833699cf 0x33ae3b986fd0851) (w 0x1ec4006800f0f39 0x1c3a676c7b10012 0x22dc007800d0012 0x33c60fe8b8899df)))) (q (q (q (w 0x33ce0078009032d 0x226213ac2750599 0xf7c4494cf58a46 0x33e61ab833499ef) (w 0x33ee07280d50f51 0x258a67ec653120d 0x33fe006800f0012 0x33ec3d080d71065)) (q (w 0x5cc0bb878899f7 0x33fe4528cfe9a03 0x3400780090dd5 0xd941c64d039166) (w 0x2f1e0078bc69a0b 0x341e2c683d90b05 0x2362684c3cf11b1 0x155462b4d0b879a))) (q (q (w 0x34241d48a3911b2 0x343623184d3141e 0x2982557c515155d 0x39415f4d0f8c96) (w 0x344e13d839c9a23 0xdfa68ac3ab0061 0x7ea68bc2dd02ea 0x34661928327008e)) (q (w 0x14ec0ea82990339 0x15be2b78a9c9a37 0x1418582f901f1 0x14fc30c4a9d8016) (w 0xf7c4624d1d8a86 0x347e21384250762 0x2aea1bec65906f9 0x9441c74abb85be)))))))) (q (q (q (q (q (q (q (w 0x348e13f85da9a43 0xe3a692c0b50931 0x6ac5064d2784a6 0x192c21c8744941b) (w 0x20cc67d8a6c9a53 0x8ac112809894db 0x240e48186169a57 0x2ada696c4e70dc5)) (q (w 0x94440d4ab78692 0x2cc621d8b309a5f 0x34c625784b30dc5 0x17d4699c76f0ea5) (w 0xdfc30b84af0536 0x16ec2c88d309a6b 0x20b2698ca61139a 0xdfc27484e70532))) (q (q (w 0x34de2c78a010c5a 0x34e627484e70dc9 0x2a0c21d847b1059 0xd243b78d39120e) (w 0x1d043b080fd1a6e 0x34de2c786770d9a 0x34ee14c8d330be5 0x25fc28f862d09ce)) (q (w 0x16ec3a487431292 0x1d262748d2c8e87 0xcda696c5c318b9 0xb643364d3d84f2) (w 0x4b44a24d3f85c6 0x350e09683369a83 0x18a62df86290a3d 0x15742c38c790a9d)))) (q (q (q (w 0x199434b81ba98f3 0x351e39c85809a8b 0x2bc26a4c4e10a3d 0x19726a5c4af0966) (w 0x16b44454d4d823e 0x163c6a38d0e9a9f 0x2c4e58986469aa3 0x2b7253fc96914fd)) (q (w 0x1fc256ec50902fa 0x1a8468c4d5380ca 0x19d457f820f0d1a 0x220c32389f702fa) (w 0x193c3f788851226 0x178453f468d8686 0xd0c327852d0bb2 0x353c2d7857710be))) (q (q (w 0x17a4381845494ff 0x48c2e685d10d1e 0x1c8c4ed81f50236 0xd0c3278a7713ee) (w 0x1b340b0837e8d1f 0x346633b87230db2 0x217c1a1864f12d2 0x20cc44682690f96)) (q (w 0xb0400b89c49aab 0x7d408d8ba901c2 0x1a3c0be86bb03ee 0x220c32389f70e46) (w 0x193c3f788851226 0xb5c347c2690686 0x29fc4468d5505b6 0x212442f88331a9e))))) (q (q (q (q (w 0x5f44414a7f8f96 0x259c09187229aaf 0x2ee26acc7cb1102 0x17845d94d5b848a) (w 0x177c543846c9abb 0x25fc4d18ac0950f 0x357e1b387f09583 0x16b45f88d5d1115)) (q (w 0x358618687f09abb 0x2de41c7839106ce 0x25fc6ae4d63830e 0x27126aec64b14ee) (w 0x1fc40388b7919f6 0x93412882490f0a 0x35764b48d5c9acb 0x15846b3c7490339))) (q (q (w 0x35a62c788db01fa 0x163c4e68a831106 0x222c2f0864b1a1e 0x16bc44485ad17e2) (w 0xd1c3f7888510e6 0x35744b48849068a 0x93412487f09abb 0x7ea6b1cd6316f2)) (q (w 0xf2c2cc86e50d4a 0x16fc192847909d2 0x19d44838a070b82 0x191c21f811f139a) (w 0x244c44187231a1e 0x1e14325888510e6 0x1f2c134823b04a2 0x35ae424888d1066)))) (q (q (q (w 0x1ac6b6c1b30471 0x33ec4988d6f8582 0xc946b181f30f52 0x191c48a86bb0cea) (w 0x9a448988830c9a 0x1f2c6b58833111a 0x25243144d6b9092 0x343c3b9843f139a)) (q (w 0x1e1432589131106 0x1b62314c23b04a2 0xb5448988830c9a 0x358c67d86290716) (w 0x9a43e58d6b067a 0x18a64248833111a 0x18a26afc3631abd 0x1ea2314ca7f1aba))) (q (q (w 0x220c6aec1771ac6 0x18a653f87cb0c52 0x187253fc9cd1a1d 0x35226b5c5fd0612) (w 0x19726a4c64b087e 0x1d432e4d7181c2 0x22226b9c11b023e 0xb5c34685af1a6e)) (q (w 0x2bfc56e82df05b6 0x20cc3f7888510e6 0x170c42f83430c9e 0x2124314825d0a12) (w 0x217c6ab88830f96 0x1a3c3464d378f96 0x22346aa82db05ae 0x97441987cb1a6e)))))) (q (q (q (q (q (w 0x1a36424885f0c52 0x8e2347c251161d 0xb040f981b31aca 0x1b0435d806b064a) (w 0x20cc53b8647138a 0x358c67d8d5d0a12 0x97434687cb0c9a 0x1b62587c8490c52)) (q (w 0x9440c4839105aa 0x46c4ec4d379066 0x2b0c170804100da 0x2bb2170c6d9138a) (w 0x1934284812309c2 0xd1c1a282e09aab 0x20cc69b8785161e 0x33ec3d4864d0a12))) (q (q (w 0x18a412e8d5d1ac6 0x21cc44287ef1092 0xb8644187cb0d1a 0x18a61b6836f0fe1) (w 0x16fc28f858d185d 0x1b4c36a89cd1292 0x2c3e2d788888d1b 0x1b443ac86170aba)) (q (w 0x1784447897906fe 0xb84448863914c6 0x2fc2368c85f0cb2 0x224419e86d10c6a) (w 0x18dc5f8463585c2 0x18d617088910c6a 0x22244b4855d1205 0x17e444789790b5e)))) (q (q (q (w 0xb84448863d0bc2 0x332a31bc85f0cb2 0x12bc19f86d18876 0x25e455d8add19fa) (w 0x22144398c07111e 0x217c32c88330fde 0x30bc3198bf0985f 0x13044b383c11106)) (q (w 0x18d431b84db09f2 0xb844488849110e 0x10d467e46338f96 0x18de2fc8c428c6b) (w 0x259e561831f0db1 0x33ec4b38a531a2d 0x259e41987a905ba 0x1992529c4770bed))) (q (q (w 0x38416046978d2e 0x1994444865d036e 0x47c192820f0b5e 0x1b0435d82d70236) (w 0x191c4788d190e46 0x1fbc442887314ee 0x19640e8888d04d2 0x30bc314863c985f)) (q (w 0x276c08c8b38985f 0x9a46ac8a770e46 0x19642f08833111a 0x217c4b487cb185e) (w 0x212441982e11122 0x2c3e2918b0e9673 0x29dc4ed85cd1a9e 0x2234134863d0bc2))))) (q (q (q (q (w 0x224432c833d1066 0x2ce4424885f05c2 0x18f2617c63312d2 0x346269bc2a1054a) (w 0x217c419884912f2 0x7b43144d1984ba 0x2ce468c85f90c7a 0x30bc3e5889112d2)) (q (w 0x2ce642f865905c2 0x574321818500d1 0x2bc0d582a502b2 0xa34143800b0172) (w 0x6141158068850f 0x2e4057815902ba 0x174c6258b910016 0xcf4143863d0c7e))) (q (q (w 0xb844488c2f1672 0x9a4319888c80d3 0xa1e419884904ba 0x20cc67d84f512cd) (w 0x13d63e586590f52 0xcf444886370c79 0xa1c034885f09ea 0x29b22e9c84905c2)) (q (w 0x173c222896915ee 0x23cc440863d0bc2 0x1ae435a867313b6 0xcf42e9888d19ca) (w 0x1ea467d82dd09ea 0x2244419884900d2 0xa1c3e5885f05c2 0x11cc1fc86da80d3)))) (q (q (q (w 0x36c070804509eb 0x246c38484c50a3e 0x19cc38a894911e6 0x48c32d83270d86) (w 0x130444083c11106 0x2214439896909f2 0x136c3e587ef110e 0x13d22e9c85f1066)) (q (w 0x147c06d80e10086 0x5ac1958709098a 0x1afc388894902d2 0x48c36686d50cfe) (w 0xcac4aa870889eb 0x38432e8043008a 0x48c0b4816b01b6 0x131422584b88c67))) (q (q (w 0x223431986811346 0x19940ce86e70d2a 0xb544bc82df05b6 0x20cc3f7888510e6) (w 0x217c09183c10206 0x18cc12086648c6f 0x18ce3f7888510e6 0x147c23983f91995)) (q (w 0x268c38e8709098a 0xe0c31986810cfe 0x48c32d84f50c6e 0x130444083c11106) (w 0x174c1a0833f09f2 0x1fbc443888510e6 0x136c3e5885f1066 0x11cc0e545d39226))))))) (q (q (q (q (q (q (w 0xfe426282b90682 0x19bc68b8b690706 0x1a0c27a8aed1346 0x23cc3ba865b0d02) (w 0x22041e088830246 0x221443984f90982 0xb7426d87ef110e 0x244c2e987a919f6)) (q (w 0x20cc424828700d2 0x1f2c42f82e11122 0x1a642f87cb1aae 0x18f20e5c43f0b7d) (w 0x358c62142878bf2 0x33ec52e88808573 0x24546b184f90f52 0x1a227ac51f0e4a))) (q (q (w 0xdac44842b98572 0x32da2e9c06905c2 0x18de2f086338ca2 0x9243f88365160d) (w 0x9a436c46b9849a 0xb54188888d19f6 0x1f2c2e9838b050e 0x244c42486b91066)) (q (w 0x224415c88830cae 0x13d235cc06905c2 0x136c1288785087e 0x220c6ae86571226) (w 0x10fc57644f58f96 0x62444087850246 0x244c3e584db09f2 0xe2c1888cfb0cae)))) (q (q (q (w 0x357427a85d3071e 0x1a415c88491106 0xb8444886b90f96 0xae62b9862280d3) (w 0x2d62170ca290b81 0x353227ac6470dae 0x188e33285d38236 0x153a35cc0db1ae1)) (q (w 0xc241c646e78a4e 0x1a6034881a8eeb 0x25562e68a530ba1 0xe841d18a390d4d) (w 0x259e05e82848d4f 0x30c24b4ccfb0f95 0x2b02514c66d08f6 0x236a529c4e10246))) (q (q (w 0x19dc445855d0e82 0x244c2d785ad1112 0x206c44788830cb6 0x196c56e4a6d9122) (w 0x48c4b68a529583 0x18b450a8a6e92db 0x1b3c369897f139a 0xb5454f87428da7)) (q (w 0x163c369837f165e 0x22142d6888b086a 0xd0c32d89130fde 0x29b430788491122) (w 0x1b4e441817d0b86 0x1d0e348870d0971 0x1b4e40d86d30f95 0xca419280a71041))))) (q (q (q (q (w 0x196c37d84f4942b 0xd0c32d86770ec2 0x35a42f5862c89eb 0x2bfc3a08761047a) (w 0x222c2c7867709ea 0x21cc2d785ad1112 0x196c48987ef110a 0x206c44683431106)) (q (w 0x1b4c53688911092 0x5f43e544f590be 0x220c42f84f50da7 0x23cc48b832689eb) (w 0xe04366867f0d7e 0x148c2e846fb8246 0x29b619e88f094a7 0x1b343ab8d350705))) (q (q (w 0x3ac4a24add8cb6 0xcfc34b8c7895ef 0xdfc2918241047a 0x1b3456e8a090706) (w 0x22242ae867712ca 0x1a415887ef110a 0x1a5e424888f0cb6 0x31740d98a9f0a9d)) (q (w 0x22244b28a0900d2 0x2b7613b839c953f 0x17d630b847b0be9 0x1a9c14384f91251) (w 0x1cdc2c246a78bf2 0x206a494c52314ee 0x34c45964b078b5a 0x157447882eb05d2)))) (q (q (q (w 0x16bc4448697086a 0x1fbc44288731036 0x2482596c88f0cb6 0x1a5c21a867706ea) (w 0x223c32d881b0b5e 0x2c1c4458625165a 0x29b234bc9131106 0x18141704a6d8cb6)) (q (w 0x19dc5878741153e 0xe0c16a8695111a 0x10d432d8a6d0d1a 0x1a3634a8c5c85c3) (w 0x18a41b68303037a 0x181454f462980d2 0x18a434b4a6d961e 0x2232314c4f510be))) (q (q (w 0xa1c31e82d514da 0x241c36684db06fe 0x1a9a536c65b0cee 0x3f437246a7910e) (w 0x1b7c31f876f0b1a 0x1cdc26d8479067e 0x29dc4838a6d0e82 0x21cc4468677161e)) (q (w 0x212432d87ef110a 0xb8431486a71112 0x222c29885af086a 0x1a5c4898883160e) (w 0x1b4c40d885f09ea 0xb32170c85f1106 0x2dc227ac2a1054e 0xa042ac46298522)))))) (q (q (q (q (q (w 0x4fe09f84d28ab3 0x19542ae88090885 0x1a9e0de8c5c8d2f 0x1f2a369c4db1675) (w 0x349c3f848099aae 0xb8417a82fb1abe 0x9546af484980d2 0xb84424838d0722)) (q (w 0x295652a82709093 0x29b646b84e1113d 0x4aa54fc2031601 0x2952095c6630cf6) (w 0x18aa52ac191014e 0x25cc3b24b018802 0x1b241a6497381ca 0x18ba364c293069b))) (q (q (w 0xb5c3324b2d89c2 0x1cc03a812a9673 0xf561ea803a9677 0x1e82568c4e115a1) (w 0x1e925a6c9e1169a 0x1e624f0c9e11406 0x3662458cfb01b2 0x33ca501c0fb05a1)) (q (w 0x123c2624b59801a 0x10ac20c4b718e2a 0x1dcc5b88ac2985f 0x30c64e088ba96e3) (w 0x2c125e3c8bb178d 0xb322c4c05d0b12 0x13843c34b05832a 0x30b43ee4c798f2e)))) (q (q (q (w 0x33ce21b8746985b 0x126a68bc8951629 0x288c43d4bf997f2 0x2dc268cc39710ea) (w 0x48c5614d318246 0x31f663e89069a6b 0x353644080e51069 0x241c4d183f9098d)) (q (w 0x35026abc4df14ee 0x10ac04a4d418262 0x3576032815a9ab3 0x33a26afc0370125) (w 0x34e26b2c00d194e 0xa944a14d69956e 0x35d6091882e9ae3 0x55a6aec36f1ab9))) (q (q (w 0x43a6bbc4f30196 0x6645824d798192 0x35ee5a78d38960b 0x3a239dc3010e75) (w 0x9dc64d40e98cf2 0xe54557467985ee 0xf244164aaf8726 0x350e13e8d429afb)) (q (w 0x2526bfc2990c59 0x334c30e4d8180c2 0x360e134872299a7 0x2a4331867b024d) (w 0xc2c2fe861c824f 0x36161d885528cf7 0x18826c3c27b066d 0xd645e749fd93fa))))) (q (q (q (q (w 0xd643f84d8986ba 0x9a422685d09b17 0x2344270889a9b1b 0xdc411381569b1f) (w 0x36461128092844f 0x135a179c98305e5 0x112436d44d789b6 0x4841f284c89307)) (q (w 0x364e09887ec87cb 0x18226cac21b16b1 0x1d7c6114d9786ae 0x231465b88ce9b33) (w 0x214c65b88589b37 0xda41b28ca49b3b 0x36861b28be89b3f 0x62c1c74da38356))) (q (q (w 0x69c0d582569b4b 0x369e21b8cfc84af 0x1e92693c3531a4d 0x1e626d4c17d02ee) (w 0x1fd26d5c17d0302 0x1fd6007800d0012 0x5dc3bb825319d9 0x48c42c4dad82f6)) (q (w 0x225c3fa4daf913e 0x36c625b88588feb 0x10dc3ca84b70eed 0xbe457a4db38a3e) (w 0x36de5ac8cf89b6b 0x235a6dcc98f194e 0x1e8a6ddc7bb096e 0x13846dd4db19b62)))) (q (q (q (w 0x12a44484db39b66 0x6246084dbd8f76 0x2d9c6704dbf84aa 0x34c3f3884710b2) (w 0x14ec0b6816b1236 0x5ec0bf8798908f 0x1de40bb877682ff 0x12a43d9417f82fe)) (q (w 0x370627a8c5c99c3 0xe226e1cba31285 0x2f1a6e2c18904a6 0xd8c3fa4dc786c6) (w 0xdac4124dc986ce 0x372e4a1899c904b 0x293a6e6c025144d 0x24ae49583a3090a))) (q (q (w 0x2fca424c1891091 0xd9c6e24db39b66 0x216c09188a09b8b 0x37460c48ab89b9f) (w 0x2c6a01ec03d0939 0x12c43724b1b86ce 0x82221dc43b087a 0x30042d2420984e6)) (q (w 0x340048ca89803 0x2c6658c8be89953 0xa2a2cbc3690b2d 0x1ac4e24dd3854a) (w 0x27243978c5c9bab 0x1e442c784429baf 0x30126edc7971bb3 0x178c5d94c058b1e)))))))))) (q (q (q (w 0x2ece46588c7118a 0x25aa6eec43f140d 0x163c5414ddf8a46 0xd540c383889bc3) (w 0x37964848a069bc7 0x222a0e5c1cb0f29 0x103c6954c5998b2 0x34322d2c5a70b4a)) (q (w 0x63468d453f8a7e 0x36615880d89a1b 0x323a424c84905c1 0x14445db4c8f9166) (w 0x2ede2868bf48a23 0xf925fac6591ab5 0xbe430d43e58a1e 0x186e05a8c988a1f))) (q (q (w 0x110a598c64b1661 0x140c6a444438ca2 0x346e6d68da89933 0x15aa61ac3cd1869) (w 0x63c50e456b8a6e 0x32c60c78cb0943b 0x345a289c513177d 0x14245764bbf90ea)) (w 0x142e2858d1e8a13 0x133c19104cd 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425502),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(14,1139516821147566234),(30,968375634912002185),(39,6494024117452704669832),(42,1053962723422060682),(47,7453250302387439124619),(49,7121222423158688219275),(52,117660227911766),(62,11678122127),(63,117659959230615),(66,869297544769175725),(86,990895282853142668),(98,64383048328715367900954771),(108,83568722632727),(116,118477903405421912725274630),(126,1657384043413250121),(127,202318528970829),(146,1139544311555875029),(147,205517995937372218446762295302),(149,222849156487367540645478612998),(159,990912328639160481),(177,118210789040281),(191,83572548182049),(193,9664208929),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,99515601338502),(216,194621209362531),(220,1324087979945549830),(221,1324114368224616454),(229,911198827628094809293187719216),(230,599232499111764944048062873734),(231,1035927981128999046),(241,128108541313191),(246,16712106153),(252,1342104577746755594),(253,1342130966025822218),(256,8966176069101918019757),(259,129205234262155),(260,8633945524040772264110),(261,1053944578930204810),(267,1089990971021230278),(275,5111711971772919562686223011233940),(299,99517682008208),(300,105564995960976),(301,15772155968),(307,2028404386284037923462673126735878),(311,11289920813158069854226),(312,11289920815357093109778),(314,828762948898177171),(322,837769598330101906),(323,1139547611231649980),(324,1089971177462849682),(325,1089973376486105234),(326,1089973376620322962),(330,921139219441970303187357958226),(334,126034796609696959604080660),(348,1121530461124231337),(353,465521978879489530049099808910),(355,139104060408001),(368,117660630597718),(375,2028399433919380983149711151349784),(377,2434136759790973803798492227059736),(394,7084382990303103352984),(395,74960522106096258303393944),(422,307039355139028688265558687778),(446,1441187618913452080),(450,8412584596255769239727),(462,1139544311555596466),(474,6494033124651959435400),(477,76171514204267914326606024),(482,37783211921949166198521888),(489,1049464071731683532),(490,1049431081818857606),(498,12765628834200420605963),(499,500916249595990120877827675837286534676546),(523,1121502422503882782),(541,15052993577441481474073),(544,1712272),(545,1657391190574424112),(554,12470404365078758055954),(555,12470512451469814947858),(556,12470512453668838203410),(580,827042477460491792596444201032),(591,118211594076231),(608,139103523545288),(619,986403780672307293),(632,1139536064883155144),(634,103916131229862),(640,12323542053800389460038),(642,247607352588871973286095110160),(643,193520556802080),(644,316941969902744220258676195350),(645,100953940049925980071526414),(647,1121523862846480534),(648,1504258906229702670),(649,26296202859679909463449614),(656,109416789780675346681192522),(658,194620672491619),(659,194621209395299),(660,1139547611231781051),(662,15705358563),(663,139104932905173),(664,1859759),(671,1094502817254269082),(684,1094498968963309715),(690,13208413748962376736809),(693,297137347494716228791800496162),(695,136904701386921),(698,128108541313192),(702,9664462929),(707,1612355193965133894),(708,15906463915),(709,1090000867967975594),(715,1139544861915488429),(717,14429634631),(719,9335174031210683580598),(720,869295345343209638),(722,9298226494914899878030),(723,138554371817644),(724,130307833036972),(745,117570471193471488694116358),(758,4237577170420660731495846063642204999273381922),(761,13724918087124272185396),(762,7627107077052457967525339045756980),(763,13724936103172250435636),(771,1135043461982863540),(772,76473708765685620539818156),(773,1135041812513849524),(774,1135043461982617780),(781,103366643605651),(785,16616688732437931716369072554770653190),(788,282280555164973319511150526504),(793,1693419988130259000),(794,544988887534764064),(795,1693488158186725432),(802,98416425255046),(803,28992077918),(814,14351864145614343323654),(815,6936754979122990710929),(816,14499438098204019736582),(817,14647012050793696149510),(818,14315123789751604543522),(819,2312442300355490579888528234397714),(820,14942159955973048975366),(821,15089733908562725388294),(822,15089887040847405711394),(823,3449143),(824,38689611084711763198214176),(825,3514655),(826,3547451),(827,27717009502),(828,1094492919233421465),(829,136905506594969),(831,3383583),(835,1121529910227468455),(836,4722789838828884672529),(837,14499591230488700059682),(838,76473745406944700699934886),(839,106115489980561),(840,14499591248083033849922),(841,3187015),(842,139104933011640),(843,931042135182645055383241498685),(846,3186987),(847,13208837113166275862626),(849,19949416044135956002979846),(850,3350827),(851,73146875104243433854066857),(853,3186995),(856,3219787),(857,3383607),(859,86745150360733360006496288),(860,117570471175457090184601610),(861,3547447),(863,3383611),(864,3416379),(866,3121467),(868,307039355139028687715802873890),(869,80273610948638),(872,16617317549041412627748213487919570978),(873,120406858768459),(875,3547457),(876,4722789852024635015190),(877,2028448957264014187361744988487686),(878,14647165200672710262850),(879,1630361895557636173),(880,3318099),(881,14942313105852063088706),(882,15052993570294320398402),(883,108211921663782136115421222),(884,76473524199153047258488986),(885,1035908187906162790),(886,139104597278893),(887,8929215044004330766411),(888,1089951383434608754),(889,136904767873081),(890,3813882065300745560858799776979027927192846367),(891,8486466103607258857502),(892,2842959),(893,30575955900950688850275705920032079903),(894,3514703),(896,3187027),(898,1116972981198831736),(900,12765561280205473407007),(901,3514711),(903,1053922586415644778),(904,3383643),(905,2842911),(906,3514715),(909,136355885244595),(911,4612167956920005001248),(912,3023201),(913,4722789854223926706202),(917,8929070911221921120426),(918,35063091988392191935791142),(919,623997044361362754161677336743),(920,127008023134409),(921,124829523412063004471812170),(922,1094503916765896843),(923,3416427),(924,3481963),(925,6752269527285920612497),(926,1026941125121343642),(927,136355885326525),(929,297135835747199956538173702168),(930,4722929491653247500336),(931,4612122917624390877215),(932,122408351372412926619615298),(933,9150639008432972570679),(934,3449203),(938,130307833077937),(940,3449209),(941,9298276039463033012434),(942,11806479192865622130736),(943,9334921798841869369497),(945,104879037654952797627088928),(946,10551929453568162258970),(948,14020088512500852293692),(949,62870046267194771252543623),(950,68915893003520062491336849),(951,15089887047994768236578),(952,2596388618048186500220581025406993),(953,28723642462),(954,1121502422705283232),(957,14942407690241069121602),(974,684627416971264024),(991,38688983926947801253593119),(1007,10551929453568162258958),(1008,282280555275775397087943393298),(1010,819735405792378934),(1012,837749804301860922),(1014,864771402066083904),(1016,963869287847886934),(1018,981883686357368922),(1020,7121253952754528780384),(1022,7822338331537795268742),(1024,12322906983029065572432),(1026,837771247530205330),(1028,117653516066849),(1030,37783396497499936804028481),(1032,1135006073687965820),(1034,130306826453197),(1035,15503720512),(1040,282280554205729115229634494482),(1041,1094478076094898330),(1042,139101174431889),(1046,297140974714950986839901093940),(1059,26127107312885360010047456800451178254117927854094),(1060,117660227608662),(1132,133605361377478),(1133,1657393389530579041),(1134,1504253958830006342),(1135,136904768495769),(1136,183624952004678),(1137,196819561537603),(1138,196819561537571),(1139,1116971880478679089),(1140,2629919),(1141,136354877743200),(1142,136354878128230),(1143,1035911485299957857),(1144,4722789856972772868128),(1145,10551947470165694996502),(1146,708176663915671775896394014742),(1147,2596381181641910286021285139103758),(1148,3088705),(1149,837722313356206107),(1150,120409141239986),(1151,8486484160886587252763),(1152,2892063),(1153,4722911482203211546680),(1154,106114683740217),(1155,4722803383716721328160),(1156,1035907085978312785),(1157,2028448957264014187371642338213922),(1158,3481959),(1159,38689869460746878073749542),(1160,100615380738099),(1161,95),(1162,3547423),(1163,101167351095319),(1164,118210788794503),(1165,10551947470165694996494),(1166,111230510303794286037696560),(1167,13577380165528356069424),(1168,15200662096276409942048),(1169,1094477525801844870),(1170,282280554095039643588122443794),(1171,11437526296992653131814),(1172,38689869460746878073782314),(1173,76171477324292764208873657),(1174,14020088512500382261301),(1175,118211527385238),(1176,10551974489564368805902),(1177,837771247731761298),(1178,139104596893867),(1179,2629947),(1180,88520954478656),(1181,247617025508246573941046968386),(1182,1139547611231568050),(1183,2596381181642057859973874815516686),(1184,103912170848314),(1185,1026919683100868776),(1186,963850593868234838),(1187,103912170848286),(1188,3514721),(1189,3481935),(1190,576519582283071502),(1191,3121473),(1192,85221144477754),(1193,563008784273490000),(1194,921139219441970303187357696050),(1195,1292566082363932698),(1196,103912171110458),(1197,105565599572026),(1198,16913006721),(1199,3121499),(1200,1134987379708313724),(1201,80273610948704),(1202,28186771550),(1203,950361788171845811),(1204,963870386016665623),(1205,7505387898412236316570225952514146),(1206,567643165151902399124844244688719760023583),(1207,16980418780),(1208,96718788498638895130804256),(1209,26296202859679909463449626),(1210,869298093920985248),(1211,1139516820342284448),(1212,9150548936445525671993),(1213,1040432131183337622),(1214,136353804632118),(1215,3416445),(1216,1116998272918749241),(1217,156546505898354161178027518096747805097990),(1218,7121285487298574753916),(1219,12765628835850292445210),(1220,1135013221050491004),(1221,14315123807345938333762),(1222,7121280982050149761170),(1223,16980418748),(1224,11437373169657520209951),(1225,133606032556210),(1226,16309330098),(1227,1139516821147631770),(1228,842267148361449568),(1229,824241204979908742),(1230,1139547611231699122),(1231,3383631),(1232,2892111),(1233,3416411),(1234,136352327803005),(1235,139104933011688),(1236,16644571265),(1237,333283966692048913),(1238,2951794321361710825489),(1239,2031745),(1240,174),(1241,8929206021953145167936),(1242,1612355193964904486),(1243,614054529363309102598229131288),(1244,95667310641286),(1245,1053905541636317214),(1246,1089999759597133854),(1247,1053905541636317280),(1248,16309330130),(1249,118211795427475),(1250,4722789838828884639758),(1251,869297544702107818),(1252,16711983288),(1253,842274297670213779),(1254,3481969),(1255,1135043461982617789),(1256,1116994424628682904),(1257,517250467903357363642553964616032482558018),(1258,102816753819802),(1259,247615514018863101733507317766),(1260,2028404384168011861222355525255174),(1261,3416435),(1262,13651153631026661179442),(1263,1053944579265749130),(1264,1116998270905163831),(1265,133605092679827),(1266,1121529913046376658),(1267,96718788480624496352821280),(1268,76473708765686722736128212),(1269,837732759052410931),(1270,13577380156183648010257),(1271,864757652734271518),(1272,11585073225236054728730),(1273,58336906516558436010918024),(1274,139102986403949),(1275,4612109392530448465962),(1276,9335169527061367193780),(1277,8296332500252484392701897606357010),(1278,13208990254245236981830),(1279,1657454966879551568),(1280,1711436585058926652),(1281,64684320575451787437424774),(1282,1094495120404332698),(1283,1657393389530382384),(1284,3449191),(1285,100615380688935),(1286,1116998273120706712),(1287,120410617782426),(1288,1103514961828012178),(1289,8634112159971199967296),(1290,52174511276858908223245567086349860904),(1291,1121530463070748872),(1292,136901547139241),(1293,1914089222441615402),(1294,30225285546889652440727562),(1295,106115020226720),(1296,23287824478),(1297,576519582350270546),(1298,1135044011537268948),(1299,1094477526070509718),(1300,307044495029306073437113221154),(1301,1094477526070542490),(1302,869297544030929050),(1303,106115221528736),(1304,4722888963654916227154),(1305,1121502422369714342),(1306,1099011914909311159),(1307,133605361377430),(1308,133605831188693),(1309,1094498968963555482),(1310,136905573867689),(1311,1121529913046393045),(1312,8154384215269987958920),(1313,1094495119531794579),(1314,1094498968359362743),(1315,517290344743221005784890492406709543706658),(1316,4722789871818260496410),(1317,16616688715106468934918845048620662790),(1318,2028466291749516060052333485178886),(1319,1053963273782313164),(1320,232749654376493142173167042574),(1321,13651108587333000773682),(1322,282270278373146871828672757766),(1323,7505387856700126030729720984199195),(1324,1630371791766306890),(1325,106115490054297),(1326,86441553675596823252877329),(1327,106115422896282),(1328,28455207006),(1329,1139547611231781084),(1330,134702725243050),(1331,68916704768357243251392650),(1332,12765709902292852490266),(1333,183624952004622),(1334,9298276025712023183453),(1335,202317388120161),(1336,869295894494970001),(1337,1035925232752582790),(1338,86441553801713007995387935),(1339,27918336094),(1340,851282596369686674),(1341,100616656593031),(1342,106115422945433),(1343,24764194910),(1344,4612231017210527318076),(1345,4722929496601989464156),(1346,14430027799),(1347,8966135553199758000274),(1348,2596457946921626782605488307961888),(1349,1089975025887764626),(1350,4722929491653247598652),(1351,1504258906900848714),(1352,4722789853673566847002),(1353,14430126215),(1354,11622025295916583059516),(1355,1612380482799722594),(1356,136905573720217),(1357,106114684551225),(1358,1121498024188764299),(1359,103366643802251),(1360,126458267320520),(1361,136904768413865),(1362,8486331036855090659496),(1363,4722789838828884639761),(1364,1288047087694594065),(1365,136905573802167),(1366,95667175825457),(1367,301758769300455438),(1368,1094477525197996179),(1369,1139544861848600780),(1370,8296213655892576140887563882840074),(1371,123617277192009961460531234),(1372,106114483224721),(1373,38690090763108074094198816),(1374,12507189738243388162054),(1375,13208332681419164295238),(1376,436884902009831455),(1377,4722789838828884672534),(1378,145657470096019569166547312004427082432546),(1379,1139540462862344379),(1380,133605428519059),(1381,828762948696940713),(1382,120960977158227),(1383,12322888963682014994439),(1384,38690238436157450376405052),(1385,15975456864322930016288),(1386,14020088512500852416604),(1387,13355924648406880313355),(1388,106115489857593),(1389,626472622319213121990771024044),(1390,1139544311555612853),(1391,940873120095320660024565923891),(1392,8929066404872709161106),(1393,139104597278907),(1394,1666466560019808338),(1395,16617195862012337758510131421869432838),(1396,8965964399367460831366),(1397,118210990096519),(1399,134706416558269),(1400,309517956149306867213540851746),(1401,7121258451955707183244),(1402,139104932528309),(1403,64684283546847403920375894),(1404,1396214294534086678),(1405,14429634643),(1406,16711614581),(1407,4612109392530448449568),(1408,114852675792886372512702541),(1409,12765628835850359627858),(1410,828762946549137542),(1411,15772336214),(1412,5719067175281458667542),(1413,13873608934620693921833),(1414,15200693613226860347424),(1415,7895994656711577985110),(1416,232749654376493142173167067150),(1417,4722789854223926640666),(1418,307039356319764441765379637314),(1419,916177787583101432530488442964),(1420,1139544861848338609),(1421,1026926830597505163),(1422,827043686533885362014318592070),(1423,62871706699349633019265160),(1424,120960977658003),(1425,7626800087267668160892827654226016),(1426,8929215044004330766538),(1427,16617195862012337758510131421869432850),(1428,114852675792889121291599929),(1429,846779546028163211),(1430,114852675792886372848328764),(1431,11806479192865622065184),(1432,1657393389329195085),(1433,8929066404873044705419),(1434,1089998118048161993),(1435,14429085719),(1436,960671696029278924051612762146),(1437,222849156487367542845105913871),(1438,106115422879904),(1439,8634067138824306376842),(1440,73148646153823890047664332),(1441,1094477526137757862),(1442,125359158419656),(1443,262473513392650549699564290058),(1444,576514084926357536),(1445,454634856505791657618867499522093308493890),(1446,1116992773347090489),(1447,123615100291544634567647238),(1448,1121502422705299632),(1449,16711065657),(1450,114857139918467956908458041),(1451,8929061901822569136274),(1452,1026919682631098536),(1453,11806749443478283223072),(1454,12987084341976450695200),(1455,12618090908207934595091),(1456,11806479223652350337056),(1457,114859759342597481028821024),(1458,1121502421899804825),(1459,122407096840658888262115334),(1460,96718788228419618550841369),(1461,102816485294234),(1462,7121262966551994310710),(1463,120409141239978),(1464,316941063208429079119333154842),(1465,120960977551507),(1466,1094478076094881962),(1467,869287647553724561),(1468,12953493657),(1469,869294795520090166),(1470,1094478076094660755),(1471,106115221594272),(1472,235301998436383),(1473,869298644146520118),(1474,601707171482019217629267410998),(1475,1121529913046163637),(1476,103366643761299),(1477,869296444452053046),(1478,1896072624640639014),(1479,13356577675302262276170),(1480,8966135548799832473746),(1481,114852675792886373519163437),(1482,120410952876179),(1483,1094498968963571890),(1484,1094498968963571893),(1485,73450582456316567458594962),(1486,7896075758342134489233),(1487,963849491604750417),(1488,8523422700980582056135),(1489,15369437304),(1490,1878064824006098994),(1491,11437499272096421175334),(1492,29922832695026112912244742),(1493,128107534688406),(1494,113643749973274493660758072),(1495,1139547611231699154),(1496,11585118260682304167978),(1497,7707939644316080791568356947574844),(1498,9335174031210079281335),(1499,1504261105521393734),(1500,1657395038596235281),(1501,12886081569),(1502,235),(1503,65891032380411818996760648),(1504,1657393389597687888),(1505,74960522101592658407694488),(1506,8929021365024385925136),(1507,1089970077414260850),(1508,8412584591307564245127),(1509,68915892971992665942253714),(1510,579413066993516285054074077322),(1511,98967590600734),(1512,837768498281513018),(1513,55012618834602977764950150),(1514,6936818041062713081990),(1515,76473708765672976156090523),(1516,864790096045736000),(1517,824256600088977543),(1518,9298276039463032791218),(1519,1035945574924869696),(1520,102816753819818),(1521,76473487157030168680571050),(1522,995415378779332754),(1523,76473560948512811589664939),(1524,1139544861848338604),(1525,1139544861848338603),(1526,1139539362880913579),(1527,833262149740863630),(1528,134156727500975),(1529,1117012564556652634),(1530,202317119365137),(1531,133605092409491),(1532,100953238983611622623887374),(1533,846779546028163215),(1534,968374537145409671),(1535,73146948904731627220058258),(1536,623994928556728996726557556882),(1537,846779545893945483),(1538,8929278042715825545325),(1539,1139547611231781052),(1540,8486321992267675230262),(1541,869297544769216672),(1542,247615514129579596624601300998),(1543,9334921798841600958624),(1544,1121502421899878560),(1545,128651249950750),(1546,968389380820631698),(1547,788210208870621214),(1548,788223404620783751),(1549,120960977551499),(1550,129207382007947),(1551,7416311777694326096017),(1552,139102919286954),(1553,1139516821147680944),(1554,9335174003719671251113),(1555,119853948690462),(1556,12765628835850359627802),(1557,73148498570861901959028936),(1558,1135026959375114270),(1559,8707854107422428856401),(1560,15369650290),(1561,127555697836062),(1562,7416487440071770906766),(1563,3579091724402445123609),(1564,1116992773347270710),(1565,886453928013460644045013712902),(1566,136904768495799),(1567,83571004670039),(1568,16644243543),(1569,16644751512),(1570,83571004678174),(1571,869295345141883040),(1572,1089987120784113843),(1573,134704335896755),(1574,1135035757280059467),(1575,1103483076057931942),(1576,9039854957905986379926),(1577,96215388463134),(1578,9039773892012980691111),(1579,128108541436114),(1580,128657222991978),(1581,1139516820946280621),(1582,8929061902373466046630),(1583,792729752825061391),(1584,106115557031966),(1585,1121514518809747640),(1586,127557711626392),(1587,136902151200921),(1588,828761847977156744),(1589,106114214731921),(1590,9298276039463032750258),(1591,118211594018951),(1592,990912328639283375),(1593,73146875099735434166681735),(1594,15772074038),(1595,13208386729564038815782),(1596,9298140877039728304144),(1597,1139516820879220912),(1598,623965305852262767755510120480),(1599,869298094457921712),(1600,1135033558256771143),(1601,1035946125218201734),(1602,101167351849095),(1603,1135043460975263849),(1604,869295894427861022),(1605,1117025763930816617),(1606,1117021365884239977),(1607,8486371567602402451558),(1608,1116991675178483832),(1609,7121276479000144109688),(1610,828762948629815446),(1611,1630361895557619754),(1612,12987070831177366765585),(1613,968375087236792473),(1614,76171477315281164759933111),(1615,13651113095330339184727),(1616,1135043461781430389),(1617,76171477310752275358351477),(1618,124806650757288),(1619,8412557571359201657000),(1620,1026919682631073959),(1621,869297544769167533),(1622,1135041812513841332),(1623,58337570707452373950128295),(1624,30225396254380090508771338),(1625,1121502422705234089),(1626,15705333935),(1627,13872528070710125191224),(1628,1099011914909573335),(1629,133605361377415),(1630,1012654900665982928595003260938),(1631,120960977551547),(1632,8412557571358597644442),(1633,1094478076094898346),(1634,869297544366473363),(1635,1094477526137757831),(1636,68915671629080378624761991),(1637,2028448957264014187378789700739106),(1638,6457018031068129869854),(1639,8154424767462272884882),(1640,1139544858761224364),(1641,76171514069136283052466355),(1642,968374535332282392),(1643,108207790133549826729885726),(1644,76473708765685620539818161),(1645,120410617364555),(1646,968375087236792467),(1647,7121285486749288890539),(1648,1035911484024823895),(1649,2535600814892404561326058544365602),(1650,11437499272096421175318),(1651,1121521114201645228),(1652,1139513522210095258),(1653,576512434316558350),(1654,810742502202212376),(1655,1053941280395296874),(1656,846779546028318867),(1657,4612122917621169643537),(1658,8486484121854260568154),(1659,119853948862539),(1660,1139516821147631786),(1661,963870386016215063),(1662,4464548966684787605536),(1663,98967590600800),(1664,79167052046361),(1665,1035926881885814886),(1666,1139516820946329760),(1667,1630433370859986986),(1668,1094502817254269129),(1669,1094495120404390089),(1670,1819518574713471015),(1671,28455182430),(1672,11437373169657520111647),(1673,1139544311555645621),(1674,6124994650490130194503),(1676,1053962168162811971),(1677,54408192786748712834834463),(1678,2040037),(1680,869298093920878737),(1681,1099011913835569335),(1682,118211594313875),(1683,869297544030847121),(1684,563008783602024465),(1686,6863017558368784269427),(1687,963876435008823382),(1688,316941063208429079121145102367),(1689,13761721474687680520226),(1690,38689094625413994817773590),(1691,139102986346675),(1692,123315045737123898500644930),(1693,2434178864865468816027776591470626),(1694,846779546430816403),(1695,123617129618052973334986786),(1696,963873134997454934),(1697,103366643867795),(1698,252569993078367505851036745734),(1699,1914089222441812010),(1701,309521583849215504777226813474),(1702,8043744286519219970071),(1703,117659489091670),(1704,563008783870836778),(1705,7896017203849323454550),(1706,309514329630138465305336471574),(1707,38689205319406831163146266),(1708,5903611203607747166289),(1710,9335043388333549109393),(1711,53198971783200660266270860),(1712,64684652625860011387723862),(1713,963876434874671190),(1714,626466575550026989830371754123),(1715,20771215915288153484462606280588328994),(1716,20771215915288153484462613428554760226),(1717,136905506693301),(1718,792729753094307879),(1719,767576023550124882096065527823),(1720,1103507265045233832),(1721,117570471193471488694116367),(1722,6863008500583537827867),(1723,8080633258976679764108),(1724,6789217058628868161672),(1725,170157800778040553344717702170278820536326),(1726,2434178864865653283477311055216692),(1727,114852675792881972318511157),(1728,7674566190327676362888),(1729,38689869402176441069002778),(1730,1612345298024849446),(1731,1094478076094881946),(1732,103916399558686),(1733,7896057746693142413398),(1734,111829881506892948957519927),(1735,9298212975316300472413),(1736,71635238106271946609098888),(1737,7084391982656736247872),(1738,1026919682966642856),(1739,626472622208496606211439231148),(1740,9334921798841265389721),(1741,931005871577534198519868244024),(1742,931005871429762087546587136056),(1743,1139535513248047272),(1744,9335151508261925462188),(1745,1139544861848379573),(1746,869298093987930257),(1747,4464548966684787212305),(1748,864774697848676383),(1749,83569393803297),(1751,9150566947541339070491),(1752,1116994972370608186),(1753,58491143595840570179890746128945889312),(1754,139104932520117),(1755,626466575771405937512113602728),(1756,626455997486016870419141066920),(1757,1135043455740772449),(1758,1135024764043100257),(1759,136902151053457),(1760,8929075414271926919334),(1761,6789212565475876470904),(1762,106115221528721),(1763,8929093430318898413682),(1764,981890834323800154),(1765,626472924476817994559859818664),(1766,8965959893569615552647),(1767,9298140900131283918875),(1768,12953428113),(1769,1103514962096447634),(1770,5276345317512429428758),(1771,623997044361362731071933178036),(1772,7464506133608252709607241985425424),(1773,7464550726651088233947452372549648),(1774,13577366647034033340433),(1775,7505387898412236316570225952514151),(1776,4722929496601922355292),(1777,869297544769175705),(1778,911193387461893025515791196208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cba568c64d15a1 0x1434675472f9392 0x145628a868895db 0x17b2344c50312d9) (w 0x193459645ed8cb2 0x14362868c2892db 0x2aea596c2f5195d 0x192c3a24abb8caa)) (q (w 0x140e2818ad08e8b 0x1092344c64d0d11 0xe8c59f4ad1886e 0x11be02a846f08fe) (w 0x16f421f858f0f21 0x8845ac4b3f8b82 0x32be4a18db69853 0x1262675c2f51a09))) (q (q (w 0x22a2624c2cf1892 0xec43ea4d058b1e 0x741108d969a2f 0x302a110c35713f2) (w 0x9f46624c0b85ea 0xd4c1a88c90998b 0x34ae1aa8b6e9a3f 0x32426a4c36319fd)) (q (w 0xd8c1c44d5b86c6 0x36b61d888989b2f 0x14426dbc58f0885 0x16bc0004de78872) (w 0x37ae13e81989bd3 0x323a6f6c2fd1885 0x12b43d94db79b6e 0x16b40004def9112)))) (q (q (q (w 0x37ce52386169be3 0x32426fac1871885 0xe126fbccff094e 0x2cb45a14385835e) (w 0x36c44264df998da 0x22bc25388909bf7 0x36de6db8cee9bfb 0x8ec126824906c6)) (q (w 0x356a6ffc391071a 0xe441c6824d0492 0x25d61b389749ab7 0xbf41c883850719) (w 0x343c4e68dfe870b 0x9241c289891922 0x310c17e8391049a 0x42d68df50b5e))) (q (q (w 0x2a5e54b82cc870b 0x22bc2f188eb1205 0x8b2481c8ab115a 0x4f409a82c51802) (w 0xe3c6628a2d066a 0x8ec6db413d83fa 0x335c3ea4c01849a 0x4640b88ac2998b)) (q (w 0x33141a88333071a 0xb3406781b3045e 0x1d046008273059e 0x32ac4b28a090cee) (w 0x335e1aa838a845f 0x375411c422f845e 0x6641c8820302e2 0x9cc5e580cf01ee))))) (q (q (q (q (w 0x6cc16682d104fa 0x321c3ee85230a9e 0x235446188d11196 0x2c22461c9651412) (w 0xb3c1998173019e 0x9446538d1f0f2a 0x7cc66b88bf049a 0x1f6c291858f0b02)) (q (w 0x234c46487b9119e 0xe1465588c3045e 0x8be53b87370002 0x340a461c2491801) (w 0x2c2665186170aba 0x2c241a9813d0709 0x230c3ab82d505f6 0x19dc3a0822f05ea))) (q (q (w 0xeac542413d8002 0x148c2a6816d1803 0x321c3ee817100d6 0xb0c46a88d11196) (w 0x7f409e8249071e 0x41c28b0906a6 0x19dc3ab8647122a 0xbd416a89651412)) (q (w 0x198a09ec22f05f6 0x5ac0b680a101a6 0x12c0fc806b0d42 0x29642c082c302e2) (w 0x163c10681fd071e 0x1f6c6488d1f0a46 0x23243dc88cf1926 0x234c405887f11ae)))) (q (q (q (w 0x8bc17a82fb027a 0x191c53b89150e6e 0x37e209ec0010636 0x14b409e8c9d04fe) (w 0x1cb209ec0010b5a 0x329c459855d0a46 0x32446778bc71946 0x9740008cab037a)) (q (w 0x3cc16881b304e6 0x4f417e8c9b04fe 0x230a09ecbbd070a 0x3412117c98914fe) (w 0x23b42ae8443167e 0x1e5a161c6770e82 0x1d041618c871772 0x4128823b0cee))) (q (q (w 0x233c69487948587 0x8ec12882c311ae 0x127c2a842c38002 0xa2c0d982c9017a) (w 0x33ba24fc2a118ba 0x107c4a9472d86ce 0x230c1b1872c9187 0x6f46628551138a)) (q (w 0xb3c16680cf0366 0x2594504855d093e 0xcf433b87611766 0x282424f8a968e5b) (w 0x232c643852312ca 0x242a24fc8d511a2 0x153c461c5610abe 0x1b7c0fa8dc10366)))))) (q (q (q (q (q (w 0x18c42c085eb0bd2 0x1d8448687390c5a 0x19dc687858f0a46 0x22f44648859119e) (w 0x1cb4469880b10fe 0xe2c0b8833d093e 0xe1409e80010722 0xb0c0798c94893f)) (q (w 0xb0e1c2849f0002 0x127e17a822f0001 0x324c41545e98586 0x240a2f4c2c30bd2) (w 0x185c2f187b7096e 0x240a396c6770eae 0xbf42ae872d1b76 0xbf447682c305aa))) (q (q (w 0x17ac58b472d8586 0x1d244c5819d0e02 0x10fc25889070dbe 0x1e540b888ad1932) (w 0x157c1b38dd1071e 0x22f443f880b0ac2 0x19dc38e820d0a46 0x29dc4ed8d0f0e72)) (q (w 0x254c20d854c841b 0x243439c857f041a 0x3244687858f0a46 0x235c46487b9119e) (w 0xbec2f4872d11a6 0x122c16182f505fa 0x10fc63c420d870a 0x21c11f88468587)))) (q (q (q (w 0x1e243e7889303a2 0x6241618cff0f5a 0x15744a9818706ce 0xcf43168a0102e2) (w 0x178465c83630b1e 0xe441c5833d0c5a 0xe142c784430476 0x33c52e87dc8587)) (q (w 0x1e5c16788a10f76 0x94413b8b990cf2 0x106e42d852d045e 0x61c2f4cdbb115d) (w 0x191c48a841b0722 0x33c52e87d68837 0x3764167889b0f6a 0x94413b8b990cf2))) (q (q (w 0x2154296823b045e 0x1ed425b88a8845f 0x8bc1c881870e03 0x1d84000841b0586) (w 0x191c33b89150e82 0x83409e852d070a 0x33c52e87d4845f 0x1e3c16788990f66)) (q (w 0x94413b8b990cf2 0x9de48a8001191e 0x32e444c84e1114d 0xcf4500862d0bc2) (w 0x19dc3b082770716 0x214c462858f0c8e 0x14b41c2822f1196 0x127c117c20d027a))))) (q (q (q (q (w 0x8bc17e8dfa84ef 0x10fc3bb413d827a 0x21c48d42c3896e 0xb0c44987890f9e) (w 0x21e4a981710312 0x280428b836719fd 0x32e4043838f067a 0x1d842de86170bc2)) (q (w 0x254c4e689150eae 0x4f468786470cee 0x83429683850b1e 0xbec17e82f505aa) (w 0x1c042ae8277045e 0xbf42f4822f05fa 0x8bc17e88ed045e 0x32e4231892a810f))) (q (q (w 0xe3c1248000827b 0x118c26d813e845f 0x8ec44f89070716 0x1e540e58c99087e) (w 0x1c740b88189115a 0x356c000413f8cee 0x343c4e6858f027e 0x326409e889e827f)) (q (w 0x235c1c28171115a 0xbec6488dd10f2a 0x32441b3822f05ea 0x1c7409f82f505f6) (w 0x235c46783850cee 0x37c4296820d010e 0x4f60d386a6810f 0x4fe1b382490715)))) (q (q (q (w 0x20e5caf1148d 0x16b4415420d92ea 0x21e6f48086845f 0xea213bc463099d) (w 0xbd45bf42c38e62 0x106e51b8892870b 0x271a24fc2fb0279 0x19e61ab8cd90462)) (q (w 0x25144cc84a70e09 0x271c1018c4301de 0xe1c59682cb0166 0x9246538cd919d2) (w 0xd5c4c78001049a 0x37b46114387810e 0x12621c3c087070e 0x30a467c82c517ae))) (q (q (w 0x31fc17d89f90442 0xd5c4c786791846 0x302c66c42218b5a 0xd5c1108387071e) (w 0x88604380010b5a 0x8d40fe85a11b71 0x9fc661852d073a 0xd5c00082210b5a)) (q (w 0x2b2c5524221810e 0x15044a185d885f7 0xe1e2cb863b194a 0xe421cecdf70fe1) (w 0x33ac1ce4541849a 0x37d4623808712ee 0x6cc4da439d8002 0x127416885a18756))))))) (q (q (q (q (q (q (w 0x2a9a31dc0f305fa 0x1ddc1d5849d019e 0x1ed429181890a9a 0x157431d87990f6e) (w 0x259450484b702e2 0x1c6c6d08d028cf3 0xbf464d849918b6 0x127c33c88ed01e6)) (q (w 0x21c000839d0b5a 0x13e44b542fd8442 0x2b0c44986798232 0x127406787cf11e6) (w 0x276c504854d0756 0x29dc4b286730e6e 0x23ac45585230ee6 0xbf442688a71152))) (q (q (w 0x41ce85ad02e2 0x154a17ec221010e 0x11141d585d11416 0x2fca2a9c499093a) (w 0x3cc4798ac30cf2 0x28243ed8553019e 0x2594339873713b6 0x22b4291877314ee)) (q (w 0x232446988cf10b2 0xe742d6822105fa 0xbf60b880870002 0x30ea33cc1870f45) (w 0x2854123857b159e 0x1a6c35486171616 0x18fc37185e1067a 0x16342c885930c72)))) (q (q (q (w 0x10d453784db0b82 0x238c3da87af16ba 0x1d6450489cd0c76 0x298437e89490cea) (w 0x19e43b9864712ca 0xac425b84af0966 0x170c0b885ad06e6 0x106a123c55d010e)) (q (w 0x14545538123019e 0x21343e781890f12 0x23b2123c171048e 0x7c44a1441b830e) (w 0x316c68483d11796 0x126416282c9077e 0x2e5c65d88d91382 0x15ee4f18add08c6))) (q (q (w 0x6243ca80710fb5 0xf7c3b986fd084a 0x233c456889f086a 0x106c2bd85ad048e) (w 0x16b4296822105fa 0x8860438001073a 0x33b44b28a090c75 0x1fe46818c91096e)) (q (w 0x8846758977188e 0x21c000839d0c4a 0x8860d98c76810f 0x3372043cde9010d) (w 0x9541c4424784fa 0xe761d5858685fb 0x376a20dc1fd16b1 0x23122bdc55d13da))))) (q (q (q (q (w 0x15ee2bd88cb1bca 0x2eb22a9c5230aa5 0x36ec3ab87b70aba 0x18ee33b84b711da) (w 0x1f1a33cc4350a21 0x1e8a353cda91b56 0x29920c0c8450302 0x32746368b43046a)) (q (w 0x1aa613f853117e2 0x1ebc3da858f148d 0x23b46dd88e311ca 0x185430984b7095e) (w 0x18ec3a087611412 0x18ee6f8867712ca 0x18ec380c6a90001 0x2bfc5b0876e8c77))) (q (q (w 0x2cc42f686e50a32 0x19dc4e686cd0ec2 0x1e9c3d28d0f0686 0x36ec47787af0f36) (w 0x12dc25784b31b62 0x2bc231dc0870c76 0x266a396c80310f6 0x163c6f9473181e6)) (q (w 0x21b4435855d0bc6 0x21943f5886910e2 0x332c221477790ba 0x2cc4403887d118e) (w 0x14ec30885e3180a 0x20323cdc4b3095e 0x222c2ae87a78b1e 0x1e9c46647af9112)))) (q (q (q (w 0x34e456a47a79916 0xb541c18d9b0ede 0xe6429a825d1936 0x1e9c2e585cf0326) (w 0x1ebc0798499088a 0x12cc2538b610f36 0x1d843ab87410d9a 0x172e53b89db0cee)) (q (w 0x37f446880f30aa5 0x1ddc2e588cb11aa 0x1d0425780870b5a 0x276c33b87610eae) (w 0x172e4b28a0914ee 0x2bc22f7c5ef0f35 0x366c401887b052e 0x37843158b0b0c5e))) (q (q (w 0x1d0425984af0bde 0x1f7433b87610eae 0x1464257877702fa 0x1d843ab87410a3a) (w 0x21c2e585ad0cee 0x2c122e5c63b0002 0x172a2f7c19b193a 0x2f45ab462b8e02)) (q (w 0x1384511462f85a6 0x1c06438886110d6 0x1b94168876f16b5 0x26d459885350366) (w 0x157447188e50a9a 0x1384500477796c2 0x214c44c88c50686 0x5f44a987d68f37)))))) (q (q (q (q (q (w 0x1e6c2ae87770a3a 0x1b343a087611412 0x12cc257867712ca 0xb84079849d0756) (w 0x2eda3bbc087094e 0x22843b986fd086a 0x16b4380877711a2 0x12741d584450002)) (q (w 0xb84079849908c6 0x18ec31585cb094e 0x15e42a645cb810e 0xce41af8d648c57) (w 0x2a7c6a187ec8c77 0x7fc6b2470186c2 0x4b46c941ff8c76 0xcdc13e81968c77))) (q (q (w 0x3cc57b47778672 0x1f5469a88988f37 0x15e41f347a790a6 0x132426285170b76) (w 0x15e625984af0aba 0x1ebe253849905c1 0x1fe6059879b0f39 0x211e10183610671)) (q (w 0x111424e85790739 0x33c25387af05c2 0x219442e8d350246 0x1c5433b8741108a) (w 0xe764b28a090ee6 0x15e624e85a116ad 0xb843d280f3146e 0xe7443084a7096e)))) (q (q (q (w 0x21a43e389651412 0x2fca42ec00b0c4a 0x3cc3cc8db111e6 0x34cc2fa48e3819e) (w 0x185c1bf83830536 0x2d5c16885c305aa 0x26d42c381b30a6a 0xc9a477c55d11ca)) (q (w 0x2484051876f067e 0x262c37285170cba 0x48c00a8d57098a 0x1f5444c87a71236) (w 0x1ffc43c88b110a6 0x127422283ab11de 0x12cc17088e30f5e 0x21c25384b7095e))) (q (q (w 0x1d5c366803f0016 0x1dcc38a86730cee 0x259450486470cea 0x1edc2918a568f4f) (w 0xfbc22284630f6a 0x2b0c26a84d307b2 0x3cc3cc8db109f2 0x29dc4ed8737019e)) (q (w 0x12741d588ee91c7 0x1b34005862511c6 0x259450486770eae 0x21c25382e1096e) (w 0x141c36988e091c7 0x23b4079849d0756 0x1e9c25382e111c6 0x19dc3b9871d0dfa))))) (q (q (q (q (w 0x211c043885d0c4a 0x15e2369c0010b96 0x129c3d782e108c6 0x2b0c4308a09019e) (w 0x21a43e3839d12ca 0x4cc3d3439d8016 0x4c40438119073a 0xe7636985cb0c4a)) (q (w 0x18ba2bcc3610eed 0x278c3d7849d0b42 0x1cc43ce45a181ea 0x12dc17085a10da7) (w 0x16864b28a09094e 0x1e3a398c18502a9 0x340c122833d0cbe 0xb5417b838306fe))) (q (q (w 0x19dc0de8cdd0d9a 0x1ebc31780b1017a 0x23b417080f313c6 0x168443486eb094e) (w 0x42e580870af2 0x40c18c45a1873a 0x1b4c582819f0346 0x12dc3fc899a8633)) (q (w 0xe74096865f894e 0x2cc3d746d38b42 0x168432f86eb8176 0xe76043839d0da6) (w 0x2a7c2d0c17d0d95 0x134a32fc3610e02 0x1c0622286d389f2 0x15423c7c4a705c1)))) (q (q (q (w 0x1a9c07981b30b36 0x26449783be8f4f 0x147424e85c10476 0x19dc3a0878f01e6) (w 0x1dc353865f0aba 0x197e0b88bbb00c2 0x1fe6434817d0fa9 0x16843f6465f8cbe)) (q (w 0x18ba32fc65f108f 0x1e3c3d387af13c6 0x3ac2ae89651412 0x15e43fc80870d4e) (w 0x172c043865f0016 0x21822bcc39d0002 0x15422e5c86b130e 0x17041d5823b1ada))) (q (q (w 0x1e3c079851d093a 0x19dc4b287411412 0x4c43fc86a70aba 0x168232fc05300b2) (w 0x211a2d0c63b025a 0x15e432f85a10dd6 0xe761ce8001010e 0x6f466045799056)) (q (w 0x9143ca80770472 0xce419e88f10476 0xe74043886f117e 0x3a31dc5790406) (w 0x3ac14782cb037a 0x223c25487b9136e 0x8f412082d5048e 0xcf40fe88f106fe)))))))) (q (q (q (q (q (q (q (w 0x19dc36687770676 0x21c43788bf0562 0xe7431d870504fa 0x137446140eb8af2) (w 0x10d428385c109be 0x202c4788341067e 0x21c43788bd10fe 0x232433b87410e3a)) (q (w 0xe7444f80eb10b2 0x12945738a8e848f 0x141c26e87730dfa 0x25a147c6770e3a) (w 0x12741df892f07a2 0x33c00a828f05c2 0x1843ed88f51236 0x8ec122879500ee))) (q (q (w 0x22f4405889f048e 0x19cc2bc808710de 0x232407588590ee6 0x35fc1bf4247873a) (w 0xd0c2c7876f051f 0x2c543728b4b15fe 0x1b3425283b111ba 0x10d43b986fd0ec2)) (q (w 0x19dc38e850708f2 0x100c2af8b148597 0x18ee57f85bf0b82 0x1ee403a84b51af5) (w 0x33c07989c51586 0x197e45e887f1016 0x312415082a302b9 0xb5432f8a37059e)))) (q (q (q (w 0x21c437834306fe 0x136c42c86770d9a 0x233c6ef88d28cbf 0x135426983ef08c6) (w 0x1843ed865f11ae 0xb8431d82450f2a 0x141c26d84790596 0x276c12384bb086a)) (q (w 0x29dc38e87410e6e 0x22f443f880b0cee 0x2164464808710de 0x1f82123c39d01d6) (w 0xcfc461463b814a 0x27341c085c10682 0x197e33f86cd0d0a 0x1bae25a8b691995))) (q (q (w 0x127404c83cd077d 0x1bac3dc80f3030a 0x8ec122879500c2 0x202c33f86cd0cbe) (w 0x10d446488bd10fe 0x275c00a84948dd7 0x2a3c28384a1097a 0x10d425283b10a22)) (q (w 0x27c45e880b113e 0x1c7444782470e0a 0x1dcc38586fd0cee 0xb2a3c7c39d1192) (w 0x202c447878f0976 0x21c43788bd10fe 0xe7407588591192 0x1c5457d84c481d7))))) (q (q (q (q (w 0x1d44eb42cb8ee6 0x1f6c21385010782 0x227c10b83ab077e 0x141c232845f08f2) (w 0x1c7437e8499086a 0x3d44f186770ee6 0x91c382809f01d6 0x3ae1ce88bd1016)) (q (w 0x91e56180cf0595 0x1b6a165c13101d5 0x34c407180dd09ba 0x227c6ab87db11ea) (w 0x46445e887f1016 0x12943b98673007e 0x1e3e447813310b2 0x1e3c08c82470fb5))) (q (q (w 0x21c43780eb0596 0x233a123c39d113e 0x29dc4ed88d30aa6 0x34d406789651412) (w 0x16b40e6455390b2 0x232469a80cf0aa6 0xb2c3c788590016 0x227c3ed808710de)) (q (w 0x2eda0e6c39d01d6 0x11141d584c90df2 0x23d40678499093a 0x22f443f880b0cbe) (w 0x227c1ef843510b2 0x216437588f48aa7 0xb3c0c2803c8cbf 0x24bc38d8099012e)))) (q (q (q (w 0xea432f80cf0932 0xdbc116863d0b46 0x8ec11c81bd1922 0xf7c4d587950aa6) (w 0x233c56e81250af2 0x46446488bf0a5a 0x1e3c02c8053009a 0x136c043886f0596)) (q (w 0x3ac3ed84df09ba 0x91c27088d7039a 0xe74117839d113e 0x223a01ec0eb0266) (w 0x4b4382412596e2 0x736075839d007a 0x2a44226833f04dd 0x11402184c91626))) (q (q (w 0x1b8c37286af0cd6 0x49448d80e309ba 0x19cc38a87db11ea 0x223c3b98d57094a) (w 0x46445e887f1016 0x126444f8859013e 0x2cc043886f0562 0x3ac01e87050176)) (q (w 0x1c14097839d039a 0xf6075839d007a 0xf4075c17d0fb5 0xf6043839d10de) (w 0x49623883a11905 0x17420e6c4df0dc9 0x294a117c1910326 0x49424c4247889a)))))) (q (q (q (q (q (w 0xb2e5958776824b 0x177a18cc3191289 0x168205cc0b90176 0x148c64b439d8262) (w 0x1f4c0be88668aa7 0x168622889828af3 0xc9a32fc0f5146d 0x1b54361837f1222)) (q (w 0x1b0e101833a8d5f 0x177a375c5731545 0x18f2140c28108ce 0x3d45ca46f986d6) (w 0x1dde1f584ce8e37 0x293a3c7c3cf077d 0x16bc4d847778eee 0x36606c89688f4f))) (q (q (w 0x1cb23d7c5311361 0x2e8446c472d8b1e 0x7b418a85d89057 0x163c2c143158c3a) (w 0x11fc24285dc90bb 0x2c605880cc890b 0x20c22eecacd13b9 0x143445048c393c2)) (q (w 0x288428648e391a2 0xa4012849c91df 0x20ec06a87b08053 0x1f3451187d69207) (w 0x244c09184c49217 0x24ae2228a229223 0x25a647987131221 0x1f3a4b5ca211221)))) (q (q (q (w 0x5fe0bf87ad1a02 0x260e454817d10d5 0x261e3e6817d10c1 0x28824c4c9830fad) (w 0xc8450049999226 0x1c543b085830a1a 0x343c3b986770e72 0xf7c489858f0c96)) (q (w 0x27b60388930938f 0x27e61cf83a109fd 0x21ba505c92b1541 0x244c43187831b4e) (w 0x291e4898afe8f07 0x29dc560897f1651 0x261c4494a539226 0x10c45b1882c94bb))) (q (q (w 0x1b5c4bf847b085a 0x191c53b8503120e 0x1adc5544a7f9226 0x2a4235bc913086e) (w 0x1b9405586a503f6 0x23bc45440ab8fc2 0x270416146a59226 0x23be488890a8587)) (q (w 0xf841ed83470155 0x1c244888689095e 0x233c3eb84b30246 0x34644e388a9116a) (w 0x191c53b86751346 0x244c32585c30916 0x18444a940ab89b6 0x270648984351bc2))))) (q (q (q (q (w 0x271e44f889b1126 0x2ae32584db0156 0x2aa54bc4670509 0xafa055c9131be2) (w 0x2012551c2e3036a 0xc1464d4aa5816a 0x285e68e8a169583 0x257e500895f0a19)) (q (w 0x1a22565c9130ced 0xc2454b46898d82 0x2aac30e85d70bb2 0x244c4b5890a959b) (w 0x244c55084451be2 0xc3c50c8c10959f 0x136c0b8890695bb 0x27e45674ae79226))) (q (q (w 0x2b3e32584db0f4e 0x261c489864b120d 0x2b3c449843509b6 0x10d43258ae695ef) (w 0x2b7410687f495cf 0x1e9c50b85fd15ce 0x2b3c57b89f91126 0x1c22055c9130156)) (q (w 0x836489817d0ec6 0x235a2fec9130e65 0x25ac3ee47338ca2 0x22bc5508657088a) (w 0x228426d87a713f2 0x2042055c9130156 0x241a3b1cc6b16f2 0x37443b1496b9226)))) (q (q (q (w 0x1f5a567c7bb0ec7 0xc342a04ae79606 0x2bde1ef8a588a83 0x2344296892b0eb5) (w 0x24661dc891895ff 0x22a446784b70f69 0x1c243e74b039446 0x177a384c8a919ee)) (q (w 0x2c2624c8b91016a 0x2ca6222849901e6 0x268c4a48b5d0e11 0x2cae4898a770ee6) (w 0x2b9e489891115cd 0x2b9a595c4db1655 0xb0c2228a219442 0x13ec27e89a909b6))) (q (q (w 0x2ca43534ae79226 0x29dc4d1870911de 0x2b9c29689130636 0x26a405584db1656) (w 0x224c4c386348e13 0x244c26d8709113e 0x30c07681108c6b 0x244c6f886348e13)) (q (w 0x23be07b8aea8c6b 0x315c2ec84671009 0x13042b68bab0a5a 0x186468e86950636) (w 0x2ef405586350bf2 0x2fc454b85d68c6b 0x4402c5af0a5a 0xb0e161852c952f))))))) (q (q (q (q (q (q (w 0x368c4d78087152d 0x244c18d86350156 0xb0e1618b08952f 0x288648989af1441) (w 0x5ec3c38d210001 0x1f3421a890702e2 0x11144d78a211126 0xc6c31a84db0586)) (q (w 0x2ac27e873f0bfe 0x21a2ffc913152e 0x18d42ff8a21935e 0x24cc63445ff9226) (w 0x37c42ff4a97850a 0x34840bf45ff9226 0x11fc24b4ae782e2 0x104c2b685550752))) (q (q (w 0x367c2cb8c070a5a 0x7b45668309194a 0x17e434a8d1d0c32 0x2ac18d86350bfe) (w 0x368c55588048157 0x21c2209c0010bf2 0x165e4d288d70caa 0x165c4388a8d10d5)) (q (w 0x178429045ff9226 0x29dc6f08a230e6e 0x1cca290c91307be 0x282c46846358c96) (w 0x9ec0fe89428e67 0x1dc621b8770900b 0x2ba24d2cd251829 0x1bc0934a0b953e)))) (q (q (q (w 0x1094261850d0082 0x147c38e899f0e22 0x1be48983df086e 0x1432093c9130ee1) (w 0x1c5421687e1023a 0x241c51184af0966 0x2fe23b8c9131702 0x2a9c222894b019e)) (q (w 0xf7c0388a2314c2 0x244c45487cf0f12 0x1ef40378778920f 0x1dc2037c7d70f92) (w 0x33cc3c887950f16 0x122c3c1890700de 0xce4402833680df 0x1e0e5298a7e8ee3))) (q (q (w 0x244c4ae806f18f9 0x1f2625787e08f17 0x20160e480f7144d 0x66a483ca231151) (w 0x1e2c4574a7f825a 0x1be2cb8bbb00de 0x248c09681970669 0x248a2cbca9f1416)) (q (w 0x1e2e19a83390262 0x22ba505c13114fd 0x70c1664a7f9a0a 0x49a0e1c27f19ce) (w 0x288c42a412782f6 0x1daa546c63509b6 0x2c0c037818500f2 0x5f43c1406f8b86))))) (q (q (q (q (w 0x17fc57f8d19120e 0x1bc2cb833d1216 0x2a3431a85c309b6 0x1034055875b088a) (w 0x14b451c84ff082a 0x1be48980010f4e 0x2c0c206c30d1bc5 0xcdc3b8827b1796)) (q (w 0x29dc4d184c50232 0x448983550c6a 0x2a3427f83a500de 0x119c22280ab09b6) (w 0x1e9c2968a390eb6 0x271c450406f9226 0x1be26d863500de 0x192c42a84db0a41))) (q (q (w 0x10d43a3441590b6 0x241c4858a231306 0x27e45508733088a 0x148626d87a712ba) (w 0x1dc42ffc141071d 0xd542cb8cb31792 0x13fc1d285211362 0x28e40558415170e)) (q (w 0xe9603787a70a5a 0x254c4bf855f13a5 0x192c44a887514ee 0xfdc48984350b1e) (w 0x170c26d84ff1126 0x226c450860f1472 0x14b403783a51132 0x244c00085ad0f4e)))) (q (q (q (w 0xe9623f8aa080df 0x105632b864b115d 0x5f428f842d0f91 0x12cc28680a90f8a) (w 0x19dc3b9871d0e2a 0x136c24588591446 0x211442a884d109e 0x175a27fc91312b6)) (q (w 0x1e9c42a852d1256 0x136c4ad84ff0bf2 0x2ac425806f0b86 0x1e8c0bb87c489ff) (w 0x288c22282c28a43 0x13ec42c865310aa 0x212c42684db09fa 0x1ba161c06f0156))) (q (q (w 0x13fc16189130826 0x41c0aa42c3977a 0x1aec0678af88827 0x111432384990bbe) (w 0x13ee48984db1446 0x22a227ec9131575 0x2d2427fc89309f6 0x14b44d484db13c2)) (q (w 0x165c00046359226 0x130431a85979232 0x1bc1618361131e 0x1f0a31ac9130f4e) (w 0x12bc28687e1023a 0x29dc67e89a3085a 0x20e441b883f1446 0x122c31a88351082)))))) (q (q (q (q (q (w 0xf044d485c309b6 0xb0c1b0898f0982 0x244c6f8891300de 0x3ae07588ac8c6b) (w 0x19de41b817d0f85 0x5f44c384fb0fad 0x26a43d3852d09fe 0x18d4075867705be)) (q (w 0x1a9a27dc9131be2 0x218c26086350b2e 0xb0c1b084fb10ce 0x2d2227dc91300de) (w 0x2c645e144ff9226 0x29222cbc35717d2 0x17544d246359226 0x180418b8141066e))) (q (q (w 0x1e2a2cbc3570b2e 0x24641c7875f0436 0x13042cb818714fa 0x1bc27d8357131e) (w 0x86e4898df10586 0x49a27dcc270fad 0x32946e5412787be 0x66409881548b2f)) (q (w 0x2eac48c81070212 0x8ac4ce83150506 0x15b434a8be90a5a 0x4262fc83610c32) (w 0x4242cf85310001 0x244c1b0898f0982 0x2c642ff801c8003 0x418483871852)))) (q (q (q (w 0x263c2608695147a 0x86c2fc83610a52 0x602000c06f0586 0xf428f83b702c6) (w 0x19542fe88ef0e3a 0x244c21a8859108a 0x130442a83df109a 0x2ac26d88511096)) (q (w 0x330a084c00100de 0xc640c0c82300b2 0x16c451a8bfd0e7e 0x9fc24587a70a5a) (w 0x44f180010212 0xd7c1004109977a 0x42451080008403 0xb144ce41099226))) (q (q (w 0x18642b68bab0a5a 0x17e400084c10d2a 0x2ac428806f0212 0x3292055c9131be2) (w 0x6041ad835f0386 0x119c5da88050336 0x1a520c0c5f91a46 0x604296820119ce)) (q (w 0x16b42964181976a 0x4240c080aa8387 0x30aa000c06f0002 0x1be0008aa1074a) (w 0x2ae19386c50ed1 0xb4c5fe80f5032d 0x5a648981688213 0x5aa0b6c91302d9))))) (q (q (q (q (w 0x244c0b7416b9226 0x60648984c682df 0x130a100c9130989 0x244c28f421b9226) (w 0xb0e48984948457 0x109218ac9130991 0x244c21343199226 0xe1e489842286b7)) (q (w 0x24fa1dbc9130851 0x244c4e244239226 0x109e48988f6884b 0x1b62214c91314a1) (w 0x244c40644959226 0x130e48986468983 0x29da262c91312c9 0x244c3b944c79226))) (q (q (w 0x147e4898a608993 0x1222294c9131639 0x244c4fd44899226 0x17f64898a908b3f) (w 0x23722ffc9131585 0x244c5a546479226 0x1b6648989f68cab 0x243a399c91312a5)) (q (w 0x244c51847479226 0x1dae4898c368ebf 0x2a023b9c9131505 0x244c39147839226) (w 0x1e2e4898d288e47 0x343a3e4c91319f9 0x244c6a848059226 0x1d164898744901b)))) (q (q (q (w 0x24a2433c91311e1 0x244c69848759226 0x23be4898d5691bb 0x2a9a478c9131625) (w 0x244c58848f79226 0x242e4898d82920f 0x2b42487c9131bc1 0x244c6d949299226)) (q (w 0x21e48980869257 0x172a01ec9130079 0x244c69a45cb9226 0x33ec06c87c29227) (w 0x24fe2fd81ec81b3 0x144e3cc85130f41 0x142e1ef850b1115 0x254e17f8c511555))) (q (q (w 0x308c1ab83090e55 0x25760fe87f092b7 0x256c184898f0835 0x106e6118357184a) (w 0x8b24adc07102d9 0x30041ad496583fa 0x2406480822a9307 0x108a4c3c06102ad)) (q (w 0x1b92211c071048a 0xd6a258c4b1096a 0x16b441449a98756 0xbe4627861c938b) (w 0x10b426f822a938f 0xd74032896493a7 0x278e5d5857493c3 0x33024fbc0d10cd5))))))))) (q (q (q (q (q (q (q (q (w 0x2a436d49f9826a 0x2adc14749fb88ea 0x8aa147cd390cda 0x76c2b549a19342) (w 0x28c60be87d89443 0xd8c0a489f3178d 0x94441449f386ce 0x24c0858390946b)) (q (w 0x28f63c9886d178a 0x24c6e28255178d 0x292608281070192 0x1840298a3d1051) (w 0x2f1a51ec7930f6e 0x95408b8a51860e 0x2924049825314c3 0x50c0328a6094ef))) (q (q (w 0x29461868a5094c3 0x29dc0328a610712 0x1bc4012802113e6 0x1edc43680b3147a) (w 0x29441c849f38f26 0x28d651a8065147b 0xd8c5e382551abd 0x28d4524815506ce)) (q (w 0x2f1c0648af2946b 0x22651e808904aa 0x1941b384131b89 0x1e4c4f98a350112) (w 0x1f640bb817b0f6e 0x226518886d02e2 0x29440648a71178d 0xdc6e344139572)))) (q (q (q (w 0x2944209810f02aa 0xbf45e344139572 0x2944064815105fb 0x2346cb8bc682a3) (w 0x104c0a8810f006e 0x5ec3c98ab914a2 0x28c443681710fb2 0x2de45e3408d8112)) (q (w 0x546528810f006e 0x5440a280c905f9 0x5ec3c98dd114a2 0x224518886d02e2) (w 0x1f62044c7d9011a 0x22604487b702ee 0x5bc046c9150985 0x22604488aa82a3))) (q (q (w 0x2b2c36b87610bd9 0xbf632783430986 0x13aa209c97f098d 0x74c55b44eb8e32) (w 0x21aa2f6c38306fe 0xcc4237425b84b6 0x2dc02a47b784fa 0x113418a486d826e)) (q (w 0x28c629188ce93e7 0xfca389c7130629 0x24540b543f3880e 0x196443144078dfe) (w 0xc2c5ac4a358cae 0x2f84395430b8626 0x29261af8338947b 0x1862461cb4d1185))))) (q (q (q (q (w 0x30ac2354a5198ae 0x101e203831888d7 0x298609187131235 0x18f2538cacb1619) (w 0x11341614a7789e2 0x2a0e26d822a9503 0x147a375c6eb0751 0x273448f4a8d939a)) (q (w 0xb0a548c51f14e2 0x104c3164aa78e16 0x142e28583189573 0xb0a55dcba5098d) (w 0x2b0e18a816f0842 0x130a566c3550d1d 0xcc04d4ad195a6 0x350469e4ad380f2))) (q (q (w 0x202442f4ae9928a 0x5c46978a1e9013 0x1fc412a8b3c943f 0x5c44248d27143e) (w 0x286e50d851e9093 0x202250fc0791035 0xd5419c48099092 0x2bae6b1881a9093)) (q (w 0x1e143e5817910be 0x5cc3e54af39012 0x20243c28af30f52 0x202657582e082e7) (w 0x5cc08782d515a1 0x24c11c8aac95d7 0x19fc36683810476 0x33c015802502d2)))) (q (q (q (w 0x217c3f8803515d6 0x5141978149146a 0xcf41aa835d06b2 0x350408c87cb02e6) (w 0x350401a81168293 0x9142214aad9012 0x15cc2b8888f1112 0x1d542d682588ae3)) (q (w 0x1e142b881f107ae 0x206a12cc58d10be 0x1d560498571849e 0x29f46a0803504b2) (w 0x50c3aa42598286 0x224427086b68eab 0x9643aa87850c7e 0xd40a481351102))) (q (q (w 0x350401680250056 0x33c0b48685139a 0x28d40b981190f96 0x30ba12cc14714fa) (w 0x1384534822b07b2 0x268c0b9863f1122 0x1d5633f871d0d02 0x167444583df1251)) (q (w 0x1c435b84e11122 0x1d5420780950f0a 0x51c44182590752 0x28d455680cb0286) (w 0x4d4440888714fa 0x350401280350292 0x33c0b486851296 0x5cc08c87cb1012)))))) (q (q (q (q (q (w 0x103e51a84c884b3 0x5a43398259061a 0x4643e58173019e 0x103e339840e84b3) (w 0x29f22cecaa90f09 0x16743e546b7861a 0x50c088459d82e6 0x5ac035859d0126)) (q (w 0xd408c87cb02e6 0x103c0f288091a82 0x45440486b704b2 0x20246a0803504b2) (w 0x50c6c887f084b3 0x33c088840f8192 0x5cc0b5816900d6 0x2b4c4d8459d8232))) (q (q (w 0x2adc16d83830476 0x10ac1e383f90dca 0x804318822b08e6 0x442100c4e10302) (w 0x27404d8143004a 0x287c20747558066 0xaac6a949298066 0x18f4494811702be)) (q (w 0x1d54215822b09b6 0x28d401981730476 0x45c012840e9253 0x24a41c182d5022a) (w 0x1b3438e82011122 0x1a0433f89a312fe 0x1fbc442858d0b3a 0x4643e5817310e6)))) (q (q (q (w 0x20cc0a481351102 0x20246a0803304b2 0x80642f8a351106 0x33c0128d590a11) (w 0x8ac0358d58881f 0x1b5433f894902d6 0x45416a83830d9a 0x18fc44884e1081e)) (q (w 0x4640b98143028e 0x350401981351102 0xe0c4748168828f 0x45c08882d5019e) (w 0xcc08c8173028e 0x20240a487cb1a82 0x80442f8a351106 0x1fc44b2881a828f))) (q (q (w 0x50e11d80c90286 0x52c270863f1121 0x9421580930a12 0x50c0888755019e) (w 0x28d410081470476 0x220408c87cb02e6 0xcc12c8149026a 0x50e44188091a82)) (q (w 0x50c6e88b790fe1 0xd746c5414384b2 0x5260c28142828f 0x12bc2f18b010dc9) (w 0x1aac11582710966 0xd34332866d09b6 0xcf4149821502b2 0x25fc366871d06fe))))) (q (q (q (q (w 0x404340867f013e 0x223c0b68429084e 0xb5418980cf004a 0x1fbc44281170222) (w 0xc6c419817310e6 0x1adc42f8a3503a2 0x52e03587cb00d2 0x30c0cf80771035)) (q (w 0x220c01b81490296 0x292a0a5ca1f030a 0xafc00b80410526 0x245435d816d057a) (w 0x136c11585090e4a 0xdfc19e821502b2 0x19ac0e642018706 0x5c02080a70256))) (q (q (w 0x5a415e82bf0456 0x19fc359894902da 0x10ac10086cd0daa 0x223c04d84b3095e) (w 0xb5418981e5019e 0x1fbc44281170222 0xc6c419817310e6 0xdc0e88883030a)) (q (w 0x1a435b885f146a 0x5260a587cb0292 0x67c1d483cd0061 0x77c049806100ce) (w 0xdc0c2810703ca 0xf4a0e6c0c30196 0x80604981f100ce 0x454080802b0ae2)))) (q (q (q (w 0xdc0c28887039a 0x52406180cb0296 0xea401683d68057 0x1840338115033e) (w 0x26c04a81e503d2 0x52406580c30056 0xdc0c288870296 0x1a44ea8c688057)) (q (w 0x52608c85fe805b 0xcdc3b8802d0511 0xac0a38185110e 0x50c019800700d2) (w 0x2ba44ae402d830a 0x50c0168a9f0672 0x1a40158147030a 0x1ce428f402b9036))) (q (q (w 0x50e3258ab8805b 0x10ec11541478b1e 0x73605e82888297 0x358212cc43f0455) (w 0xa4c3334271860e 0xf5e51a8aca87a7 0x1e14310855b17e9 0x1ea41eb87410056)) (q (w 0x20cc16a897905ba 0xac06c43d790be 0x91435d8785057e 0x217c1eb8a710986) (w 0xf5e4198173146a 0xafc207cd6301b1 0x19bc1eb881b1066 0x247c4474427898a))))))) (q (q (q (q (q (q (w 0x1fc43c28605087e 0x2fa411d824d04a2 0xb5465583571846 0x9445cf8a068853) (w 0x22441aa838b0476 0x220c16a888b0852 0x206c28f89cd084e 0x220a1ebc3d700d2)) (q (w 0x16b41eb84278cae 0x103c2ff43d79036 0x206c0b987cb084e 0x36424a440f8232) (w 0xb54138865101b3 0x934659838b111e 0x97444388330ee2 0x103c19c81fd066e))) (q (q (w 0x2d62138c0691036 0x2fa415286091966 0x2c3c2c0442983fa 0x1ce421488910b1e) (w 0x9c444684270a3e 0x103c19b833903e6 0x222c034881b110e 0x9c60348355160e)) (q (w 0x9143d4802b0f09 0xcf41bf838105ba 0x1b3442f883302e6 0x2fa2207c271146a) (w 0x362213c1ab0c0a 0x90411e834d0526 0x1ea416e876b06fe 0x5cc3f788850056)))) (q (q (q (w 0x28d4034831b1066 0x1894366827110be 0x10fc48e825880d3 0x5cc0348785048a) (w 0x1c74138885f146a 0x3772034c40f0e82 0x12d414740d9848a 0x17b4120823d0296)) (q (w 0xac3d482dd0ed6 0x22442c780d90f0a 0x21cc3f7888500d2 0x28d41eb883302e6) (w 0x1c74366827110be 0xae44187610e82 0x1a62f0858d0d2d 0x9c451a8acb0055))) (q (q (w 0x1322015c81b1a9e 0xf7c50d40d98dfa 0x177c05c8cce8297 0x2ec2364271866e) (w 0x25aa147c47f0996 0x26cc2e543d789c2 0x10a61ef8314881f 0x20d441f843b889a)) (q (w 0x104e209863088db 0x2762265c58710d1 0xca4021801503ea 0x132433985ff02d6) (w 0x1b92284c4c70d82 0x20022b8c4a1094a 0x10bc372459d81b2 0x118c14445ed8866))))) (q (q (q (q (w 0x7946ca463188ca 0x104a333c38f071a 0x178c3b944138686 0x95e12b838a8d2f) (w 0xcea355c5af0079 0x1ade1018bef00a6 0x148c2628a0913f9 0x28d426346d58762)) (q (w 0xb601685848e4b 0x1d5642c82df1089 0x134a3b5cda910c5 0x9a42fe47718e7e) (w 0xe642bf887a8f0b 0x11cc22c47a9872a 0x11f42f947ef8586 0x1d841a184130c5a))) (q (q (w 0x188c0b548019596 0x38416b82db0682 0x10945388867122a 0x188e1b98a350986) (w 0x1ae4193833f0cc9 0x174c59c481b82ce 0x99c40d85ff092a 0xdcc51a84c30cea)) (q (w 0xb6c03980751037 0xe041c186230682 0xdcc51a8acb0d9a 0xaec18e837e8c47) (w 0xdcc51a81d303ae 0x21ce2028b1e9067 0x32fa43dc9a90939 0x61460f488789f2)))) (q (q (q (w 0x1e6e077879a9123 0x131248ec12d02a9 0x1064375491f971a 0x169c49f844100ae) (w 0x8e42d6802500f6 0x311c5e5814d029e 0x2d41b88c5d1b7e 0x27244a181bd05a2)) (q (w 0x19640bc842280f7 0x1f7403b87971282 0x33c19e80250c8a 0x18840f482390636) (w 0x250c0de82d100f6 0x7a466b407b9392 0x1f20a6cc3d058a 0x250c0428cab0eda))) (q (q (w 0xb144e48273029a 0x1f5c1ef86f680fb 0x1cf462b8c130f9a 0x156c2b98cad084a) (w 0xb2c310861d00f6 0x1ac16280cf04e6 0x28d40298057004a 0x80c03e80771776)) (q (w 0x6a40d2827f0b5a 0xe84669407b8b5e 0x16bc16286210aea 0x10d43a2407b80f6) (w 0x21632b87ce80fb 0x1f2c3ea86d50fad 0x1eca0a6ca350fb2 0x7a63ea88a702ee)))))) (q (q (q (q (q (w 0x1daa211c76d0721 0x1a9c3d687cf02ea 0x5c40bf84230883 0x169e4df88a68847) (w 0x222432ccce1114d 0xe044a7896c8d4f 0x1f5c46d87dc8dd7 0x2f2c3db82388def)) (q (w 0x9cc13e827f0b5a 0x321416489c91362 0x1db66f580f7058a 0x16bc23781490299) (w 0x9f413f89c90846 0x28d407b80ef019e 0x37ac3b689b10b5a 0x1b54454414d858a))) (q (q (w 0x363a36ac8ab1106 0xcb431f8dbd0e66 0x17042c6823b0472 0x136c632855b0b76) (w 0x252436a84350a0e 0x1a9c28f84c9139a 0x108c4d885ad0b5e 0x32141648a351392)) (q (w 0x37ac07b80ef058a 0x8e20a6c27f029a 0x27244d88bcb19be 0xb246f58c85029a) (w 0x53613e8273058a 0x319213ec3b11501 0x28644a144238ab6 0x9cc16289c90446)))) (q (q (q (w 0xb240a682030472 0xb2a162c14d153e 0xb14029807b06c2 0x11c203dc14d000a) (w 0x1ec4d842c58902 0xb16162861c80f7 0x1f3a1f6c3ed0b15 0x4c44c346d5985a)) (q (w 0x22923b6c1711776 0x10d42be45798af2 0x1ede2ff87ce8afb 0x246a494c7590989) (w 0x27342bd408d811a 0x138446e457b8a3e 0x77c4ea8b58927f 0x25761288390929f))) (q (q (w 0x25962128d730bfd 0x26c24bcc11902ad 0x9444d849a9837a 0xda41298b509367) (w 0x26fe65989b086d3 0xe32302c6051b45 0x25b227ac2f509ea 0xc9c2e4c9110b92)) (q (w 0x1a0436089a312fe 0x268e270891b0246 0x245e2ff89170e45 0xd8c1c2818904ad) (w 0x16ac17d425785ea 0x31ec13982f50412 0x78e2ab81e28413 0x28cc17ac07b05a1))))) (q (q (q (q (w 0x9c6e642fb85fe 0x253c6528992804f 0x77c13f8a2b043a 0xb3c1698823054e) (w 0x80c4d8438584fe 0x2f8a411c1970aaf 0x180c53b494f8356 0xbd416646038742)) (q (w 0x7060e0830305eb 0xe224c9c0710f29 0x23f24eac255061a 0x62c4ea48fd86c2) (w 0x25c6327897093ab 0x180a12cc65704b1 0x194c01e43a7874e 0x21b6005886c8c07))) (q (q (w 0xe92106c65b0419 0x63c5a343a18742 0x243e325890e874b 0x16824ecc39713f5) (w 0x12141384397872e 0x121632d86ea84e3 0x294a1ddcd1d0775 0x194c4e045a18cb6)) (q (w 0x15ee329857a8cb7 0xe061b98a350701 0x1a5a301c60f0c05 0x193c20946498c92) (w 0xc3418380088827 0x194e39f85da8c9f 0x26c234bc5411361 0x4e436146eb849a)))) (q (q (q (w 0x27064f787c28d87 0x57c12780c91b29 0x199a4f7c1850126 0x2e4a4fdcb79030e) (w 0x26bc04349fd868e 0xd6c6d68880810f 0x263c657450b8a16 0x32a41664a1986ae)) (q (w 0xbfc3078ba31b86 0xf3c0f14a1b810e 0x286c34a849e83c7 0xf3e04382ff18b6) (w 0x2bd224fc2491361 0x286a50fc08705fe 0xdac1c581dd093e 0x21c17f8415143e))) (q (q (w 0xbec17f868c9497 0x292c20a8257010e 0x1a3650f83ce84af 0x292c17d841504ae) (w 0x98c3314257810e 0x12c0fd83a50d42 0xcf41948327031e 0x8fc29c858f16a2)) (q (w 0x2ee42dd823b0486 0x1a141d986c1139a 0x26ac55789ad0d02 0x1c421c80871552) (w 0x308c1e789b083f7 0x8fe04382ff18f6 0x2072121c68d1361 0x1df441387c1024e)))))))) (q (q (q (q (q (q (w 0xda412b8139103e 0x89456385ab09b6 0x8246ca801d1436 0x7743078ba30466) (w 0x21c11f82ff05ea 0x2e240e489b90486 0x2e8c11982091b2a 0xbfc17a81dd0c1e)) (q (w 0x90c1ab823f010e 0x81c26683f2824f 0x2b1c09385b10b16 0x286c00e8cc3044a) (w 0x77411982091b2a 0x8fc12182f506ae 0x21c17f860f1746 0xbfc4e38dd6824f))) (q (q (w 0xbec4d885af024e 0x2f345a841c9810e 0x2e8c6428bbd1792 0x35ac17d82ff0c1e) (w 0x2c1404389b10392 0xbfc51982d1016a 0x4fc50d41c9810e 0x6f404382ff1ad6)) (q (w 0x18720eec9b10392 0x16bc0ee872f18aa 0xbfc09381c91362 0x30b44b541c9810e) (w 0x81e06c8de683bb 0x109406789e30a1d 0x21c17f8dd7034e 0x224a104c12704ae)))) (q (q (q (w 0x7ec08c81230a7e 0x220c09388af0ab6 0x30f412b8071040e 0x1c410388830412) (w 0x1e2442688a70f9e 0xea20fdc257010e 0x28fc631877709ee 0xbfc3078ba308c6)) (q (w 0x82429681c9010e 0x35c3d9420980e2 0xbfc6eb8b79084a 0x22240938257010e) (w 0x6f40c38a02844b 0x35ac6478a1b0722 0x21c17f813f044a 0x26c40e4800b000a))) (q (q (w 0xa94343872e844b 0x3ec55582cf05a2 0x8941038809027e 0x1404382ff0412) (w 0x95c4d881c90016 0x26c42d68071024e 0x4fe06c850a81f7 0x33c103c9530931)) (q (w 0x21c37f891512b6 0x81e10380868413 0xf7c2ad88db1141 0x1c7412c8d8f0c42) (w 0x5b4342867f139a 0x8245358207019e 0xbfc07d8bbd027e 0x95c0fd8435010e))))) (q (q (q (q (w 0x30f207dc071024e 0x4fe04387330ab6 0x1e5c0fd84350f22 0x3ec4d885ad024e) (w 0x49c12b81dc81f7 0x136c60e87d6840f 0x1f74103896b027e 0x724093825701f6)) (q (w 0x286a07dc1fb086a 0x26c465581bd165a 0x21c17f80fb05ea 0x9440c4839081f7) (w 0x26c407d808705fe 0x141198a7281f7 0x13d45e589b0824f 0x5c41c881271466))) (q (q (w 0xbfc3078ba301f6 0x1e9c0e4800b010e 0x3ee20283f0810f 0x229c45585a7123d) (w 0x4fe55285da824f 0x7263d580d51069 0x22b417280d50929 0x7ee41b87cf0f5a)) (q (w 0x13609d804d02bd 0x25d2103c22702b1 0x48c2144209830e 0x119c14185de844b) (w 0x8ce029813a844f 0x228211fc3df14c1 0x29fc0a54243989a 0x95e20a88931152)))) (q (q (q (w 0x2c8a17dc29114a9 0xbfe4d788ad11d6 0x1f6a075c0eb10dd 0x1d5441743699382) (w 0x1f5465b87da879f 0x18fc4ff838a87e3 0xfc649483f087e7 0x8a6143822914c5)) (q (w 0x25c221cc2d70edd 0x13d644f84cd85be 0x13de3e382450ef1 0x2fa0eec1dd0f9d) (w 0x1340ac40bf81da 0x142e5bc817e809b 0x2352287c3431511 0xca4195834304d2))) (q (q (w 0xb84043802a8657 0x2cc0cd85de85c3 0xfbc24c84d30c8a 0x9de13b84631526) (w 0xe1c1fd83950ca9 0x16c61e58d388b17 0xc94023820f0749 0x32ec1704655864e)) (q (w 0x93c5e74663894e 0x348422046858496 0x442343c17106c2 0x186e1b080c30c36) (w 0x178416a831307e1 0x2b4c5f48bed0402 0x16bc03c8c19037e 0x2a7c2d6861b0d96)))))) (q (q (q (q (q (w 0x1a143e98a3506c2 0x5c40d28687006e 0x69434286871b32 0x25fc28c8a00834b) (w 0x1f742d687d70e4a 0x5c42a087cf0403 0x2fea1f8c1a5067a 0x15043e78079073a)) (q (w 0xde43a2439d82e2 0x10ac3e387dd0402 0x16b43eb839d0136 0xdc0d287cf07e2) (w 0x6960b886850a82 0x1102100c38f0881 0x12b43e5439d86aa 0xe740b8820087e3))) (q (q (w 0x80412884408403 0xd441a98bce8403 0xd4e1288541071e 0x69610081a70349) (w 0x1d14500851b0f9d 0x33c15e837b06ee 0xcc4bf866f021e 0x1f0c36584c7098a)) (q (w 0x9741398279053e 0x3243e38a3502e2 0x1f340a587d6834f 0xcd419b81f3026a) (w 0xd4c51a8c13034e 0x16b43eb87dd02e2 0x8040d28d89153e 0x33c466685a4834f)))) (q (q (q (w 0x2f3c0fe8065045a 0x5c454f81a70d0a 0x69e0d28d890b5a 0xb2116c0c31239) (w 0x26f447e81f3184e 0x344c3ea82a514ca 0x6ac29885af17d2 0xd4c51a85ad0fae)) (q (w 0xcc1da42739b12 0x33c436582a580f2 0x2a7c1398685179e 0x8040d28d89034e) (w 0xfc43cc41a582e2 0x9ce05a828c834f 0x233a0d3c1a70fb5 0xd4e435883f13ce))) (q (q (w 0x161a1cec3df0631 0x2f021f8c3b10a46 0xaa408844ad8b1e 0x17e40f642a9822a) (w 0x28d44cc840e8b4b 0x339448289f0881f 0x1a0c33786810d82 0x1a1e03a8a4c8c37)) (q (w 0x2262346cd751069 0x227c44d888107e2 0x1cbe50280008dff 0x15fa3aac3c30dc9) (w 0x153a1fcc3f90802 0x165a0edc1db03aa 0x1a542d28d1d054e 0x117424c42a7850e))))) (q (q (q (q (w 0x215429188528b2f 0x1df6604883e8b4b 0x25f23e0c4a70fb5 0x202601587c112e6) (w 0x202441b89730f9d 0x97449983390232 0xca2404c02b05aa 0x1bf41db481d952a)) (q (w 0x209e2318c6e903f 0x361a153c229054d 0xd445ba490586a2 0xf560f783d486a3) (w 0x247622681230629 0x2e3a48fc4db12dd 0x2212494c8a90b4e 0x14d444a88b9193e))) (q (q (w 0x5d43ed48858a76 0x23a447949338f72 0x1c639495392e2 0xbde17b8d7892df) (w 0xe12241c4830221 0x291454380bb016e 0x9744ee40b784fe 0x25ac2db8412870b)) (q (w 0x184c2814973948e 0x111455d450395a2 0xbac30a81ca9333 0x1ccc3ee41cb85d2) (w 0x194e53c8652935b 0x267e38e899f070d 0x2ebc2ec846714f1 0x35447949b98bf2)))) (q (q (w 0x26e64dc8286937b 0x3a09fc13f0c3d 0x229a4e0c36306ce 0x325c40149c78b5e) (w 0xf5a4eec18f0326 0x1d4c40043d78c9a 0x1b643b785c71003 0x1ce42c78bb10b02)) (w 0x51c2618675100a 0x9e78686 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133605495619799),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(14,1139516821147566234),(19,1094477526070321287),(20,14429577351),(21,14362787926),(22,576519582752784426),(30,9150620989088540393569),(38,66498963705999737239011474),(39,6494024117452704669832),(42,1053962723422060682),(47,7453250302387439124619),(49,7121222423158688219275),(52,931042139757982528364947710013),(55,1035949424961577160),(61,1121499123834839191),(62,68726658179120),(63,117659959230615),(66,1056798),(67,1581239),(68,16241279009),(70,4722776342873476685838),(85,309521584070553912365539541018),(86,990895282853142668),(88,954879131560116373),(91,8966135553199758074039),(92,133605830647955),(95,64987511238522682488291475),(98,64383048328715367900954771),(108,2744448),(116,118477903405421912725274630),(117,136352327729185),(125,128657491894475),(126,1657384043413250121),(127,202318528970829),(132,64986515114354248252702858),(146,73148498570861897797746822),(147,73148646198809851159380006),(149,222849156487367540645478612998),(158,8929061902373466005673),(159,75264635376620903280885911),(161,68727262249020),(163,68727262240828),(164,698128313134342166),(165,576520133112717354),(166,9187320822455002652810),(168,576477796478664718),(177,118210789040281),(180,1288047087694594070),(181,1288047087694594062),(182,1288047087694561294),(183,1288046537603203086),(185,14362001441),(191,10201727009),(192,1558296054712582170),(193,9664208929),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,99515601338502),(210,842269347316768798),(211,136353804386334),(216,194621209362531),(220,1324087979945549830),(221,1324114368224616454),(224,1121499123834757255),(225,15436898479),(228,8043600154838469697559),(229,4237642504136567911243672284544500533815615522),(230,1089987120515678387),(231,1035927981128999046),(237,1612345298024603689),(238,9298140868242493931550),(241,15637995687),(244,126454038577185),(246,16712106153),(252,1342104577746755594),(253,9150404799263593463858),(255,76472970648196653763477643),(256,842269347787448353),(259,623988277804297955955711361172),(260,106114617548953),(261,1053944578930204810),(262,240188176272882659873069162527),(267,1089990971021230278),(269,1558296054712647754),(272,13208620921142909927527),(274,12765628834200420835359),(275,1094498968694907027),(276,1139547611231649965),(277,12987084341976316379168),(278,6936818032816308773004),(279,203417369329699),(281,981886983751221391),(287,32342123351440352746921998),(289,1135035763588563019),(291,111829881547431942942285874),(299,1135035763588333610),(300,1585320401322639377),(301,12885770304),(307,2028404386284037923462673126735878),(311,11289920813158069854226),(312,73450582465323217091780786),(313,1089973376620322967),(314,828762948898177171),(315,1094503916833038551),(318,12618090917005437362198),(320,1094498968694874259),(322,837769598330101906),(323,1139547611231649980),(324,1089971177462849682),(325,1089973376486105234),(326,1089973376620322962),(327,121510397894811),(330,921139219441970303187357958226),(334,126034796609696959604080660),(338,53199193202680188764299399),(339,139104933011676),(340,815239503753166984),(348,1121530461124231337),(353,1540278906820018198),(354,9187568539678109270162),(355,139104060408001),(357,6936818045462168944774),(368,14362820694),(375,2028399433919380983149711151349784),(377,2434136759790973803798492227059736),(378,1121499123901980838),(379,6752323570481449058440),(381,282270278373169389826809610246),(382,2535600812172505880590685340917794),(383,113648177664769181986226272),(389,9187505471138766872729),(394,1558295504352788506),(395,74960522106096258303393944),(396,183623811153934),(405,777502515926371432365142917146),(422,307039355139028688265558687778),(424,1094480824873951402),(425,6490985162157264901185089604812832),(429,183623811121166),(436,1116998272918429726),(446,1441187618913452080),(448,1441187618913386528),(450,13651396827605965365330),(451,183623811153990),(459,2332724718724998253256490438705158),(462,1504261105521393678),(464,126458670014677),(466,32040223802813787805122570),(467,1139547609620979900),(474,6494033124651959435400),(475,183623408467982),(477,9298280542513173004488),(482,37783211921949166198521888),(487,9150449853955188408377),(489,2312442301262406305528384630046738),(490,128102769434758),(491,563003285842821152),(498,12765628834200420605963),(499,500916249595990120877827675837286534676546),(502,8929287110393857392779),(504,13208413755560050876503),(505,911200341589567198147782901840),(508,1630361895557537869),(515,2951812335760220307470),(518,869297544232247449),(519,73148646144801838861910042),(521,563009333223759931),(522,2064513),(523,1121502422503882782),(525,626472924439766858985140256943),(529,117660093448297),(530,576478346570022926),(531,1139547610627408053),(532,1558304301049856026),(540,123616354697175890575892514),(541,12765664871794137030682),(544,12886147105),(545,1657391190574424112),(554,12470404365078758055954),(555,12470512451469814947858),(556,12470512453668838203410),(565,8929260079450714431688),(566,856725237389530740534217719834),(567,73148646149317537614151818),(577,7859263322892843270280),(578,309520072249192106574746091552),(580,100957333674372041076719688),(586,576491542320398358),(591,12953460909),(598,1657393389530579024),(600,15052993577441145929753),(608,4612231017761222754369),(609,3539072),(610,3440768),(611,3408000),(612,3506304),(613,108207347222540873015803968),(614,96718677800160054364004384),(619,986403780672307293),(629,15052975560844552863820),(632,1139536064883155144),(634,6490985157319089344654892337651744),(635,105562780344350),(637,128657490796574),(638,544971292731113504),(639,70375254491168),(640,12323542053800389460038),(641,316950433453469272569593430048),(642,247607352588871973286095110160),(643,193520556802080),(644,11693206324639258850398830625206598190873434079250),(645,106115019964449),(646,1558304301117038618),(647,316950432973831394360954322976),(648,1504258906229702670),(649,450656116691009473866453155854),(650,576478346570055697),(655,3473536),(656,837753100084658209),(658,194620672491619),(659,194621209395299),(660,100957481266341228285886534),(662,15705358563),(663,139104932905173),(664,1859759),(671,1094502817254269082),(672,869290946692645017),(681,13355960682153648021546),(683,12550758539),(684,1094498968963309715),(690,13208413748962376736809),(693,297137347494716228791800496162),(695,136904701386921),(696,15052993577441884209218),(698,128108541313192),(700,15369502753),(701,76170960747855221330026544),(702,1179729),(707,1612355193965133894),(708,15906463915),(709,6774587281134563412350251209130054),(715,133605092925590),(717,14429634631),(718,4722848424660730306640),(719,1012735900393173226457181380626),(720,37783396411922745173442591),(722,8634112156672665083962),(723,1053968764360220768),(724,130307833036972),(728,123315045759643546173546562),(740,517286689366230118061172669833153459150879),(741,104580717454782197068726298),(745,117570471193471488694116358),(750,916142128071627735384957280306),(756,138555109343356),(758,1837523629186359362),(759,623996742166607659126263726214),(761,13724918087124272185396),(762,7627107077052457967525339045756980),(763,13724936103172250435636),(766,576493191252230170),(767,576478346570055702),(769,1035928528602734689),(770,1139547610627449013),(771,1135043461982863540),(772,76473708765685620539818156),(773,1135041812513849524),(774,1135043461982617780),(781,710635919714376543991970873366),(785,2028404388097574244853803695472671),(788,282280555164973319511150526504),(789,108202882727659721464569926),(791,8929174493463661822102),(792,8080642294215360282803),(793,1693419988130259000),(794,576511335945879578),(795,1693488158186725432),(797,282280555275775397087943393303),(802,98416425255046),(803,183624683593798),(804,563016481593196636),(807,8412584594056007590023),(809,614091709883496945490031198354),(810,6368939089060312379133258705018920),(812,126454038577239),(813,563016481056235612),(814,14351864145614343323654),(815,1094495120404177043),(816,14499438098204019736582),(817,8966104010404878295137),(818,14315123789751604543522),(819,8412584595705812050080),(820,14942159955973048975366),(821,15089733908562725388294),(822,15089887040847405711394),(823,3449143),(824,38689611084711763198214176),(825,3514655),(826,3547451),(827,100059920646177),(828,1504258906900848654),(829,136905506594969),(831,3383583),(834,810745251450986526),(835,16617195862012035563948715911994793994),(836,1032515439619671655611281924127),(837,14499591230488700059682),(838,8043618185727237677083),(839,106115489980561),(840,14499591248083033849922),(841,3187015),(842,139104933011640),(843,106114214789273),(846,3186987),(847,13208837113166275862626),(849,19949416044135956002979846),(850,8633652740031106474010),(851,126458199736422),(852,9298276039460415529135),(853,9150409315508007469153),(855,8681324441756734285428465414176794),(856,3219787),(857,3383607),(859,6899915547366716153995),(860,117570471175457090184601610),(861,3547447),(863,3383611),(864,3416379),(865,986391134678147211),(866,3121467),(868,307039355139028687715802873890),(869,80273610948638),(872,16617317549041412627748213487919570978),(873,139102919475354),(874,138553095594014),(875,3547457),(876,562985691509047338),(877,2028448957264014187361744988487686),(878,14647165200672710262850),(879,1630361895557636173),(880,3318099),(881,14942313105852063088706),(882,15052993570294320398402),(883,108211921663782136115421222),(884,76473524199153047258488986),(885,12953460905),(886,139104597278893),(887,8929215044004330766411),(888,1089951383434608754),(889,136904767873081),(890,3813882065300745560858799776979027927192846367),(891,13577938674006167920670),(892,139104597278913),(893,30575955900950688850275705920032079903),(894,3514703),(895,886440030163260558108099764314),(896,139102919016531),(898,1116972981198831736),(900,968361891083739272),(901,3514711),(903,1053922586415644778),(904,3383643),(905,1292583126337929242),(906,3514715),(909,120410953146515),(911,4612167956920005001248),(912,3023201),(913,576493741612089370),(914,3408064),(917,8929070911221921120426),(918,70726772624412777812230184),(919,1094496219915960474),(920,6936669410179979288716),(921,68726658236496),(922,1094503916765896843),(923,3416427),(924,3481963),(925,6752269527285920612497),(926,1026941125121343642),(927,136355885326525),(929,297135835747199956538173702168),(930,68726658039856),(931,4722884455657577693222),(932,122408351372412926619615298),(933,9150639008432972570679),(934,3449203),(938,15052993570294320390210),(940,3449209),(941,9298276039463033012434),(942,11806479192865622130736),(943,576524531696156754),(945,1135013219238289532),(946,10551929453568162258970),(948,14020088512500852293692),(949,864774695634083871),(950,8117432186374928293921),(951,15089887047994768236578),(952,9150688562879261024410),(953,576529479565672540),(954,1121502422705283232),(955,1053963273782313099),(957,14942407690241069121602),(958,8634112154473641828406),(961,563016481593065532),(962,4722884429266077171738),(965,68726657777681),(967,128108541304966),(973,824242854582894678),(974,684627416971264024),(979,231),(980,199027308986435),(983,227),(987,576513531009253398),(991,38688983926947801253593119),(992,136345952116766),(996,544988887400448032),(1007,10551929453568162258958),(1008,282280555275775397087943393298),(1010,819735405792378934),(1012,837749804301860922),(1014,864771402066083904),(1015,846853145309220564801958363154),(1016,963869287847886934),(1018,981883686357368922),(1020,1035933474257379361),(1022,7822338331537795268742),(1024,8275540068723298185325440213147700),(1026,3473533),(1028,5030567476868768044844968771207200),(1030,68726658187306),(1032,1135006073687965820),(1034,130306826453197),(1035,15503720512),(1037,9135121246392914320891094153031535434934031302662),(1038,316950433268979296791528030234),(1039,235850210787342),(1040,282280554205729115229634494482),(1041,102815814008966),(1042,139101174431889),(1043,1094495120403849351),(1045,73450766964291902170104012),(1046,297140974714950986839901093940),(1049,6491138615640113003696900110884896),(1059,7084207325725359611937),(1060,106115422830746),(1070,1630371791766110250),(1075,576496490458251296),(1078,1053962721878532243),(1081,7564079388915934544008),(1082,4722884455657577725994),(1085,1504320483108716558),(1090,1666464917665529957),(1091,139102919409851),(1096,905307647808536721),(1121,1116998272919207993),(1132,133605361377478),(1133,1657393389530579041),(1134,38689020838453094954303519),(1135,136904768495769),(1136,183624952004678),(1137,104581381609640741120475162),(1138,196819561537571),(1139,1116971880478679089),(1140,2629919),(1141,136354877743200),(1142,136354878128230),(1143,4722803382066446860314),(1144,576493741612023834),(1145,10551947470165694996502),(1146,708176663915671775896394014742),(1147,576478346570022929),(1148,3088705),(1149,837722313356206107),(1150,139102919286962),(1151,8486484160886587252763),(1152,10589007612394074669088),(1153,1031424380426772503),(1154,1094480824873951386),(1155,16926990841650492131713038),(1156,1035907085978312785),(1157,4722884429816101527578),(1158,3481959),(1159,68727262240860),(1160,12765561280206010277919),(1161,4722776342873476685846),(1162,3547423),(1163,455617247535904041732648722458),(1164,118210990121095),(1165,10551947470165694996494),(1166,104576326557677776622018591),(1167,16980418653),(1168,15200662096276409942048),(1169,1094477525801844870),(1170,282280554095039643588122443794),(1171,11437526296992653131814),(1172,109417084888105854285119562),(1173,7140032177226632102037444595818528),(1174,14020088512500382261301),(1175,118211527385238),(1176,10551974489564368805902),(1177,1116976278525190177),(1178,139104596893867),(1179,2629947),(1180,88520954478656),(1181,247617025508246573941046968386),(1182,1139547611231568050),(1183,316950432567998533234344591391),(1184,103912170848314),(1185,1026919683100868776),(1186,963850593868234838),(1187,103912170848286),(1188,3514721),(1189,3481935),(1190,576519582283071502),(1191,9335142475223409205418),(1192,85221144477754),(1193,309512515282083774287235506198),(1194,921139219441970303187357696050),(1195,1292566082363932698),(1196,103912171110458),(1197,1288047087694561297),(1198,869295894897623185),(1199,4612167954171158822938),(1200,1134987379708313724),(1201,80273610948704),(1202,963156038625489470806630326294),(1203,950361788171845811),(1204,27808651527885493341773846),(1205,576514084792041504),(1206,14020088509750865256508),(1207,8929061901823173116039),(1208,11806479192865622130720),(1209,38690238350586306730876960),(1210,106114617548960),(1211,1139516820342284448),(1212,990879888884989979),(1213,1040432131183337622),(1214,136353804632118),(1215,3416445),(1216,1116998272918749241),(1217,1504320478410629134),(1218,7121285487298574753916),(1219,8117288053044910629003),(1220,128655746220065),(1221,14315123807345938333762),(1222,7121280982050149761170),(1223,16980418748),(1224,11437373169657520209951),(1225,1116971880478400527),(1226,16309330098),(1227,1139516821147631770),(1228,950329897904922674),(1229,824241204979908742),(1230,1139547611231699122),(1231,194069171617862),(1232,12359895043470191624224),(1233,2535585955985303143781221217329166),(1234,968389380820852888),(1235,139104933011688),(1236,12282306727),(1237,333283966692048913),(1238,1134965936949428254),(1239,2031745),(1240,174),(1241,12953460881),(1242,1612355193964904486),(1243,614054529363309102598229131288),(1244,626472924476808984064419119286),(1245,1053905541636317214),(1246,86441553675610017862246425),(1247,136902151209129),(1248,1026926830597505171),(1249,118211795427475),(1250,16242270322),(1251,11744886880),(1252,16711983288),(1253,842274297670213779),(1254,3481969),(1255,1135043461982617789),(1256,1116994424628682904),(1257,12987084341976249245728),(1258,869298093518168209),(1259,247615514018863101733507317766),(1260,2028471242300489109506482273075206),(1261,3416435),(1262,199027308847139),(1263,1053944579265749130),(1264,8707705472689995358353),(1265,1049465171444301974),(1266,1121529913046376658),(1267,174245343485108734435913276080810254221346),(1268,76473708765686722736128212),(1269,837732759052410931),(1270,10551974489564368805905),(1271,37887460475501257330638496677514805384),(1272,11585073225236054728730),(1273,12765664862997775466522),(1274,139102986403949),(1275,1012654900665982928595003195398),(1276,8412701688746569187496),(1277,1026926830530420889),(1278,114852675792886373519155245),(1280,1711436585058926652),(1282,1094495120404332698),(1283,1657393389530382384),(1284,3449191),(1285,124807120380038),(1286,1116998273120706712),(1287,120410617782426),(1288,1103514961828012178),(1289,8634112159971199967296),(1290,52174511276858908223245567086349860904),(1291,136905574105288),(1292,9334921798841533825192),(1294,30225285546889652440727562),(1296,297137347494716231541116469282),(1297,576519582350270546),(1298,1135044011537268948),(1299,1094477526070509718),(1300,307044495029306073437113221154),(1301,1094477526070542490),(1302,869297544030929050),(1303,106115221528736),(1304,9150638968851158327395),(1306,1572993),(1307,133605361377430),(1308,133605831188693),(1309,1094498968963555482),(1310,8929070911222122463402),(1312,8154384215269987958920),(1313,1094495119531794579),(1315,562985691509030944),(1316,1139513521673158810),(1318,2028466291749516060052333485178886),(1319,1053963273782313164),(1320,1121530463070642386),(1322,282270278373146871828672757766),(1323,7505387856700126030729720984199195),(1324,1630371791766306890),(1325,106115490054297),(1326,119859653066785),(1327,106115422896282),(1330,134702725243050),(1331,68916704768357243251392650),(1333,183624952004622),(1334,9298276025712023183453),(1335,202317388120161),(1336,576496490189815840),(1338,86441553801713007995387935),(1340,851282596369686674),(1341,100616656593031),(1342,106115422945433),(1343,138554169466976),(1345,12987503193784427610144),(1346,14430027799),(1347,8966135553199758000274),(1349,1089975025887764626),(1350,3022976),(1351,1504258906900848714),(1352,4722911462409384624160),(1353,14430126215),(1355,56221766033155391399018632),(1356,136905573720217),(1357,106114684551225),(1358,1121498024188764299),(1360,126458267320520),(1361,11437526317883373985814),(1362,102266997989527),(1363,1932092074401251350),(1364,1288047087694594065),(1368,1094477525197996179),(1369,1139544861848600780),(1370,8296213655892576140887563882840074),(1371,123617277192009961460531234),(1373,576524531696025650),(1374,12507189738243388162054),(1375,13208332681419164295238),(1376,1121514516997619865),(1377,7018560560291902968519430714376214),(1378,145657470096019569166547312004427082432546),(1379,1139540462862344379),(1380,133605428519059),(1381,3383424),(1382,106115422871697),(1383,1135013218701246488),(1384,576496490458316832),(1386,14020088512500852416604),(1387,13355924648406880313355),(1388,106115489857593),(1389,626472622319213121990771024044),(1390,136902151053472),(1391,940873120095320660024565923891),(1392,8929066404872709161106),(1393,139104597278907),(1394,1666466560019808338),(1395,869298093920813089),(1398,576510785049116686),(1399,134706416558269),(1400,309517956149306867213540851746),(1402,139104932528309),(1403,1630371791766306907),(1404,1396214294534086678),(1405,14429634643),(1406,16711614581),(1410,828762946549137542),(1413,13873608934620693921833),(1418,307039356319764441765379637314),(1419,916177787583101432530488442964),(1421,1026926830597505163),(1424,120960977658003),(1426,8929215044004330766538),(1427,16617195862012337758510131421869432850),(1431,11806479192865622065184),(1433,8929066404873044705419),(1434,1089998118048161993),(1435,14429085719),(1437,222849156487367542845105913871),(1438,106115422879904),(1440,73148646153823890047664332),(1442,125359158419656),(1447,123615100291544634567647238),(1449,16711065657),(1450,114857139918467956908458041),(1451,8929061901822569136274),(1452,1026919682631098536),(1455,12618090908207934595091),(1456,11806479223652350337056),(1457,114859759342597481028821024),(1458,1121502421899804825),(1459,122407096840658888262115334),(1460,96718788228419618550841369),(1461,102816485294234),(1462,7121262966551994310710),(1463,120409141239978),(1465,120960977551507),(1467,869287647553724561),(1468,12953493657),(1469,869294795520090166),(1470,1094478076094660755),(1472,235301998436383),(1473,869298644146520118),(1474,601707171482019217629267410998),(1475,1121529913046163637),(1476,103366643761299),(1477,869296444452053046),(1480,8966135548799832473746),(1482,120410952876179),(1483,1094498968963571890),(1484,1094498968963571893),(1485,73450582456316567458594962),(1486,7896075758342134489233),(1489,15369437304),(1491,11437499272096421175334),(1492,29922832695026112912244742),(1495,1139547611231699154),(1496,11585118260682304167978),(1499,1504261105521393734),(1501,12886081569),(1502,235),(1503,65891032380411818996760648),(1508,8412584591307564245127),(1511,98967590600734),(1512,837768498281513018),(1513,55012618834602977764950150),(1514,6936818041062713081990),(1516,864790096045736000),(1517,824256600088977543),(1518,9298276039463032791218),(1519,1035945574924869696),(1522,995415378779332754),(1523,76473560948512811589664939),(1524,1139544861848338604),(1525,1139544861848338603),(1527,833262149740863630),(1528,134156727500975),(1529,1117012564556652634),(1531,133605092409491),(1534,968374537145409671),(1535,73146948904731627220058258),(1537,846779545893945483),(1542,247615514129579596624601300998),(1543,9334921798841600958624),(1545,128651249950750),(1546,968389380820631698),(1547,788210208870621214),(1548,788223404620783751),(1549,120960977551499),(1550,129207382007947),(1552,139102919286954),(1553,1139516821147680944),(1558,1135026959375114270),(1560,15369650290),(1561,127555697836062),(1562,7416487440071770906766),(1564,1116992773347270710),(1567,83571004670039),(1568,16644243543),(1569,16644751512),(1570,83571004678174),(1572,73147945024407458219982998),(1573,134704335896755),(1577,96215388463134),(1579,128108541436114),(1580,128657222991978),(1581,1139516820946280621),(1583,792729752825061391),(1584,106115557031966),(1587,136902151200921),(1588,828761847977156744),(1589,106114214731921),(1590,9298276039463032750258),(1591,118211594018951),(1592,990912328639283375),(1594,15772074038),(1595,13208386729564038815782),(1600,1135033558256771143),(1603,1135043460975263849),(1604,869295894427861022),(1605,1117025763930816617),(1606,1117021365884239977),(1607,8486371567602402451558),(1608,1116991675178483832),(1611,1630361895557619754),(1612,12987070831177366765585),(1613,968375087236792473),(1614,76171477315281164759933111),(1616,1135043461781430389),(1618,124806650757288),(1619,8412557571359201657000),(1624,30225396254380090508771338),(1625,1121502422705234089),(1626,15705333935),(1627,13872528070710125191224),(1628,1099011914909573335),(1629,133605361377415),(1630,1012654900665982928595003260938),(1631,120960977551547),(1633,1094478076094898346),(1635,1094477526137757831),(1636,68915671629080378624761991),(1640,1139544858761224364),(1642,968374535332282392),(1645,120410617364555),(1649,2535600814892404561326058544365602),(1650,11437499272096421175318),(1654,810742502202212376),(1655,1053941280395296874),(1656,846779546028318867),(1658,8486484121854260568154),(1659,119853948862539),(1660,1139516821147631786),(1663,98967590600800),(1665,1035926881885814886),(1667,1630433370859986986),(1669,1094495120404390089),(1670,1819518574713471015),(1672,11437373169657520111647),(1673,1139544311555645621),(1674,6124994650490130194503),(1675,126449676247070),(1677,54408192786748712834834463),(1678,2040037),(1679,9150454359204419666040),(1680,869298093920878737),(1685,120409476784298),(1686,6863017558368784269427),(1691,139102986346675),(1692,123315045737123898500644930),(1693,2434178864865468816027776591470626),(1695,123617129618052973334986786),(1698,252569993078367505851036745734),(1699,1914089222441812010),(1700,869298643475431520),(1701,309521583849215504777226813474),(1702,8043744286519219970071),(1706,309514329630138465305336471574),(1710,9335043388333549109393),(1715,20771215915288153484462606280588328994),(1716,20771215915288153484462613428554760226),(1718,792729753094307879),(1719,767576023550124882096065527823),(1720,1103507265045233832),(1723,8080633258976679764108),(1726,2434178864865653283477311055216692),(1728,7674566190327676362888),(1730,1612345298024849446),(1734,111829881506892948957519927),(1735,9298212975316300472413),(1742,931005871429762087546587136056),(1745,1139544861848379573),(1746,869298093987930257),(1749,83569393803297),(1751,9150566947541339070491),(1752,1116994972370608186),(1754,139104932520117),(1759,136902151053457),(1762,106115221528721),(1764,981890834323800154),(1767,9298140900131283918875),(1768,12953428113),(1769,1103514962096447634),(1783,1035945572240924774),(1790,138552827412601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf2400c76f1001 0x97c4b8872302c2 0x130c35d86d705ae 0x35f42de49ff8686) (w 0x160436c89e70b8e 0x201439c89cd1762 0x51c23e84c30cea 0x163c20983ff0686)) (q (w 0x171c1e48ac48b8f 0x1d142de82db07fe 0x1b5c40289cd0eba 0xd0c0a3847d0986) (w 0x1b921e4c58f0826 0x11f445e887f0796 0x163c2098343028e 0x148c2b545bd90b2))) (q (q (w 0x1ce42de839b0dbe 0x20043b78413100a 0x8f442c864b0b1e 0xe6e45e82411016) (w 0x1dbc1cd85ed0e65 0x22f443f880b0792 0xd0c0a3847d0c96 0x2164467858f0826)) (q (w 0xe6c4ff87da8737 0x330a1cdc8590c96 0xf7c4d545bd86c2 0x5e442c889f0246) (w 0x14c3ca8a2b140a 0xa04382805700ee 0x1f6c29688cf10de 0x8fa140c8d3010e)))) (q (q (q (w 0x2164222889f02f2 0x31bc41387db0f2a 0x1ac1408079004e 0x233c469808710de) (w 0x1e540bc8a70804f 0x2fbc11d89430496 0x21bc51a88bf0472 0x8fe16a829f0fb6)) (q (w 0x28d40bc824514e1 0x27ba140c7db10de 0xa043ca80331482 0x283448c85970752) (w 0x277c105821d043e 0xb4451382d5047e 0x140e280f717fa 0x22b210ec087117e))) (q (q (w 0x87e0438a350d56 0x87c10e8237004d 0x64c2c040278b86 0x111c511421d831e) (w 0x27ec199423f89c6 0x4d452f428186aa 0x111e19e8ad88667 0x13244a489d30961)) (q (w 0x17fc05283148b8f 0x192e2648715023a 0xf6426d89a10631 0x133a26cc4d909a6) (w 0x19fc1ec871d1506 0x136408c816b080e 0x16262c4863e89b3 0x2b8419d807b0079))))) (q (q (q (q (w 0x2240a446ab8b5e 0x2c10186ab0cae 0x195c0678829000a 0x53462141498fb2) (w 0x2d454580f701de 0x46419d83390c8a 0x53632b80cf0bfe 0x6c421883ad176d)) (q (w 0x1974393802d1316 0x137c5b384dd097e 0x21f4403889d023a 0x132437e88cd1172) (w 0x101404b41b18cae 0x135404bc3f50816 0x10408c80210362 0x1e4c21280750bfe))) (q (q (w 0x33c044865711ee 0x21b40d843f589b6 0x141c03a83f50de2 0x17fc212871d0082) (w 0x7cc11882371596 0x33c0448829029a 0x16b40a487d90cae 0xb3a0a4c8ab1052)) (q (w 0x374561414d860a 0x12441ad41b1889e 0x192c33543f5886a 0xf7c1ce807300ea) (w 0x2edc3aa851f1296 0x21f4403851f1296 0x25ac26f84791172 0x271446686570112)))) (q (q (q (w 0x7cc11c44058fb2 0x113e4fb84b08817 0x1d0c1e5862b01f9 0x1f6403a8169089e) (w 0xf641f184d50232 0xeac470835b0c8e 0x282445c887d100e 0x252c5658741098a)) (q (w 0x136c26486730a3e 0x22432b896b08f2 0x231c3078405113a 0x1b7c2a38a6e86b7) (w 0x1f622a3c5910c8e 0xf0c4c5862b92ca 0x22445c887d100e 0x52442b80cf08f2))) (q (q (w 0x4642ff87d88d57 0x1aac47083d909aa 0x22341ad849d019e 0x16bc463854709b6) (w 0x23344148405113a 0x252c39c808912d6 0x195c56587410a3e 0x122c3778a8e86b7)) (q (w 0x16bc463852f06b6 0x136c28f894b1052 0x227432b808912d6 0x116c4f4435b880a) (w 0x163445d83d9099e 0x52431588568d57 0x23841d5849d019e 0x151c537898b0d56)))))) (q (q (q (q (q (w 0x21f440388c71916 0x252c56587411172 0x11e426d851f0e72 0x12cc202889d12d6) (w 0x195c46984a7111a 0x233441485af0112 0xa64568414986b6 0xa663b78ab7028e)) (q (w 0x28941d1848118e1 0x227426d88290c32 0x1ccc4b5855b080a 0x195c466814911aa) (w 0x16bc64540898112 0x52446a87330112 0x10d44e28829119a 0xb440e286028113))) (q (q (w 0x71c30141498b5e 0xc7c24a41c7838a 0xdcc51a85ff15a2 0x22604488aa86b7) (w 0x295a202c087102d 0x111426a848187b2 0x51a2a3c6d309f2 0x3645db46198bc6)) (q (w 0x185c1bd85c081b3 0xd0c5aa89708c57 0x1bbe2918af68d57 0x1bc6038898312b5) (w 0x129428e8c0d070d 0x1c2c37e83b10586 0x29c2e847558992 0x137426f898a8ebb)))) (q (q (q (w 0x1f666d587ac8f27 0x346a402cb970111 0x18f4403c2ab04aa 0x13e41b58825071e) (w 0x201c1c7481782e2 0x1e64403c171071a 0x20963d687d90f4a 0x181c22e8ac91829)) (q (w 0xd8c6768dbf139e 0x205c043882506ce 0x1eb43ec87a50f32 0xd8c6df8cec8c0f) (w 0x181c40383670e7e 0x1eb43ec87a50f32 0x2d413d898c8c0f 0x21c23184990bb6))) (q (q (w 0x9cc5ca828c84f7 0x33c16a849484e7 0x11940638499055e 0x31c4cc8c14818f) (w 0x2243d1826904e6 0x26644d240c78f42 0x31c09a833704ba 0x193413d80890bc6)) (q (w 0x21c3dc87ad0f76 0x181c3d68799102e 0x1dd43ec87a502e2 0x31e3ec87a502e2) (w 0x5c46df8d1b071d 0x1e6404380c7062e 0x1eb43ec87a502e2 0x242c0b08494818f))))) (q (q (q (q (w 0x2a9424c427384d2 0x9cc04484630bb6 0x1e8c19e879905aa 0xe4404387a106aa) (w 0xd9c1b18ced04aa 0x1eec3268607018e 0x1e940b88799102e 0x31e0bf87ad0fb2)) (q (w 0x242c3dd86890111 0x48c573833d06d6 0x31c3d584c70f32 0x21c3d686570f42) (w 0x31e3cf87d90f4a 0x30e212acadb17d1 0x144c0d38273920e 0x1ac11b833504ba))) (q (q (w 0xef213dc1710056 0x2b1c01885a9073e 0xcc405c8271033e 0x2e66898a1906ae) (w 0x67e01582730a25 0x37ba138c0710efd 0x1d5c4c98651196e 0x67c13889910d66)) (q (w 0x69c04381710056 0x248c01883bd186a 0x1fc05c899704ba 0x2614043838f05aa) (w 0x2fa42fc85e10c4a 0x344c50c81eb03be 0x8e410183570716 0x28642fc81df04f6)))) (q (q (q (w 0xb54312898517d2 0xd5c2d6838f0716 0x21c2d785311a26 0xa1c1478bae80ff) (w 0x33c451683351012 0x21c298807f03fa 0xd5c1c781710716 0xd443008be680ff)) (q (w 0x1fc12682491432 0xd5c668407f86ae 0x2e41188a648173 0x95205cc24d1432) (w 0xe2c20d8a3d040a 0x1fc1ab80870172 0x2e40fe894e8173 0x1fe4d8808700fe))) (q (q (w 0x1eb205cc657106d 0x195c449419f8cae 0x1cac0a08286834f 0x26bc1ab801d084e) (w 0x7651a8087082a 0x2220efc5431ae1 0x195c42641eb8bbe 0x99e13383248407)) (q (w 0x26f2139c65719fd 0x28d406a81230c36 0xa363008da284f7 0x924659842704e5) (w 0xa3e51a89af1362 0x170c13d841b0405 0x28d404380b91362 0x19bc57c893c84f7))))))) (q (q (q (q (q (q (w 0x26f44b48683088a 0x24d426d801d0406 0x9ec04485f9050e 0x9cc05c819f01aa) (w 0xc2416a8cb3010e 0x5c44d7838b0622 0x28d44d8828f071e 0x26c40fe801c84f7)) (q (w 0x173c2228c70803b 0x9a467286b513b6 0x18fc04485e10b46 0x80c27c82290c7a) (w 0xc440cf80d5003a 0x9cc4bb8c5b05aa 0x9ec05c81a70c0a 0x26bc4d88cb3010e))) (q (q (w 0x26c42d68085146a 0x7620a8a3506d6 0x74467894d113d 0x32e43188770810b) (w 0x288c3c988ac8173 0xeb432e8497088a 0x21406c80750756 0x232440588bd10fe)) (q (w 0x227c46783df0c96 0x22b2042c01d0b5a 0x14c405c8085086a 0x10cc2178686810b) (w 0x16743df84250173 0x202c45e889f07be 0x67e00e83b1119e 0x1d6c2648445154d)))) (q (q (q (w 0x67c51d8c21003a 0x21444780e50762 0x21045b5833b1192 0x14c401f83391456) (w 0x347a042c7db0b5a 0x67e0b880eb0a82 0x67c499835510dd 0x1092042c339010a)) (q (w 0x7426186bb1ade 0x8e403c88e6833f 0xbc24e41a78476 0x33c072888f034e) (w 0x74433823b033e 0x97442087db067a 0xbe51583390676 0xd743ca8c191921))) (q (q (w 0x2dac437802f02f2 0xce41aa87db0672 0xbe19d80851246 0x32444338a7b1265) (w 0x69c19e82390446 0x74043886f038a 0x1e540bc8866810b 0x69c3ed808500f2)) (q (w 0xa8404381c510de 0x1c017833d1516 0x223a042c339003a 0x2f432282470932) (w 0x22446480850e0a 0x974262874d005e 0x15444f4179803a 0x1c1405e88cf02f2))))) (q (q (q (q (w 0x2cca05ec5ad010a 0xbc04280bd043e 0x1b7455f80d8805f 0x7e435186a10766) (w 0x131450483df005a 0xbc19d4085803a 0x2f65588088805f 0x21aa0bccbf70111)) (q (w 0x2b7a0cfc8710c32 0x2b2c39186350ec2 0x25d43b541a7803a 0x8040bf420382e2) (w 0x87e1288b648403 0x1702123c01d0991 0xaa139c01d151a 0xc9a13dc2e1016e))) (q (q (w 0x6c2143c1230686 0xb5c32a41b1823a 0x256a147c1d704d2 0xabe00e84371202) (w 0x2bd202fc07700bd 0x31143ed43178612 0x1056231808886a3 0x222145c5c30515)) (q (w 0x175c044441b8bb2 0x118e2ed80888867 0x182a264c52b0111 0x248c04445138b86) (w 0xe0e00e83828a57 0x11c2144c5c30511 0x17e404444718b86 0x175e00e86168b47)))) (q (q (q (w 0x22222ec45d0111 0x11a4044446188c2 0x119e233808888d3 0x16fa2eac5d50111) (w 0x742dd45bf803a 0x176600e862c8b77 0x222115c01d0455 0x17ec044427f84fe)) (q (w 0xa0e14180888bb7 0x17021bfc01d06fd 0x7421245c1803a 0x177e5028088884b) (w 0x12522fcc75b0111 0x170c10b4495803a 0x17ee00e87be842f 0x130a300c01d1595))) (q (q (w 0x7426244c3803a 0x131e00e84c6898b 0x288a28fc01d0a3d 0x742fe4605803a) (w 0x181e51c80888bfb 0x2cd22ffc01d0bfd 0x2364044460b8b86 0x186e2e18b408c2f)) (q (w 0x222316c5c31649 0x1ba404446319486 0x194600e8b688c9b 0x22232bcac90111) (w 0x2e6404446839736 0x1a262e18b568d0f 0x2221ddc5c30775 0x170c59946a1970e)))))) (q (q (q (q (q (w 0x1ad65c280888d67 0x1d1a374c5c315dd 0x2df4044473f803a 0x1d6e2e18bfe8e8f) (w 0x2223afc01d0ebd 0x2674044476b97ba 0x1dd65f880888ee3 0x2223cacc9d0111)) (q (w 0x32ec044479f98da 0x1f6665c80888f7f 0x3282403c01d12d5 0x331c04448098b86) (w 0x20966618088902f 0x1dca304c5c30c11 0x2e440444773803a 0x1c8e00e8722904f))) (q (q (w 0x22229fc53f0111 0x28dc04448299a16 0x21b600e8aec90af 0x219a37dc01d0df5) (w 0x1a540444867803a 0x21f654380888d2b 0x14522fac01d0be9 0x7443a4515803a)) (q (w 0x21fe00e88dc90eb 0x23c2446c01d11dd 0x746ce488f803a 0x22ae00e890a913b) (w 0x24aa45cc5c31891 0x170c09e48bb803a 0x1aa63548088827b 0x22201ec01d0079)))) (q (q (q (w 0x7435745598ab2 0x231e00e89128d5f 0x492317c5c30c5d 0x17bc04441258b86) (w 0x197e32f80888bdf 0x222000c0010111 0x7431a482b9056 0x233600e89d28c6b)) (q (w 0x11ba469ca2b0111 0x170c395446f8b86 0x235600e8a708e57 0x222235c5c308d5) (w 0x269c04448d9975e 0x239e2e18a1091bb 0x14223c2c01d0f09 0x745484509803a))) (q (q (w 0xb600e802c91df 0x16720a5c01d0295 0x740a8459d803a 0x1ede00e87b682a3) (w 0xb12478c01d127d 0x7448b42c58b86 0xfb62e183ec91ef 0x49e00e85c3024d)) (q (w 0x222480c01d1575 0x744fe4907932a 0x244e2e1894e9217 0x22248bc9e50111) (w 0x170c20742298452 0x13fe00e84fe881f 0x22213bc2770111 0x74568472f8e5e))))) (q (q (q (q (w 0x19c600e86709247 0xcaa287c01d0a1d 0x740fd432b8b86 0x23600e808c83f7) (w 0x772331c6630111 0x1cd404441dd803a 0x89e11380888e6b 0xd4a1f9c01d07e5)) (q (w 0x26e40444353803a 0x16f62de80889257 0x222482c9050111 0x7435246538ca6) (w 0x24ce00e89728d4b 0xf2240ec01d1039 0x7428143c9803a 0x9e01380888a07))) (q (q (w 0x171a442c5c31109 0x170c4b745c7803a 0x4fe09f8088926b 0x222153c2a70111) (w 0x170c6e945978b2e 0x7362e181cc927b 0x222400c01d1001 0x7411f40b7816e)) (q (w 0x136600e84d8847f 0xa62325c01d0c95 0x7406c4299803a 0x18ae00e862a81b3) (w 0x1d52355c01d0d55 0x170c12a401d803a 0xa36146808884ab 0x2222e1c67b0111)))) (q (q (q (w 0x154c430408984f6 0x1d1c5ea427b90d2 0x1d1e67b89288cf7 0x1523aac6010ec1) (w 0x178c2eb493f882a 0xb7616e8922929b 0x253e127824b0019 0x256e28f85231a8d)) (q (w 0x1ce40a58cf50b01 0x1b142ec49658a3e 0x25a622282248d8b 0x56a4b5c6010e81) (w 0x31da09dc0ad0276 0x10f4368496f8aba 0x25ce13484948da3 0x219a4c1c07502dd))) (q (q (w 0x19443b74985867a 0x20dc0bd87c2931b 0x26566e88b8a9327 0xdf61be86010d99) (w 0x266633b8b7b1061 0x2db44cec6771061 0x26a4d2c0c91343 0x20c24ccc1711332)) (q (w 0x23c0b886770722 0x269e0b88116811f 0x26640478093134a 0x31ac5c1408f82e2) (w 0x22c33b88310712 0x1f92045c171011e 0x9602980b3004a 0x22c03089a10139)))))))) (q (q (q (q (q (q (q (w 0x22e0b889a70192 0x22c3f280791025 0x1e604789a70186 0x1e40328b8b1339) (w 0x23e11183708117 0x2e0c049802502a9 0x5c4183830d16da 0x1e4045899d020e)) (q (w 0x2db45c18da4804b 0xaa433b8831061a 0x960b88079004a 0x9401b8b831339) (w 0x42c5bd838880f3 0x1e40b886771062 0x2654089408b804a 0x5c404586771062))) (q (q (w 0x88e1298da48117 0x3240868b6d0711 0x19dc418808b02e2 0x1dfa012c02500f2) (w 0x1f0a012c0251326 0x943d0883702ee 0x210c1a18922804b 0x201a03cc82f004a)) (q (w 0x248c422408b8c4e 0x175c47c837e84a7 0x2343e1437185be 0x2eea313c82f106a) (w 0xcc08b450b8a16 0xc3400646778c9e 0x5ec008477f860e 0x2b9c4d8401192c6)))) (q (q (q (w 0x23e62a08bce8fcb 0x33fa4c9c6bb0985 0x2d442b436586ca 0x8aa05ac683100a) (w 0x20dc0128435133e 0x136c1ec86170756 0x1a0e20a84d30bbe 0x2d409c87bf0d69)) (q (w 0x14c440946838d06 0x11f43af46838d06 0x2bc14446b58892 0x2be19b81590546) (w 0x43a151c4a513ad 0x29b44564035806a 0x204e16f837e821f 0x227a4cac19f10dd))) (q (q (w 0x1d54500499987be 0x26761ec83868eab 0x23da4cfc58f12b5 0x259c61848f785aa) (w 0x24d2483c1af120e 0x269601e89a181ee 0x16c2368c6d1100d 0x141c46d82410532)) (q (w 0x21dc3fd853300fa 0x6b40d781a917b2 0x16c63008741114a 0x2f3c5c089490a0d) (w 0x6b40d781a917b2 0x247e48f8579114a 0x252448f85b11021 0x16b445b8bcf1702))))) (q (q (q (q (w 0x6b40d781a917b2 0x15e64d88579114a 0x16c62bc836b131d 0x15e448fcacd1361) (w 0x1e340bd87d2931f 0x138427f878d931e 0x6b40d485b11022 0xc444e4498f835e)) (q (w 0x26443f849a78af2 0x29f405782d50fb2 0x20ec2a1853d030e 0xccc12e8135010e) (w 0x6a42bc8355179e 0x2e8a057c1af035a 0x240c24a82d505ca 0x9745e780af0f62))) (q (q (w 0x1e3427f84db0666 0x130c35d898f112e 0x6a42bc80871076 0x359a057c1af035a) (w 0x196c49685671216 0x1fec29988bf1012 0x1f40ec876110ee 0x2144300874114de)) (q (w 0x15e404380af120e 0x6a42d888110b1e 0x1f4a172c1af035a 0x269c16a8ce51206) (w 0x130c35d82e51392 0x2bc48388511076 0x29ba172c579010e 0x1fec16c861515e2)))) (q (q (q (w 0x2044257883b10ee 0x2c2c0d481af035a 0x202430087410eae 0x21c05789070b62) (w 0x22fc25984350af2 0x16ac45941a99a3a 0x18043ab81a90c66 0x22dc68e88bf1012)) (q (w 0x21c057890705ca 0x2be45285b10af2 0x1c4a0d4c84712c5 0x55a0d6c8f30246) (w 0x91a02dc05100b6 0x6144c341af954e 0x14ce6fe88d685cb 0x16a008c0110d95))) (q (q (w 0xb54166453d82e2 0x281c3908c988a87 0x15e669b82848acf 0x118a2b3c43f0acd) (w 0x414064860d152e 0x118e0ad8155090e 0x26c2243c1e70721 0x61c24345b18472)) (q (w 0x21c00280f90216 0x18560578b1a890f 0x296a32dc4710001 0x3e408584870c2a) (w 0x1dfa085c087000a 0x61c085811700c6 0x2bc043800501f2 0x61c24f838880c7)))))) (q (q (q (q (q (w 0x42c375800c8217 0x32408381870712 0x21c00280f900c6 0x61c34b4063815e) (w 0x21c00280f90217 0x16c2031c0630c2a 0x1dfc08b81e103ce 0x61c1b38615028a)) (q (w 0x516057805900a6 0x61c18686eb0711 0x9243bf8a5a83c3 0x2bc002808717a6) (w 0x1640a281e11362 0x1407c806300a6 0x178c2994063810e 0x2bc1d441458bae))) (q (q (w 0x79e05784f083c3 0x3a1d4c0af14cd 0x2bc006400f815e 0x260578008801b) (w 0x250a243c0af1689 0x2bc5e4449f815e 0x18560578ca689e3 0x2d62389c0af1991)) (q (w 0x2bc39e4721815e 0x7fe05781fe8e7b 0xc2a3c6c0af1055 0x2bc4fc430b815e) (w 0x199e05786668f63 0xa02327c0af0c9d 0x2bc4e04281815e 0x1fc6057894e8fa7)))) (q (q (q (w 0x1dfa33bc0af0ced 0x9341b240af815e 0xd9662d8391071a 0x3522211c4230e65) (w 0x25d41c8838d049a 0x1dfe4ba8cfe871b 0xe361c68309061e 0x20dc1468c0f13d5)) (q (w 0x16bc47647fb810e 0x22bc3ba85e30c66 0x13140fd87590ff6 0x21c18382ab053e) (w 0x1dfc16a838d115a 0x9a459e884c853f 0xc340f2838d03f6 0xaae0438837053e))) (q (q (w 0x97445386370835 0x7ec2d785310eb2 0xa7c18682ab098a 0xe34456808705aa) (w 0x8ec22189c683f7 0x1d0453f8391115a 0xe340fd83650c02 0x1eb406a842483f7)) (q (w 0x21c41b81fb02e2 0x24e43e7878900e2 0x7ec0c481fb06e6 0x2a455e845883f7) (w 0x1d41d881af08e6 0x2a621285ff0082 0x34ea14fc24b13c1 0x1d54491886708fa))))) (q (q (q (q (w 0x136c15342ab828e 0x8245bc88f886cb 0x264c15d438d830e 0x305c12e82390366) (w 0x105c0fe8cf1066a 0x1f0c128838b05aa 0x77220dc355010e 0x1cac09a81410452)) (q (w 0xc2420b81fd145a 0x804043838b071e 0xc5c3ee414186aa 0x8ec124878b179e) (w 0x32cc2d687d70282 0x1de43e7843706aa 0x5063e2838d0836 0x18043a08c530ded))) (q (q (w 0x60a0eec7cf0b5a 0x1c4c17a4183834a 0x1ea20d5c1ab05f2 0x15341c385b30b5a) (w 0x147c504894b0e72 0xe641ca8393098a 0x20642d788791032 0x8a629887948403)) (q (w 0xc5e1f483a909a5 0xe2e0d581c10e41 0xe4e039812102d5 0xe5610080d11979) (w 0x26c20e0c1c10011 0x8a640b81c10452 0xe660b488e906fd 0x266c0ba8543019e)))) (q (q (q (w 0x21f4560879d032a 0x282c36587ed0bde 0x4c409a812d0232 0xd74114827f010e) (w 0x20942de833d06b2 0x8a6207885e82eb 0xeac1d4c4450935 0xa221f4c54d0ba2)) (q (w 0x117c062440f9a6e 0x106e4ab8168818b 0xb04688804105f5 0x245435d87650fbe) (w 0xde436842fb8402 0xf0c2a643798402 0x6ac0e044598ac6 0x136c1538d8e8357))) (q (q (w 0x10432386da8383 0x275c436821b062a 0x80422684ab0946 0x117e1fb81e08437) (w 0x6340c98d850ffd 0x87e0c5821e88fb 0x145c3c983c301b1 0x9d4696449b8402)) (q (w 0xdfc0eb8a1484eb 0xdfe36b86750702 0xb0468681b70cd1 0x150e10080e51322) (w 0x201a2b1c0ed0931 0x6ec21683b10c8e 0x19a4335869b0ae2 0x17fc212811f00ea))))))) (q (q (q (q (q (q (w 0x16be10082470dfa 0x5364bd814d0079 0x2fa2d9c9490d5d 0x8043bd446788ce) (w 0xe10080028b7b 0x19aa2f7c2010cd1 0x80455a46378402 0xf9e10083e68cd3)) (q (w 0x1b72335c2011629 0x80437146cb8402 0x1b6e100898a8da3 0x1a4236ec2010dc9) (w 0x80432e46918402 0x198610086608cbb 0x20b22cfc2010b3d 0x80437a46e38402))) (q (q (w 0x1bd6100893a8dcb 0x1a8a389c201169d 0x80467146a38402 0x1d2610087488e57) (w 0x1ae23acc2011a71 0x8042e946b98402 0x4ae100812a8ba7 0x2cea3bdc20114a9)) (q (w 0x804258477f8402 0xbf610082fc8963 0x206a284c2010a11 0x804311478b8402) (w 0x1d0e10087428c47 0x17b22b8c2010ae1 0x8041e445ed8402 0x72e10081ca8793)))) (q (q (q (w 0x352a2e3c2010b8d 0x80404247958402 0x1e761008d68810b 0x1e4a133c20104cd) (w 0x80422747938402 0x2a610080a8889f 0x26c20bac17511a5 0x4642ff42018cf6)) (q (w 0x1ea60438b9c8cf7 0xaba031c00b00c5 0x196c5f242af82f6 0x1fb622281ae8cb7) (w 0x21ac42a84cd119d 0x8823fdc8d1107e 0x88631082750ab6 0x191c25284a10cd5))) (q (q (w 0x202628f894b100e 0x1b6a40bc41509a5 0x89c05a48198cba 0x17e629685f89037) (w 0x1eec0be876310e1 0x22bc0bd879702ee 0x166c4da47638fba 0x84e10986a28b37)) (q (w 0x20961ef8c970afe 0x26c2102c2051361 0x32d44d841c5838a 0x20b632385709057) (w 0x20860eb820f1041 0x9f41d88b5f0efd 0x211e1f18ad69077 0x17c406082630539))))) (q (q (q (q (w 0x1a44345833f05d2 0x3060dc86990cc2 0x98e1928047064d 0xa7639182b50bfd) (w 0xad63f880c90e61 0x2341a080430749 0xb6c13487230f0a 0x197433245f185ae)) (q (w 0x21140be87c48d17 0x1f740be887090a3 0x1941b7815e90bf 0x21e6189811690ef) (w 0x29ba43ec43509b1 0x207c12348978aba 0x156c619481f8762 0x2354139892105aa))) (q (q (w 0xf2c51048a58c02 0x1b341c08383052e 0x16fc4a389f49167 0x201c30084db0e82) (w 0x204a45bc625086a 0x1e4a45fc9f1126e 0xe4c25988d38d72 0x138440788c10ce6)) (q (w 0x1d408e863691d3 0x171c1ca84250bfe 0x19cc1c987e31072 0xfec40348f9848e) (w 0x91c37e842d0632 0x1d408e865c87f7 0xe4c1ca84250bfe 0x22ca481c2470ce6)))) (q (q (q (w 0x8662e085bf0432 0xeda068c0d10bdd 0x21121dbc0750766 0x1e4a483c8610246) (w 0x641e189378cba 0x47425f83870632 0x198407444bf8726 0x246c479807501d3)) (q (w 0x12bc36d49398726 0x91c33983930d72 0x92c1248bba9277 0x3c401982a88497) (w 0x251e13480aa9287 0x1ee63dc81770fb5 0x5dc3dc81dd1361 0x26c20eec7e506d6))) (q (q (w 0x374420b47758eea 0x25744d8494f82fe 0x25766df8c8892af 0x5fe0bf894f12ad) (w 0x9a445584470929 0x374420b895c888f 0x5dc0bf81dc929f 0x26cc1c4417f82e2)) (q (w 0x255e69089b083bb 0x1e8a4aec4450c69 0x5fc3f28355018e 0x31c2d681fa818f) (w 0xe246e28d48818f 0x31e06389b082ff 0x31a3f2c0771361 0x1ff24bdc17116ee)))))) (q (q (q (q (q (w 0x2bc3278067125e 0x41c1da80930136 0xe2402680cb021a 0x30c43b800e815f) (w 0x56c0308080820f 0x41c05780290466 0xdac6908389060e 0xd8c1b388108103)) (q (w 0x25ec0408762820f 0x2ba040c171018e 0x56c09d80ad00a6 0xc1c3fa805380ca) (w 0x14a056cdc90712 0x5fc1838cff06ce 0x31c04080ad09c2 0x14e26d897b02e2))) (q (q (w 0x258c01980290769 0x4bc099851919fe 0xe24183805312f6 0x33fa029c0c702e2) (w 0x56c03280818a32 0x31c1c4830700a6 0x14e26d897b02e2 0x14c1b183670101)) (q (w 0x87c4d8405392f6 0x1aec54d8ce48103 0x1da4055876702c2 0x2d413480811922) (w 0x31840838ca517a2 0xcf41b5836306ce 0x5c40438025018e 0x5c44ab805312f6)))) (q (q (q (w 0x2ae6d280c68103 0x32444ae894703d5 0x48c1c88ca50622 0x372453c810717a2) (w 0xd8c1b38c610fa6 0x204055833d06d6 0x21c012817100a6 0x5c459e897b018e)) (q (w 0x7ec4d840539366 0x2ae5bc80c68103 0x3c432780350011 0x2b60b88112806b) (w 0x31c07680630021 0x2b406340af80a6 0xf4424e40ad815e 0xec18680ac820f))) (q (q (w 0x2bc02980c7020e 0x2b612589b08077 0x5c4057803b0221 0x13c44d8403b818e) (w 0xe3c01d80ab015f 0x2ac01d803506ce 0x4201ac0c702e2 0x1f72008c009001a)) (q (w 0xee457879702f6 0x45424e802307a9 0xd9c05683888047 0x30c05581710022) (w 0x41e02980c7006a 0x41c06381710d2d 0x4410489b0820f 0xd40618107061a))))) (q (q (q (q (w 0xd602980ab018e 0x14e0cd81990f3d 0x26e04d84110125 0x229a055c0350881) (w 0x214442640c78ff2 0x43601a8bba820f 0xd408680330881 0x7940568008821b)) (q (w 0x78404d8943022a 0x44406580291232 0x2eec220810d01e2 0x26c2004c171006a) (w 0x16ac4c44029849e 0x56c19e86188137 0x18460e81331312 0x1342056cbbb02e2))) (q (q (w 0x6a2086c465025e 0xd4004810d1836 0x4ee02f89b0821b 0x13c192833d0569) (w 0x19d44d8805f03e6 0x41c0b882690986 0xe400481a900c2 0x13e01a8bbb0882)) (q (w 0x3cc49787e50129 0x1840b8804f004a 0x2eec22084870072 0x6a4099810d0e5e) (w 0x121a027c0350012 0x13c07680c31122 0xd45dd8441021a 0x4bc3698762809f)))) (q (q (q (w 0x217c457405f88ca 0x5863f889b0821b 0x32c0f080390126 0x14f402b83eb0192) (w 0x4340d484f900c2 0x1104004817100be 0x17e02780351776 0xb940ad80c9011d)) (q (w 0x8ec3a2417f80c2 0xe404a80930856 0xfac6bb898903c2 0x5c403083ef00ae) (w 0x66e01a8bbb0882 0x92e24380390e11 0x92c0ac82a1040d 0x6a40618465017e))) (q (q (w 0x110400481710336 0x2fe31280351776 0x2fc099812f0351 0x2401a804f00be) (w 0x17e1cd88d6809f 0x2fe455837712e5 0x4be1b7836d0019 0x13c52e842b01b1)) (q (w 0xd404d80350756 0x66e1e68009077e 0x125a05dc0bb08e1 0x25e405f420788ba) (w 0x127424b80cf08fe 0x81e065820702e2 0x1641be823b0b61 0x1340ab833d0466))))))))) (q (q (q (q (q (q (q (q (w 0x5843f280928497 0x5c412580c9020a 0x6cc5dd80610882 0x33c07582df057e) (w 0x92e26186bb004a 0x1fc40488a9d18d1 0xf7c04d81ce8123 0x46402c83150472)) (q (w 0x24c01b810502ae 0x11040b880770122 0x92c4d88bbb00c2 0x58c52e82470e2a) (w 0x127400481a90882 0xd424b865b088a 0x184103804f0336 0x41c5dd80090352))) (q (q (w 0x11040cd8163004a 0x3b424e4059806a 0xd4220819b00b2 0x1c545de85ca80b3) (w 0x1f1c0278907048e 0x125c222803500b2 0x19b436e40598336 0x17342f385e50123)) (q (w 0x58c01282690aca 0x164c2c383ab075a 0x157447285230b22 0x15fc29c84c51412) (w 0x2622049c52307be 0x3ac52e8093177a 0x31c39289db0e6e 0x13c0558035020e)))) (q (q (q (w 0x26e07681788127 0x8cc0068d5d02fd 0x27404a82a903ca 0x12741df83d1022a) (w 0x13c000805902e2 0x2ac04d81a900c2 0xd45dd80930012 0x4140b0809c8337)) (q (w 0x16ea082c0610192 0x5442c688eb083a 0x78436a841909c2 0x111422e83150c6a) (w 0x1d04123871514ba 0x2a8401a810d0c02 0x25401b8039025e 0x57c02d81190466))) (q (q (w 0x66c067810502ae 0x5c45dd81a900c2 0x401a80590012 0x2ac049809b009e) (w 0xb544b9802480b7 0x49431080cf01e6 0xe410b87090f1e 0x24000806f0742)) (q (w 0xd40b884411776 0xb1462b862080df 0x3cc012897305aa 0x24e0048125019e) (w 0x270c24c889108d5 0x2eec04980ed0186 0xd408380350882 0x262049c04f00b6))))) (q (q (q (q (w 0x134172808f0466 0x5c4082404d80c2 0x254119817e811f 0x12741df83d1013a) (w 0x6a4030804d011e 0x24c15385c30136 0x2eec027800900de 0x5c402c8441020e)) (q (w 0x1363d3805b006a 0xc1431081e30d11 0x3602027c0f302c6 0x6a401c882900ae) (w 0x205c2ef8563090e 0x240b88135082a 0x13401a8bbb0882 0x4b406184668073))) (q (q (w 0x13400481a90a56 0x4ea02cc0350882 0x1345dd80590262 0xd640aa405b806a) (w 0x155c02c406f8192 0x3ec04a408f809a 0x40ad4093806e 0x15c049800d06ba)) (q (w 0x2ef4037808f00b6 0xe402c813100c2 0x2eec220804d02e2 0x4c46014039806a) (w 0x1941ae822d0352 0x1104026800902e2 0x13202bc0351776 0x16340a140598672)))) (q (q (q (w 0x178c30c898907da 0x16c0f680ea80b7 0xd402b800d0072 0x23e079873a80b7) (w 0x4341d1851300b5 0x1db202dc0350072 0x110437485130196 0x1adc4d8409386c2)) (q (w 0x110401b8171022e 0x138417f40959776 0x2b43c18a5d0c16 0xd401c860f0bc6) (w 0x3ac18982b88133 0x78430087570132 0x24c04a80cb02a6 0x434047828900b6))) (q (q (w 0x2eec02c833d06c2 0x1bc006800b0072 0x13401a84410262 0x1342ab805702e2) (w 0x3c01b81108017 0x4b407680c300de 0x240b8800b0352 0xd45dd8441009a)) (q (w 0x9e4062400b80ae 0x224401b81e1001e 0x1c2409680ed0186 0x2c03080670352) (w 0x5c42208bbb00ae 0x260268009006a 0x26c2005c6b31361 0xb543104035834a)))))) (q (q (q (q (q (w 0x10c423d86e28073 0x25b40d3850316c6 0x22341a184e107ae 0x180436684c712fe) (w 0xd8c6358cee809b 0x77202bc98906ce 0x5c40328cef060e 0x1664c4805713aa)) (q (w 0x21c33b81010225 0x371467780c91b8a 0x15c4ea800902e2 0x3744677405b9312) (w 0x15c4ea805b060e 0x88c677405b9312 0x2cc08989d5060e 0x16402d80c30e62))) (q (q (w 0x15e4c4817100ae 0x15c3da81770fad 0x1e440bd87d680af 0x34fc2eb405780ae) (w 0x16ec04587590b32 0x233c64684b307ce 0x231402b88b51006 0x1c426c405988f2)) (q (w 0x226c0c584150f22 0x33bc21a83d7145e 0x170c3eb80570ade 0x16e188869511a2) (w 0x2d440d81390e1d 0x2152032c7bf0a7e 0x1d0c239891114fa 0x1dcc1e384010e2a)))) (q (q (q (w 0x15c45a83d7048e 0x226c0e087d70206 0x234402d852d00ca 0x183c24580870d2a) (w 0xc4430e85e111be 0x17fc59b863480b7 0x3b4031870e80cb 0x240422284991526)) (q (w 0x16c633885504d2 0x20fc188861d0bc2 0x363c283405b810e 0x19e17185d680c7) (w 0x15c21a80590a0d 0x1d5c3a0871d107e 0xf9c28340598c02 0x1be25984af086a))) (q (q (w 0x16602d808700b1 0x1c7446388cd1275 0x1e9c02c405b8c02 0x22e49d85fe80b3) (w 0x19cc37e84df097e 0x10d412384b30f92 0x23e02b88b51006 0x24e186824d0711)) (q (w 0x61c049820919dd 0x61c0ac80c91362 0x1a5c677409589b6 0x61c04a836706c6) (w 0x222c07280570cf6 0x1f5c043883f00b2 0x87c1578790812b 0x25425388cf1362))))) (q (q (q (q (w 0x1f5c02c888b01ca 0x25a02cc087107e 0x127407c80050042 0xf6423288e10756) (w 0x46412884d509a6 0x27b42ff806b0f22 0x136c3eb80d51262 0x91c40386730dfa)) (q (w 0x21c41f8057086a 0x8602c87b518b2 0x1f5a04ac0750e25 0x171c40387931206) (w 0x15c45a8803086a 0x1643da84b51136 0x2342010c9b10042 0x136c2f085e30c7a))) (q (q (w 0x2e9c2a4852480b3 0x1ca426f834d162e 0x67433686e10da2 0xaf459b85ce812f) (w 0x7643ce809704c2 0x22d440180590bae 0x131c4ed86010eae 0x12bc25984c30d76)) (q (w 0x129c445802110d6 0x175a02cc215067a 0x179c1bc40978b72 0x248c02c8807012e) (w 0x84257886b06a6 0x1b3415888b51006 0x16630786010eae 0x25e00b80190e7d)))) (q (q (q (w 0x11e02380490059 0x167a04cc2690581 0x26c204dc0dd0922 0xb54491409d83fa) (w 0x23742b681e68157 0x2a444c40ad854e 0x1ee445640b38fe6 0x3161a083808187)) (q (w 0xb72064c461122d 0x8445440cb8f3a 0x3ee11d88d48043 0x4160dd85ef0d35) (w 0xa3a088c8fb1125 0x39404c411386ea 0xec432386e48133 0x232408bc507086a))) (q (q (w 0x1c2c37e847d094e 0x4b62628a09048e 0x1d40d78647072d 0x202c45e85070762) (w 0x91c37e86010e3a 0x17fc02084a5094e 0x20b42834041884a 0x10d424881318136)) (q (w 0x1c74020880b117a 0x129c12386fd0c02 0x197429b86da8083 0x144429180750a9a) (w 0x45c3238b5f07c6 0x141c1d88a8f086a 0x44c4b8413988fa 0x1b0430086cd148e))))))) (q (q (q (q (q (q (w 0x29d442d413b898e 0x420a1c8a11086 0x1d942364011801e 0x5561a182aa82a3) (w 0x228c0abc8af1152 0x10d42ce41598fee 0x227c46488cf02b7 0x58640083c882bf)) (q (w 0x23220bfc0e518e9 0x129c405818b8152 0x69604d85708337 0x10740c041a78dfa) (w 0x12cc49d41bb900e 0x23344278859105e 0x126a0e0c2471292 0x25a424c41cf8d72))) (q (q (w 0x21320eec83f03b3 0xd0c45f41e38382 0x79e478883683cb 0x9040f6c6b90cc9) (w 0x231c1a0833f0086 0x1c8c2fe8623011a 0x22f4405884104d2 0x12cc02d41fd8246)) (q (w 0x91421f892080b7 0x10d445985c0840f 0x2efc1d586468447 0xb840678343093a) (w 0x248c37e84b3095e 0x91c253880706b6 0x8aa116c2df1096 0x12c2115c42d09d2)))) (q (q (q (w 0x8ce11582e70cda 0x1bf4378424b936e 0x93e2618247122a 0x98660e83170e79) (w 0x15c2111c7410445 0x1d438e87130456 0xa2621286010bfe 0x90403980750f15)) (q (w 0xa3e3118425047a 0x31636680c50445 0x120a111c9351361 0x10d43e442a98066) (w 0x93a157c859109a 0x14e4537424f886e 0x12bc36e42b58a6e 0x203a15cc22b0966))) (q (q (w 0x5b215fc1910db2 0x2542ff42c581c2 0x36c31b4095884a 0xb8216ec09501c2) (w 0xb7c02f42e3902e 0xb9e352889285cb 0xc1e4498cf713e5 0x26c4186c9a10c05)) (q (w 0x125410786c8862f 0x13f440985530aca 0xf3c42985a503c6 0x213c3f3885910aa) (w 0x180436682b11096 0x1c9439b84c51412 0x13e426a41e38f4e 0x111424043258232))))) (q (q (q (q (w 0xd6608c854686a7 0xf21b1cd6d1361 0x21044d880cf126a 0xd9e123867311ea) (w 0x1ba1b6c4a705c1 0xdb4186883d1072 0x1c7431283671362 0xdbe3d386010e82)) (q (w 0x19920fec1fd113d 0x1e121bac5d3056a 0x74c1ba816b18be 0xd040d9818d0036) (w 0x249c11d835b067e 0x7f427e82df1026 0xdbc15882691362 0x19cc30087410d9a))) (q (q (w 0x6e262866f048e 0x126431781b30b35 0x3741d8821a83a7 0x83c41983a486df) (w 0xbfc3c284fd0bce 0xdbc17081d3106e 0x231c1c98075019e 0x228c45688a7011a)) (q (w 0x6c44981110fee 0x19cc30087570d9a 0x19bc12387150dfa 0x6e3d384c51412) (w 0x48c2e988950cc9 0xdbe039816a83a7 0xcfc33286b90ba6 0x8f412080e11246)))) (q (q (q (w 0x2104311828f0226 0x45c4d882e1134a 0x2164464880b117a 0x1bf433986010e3a) (w 0x130c33a82470e16 0x4b609682e08227 0x904070833f1a89 0xa3c4098927047a)) (q (w 0x1ffc41e826909fa 0x19bc30086cd1162 0xad40374375898a 0x1c6c4d0896280df) (w 0x6bc0b3881e86ef 0x1b4c26a844507b2 0xde61d8811909f2 0xd9c1bec31706d9))) (q (q (w 0x21621b3c7a70562 0x78c41741fd83fa 0x2520f1cbbd0c4a 0x1b6c36e80c10d72) (w 0x211c2a686df0766 0x148c0c6823d0482 0x25bc47784af0aba 0xad421a850706ea)) (q (w 0x7f425981e30036 0x18043a0871d06ce 0x1c9439b84c51412 0x112c36d401b8f4e) (w 0xeb436f864b0cba 0xb9c67b8847044a 0x22a444982470e2a 0x25bc00f88a30fee)))))) (q (q (q (q (q (w 0x213445688a70b0e 0x6c2d381111152 0x1c9439b84c51412 0xb8200dc7a7177a) (w 0x23244d889a50082 0x19aa020c7a706fa 0x12cc36f81e3895e 0x216442a85a5055e)) (q (w 0xb7438c41fd909e 0x11e442386df09da 0x233c42085230a0e 0x180438e880b1192) (w 0x90400f80c0855f 0x161c42386df047a 0x12cc21a850704e6 0x20fc41c877d12de))) (q (q (w 0x239439b86010e3a 0x7e2628a090aba 0x33c02c852307d1 0xb7c25382bd05c2) (w 0xdd42ae801f04d2 0x189402081fd055e 0x13143a68a090cde 0x1e9c5de87250e6e)) (q (w 0x102a00fc01b0976 0x17042c280418476 0x1d0420f84211362 0x6cc02cc06b0c02) (w 0x161c4b788eb02d6 0x213445688a706b2 0x6c00f85a71152 0x19cc504874d0e6e)))) (q (q (q (w 0x2ef412384c50e4a 0x1724143401b8f4e 0x1b3c35f871112fe 0xe9200fc3430d9a) (w 0x10c1078b6105d6 0x207400f83c51072 0x13844d1848503ca 0x7e1a185e30246)) (q (w 0x12bc25981cb0bad 0x18043a087570ec2 0x216c429855d0bc6 0x30642787e710b2) (w 0x180438e874100dd 0x7962bb88cb11ae 0x44e49984e10225 0x7f63d389a51361))) (q (q (w 0xabe44a813b1069 0x129c17081fd003e 0x4b200fc7a70226 0x180438e89b1061a) (w 0x79400f84bb0226 0x6c2bb87a70182 0x1f8c25981ca803f 0x1d8427382df1072)) (q (w 0x18042d089230e82 0x44c00f85e30686 0x6c3d380c103ca 0x326c170401f8aee) (w 0x195439587ad04ba 0x11e416a82e905da 0x248c41b86750482 0xdc42618a470f06))))) (q (q (q (q (w 0x178c2ae83430982 0x228c45688a7115e 0x15dc00f884d0fee 0x160200fc01b0f4e) (w 0x17a2089c1f50b2a 0xea2096c53302c6 0x12542e88145019e 0x4b4421826905be)) (q (w 0x148c64385870756 0x1d5c46588d711a2 0x13143a68a090c02 0x51607e8758825b) (w 0x233c50082990b1e 0x1d0445e880b1192 0x1e520e5c6010ec2 0x2d842ec86191006))) (q (q (w 0x25c40eb81cb0bc6 0x1d840968343148e 0x1e9c06086010d9a 0x242060c01f0036) (w 0x242c0eb86df08ea 0x248c3c18b6108b2 0x1b343b08a090e6e 0x1c941a18a470ebe)) (q (w 0x22bc2f18601098a 0x1fdc45188ad114e 0x3042d388a9109a 0x6e3d3801b003e) (w 0xb400a80450bdd 0xc7c18e85ff02d6 0x6743a9895504da 0x19cc19f83410cda)))) (q (q (q (w 0x7e262874d048e 0x2461fc85910b75 0x8442ff81ed05dd 0x15fc4ad804b0642) (w 0xa5c2628a0903b6 0x46426a89068183 0x67406980d0825b 0x12c19082110bfe)) (q (w 0x76c2bf895b0182 0x12e14b84c51412 0x13e436983530259 0x1d344228119120e) (w 0x3063928737098a 0x24ec4d8830d1061 0x21943f58bdf0966 0x1c9439b886b0122))) (q (q (w 0x157450986010e82 0x12cc0f140d190d2 0x1c7406888650a0e 0x1d0439287370122) (w 0x21a42ae84cb0c02 0x3042ff84c51412 0x218c4388a1310d6 0x1e9c00d886f177a)) (q (w 0x136c18f85dc81a3 0x4642f186490bb2 0x18cc2c7804a81a7 0x2ef4509886b132a) (w 0x180439287570e6e 0x21a442288650fd6 0x3442f186250f4e 0x141a00dc01b10de)))))))) (q (q (q (q (q (q (w 0x213c025c435097e 0x180438e884b0fce 0x34612386fd0ce6 0xcf431f80690c79) (w 0x346068884c80d3 0x3840e981b5124d 0xd6c10a833f063e 0x1fcc27e82df1026)) (q (w 0x19bc30086cd0246 0x246422f412d898a 0xb843cd86db0b2e 0x129c25784b317e6) (w 0x180c00280130ba6 0x4b434688950fe6 0x444091889f1132 0x34600d87a701a2))) (q (q (w 0x91c37e83d9151d 0x13e440b82e1115a 0x46446488d7064a 0xdb420a86d2825b) (w 0x34408c812d036b 0x229a0e5c7a70036 0x105417087a706f2 0x72c08c86d30036)) (q (w 0x14423141cb81a2 0xf44b081850ca6 0x205c42b85df01da 0x17a43318797082a) (w 0x2a2028c2070a66 0x22ba0c2c81f02ce 0x4b430081cb00a2 0x46400d87a701a2)))) (q (q (q (w 0x34607b860280a3 0x34545db412d90ae 0x36c403781c70066 0x214c42c8603086a) (w 0x2aa44d88781109a 0x1bf430087410e3a 0x5ac03585ff019e 0x72e42582470ce6)) (q (w 0x90411e829b1451 0xf3c27e8253113a 0x18043ab81cb105e 0x1f9c42780510036) (w 0x17d20e5c7a710b2 0x9a0edc66d0ea6 0x15c2013c9b10b5a 0x140431b88ad07b6))) (q (q (w 0x202c45e83b100e6 0x1bf400a80dd113e 0xb8412385ff011a 0x9e44f88c9004e) (w 0x1cc120823d0f15 0x23407081e38c46 0x9c42085ff03cb 0x1e9c45e880b113e)) (q (w 0x9e0e580510036 0x7b641a8429107d 0x97446a80410bf9 0x5240e38bfd05aa) (w 0x76444940418c06 0x33c12387151152 0x19cc0b5806b0082 0x26c42ff80cf048e))))) (q (q (q (q (w 0x72c0138bbd0f4e 0x123c112404180a2 0x2ef425388a91126 0xb8412385ff0e2a) (w 0x1440e580270082 0x20f402d88988083 0x1c7403782b50ffe 0x229a02dc6010e82)) (q (w 0x204c3ab874100d2 0x441b86010d9a 0xb843b2883680d3 0x1a6123867300d2) (w 0x1c5411284350459 0x209c22281ed048e 0x91c067871502f2 0x7662bb852d0bfe))) (q (q (w 0x764170876512f9 0x91c339806900b6 0x9c00d87a70082 0x1c1a013c0510396) (w 0x78a02dc4570c6e 0x234034c80f1182 0x5402088431142 0x9c450808d0bfe)) (q (w 0x215a013c1cb00a2 0x72e2ff8041819e 0x22b42b883dd151d 0x232446780730c6e) (w 0x6620ecc8bd1016 0x9ca0ccc1eb0eee 0x1a640dc85ed0482 0x18dc33089b50946)))) (q (q (q (w 0x23ac3fb80730762 0x129c15888a3114e 0x282437e8bbd03b2 0x19cc0b58015098a) (w 0x72c17080dd048e 0x14400d87a70bfe 0x215c17041b9804e 0x72e067884101ca)) (q (w 0xb843b284a7106d 0x6c01381cb10ae 0x17fc1238673019e 0x9da013c0510372) (w 0x2082028c50709b6 0xca44b88b2f0146 0x19fc36086cd050e 0x6e609183430d02))) (q (q (w 0x180c15c80130c6d 0x76647b89228397 0x264409081b70ef5 0x20bc1e787651a22) (w 0x6c3d388531096 0x8f41208a1c83fb 0x213c2c784430296 0x2d843a0885510a6)) (q (w 0x48442c86010d9a 0x138c02d414b9096 0xf7c286864b062a 0x5ac00a871500e6) (w 0x52c2ff82470ce6 0x1e9c3f3884b10aa 0x122c00d8bbd004e 0x4440a489b08297)))))) (q (q (q (q (q (w 0xb5417687ab01e6 0xd0c091889f1246 0x9c0a5834303b2 0x85631b85ec840f) (w 0xf7c11f881f00ea 0x4843f3884f0b3a 0x85208ec84b023a 0x213c2ce8393047e)) (q (w 0x17fc06e80e30fce 0x214c4258855023a 0x476123867305c2 0x2a4071823d03a5) (w 0x1fcc44c8a4703ae 0x1804366897116c2 0x764091889f0246 0x81c170811d0686))) (q (q (w 0x2ef4013801b0f4e 0x4862708064823b 0x74e346812309e9 0x64405189391069) (w 0x74c2ff8723053a 0xd0c4b888c30206 0x91c339848b0296 0x47401386010d9a)) (q (w 0x21645b081fc8297 0x1d940f3883483fb 0x52c17081fd03a6 0x131436686730cde) (w 0x9c08e8601048e 0x2164096884c823b 0x284071812a8297 0x12ec0c280a90092)))) (q (q (q (w 0x4740a582e10143 0x1e9c42987e70036 0x213c03981ca8297 0xb8406e884d0fce) (w 0x17fc0b580cf10ae 0x91c38e86730296 0x47400d80270c02 0x17e20a5c7a710b2)) (q (w 0x61638284f307de 0x4b43d682ed1245 0x205c07980f7030a 0x105432f88570bbe) (w 0x19a42b840f38232 0x1c740cd822b02ce 0x22f412386730c02 0x47c25d88ad1016))) (q (q (w 0x18941a180f305c2 0x2a40cd88a6825b 0x6162628a0908fa 0x26c40ce81491145) (w 0x1ab413786d9041e 0x33c07180030bde 0x75c158847d030a 0xb542628a09148e)) (q (w 0x12ec1a1892305d2 0x4b4170811b023e 0x3ce1a1862501e6 0x4b629d85390bb1) (w 0x47400d87a701e5 0x92a079c0270296 0x2cbc14881d7041e 0x1b04366871d064e))))) (q (q (q (q (w 0xe6420d86810cfe 0x202c45e834302d2 0x52406784988293 0x52645684150562) (w 0x616107812d1249 0x75c3b082e90146 0x248c2ff8723111e 0xac40a48a470c02)) (q (w 0xa440c241498686 0x223c0eb876101ba 0x180449185ff0e46 0x3cc0a482e1148e) (w 0x6c158814b0686 0x1dfa079c11d004e 0x52624a8425014e 0x215c067882f0fce))) (q (q (w 0xf3c00d811d0976 0x2a8c1e9414b81e6 0x1254337834b014e 0xb8407284c51246) (w 0x213c00d80270296 0x1e9c42988590fce 0x29e07983cf105e 0x47400d80410bfe)) (q (w 0xb8407285fe8083 0x3cc41780a70082 0x3c407687048083 0x1334296873510ae) (w 0x18043668683016a 0x3b607280a8814f 0x12ec40588c91082 0x248c46180a705c2)))) (q (q (q (w 0x9c07980410686 0x3c600d811d0f4e 0x1b3407884cd12f9 0x248c46180a70c02) (w 0x47407980410686 0x9e3d3801b004e 0x23412387150375 0x12cc05289368083)) (q (w 0x1fac2e5804100e6 0x231c046801510ca 0x29e123871510c2 0x21ba078c3e50d71) (w 0x2ef44228907014e 0x29e0138863004e 0xae40e582dd1061 0x47c08d81b510e2))) (q (w 0x211443287eb0232 0xdb2079c6010e3a 0x3cc2ff80cf10ae 0x9c00d80a710de) (w 0x6e01388630f4e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121510666362994),(1,1805962143481282566),(4,1761313),(5,842273196212314227),(6,98967590600843),(7,98967590600851),(8,810742502202146849),(13,1116998273186660383),(14,2089335806503787954629580826001414),(15,11327975890574078690025982299762274319761003511839),(16,15705055338),(17,70427861921254147169108112),(18,12214255649),(20,11879653521),(21,14362787926),(22,58830449360938),(23,74961887160650264221007992),(26,102814068252702),(28,16712007737),(29,138548129792033),(30,1117019163707097185),(32,29319845736424323875594266),(35,58830448975883),(37,58492806847475847261495188565520539675),(38,37782510941170765540884506),(39,75263565208732507506360435),(40,106394143082208534408732704),(41,76171477031510404481728626),(42,1053962723422060682),(43,128649974784033),(44,109413911476098753192583183),(45,282276323961615239049438642182),(47,76171477274726773383766071),(49,106394770339062683674615840),(50,7932514332890752081946),(51,13872496542763148828713),(52,5111474248897185253396877894868998),(55,911230258961503493809039482912),(60,9297996782740225589302),(61,1121499123834839191),(62,68726658179120),(63,139102583791803),(64,15705055328),(66,145657968881091017273216736967960660426762),(67,1581239),(68,1017933376915390550),(69,164713282907300587378293729459386179641370),(70,409860003831472142),(71,70726625036956537354379295),(72,13578434000146190319693),(73,7121289985400442716313),(74,15089702383366273490966),(75,517972787932028935),(76,93695994163116321102151711),(77,123624987872494221422485527),(78,12550774955),(80,4442129984661722739320123975524379),(84,282281462117727544507394940950),(85,101709188136992),(86,1139547610426335346),(87,106114953126023),(88,954879131560116373),(89,569518308734706944346763288598),(90,8338914727845095194738),(91,8338910223695779127410),(92,2028466291749516082549440699817994),(93,981901281160552563),(94,842266599142613106),(95,34759015656392787813941270),(96,5131925054918252048440466153398299),(97,136349643374625),(98,8356649893145104067222001521279008),(99,126456722931745),(100,1121520566727778418),(101,170157800778040553344680790671031628202009),(104,8486470648441726771297),(105,7708231791210006797421539622346779),(108,58829979648070),(116,212942008510136900825406062598),(117,136352327729185),(118,282281462117727556052401258527),(120,7890714022669808629503864802107415),(125,97311141593120),(126,1657384043413250121),(127,202318528970829),(130,30829084315358019092299782),(131,105565598990369),(132,64986515114354248252702858),(133,12953395353),(134,138551351017505),(135,1135043460169924701),(136,981886979790856219),(137,13356005718149585920045),(139,3925396716716939080327383695711194061585252383),(144,64984374927203939310100506),(146,69521278376613707965841523),(147,8634112117639264075814),(149,27202970916778938684489734),(150,208915598712892),(151,139100905865355),(152,479173069921986523824001958317397744279575),(156,267919560966108545567843638119397616498675825051435039),(157,309519770349819128640803627040),(158,6863017558368448749683),(159,75264635327069211141005426),(160,1121502421831860254),(161,5801393134317497750423480742182943),(162,1010270297844447314020462764125),(163,68727262240828),(164,1825560482300198211860039007952918),(166,55314924076473582839971937),(168,57494912166266087438690674832132268058),(170,2535598340524221206903788348391456),(171,41875428248212171991480605007126216736),(172,623992506388011155184612237344),(173,481941791487778903),(175,74962034928281274018439255),(176,170161124192868127677012247563640565563426),(177,118210789040281),(180,1288047087694594070),(181,1288047087694594062),(182,1288047087694561294),(183,1288046537603203086),(185,14362001441),(186,102816619511922),(188,118207567519858),(191,1058445973828919319),(192,1558296054712582170),(193,842269341948059678),(197,41210733120681299079371574772901339158),(202,91819019944070),(203,94018043199622),(204,579424250811919991410277793906),(206,14905419600110310195234),(207,76170960576705790703304764),(208,95117554827398),(209,99515601338502),(210,6774572424947176217106698616430615),(211,8701401337294084907381687488602135),(212,864771402066083873),(213,1121499123834781831),(214,27506087995559712257204246),(215,47834259308566),(216,104584702257691367991140371),(220,390664928725113805696076414406416201408535),(221,104575662479396918909943823),(224,41209840848158165379289596765569015831),(225,15436898479),(226,12282290311),(227,824254950284402785),(228,8043600154838469697559),(230,950359589014364275),(231,17780452924772093471355765703542235146),(236,55310754594347282367504410),(237,511805285337479959051515517612377982173218),(238,7018293143788341619373525996847135),(239,134702188298408),(240,14228750536),(241,2028401910403959276134331989483526),(242,2028466285099538513859851936063511),(244,126454038577185),(245,124258908258418),(246,104580717454776699510505498),(252,1342104577746755594),(253,128655813894240),(255,9334894775043940892811),(256,846779544618713202),(257,6457139632101057110047),(258,15772115115),(260,106114617548953),(261,1053944578930204810),(262,240188176272882659873069162527),(265,4021651440487777779718),(267,981902930495455347),(268,68462706006793751257925334520289312800),(269,471006293541859172148395139029975389323270),(270,199018853261347),(271,1121502421832638609),(272,7261719188468701969288951094927463),(273,837770146072289395),(274,12765628834200420835359),(275,1017931725836279922),(276,70730204191747825176412186),(277,1585335794821341216),(279,203417369329699),(281,479138343840596636246881671159805177495577),(289,1135035763588563019),(291,428),(295,968327248346341393),(298,76473708729631534552023155),(299,1135035763588333610),(300,1585320401322639377),(301,12885770304),(304,8670960626972464054426),(305,1414163272303001611),(307,52174227224088951577941800193437548550),(312,819734300642762767),(314,6863017558367844589683),(317,896338109720888330699430953002),(318,12618090917005437362198),(319,102816619585650),(320,869297544366342297),(321,102816350888050),(322,837769598330101906),(323,94905288935630121780789279),(324,2535548817783977003903041044471830),(325,837768498751094899),(326,1139539361538678898),(327,247607655078608310074991697942),(330,921139219441970303187357958226),(332,8295815045245809864730139389345824),(334,18136064266755552825303066),(335,1062952328142102673),(337,2028481148239060914213297412259846),(338,53199193202680188764299399),(339,139104932823154),(340,64383085141138172070207623),(341,2535598340524221206903788415500320),(343,4422015941553539122365721855090720),(346,24696889441),(351,1134942844185034787),(353,1540278906820018198),(354,10551785325735635435527),(355,139104060408001),(357,6936818045462168944774),(366,123614842019113204191584266),(368,14362820694),(369,8117553783015513931862),(370,76171477274726769692713015),(377,2434136759790973803798492227059736),(378,1121499123901980838),(379,6752323570481449058440),(381,71946777681972486200700469567958466566),(382,309521583517151596751725486114),(383,113648177664769181986226272),(387,104580126695054348439445530),(389,1121498023584948377),(394,1558295504352788506),(395,69521167565563016778768481),(396,183623811153934),(405,777502511240898437642916806682),(409,120409476784306),(422,307039355139028688265558687778),(424,136349643186206),(428,7505387898412198954681877622382619),(433,96768432914471),(434,139104931954781),(436,1116998272918429726),(439,1288047087694594059),(443,542282723832813897092248264800),(444,9335038846246114811931),(447,71946777714161043026866710741162213408),(448,1441187618913386528),(449,1441187618644951072),(450,13651396827605965365330),(451,183623811153990),(453,9187320822454533054599),(454,106114617384990),(457,1288079523354763275),(458,15089589791725851959306),(459,2332724718724998253256490438705158),(462,1504261105521393678),(466,32040223802813787805122570),(467,1139547609620979900),(475,1504258905356886023),(477,9298280535914895179891),(484,20771621588241142665477075745131331618),(491,563003285842821152),(498,12765628834200420605963),(500,7505377983404543734616880419979314),(504,13208413755560050876503),(505,111230510447945214617649232),(506,1504255607694352398),(509,53331481591822),(514,15503646784),(515,2951812335760220307470),(517,792729752825872427),(518,869297544232247449),(519,9335043393282626437235),(521,563009333223759931),(522,120410953375858),(523,1121502422503882782),(525,18136064199188913963876374),(529,7896035209450397458512),(530,17594266599438),(531,1139547610627408053),(537,134155586912370),(540,123616354697175890575892514),(541,12765664871794137030682),(544,12886147105),(547,58336574272455841167917078),(551,2028481143703633497068356015046662),(554,12470404365078758055954),(558,118211795902578),(564,120410684416114),(565,8486484175187554664563),(567,70730241085215083955568755),(568,981901281160478835),(574,196828017123363),(580,100957333674372041076719688),(586,30790016974870),(589,14315155341340832407643),(591,98968060395688),(598,1657393389530579024),(600,1837523630058733593),(607,454664764135704246773196166567510396887067),(609,432),(610,420),(611,416),(612,129208120270962),(619,986403780672307293),(629,15052975560844552863820),(635,105562780344350),(637,128657490796574),(638,544971292731113504),(639,6510313504),(642,247607352588871973286095110160),(643,193520556802080),(644,145657469609199642671983077534381105168402),(645,12147884065),(646,1558304301117038618),(647,37782916774043986778521632),(648,1504258906229702670),(650,17594266632209),(655,424),(656,837753100084658209),(659,194621209395299),(660,100957481266341228285886534),(662,15705358563),(663,139104932905173),(664,1859759),(672,869290946692645017),(673,421969577030705656456758333513648002187274),(681,13355960682153648021546),(683,12550758539),(684,1017933924591100018),(690,13208413748962376736809),(691,37782879903088130409103377),(693,297137347494716228791800496162),(696,1837523630058823756),(698,128108541313192),(700,9335043395481851289746),(701,76170960747855221330026544),(702,1179729),(707,1612355193965133894),(708,1139531665628430507),(709,6774587281134563412350251209130054),(718,481941791085092944),(719,123624987840963526472687634),(721,139104933027954),(722,8634112156672665083962),(723,1053968764360220768),(724,130307833036972),(727,136129065422540002023336998713184831586322),(728,96768433111182),(729,874040981626041832441477595162),(733,202317388120144),(734,1824024376250130508),(735,202317387923504),(737,136901345615986),(739,15052993577442152284185),(746,134704335839346),(747,1693419988130267192),(748,1711436585663037500),(749,136905641074802),(758,224307083640913),(759,1823976541990764550),(760,156547503083042128428006817740758154731546),(761,13724918087124272185396),(763,13724936103172250435636),(765,3357699279667662995487),(766,32438948806682),(767,17594266632214),(768,413),(770,58830046847058),(771,124259646742642),(772,76473708729631534216478835),(774,1135043461982617780),(778,842273747646120104),(779,120410953269362),(780,563016481593188412),(781,70730278001254219290083443),(785,247607655078608317771707318303),(787,8043618185727237685262),(788,282280555164973319511150526504),(789,931042135182645053182674739233),(790,8117553798412569755763),(792,986399381619105906),(793,1693419988130259000),(794,50583642456090),(795,1841990940500246534),(797,282280555275775397087943393303),(802,98416425255046),(803,183624683593798),(804,563016481593196636),(805,409868250168680467),(806,76472675608380615521681522),(808,11806208973589042167833),(811,120960977100914),(812,126454038577239),(814,1751918947952836614),(818,14315123789751604543522),(819,869298094256513184),(821,37480390175752495332687944),(822,15089887040847405711394),(823,3449143),(824,3984857043629607616544),(825,3514655),(826,3547451),(828,1504258906900848654),(833,986406528108871734),(834,810745251450986526),(835,1017933926738862194),(837,247603725516224686323537100806),(838,8043618185727237677083),(839,106115489980561),(840,1769969634775760968),(841,3187015),(842,139104932528242),(846,3186987),(847,13208837113166275862626),(848,1121520564580032626),(849,2140020494574620327942),(851,126458199736422),(852,9298276008673821450354),(853,940931153109499728499986358304),(855,1059731987518848873676346228762),(856,3219787),(858,517967839459205205),(860,14351814606019314769930),(861,3547447),(864,3416379),(865,986391134678147211),(866,1418702609883955260),(869,1787984033285242952),(873,139102919475354),(874,138553095594014),(875,3547457),(877,1747451636638908488),(878,1837523629186318408),(879,1630361895557636173),(880,3318099),(883,108211921663782136115421222),(885,12953460905),(886,139104597278893),(887,13356005722548236771419),(889,136904767873081),(890,30226687684112130608037960),(891,13577938674006167920670),(892,139104597278913),(893,3732416480631746550397719739105311),(894,3514703),(895,886440030163260558108099764314),(896,139102919016531),(901,3514711),(905,15089702383366206349318),(906,3514715),(909,120410953146515),(911,4612167956920005001248),(912,98967590625448),(913,32989308665882),(914,3408064),(917,309521583849170478676557758498),(918,70726772624412777812230184),(921,68726658236496),(923,3416427),(924,3481963),(926,120410080870554),(927,517972787932479526),(929,36271464324609369694601240),(930,68726658039856),(931,896344759403363214929823621216),(932,14942425704640249831496),(933,9150639008432972570679),(934,3449203),(938,68726658138172),(940,15053106169082507141192),(941,56826413437437135541125235),(942,13651108582383788711955),(943,63779392733266),(946,10551929453568162258970),(949,9298276030114432434290),(951,15089887047994768236578),(952,1139547610090455154),(954,16376021106),(955,1053963273782313099),(958,8634112154473641828406),(962,517946396431958042),(966,8523382168583935721586),(974,2535548817784198423395765091368994),(975,9298276030114096889970),(979,231),(980,963876433935130769),(983,227),(984,986391135013650600),(987,52778705829910),(991,120410952753266),(992,136345952116766),(996,544988887400448032),(1004,1099002568590942322),(1007,10551929453568162258958),(1008,282280555275775397087943393298),(1012,837749804301860922),(1014,116004315774998),(1015,846853145309220564801958363154),(1016,810745251450986635),(1021,6490995069910369124448569723273248),(1024,20771621605574722358410737808524582946),(1026,1017933926738837618),(1027,53332488618016),(1028,307039356467338396004591910944),(1030,68726658187306),(1033,11806461178467179749408),(1034,130306826453197),(1035,990912328974418034),(1036,247613398103517339262421909510),(1037,8338914727844826472562),(1039,56630687907854),(1041,102815814008966),(1042,896300930824261708257597407238),(1043,8338874179505261527154),(1045,1917155),(1053,56826829551951517878076912556533006351),(1059,1630361895557357579),(1060,106115422830746),(1067,120410952876146),(1070,1630371791766110250),(1075,35738154827808),(1078,50032745693198),(1081,7564079388915934544008),(1082,517972787932512298),(1084,9187239745015581409416),(1085,1504320483108716558),(1086,8080619713534993096718),(1087,3394610784961363705887),(1090,1666451723256750181),(1091,139102919409851),(1094,436899196801646618),(1099,1657391190574424161),(1106,360323707539030046),(1109,517946946456313882),(1115,9334489385648481632286),(1116,64986625821844686924595315),(1117,871585959134110364018242494496),(1123,409860003831472150),(1126,1585320401255899168),(1129,16617317571327355649384538369299767306),(1132,1139547610090717298),(1133,1657393389530579041),(1135,136904768495769),(1137,104581381609640741120475162),(1138,196819561537571),(1139,1103481976277581939),(1140,71284962740797043295105425112717058071),(1141,136354877743200),(1142,136354878128230),(1144,37782510941182860168790047),(1145,10551947470165694996502),(1148,55009703870673182154547225),(1150,139102919286962),(1151,8486484160886587252763),(1152,63779392602162),(1154,869297544567668850),(1155,8043645209524696244251),(1156,1035907085978312785),(1157,14020088509751536082989),(1158,3481959),(1159,68727262240860),(1161,9334894774494520754291),(1162,3547423),(1165,10551947470165694996494),(1166,104576326557677776622018591),(1167,12953542801),(1169,35738154893344),(1171,11437526296992653131814),(1172,109417084888105854285119562),(1173,626472923849592661209804882034),(1174,14020088512500382261301),(1177,4612122918173140279328),(1180,47521746761528195163645904610094415890),(1182,1103484175300837491),(1183,8634062633022300176498),(1184,103912170848314),(1186,963850593868234838),(1188,3514721),(1189,3481935),(1190,13872514559911175979064),(1191,1121502420825939998),(1192,85221144477754),(1193,309512515282083774287235506198),(1194,921139219441970303187357696050),(1195,106115489857681),(1196,103912171110458),(1197,517973337956999210),(1199,4612167954171158822938),(1201,80273610948704),(1202,8486484121854327742506),(1203,950361788171845811),(1205,369),(1207,13208413755560050876454),(1208,11806479192865622130720),(1210,106114617548960),(1211,1139516820342284448),(1214,136353804632118),(1216,1116998272918749241),(1217,1288046537603203079),(1218,103908211294240),(1220,128655746220065),(1222,8296297839744219679604991156551705),(1224,11437373169657520209951),(1227,1139516821147631770),(1228,1117012562409250891),(1229,824241204979908742),(1230,183632065593414),(1231,563013182521401386),(1232,7932937721842857205875),(1236,12282306727),(1238,1134965936949428254),(1240,174),(1242,1612355193964904486),(1245,1053905541636317214),(1247,136902151209129),(1253,842274297670213779),(1255,1135043461982617789),(1256,1116994424628682904),(1259,247615514018863101733507317766),(1260,2028471242300489109506482273075206),(1261,3416435),(1262,199027308847139),(1265,1049465171444301974),(1273,12765664862997775466522),(1280,1711436585058926652),(1284,3449191),(1287,120410617782426),(1289,8634112159971199967296),(1291,136905574105288),(1304,9150638968851158327395),(1315,562985691509030944),(1316,1139513521673158810),(1318,2028466291749516060052333485178886),(1319,1053963273782313164),(1320,1121530463070642386),(1324,1630371791766306890),(1326,119859653066785),(1333,183624952004622),(1334,9298276025712023183453),(1335,202317388120161),(1343,138554169466976),(1346,14430027799),(1351,1504258906900848714),(1353,14430126215),(1356,136905573720217),(1360,126458267320520),(1361,11437526317883373985814),(1369,1139544861848600780),(1371,123617277192009961460531234),(1376,1121514516997619865),(1383,1135013218701246488),(1386,14020088512500852416604),(1390,136902151053472),(1393,139104597278907),(1394,1666466560019808338),(1403,1630371791766306907),(1405,14429634643),(1406,16711614581),(1410,828762946549137542),(1424,120960977658003),(1427,16617195862012337758510131421869432850),(1449,16711065657),(1455,12618090908207934595091),(1458,1121502421899804825),(1461,102816485294234),(1463,120409141239978),(1465,120960977551507),(1468,12953493657),(1476,103366643761299),(1491,11437499272096421175334),(1492,29922832695026112912244742),(1499,1504261105521393734),(1501,12886081569),(1502,235),(1503,65891032380411818996760648),(1511,98967590600734),(1517,824256600088977543),(1522,995415378779332754),(1524,1139544861848338604),(1525,1139544861848338603),(1534,968374537145409671),(1545,128651249950750),(1547,788210208870621214),(1548,788223404620783751),(1550,129207382007947),(1552,139102919286954),(1553,1139516821147680944),(1558,1135026959375114270),(1567,83571004670039),(1568,16644243543),(1569,16644751512),(1573,134704335896755),(1587,136902151200921),(1600,1135033558256771143),(1603,1135043460975263849),(1606,1117021365884239977),(1607,8486371567602402451558),(1608,1116991675178483832),(1612,12987070831177366765585),(1624,30225396254380090508771338),(1631,120960977551547),(1642,968374535332282392),(1645,120410617364555),(1650,11437499272096421175318),(1654,810742502202212376),(1655,1053941280395296874),(1656,846779546028318867),(1659,119853948862539),(1660,1139516821147631786),(1665,1035926881885814886),(1667,1630433370859986986),(1670,1819518574713471015),(1672,11437373169657520111647),(1675,126449676247070),(1685,120409476784298),(1686,6863017558368784269427),(1691,139102986346675),(1702,8043744286519219970071),(1706,309514329630138465305336471574),(1718,792729753094307879),(1734,111829881506892948957519927),(1751,9150566947541339070491),(1754,139104932520117),(1759,136902151053457),(1764,981890834323800154),(1767,9298140900131283918875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c413e80e30435 0x1c2c37e86730762 0x31c013c2470e2a 0x228c3fb80eb0f4e) (w 0x6c004817302fa 0x2932053c01b14ba 0x207c03a80730956 0x3ce0048173062a)) (q (w 0x12f40d784ab164d 0x6c427284e301e6 0x91c38a86730e16 0x47600481730762) (w 0x1c540c083db0b79 0x16f20a5c727048e 0x1bf4393814b0c8e 0x240b983b1048e))) (q (q (w 0xf7c32380f28297 0x240b983b10a1a 0x3cc0a5852681e7 0x240b983b10b0e) (w 0x5f445187f714ba 0x282412387150dfa 0x12ac36540f3898a 0x16ea0a5c4ef0e2e)) (q (w 0x52c0c2c59107fe 0x1d0418a818108ea 0x52e12387150c02 0x5bc52680171369) (w 0x66e24784ab091a 0x1e9c06380a701e5 0x6c0be811101d6 0x242558172814f)))) (q (q (q (w 0x3fc1f0819a81e7 0x18043a0800902e6 0x28242ae88e50ce6 0x1c540c08635098a) (w 0x11e437a4181848e 0x1d0407980ff05fa 0x5ca07fc55d0c02 0x1b720cdc00906f2)) (q (w 0x3fc08641b5830a 0x3ac06384bb0336 0x66e0be88a30fee 0xe5c2e2842f0c55) (w 0x5bc4c182c300e6 0x1d5c3a0800902e6 0x91c38586730c02 0xaa40d440f381e6))) (q (q (w 0xf643168b73099e 0x3cc0678165103e 0x11040b885a7183a 0x13e445187f71776) (w 0x28242c3855d02fa 0x5cc06383b1098a 0x15dc29340f38012 0x21cc2de8a4f0e4e)) (q (w 0x6a41c38033085e 0x1b4c267813307b2 0x5bc161806b088a 0x1c2c37e867302e2) (w 0x161c5dd8441048e 0x5cc1d884c51412 0x149a0b7c6570012 0x17b4393863707c6))))) (q (q (q (q (w 0x207c21784a30b7a 0x59407180dd0a22 0xec42c380f302de 0x282412386fd02e6) (w 0x3ac0638009098a 0x21340cd88a30fee 0x6c0be84f90f4e 0x3ce00d810d014e)) (q (w 0x228c3fb80ff018d 0x213407580f302fa 0x6c3d384bb02fa 0x129c43140a7814e) (w 0x240b980f390de 0x6e00d80a701ff 0x29e38c83fb09d9 0xa3c16e847902ce))) (q (q (w 0x48c3f98895100e 0xad20b7c68d023e 0x9041c1419b92d6 0x72e1eb885a8353) (w 0x12b429441d39096 0x1ac434883c30796 0x6a616d81a883cf 0xb820fec0750589)) (q (w 0x33c2d9420795f6 0x86e28b86aa842b 0x355207ac0f502f1 0x85621a8507042a) (w 0xecc32583930cb9 0x201c1ef86730936 0x10d442a824701b2 0x8b642787e710a6)))) (q (q (q (w 0xf041df852f042d 0x89445a85c6842f 0x27c22289390c6e 0x1cc4ee81250932) (w 0x1c5439b80cf002a 0x1c94463808d0ce6 0x8b4158848b048e 0x1e9c5de89b11342)) (q (w 0x92e31b8570847f 0x2234022801501ba 0x48c48e88c7011a 0x22141178bbd045a) (w 0x91c26287150e9a 0x1e9c11f82e1089a 0x228410b866a847f 0x156c3794217912a))) (q (q (w 0xd0c399814712e2 0x6c4d0821684a7 0xb842528138842f 0x1b7c129821704db) (w 0x26c45de889b0a46 0x1bf43858a090e6e 0x1c94366871d08f2 0x18044038247098a)) (q (w 0x8fc4258899086a 0x231a10bc01b0f4e 0x203c21a8247034e 0x21fc26f88f11182) (w 0x415381ca834f 0x10d442a859d05c2 0x113c49c41cb90a6 0x91c463864b0ce6)))))) (q (q (q (q (q (w 0x101c26f807300ea 0x23044078435041a 0x83624581230486 0x8341a184e10429) (w 0x72c09182b1054e 0xa9c0d3420d8002 0x834170887f09b6 0x6c3d38bbd0396)) (q (w 0x55445041a7842e 0x212c3078001054e 0x2ef444d87f3112a 0x55440441cb8036) (w 0x226c0e582e10762 0x1fcc44a8435177a 0x85c0d3884b1132 0x69e3d3801b0c1e))) (q (q (w 0x33c18382070449 0x213412387b70e2a 0x72e45481111126 0x1bec14382410c51) (w 0x1a0416a81f50d82 0x23cc4a9841b035a 0x16a0d6c3430562 0x1c5403a8225014a)) (q (w 0x6e4357891b0726 0x257c27181ad019e 0xac415388af0686 0x424588a30fee) (w 0x2e202dccf71126 0x207c2ce85fb00e6 0x16c17080b98762 0x2ef44548cf70396)))) (q (q (q (w 0x1fdc45188930222 0x6c0d3884d114e 0x7cc6b6405b8f4e 0x188c19582bb0476) (w 0x203c4d882690be2 0x1ac09088431182 0x1314337808d0246 0x11aa088c4c30cea)) (q (w 0x12643a1852f0782 0xb8406780d5034f 0x1d9423c81d30bfe 0x10d402588cd0a0e) (w 0x213c3f3884b105e 0x19cc300871d0c1e 0x275a0d6c2470dfa 0xe1c117809f0782))) (q (q (w 0xeac222847108d6 0x66c297849d0932 0x1bf40dd84dd086a 0x13143a682470e2a) (w 0x6c2bb81110246 0x231c0468015019e 0x78c0b7816a813f 0x225421a883503fa)) (q (w 0x91c33982af0fe6 0x37411782a28223 0x221422689f30942 0x48c04f801505c2) (w 0x6b408888c7011a 0x91c26287150e9a 0x15dc02d87a70036 0x201c1b2885a813f))))) (q (q (q (q (w 0x5be425843507ae 0x13400a80691085 0x13609188c7011a 0x50a034c001054e) (w 0x91c26d8673054e 0x50e17088f110fe 0x21ea034c16f00d2 0x1bf40678d4d03c6)) (q (w 0x20d4123828f01c2 0x1a43f98895086a 0x16c00d809f02de 0x27740cd81e280d3) (w 0x33c123871503ba 0xb8404688c7002a 0x1c54339812302a2 0x157c1f4408d848e))) (q (q (w 0x33c6a680e50e86 0x35429184790dbe 0x4444038269051e 0x1fcc44a8435106a) (w 0x1cdc0d6808d1132 0x13143928a090e9a 0x16c3d3801b0c1e 0x24ac026408d80d2)) (q (w 0x50c0b7852d0002 0x24ac450404d82de 0xa3c0aa84db1a9a 0x10d441a889b100e) (w 0x5bc02687f3112a 0x183c034852d011a 0x13602d87a70036 0x224c41b81e5118d)))) (q (q (q (w 0x13442687f71146 0x116c550404d80b6 0xa240b381d880b7 0x11f445888cb0686) (w 0x18da034c4c51412 0x17fc03a89d90eba 0x1b7c258839502da 0x16b425a88550b4a)) (q (w 0x13c3f487a3007e 0x1f9c427871b1342 0x91c3398435100e 0x1cdc13684c50e9a) (w 0x1c7437e870b1412 0x131439289b108f2 0x10d44038601048e 0xfe25d801b10a6))) (q (q (w 0x17409781bd0471 0x4cc03084d502ba 0x186181813c80bb 0x23143b7856b0369) (w 0x1ecc2d68651096a 0x90411e89b1009e 0x1ffc062850708f2 0x1b3438d860f1162)) (q (w 0x23630087410e3a 0x24042f084f90dd9 0x111416a8923063e 0x266c24c88b9001a) (w 0x1c6c212816b019e 0x1844d082470ce6 0x1c7426d8506813f 0x2c402e40c58c02))))))) (q (q (q (q (q (q (w 0x1e443f8805c8163 0x11142f0875f0a46 0x16b400687770dda 0xb5407d823880bb) (w 0x1745828197032a 0x1ac062852f019a 0x36d41458ac1013e 0xfc046824f0e36)) (q (w 0x1844d0804d0f4e 0x10d443d405d8036 0x91c37e8425019e 0x291c3b78758813f) (w 0x1ed44688651096a 0x25425840c59006 0x1b7c40787bb089e 0x13c062852304a6))) (q (q (w 0x1d043668435056a 0x1cc2d684ff0c02 0x1c6c02e809f00ea 0xfc04687250e6e) (w 0x26c400d804d0f4e 0x1bf41fa8424809f 0xe7c2ba405d848e 0x16b429786210c36)) (q (w 0x136c182805d00d2 0x180438e85070cb2 0x10d415a8808811b 0x27e1d886010e82) (w 0xd0c115812d0ae1 0x1d40398637013e 0x1c741d88b5f00ba 0x91c38586010ec2)))) (q (q (q (w 0x26c4030808c813f 0x1314504847d013e 0x6c01f804f05c2 0xfe3d3804d0976) (w 0x97418f80ab059d 0x33c24c84450ba2 0x91c339842502d6 0x2362027c4c50e9a)) (q (w 0x1efc0cc40618386 0x4643628326811b 0x10cc269825d0bc2 0x14b404640ab83d6) (w 0x1054283805109b6 0xfc3d380f500a3 0x236300871d009a 0x191c06e859f0ae1))) (q (q (w 0xec409880a8818b 0x1c744278853086a 0x11f412386fd0c02 0x2a2066c4c51412) (w 0xa9c03483b1018a 0x10d428382b509b6 0xb8423e80cd00ba 0x1d0437e8a09011a)) (q (w 0x180412384c50e3a 0x13401f87a70976 0x168c528403f8036 0x13e4058405d882a) (w 0x33c19e8499074e 0x1fc43db81d91582 0x1d346da83590516 0x1ac454871b098a))))) (q (q (q (q (w 0x169c02780710f12 0x1cdc4d883770b5a 0x1e9c426804d0e4a 0x1762027c03f0036) (w 0x29fc1a1897116a6 0x26c42d6804f115e 0x213430087610d9a 0x7a027c01b007e)) (q (w 0x169c0ec854d0ac2 0x18942d683791152 0xec42628a090c1e 0x1fdc45388a31362) (w 0x1ad42af86f4803f 0x24a4500854d07ba 0xd0c2d688a90b4e 0xec44d8801f115e))) (q (q (w 0x282439b804f05c2 0x18043b084c50e4a 0x13425d87a7114e 0xfc451884d0036) (w 0xb2403b840a803f 0x1e241bf80f70c8a 0x8ec122823d0932 0x136c2ec850f0ece)) (q (w 0x1f6440280ab0bc2 0xac42d6852d14fe 0x22bc1a184151146 0x1e9c4d8884d00ba) (w 0x1a542d68156809f 0x35c4d887ad060a 0x229c02782e10152 0x1fdc451801f0f4e)))) (q (q (q (w 0x6c307803f109a 0x17fa00fc04d0976 0x20ec3b2403f8292 0x214c41780e50fbe) (w 0x91c38586730fce 0x16bc29a8954809f 0x46c0ea82d70ea6 0x1d9404c8991012a)) (q (w 0x91c339826901ca 0x176262874d0cde 0x1a645a813b11a1 0x1741a1812d0511) (w 0x176300876101ca 0x38c389836f0c6d 0x8ac144857116be 0x20f441c88430762))) (q (q (w 0x180438e847d00ba 0x2824123870b0ce6 0x8644334071898a 0x5aa03bc6010e82) (w 0x19cc0fe81e30e26 0x1114572408d848e 0x252055caa1142e 0x1b74058c743072a)) (q (w 0x1b7c42380ab0782 0x11e42d6883f0efa 0x20bc3f185071362 0x180438e860f1072) (w 0x31624584c50e9a 0x1b7c05583c10cd5 0x16b442a85a501af 0x213c28389b108f2)))))) (q (q (q (q (q (w 0x180438e86250976 0x1c9439b84c50e9a 0x38e00d804d0f4e 0x2e9c2a7855b0071) (w 0x19bc0c681930ffe 0x29a01cc4c51412 0x141c0f1808d08f2 0x7f4300871d0336)) (q (w 0x12ec053c2470ce6 0x205431c40fb8c4a 0x17442f084451566 0xe407d41118b9a) (w 0x1c9439b80c501c6 0x6c3d3801f009a 0x20f43f1809e8073 0x2640c6805c813f))) (q (q (w 0xe4170804f013e 0x183c3d384c50cde 0x7c02684bb0036 0x17640780a68073) (w 0x64c401880d101d 0x8ac0d2409f831e 0x1f8c42184350512 0x180438e8839105e)) (q (w 0x15c2053c2470dfa 0x8ac03b803f0872 0x213c3f3885b086a 0x1de07286010e3a) (w 0xf04391811904c1 0x20fc17884b904ca 0x8f435e870d0466 0x79c0eb825309b6)))) (q (q (q (w 0x24cc523822b09ce 0x210c03c84350686 0x183c41c882f0fc6 0x1d0438e86cd0976) (w 0x122c12386fd0c02 0x11e4065874280f3 0xf0402d83ba818b 0x8ac0d48507018a)) (q (w 0x183c42787e710b6 0x122c300871d0d9a 0x94c09d405b80f2 0x174065c6010d9a) (w 0x12ec02d84350336 0x1c4027405b80f2 0xe43d3805b05c2 0x7c026801b0c1e))) (q (q (w 0x1e344a88a0e8073 0x185c2aa813f0bb6 0x105425d88570f7e 0xad40f1404f816a) (w 0x19cc0fe887d013e 0x105430082470e82 0x2d402784c9015a 0xe400f804d0d06)) (q (w 0x2b4053404f8036 0x63c15f405d85c2 0x1d403b82b503c6 0x18043a080e5084a) (w 0x13c170805d015a 0x13425d860f0a8a 0x13e00d8039003e 0x23643b884690af1))))) (q (q (q (q (w 0x86c04d405d89f2 0x174421822b0ae2 0xb843f1882f1072 0x1d8438e86cd0d06) (w 0x14b412386fd0c02 0x1a0c17080a902fe 0x17625d883d0fc6 0x1c60ea818d0209)) (q (w 0x1e1c3478dbf1b91 0x1c4160407791e6 0x1c61348ce50236 0x944124850b0021) (w 0x460b88391049a 0x2b6672807985aa 0x22a2071c0111361 0x13e4163405780ae))) (q (q (w 0x1dc4234828481f7 0x416253884111b2 0x13e407d8d0709a9 0x280422284d6825f) (w 0xc8c19083d90ba2 0x20f43be899f14b2 0x29c17041318232 0x8409880a7816a)) (q (w 0x18043b089b103f6 0x131c39b84c50e9a 0x21c42187a70a5a 0x1e845b288408263) (w 0x113c12881890aba 0x7dc13888db0456 0x26c40fd8021133e 0x21c3f18839107a)))) (q (q (q (w 0x1e9c30087410e3a 0x17fc0b580a7002a 0x26c40fd88430262 0x21c29682470ce6) (w 0x1dc44be40a78f4e 0x17846258901100a 0x4bc31e84450646 0x46427c836b0da6)) (q (w 0x4c604384c70e6e 0x21d41fe80450495 0x161c2fb413392b6 0x173422484930536) (w 0x15c209dc3270ba2 0x99433285610122 0x197431b874f0276 0x37409981f703ea))) (q (q (w 0x1d3450486010e82 0x1cdc2618675098a 0x5ac00a8625098e 0x2462ff82470ce6) (w 0x28c022844f01d1 0x256c2fe858507fa 0x1cdc04387e31072 0x19cc0b58015098e)) (q (w 0x1a2a06ec5ff048e 0xfa4052829b0ac2 0x282419385d10b9a 0x130c33a84c50e9a) (w 0x158434f40e9819e 0x28c132831d0a12 0x3740fb81f501d2 0x20f43be809105c2)))))))) (q (q (q (q (q (q (q (w 0x21c3f188390f4e 0x5406784c51412 0x17fc123867302d6 0xa3408282e08123) (w 0x29c0988091016a 0x26c40fd80210a5a 0xb82048c0870f4e 0x210c47884e100ca)) (q (w 0x20d434689b103f6 0x9c2032c0870122 0x189c032836b0d1e 0x19604380911362) (w 0xc4410f80230c41 0x61c06988c90047 0x1e9c46587b30b1e 0x13143a686010ec2))) (q (q (w 0x11dc22a409185c2 0x148c053c5d10b9a 0x35438987070122 0x1d3406780e501c2) (w 0x9a408d8123098a 0x7d44ad4091813e 0x148c2e68d0d0b26 0xb0400b85ef00e2)) (q (w 0x27c048842519ca 0x47c262874d0cde 0x2d9200bc2690236 0x23240c385c3191e) (w 0x2a2038c7a70f66 0x1c40728123013e 0x2d417084a70952 0x842968087002e)))) (q (q (q (w 0x1e9c03289b103f6 0x1c63ac8506802f 0x24644a86010e3a 0x6403b89b51b5d) (w 0x3840db842500da 0x163c07e80910e26 0x5c47f8dcf0fe6 0x26c40fd80210246)) (q (w 0x91c33986010e82 0x1e9c03284c51412 0x23244f188de802f 0x178c2b4806680db) (w 0x61c332809300da 0x22c446587b3068a 0x29c291833d05c2 0x7dc32e80030e06))) (q (q (w 0x9a43c28211031e 0x21c25d80b51156 0x13143a686010eae 0x484465406785c2) (w 0x14ec074406d9132 0x148c10881f70b9a 0x1d3445582690f0a 0x1de2ff80e1098a)) (q (w 0x160a038c63700e1 0x225403880450086 0x1c742c7812101fa 0x131c39b86010e82) (w 0x246123867302d6 0x1b6a011c0cf0045 0x12cc25787e101e2 0x22340c3802311ae))))) (q (q (q (q (w 0x24445088c10f76 0x7ec010809f00ee 0x91c33987650e2a 0x17fc06a80e101b6) (w 0x38406a806700da 0x17fc17080cf01b6 0x8429680170eca 0x91c33989b103f6)) (q (w 0x274200bc7a700ca 0xfcc48087710412 0x24242f08c4b0b52 0x1a3c26a863d0812) (w 0x13e407d8323088a 0x21c09786d306d6 0x1cdc30087410a5a 0x8e08c87a7098e))) (q (q (w 0x9a429187010ba1 0x2a2033c4c50e9a 0x63c09740778246 0xb8407280768127) (w 0x24c0438067016a 0x8c26387370232 0xa9a033c7a70a5a 0x2efc44f86df0a46)) (q (w 0x163416a80fd0c66 0x18f431f83f30bc2 0x10fc12c84db08f2 0x23fc1b5868f0f0e) (w 0x1d0438e812300ce 0x131c39b86010eae 0x340a033c6250f4e 0x2de410481870a82)))) (q (q (q (w 0x148c049c7b300ef 0x7dc0018703014e 0x2d41348785031e 0x13143a680870976) (w 0x1b1c1a740a785c2 0x7dc2e686b90536 0x1e142918211031e 0x13143a688ab04d2)) (q (w 0x6145df40a98bfe 0x141c259855d095e 0x18043a0871d113e 0x11141238715044a) (w 0x40bc892b104e 0x35405380930152 0xb8406780db01c2 0x189403387650bfe))) (q (q (w 0x1941238673002e 0x1e9c296808706e6 0x5e4d881fb0042 0x5c4d8807703d1) (w 0x39405640658f4e 0x21c012800902e6 0xc8c2a5880c80cf 0x5cc03c89911a22)) (q (w 0x1de0438009004a 0x243c3aa83450be5 0x146425084a70ea2 0x39403b87ef0dc2) (w 0x91c385802502e6 0x19bc033811b0246 0x19e0438009098a 0x19c0bb8acf0075)))))) (q (q (q (q (q (w 0x5c4d881fb0042 0x8c44c403b80ca 0x1fba011c1230f4e 0x6dc38987070762) (w 0x344467281910046 0xec00882d51322 0x7ec01081230236 0x940b980e51362)) (q (w 0x131433782470e16 0x8e04380170012 0x33b201dc0e5088d 0xc4418783090406) (w 0x1dac032c01106e6 0x4416a899104ba 0x21c012800902e6 0x1314337852d02ee))) (q (q (w 0x94011803b03f6 0x5c40048173010e 0x463d389b1002e 0x129c06185411921) (w 0x44146897700ca 0x940bb80230076 0x5c0b8800902e6 0x4604389b103f6)) (q (w 0x6dc21280191369 0x5e2628a0901c2 0x464d885ad0021 0x8e00484a702e5) (w 0x384426822d0255 0x1694023882f01b6 0x84a01dc7e710aa 0x1744016857f04d6)))) (q (q (q (w 0x134c26a844507b2 0x8b4283884b09b6 0x180438e884d105e 0x131c39b84c50e9a) (w 0x21c21280970b4a 0x1e9c008885310aa 0x21542d280470076 0x46400887a7010e)) (q (w 0x1f9c0b781c08077 0x33417140679096 0x141c02584db1096 0x180438e87e7109e) (w 0x46412386fd0ce6 0x443d3884d0076 0x1b6c25988588077 0x11e436f86b9043e))) (q (q (w 0x145428380730f02 0x215442687e7109e 0x131c39b86010e3a 0x1e8c123867302d6) (w 0x20bc01d85ff01aa 0x443d385a5010e 0x1dc05a806680ef 0xec2ff876505c2)) (q (w 0x19cc296884d105e 0x443d38087048e 0x129c42c403b9362 0x14843c089b1043e) (w 0xec004817302f6 0x465de8011109a 0x1cc0b5804914d5 0x1de464c87dc8077))))) (q (q (q (q (w 0x8ec2b340498f9a 0xec415a858a80cf 0x129425084350a0e 0x10d436a880680ef) (w 0x141c253810e80f3 0x179c2c9866c8127 0x173423c8a6f0dba 0x157425985650dbe)) (q (w 0x1f6c13489bb0a0e 0x1f443de87c50faa 0x18043a082471292 0x1cdc262874d1412) (w 0x445de8021098e 0x129404b8396814f 0x111452882e10cf2 0x1b7c2e685d10bc2))) (q (q (w 0x9a428389bb108e 0x1f443de87c50faa 0x1d3412389490dfa 0x25e2638737098a) (w 0x2ef40108011014e 0x1222053cbbd0102 0x29a056c49b0d26 0x8ec45b40a78f4e)) (q (w 0x441b9836b071e 0x672061cbbd0102 0x18443a4892d1216 0x12cc283858f0ad2) (w 0x1f143ed87dd0dee 0x91c4a487d10f7a 0x4430087610e82 0x2ef406180cd8042)))) (q (q (q (w 0x2d420b842281a7 0x26c42988975071a 0x4404384350fba 0x30c01080a701a6) (w 0x19c1c740d3977a 0x1c7c4a7833d0ef2 0x443e68c2d0fba 0x2ef406980cd0042)) (q (w 0x19e5de80810186 0x20d2061c365100d 0x443e140cd87ae 0xd42033c08700ce) (w 0x34e0088067030e 0x3763b8896711b1 0x2ef4043828d1056 0xb82069c0a701a6))) (q (q (w 0x62402484a9016a 0x4404381870f32 0x1e9c29682471292 0x2ef4053806701a6) (w 0xb2024cbbd0102 0x1d342e8844519b6 0x33c1f44067898a 0x1aec4dd826919ca)) (q (w 0x13143a68a090986 0x34e0df89b0814f 0x26c2074c2371361 0x8c44d840f1846a) (w 0x41660c89b081f7 0x26c2087cbdb1361 0x33c44d8411b97fa 0x48e16589b08243))))))) (q (q (q (q (q (q (w 0x26c2084c1091361 0x305c4d8412b8d86 0x4c615289b0825f 0x26c2099c6851361) (w 0x1aa44d8402f805e 0x4f60e389b08277 0x26c209fc29f1361 0x60c4d841418282)) (q (w 0x5260a689b08287 0x26c2030c0611361 0x240b9406580ca 0x1e6418880e2829b) (w 0x129c3e740e38952 0x1f6c024814d02af 0x38c3e7415d8022 0x5740088049029a))) (q (q (w 0x4600880870f86 0x90411e833f03b5 0x180427e89230eae 0x14d42e6404985be) (w 0x1e43e740e38a76 0xf5c430415d809a 0x720b3c871086a 0x1f1c33c80e500ea)) (q (w 0x1bf40a6886510c6 0x1384020401d848e 0x106430890710e2 0x5b600888630f8e) (w 0x11f43ee80ed1195 0x19f20b7c4c51412 0x37c07381290006 0x19d424a872304c6)))) (q (q (q (w 0x55c3ed40df8986 0x213401c87c481cf 0x41c094c011108a 0x59c43141578022) (w 0x245401d82dc82cf 0x5ce12386fd0986 0x29a0bcc011020d 0xda4073802b0aba)) (q (w 0x6c3ed87d50f8a 0x29e5de82b10022 0x2ef43e780970fad 0x3040544097814e) (w 0x44434886b1426 0x442054c625177a 0x2a401c84f90b4e 0x13143a68011012e))) (q (q (w 0x39e5de815704d2 0x163c0b981450a0d 0x218c43887c710d6 0x1d0438e87eb10d2) (w 0x11d427541458c02 0x104c04685d107ba 0x29fc45785a71252 0x1cdc158805b0fee)) (q (w 0x9a407184bb098e 0x16e5de84c50e9a 0x6a4115855f0189 0x1ef43ee86f71266) (w 0x122c02d87d50f9e 0x18043a0871d0d9a 0x39c0a280a70c1e 0x13143a6826901c6))))) (q (q (q (q (w 0x16e0088bbd02ae 0xe407287f7051d 0x1d3413480e30022 0x32c3ee408d898a) (w 0xac04687cf086a 0x39c0a2806900b6 0x440ab826901c6 0x2ef4262874d0562)) (q (w 0x134054405b814e 0x1a60ab8011012e 0x55c034815d02d9 0x2fa02dc01100b6) (w 0x7542a182f3023e 0x39404c8991031a 0x38c0a684c30d76 0x1a6262874d04d2))) (q (q (w 0xd0c1e4837b01bd 0x17ac03487c70f7a 0x131c39b85e30226 0x114407185cd1b1a) (w 0x13143a685230ba2 0x442034c14d04d2 0x2974034810d09f2 0x148c13481031b1a)) (q (w 0x262406381790882 0x1d34008805b029a 0x231202dcbbd098a 0x1c7445488cf00de) (w 0x32c2034c6010e82 0x2614321406f8692 0x143418c84db0b6e 0x178404280470086)))) (q (q (q (w 0x17442e6847708a6 0x1d3412387150dfa 0x164c2c68553098a 0x1cdc1ef857f0b22) (w 0x1bbc4354047898e 0x216434887110c2 0x16a046c3cb0eb1 0x6c3e2405b8f4e)) (q (w 0xa8421340978022 0x2ef4158877101ba 0x25c04cc7af00b6 0x243c23d85f2814f) (w 0x10f41e587328153 0x2adc3a980a90f3a 0x25c30782ab0692 0x211442787e7109a))) (q (q (w 0x6a442a805b0022 0x21145de86010d9a 0x5e4053885b0022 0x1f442ae8048812f) (w 0x1f1c3ea87db0f7a 0x6c02d8625012e 0x129c07540a78022 0x6c054c14d0f9e)) (q (w 0x29e3d380a70022 0x29a05fc4350185 0x321c02440998132 0xb9402f89711182) (w 0x1804366809f00b6 0x236a024c097177a 0x21c4431886f0aba 0x1d043fd804910d2)))))) (q (q (q (q (q (w 0x26415886010d9a 0x2a43d38011177a 0x25a024c0110036 0x2ef404c8865028a) (w 0x141202fc7a70022 0x1d542b08345068e 0x147428c87330e8a 0x1fac04b817b014f)) (q (w 0x218c438886b10ca 0x21a45de809900be 0x1e9c00887c70022 0x2d40b7802a80bf) (w 0xac4008804d0976 0x14b402f809900b6 0xebc2a840b5977a 0x1cb42da88c5036e))) (q (q (w 0x55427383a504ce 0x27c499823d1002 0x131450484c30cea 0x1d841a1812d148e) (w 0x1b344b882db05ae 0xa7408f80cb8c02 0x16c05a834312e2 0x17c024860f012e)) (q (w 0x2ef404c86010d9a 0x2d404c87dc816b 0x231415986e6816b 0x55413185b50e52) (w 0x27c06588010ede 0x131450484c30cea 0x1d841a1812d148e 0x1804366897105ae)))) (q (q (q (w 0x26404b805b016a 0x17c024860f177a 0x25c02d81590f4e 0x1243078bbd0132) (w 0x97c06f40b580be 0x13843a2837b1002 0x27c2c787550a36 0x1d841a1812d02fa)) (q (w 0x15c086814d0c02 0x97c4c887ce813f 0x29fc457816105ae 0x1aec04f87f71146) (w 0x2d40a680570986 0x264024860f00be 0x25c02d8bbd0022 0x1ef43e881548093))) (q (q (w 0x211202dc7dd0fae 0x4443180110082 0x17e5f282a68083 0x20c43e18039106d) (w 0x17201cc0490022 0x20dc00d804d009e 0x12400888310f86 0x524110893c809b)) (q (w 0x113c3d283051532 0x5ac06780150446 0x21943f580c10bfe 0x21a42628a090036) (w 0x1d62027c011080a 0xf5c07e81390162 0xec02788710b1e 0x1cdc50486df08f2))))) (q (q (q (q (w 0x201c33986fd0e16 0x1c743a08725098a 0x21a45098601048e 0x21ac43287eb080a) (w 0x1f1c00d860f086a 0xe400888630022 0xb82027cbbd0252 0x1f6c3e087a7062e)) (q (w 0x1d0c4c686dc80bb 0x26ec36f80ab0782 0x1f5c3e887bd0faa 0x1804366848b0c1e) (w 0x1cdc4ed87a708f2 0x443928807114a 0x1f3c094805d086a 0xe4008804f003e))) (q (q (w 0x6cc6964097977a 0x1f5468b83050e7e 0x12a46da87a70f32 0x1743eb809705c2) (w 0x44027801f0f9e 0x23202ec039177a 0x1f443de89ad0532 0x19c412087dd086a)) (q (w 0x1f7460983430e3e 0x10d43eb812900ba 0x2ef4027801f0f9e 0x25201cc0390022) (w 0x1443ac82e10136 0x1bf44a485590796 0x91c40380410e66 0x21ac43287eb108a)))) (q (q (q (w 0x21c42968863086a 0x1340088bbd003e 0x218c20280bf0072 0x134008801b003e) (w 0x2edc3e6401f8072 0x33540b188570756 0x91c37e84b706a2 0x129c17087db086a)) (q (w 0x1f5c01c804d0fb6 0x10600f87cf177a 0x183c21a80c300b5 0x1f143e387cf0082) (w 0xe45de8011003e 0xe60668842803f 0x4c45de820b0b61 0x140978133027a))) (q (q (w 0x3bc01982f7000e 0xf40b88049004a 0x943e784411776 0x6c3ed801f0092) (w 0x96a00dc7a70022 0x21940a6839707ba 0x443e3807500e6 0x434053825a8067)) (q (w 0x1294222803300c2 0x19e45478165035e 0x20c43287c710c6 0x11f44a583b1020e) (w 0x44063851f121a 0x24f430f4033829a 0x153416682750ab6 0x262439f85230366))))))))) (q (q (q (q (q (q (q (q (w 0xec42208305177a 0x44063851f121a 0x7c012801b029a 0x71416840418092) (w 0xc1434a404d81de 0x13e024801f004a 0x4341a18afd028d 0x11041828107009e)) (q (w 0x1240128bbd1312 0xcc0208011003e 0x2eea00dc01b003e 0x6a008c01f0022) (w 0xc6c008c0110f4e 0x95407d8c228037 0x7e0088357013a 0x2e24019c8e717d1))) (q (q (w 0xd5c00f891319f2 0x34dc30440418022 0x441b088fd09f2 0x126008809d177a) (w 0x124027cc210021 0x136c1ec8cbe8093 0x232c2c786490b06 0x97403385231192)) (q (w 0x147c39c81350666 0x267c46b40518022 0x1d2c4a6405b9192 0x20fc46788d1191a) (w 0x8202ec6010eae 0x19a028c1f300a2 0x148c4b7803f056e 0x1f7443888cb05be)))) (q (q (q (w 0x147c48684bb1086 0x6a43ce403f8036 0x186441e88691162 0x12cc01f899f15aa) (w 0x8bc30087610d9a 0x1d3409a8055088a 0x4402e805b098a 0x229c53f895a807f)) (q (w 0x5341f880c680c3 0x16c030803f00e7 0x7cc2ab805100ba 0xfe008851f121a) (w 0xfc028cd2b0021 0x210a041cbbd0092 0x23630c819f1026 0x1b34046833d16dd))) (q (q (w 0x4402e803f0c02 0x17428f890d00e6 0x1cc09a802e80e7 0x1240418011007e) (w 0x148c033403f977a 0x319c199825d0d4e 0x192024c011026a 0x1d6c30e406582ee)) (q (w 0x1544df846503be 0x4d41aa83330092 0x155c04e81f30042 0x12601f8bbd0022) (w 0x17fc14a86b90e9d 0x13542678119088a 0x136c23c802d07b2 0x232c283803b0a46))))) (q (q (q (q (w 0x180438e8843101e 0x147c4a584c3122a 0x152016c4c50e9a 0x2dac19d800b039a) (w 0x124028400b8022 0x1f544cf87dc8093 0x18603088a880e7 0x42041c2790021)) (q (w 0x4dc0084095840a 0x26609a8010812f 0x4204dc3310021 0xcd4008409f86aa) (w 0x2ae19c8010814f 0x42058c3370021 0xcec00840b586c2 0x30600d81f8817f))) (q (q (w 0x42065c27f0021 0x155c008409d813a 0x3761ab8010819b 0x4206fc2830021) (w 0xd7c00840e7865a 0x3ee1ae801081df 0x2562081c32f0021 0x6c4a041078036)) (q (w 0x44e4e580108223 0x4208fc6310021 0x2f400841298c9a 0x4b65c48010817b) (w 0x1a8a097c6a10021 0x185400841318036 0x48609080108267 0xd3209accf90021)))) (q (q (q (w 0x7fc00841378036 0x48e0918010827b 0x420a2c40d0021 0x1ec40084147997e) (w 0x55648f80108293 0x420abc8490021 0x23f4008412b8256 0x57617a801082b3)) (q (w 0x4203dc07b0021 0xd400841619226 0x58e1138010806b 0x420b2cae30021) (w 0xa04008416d920a 0x5ce4cb801082df 0x4205bc0b70021 0xbc008407f80fe))) (q (q (w 0x4ee09d8010805f 0x420bbc8230021 0x4fc00841798402 0x50600d8140827f) (w 0x420a1c1430021 0x6ac008417b8716 0x5d60ba801082ff 0xbea0c1c8870021)) (q (w 0x292400841858036 0x63e00d88248023 0x1ba050c01b0141 0x6c023406f8036) (w 0x2c8420781588037 0x51c1d6899c808f 0x11c468822b018a 0x141c21a888b09b6)))))) (q (q (q (q (q (w 0x231445a81a9022e 0x20fc45488030fae 0x1c7436684bb10d6 0x1c2c28f894b0c02) (w 0xfc3078bbd048e 0x13e42c440478092 0x51a08bc0b50306 0x160c28383d909b6)) (q (w 0x180438e802d0b1e 0x184039851f0e72 0x183c5de8047022e 0x432016c1f3007e) (w 0x21d44cf83d90306 0x7cc0168057018e 0x16fa016c049177a 0x1d042c9820f086a))) (q (q (w 0x1df42e8403f8c02 0x11e06d80a3014a 0x4c2024c03f0261 0x26400540738086) (w 0x235a005cbbd005a 0x24fa016c8cf10ba 0x62a051c8050136 0x3940c284a7031a)) (q (w 0x4c3e084c30976 0x141c26d8657032e 0x1d92052c6010e3a 0x1f3c45387f70142) (w 0x25f448a80a50143 0x334051802b0986 0x2965de800b0a5a 0x168c3b880e717d1)))) (q (q (q (w 0x15f42568c80822f 0xc406787a9035e 0x156c2b981ef077a 0x111423481970c42) (w 0x3a407880e703d6 0x8418789bf15ba 0x45c09787210056 0x28c3008741013a)) (q (w 0x2312018c52d019a 0x10842c1407780ee 0x6bc64080770b1e 0x1f7c08c8055088a) (w 0x1c7425d80e50eca 0x130c48a86010e82 0x1de28f87391296 0xaac28384a50f39))) (q (q (w 0x1f8c41c8843107e 0x157c3ce40e99062 0x1bdc3e382ab0a0e 0x1f443ea87dd0fae) (w 0x1c7407480770f7a 0x20da03bc6010e82 0x245401880770142 0x28c01581f30986)) (q (w 0x1c840e8860f019a 0x14b404e8117025e 0xc60058bbd014a 0x206c3438a9300a5) (w 0xc40274053882a 0x1ae0358362809f 0x14c30686070eed 0x14e34387d9082a))))) (q (q (q (q (w 0x185c24f83d110f1 0x54c0f080fb029e 0x205c507800501f2 0x1054055893f10ae) (w 0x1a1c02980c90132 0x2ef4296881b100a 0x14e02780310016 0xcf4409809f01e5)) (q (w 0x1804366802f0156 0x1de015897d0132 0x3943ef806b0581 0x21aa035c6bb122a) (w 0x8ec1c0811100fa 0xaac3e340a1867a 0x1ef43e887dd0fae 0x20fc1558830814b))) (q (q (w 0x1ac3f188391086 0x97402880a1014a 0x183c05580bf067a 0x1804366802b0132) (w 0x1fdc076406b8986 0x1ac41b87cf114e 0x14c03b802b0976 0x2c5de8031009e)) (q (w 0x1bac0a28c408063 0x26404e816d0e42 0x13e0058031029a 0xec402a80e50fd9) (w 0x2eec0638099006a 0x940a680cd009e 0x1252027c031177a 0x39412e80ff05be)))) (q (q (q (w 0x2eec04c8035017e 0x534027805101d6 0x7c201ac031004a 0x1cf40cb857301a6) (w 0x1ce42c183d9023e 0xa401b858f0a3e 0x11045dd80990616 0x1c8408b8add021a)) (q (w 0x5c40f9809d019a 0x202014c12f00ae 0x452027c14100ca 0xc4c01b81050202) (w 0x2fc05e80fb093e 0x11045dd80990156 0xd40978029009e 0x2c01881710012))) (q (q (w 0x23b2004cbbd0a5a 0x4cc2e883010a46 0x3dc22282d104ba 0x27423780550236) (w 0xf40e28007019a 0x233a005c4c50e9a 0x46c2228069070a 0x33423780550016)) (q (w 0x13143a6803d000e 0x43c621400b8132 0x2c06580a30053 0x2e066852d007a) (w 0x42412e809b00cd 0x49c1f881b31106 0x229c06681f30b4e 0xc628f890d1152))))))) (q (q (q (q (q (q (w 0x28c0878c3f1105 0xc40658559032e 0x14b400588ad11d6 0x2e0668009177a) (w 0x284a018c099017d 0xb442e882d51246 0x15419e80d1088a 0x21c01780ab08de)) (q (w 0x97404c84c50e9a 0x1400381c50062 0x2a142124005807a 0x6cc44183ab00b2) (w 0x169c4b783f10b0e 0x22b445388a911d6 0x243439c80050f9e 0xa401e40058a3e))) (q (q (w 0x220c0878c408053 0x4ac402802912c6 0x2c00280cb0ab2 0x165de80090a5a) (w 0x2e18189a902b9 0x1c8417c82ad0c39 0x5ec0bb80970246 0x24002800b013a)) (q (w 0x24002800b0292 0xcf430c813a800b 0x2640ac80b1021a 0x32a014c08701d6) (w 0x15c075802907e2 0x31c0a6851f121a 0x2ef40048087000a 0x44c02681768053)))) (q (q (q (w 0xa400583050292 0x2404380050882 0x26044918862800b 0x28c446440098102) (w 0x5dc04186088053 0x2ef405a80b1013a 0xc400380328063 0x2ef405a80b1013a)) (q (w 0xc605a80aa800f 0x154c4654007800e 0x12bc201858f0cd6 0x38c28384b312ca) (w 0x147c39c86010e3a 0xd602d84c50e9a 0xde0c381891175 0x9740b781551175))) (q (q (w 0x8c300871d006a 0x2ef4030802100b6 0x210c0d48136809b 0xa4c0c8858f0b26) (w 0x130c36b808d006a 0x16c28f8739010a 0x13e02e89650a72 0x13c028c17d0151)) (q (w 0x7cc030804d010a 0x1c5de851f0e72 0x8ec2bd404d800a 0x27c01b838f12ae) (w 0x2ef4029c6010e3a 0x2ef40408023005e 0xcf40554055805e 0xbc26186d7011a))))) (q (q (q (q (w 0x2140288bbd00ba 0x2ef428f873900aa 0x13402a805d0e8e 0x1c5de851f0e72) (w 0x17545494007800a 0x5cc03f817917d2 0x13604e809501ba 0x1f1c02588cd0115)) (q (w 0x20c443288610fd6 0x180438e84c3122a 0x14625982470dfa 0x17542538a930111) (w 0x2d40bc80b117d6 0x1c00280950a5a 0x141c0e785fe80ab 0x210444f803b0096))) (q (q (w 0x15445e880b0fb6 0x1a448a871d0dfa 0x142618601048e 0x297202ac0950c4a) (w 0x53402b80c702b6 0x1c002804d00aa 0xa6c5d4404d812a 0x5c1c9864b0352)) (q (w 0x229c45688370012 0x245436b808110c6 0x2d45f540558986 0x18043ab82ff0bc2) (w 0xc404a804d0102 0x39c01b838e8063 0x14b40b680af0f3e 0xde04a86010e3a)))) (q (q (q (w 0x13607389cf0ee9 0x2254450803b00e1 0xf941fb881880b3 0xee402c81e1011e) (w 0x12bc06780db093a 0xb7c4938495031a 0x1c7426186bb122a 0x4c12387150dfa)) (q (w 0x12cc3008741056a 0xe621a803880b3 0x1640168999119d 0x134058825d0072) (w 0x111422e803702ce 0xac0b181771526 0x7cc003809300f2 0x1ce4300871d0a5a))) (q (q (w 0x1401880950a3e 0xb6253815e800f 0x1404a8007029a 0x248a01bc157000f) (w 0xe401b816705be 0xcf40178031000a 0xbc01180070156 0x25412b4007800e)) (q (w 0x2ef4004402383e6 0x1762004c0ab067a 0xb6430984a30e56 0x53407289911546) (w 0x2fc19e825d0012 0x1aec3b080230156 0x1fdc45784c30c02 0x20dc3e788ad114e)))))) (q (q (q (q (q (w 0x1e0028031000e 0xd403682b712dd 0xe404985ff0056 0x7c010807900b6) (w 0x180438e80070232 0x7cc002851f121a 0x154c41a4009812a 0x136c320401f907a)) (q (w 0x16dc2eb87c90bc2 0x163430087570b6a 0x227a011c4fd05be 0x7c01188c90aa6) (w 0x1894034896504f6 0x2540818009009e 0x147c39c800703e6 0x29b42834009800a))) (q (q (w 0x180438e804100a6 0x29a00fc005177a 0x58405a812d0066 0xe02004cbbd0012) (w 0x11c098820f0422 0x17fc0b580e10086 0x1e401c804f010a 0x1d345de801f0012)) (q (w 0x131436b89150e72 0x46400284c30a3e 0x126c0e44009800e 0x42c13886b909fe) (w 0x199c2c18189008a 0x3740f9809d0e42 0x17fc28f8739043a 0x464261891502d6)))) (q (q (q (w 0x4d42ea8498803f 0x4642ff80cf003e 0xad4010828d000e 0x1be45de86010e82) (w 0x1fc00082c70b1a 0x1f5200fc009000a 0x18043a0801f112e 0x1fc00082c70b1a)) (q (w 0x234a00fc009000a 0x17fc07e85070076 0x1f6c4648841113e 0xad42c6821d003e) (w 0x1d0437e8739058e 0x147c00089150e3a 0x1fc2618601048e 0x1c08c80050042))) (q (q (w 0x1b6a00fcbbd0012 0x11425786b907ba 0x1ce4011821d0b06 0x1ca010c4b30a3e) (w 0x13f406d8021047a 0x223431d4021802a 0x20d40f684a7095e 0x24542ff816b0042)) (q (w 0xad412387150986 0x8625986010e82 0x10d4011855d0b75 0x14401087c30faa) (w 0x1d043128069016a 0xec0e740218c02 0x210444f85ff0a0e 0xad4010880b0fb6))))) (q (q (q (q (w 0x245438e87410dfa 0x130c300824700d2 0x2ef4004801f0c4a 0x2600280070232) (w 0x24445088e911c5 0x91c38a855d11ca 0x38406d851f121a 0x24446b401f8bfe)) (q (w 0x38406d801f1016 0x23c44d401f8bfe 0xac036801f119e 0x2403c80390126) (w 0x145de86010e3a 0xb2004c0070232 0x14004814d177a 0x8f402a818e8013))) (q (q (w 0x1ce41c1839305fe 0x192c36b89150eae 0x147c00b898110c6 0x20467b84c30c02) (w 0x229c45688371152 0x52a00bcbbd1126 0x18945de88a919ee 0x53444988a30232)) (q (w 0x22bc08e8180803f 0x23ac4498017003e 0x22b445388a30fee 0x1c08c80090f9e) (w 0x11e406b4007800a 0x226444d85070a46 0x1ce4300871d112a 0x26262874d0a3e)))) (q (q (q (w 0x10d428389dd097d 0x180438e84c3122a 0x147c39c82470dfa 0x5e3008741056a) (w 0x265de86250012 0x1c0c23c84550529 0xc28385230e9e 0x226444d803b0d72)) (q (w 0x130c48a88350fe6 0x91c37e86010e3a 0xe262874d008e 0x183c0dd84dd034d) (w 0x5ac24582470e2a 0x130c48a8169019e 0x18043a082b5111a 0x7c06a88f8803f))) (q (q (w 0x5a40b580150006 0x1894307848b0012 0xe2618915177a 0x12a004c1391131) (w 0x1284004844d045e 0xac4428151094a 0x1c54486874d0006 0x245438e86fd0e16)) (q (w 0x1804123851f098a 0x592001cbbd0986 0x236406f805f0002 0x14b400187710b46) (w 0xfc0604001977a 0x154c34e839d0086 0x30c24d86fd0e72 0x1f3440382470a3e)))))))) (q (q (q (w 0x1f443ea84350fae 0x140038bbd0002 0x126429780ba8003 0x56325818e8007) (w 0x90c291803b03fa 0x2ef445088cb11a2 0x91c37e84c3122a 0x30200fc51f0e72)) (q (w 0x3f410786db0d3a 0x267c2c7807d09ce 0x226c11585070076 0x130c48a88951132) (w 0x1bf430087410e3a 0x10d41eb4021848e 0xe400f80210047 0x59a00fc079177a))) (q (w 0x3f42b080c502aa 0x8ac2c788db0f0e 0x226c450824f0a0e 0x1c7430787f31132) (w 0x18043a082b50916 0x5b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1139537161776537632),(1,626472923997157606598145917043),(2,1884379),(3,16644882614),(4,267919560966108545569932756019134681401468989512876063),(5,16711606441),(6,98967590600843),(7,98967590600851),(8,139099832139930),(10,7342497225312351986111529988734982),(11,8633513125689851895835),(13,42039168108752686359398325282459238432),(14,58032239780644138707599393),(15,76170813119880326443442208),(16,4746653365563631527113117309075487),(17,68725987041312),(18,12214255649),(19,299616249924855636294883360799),(20,9150639029324633497699),(21,14362787926),(22,343046002824328142244577595263714679062559),(28,9298140897930448912416),(29,12323713124059870126091),(30,1117019163707097185),(36,3948040104578407022598),(43,15704342561),(49,106394770339062683674615840),(50,1121502416597164063),(52,9150639029324901859360),(54,5111736738432681950130636503375898),(55,37782621504539417389629450),(60,1135026959374614558),(61,136901480046743),(64,15705055328),(67,1581239),(78,1417387),(83,12617924778),(86,454635022699870807337078653173190959382600),(89,569518308734706944346763288598),(91,1017933376915955826),(92,264950301936685145671384449055),(95,11946770586),(99,126456722931745),(101,12282388594),(104,8486470648441726771297),(108,58829979648070),(117,136352327729185),(119,16980091053),(122,118209782112370),(131,12684591200),(141,118209782366343),(144,12617883795),(146,69521278376613707965841523),(148,9335043409226149085298),(158,1139511322314227851),(159,15839109265),(160,16711688222),(161,4362346526),(166,704545),(186,12282314866),(187,11476811910),(189,1121496924073320583),(191,136901479989383),(199,109411734719758506624368646),(208,95117554827398),(209,99515601338502),(212,1441187618577784864),(216,104584702257691367991140371),(226,12282290311),(254,1288059732145463303),(276,70730204191747825176412186),(289,1135035763588563019),(291,428),(299,1135035763588333610),(318,12618090917005437362198),(341,2535598340524221206903788415500320),(346,24696889441),(394,1558295504352788506),(457,1288079523354763275),(462,1504261105521393678),(475,1504258905356886023),(500,7505377983404543734616880419979314),(504,13208413755560050876503),(541,12765664871794137030682),(589,14315155341340832407643),(609,432),(610,420),(635,105562780344350),(637,128657490796574),(643,193520556802080),(655,424),(662,15705358563),(681,13355960682153648021546),(696,1837523630058823756),(718,481941791085092944),(719,123624987840963526472687634),(723,1053968764360220768),(765,3357699279667662995487),(767,17594266632214),(768,413),(770,58830046847058),(805,409868250168680467),(814,1751918947952836614),(825,3514655),(875,3547457),(894,3514703),(895,886440030163260558108099764314),(901,3514711),(906,3514715),(924,3481963),(934,3449203),(946,10551929453568162258970),(979,231),(1078,50032745693198),(1106,360323707539030046),(1126,1585320401255899168),(1132,1139547610090717298),(1158,3481959),(1162,3547423),(1186,963850593868234838),(1245,1053905541636317214),(1262,199027308847139),(1326,119859653066785),(1403,1630371791766306907),(1410,828762946549137542),(1502,235),(1511,98967590600734),(1654,810742502202212376),(1655,1053941280395296874),(1659,119853948862539),(1754,139104932520117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x141c325865d0935 0x2344121839303fa 0x1c742618915101e 0x8c3008741056a) (w 0x5c0594023805a 0x8c015876501ca 0x2ef401c84c3122a 0x14000801f00f2)) (q (w 0x5043e34001800e 0x1fac00e401f8286 0x1940be80c714ba 0x140008025003e) (w 0x41c0944001800e 0xc54302811909b6 0x224c31288d9088a 0x95c03782aa803b))) (q (q (w 0x63c2d3801d115e 0x33dc1c981fd0c96 0x245438a87390352 0x91c28f88630dae) (w 0x14b445480810986 0x20dc003860f177a 0x224c3fb88a30f9e 0x2e2003c0050002)) (q (w 0x5345de88a919ee 0x228c3fb8893000e 0x1400087cf114e 0x90c29180148003) (w 0x147c39c88cb11a2 0x1e26189150726 0x34408d825d07d1 0x226437f85230aba)))) (q (q (q (w 0x1d3428f890d113e 0x12200ec03d098a 0xf7c2a9803b0c96 0x91c37e84c3122a) (w 0xf4009851f0e72 0x10d425380ac8047 0x12cc01183df0a0e 0xad412386fd0e3a)) (q (w 0x52011c6010e82 0x8c01483df0076 0x91c37e84c3122a 0xf4009851f0e72) (w 0x97408d4013803a 0x1f1c1f8801b0f96 0x4c3ea87db1376 0x21c3128069003a))) (q (q (w 0xad401e851f121a 0x18a00ac6010e82 0x1c7400a80790026 0xfc407540138c02) (w 0x4c0a68057018e 0x1428f890d010e 0x21b2009cbbd0002 0xe4c0c780750766)) (q (w 0x33dc013814d0c96 0x224c45488ad0b4e 0x1f3c45388a30fee 0x147c48a87390026) (w 0x4e0028bbd0986 0x46c07a817702e9 0x14b400980cb016e 0x4e0008005177a))))) (q (q (q (q (w 0x68418284a919d9 0x2c58289450346 0x17fc0678002802b 0x33bc00b809d0022) (w 0x2ef400587d71136 0x5ec0bb401d9b6a 0x46405f4023813a 0x96067807b0bfe)) (q (w 0x4940bf80030021 0x482001c023004a 0x4fa007c00f01de 0x2f3c2bf84f70b1a) (w 0x26ec3e384fb114a 0xc39c87d5086a 0x2ef4043851f003a 0xe0058db5001e))) (q (q (w 0x9f42b881b10b3d 0x222c21a88cd0762 0x245440188c51136 0x1c2c37e871d0986) (w 0x1d0415a82470e2a 0x1294004401d8c02 0x6a004c8810942 0x3bc11480a704ba)) (q (w 0x21c09e800d0232 0x6c114400d8a46 0x44169811904ba 0x3400a817f038a) (w 0x1d0415a80870a46 0x3c01180250c02 0x2e5de801d0016 0x2c44480170875)))) (q (q (q (w 0x1c746da801d0012 0x1c5438586fd0c02 0xc28f890d048e 0x16743e54009977a) (w 0x1f543eb87cd086a 0xe5de80030012 0x1a004c0211141 0x10d457b80d90766)) (q (w 0x2428f87390a46 0x1e300871d00c6 0x24003801700d9 0x6432e400780f2) (w 0xe7424d864b13ba 0xf7c06c83930a0e 0x1bf439c82b5086a 0x2448a871d0e82))) (q (q (w 0x91c28f8007003a 0xc03c84c30c02 0x40098bbd000a 0x148c1db818e8007) (w 0xf7c2fd400787be 0x297400f83b1089a 0x260a68057018e 0x1bf439c8393000d)) (q (w 0x91c325851f0ce6 0x229c44988a919ee 0x2ef400480030f9e 0x4c0008087000a) (w 0x3d401181748007 0x145de852d016e 0x1e9c00080130006 0x0)))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h39 h44 h56 h59 h61 h78 h79 h95 h97 h112 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u108 := (R u44 Z2223 44)
  have u55 := (R u119 Z2806 119)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4006,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1058,(R u34 Z1917 34),Z2998⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4114,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1277,(R u98 Z2151 98),Z3462⟩,⟨(R Z564 u79 79),Z1428,(R u39 Z2384 39),Z3697⟩,⟨Z796,(R Z1630 u31 31),(R (R Z2722 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4026 u23 23),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1109 82),(R u39 Z1971 39),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4132,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1319 82),(R u44 Z2224 44),Z3521⟩,⟨Z633,Z1455,Z2488,Z3762⟩,⟨(R u82 Z902 82),(R u98 Z1736 98),Z2789,Z3923⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4048,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u56 Z1200 56),(R (R (R Z2061 u103 103) u112 112) u120 120),(R Z3228 u125 125)⟩,⟨⟨Z469,Z4151,Z469,Z469⟩,(R (R Z1367 u31 31) u59 59),Z2294,Z3591⟩,⟨(R u78 Z701 78),Z1502,(R u98 (R u82 Z2586 82) 98),Z3826⟩,⟨Z951,Z1799,(R u56 (R Z2884 u55 55) 56),(R (R Z3963 u23 23) u79 79)⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4069,(R u78 Z275 78),(R u78 Z275 78)⟩,Z1239,Z2096,Z3319⟩,⟨Z529,Z1402,Z2332,Z3637⟩,⟨Z725,(R u78 Z1536 78),(R u56 Z2654 56),Z3873⟩,⟨(R u82 Z999 82),(R u39 Z1867 39),Z2965,(R Z3982 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1072,(R u98 Z1937 98),Z3015⟩,⟨⟨Z382,Z4118,Z382,Z382⟩,Z1285,(R u98 Z2163 98),Z3467⟩,⟨Z597,Z1433,(R u63 Z2392 63),Z3719⟩,⟨(R u78 Z817 78),(R Z1653 u95 95),Z2736,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4031 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1120 82),(R (R u39 Z1984 39) u55 55),Z3197⟩,⟨⟨(R u1 Z424 1),(R Z4136 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1328 82),(R u44 Z2230 44),Z3550⟩,⟨(R Z640 u14 14),(R (R Z1471 u31 31) u61 61),Z2513,Z3774⟩,⟨(R u82 Z909 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2802 u120 120),Z3929⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4054,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1210,Z2067,(R u63 Z3265 63)⟩,⟨⟨(R u78 Z497 78),Z4156,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1381,(R Z2302 u61 61),Z3602⟩,⟨(R u78 Z705 78),Z1513,Z2598,Z3831⟩,⟨Z963,(R u34 Z1811 34),Z2922,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4073,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1248,Z2109,Z3325⟩,⟨Z536,Z1407,Z2343,Z3644⟩,⟨(R Z747 u31 31),Z1541,(R u56 Z2665 56),Z3880⟩,⟨(R u82 Z1009 82),Z1886,Z2971,Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4016,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1081 18),(R u98 Z1944 98),(R u44 Z3085 44)⟩,⟨⟨Z398,Z4123,Z398,Z398⟩,(R u18 Z1290 18),(R u44 Z2179 44),Z3493⟩,⟨(R Z613 u108 108),Z1439,(R u63 (R u39 Z2399 39) 63),Z3733⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1657 u95 95) u128 128),(R u56 Z2756 56),Z3913⟩⟩,⟨⟨⟨Z139,Z4035,Z139,Z139⟩,(R u119 Z1159 119),(R u39 Z2016 39),(R Z3201 u61 61)⟩,⟨⟨(R u65 Z441 65),Z4141,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1341,(R u44 Z2236 44),Z3564⟩,⟨(R u78 Z652 78),Z1490,(R Z2539 u97 97),Z3789⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z1763 39),(R (R u119 (R Z2855 u103 103) 119) u120 120),Z3933⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4058,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1216,Z2080,(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨Z513,Z4161,Z513,Z513⟩,(R (R Z1392 u95 95) u123 123),(R Z2324 u111 111),Z3616⟩,⟨(R u78 Z714 78),Z1527,(R (R Z2619 u55 55) u59 59),Z3848⟩,⟨Z970,(R u98 Z1829 98),(R (R Z2938 u59 59) u61 61),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4078,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1260,(R Z2115 u97 97),Z3335⟩,⟨Z547,Z1418,Z2361,Z3663⟩,⟨Z777,Z1548,Z2683,Z3884⟩,⟨Z1021,(R (R Z1899 u97 97) u103 103),Z2981,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4020 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1094 18),Z1955,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z403,Z4127,Z403,Z403⟩,(R u18 Z1303 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3500⟩,⟨Z618,Z1446,(R u44 Z2448 44),Z3749⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1669 1) 34),(R u56 Z2768 56),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z185,Z4042,Z185,Z185⟩,(R Z1176 u95 95),(R u56 (R u39 Z2021 39) 56),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4147,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1362 u31 31),(R u44 Z2247 44),Z3578⟩,⟨Z664,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3806⟩,⟨(R Z938 u23 23),Z1781,(R u56 Z2878 56),Z3938⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4063,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1232 u120 120),Z2089,(R u63 (R u56 Z3273 56) 63)⟩,⟨Z522,Z1398,(R (R Z2328 u111 111) u125 125),Z3620⟩,⟨(R u78 Z720 78),(R u78 Z1532 78),(R Z2644 u123 123),Z3860⟩,⟨(R u18 Z983 18),Z1852,(R (R Z2960 u123 123) u125 125),(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z332,Z4091,Z332,Z332⟩,Z1267,(R u44 (R u34 Z2128 34) 44),Z3424⟩,⟨(R Z559 u79 79),Z1424,(R u78 Z2365 78),Z3682⟩,⟨Z785,Z1620,Z2706,(R Z3897 u79 79)⟩,⟨(R Z1044 u23 23),(R u34 Z1906 34),Z2992,(R Z4000 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4007,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1063,(R u34 Z1922 34),Z3003⟩,⟨⟨Z353,(R Z4115 u112 112),Z353,Z353⟩,Z1280,(R u98 Z2152 98),Z3463⟩,⟨Z565,Z1429,(R u63 Z2385 63),Z3703⟩,⟨Z797,(R Z1631 u31 31),(R (R Z2724 u55 55) u61 61),Z3903⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4027 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1113 82),(R (R u39 Z1979 39) u55 55),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u1 Z420 1),(R Z4133 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1322 82),(R u44 Z2226 44),Z3524⟩,⟨Z634,Z1464,Z2499,Z3763⟩,⟨(R u82 Z903 82),(R u98 Z1739 98),Z2799,Z3924⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4049,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u56 Z1201 56),(R (R (R Z2062 u103 103) u112 112) u120 120),(R Z3229 u128 128)⟩,⟨⟨(R u78 Z486 78),Z4152,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1369,(R Z2297 u61 61),Z3595⟩,⟨(R u78 Z702 78),Z1504,(R u98 (R u82 Z2587 82) 98),Z3827⟩,⟨Z952,(R u44 (R u34 Z1801 34) 44),Z2912,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u78 Z281 78),(R Z4070 u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,Z1241,Z2102,Z3321⟩,⟨Z530,Z1403,Z2335,Z3639⟩,⟨Z726,(R u78 Z1538 78),Z2655,Z3874⟩,⟨(R u82 Z1000 82),(R u39 Z1868 39),Z2966,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4013,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1074,(R u98 Z1938 98),Z3016⟩,⟨⟨Z389,Z4119,Z389,Z389⟩,Z1286,Z2170,Z3488⟩,⟨Z599,Z1436,(R u63 Z2394 63),Z3722⟩,⟨Z820,(R (R Z1654 u95 95) u128 128),(R Z2751 u125 125),Z3910⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4032 u23 23),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),Z2011,(R Z3198 u61 61)⟩,⟨⟨(R u1 Z426 1),(R Z4138 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1329 82),(R u44 Z2231 44),Z3553⟩,⟨(R Z643 u14 14),(R (R Z1473 u31 31) u61 61),Z2525,Z3784⟩,⟨(R u82 Z910 82),Z1746,(R u127 (R u119 Z2843 119) 127),Z3930⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4055,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1211,Z2070,(R u63 (R u56 Z3266 56) 63)⟩,⟨⟨(R u78 Z498 78),Z4157,(R u78 Z498 78),(R u78 Z498 78)⟩,(R Z1388 u95 95),Z2309,Z3613⟩,⟨(R u78 Z706 78),Z1515,Z2610,Z3835⟩,⟨Z964,(R u44 (R u34 Z1813 34) 44),(R (R Z2933 u59 59) u61 61),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z300,Z4074,Z300,Z300⟩,Z1251,(R Z2111 u97 97),Z3327⟩,⟨Z541,Z1412,(R Z2351 u14 14),Z3649⟩,⟨(R Z748 u31 31),(R u78 Z1542 78),Z2671,Z3881⟩,⟨(R u82 Z1010 82),Z1887,Z2972,Z3987⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4017 u23 23),Z88,Z88⟩,(R u18 Z1083 18),(R u98 Z1948 98),(R u44 Z3087 44)⟩,⟨⟨Z400,(R Z4124 u112 112),Z400,Z400⟩,(R u18 Z1293 18),Z2185,Z3495⟩,⟨(R Z614 u108 108),Z1440,(R u63 Z2401 63),Z3735⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1663 1) 34),(R u56 Z2757 56),Z3915⟩⟩,⟨⟨⟨Z172,Z4039,Z172,Z172⟩,(R u119 Z1162 119),(R u56 (R u39 Z2017 39) 56),Z3220⟩,⟨⟨(R u65 Z443 65),Z4142,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1343,(R u44 Z2240 44),Z3572⟩,⟨(R u78 Z653 78),(R Z1494 u95 95),Z2541,Z3799⟩,⟨Z917,(R u39 Z1765 39),(R u56 Z2871 56),Z3934⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4059,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1222,Z2083,(R u63 Z3270 63)⟩,⟨⟨Z517,Z4165,Z517,Z517⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3617⟩,⟨(R u78 Z716 78),Z1528,(R (R Z2620 u55 55) u59 59),Z3849⟩,⟨(R u18 Z971 18),(R u98 Z1837 98),Z2947,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4081,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1262,(R u44 (R u34 Z2119 34) 44),Z3337⟩,⟨Z548,Z1420,(R u78 Z2362 78),Z3665⟩,⟨Z782,Z1606,Z2693,Z3885⟩,⟨Z1023,(R (R Z1900 u97 97) u103 103),Z2989,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4023 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1103 82),(R u39 Z1959 39),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z404,Z4128,Z404,Z404⟩,(R u18 Z1306 18),(R (R Z2220 u108 108) u123 123),Z3505⟩,⟨Z630,Z1447,Z2450,Z3756⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1719 34),Z2778,Z3920⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4043,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1182,(R u56 Z2025 56),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4148,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1363 u31 31) u59 59),Z2276,Z3579⟩,⟨(R Z670 u79 79),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3810⟩,⟨(R Z940 u23 23),Z1792,(R u56 (R Z2880 u55 55) 56),Z3939⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4064,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1233 u120 120),Z2091,(R u63 Z3274 63)⟩,⟨Z524,Z1399,Z2329,Z3632⟩,⟨(R u78 Z721 78),Z1533,Z2647,Z3861⟩,⟨(R u18 Z985 18),(R u39 Z1854 39),(R (R Z2961 u123 123) u125 125),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R (R Z348 u79 79) u103 103),Z4093,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1268,(R u44 (R u34 Z2131 34) 44),Z3445⟩,⟨(R Z560 u79 79),Z1425,(R u78 Z2374 78),Z3684⟩,⟨Z786,Z1623,Z2707,Z3899⟩,⟨(R Z1046 u23 23),(R u34 Z1910 34),Z2994,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4008,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1064,(R u98 Z1932 98),Z3004⟩,⟨⟨Z361,Z4116,Z361,Z361⟩,Z1282,(R u98 Z2160 98),Z3464⟩,⟨Z593,Z1430,(R u63 Z2388 63),Z3704⟩,⟨(R u78 Z814 78),Z1643,(R (R Z2726 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4028 u23 23),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1115 82),(R (R u39 Z1982 39) u55 55),Z3177⟩,⟨⟨(R u1 Z421 1),(R Z4134 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1323 82),(R u44 Z2228 44),Z3525⟩,⟨Z637,(R (R Z1469 u31 31) u61 61),Z2511,Z3764⟩,⟨(R u82 Z906 82),(R u98 Z1740 98),(R Z2800 u120 120),Z3925⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4050,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u56 Z1202 56),Z2064,(R u63 Z3235 63)⟩,⟨⟨Z489,Z4153,Z489,Z489⟩,Z1370,(R Z2299 u61 61),Z3596⟩,⟨(R u78 Z703 78),Z1507,Z2594,Z3829⟩,⟨Z960,(R u34 Z1802 34),Z2920,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4071,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1242,Z2103,Z3323⟩,⟨Z531,Z1404,Z2337,Z3641⟩,⟨Z729,Z1539,Z2656,Z3875⟩,⟨(R u82 Z1007 82),Z1872,Z2968,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4014,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1076,(R u98 Z1942 98),Z3017⟩,⟨⟨Z391,Z4121,Z391,Z391⟩,Z1287,(R u44 Z2172 44),Z3489⟩,⟨Z605,Z1437,(R u63 (R u39 Z2396 39) 63),Z3726⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1655 u95 95) u128 128),Z2753,Z3911⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4033 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1126,(R u39 Z2013 39),(R Z3199 u61 61)⟩,⟨⟨(R u65 Z437 65),(R Z4139 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1332 82),(R u44 Z2233 44),Z3559⟩,⟨(R u78 Z650 78),Z1478,(R Z2537 u97 97),Z3786⟩,⟨(R u82 Z912 82),(R u39 Z1752 39),(R u127 (R u119 Z2847 119) 127),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4056 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1213,Z2076,(R u63 Z3267 63)⟩,⟨⟨(R Z509 u66 66),Z4159,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1389 u95 95) u123 123),Z2311,Z3614⟩,⟨(R u78 Z711 78),(R Z1525 u14 14),(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨Z966,(R u98 Z1826 98),(R (R Z2934 u59 59) u61 61),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z305,Z4076,Z305,Z305⟩,Z1254,(R Z2112 u97 97),Z3328⟩,⟨Z542,Z1413,(R Z2354 u14 14),Z3651⟩,⟨(R Z749 u31 31),(R u78 Z1545 78),Z2681,Z3882⟩,⟨(R u82 Z1011 82),Z1888,Z2977,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4018 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1087 18),(R u98 Z1949 98),(R u44 Z3091 44)⟩,⟨⟨Z401,Z4125,Z401,Z401⟩,(R u18 Z1297 18),(R Z2196 u59 59),Z3496⟩,⟨(R Z616 u108 108),Z1441,(R u63 (R u39 Z2402 39) 63),Z3739⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1666 1) 34),Z2762,Z3916⟩⟩,⟨⟨⟨Z175,Z4040,Z175,Z175⟩,(R u119 Z1168 119),(R u56 (R u39 Z2019 39) 56),Z3221⟩,⟨⟨(R u65 Z446 65),Z4143,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1344,(R u44 Z2241 44),Z3574⟩,⟨(R u78 Z654 78),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨Z926,Z1770,(R u56 Z2872 56),Z3935⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4060,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1225,Z2086,(R u63 Z3271 63)⟩,⟨⟨Z518,Z4166,Z518,Z518⟩,Z1394,(R (R Z2326 u111 111) u125 125),Z3618⟩,⟨(R u78 Z718 78),(R u78 Z1529 78),Z2623,Z3854⟩,⟨(R u18 Z972 18),(R u98 Z1841 98),Z2948,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u39 Z318 39),Z4083,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1264,(R u34 Z2122 34),Z3339⟩,⟨Z554,Z1421,Z2363,Z3670⟩,⟨Z783,Z1617,(R Z2696 u120 120),Z3886⟩,⟨Z1032,(R (R Z1901 u97 97) u103 103),Z2990,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4024 u23 23),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1107 82),(R u39 Z1962 39),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z405,Z4130,Z405,Z405⟩,Z1311,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3517⟩,⟨Z631,Z1452,(R u44 Z2453 44),Z3758⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R Z1729 u2 2) 34),Z2787,Z3921⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4044,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u56 Z1197 56),(R u56 Z2028 56),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4149,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1364 u31 31) u59 59),Z2281,Z3582⟩,⟨(R u78 Z699 78),Z1500,(R u98 (R u82 Z2577 82) 98),Z3813⟩,⟨Z948,(R (R Z1793 u97 97) u103 103),(R u56 (R Z2881 u55 55) 56),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4065,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1235,Z2093,Z3317⟩,⟨Z525,Z1400,Z2330,Z3633⟩,⟨(R u78 Z722 78),(R u78 Z1534 78),(R u56 Z2652 56),Z3866⟩,⟨(R u82 Z997 82),(R u39 Z1855 39),(R Z2962 u123 123),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R (R Z350 u79 79) u103 103),Z4097,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1273,(R u34 Z2134 34),Z3446⟩,⟨(R Z561 u79 79),Z1426,(R u78 Z2375 78),Z3686⟩,⟨Z787,(R Z1628 u31 31),Z2719,(R Z3900 u23 23)⟩,⟨Z1051,(R u34 Z1911 34),Z2995,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4011,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1069,(R u98 Z1936 98),Z3013⟩,⟨⟨Z363,Z4117,Z363,Z363⟩,Z1283,(R u98 Z2161 98),Z3465⟩,⟨Z594,Z1432,(R u63 (R u39 Z2390 39) 63),Z3706⟩,⟨(R u78 Z815 78),Z1649,(R u119 Z2727 119),Z3908⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4029 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1119 82),(R (R u39 Z1983 39) u55 55),Z3194⟩,⟨⟨(R u1 Z423 1),(R Z4135 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1325 82),(R u44 Z2229 44),Z3546⟩,⟨(R Z639 u14 14),(R (R Z1470 u31 31) u61 61),Z2512,Z3773⟩,⟨(R u82 Z907 82),(R u98 Z1742 98),(R Z2801 u120 120),Z3926⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4051,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1203 u23 23),Z2065,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u78 Z491 78),Z4155,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1375,(R Z2300 u61 61),Z3598⟩,⟨(R u78 Z704 78),Z1509,Z2597,Z3830⟩,⟨Z961,(R u44 (R u34 Z1810 34) 44),Z2921,(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4072,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1247,Z2106,Z3324⟩,⟨Z532,Z1406,Z2341,Z3642⟩,⟨Z735,(R u78 Z1540 78),(R u56 Z2664 56),Z3879⟩,⟨(R u82 Z1008 82),Z1877,Z2969,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4015,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1077 18),(R u98 Z1943 98),Z3071⟩,⟨⟨Z395,Z4122,Z395,Z395⟩,Z1288,(R u44 Z2174 44),Z3491⟩,⟨Z612,Z1438,(R u63 Z2398 63),Z3730⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1656 u95 95) u128 128),(R u56 Z2755 56),Z3912⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4034,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1156,(R u56 (R u39 Z2014 39) 56),(R Z3200 u61 61)⟩,⟨⟨(R u65 Z440 65),(R Z4140 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1337,(R u44 Z2235 44),Z3560⟩,⟨(R u78 Z651 78),Z1481,(R Z2538 u97 97),Z3787⟩,⟨(R u82 Z914 82),Z1756,(R u127 (R u119 Z2850 119) 127),Z3932⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4057,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1214,Z2077,(R u63 Z3268 63)⟩,⟨⟨Z512,Z4160,Z512,Z512⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3615⟩,⟨(R u78 Z713 78),(R Z1526 u14 14),(R (R Z2616 u55 55) u59 59),Z3842⟩,⟨Z967,(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4077,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1259,(R Z2114 u97 97),Z3333⟩,⟨Z546,Z1415,(R Z2355 u14 14),Z3661⟩,⟨(R Z750 u31 31),(R u78 Z1546 78),Z2682,Z3883⟩,⟨(R u82 Z1012 82),Z1898,Z2978,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4019 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1089 18),(R u98 Z1950 98),(R Z3093 u59 59)⟩,⟨⟨Z402,Z4126,Z402,Z402⟩,(R u18 Z1299 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3498⟩,⟨(R Z617 u108 108),Z1444,(R u44 Z2446 44),Z3745⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1668 1) 34),(R u56 Z2767 56),Z3917⟩⟩,⟨⟨⟨Z184,(R Z4041 u112 112),Z184,Z184⟩,(R u119 Z1171 119),(R u39 Z2020 39),Z3222⟩,⟨⟨(R u65 Z447 65),Z4144,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1355,(R u44 Z2242 44),Z3575⟩,⟨Z663,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3803⟩,⟨Z937,Z1780,(R u56 Z2875 56),Z3937⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4062,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1231 u120 120),Z2088,(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨Z519,Z4167,Z519,Z519⟩,Z1395,(R Z2327 u125 125),Z3619⟩,⟨(R u78 Z719 78),Z1530,Z2630,Z3858⟩,⟨(R u18 Z981 18),(R Z1850 u108 108),(R (R Z2959 u123 123) u125 125),(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z329,Z4088,Z329,Z329⟩,Z1265,(R u34 Z2125 34),Z3341⟩,⟨Z558,Z1423,(R u78 Z2364 78),Z3680⟩,⟨Z784,Z1618,Z2700,Z3895⟩,⟨Z1043,Z1905,Z2991,(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4025 u23 23) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1108 82),(R u39 Z1965 39),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z406,Z4131,Z406,Z406⟩,(R u82 Z1316 82),(R (R Z2222 u111 111) u123 123),Z3519⟩,⟨Z632,Z1453,Z2459,Z3759⟩,⟨(R u82 Z901 82),(R u98 Z1735 98),Z2788,(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z194,Z4045,Z194,Z194⟩,(R u56 Z1198 56),(R u56 Z2031 56),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z455,Z4150,Z455,Z455⟩,(R (R Z1366 u31 31) u59 59),Z2285,Z3589⟩,⟨(R u78 Z700 78),Z1501,(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨Z949,(R (R Z1795 u97 97) u103 103),(R u56 (R Z2883 u55 55) 56),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z244,Z4068,Z244,Z244⟩,Z1236,Z2094,Z3318⟩,⟨Z528,Z1401,Z2331,Z3635⟩,⟨(R u78 Z723 78),Z1535,(R u56 Z2653 56),Z3868⟩,⟨(R u82 Z998 82),(R u39 Z1866 39),(R (R Z2964 u123 123) u125 125),(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R (R Z351 u79 79) u103 103),Z4099,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1274,(R u98 Z2148 98),Z3460⟩,⟨(R Z563 u79 79),Z1427,(R Z2376 u112 112),Z3688⟩,⟨Z795,(R Z1629 u31 31),(R (R Z2721 u55 55) u61 61),Z3901⟩,⟨Z1057,(R u34 Z1916 34),Z2997,Z4005⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
