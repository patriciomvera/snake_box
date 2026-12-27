import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2546965 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10604068894) (lf 90119) (lf 90119)) (lf 1400875) (lf 13826089098) (lf 63228563054643)) (node (node (lf 44532435656719) (lf 14362001475) (lf 44532435656719) (lf 44532435656719)) (lf 106114751783057) (lf 63228026183699) (lf 3359007)) (node (lf 48932092846089) (lf 35737953558569) (lf 50033349713947) (lf 3408215)) (node (lf 106113677910161) (lf 106115221553312) (lf 127008761233574) (lf 86871082516496))) (node (node (node (lf 4764917767) (lf 1876003) (lf 4764917767) (lf 4764917767)) (lf 3288702989) (lf 15906611405) (lf 134705476960436)) (node (node (lf 3422773267) (lf 136353267253326) (lf 3422773267) (lf 3422773267)) (lf 63225610002451) (lf 14564368595) (lf 3359023)) (node (lf 10671579283) (lf 136901614297257) (lf 14832795852) (lf 3539297)) (node (lf 827445) (lf 56630151028807) (lf 136904835915945) (lf 136349106503696))) (node (node (node (lf 13624254603) (lf 11677679662) (lf 13624254603) (lf 13624254603)) (lf 26941189316623) (lf 13960339658) (lf 1121530463204868280)) (node (node (lf 117110136348821) (lf 15435874405) (lf 117110136348821) (lf 117110136348821)) (lf 7852236853) (lf 12617996333166656897046) (lf 3522871)) (node (lf 18144022421519) (lf 1400987) (lf 5973352481) (lf 3408241)) (node (lf 30239724199943) (lf 127008023044231) (lf 1941613) (lf 16107044888))) (node (node (node (lf 918828892453707914) (lf 12214681654) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416622097) (lf 132505178595533) (lf 3326211)) (node (node (lf 47830836371463) (lf 16643981418) (lf 47830836371463) (lf 47830836371463)) (lf 30239992635415) (lf 8120901719) (lf 3211591)) (node (lf 2214846493) (lf 35738222010417) (lf 893029) (lf 3219847)) (node (lf 3288670247) (lf 14027399305) (lf 62129454063665) (lf 10469851164)))) (node (node (node (node (lf 1335431) (lf 11677319203) (lf 1335431) (lf 1335431)) (lf 10994466657705893576714) (lf 6241787981) (lf 1666395090623021106)) (node (node (lf 114910844559501) (lf 868419) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607917) (lf 14363033811) (lf 3490079)) (node (lf 17044376608787) (lf 66524279136281) (lf 12765570287405265141786) (lf 3211609)) (node (lf 105563922088080) (lf 680003) (lf 62129454243881) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 868387) (lf 13355901063) (lf 13355901063)) (lf 12684992683) (lf 1695823) (lf 66527500640313)) (node (node (lf 12013707411) (lf 126458199326806) (lf 12013707411) (lf 12013707411)) (lf 100617462112403) (lf 14832836821) (lf 3522863)) (node (lf 33537319477275) (lf 1116998273120780468) (lf 778327) (lf 3457383)) (node (lf 1482915) (lf 56630151012359) (lf 9150666052579048063176) (lf 1335320))) (node (node (node (lf 909820593553113227) (lf 11677810734) (lf 909820593553113227) (lf 909820593553113227)) (lf 1360113478899384334) (lf 5436465229) (lf 7315628093)) (node (node (lf 1237015) (lf 16107044965) (lf 1237015) (lf 1237015)) (lf 16443154611) (lf 119311441748119) (lf 3375425)) (node (lf 10551960966121102983182) (lf 4362575917) (lf 1585318752055590944) (lf 3359091)) (node (lf 88859811120682653817520134) (lf 5436416071) (lf 7315742797) (lf 10469269532))) (node (node (node (lf 25840603766799) (lf 12885450816) (lf 25840603766799) (lf 25840603766799)) (lf 62126769446957) (lf 132505178595473) (lf 3514795)) (node (lf 118208171532435) (lf 1396146124410372118) (lf 8120901717) (lf 3195211)) (node (lf 35736342749201) (lf 1441187618913452064) (lf 1941733) (lf 3441021)) (node (lf 3288670217) (lf 50033081294923) (lf 1657386792259289136) (lf 10603487262)))) (node (node (node (node (lf 89070240874630) (lf 12885426211) (lf 89070240874630) (lf 89070240874630)) (lf 11611234443) (lf 6241755149) (lf 7852679253)) (node (node (lf 936845490254913676) (lf 117661569302606) (lf 936845490254913676) (lf 936845490254913676)) (lf 132503030800529) (lf 1744981) (lf 3227941)) (node (lf 50029859659787) (lf 66524816023593) (lf 761947) (lf 3490139)) (node (lf 352291) (lf 1679561) (lf 66528037642281) (lf 117657408552976))) (node (node (node (lf 1138699) (lf 933923) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 43435743043599) (lf 1693419987324829752)) (node (node (lf 14161207443) (lf 136353804124246) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 14832803989) (lf 3277107)) (node (lf 6936696433977169445004) (lf 12685041835) (lf 6376087631) (lf 3342697)) (node (lf 1482925) (lf 98531217821732469624815622) (lf 59930565173323) (lf 548888))) (node (node (node (lf 95118293049483) (lf 105565330604086) (lf 95118293049483) (lf 95118293049483)) (lf 96768768688294) (lf 5436465169) (lf 208914457788476)) (node (node (lf 30238650343447) (lf 16643981413) (lf 30238650343447) (lf 30238650343447)) (lf 12685058197) (lf 118761685926038) (lf 3522881)) (node (lf 87971601793174) (lf 12953559213) (lf 63229100089443) (lf 3342709)) (node (lf 127005875314855) (lf 7047094345) (lf 110016382146554406048989228) (lf 105563585773596))) (node (node (node (lf 43432789794827) (lf 12885729344) (lf 43432789794827) (lf 43432789794827)) (lf 91882494582086001678942224) (lf 1080978823225868432) (lf 3490065)) (node (lf 118209782210711) (lf 100617327796375) (lf 8120901657) (lf 3490127)) (node (lf 35736342732817) (lf 106115557171377) (lf 1612345848116297798) (lf 3383707)) (node (lf 12416524455) (lf 50033081278475) (lf 132506990739664) (lf 105563719991326)))) (node (node (node (node (lf 1543626759) (lf 14362001443) (lf 1543626759) (lf 1543626759)) (lf 3288703019) (lf 13758980237) (lf 112434528969722038816768052)) (node (node (lf 3422724115) (lf 126457662455886) (lf 3422724115) (lf 3422724115)) (lf 8855301943827497287824) (lf 6241853525) (lf 3162411)) (node (lf 87421711769739) (lf 106115288719541) (lf 6241869853) (lf 3440993)) (node (lf 1400995) (lf 1876181) (lf 136905372803303) (lf 126453501706256))) (node (node (node (lf 2885902347) (lf 105564793733166) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 12322848423038629232654) (lf 136905574121656)) (node (node (lf 7748434236364146507923) (lf 868442) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094107701) (lf 48934106587207) (lf 3408183)) (node (lf 8117414155484147122316) (lf 1548443) (lf 6375989279) (lf 3244397)) (node (lf 1368103) (lf 127008023060679) (lf 1630362445917470794) (lf 827416))) (node (node (node (lf 112711552868493) (lf 12214550582) (lf 112711552868493) (lf 112711552868493)) (lf 1450033) (lf 7583965257) (lf 3195139)) (node (node (lf 30238650327059) (lf 15435972710) (lf 30238650327059) (lf 30238650327059)) (lf 1499191) (lf 1777753) (lf 3227973)) (node (lf 1318945) (lf 106115557138589) (lf 15302680738) (lf 3424633)) (node (lf 127005875298439) (lf 15638012103) (lf 130307430383788) (lf 10469720092))) (node (node (node (lf 43433863536647) (lf 131954281152576) (lf 43433863536647) (lf 43433863536647)) (lf 132503030849709) (lf 63228026200147) (lf 3522841)) (node (lf 963870386419851410) (lf 100617260679318) (lf 119311374647496) (lf 3277139)) (node (lf 4362346521) (lf 869298094524989600) (lf 128108608413863) (lf 3506559)) (node (lf 15637815465) (lf 99740291179273090748661770) (lf 1085497268139327664) (lf 10603937822))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131951999451166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 25841543503883) (lf 1679437) (lf 1666395641519816786)) (node (node (lf 44533509398543) (lf 737347) (lf 44533509398543) (lf 44533509398543)) (lf 132504104607919) (lf 102157552558725185994768402) (lf 3408159)) (node (lf 84628054252200188107210772) (lf 35737953558553) (lf 12765570287955625001034) (lf 3424599)) (node (lf 106113677893777) (lf 869298094524989600) (lf 1908841) (lf 9663963152))) (node (node (node (lf 4765048839) (lf 1335397) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 14832738445) (lf 2039929)) (node (node (lf 5570256915) (lf 14362034262) (lf 5570256915) (lf 5570256915)) (lf 11289650596080848748562) (lf 14832804051) (lf 3440943)) (node (lf 10671579275) (lf 136902151184565) (lf 14832795804) (lf 3309923)) (node (lf 10773348927599370633250) (lf 56630687899719) (lf 136905372803273) (lf 10469212184))) (node (node (node (lf 11476885643) (lf 11677769774) (lf 11476885643) (lf 11476885643)) (lf 25841409253391) (lf 13960339654) (lf 7852630109)) (node (node (lf 98966516703378) (lf 15436914790) (lf 98966516703378) (lf 98966516703378)) (lf 12416622771) (lf 12617996333166656798742) (lf 3211577)) (node (lf 17044242358287) (lf 103366039781530) (lf 1585318752055656528) (lf 3457393)) (node (lf 56628540203047) (lf 963883583378350214) (lf 7584194667) (lf 933912))) (node (node (node (lf 17043571204107) (lf 131953610063926) (lf 17043571204107) (lf 17043571204107)) (lf 62126769446959) (lf 114912858316945) (lf 3350935)) (node (node (lf 47832447049751) (lf 16107061360) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501828646) (lf 5973401625) (lf 3293511)) (node (lf 18144022437905) (lf 35738221944865) (lf 958565) (lf 3375485)) (node (lf 3825541159) (lf 15638143177) (lf 1657386792527921232) (lf 131951865233436)))) (node (node (node (node (lf 1204363) (lf 11678277678) (lf 1204363) (lf 1204363)) (lf 10994736873683535806474) (lf 7315529805) (lf 2007157)) (node (node (lf 114910844690577) (lf 16107044931) (lf 114910844690577) (lf 114910844690577)) (lf 132503030833297) (lf 117661972979858) (lf 3522847)) (node (lf 17044376608779) (lf 35737953542169) (lf 1810525) (lf 3359067)) (node (lf 105563922071696) (lf 811075) (lf 66527500755017) (lf 105562780467216))) (node (node (node (lf 13356032135) (lf 1335402) (lf 13356032135) (lf 13356032135)) (lf 15906218155) (lf 44535523139655) (lf 1693419988130267224)) (node (node (lf 14161191059) (lf 14362165334) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 16443449557) (lf 3211569)) (node (lf 51129505521691) (lf 1116994424628740264) (lf 778319) (lf 3178857)) (node (lf 1417385) (lf 56630687883271) (lf 8855486620552901755048) (lf 11677319192))) (node (node (node (lf 86321394720907) (lf 131953073193006) (lf 86321394720907) (lf 86321394720907)) (lf 1360112928808026126) (lf 62127843434573) (lf 208914994790492)) (node (node (lf 17044108140563) (lf 16108003440) (lf 17044108140563) (lf 17044108140563)) (lf 12685090997) (lf 119311441649815) (lf 3408193)) (node (lf 10551960966121102950414) (lf 4362575901) (lf 1585318751787155488) (lf 3391859)) (node (lf 100617059377319) (lf 5973286983) (lf 7315742765) (lf 10940022812))) (node (node (node (lf 43432789811215) (lf 113262583201856) (lf 43432789811215) (lf 43432789811215)) (lf 35737416572945) (lf 132505178579089) (lf 3547567)) (node (lf 118209782145171) (lf 101717107957927) (lf 5973385241) (lf 3342667)) (node (lf 2214846481) (lf 1441187618913386528) (lf 2007269) (lf 3473789)) (node (lf 7046832169) (lf 58829174317131) (lf 132507057856721) (lf 10940039198)))) (node (node (node (node (lf 1105927) (lf 12886237248) (lf 1105927) (lf 1105927)) (lf 11745452171) (lf 14027432139) (lf 7852679221)) (node (node (lf 936845490254913672) (lf 13825163342) (lf 936845490254913672) (lf 936845490254913672)) (lf 132504104607889) (lf 5973385299) (lf 3309861)) (node (lf 10404098780955983101962) (lf 66524816023577) (lf 6241869853) (lf 3318163)) (node (lf 417827) (lf 1745097) (lf 108807456308923179341512744) (lf 9664413712))) (node (node (node (lf 1812062219) (lf 1335410) (lf 1812062219) (lf 1812062219)) (lf 12684992653) (lf 12322848423588720623686) (lf 136905641238745)) (node (node (lf 12013756563) (lf 827482) (lf 12013756563) (lf 12013756563)) (lf 3825639475) (lf 16443416725) (lf 3309875)) (node (lf 8117288054694580748428) (lf 1548467) (lf 6376087583) (lf 3359083)) (node (lf 1876141) (lf 118211393167559) (lf 59930565173291) (lf 13825064984))) (node (node (node (lf 112710479093899) (lf 12214362166) (lf 112710479093899) (lf 112710479093899)) (lf 11812593834) (lf 62127843434513) (lf 3129438)) (node (node (lf 47830836387863) (lf 16644874360) (lf 47830836387863) (lf 47830836387863)) (lf 16443220149) (lf 972895731106496662) (lf 3547567)) (node (lf 10738720922) (lf 12953559197) (lf 106993846205060452603936802) (lf 3252619)) (node (lf 100617059360903) (lf 7047159881) (lf 132507057627309) (lf 10469531676))) (node (node (node (lf 43433863536651) (lf 15369502784) (lf 43433863536651) (lf 43433863536651)) (lf 91882494649641645356941328) (lf 1728595) (lf 3522833)) (node (lf 118209782145159) (lf 101167352135846) (lf 103972048106303450790821912) (lf 3539279)) (node (lf 2214830097) (lf 106115557171361) (lf 1612345848116297766) (lf 3408255)) (node (lf 11342766217) (lf 58829174300683) (lf 132506990739632) (lf 10603749406)))) (node (node (node (node (lf 2617368583) (lf 14362632278) (lf 2617368583) (lf 2617368583)) (lf 4094009387) (lf 14832771277) (lf 136905641074869)) (node (node (lf 1812127763) (lf 13825294414) (lf 1812127763) (lf 1812127763)) (lf 8855301943827363070096) (lf 7852466261) (lf 3244331)) (node (lf 10671595675) (lf 136901614297269) (lf 761941) (lf 3473761)) (node (lf 1466531) (lf 125358554317000) (lf 132506789404873) (lf 9664544784))) (node (node (node (lf 5033385995) (lf 11677491246) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 114912858300615) (lf 136905573990584)) (node (node (lf 1220629) (lf 16107044954) (lf 1220629) (lf 1220629)) (lf 3825639445) (lf 48934106587159) (lf 3424567)) (node (lf 1302559) (lf 12013887643) (lf 6241853521) (lf 3309933)) (node (lf 30239724216359) (lf 127008023109831) (lf 1630362445917470762) (lf 1875992))) (node (node (node (lf 112711552966797) (lf 12214640694) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622125) (lf 5436416017) (lf 3227907)) (node (node (lf 47830836371475) (lf 136354877866086) (lf 47830836371475) (lf 47830836371475)) (lf 31339772796967) (lf 5973401685) (lf 3293509)) (node (lf 18144022470681) (lf 106115557073053) (lf 1876069) (lf 3449251)) (node (lf 6715398561535624495238) (lf 13490512009) (lf 1974385) (lf 10469810204))) (node (node (node (lf 43433863667727) (lf 12885835840) (lf 43433863667727) (lf 43433863667727)) (lf 106114751783081) (lf 63228026216531) (lf 3244315)) (node (lf 963870385950048390) (lf 1515577) (lf 136354006204616) (lf 3293523)) (node (lf 4362346513) (lf 106115490054320) (lf 127558852821190) (lf 3539327)) (node (lf 12416524425) (lf 113813212455051) (lf 64329148555347) (lf 10604027934))))) (node (node (node (node (node (lf 1138823) (lf 10604134430) (lf 1138823) (lf 1138823)) (lf 58827026571307) (lf 5436448843) (lf 1666395641519816754)) (node (node (lf 82209907429036952849072136) (lf 1876035) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030849681) (lf 102158438002440724053245970) (lf 3440927)) (node (lf 84628054252200188107210760) (lf 66524816023607) (lf 12765570287955625000986) (lf 3490135)) (node (lf 88521290514576) (lf 581699) (lf 66528037642343) (lf 10939924496))) (node (node (node (lf 13355786375) (lf 15435874339) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 15906480269) (lf 66528306077785)) (node (node (lf 5570453523) (lf 14362124374) (lf 5570453523) (lf 5570453523)) (lf 11289920812058490978322) (lf 16443416787) (lf 3457327)) (node (lf 711654513434574986) (lf 136902151184553) (lf 14832730268) (lf 3342691)) (node (lf 1384611) (lf 56630687948871) (lf 136905372803241) (lf 10603446296))) (node (node (node (lf 13624369291) (lf 15369355310) (lf 13624369291) (lf 13624369291)) (lf 1360113478899417126) (lf 13893189830) (lf 7852630077)) (node (node (lf 116558702747794) (lf 868453) (lf 116558702747794) (lf 116558702747794)) (lf 12685058227) (lf 12617996332616565440534) (lf 3244349)) (node (lf 86441664234464075638292494) (lf 1548349) (lf 12986931216839938277408) (lf 3482023)) (node (lf 56628003266567) (lf 1035941177416278150) (lf 62129722712141) (lf 16643981336))) (node (node (node (lf 25839664226311) (lf 12214747190) (lf 25839664226311) (lf 25839664226311)) (lf 62125695688721) (lf 132505178595529) (lf 3449251)) (node (node (lf 47832446984199) (lf 136355548954736) (lf 47832446984199) (lf 47832446984199)) (lf 1396146674501828630) (lf 66526426882121) (lf 3342663)) (node (lf 35736342749209) (lf 35737953509409) (lf 1876195) (lf 3391869)) (node (lf 7046766631) (lf 15638012041) (lf 1657386792527921200) (lf 10469916700)))) (node (node (node (node (lf 1335435) (lf 12214255651) (lf 1335435) (lf 1335435)) (lf 11745468587) (lf 5436448781) (lf 8121131123)) (node (node (lf 792721505079361672) (lf 933955) (lf 792721505079361672) (lf 792721505079361672)) (lf 106114751733905) (lf 14228807826) (lf 3178789)) (node (lf 50029859676187) (lf 66524816023605) (lf 6241869909) (lf 3391835)) (node (lf 1335331) (lf 696397) (lf 66527500754985) (lf 9664225296))) (node (node (node (lf 22541666230281) (lf 16107044899) (lf 22541666230281) (lf 22541666230281)) (lf 12685025453) (lf 44535523139599) (lf 1693419988130267192)) (node (node (lf 10403111059) (lf 131955757547606) (lf 10403111059) (lf 10403111059)) (lf 12282388627) (lf 14564368533) (lf 3244337)) (node (lf 85837127663781805736280084) (lf 1116998273120780456) (lf 778271) (lf 3211625)) (node (lf 1482921) (lf 98530627489893313900199942) (lf 9150634525732254580904) (lf 12214255640))) (node (node (node (lf 95117487743115) (lf 11677876270) (lf 95117487743115) (lf 95117487743115)) (lf 97318524510375) (lf 5436465225) (lf 208914994790460)) (node (node (lf 47830433718291) (lf 933989) (lf 47830433718291) (lf 47830433718291)) (lf 12416622741) (lf 118211661586583) (lf 3440961)) (node (lf 10551960965571011592206) (lf 11658630518499183001628) (lf 1585317652275527712) (lf 3424627)) (node (lf 127005338443943) (lf 7047028807) (lf 7584194637) (lf 95667980976156))) (node (node (node (lf 43433863553039) (lf 117660629778496) (lf 43433863553039) (lf 43433863553039)) (lf 62126769446953) (lf 132505178546321) (lf 3383707)) (node (lf 100615985488007) (lf 101717107957911) (lf 8120901705) (lf 3359055)) (node (lf 4362346527) (lf 1441187618644951072) (lf 1892455) (lf 3539325)) (node (lf 7046897705) (lf 58829979623499) (lf 132507057856689) (lf 95668115193886)))) (node (node (node (node (lf 1006706695) (lf 13825064995) (lf 1006706695) (lf 1006706695)) (lf 783720904639398026) (lf 14832738507) (lf 8121131093)) (node (node (lf 1204243) (lf 13825253454) (lf 1204243) (lf 1204243)) (lf 8855234388183685070992) (lf 6241820755) (lf 3326245)) (node (lf 10404368996933625331722) (lf 66524279021593) (lf 6241869909) (lf 3375457)) (node (lf 811043) (lf 1876169) (lf 108807751456828358694338600) (lf 9664503824))) (node (node (node (lf 2885804043) (lf 16643981347) (lf 2885804043) (lf 2885804043)) (lf 15906349229) (lf 12322848423588720623630) (lf 136904835801273)) (node (node (lf 14161240211) (lf 1876058) (lf 14161240211) (lf 14161240211)) (lf 4094074931) (lf 9003002018649834406036) (lf 3326259)) (node (lf 8117414157133615939732) (lf 12684976283) (lf 6376054863) (lf 3391851)) (node (lf 1876149) (lf 127007486189767) (lf 59930564976683) (lf 14362001432))) (node (node (node (lf 112711552835723) (lf 113261912113206) (lf 112711552835723) (lf 112711552835723)) (lf 11812593830) (lf 7583965261) (lf 3162371)) (node (node (lf 30238247673863) (lf 15435907174) (lf 30238247673863) (lf 30238247673863)) (lf 16443154581) (lf 118761685827734) (lf 3178821)) (node (lf 10738720918) (lf 12685058205) (lf 106994141352965631956762658) (lf 3375481)) (node (lf 127005875364007) (lf 14027399367) (lf 131957302001868) (lf 113260167282716))) (node (node (node (lf 25840603750407) (lf 126456722931776) (lf 25840603750407) (lf 25840603750407)) (lf 106114751783085) (lf 50033618231379) (lf 3424537)) (node (lf 819742003734659206) (lf 101167352135830) (lf 136903762043093) (lf 3244369)) (node (lf 4362346525) (lf 106115557105825) (lf 1612345848116068390) (lf 3441023)) (node (lf 15637749927) (lf 58829979607051) (lf 132506990543024) (lf 113260301500446)))) (node (node (node (node (lf 4764852231) (lf 737315) (lf 4764852231) (lf 4764852231)) (lf 7315234859) (lf 15906513101) (lf 136355885383892)) (node (node (lf 3422740499) (lf 131955220676686) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 5973385237) (lf 3309867)) (node (lf 10537361555) (lf 106115288719529) (lf 761933) (lf 3490145)) (node (lf 1859747) (lf 1630279) (lf 132506789404841) (lf 131951059927056))) (node (node (node (lf 5033517067) (lf 113261375242286) (lf 5033517067) (lf 5033517067)) (lf 26941189349415) (lf 114363102478534) (lf 1121530463204868280)) (node (node (lf 99516339626131) (lf 933978) (lf 99516339626131) (lf 99516339626131)) (lf 7852204085) (lf 48934106488855) (lf 3473719)) (node (lf 18144022454295) (lf 1466539) (lf 6241853473) (lf 3285391)) (node (lf 56628003282983) (lf 118211393151111) (lf 1630362445917274154) (lf 15435874328))) (node (node (node (lf 918820095555379338) (lf 15369420854) (lf 918820095555379338) (lf 918820095555379338)) (lf 35737416622121) (lf 7583965201) (lf 3260675)) (node (node (lf 47832446984211) (lf 16107044970) (lf 47832446984211) (lf 47832446984211)) (lf 31339772796951) (lf 66526426882133) (lf 3342661)) (node (lf 18144022470673) (lf 864795044384964764) (lf 827491) (lf 3506553)) (node (lf 8486285992611741450374) (lf 14564335817) (lf 62129722695761) (lf 15369207836))) (node (node (node (lf 81605370723237347941498886) (lf 136352327729216) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 97318524493969) (lf 50033618214931) (lf 3293467)) (node (lf 963870386419851398) (lf 35737953558581) (lf 51133398278171) (lf 3342675)) (node (lf 88521357631633) (lf 106115490054304) (lf 127558852821158) (lf 9663873040)) (node (lf 15637881001) (lf 13826097355) (lf 64329148555315) (lf 15369224222))))) (node (node (node (node (node (lf 1204359) (lf 136350046027806) (lf 1204359) (lf 1204359)) (lf 58827026554891) (lf 6241755211) (lf 1666395641519685682)) (node (node (lf 82209907429036952849055752) (lf 15435874371) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751766673) (lf 118211795902611) (lf 3473695)) (node (lf 1269787) (lf 66524279136297) (lf 12765570287955624935450) (lf 3539287)) (node (lf 105563922088092) (lf 614467) (lf 62129454243913) (lf 95667175669776))) (node (node (node (lf 11208417415) (lf 15436374118) (lf 11208417415) (lf 11208417415)) (lf 11879686315) (lf 8707854109071898132620) (lf 66528305946681)) (node (node (lf 10134659219) (lf 15369683030) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 14295916693) (lf 3506479)) (node (lf 1286173) (lf 864792845495992488) (lf 778331) (lf 3424615)) (node (lf 1417379) (lf 47834057990151) (lf 136904835670185) (lf 286744))) (node (node (node (lf 13624500363) (lf 126455514972206) (lf 13624500363) (lf 13624500363)) (lf 1360113478899417102) (lf 1712209) (lf 7852499005)) (node (node (lf 116560313360530) (lf 1876074) (lf 116560313360530) (lf 116560313360530)) (lf 12148170901) (lf 119311441748167) (lf 3350935)) (node (lf 10551960966121102983190) (lf 4362575925) (lf 1585318752055656480) (lf 3506545)) (node (lf 56628540137479) (lf 1035945575462789254) (lf 62129722712109) (lf 86871887822876))) (node (node (node (lf 43431850270727) (lf 136351656640566) (lf 43431850270727) (lf 43431850270727)) (lf 35737416605713) (lf 114912858284177) (lf 3482023)) (node (node (lf 100615985488019) (lf 16643981426) (lf 100615985488019) (lf 100615985488019)) (lf 1396146674501730326) (lf 66526426882073) (lf 3162443)) (node (lf 2214846489) (lf 1441187618913452080) (lf 1908965) (lf 3416479)) (node (lf 3825606697) (lf 1663051) (lf 1657386792527724592) (lf 136349911810076)))) (node (node (node (node (lf 1335443) (lf 12215148598) (lf 1335443) (lf 1335443)) (lf 96218878664843) (lf 7315628109) (lf 66528306159669)) (node (node (lf 936845489248239752) (lf 16643981379) (lf 936845489248239752) (lf 936845489248239752)) (lf 132504104607913) (lf 14363025554) (lf 3195173)) (node (lf 50029859659795) (lf 35737953443865) (lf 6241869901) (lf 3473755)) (node (lf 319523) (lf 11953940565911115726914) (lf 66528037642313) (lf 113259361976336))) (node (node (node (lf 109962438189190) (lf 16107462768) (lf 109962438189190) (lf 109962438189190)) (lf 11879686285) (lf 44535523106831) (lf 1693419988130136120)) (node (node (lf 12013723795) (lf 14362230870) (lf 12013723795) (lf 12013723795)) (lf 819754100241744018) (lf 16443482325) (lf 3162419)) (node (lf 85837127663781805736280076) (lf 1116998273120764072) (lf 6376087639) (lf 3309929)) (node (lf 1876137) (lf 98531217785703672605851654) (lf 9150666052578913616040) (lf 12885426200))) (node (node (node (lf 112709673787531) (lf 136351119769646) (lf 112709673787531) (lf 112709673787531)) (lf 96768768688294) (lf 7583965263) (lf 208914994659388)) (node (node (lf 17044108140551) (lf 1876082) (lf 17044108140551) (lf 17044108140551)) (lf 16443187381) (lf 118761685926086) (lf 3506497)) (node (lf 88521357615255) (lf 12953559221) (lf 1859683) (lf 3309941)) (node (lf 100616656707719) (lf 5973352521) (lf 7584194605) (lf 100066027552796))) (node (node (node (lf 25840603750411) (lf 12885639232) (lf 25840603750411) (lf 25840603750411)) (lf 62126769446929) (lf 941365585509941392) (lf 3244303)) (node (lf 118208171532423) (lf 101717107859607) (lf 5973286937) (lf 3457359)) (node (lf 2214830105) (lf 11806208974138999439392) (lf 57731273482279) (lf 3359103)) (node (lf 11879653543) (lf 58829979639883) (lf 132506789224625) (lf 100066161770526)))) (node (node (node (node (lf 2617319431) (lf 13825761358) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 15906480331) (lf 8121131061)) (node (node (lf 1812111379) (lf 15369617486) (lf 1812111379) (lf 1812111379)) (lf 8855301943827497320592) (lf 7852433491) (lf 3162407)) (node (lf 87421711769747) (lf 94300641405253634983526424) (lf 6241869901) (lf 3408225)) (node (lf 1368227) (lf 1745101) (lf 108807751488355205353373736) (lf 15369109520))) (node (node (node (lf 5033287691) (lf 16644333688) (lf 5033287691) (lf 5033287691)) (lf 15906218125) (lf 12322848423588720590862) (lf 136905574121688)) (node (node (lf 14161436819) (lf 15435874394) (lf 14161436819) (lf 14161436819)) (lf 7852171315) (lf 1761367) (lf 3359031)) (node (lf 8117414157133615939724) (lf 1548459) (lf 6376054815) (lf 3457387)) (node (lf 1026919682631073954) (lf 113812943986823) (lf 58830516477995) (lf 737304))) (node (node (node (lf 95118293082253) (lf 117659958689846) (lf 95118293082253) (lf 95118293082253)) (lf 11745444006) (lf 5436448785) (lf 3187075)) (node (node (lf 47832447000599) (lf 131956831289446) (lf 47832447000599) (lf 47832447000599)) (lf 9002857885867424759956) (lf 118211594469526) (lf 3195205)) (node (lf 10671571094) (lf 12684992669) (lf 106994141370980030466244642) (lf 3408249)) (node (lf 127005338427527) (lf 14564270279) (lf 131957302001836) (lf 117658213859356))) (node (node (node (lf 43432789794823) (lf 12885770304) (lf 43432789794823) (lf 43432789794823)) (lf 97318524526737) (lf 63227757764691) (lf 3490073)) (node (lf 963857191810515078) (lf 101167352037526) (lf 136903762043081) (lf 3162451)) (node (lf 2214797329) (lf 106115288670369) (lf 1612345298024710182) (lf 3473791)) (node (lf 12416589993) (lf 99739700883462732043010058) (lf 132506722107568) (lf 117658348077086)))) (node (node (node (node (lf 2617434119) (lf 1335386) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 14027432077) (lf 136355885383860)) (node (node (lf 5570224147) (lf 13825359950) (lf 5570224147) (lf 5570224147)) (lf 63225610018867) (lf 7852499029) (lf 3326251)) (node (lf 10537361547) (lf 136902151184567) (lf 761885) (lf 3514795)) (node (lf 368681) (lf 47834058006599) (lf 136904835915977) (lf 9664610320))) (node (node (node (lf 11476770955) (lf 117659421818926) (lf 11476770955) (lf 11476770955)) (lf 26941189349391) (lf 114363102478534) (lf 136904768684216)) (node (node (lf 117110136283283) (lf 16643981402) (lf 117110136283283) (lf 117110136283283)) (lf 4094074901) (lf 12617996333166656897094) (lf 3506487)) (node (lf 18144022454287) (lf 1466523) (lf 6241787937) (lf 3375473)) (node (lf 56628540153895) (lf 127007486173319) (lf 1630361895557480490) (lf 868376))) (node (node (node (lf 918828891648401546) (lf 126456051843126) (lf 918828891648401546) (lf 918828891648401546)) (lf 62125695688745) (lf 101553901283135817486237712) (lf 3293443)) (node (node (lf 30238650327047) (lf 933994) (lf 30238650327047) (lf 30238650327047)) (lf 31339772698647) (lf 5973401673) (lf 3162439)) (node (lf 35736342749213) (lf 1581121) (lf 860261) (lf 3187075)) (node (lf 8486322021408760414342) (lf 15638077641) (lf 62129722499121) (lf 126454307012636))) (node (node (node (lf 1187857) (lf 13825065027) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 63227757748243) (lf 3490077)) (node (lf 7896026205551422750854) (lf 66524279136309) (lf 51133398212635) (lf 3359063)) (node (lf 106113677910173) (lf 106115489988768) (lf 127558852591782) (lf 85771570872336)) (node (lf 15637749897) (lf 13691871370) (lf 64329148424243) (lf 126454441230366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23a6132826f1071 0x23a43c382630f15 0xe141c5857091d3 0x63c0ca857291d7) (w 0x23be1ee839a91db 0x23c622283d50881 0x1a02479c39d0ae1 0x1d6c35148f58ee2)) (q (w 0x23de27887bc8d47 0x1dc436448f98b0a 0x239427887c091f7 0x1b4633586d091fb) (w 0x1d6247bc8f711b5 0x240636688ff8eb6 0x1c62350c7710d41 0x240e3ac87198eb6))) (q (q (w 0x1c52482c5850c55 0x24260a5890791ea 0x242e336876f0ca5 0x1dba486c7710e29) (w 0x244638a890f8ee2 0x24562a589138ca6 0x245e46b845d0f31 0x2466401845d0f01)) (q (w 0x15dc394c6670e51 0x243e48787549237 0x247e482891d8ca6 0x1ed2490c7550c59) (w 0x7d42d7492389e2 0x249e20988ee924b 0x1dc439f49298886 0xe441ff492b8ede)))) (q (q (q (w 0x118c233839a925b 0x24c6334875c925f 0x19c2345c66b0d15 0x70c12246718e3e) (w 0x24d6131836c9267 0x24de45d85130fc5 0x19a449cc7790ca5 0x1d14343493b8d12)) (q (w 0xe74221493d8d4a 0x15dc0dc82f8927f 0x11740bb854a9283 0x149c29488a29287) (w 0x24a64948444928b 0x251e293852d0ff1 0x152c4a4c4e11245 0x18a42f4494b82b2))) (q (q (w 0x1cfc1b6854b129b 0x22da4a7c6c90e2a 0x1aba4a8c8a30776 0x3c40ab46af8ebe) (w 0x255618282e292a7 0x255e1ec85790b59 0x256623083fb0879 0x97e12f85910bc9)) (q (w 0xf541e284610735 0x59c068814a92b7 0x257e2cc85f292bb 0x42493c4a1124d) (w 0x19b43b149619036 0x258e38f871c8cdb 0x1d1437746cf8d9e 0x259614783808ddf))))) (q (q (q (q (w 0x1aea378c71f0de1 0x19b434049678cca 0x1d943b386ca8cdb 0x1c2a4b4c36b0d03) (w 0x25ae38a870b8ee2 0x47c40fc81f0021 0x204c008496d823a 0xe3c33186dc92df)) (q (w 0xeec21e49718d2a 0x1dd63ba865292e7 0x22d24bac6670d49 0x1dc435b49778a4e) (w 0x24c6498862e8d6f 0x1b224bcc9010c5d 0x1c0a4bdc2e70d6e 0x1dc437f497d8eb6))) (q (q (w 0x1a124bfc7550dff 0x203c008498192ce 0x1a943a28776901f 0x260e12486a58ca6) (w 0x924335c66b0d51 0x24c649887048d53 0xdfa4c2c20f04a5 0xc14458498784ea)) (q (w 0xbe24c4c86d10ae 0x1384433498b83aa 0x1bfc38a498d90ae 0x26463b38764931f) (w 0x6da334c6690d11 0x206c41f834f04f6 0x54a4c9c22d114e 0x206c0db49958246)))) (q (q (q (w 0x1b541c7481b914e 0x68c3318694932f 0xe3c15d86dd0cc7 0x1a56293881e8577) (w 0xbe2367c6cf06d5 0x207a4ccc1970336 0x55a4cdc1230242 0x484008499d8246)) (q (w 0xa0c1bd499f8246 0x1bb63b886ec9343 0x1d9c38649a38e2a 0x14144d3c701134b) (w 0x26ae30085769353 0x22a2343c6ef0d0d 0x1fe24d6c8ad0b32 0x1aea4d7c80508f6))) (q (q (w 0x75412b46a38d46 0x236423d88b68d77 0xdac47d876e9363 0x26ce1a588fb8ca6) (w 0x21ea4dac21304ad 0x1f824dbc86f08f6 0x16142ba49b98696 0x26f640580109377)) (q (w 0x424ccc9990021 0x15444004817902e 0x94a4e0c805137f 0x24f40a549c38426) (w 0x256c2fb493d8492 0x256c2e985f0938b 0x121c26849c78736 0x7760cb81dc9393)))))) (q (q (q (q (q (w 0x17d42f983df0b59 0x1de638f87789397 0x24ec0a546898d12 0x159c2b58638939b) (w 0x274615682f4939f 0x274e1ee83e30bed 0x11141ee841308e1 0x199c3a149d58886)) (q (w 0x20fc270884e8ccf 0xe4c1cb84708e87 0x1cce3b8873293af 0xca24ecc3bf0885) (w 0xcaa194c32d035a 0xdb2196c1ab0362 0x1d6c3a649db84c2 0x277620983fe8e9b))) (q (q (w 0x1d224efc443088a 0x70c45b47498ee2 0x1d54318477190b2 0x193c332876893c3) (w 0x3a400846658eb2 0x15a42ec475981de 0x1d5e4c8875693c7 0x92a4f2c1790f69)) (q (w 0x1d7c32a46a38d46 0x68c001868d13cf 0x27ae102820713d3 0x1d2a4f6c60d100d) (w 0x1d243aa474b8ece 0x27be1a2864c8e93 0x27c6470830510ed 0xa4f9c3030f69)))) (q (q (q (w 0xf1a32ac6570caa 0x5fc0a9465787aa 0x27de4c8874093eb 0x181a4fcc0290885) (w 0x195c22049fb8c1a 0xc143e24657888a 0x14ac44949fd8606 0xc243d249ff8a4e)) (q (w 0x280e232839a9403 0x15da502c60d0c9d 0x147c3254a078386 0x282e182836c9413) (w 0x1534506c9030c61 0x27862c289e08a9b 0x283e22e82650bd1 0x1ed2508c45d0bd1))) (q (q (w 0xc143f84a138612 0x1cde3a28736942b 0x8a6114822d04a5 0x1cd23a2c1ef04a5) (w 0xc741bd47358ece 0x28662e085f0942f 0x22e250dc527116d 0x1d7c37b4a1d8a4e)) (q (w 0x153250fc6d50def 0x15c22a6c45d0b0a 0x1d7c3734a218b06 0x212c130879c8dcf) (w 0x289611d82631447 0x1942511c8e91445 0xc2443e4a278b86 0x28ae01381569453))))) (q (q (q (q (w 0x135c26883d70789 0x28be2e185e6945b 0xbd2393c75b0e4d 0x1112518c1dd03e2) (w 0x149c4374a338776 0x9c01584d6946b 0x28e6254839a946f 0x135251dc1b10535)) (q (w 0x7e42d64927924e 0xffa51ec5f10bea 0xef426b4a3f808a 0x290e14e82f89483) (w 0x18dc31f82cf0c41 0x1834273862e948b 0xa640d58296948f 0xa66409899e852f))) (q (q (w 0x204e43a855110ed 0x267e17d85830c7d 0x18dc31d81fd0b55 0x292e39b85bc9493) (w 0x42518ca3105f1 0xb2c1bf47a98f52 0x279c36a4a4d8702 0x4236ac38f0006)) (q (w 0x7dc19541a5834a 0x29124f3c37f06fa 0x68a527c6370ad6 0x2c407d497192e2) (w 0x294e1eb83c294a3 0x1492367c6cf0a8d 0x152a291c523072e 0x1c7c3a3452588ba)))) (q (q (q (w 0x18dc0fe863a94ab 0x2966034878894af 0x296e0a389070a8d 0x18ba52ec7670d05) (w 0x1834487c653121e 0x2986489854694bf 0x140c531c9a50ee5 0x149c2888a658ca6)) (q (w 0xb418a810494cf 0xfa41f886d4862b 0xb944c0814a94d3 0x29ae1a583689303) (w 0x17624bcc97906d1 0x132c25a45d98842 0xa3c2f94a6d899a 0x29c62e185b894df))) (q (q (w 0x9601283db005d 0x16642fb43db83f6 0x1c3652e870c94e7 0x11d623e84750da9) (w 0x18c412c85830bed 0x141a52ec31306da 0xe6a53ac3ef021a 0x241c2a54a778ba6)) (q (w 0x29e61dd84d6920f 0x95a53dc5110a0d 0x11422047458e8a 0x194c344814894fb) (w 0x198436386ea8d13 0x1c72375c00307f2 0x11642f1471d94aa 0x59c3d54a558b0e))))))) (q (q (q (q (q (q (w 0x1c0c38c854694ff 0x1c6648381468e07 0x1f32483c44f0bc5 0x59c0b787ed0232) (w 0x7442ce857c8f9b 0x2a0e226854a9503 0xe0249dc93b028d 0x1de43824a85851a)) (q (w 0x1dcc32947798ca6 0x2a2628f8a60950f 0x1fb2545c51114c1 0x13c43d54a7f94fe) (w 0x1d943b38772951b 0x1d9e32587658ca6 0x194236ec6dd071d 0x24342a147738d02))) (q (q (w 0x138c3d5476f8ede 0x1c1638f8704921b 0x54a547c1510fd9 0x1b4c3604a9182b2) (w 0x194c172877b0d83 0x133c01484d09527 0x2a5e0bc8a60952b 0xe0254cc18102a9)) (q (w 0x1ddc3294a9b83fa 0x2a7636082e88eef 0x133a54fc4d90c7d 0x133a550ca95078a) (w 0x2a961ce8aa389b2 0x2a9e015802905ed 0xbcc17a802703b9 0x2aae07181469553)))) (q (q (q (w 0x15c2495c92b0ca5 0x2c417a4aad8b0a 0x15f40f8863e955f 0x7442be4ab18b42) (w 0xe3a55ac5a11567 0x27dc32546d98db2 0xac1e149f78bc6 0x160255bc57b0afa)) (q (w 0x24942c04ab9877e 0x166431b49258af6 0x202c3ac8a7e9577 0x202e0fa85aa8eb3) (w 0xe3a53fc4fb09a1 0x14cc32946db8db6 0x15dc0f28596957b 0x1dbc32941e58ae2))) (q (q (w 0x10d44d185488edf 0x287c1c74abf80d6 0x1c4638f8710943f 0x144455e89110a91) (w 0x2af648985489223 0x298e3298a630a09 0x133a560c3a50865 0x16642f84ac38776)) (q (w 0x2b1e03589cc958b 0x5224bcc31312f1 0xe7421b4ac980d6 0x2b36181836c9597) (w 0x76a567c31f0c75 0x15ac30e41db832e 0x18862b586208c3b 0xaba2acc19d0ab1))))) (q (q (q (q (w 0x66410a42af8336 0x77e0cb81de842b 0x187a4abc56712ad 0x159c2d4461f8ad6) (w 0x16ae2b385aa8b53 0x17522d7c5670b5d 0x15a42eb45d58ad2 0x16b62b385ac8baf)) (q (w 0x164a511c35f1445 0xe141d845938abe 0xfe61c383f88763 0x82a1fbc38707ed) (w 0x157c2ca420b8322 0x165e2af85968b2b 0xa9230cc5630c31 0x64c15142a58326))) (q (q (w 0x17462b085d08547 0x1212241c3890905 0x64410444858712 0x7260c781c88413) (w 0xeb21d7c385075d 0x6542aa43ad870a 0x154e0ca85528aab 0x25722abc1950aad)) (q (w 0x149c53d495d8a5a 0x284e50988b094f7 0x252a375c3870dd5 0x6444f5494b928a) (w 0x29a61c38a6893d7 0x11d2568c5271515 0x14b438c44758712 0x244629689108e33)))) (q (q (q (w 0xa4e3c1b3138d 0x1984001465f8cbe 0x196632c80028cc3 0xa32dc65b0005) (w 0x1a340d140038cba 0x1a3634781a28cbb 0x68a347c6910345 0x1b5c1c741a38d26)) (q (w 0x194e3bd8652871f 0x19da33ac75b0ce9 0x1c7c33f46778e3e 0x19ce36986728cff) (w 0x1b7a33cc6d30cf1 0x1d7c34b46918ebe 0x1a5e3af86988d27 0x196234cc7610dd1))) (q (q (w 0x1d8434646598ec2 0xe3e3b0838e8d1b 0x1a3a32dc7530cb5 0x1d4c36c468f8ea6) (w 0xe39e80028da7 0x1b8a33ec7130cf9 0x1c4c37d46d78e26 0x197e389865e8db3)) (q (w 0x1a7a36dc7130db5 0x1b1c35a469f8d8e 0x198636386608d6b 0x420cbc1970021) (w 0x67400841a98352 0x6360c68010833b 0x420ccc1990021 0x69c008419b8336)))))) (q (q (q (q (q (w 0x1b1e4118010834f 0x4236fc7eb0021 0x20cc00846e3904e 0x1bee41780108dd3) (w 0x42389c7cb0021 0x20ac008471f906e 0x463c280108e7b 0x6da004c009036d)) (q (w 0x3c0db400d801a 0x6de1c58554801f 0x155a2a9c38b0aa5 0x15740db45558716) (w 0x154e2ae8552836f 0x15622aac55d0aa9 0x7d44ab45578aca 0x1d4e29b8aaa8ab3))) (q (q (w 0x1d6e27284dd0db5 0x142426281430871 0x1ddc4d2897d0dde 0x2b023afca870eea) (w 0x16b42fb476187de 0x1dee4f182310356 0x240cd4785947a 0x269454347cb801a)) (q (w 0x208e1f78a648fd7 0x25c2210c4210be9 0x16344b84827879e 0x242c364482b8b16) (w 0x20ce49585e6905f 0x130241bc65f0d65 0x4d24abc62f12fe 0x1d4a4bfc3530236)))) (q (q (q (w 0x1a1c0a44a65821a 0x8c44f14aab8872 0x1dda560c5f10bee 0x21244258a710e6e) (w 0x38406d866095a7 0xd243314ad58296 0x2b66014815495af 0x2b6e1d3839f0da9)) (q (w 0x178a56ec35b06fd 0x146453a492b9256 0x2b86417836c95bf 0x18c23b9c77306d5) (w 0x26f2480c36d1202 0x26f6006800f0012 0x17dc2e082590ee5 0x20ca3b9c5990be2))) (q (q (w 0x7bc17948338b86 0x2b96074819895c7 0x193a573c48114d1 0x35c4ab4ae98eca) (w 0x2bae417836892af 0x2122576c5c10be9 0x16c43254aef8b86 0x16c64c885030c06)) (q (w 0xdba578c6ef0871 0x110a1b7c76d0da2 0x2bd60028af3878e 0x14641a589690c9d) (w 0x32426a49698c1a 0x2be606b84c095ef 0x18ba4abc30912ad 0xe7c53446658cca))))) (q (q (q (q (w 0x1cea57ec3a715f7 0x2bfe11285d10db6 0x164a344c06b0d11 0x130a580c68d0e5a) (w 0x7e454d4b03927e 0x2c1607681549537 0x25c2583c0c902a9 0xa52584c5cf0b9a)) (q (w 0x2c2e1c0837d045a 0xdfa586c29d0c09 0x178a587c28906a2 0x1b941d74b118b86) (w 0x166455b4b138cc2 0x2c5e23984d0962b 0x18fa58cc60b0c75 0x14642824b1b863e))) (q (q (w 0x21144de4b1d821a 0x121650f8484937b 0x12fc281842b0a85 0x24e44be89a512c6) (w 0xec250fc775150e 0x113c3b74b1f803a 0x2c860f685928edf 0x26f250fc47b143d)) (q (w 0x5e41b44b238516 0x2c9e2e1864a964b 0x135426780b10919 0x1ce639c85d09653) (w 0x2cae1dc859b0af5 0x213a596c0770cc1 0x160c50c4b2f951a 0x7b42e581a29433)))) (q (q (q (w 0x18ac325864f0572 0x11e43068a5f0db6 0x113422488491046 0x23fc4c88b2f0a86) (w 0x24e43ba8a8712c6 0x213c404883b1086 0x2cc6149837e965f 0x15ea597c511165d)) (q (w 0x2c7c2194b338772 0xa4c2fb4b1f886a 0x2cbe597884c966b 0x2cde20484070865) (w 0x10cc01b80190cc1 0x2c843174b39886e 0xb741514b218c56 0x2cf60c1837e9677))) (q (q (w 0x181430180a50905 0x60c1498380967f 0x2d0e1eb84fa9683 0x16e25a2c39d09a9) (w 0xe0a5a3c40f080e 0x198c39843838526 0x2cbe59788409693 0x15f25a5c60d164d)) (q (w 0x13525a6c58107b2 0xb141574b4f8782 0x2d4e364836c96a3 0x13125aac0b305e9) (w 0x17042fc4b5781c2 0x2d6e0708a6896b3 0x193a5aec3a5097d 0x17342f14b5f8c4e)))))))) (q (q (q (q (q (q (q (w 0xe4c1ea8b2896c3 0xe4c1dc8b2887ab 0xe442cd8ac08773 0x2d960648b1696c7) (w 0x193c17d860b0c71 0x1c5c368899106d2 0x1dcc22385490e42 0x54c3f647178b32)) (q (w 0xc7c1bd477382b2 0x15ec01581da96cf 0x136431d4b698afa 0x7dc591846e96d7) (w 0x1312591c5f30be2 0xe6a5b6c47f01b6 0x13d41cd4b6f8b46 0x167c2bd4b7189ee))) (q (q (w 0x2cce2cf8b3296e7 0x2ada5a7c0f3169d 0x23ba5bac57b07ae 0x2912477c4a90836) (w 0x18ea5bbc3930b46 0x1cbc2ca4b798c42 0x2df634f820896f7 0x1b7428d86110c95)) (q (w 0x16ec2f3821916fa 0x170c1f983eb14aa 0x210c4258ad3089e 0x1d8c39f85511076) (w 0x212454387351216 0xfce34b820887d7 0x1d343014b7f8cba 0x160c2bd4b818eea)))) (q (q (q (w 0x2e1615682f89707 0x160c2ba4b8781d6 0x18825c5c6371713 0x41c49d4b8d85a6) (w 0x16ac0d68620971f 0x170c2fd89f69723 0xfbc4258ad3089e 0x213442085111046)) (q (w 0x172436a4ad39092 0x16e41d483a10072 0x211c2a885710b7e 0x1cd453d8ad30b32) (w 0x11e424087110e4e 0x208c49c8775150e 0x2cbc404883b1086 0x144442483ef109a))) (q (q (w 0x212a404c5831082 0x192c2e085c31646 0xe4c1cb860b0c36 0x1d8c52286370c7e) (w 0x2cbc21488451216 0x202442085111092 0x2b4e23c8ae69087 0x20e43c3846b1669)) (q (w 0x1eac568817902ee 0x212c41f859916e2 0x2cbc422876f143e 0x144442184d9109a) (w 0x111c2fb48459082 0x2b9e23d8b5c943f 0x20e43c382930bf1 0x150c0bc8177088e))))) (q (q (q (q (w 0x1c5428883eb15a2 0x210c26c87ab1216 0x15442dc85c11012 0x211c4268a870e6a) (w 0x210442483ef108a 0x17e63bc8ae687d7 0x2d8a3bcc4470be9 0x3440a343dd87ba)) (q (w 0xe441cb84f88f0f 0x210e2278b109013 0xdea422c4731541 0x1407a4ae786a2) (w 0x2c8e0be81529623 0x32409e8107151d 0x1c1438884c10a0a 0xeec2bd413d82b2))) (q (q (w 0x1f343ac8154951f 0x5640b387ed0ee6 0x1dce3d58a610eb3 0x4f453047cd89b2) (w 0x20fc09ec47b1272 0x210426c884d0f9a 0x1d663ac87aa8f9b 0xe7442385510ae1)) (q (w 0x1fb621e89730f57 0x11cc56187ab099d 0x21243f683e714ce 0x1c9c2c183eb107a) (w 0x18ea1f5c84d0eea 0x1a3435547ab8c36 0x2bbc425427184e2 0x1d8c32585c10be2)))) (q (q (q (w 0xfac31b860b1216 0x1aae252839a87d7 0x242c38a87590a91 0xfae3e683eb088e) (w 0xfe64cb86e707f1 0x1b9e2d2859903b9 0x20fc426890d0279 0x138c57c43eb87d6)) (q (w 0xfae1f588408eb3 0x18123e6c71d0bcd 0xeba3f6c613053e 0x20f626084bf0042) (w 0x211e1c983b31651 0x135a424c9030a8d 0x2a343b9484b88e6 0x240e1c786e08ee7))) (q (q (w 0x2436134826d0cc5 0x16362c681bf0ae5 0x1dce1f58773109d 0x2102546c0e30295) (w 0x1d0c426883f027a 0x110209ec3eb0ee6 0x9642f243eb87ce 0x1d0e31c837b0b06)) (q (w 0x18623b9c31f06f9 0x28e23a7c6db0e9e 0x126c3a74a39882a 0xf6421e474f8582) (w 0x19443a7864a95df 0x2be620b85f08e9f 0x2cbe230859912e6 0x17da59ac4611405)))))) (q (q (q (q (q (w 0xeec2214b5d83ee 0x2e4e022815296c7 0x105c3bd4b95888a 0x2be657c8ac08ef7) (w 0x18c23bdc77b1479 0x1ac4151491d923a 0x178c38e854a947b 0x4f42888840972f)) (q (w 0x2e662cc8a8e827b 0x2ae25cdc3d10ae1 0x12842464b9d83b2 0x13540588ac2973f) (w 0x2b453c4ba18776 0xf8c4924ba3816a 0x1d543154ba58af6 0x2dce1da8b72974f))) (q (q (w 0x152c31885e106d9 0x242c4b188ff0d92 0x17a25d4c9390eea 0x2eae22e85250e3a) (w 0x12fa5d6c47b0981 0x39c0a84baf88f6 0x278648589e09763 0x269e28189a70989)) (q (w 0x1ad615186b50db9 0x15ea4c0c0d11301 0xc9431f4bb38b32 0x2ede2558620976b) (w 0x1f342924bb98c72 0xb4c31c47cd88ba 0x185c30a8b089777 0x2ef625084fa8c2f)))) (q (q (q (w 0x17a25dfc3db0125 0xccc1794bc18b06 0x9c05881969787 0x2f1e1de84d4978b) (w 0x2f2632e86970415 0x884206849d0575 0x4b6097812d03ce 0x4be1a5851f0d9d)) (q (w 0x68a110c31310cd 0xaee11283110572 0x10363768acb09a9 0x1eb224ec4f115a1) (w 0x118c1ff4acb82de 0x12844944bcb888a 0x29041de8bcd89aa 0x163c2c88b08979f))) (q (q (w 0x2f4e2788a6097a3 0xc36186834706d1 0xd1c1b482bd0c9d 0x96c12e865c97ab) (w 0x43c088865e97af 0x96c12e81a297b3 0xf6c0ff863e97b7 0x3440743db804a)) (q (w 0x180a5eec85d001e 0x245ee4bdf8c1a 0x153e2a78b8297bb 0x94a5c1c0d30f59) (w 0x17bc12a4be1850a 0x2f9613c825297c7 0x2f9e3a281df04ad 0x26a65d7847b1351))))) (q (q (q (q (w 0x9525f4c02b04ad 0x5641bf4beb850a 0x2fbe0e6857c97db 0x203a5f8c5c10ef1) (w 0x10d25f9c1230242 0x21745ee4bf59346 0x2b761438adc90bb 0xdf25eec11d0269)) (q (w 0xd6442e4bf786b2 0x2f45ee4bf986b6 0x98c2c2890097bb 0x2fee0fa81de9203) (w 0xe02312c6250c95 0x7341284bfd8302 0xd441a7885c97ff 0x300e00580fa9803))) (q (q (w 0x301608685330291 0x1f1a603c34506d5 0x6e41244c0982e6 0x29145c88a489817) (w 0x2e46232843c948b 0x302a606c60b0c79 0xb241574c0b8cd6 0x133c5e284d4981f)) (q (w 0x30462f78252978b 0xdb2609c66b048d 0x2e7c26a497b92f6 0x305e1de8a41182b) (w 0x110a60cc0af0335 0x249c22149dd93ba 0x11141dd8be69837 0x30760a980450086)))) (q (q (q (w 0x153260fc21b13d1 0x75417b454d89e2 0x6640cb82569843 0x30960778bce9847) (w 0x27fc0ab88b51336 0x14a429388a3128e 0xeec0238be6984f 0x2f9a614c4430882)) (q (w 0x207c0788c2b8426 0x27fc45a8c2501d2 0x149c4518c27128e 0x27541ea4c2d8a52) (w 0x30a4045828308e2 0xeec22283fb01e2 0x309c074881f185a 0x22d429488a3184a))) (q (q (w 0xf564ff89470a4e 0x28d44bdc30312f5 0x11c12b81b907aa 0x96461683bb088a) (w 0x3c442c87b70192 0x309461380e9103e 0x149c45a85291146 0x270c0ac894713fe)) (q (w 0x309461380e9103e 0x149c45a85291146 0x207c60e894713fe 0x309461380f101d2) (w 0x149c4ff88b51146 0x207a1eac9470a52 0x76a60ec0ef01d2 0x30962bd858103ea))))))) (q (q (q (q (q (q (w 0x5540a980ef1335 0x309e2938945128e 0x1e42616c0e902a1 0x3a43d44c2f88ba) (w 0xeec2c04c318f6a 0x30d618187a89867 0x309261bc5ab0c71 0x60451a4c398776)) (q (w 0x30ee13282630f26 0x6f60e281bd13d1 0x4844a381230d29 0x25dc5e74c3d928e) (w 0x309c4a3814f187a 0x30fe1f3843e987b 0x310626584f51251 0x310e61e8157128d))) (q (q (w 0x22e2622c9cf11a5 0x182c2c189f70b86 0x1174620863b0c7e 0x6043ec87930a3e) (w 0x22e2620c52702fe 0xb9c35e8667145e 0x1e4c22e8c4105f6 0x1edc4bd8a350302)) (q (w 0x149c0ac80c91876 0x1536184854c9883 0x147c2a68c41117d 0x5fc0c087d90f26) (w 0x1edc0e1897b146a 0xf544bb88411876 0x3242938c2702b2 0x15364a38c3d02ae)))) (q (q (q (w 0x240e1c289030759 0x11c2613c26312f5 0x149c42c4c3b8836 0x30f44a9854d1883) (w 0x1d2c303454d928e 0x31263358244988f 0x2102625c5270f6d 0x2a3c4614c4d8a4e)) (q (w 0x2b32627c5650ace 0x155c6124acd84c6 0x251c61e895301de 0x153450d83d50776) (w 0x31361ea8c4c98a3 0x110c628892714f1 0x313c50d83bb1466 0x306c53c454d8a9a))) (q (q (w 0x22ea493c3bb1466 0x149c45e4c1b8a4e 0x314e29388be98a3 0x256622189591405) (w 0xe6c501c3fb0881 0x25641dd83b312b6 0xe2c2ae89e892b3 0x31561448ae692b7)) (q (w 0x169431d861b001a 0xc0c1848a3518a6 0x1ca435e82e705f6 0x286c0e185510ae6) (w 0x28742ab8c511872 0x254c62083d50b06 0x312c0648c4d187a 0x3bc074869512b2))))) (q (q (q (q (w 0x153460d89471886 0x18fc6294a3592ee 0x314262bc2fb0612 0x15dc50eca1d0aa2) (w 0x70c17386bd0e52 0x2b0c2678a1b073a 0x25640648c4d094a 0x153460d80e90d2a)) (q (w 0x312c51a8c5712ee 0x254c6208c4301de 0x314262ccc3d128e 0xeec2bf4c5b8c1a) (w 0x31340dc81c31436 0x317e2ab8c3898bb 0x11cc6288c5b0c05 0x28742bb839d099e))) (q (q (w 0x1ca462c863718a6 0xb9c35c874b0d7a 0x28d462b80c918ba 0x317c50d8c411896) (w 0x30f44a98c4301de 0x18ba35ec3d5128e 0xb9c35b875518b6 0x13640648c4d0386)) (q (w 0x256427a8c530612 0x254c6208c4b12ee 0x3bc0748695187a 0x306c62186bd128e) (w 0x317c50d454d8a9a 0x30f44a983d50a9a 0xf564a38c4301de 0x15361f183d909a9)))) (q (q (q (w 0x295c1658373064d 0xf544ff46958c76 0x1af626c8b4487ab 0x238a4a3c60d0c59) (w 0x155c2c0495988ba 0x28c24ffc3bb12ef 0x39c4b04a1b855a 0x8040244a1d81da)) (q (w 0x2d160028c02946b 0xfaa601ca1d02ad 0x3b460c4c1b888e 0x193261ec2f705e6) (w 0xf544a247578eae 0x2b041ec844287ab 0x16642be446588ca 0x18342788664928b))) (q (q (w 0x290e0dc8a428ccb 0xf1a620c41507fd 0x170c3264c4387b2 0x31361eb83c69897) (w 0x95a628c11902a5 0x15443024c538682 0x1b403d878098af 0x1fd4034878e98b3)) (q (w 0xe9421b4c5b98b2 0x317e22985e898bb 0x2e5a352c6a50495 0x1ec4e64b97889e) (w 0x260e0e1898298c3 0x152a631cad110dd 0x13025fac44f17ea 0x5ac3c54c6581c6)))))) (q (q (q (q (q (w 0x151a634c7f118cf 0x6b461b4c6b8a3e 0x31b62278434986f 0x1fc2637c26310d5) (w 0x1a72638c86b00f6 0x21ea639c2090cbe 0x1ba263ac79f0502 0x31de467800d0012)) (q (w 0x31e613d82750011 0x31ee13d82750f95 0x240cc819704a1 0x103438a4c7d801a) (w 0x31fe1578342881b 0x1b7a63ec00f18f9 0x3c3fe8009001a 0x1d5c3164c818ffa))) (q (q (w 0x320e007896e8eaf 0x21cc10682130012 0x240068c82990b 0x10744f14c8390e6) (w 0x942643c5f30bee 0x21243174c89866e 0x322e5a683c29093 0x323643a83a510d9)) (q (w 0x2272647c39d0b01 0x1e8a648c45108ba 0x1eda649c7e709e2 0x16b264ac8bf09e2) (w 0xdbc502454d8a9a 0x325e376843486df 0x30b264cc3ef0865 0x4846164c9b822e)))) (q (q (q (w 0x28dc0158c14985b 0xe74578870e993b 0x3c44cc470f8a06 0x327e0e982f895e3) (w 0xbe2650c1d304ad 0x3bc0ab4ca3867a 0x305660a84d6994b 0xe441cb848d14fd)) (q (w 0x144428f87d894ff 0x32a6306889e994f 0xd0a655c60d0f3d 0xe9442a4cad8586) (w 0xd0c0578c7e995f 0x1c0e3818bac9963 0x182659c55110bd 0x32d60468093083e))) (q (q (w 0x11d265bc34f06f9 0xd0a1f4c3f107d2 0x108c02f4cb98556 0xe542b38ab68847) (w 0xc941c04cbb8aca 0x32fe2e18800997b 0x15f2660c1d704a9 0x9c12a4cc38aae)) (q (w 0x18ec1f1880a998b 0x202c31f4cc78c72 0x331c31084ab0726 0xae420488269993) (w 0x192c2f1821f03ce 0x1e92413c5e50c9a 0x9341794ccb89e2 0x333e2278548999b))))) (q (q (q (q (w 0x98c668c5850bc9 0xacc04e8b3a99a7 0x3356348865c9677 0x1e9266bc3030f49) (w 0x11a40c24cd982f2 0x33761f787f899b7 0xe6a66fc3ef0a0d 0x336c2fa446d88da)) (q (w 0x2ca400383c499b7 0x170c4954ce1891a 0x7f41f185ae9257 0x14443fc46358c6a) (w 0x1f1c0b787a499c7 0x339e2d0857c99cb 0xf0e1e180070915 0x2b9a4abc4e712ad))) (q (q (w 0xc7c1794ce9863e 0x5e41818ae099d7 0x154448d877699db 0x33be23d89a69237) (w 0x33c6002802b1789 0x1f12679c3df0b5d 0x95a67ac4e109c6 0x30442d54cf785e2)) (q (w 0x248c4584c1187be 0x138c448492399ea 0x74c07b4cf58f66 0x33ee27187be99f3) (w 0x65a67ec4e30f85 0x13843fb4cff801a 0xd6c1ac8c809a03 0xa3c1448c809a07)))) (q (q (q (w 0xc941918c809a0b 0x342606b87a49a0f 0x342e0fc81f504a9 0x2662686c0e91845) (w 0x3c44a981230242 0x310c60884429a1f 0x11961c884649a23 0x344e1c883ff11e1)) (q (w 0x1e1a68ac5a5190d 0xf6431f478782b6 0x39c4e843d9899e 0x345e090815693a3) (w 0x345e68b899d032d 0x346626c863f1245 0xe642b384f90c6d 0x1e0268dc3950ad6))) (q (q (w 0x217268ec16d02f6 0x215268fc28f0512 0x182690c863089e 0xa3442e40618082) (w 0x1ec42a4d23850e 0x2e0e5c188569a4b 0x349e36e806f0cc1 0x202a2ecc5690bb1)) (q (w 0x3c450e480b8ace 0x31a668e8c68943b 0x2f724bfc17f12fd 0x3c3e54bdd86aa) (w 0x319629b8c648f97 0x327a5d6c52f1759 0x14c453a4c9f81e6 0x1d86298876094eb))))))))) (q (q (q (q (q (q (q (q (w 0x2b2258ec5331639 0x14c456f4ac98a72 0x34a627b83b895bf 0x2db25bbc39516ed) (w 0xf5409e4b6d8a6e 0x2a3629b8a8c9a57 0x2e5a696c52d1271 0x254c6014b978a56)) (q (w 0x256e0ca895a9807 0x12121ecc4f707b1 0xe1c1fc44858712 0x17e629885f887f3) (w 0x31ca614c0051851 0x273c6634c738322 0x4be0ba812e998f 0x2c2268ac1ab1a29))) (q (q (w 0x14bc4d34b098ac2 0x2f462af8bd0934f 0x6f230bc5610c2d 0x157c41541bd831e) (w 0x14de29b8ad49057 0x3f23afc5390ebd 0x1d6207cc0f9000e 0x14bc5d740fd8a52)) (q (w 0x2b5627b88468eb3 0x333a5d7c52b18d9 0x14ac5fa4c6d8a56 0x1dbe295876e97eb) (w 0x26a2411c5311045 0x14bc67749a98a5e 0x333e3a28d108a5f 0xe94228806d086d)))) (q (q (q (w 0x19bc03e4cef8a52 0x18344984d118cb6 0x15442b949318eb2 0xac2bc8bfa9a5f) (w 0x1dfc22887d49a63 0x34d618c837a9a67 0x155269bc39113c5 0x160c64345558e4a)) (q (w 0xc7418c89bc8e4b 0x159c2b485f29a73 0x34f61e284d49a77 0x2ec269bcd370b59) (w 0x7546634d3f822e 0x277c68983c69a83 0x351602386569a87 0x94a6a3c16f0fa1))) (q (q (w 0x2d342d74d498086 0x2d242ca45af8afa 0x34e669c837c969b 0x18e25fbc17f17ed) (w 0x74c0cb4d4b8b32 0x329c4d44d4d987a 0x39c0768c229a9f 0x354e0bb87a49aa3)) (q (w 0x355631c82c905e9 0x239a6abcd0306f9 0x23826acc8d90b0a 0x308a6adc8d50b0a) (w 0x31e40068d5d801e 0x1b8a6afc27504f6 0x9d463c800d001e 0x3c38f4c7984f6))))) (q (q (q (q (w 0x35864698009001a 0x7dc13a8319063e 0x322e64585809ac7 0x35440ab80e716a9) (w 0x39c0ab4b559a9a 0x1f362e187cc9acb 0x22ba6b3c3ef0a11 0xfbc2df4d698c1a)) (q (w 0xf961f2802e9ad7 0x35b61a8834f18f9 0x2e326b7c28919d1 0x2d9c58d86390956) (w 0x2c6a5c6c28f0b4a 0xa3c50b4bb99772 0x35c623d8602942f 0x233a6b9c02901ed))) (q (q (w 0x31da6bac8d30c1a 0x34007871f0c1a 0x8e26bacd750012 0x67202ec5d500ba) (w 0x1594004800d001e 0x35e60ea85ae9aef 0x65a6bdc2a70f95 0x35fe0068d7d801e)) (q (w 0x18826c0c27515cd 0x18344714d83894a 0x1f9c28c88be9b0b 0x1f9428c88bc9b0f) (w 0x362e126837a9b13 0xf46c6c21b16fd 0x1b141a6403d8322 0x31416b434d8d1e)))) (q (q (q (w 0x363e30688668d8b 0x3646192827b06f5 0x2ab26c9c0d31759 0xf7c5774d958aa2) (w 0x16143164aef8b56 0x42c08486609b2f 0x366606786608217 0x366e1aa82a70685)) (q (w 0x3676143828d1af5 0xbd265fccbf1005 0x367e01381cf1af6 0x2eb26d0c90d0db9) (w 0xa9c3104da389ce 0x369e08f8d9a9b4b 0x7e46d4cbc316cd 0x2b417a4dab83ea))) (q (q (w 0x321a6d6c2ad0686 0x3ac17a4d379a6e 0x36c60ea82f29b5f 0x35ea6d9c0470881) (w 0x36d617a82f703a2 0x15ca502c7651409 0x2ffa6dbc9c10b0a 0xe943fa4db984f6)) (q (w 0x36f65db863e9b77 0xc942d08dbf8c72 0x24e437884389b83 0x12dc0778c309b87) (w 0x39c07687a89863 0x3400787a89b8b 0x371e3dd80090f76 0x3c00680090e79)))))) (q (q (q (q (q (w 0x240cc4dc9918e 0x2440b4dcb801e 0x373644b800f001a 0x373e44c81c310a9) (w 0x22da6e8c59916d1 0x34ec63e4dd38aa2 0x2eb44c785449bab 0x1ed22a2c0d709c6)) (q (w 0x1f0a4c7c0e301a2 0x207a5e9c3d517a6 0x1df26ebc7130a26 0x2e0a0b9c17302de) (w 0x3443de498f931e 0x2af26ecc1c31707 0x340084ddb87aa 0x377e27885429bbb))) (q (q (w 0x3400780090dc5 0x3c63b4de19186 0x378e2658b7498ef 0x236a624cc490ca5) (w 0x17da6f2c8670386 0x1ec4844de788d2 0x14e45554de998da 0x37ae07182e69557)) (q (w 0x9241228035183d 0x37be0c0837e9bdb 0xda26f8c26306d5 0x2ed26f9c30302ca) (w 0x182c5b54df58b42 0x15ac2b3863696d7 0x289447488789bef 0x1ef40b287fe91d3)))) (q (q (q (w 0x2b861828ae0944b 0xdfa6fcc28106fd 0x114c4194dfb850e 0x37f603487f688a7) (w 0x2c926ffc51b0db5 0xd1c56b4e018626 0x2d8622a8b6095af 0x380e28e851b0db9)) (q (w 0x37fa541c4ed1505 0x75c55c4dff8a3a 0x91c00d81c89573 0x342c2d74e05848a) (w 0x263c3fb4e078afa 0x189631285429c13 0x382e18382ff0cc5 0x243a706cd690c59))) (q (q (w 0x46c5914e0f9246 0x384e08e89609c23 0x381632e86931c09 0x152270ac7370b75) (w 0x1b941d84e178a22 0x9404743b18cc2 0x289c28f87d6804b 0x95270cc34506a6)) (q (w 0x248c5304e1b83a6 0x387e09089609c3b 0x1ce2673c1cd19cd 0x8ac64347398d1e) (w 0x9e440d4e2192be 0x5b45754e2384fe 0x1d4430c452d8a5a 0x1d461378c5e8c33))))) (q (q (q (q (w 0x385a62fc1b9049d 0xc8c5fb4e1788ba 0x389e06f86549c4b 0x2682714c2811679) (w 0x1ed2162c2c50586 0x3682715c79102ee 0x1c3453a4da188aa 0x383e1ea8e0e94eb)) (q (w 0x1102716c45d0bcd 0x165a61dc8f11876 0x38be2b98577079a 0x1792718c2931bcd) (w 0x3647134e338b86 0x38d627685429c4f 0x193a71bc32306f9 0x37bc3c84e398a22))) (q (q (w 0x38f612c82489c77 0x38fe03a806f0cbd 0x179c2f283d10b29 0x215a2cac21f044a) (w 0x13ca720c86d13e6 0x2dba1c7c38f0e12 0x13ce2fa85f70ba6 0x11b6279846b08d9)) (q (w 0x952384cdff0e5d 0x1a43c84b6f83aa 0x331c1648cc89c87 0x391e2a886089c8b) (w 0x16fa559c1fd1565 0x39262a88a870e6a 0x198c725c7311c5d 0x393e1f585bc9c9b)))) (q (q (q (w 0x2162728c60d0fc9 0x20dc1524e5395a2 0x395e28888be9cab 0x1fe272cc9090a95) (w 0xec1fc4e5b95a2 0x39761ce857e87f3 0x397e32d867b0229 0x398642e85a510c5)) (q (w 0x398e1c283890989 0x6e412082550279 0x28472a4e6584b2 0xe7421f4e558326) (w 0x9ae135836c9ccf 0x257a734c34b0fa9 0x2732735c235045a 0x39b63f8813d18e2))) (q (q (w 0x32443c7844f0f39 0x296e0868a5a9cdf 0x2f622bfc5a10afd 0x12bc6d24e7180ea) (w 0x39d622888929ce7 0x39de2a3854b0a22 0x18e425483e309f1 0x14443814e798c76)) (q (w 0x2ba62888ae89cf7 0x11a42d282910bed 0x83413b82529cfb 0x349669287ee84ef) (w 0x8864fe82210f59 0x27f64fe8a290f5d 0x3422514c1b91cb9 0x3692684c4b7131e))))))) (q (q (q (q (q (q (w 0x16646a5863f0956 0x39fe03d814a9cbb 0x9f4740c1cb04a9 0x3a1613188fa9d07) (w 0x1b726e5c00d1b95 0x12ec2824e878216 0x340924e898e22 0x1d46934125801e)) (q (w 0x30142408493080a 0xf3c34585050a0e 0x2af43298a61134a 0x349e0868513150e) (w 0xa4614582910f95 0x298449c8e891275 0x296e2898a5a9d13 0x24ec38284fd0981))) (q (q (w 0x1b52745c93914c2 0xe9448d4e8d88aa 0x233c63b4e8f8386 0x1e84182878898ef) (w 0x3a4e0cb82f29d23 0x3a56435806d0f15 0x11ba74bc5110f25 0xd2c3f14e998836)) (q (w 0x1f8c08688ba9d37 0x144c53a8c049d3b 0x302e60582f694eb 0x281274fc31115ad) (w 0x3246054ea18696 0xc5a605c9cd0ca6 0x157c31543178d86 0xbec17b46c38ac6)))) (q (q (q (w 0x3a8e124836d0372 0x201c3f7830515d5 0x3a962cc863e95d7 0x3a9e45180e310b1) (w 0x3012754c10f0da9 0x102c57f4eab8cd2 0x3a3257fc64b0c9e 0x137c7448abd021e)) (q (w 0xf2c1d74e8d89b6 0x269420285069d5b 0x3abe2878a87157a 0x384a758cd7b1551) (w 0x24d474d4e13823e 0x2b5c7014eb386d2 0x240078ddc9d6b 0x3a4e0cd8e929bbb))) (q (q (w 0x3ade36986f508bd 0x2b821fcc40507f1 0x1a8c1744eb984c6 0x3aee15e864c8d47) (w 0x26ca75ecda50c75 0x19ec0894ebf82ea 0x19ee05181138cb6 0x38d2760c1b91891)) (q (w 0x2b4c2824e35889a 0xe942bb4ad38a0e 0x2886510863e9d87 0x3b1644d85c31139) (w 0x3b1e42a83051141 0x3b2642e83051ac1 0x34004800f0e25 0x137c22689149d97))))) (q (q (q (q (w 0x2400786fa9d9b 0x222c4b84ecf801a 0x1b72768c82d1192 0x321a769c50f0a1a) (w 0x22e276ac5f3046a 0x3a345304ed78a22 0x11de23b86d49d1b 0x1f4276cc1610fa1)) (q (w 0x8d42f94edb8a26 0x4441fa85089dbb 0x3b861138dca9dbf 0x1822771c1c31a5d) (w 0x5ac3bf45018a02 0x6c414a4ee582c2 0x30243c04ee7835a 0x1b43c84c099dca))) (q (q (w 0x37ee1a88dfa9dcb 0x21e2774c28906f5 0x1eba775c7c102f2 0x3362776c16d02ce) (w 0x34c7454cd982da 0x2440f4e8b89c6 0x371a777c00f001a 0x5ac0b3877d050e)) (q (w 0x59c0b087a29de3 0x612672cce51de7 0x3bd61be837b0526 0x2282767c8cb1d9d) (w 0x245277bc7b309e2 0x22d47774ef9889e 0x1e84278877c9ddf 0x151c2a48ef708a2)))) (q (q (q (w 0x3bf61438dee9df7 0x3772542c1811509 0x5dc3bf4ddd8f2e 0x3b2a0b9c1730f46) (w 0x298277fcdc702de 0x147c3ea4f01994e 0x3c162888efa9e07 0x201a783ca5f1179)) (q (w 0x60c65e449d893a 0x7e45dc4f09851a 0x23f2785c31d035a 0x151c2a48ef7089e) (w 0x354e0b58d529e1b 0x354c3c081670ef9 0x259618e89649aa7 0x1f52787cad11ddd))) (q (q (w 0x1eda788c7b302de 0x297c63b4f138a22 0x1f040b787e29e2b 0x3c46788876f1e2f) (w 0x3bfc6e3816f0fb9 0x3c6676286509dff 0x3c6e4588d690c9d 0x1c360a4870d19bd)) (q (w 0x4c409b84b1018d 0xa1c1448e6e8963 0x3c7e30d84f89e3b 0xde2790cc450f95) (w 0x3c960c18f23850e 0x2c0e3ba897d1605 0x23fc3b385dd0c55 0x111c5814f278eea)))))) (q (q (q (q (q (w 0xed42214b03922a 0x2c6c30d8b3509f2 0xc7c6a585991772 0xf4438485929e53) (w 0x1c5431583150a96 0x1a1447a88ff0cea 0xc560b380690296 0x3962384c1831661)) (q (w 0x1f32795cc5b1cde 0x3a5c76b88bb04ca 0x273c79447cd8a22 0x31844494f29863e) (w 0x34c271816715a2 0x34c27181671606 0x22ec73d88e29607 0x3cb62888de89cf7))) (q (q (w 0xd6c1bd822f0271 0x39da798c1851e5f 0x3bec7828e97192a 0x242662d89091e67) (w 0x3452792c35b1e49 0x1f342a34f35851e 0x3cde2348b628f9b 0xdf467fc35919fd)) (q (w 0x3a5a79ccf250306 0x41c09c4f3b80d2 0x2b760c18adc9e7b 0x1340474f3f9e02) (w 0x205c79686fa9e83 0xd6469a4f43903e 0x6c45858295030a 0x2cbc5b88b1a9e8b)))) (q (q (q (w 0x132c58d4f478b32 0x3bba7a4c5991766 0x29b42d689c70a22 0x111c28584430766) (w 0x40c2a585470176 0x1a1447a86750e2a 0x3c546b040bb8192 0x22424e3cf3f0ceb)) (q (w 0xc545304f1598c2 0x22c449187911ad2 0xc560b38881114a 0xe0466d835b19fd) (w 0x110c2f785eb06f6 0x3ac1dd8a8f189e 0x155c0648b03062a 0x17ae2ed856d004e))) (q (q (w 0xc5267fcc61112d 0xc562ab856d1866 0x3d2e18f8d551771 0x3d3644f84510f3d) (w 0x110c26a84a11669 0x15b453c83bb189e 0x248c52f88ae9e9f 0x13c433a4f519162)) (q (w 0x2b444514f539ac2 0x297c4714f559246 0x152c2278f029eaf 0x3d5c6c34f038a8e) (w 0x2fd2781c5471e06 0x147c7284bf580f6 0x39462a38d87121e 0x313c5d283b91249))))) (q (q (q (q (w 0x1b721dcc56d0776 0x2e9622a845909d6 0x12ac1eb8f4909f1 0x352c5d982f51636) (w 0xc7c1ebce5d0b32 0x3d265a08f009cbb 0x1345368a770471 0x69c29180c30422)) (q (w 0x3d4c2c0835115ba 0xbec18c82ef0c3e 0x3ac1498d3b1e92 0x3c544848b2b01e6) (w 0x2c0c2ab8e5d0192 0x96435440c382ce 0x316c799837b0e42 0xbdc7a483330372))) (q (q (w 0x1aa62ab8e5d05ea 0x3cfc484c9131e65 0x1aa417d83191ea6 0x155c72e81670186) (w 0xc5417785ea8187 0x155c72e85db1606 0xbec7a843158192 0x206a2f5cf371e92)) (q (w 0xa9c1998f4f1dd2 0x3d3c7a846a985ea 0x17ac18a86a905f6 0x397458181670186) (w 0x35bc75840c38aae 0x22822f5c31f139e 0x33fc6bd46a998c2 0x29b611d8aa918aa)))) (q (q (q (w 0xbec6308ca9121d 0x59c06486a914da 0x2f12536c23b0bd6 0xe64002802b09f6) (w 0x35ec40d81dd072a 0x2aa462a82f7054e 0x287c48a43958bd6 0x3d447a9854d0512)) (q (w 0x29b41ca82fb0632 0x30c2f58b0302ce 0xa9c78743958476 0x52a1cccaa918aa) (w 0x244c05d85471e76 0x59c06489c701e6 0x2ee30f8b031ea2 0x2ec2a682890bed))) (q (q (w 0xbec18c8f511ea6 0xe5448a8399088e 0x59c11d80c30bd6 0x113c72c40bb9606) (w 0x30e456889100f6 0xe566bd8d9d19d1 0x1ec3ea810d1125 0x1c84345814b028e)) (q (w 0x3ce41cccca70a8e 0x3cc075839519d6 0x273c0648f2b0186 0x2eac45644fb863e) (w 0x33a460a82590f22 0x160c2bc82ad072a 0x3d2c17a8db505ee 0x390a30fc31f139e)))))))) (q (q (q (q (q (q (q (w 0x1a2c3b9814b0306 0x151c3eb872106a6 0x271e451851114b6 0x31c20d841f1e79) (w 0x275c23883530e32 0x3d142218185088e 0x129431d47199616 0x118c5b8839b1586)) (q (w 0xeec07587190886 0x32427d8b73138e 0xc7c4e785570c3e 0x367457344fb8476) (w 0x3ce4780461f9af6 0x1c6667f861f05e6 0x3ac38c82ef0b5d 0x32479580c301e6))) (q (q (w 0x2ec0b38b0309f6 0x38f41bd40c38aae 0x61439083530cd6 0x316c7378b0b0a96) (w 0x3be446547198476 0x6e438c861f112e 0x3c0a38cc2f505ee 0x3d4c4848add1226)) (q (w 0x30c38c82fb0632 0x2ec0b38b0309f6 0x1c667ab88e48187 0x244e2ab83b91ea9) (w 0x2c0c0b384fb0186 0xf8c5bc40c38176 0xa9c5dc85ab0726 0x230a27dc31f1552)))) (q (q (q (w 0x35846bd8d75120a 0x24124e3c2a71d9e 0x1e8448b879d1956 0x271c0d9861e93af) (w 0x394230fc4fb1552 0xbec18c8f5315ba 0x1d5449c89630c3e 0x258c3e684fb1216)) (q (w 0x230a30fc23b1272 0x35846bd8d75123e 0x187a3e6c2a71d9e 0x2ee0b380bb0186) (w 0xa3c1bd81d11785 0xc745c640c3863a 0xdec1a98f008c3f 0xe624e3c31d051e))) (q (q (w 0x3cac146837b06a6 0xe646198f548733 0x37046da80c90aae 0x6bc0d581ad03a2) (w 0x33246d44399863a 0xc740d781ad1e16 0x29b64e3839914b7 0xa341bd8353194d)) (q (w 0x3244e6806913ae 0x1d545308915063a 0xccc1bd49d79216 0x275c17b82f503de) (w 0xc74581839914da 0x2ee0b380bb138e 0xde61a9818306f1 0x325a1cccb411211))))) (q (q (q (q (w 0x3ccc3d0871508a2 0xbec18c8f5315ba 0xfbc53a8c930732 0x32540b38ef700f6) (w 0x13521ccc4f111c2 0xe641dd8f37062a 0x13642ab8e5d1246 0xec36a43158176)) (q (w 0xe7421c8437080a 0x32c067814909aa 0x3bdc354807b0192 0x13bc27584d902ce) (w 0x234441a888f1246 0x1dec220439989e2 0x32544238911088e 0x24e433486f10732))) (q (q (w 0xc542f5892311a6 0x13c426c81670476 0x3cb445643158176 0x2ca2354ccf51146) (w 0x34675861b0af2 0x18ec58d89cf1af6 0x47c09c4847863e 0x8bc25784b3030a)) (q (w 0x33a43108773050e 0x3d0c42381b106a2 0x3243548b4f01d6 0x1aa618f84d90c76) (w 0x369458584b31e61 0x36d41ca833f1ce6 0x273c31d86a905ea 0xe5626c823b063e)))) (q (q (q (w 0x37a4354c5111929 0x1c543548f0c908f 0x13541ce84370dda 0x1ec22788470192) (w 0xe5449188e51dee 0x2ec27884d902ce 0x19821cac3151606 0x52c087811100ea)) (q (w 0x115434586dd028e 0x144432589f70eda 0x22ac45188ad0b86 0x1aa640c8881114a) (w 0xeec56184a51651 0x111c2bc84429213 0x144406489f705ee 0x228c45686a90b86))) (q (q (w 0x160c30589091156 0x1aa618f8b1b0c76 0x244a4e3c3bb09a9 0x13640b383950d52) (w 0x2c0c05d84ef09d6 0x11544814395862a 0x90c11f85770bce 0x23842a885c30b76)) (q (w 0x234406489cd00ea 0x1cd4485873f11ca 0x10a43ba8727150e 0x244e2a888e08d53) (w 0xef4518829d0c12 0x1aa426884d508e6 0x19a4378874b0732 0x23dc4738939150e)))))) (q (q (q (q (q (w 0xc541ca84fb1246 0x13ac26c81670476 0x2c0c05d84f109de 0x19442e08cda862b) (w 0x1bc43b18d870732 0x242c1a283530cd2 0xa3c1bd83811272 0xc7405d84f10c3e)) (q (w 0x27fc4504395862a 0x248c47280c9108e 0x13640e88df51b6a 0x211e18e81af0356) (w 0xe740dc891b11c1 0xe6435484d505ee 0x239c49c86690de2 0x211c52d892311ee))) (q (q (w 0x13c418a831d072a 0x2ec26c84eb09de 0x35f205dcb0302ce 0x135a18ac00d0012) (w 0x24a21cac4d11686 0x3d1c79443998776 0x211e2ce8c868d53 0x150a4ebc1ab051e)) (q (w 0x296e49c89631e4e 0x192a536c0bb1cb5 0x1fd253ac60b19c6 0x1dac33388431212) (w 0x166440185c314ea 0x201c58d863b0b06 0x136427184f10fee 0x242605d880114da)))) (q (q (q (w 0x3394536c35306f9 0x24264848a7582b2 0x2d9a2f5c61f0bd5 0x7d40fc8ceb0666) (w 0x201c58d85eb09f6 0x396a53bc4d909e2 0x8ec4848a7714ea 0x297c40249098176)) (q (w 0x13c418f880705f6 0x2ec484831f100e 0xa42658a528177 0x294e76082f29213) (w 0x1aa458d8de31e95 0x2c6a354cbb30b32 0xb4c5b34a758b32 0x16145074a779dce))) (q (q (w 0x2c0e2e18cd0941f 0x315a585c79b0f3a 0x2c6e47188dd1b0a 0x2eaa595c45d145d) (w 0x11744194b4184ca 0xdec0c182590efa 0x1f0418f835306fa 0x1efc3dd85570d52)) (q (w 0x2dac3b34b438176 0x2d0c3d1851f14c2 0x155c35487c10b86 0xc7c05d87bb0f7e) (w 0x147c51387be8d53 0x1d8c1a283530f46 0x1f04785890b16ce 0x1f1435485eb09f6))))) (q (q (q (q (w 0x1d9a354c0bb0476 0xd4c3b94b438b86 0x1aa40ac8ef30f8a 0x1a460546a98176) (w 0x60c12c877d169f 0x2dae1a9837d06f6 0x2d0c1a28ef50f81 0x147c3e1860d140a)) (q (w 0x1aa43df8b6b0f46 0x114421b4b6b8176 0x13541ce83bb0f66 0x273426c86f10192) (w 0x183452f8e0f1272 0x188c3be80690f86 0x2ec5b582fb0d52 0x1f0c69387b696f3))) (q (q (w 0x1ee45bc8add0f46 0xc746e387b10f4e 0x2de605d8b6b0632 0x11cc30185510f7d) (w 0x1d2c4e680c909a2 0xa246f34b8d950e 0x1a43e087b30efa 0x2e342c188f900f6)) (q (w 0x383c26c87550c5a 0x1f0c3068a5f1216 0x1aa43118b790f7a 0xc6418e8dc705f6) (w 0x371a354c0bb16d6 0x29b418c831d15ba 0x5640b58ef30efa 0x15f2354c0bb0d52)))) (q (q (q (w 0x3b2a47cc1d103f2 0x245c51747dd8fba 0x2dae1a88f2294db 0x2de63d08e2d11c9) (w 0x2ee05d86a90f49 0x1aa625584cb09f1 0x34ca1ebc55707ad 0x298448a8b8d8a3e)) (q (w 0x3bec28f8c929757 0x242c38a81731756 0x1f0427188ac9757 0x1dfc22e87e29817) (w 0x33fe67d88aa992f 0x325e48a8a89192d 0x34ce3d184e30fad 0x18e26bec4e30f6d))) (q (q (w 0x30f25dccbb914ee 0x247a6d4ce9303b2 0x3c44530491f8c1a 0xa2476e837e9bc7) (w 0x2441f0802e9bcf 0xf5c2f5408d811a 0x1c0c40f43d7863e 0x39c06486e9143a)) (q (w 0x37d619f815687c3 0x3872707c1d905f2 0x329c11d83d702b2 0x2eaa70ec0bb02fe) (w 0x298426c84d50776 0x5646538e1d01e2 0x8ec05d83d702fe 0xf960ff83e49757))))))) (q (q (q (q (q (q (w 0x3422474c23b11d1 0x230c63c4d0985b2 0x317629a8c5c9187 0x3b7a63cc5311931) (w 0x5f462845338a66 0x355618d8d549933 0x2a0a6e0c1ad1b81 0x149c70b4a838a56)) (q (w 0x38b67788eec9c2f 0x2d324e5cd3b1395 0x6445bf4b4d8abe 0x36360c88d8c96ff) (w 0x271239cc5610e71 0x14a42a249c59a76 0x15162958de88a53 0x13ca0cfc19f0b29))) (q (q (w 0x6cc23644f38366 0x165629c8c6088db 0x3a3a381c5270e05 0x273c66445358a6a) (w 0x33262988dc298c3 0x1a226e1c9cf1c89 0x149c69345398a72 0x14ae2958e348d13)) (q (w 0x11b266fc53119bd 0x149c574446d8516 0x14c62988ad28a4f 0x2eaa344c1610d11) (w 0x1c0a569c0bb0302 0x31dc777881b0192 0xd3c0a88173194e 0x19d2574c33906a6)))) (q (q (q (w 0x30c5d5c2fb0632 0x8ec1eb8923161e 0xe041498ae89a4f 0xf5c4918d2706fa) (w 0x2c3c11d80bb0186 0x48c4cc40c395a6 0x3c461681511c1e 0x30e05d8ad30186)) (q (w 0xbd24ccc4510869 0x248c7804ad39bea 0x153450f8abc95d3 0x2b4c653831d06ee) (w 0x5640bf8e1d01e2 0x8ec05d83d70186 0x1f7428f8a048187 0xd3c1478c771ac2))) (q (q (w 0xdf41c0834506a6 0x3bfc6354a1f961e 0x46c0a94ad38fba 0x1d744b18ad31a4f) (w 0x35846ba89230c5e 0x287c17d831d0632 0x2c3c11d80bb07ae 0x3c40aa43d78186)) (q (w 0x30e05d80c307ae 0x371460184e307c1 0x39ec45643d781da 0x1f742e18a0887c3) (w 0x1d766e48ecf1aea 0x287e07680e70331 0x2b4e4728b1b11ad 0x13ea58dc923192d))))) (q (q (q (q (w 0x2c6c27dcbb91b56 0x30c0c0817f02b2 0x2c6a601c23b0176 0x325e0bf818102b2) (w 0x17946d5c5c30f35 0x199c1f08b411bd3 0x36aa1f0c5470e36 0x17a42f2871b88ba)) (q (w 0x152438d864a9683 0x1d1c3a089631322 0x302c567860b1682 0x6040ac83e109b2) (w 0x2ec0bf8ca70186 0x2d9c1a7800c87c3 0xf5c1f0825915ce 0x5fc65381590192))) (q (q (w 0x160c2ab8ab51a36 0x30c6018c971772 0x55c11d80bb0302 0xcfc17a43d78176) (w 0xf5e05d83d7029e 0x6041eb831f1635 0x30c05d815902fe 0x170c306876687af)) (q (w 0x1c7c39e86fb0dd2 0x2c140a981230242 0xce40a943e1994e 0xce61eb80bb06fa) (w 0x30c05d8d2707c1 0xce619c831f07ae 0xf5e0788c9d1a1d 0x3c417b82f5055a)))) (q (q (q (w 0x1747a98dc687c3 0xf5c53f82f90676 0x3c44a981230242 0xc7417d818102fe) (w 0xdcc18f83770632 0xce406180bb07c2 0x2ec19c80f102aa 0x1e4c289877e80bb)) (q (w 0x30e1158dca8177 0xce646b8cef1139 0x1e4c45f8a0f1175 0x1d2c2d843d7916e) (w 0x36ec3ff43e1934a 0x1c6e2c18e328b63 0x30123a0c3511df9 0xd6c6b0415d82ba))) (q (q (w 0xd3c6b0474786b2 0xd3c63b4a0f86a2 0x65c6754a7f86a2 0x3c84004800d001e) (w 0x273c311834f1e16 0x22da567c22d063e 0x2c6e2618bad074a 0x34aa5a0ce631101)) (q (w 0xcc41274bb984f6 0xdec69581cb05e6 0xcc618e805d1772 0x66a381c5110e05) (w 0x8341294c03855a 0xbcc67c82f4980b 0x248c3e68ccd1b5a 0x3c1a3e6c27506ee)))))) (q (q (q (q (q (w 0x2b4445f4ccd95a2 0xdec17d8923199a 0xcc40ac8c970f9a 0x155c6bc805d1a56) (w 0x1f3602e8d2b0662 0x356251ec0031479 0x296a64bc91d14be 0x35d4767851f09c2)) (q (w 0xd3c1a887dd1036 0x1d943284a5b86a6 0x23842e187471b0e 0xcc41a28a5b11ca) (w 0x24146f043318f9a 0x139c326876911fe 0x35d47678dc70b86 0xd3c1a88dc91036))) (q (q (w 0xd444de4747868a 0x8ac1294765869e 0x272c69d876998fa 0x285c4d082830632) (w 0x1f36198805d027a 0x94469d820d18f9 0x26840ea82830632 0x1f3402e8a17027a)) (q (w 0x72c5e147cd8662 0x34ec52dcd6d137b 0xdcc198805d027a 0x272a198c7cd06ea) (w 0x2eac1be47cd9a6e 0x283a5d5c27504f6 0x248c13d8bab0e8e 0xbec18e86748e8f)))) (q (q (q (w 0x29341bf838106a2 0x19d669589230e8e 0x155c6618a9b0b5d 0x34ac198867503aa) (w 0x325c38c467580ba 0x1d963b28d388e8f 0x1d941418a4d1ba9 0x19d43b2cb0f12ca)) (q (w 0x261a198c05d0662 0x8c481435b86b6 0x17469540238ae6 0x235c13287988ceb) (w 0xa9c0e5875c92cb 0x261e6c082f505ee 0xc741bb8c050eb9 0x3c40bf89870632))) (q (q (w 0x3c40aa890b0ec6 0x283a198c6750662 0x2c0c767475d937a 0x9ec12c88c31b92) (w 0x200c6db87fe9187 0x41c0ac893a930f 0x261c1a7834306fa 0xbcc06481b9049a)) (q (w 0x1cfc46182a705ea 0x36043ba87271216 0x3b3c6ba8c4a930f 0xd3c5e181cb1b92) (w 0x1d8c4c3837b068a 0x2e3a4c3cd811216 0xbd41a181630192 0xa046bd8a0f0f42))))) (q (q (q (q (w 0xdea4dec8d304f6 0x16ec10089bd0eba 0x238440385510b86 0x239c47288db0f8a) (w 0xcc433a8d81130e 0x230a198ca870e6a 0x16146f0475d84ea 0x230e7678d750c5a)) (q (w 0x83439f875d04a5 0xbec18c831d1186 0x19d448587550662 0x230e1ce8af68ebb) (w 0x1d746b18c051ac1 0x19d41988319063a 0x1d766538a268663 0x2dba4c3c45d1d2d))) (q (q (w 0x155c33a8d7911f2 0x56c3e243318662 0x26f626c8b1682b7 0x272a52dc37314b5) (w 0x296c50b8d350ed2 0xcc433a82831a76 0x19d411d83310eca 0xcc433a828316de)) (q (w 0x19d65718aa88663 0x35823b2c055084d 0x22b23b4c81b09c2 0x20aa4e5c8e509c2) (w 0x290c2bb4a178c1e 0x1354239839d0c12 0xab46d74a4389a2 0x2a6e0b5852494b7)))) (q (q (q (w 0x372a571c39d1559 0x170c5bc4af7841a 0x2c2a581c8e511c2 0x2352508c5851422) (w 0x94a536ca1114da 0x59c3e24b0b808e 0x1f0c2c28946962f 0x13c447b88fd0eaa)) (q (w 0x24025bcc7471216 0x33643f849018626 0x12c0c34b8f9dda 0x21ea049c093011e) (w 0x5dc3c54187923e 0x21d40c388789757 0x1ef448f87c2830f 0x61e0c383130f82))) (q (q (w 0x2ec248fc1790f51 0x111c7334bb182fa 0x61e0c38b789897 0x325e15680eb1461) (w 0x1ee43df85c3104d 0x23dc47e88eb11da 0x18a431384f109d2 0x61c39f87630e4e)) (q (w 0xcc4485877516f2 0x189e1a28342830f 0x1f0a413c4f10f5d 0x1e943d187b70d12) (w 0x1a263dc87a70f62 0x23ae090811b0e25 0x1eba476cbab0f5d 0x2de608c87d102de)))))))))) (q (q (q (q (q (q (w 0x1ea25d5ced90fe1 0x6a41974ccd815a 0x21ba197ce93034a 0x5b43e34cef9db6) (w 0x1fd25d5cbab02ea 0x25ba67cc86b02da 0x5e43d1491f923e 0x4665bc811902ea)) (q (w 0x21dc4378d6710d5 0x16ec1f38a3496f3 0x12c2e1855114e2 0x1cd43f38b0311c2) (w 0x242c5438ebf0e7e 0x239413188db11ce 0x8045294a35909e 0xd1449a834305f6))) (q (q (w 0xab44858e850d92 0x213c1318a350e3e 0x61c198887d11ca 0x270c12c8ebe946b) (w 0x28d40c3833110fa 0x1d1413b8d6094a7 0x1c541098e170f42 0x294c3f38da71216)) (q (w 0x28d4109818711ca 0x2c22529c187117e 0x3afc1a5865104da 0xf9c15885030926) (w 0x9dc74184411ac2 0x117422c88a10f42 0x298455e8c6d088e 0x21f444788350a26)))) (q (q (q (w 0x242c3b187150662 0x2e2581c9390e22 0x11ec23988b101d6 0xf9c47380bd0a06) (w 0x9dc74184411ac2 0x31b43d084471142 0x1f9c2888e17157a 0x1c7c15688e51606)) (q (w 0x24e4388890b0e2a 0x28d40c38a53117e 0x294e75d8368946b 0x1412581ce8b0f89) (w 0x24e43888a61137a 0x24ec0708e8c937b 0x234444788351162 0x24ec06489bc9613))) (q (q (w 0x22fc2898b091a6f 0x48c08f88070fce 0xc4083818711ca 0x3c44034b09946a) (w 0x22c24decd37137a 0x22fc28989bd1d12 0x48408e88070fce 0x61c584871f020e)) (q (w 0x48c38f49bd946a 0x2c0c4584a358242 0x2c2664c871e9607 0x1f9c3d088071a7e) (w 0x5640ba817b02da 0xcc40c3887d137a 0x55c0648702937b 0x21bc43684e110da))))) (q (q (q (q (w 0x29743db470390f6 0x12ce25981389a73 0x276a545c9231515 0x9e477749db905e) (w 0x84c4e187451b4e 0x34fc4ed88409a7f 0x2a2c3db87930626 0xcc43818ae91932)) (q (w 0x338c5304703937a 0x1c0e38187f709c2 0x12341c984a11a79 0x2ba66658a609517) (w 0x1c0e381895319c6 0x151c33083a31da5 0x2eb407080db0eb2 0x21d443d886d09c2))) (q (q (w 0x1c1443488711022 0x6543044d3d92c6 0x102c35a4d3f8326 0xf843b386050902) (w 0x2a1c78d8d69068e 0x242c3b187750e9a 0x356645788a51102 0x22ac2a885111222)) (q (w 0x13a427688a9115e 0x24e469e8ad109c2 0x1c0c198803105b2 0x162c05286b49a7b) (w 0x183431586050c06 0x1cd45a3830d0a36 0x298436487550e9a 0x242c2a88775150e)))) (q (q (q (w 0x22cc44182d91172 0x22f445184e1116e 0x1ad61988d3d10de 0x329c53084f10d11) (w 0x4343d14689827a 0x329c5308d3709e2 0x1dea5a3c6b50e06 0x34f622184410766)) (q (w 0x9844ed82fb169d 0x358e2348d3c969f 0x16543dd877d1dee 0x1c9c2a88a430192) (w 0x2d3c26c87750e9a 0x2af43068afe9acf 0x359c46288891dae 0x13c448587630bb6))) (q (q (w 0x23dc6b3c4ed09d2 0x2b4427888270f86 0x1c0c4de8331027a 0x9e4006413d8d6a) (w 0x1eec12b82530396 0x369c4de8ad109e2 0x4f65a3813d0426 0x3245218b9f1459)) (q (w 0x22dc45e88930b2a 0x2d1c2238d3c968f 0x22e46b38551122a 0x22f445a800b137a) (w 0x21bc3ba874d0e4e 0x1ad409e88b70662 0x329c75047038e06 0x146c2414b478fb2)))))) (q (q (q (q (w 0xd143598a050db2 0xa7405283430546 0x1dd43a686051702 0x154445c4d3d8c1a) (w 0x242c364830d1a7a 0x1c0c420821305b2 0x21bc35a84b7117a 0x4f609e88b70662)) (q (w 0x22a445585511ab1 0x2af427084e909da 0xcba35acca714c2 0x209c5684703992e) (w 0x15446ac8abc9a7b 0x22a445788ab0a22 0x2b4427084e909da 0xcc416c8abd9a7a))) (q (q (w 0x356623d8e469a7b 0x4f419887031a79 0x21ec48d88769acf 0x9644e24dab90ea) (w 0xe746d5882f06da 0x136426884d5090e 0x3ac5c281b915a2 0x72c2a68a5b05f6)) (q (w 0x34f419780eb170a 0x4f44de83311ace 0x24542238d38827b 0x242c364877511fe) (w 0xcc443789bd192a 0x2a2c516413d827a 0x9ae188826a8a9b 0x942417c27f1d01)))) (q (q (w 0x2aba4e2c27f0396 0x32344354a8b816e 0x323659a843c955f 0x3c0269ccad1103d) (w 0x34e669c8d3d823a 0x21b445186b5115d 0x1c0c69c84e11c26 0x1ad609e833105b2)) (q (w 0x1a22381cb471179 0x4f435a8123023e 0x258c6968ae88d13 0x48c08f8ca70a8e) (w 0x25b45a346b5827a 0x2af655e886f117a 0xcc435a8d3d065d 0x6b5827a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(17,487301631484064890391735115939970007236679),(18,7674741847757318922380),(30,30225912776724953459679272),(46,106115153772591),(48,918845935957803149),(70,6494010606653822566534),(73,62871226962405427120267400),(93,85771571404816),(97,1067478468093370536),(124,117659959279767),(126,1540278906819895321),(133,123615100178952994481725446),(137,163418362162067680691423887366),(140,864778550032556065),(146,68915413320611903885770907),(150,212523165492200682788326650029407069528578917757329434),(151,423386747846918173),(158,614087779472378416523222171680),(173,1116958680500396061),(174,10551947454772330766350),(185,10470162465),(195,9150666050926625628254),(198,80273610948643),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,111234457600773039487164461),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(219,194621209362531),(222,2089335797133173826439968242941962),(228,10847144912192706764806),(237,819750800968704134),(238,1035923583082487942),(239,1035927981128999046),(242,7302553858654636807934968194465862),(260,1342097980676988938),(261,1342130966025822218),(266,95669055742090),(272,136351656190009),(276,12685009069),(303,13577348635934796931113),(309,11806461178465904492561),(312,2271877479334687806636249575604240),(315,11745468561),(328,8892357563211104788625),(331,1080969475564880016),(332,864778550032515136),(337,1378131176279400466),(338,1378164161628233746),(343,100067639189650),(349,1000292125770471208420668547106),(354,1085473625216540847),(390,1441218405574549536),(394,1026919682631073959),(395,118479157797546218477649944),(404,136352328261814),(406,136351858475181),(407,9150449852303505703046),(408,136352395354206),(412,827016490278240978391219429393),(422,247607352920926877411749150748),(429,869290946961080477),(439,299616249518869623641804767264),(444,869295894964707473),(449,8892199941622528737425),(455,2434136767347830231678982132613144),(458,1117010919316668566),(460,8523422702080295076047),(470,12027664488512367419398),(471,12027736546106405347334),(472,2069018727022511956627962493747206),(476,9150666051479267893455),(481,7896161342680993431751),(490,95),(491,111230326070596808081096751),(492,1121514518809747640),(493,136903694803081),(494,132506655072457),(496,1032477055856009047308482863186),(498,15637487750),(500,2028466291749516073564784185065478),(501,13960339531),(505,1751925546767704074),(507,12175256455500821782538),(508,262473514573408822846990909467),(518,874050957662513207375844466702),(528,1085489020191482032),(529,995390085313699978),(553,4169446097500835807249),(562,16174932169),(566,1121528812594897041),(570,2028466291749516060052333485178886),(571,156546505898354161178027518096747805097990),(577,12470404365078758055954),(578,282280555275775397087943393298),(590,9150296679330988933145),(600,56826155070416369027793036),(601,74054823978158554413744268),(633,9187564032779745624237),(637,616566683599667824452074586256),(640,111829881506892948152139803),(657,1810588),(658,12987016786332369551377),(659,7785373756),(660,284754017687187878264692801561),(661,1585333595462557769),(662,35738154893343),(663,34760011924705551143452694),(664,57491443542417847953778846112267059206),(665,12765628834200420605963),(666,34760565381070958293868591),(667,8296213655892576140887563882840074),(668,355801964828901393),(674,34155548960833047976206358),(678,8486470661086043586694),(679,127006881423459),(681,194620672491619),(682,224308023345251),(683,227),(684,136355079839911),(703,1121523314097201318),(710,13208413748962376736809),(713,13282160193960348811304),(714,355810211233259542),(715,13282196226605859799080),(724,1117024664621465800),(725,1080992019110232232),(726,1117020816129196200),(727,9150666051479267508390),(728,8486430102296889712670),(744,13429734148749316948012),(746,16108069068),(747,16108069036),(748,15906611372),(757,9187564042674343698606),(764,4243215057748501389391),(779,299616854756740847033538379810),(780,15053083660431359901748),(782,16645005524),(783,1121528811319910569),(784,16443408564),(786,940940819793613608618845503568),(787,97867944640573),(794,131957033476281),(809,3539038),(810,14351864145614343323654),(811,1035945575932575878),(812,14499438098204019736582),(813,14647012050793696149510),(814,14315123789751604543522),(815,14942159955973048975366),(816,15089733908562725388294),(817,15089887040847405711394),(818,4464630030376420966425),(819,3481969),(820,3514655),(821,3547439),(822,3121439),(824,3514641),(825,3547409),(826,8486331036855090684078),(827,3514649),(828,3547417),(829,205517995051910487410682707974),(830,3318043),(831,3514653),(832,3121473),(835,2744607),(836,614087779472468488515769581600),(837,3547423),(838,14499591230488700059682),(839,14647165183078376472610),(840,3187015),(841,3186983),(842,9187577545776375972001),(843,3186987),(844,3219787),(847,3350827),(848,3383599),(849,16624574905800796888285198),(850,423364206314962958),(852,1103501219140788375),(853,1103507267192979656),(855,3186995),(858,614087779472288337382037192736),(859,3383607),(861,127005875364010),(862,118207567044679),(864,3547447),(865,206716307021912),(866,604178819176509683061008597138),(867,80273610948709),(871,28413151358205853526523936),(872,3547457),(873,14647165200672710262850),(874,2028448957264014187361744988487686),(875,3318087),(876,3318099),(877,14942313105852063088706),(878,15052993570294320398402),(879,711649014735487006),(881,1035908187906162790),(883,9187564044322335940742),(884,80273610948722),(885,262466865186225991416331452422),(886,3383631),(887,3481935),(888,3514703),(891,3187027),(893,1080944184179867760),(895,3383639),(897,702628068632248385),(898,3514711),(900,1085473625686122641),(901,3383643),(902,2170450588126765901213887908495374),(903,492728548786953075409384194062),(904,3514715),(905,702641815480746012),(907,616566985867570309308223029280),(908,9150665986049466630200),(909,1657452763561156656),(910,3023201),(911,1116972981198831736),(914,132502963716201),(915,3449191),(916,3481959),(921,3383659),(922,3416427),(923,3481963),(924,277331515939561726010775109666),(926,80273610948714),(928,106114483216529),(929,911199133549191299056666550380),(930,11745444009),(931,74962256289156830474207288),(932,3088755),(933,3416435),(934,3449203),(935,63140763971218915807341201539184787522),(936,13577312602188029632529),(937,10551929453568162258970),(939,4464634542775094181944),(940,12618090910408166268998),(941,122408203798455938494070850),(942,1711453627891933244),(943,27506272499040244306853919),(944,100949254004974105169363023),(946,71334740861516989502693515),(947,63778922938460),(948,9150548929847785488473),(951,62128581705807),(952,1035927975893524519),(953,1121502422705299616),(954,3440734),(955,3473502),(956,132506990280785),(957,74962293182703809416749256),(962,74962293182703809416757448),(963,86441664338046867269173273),(980,80273610948632),(981,1121515068766748853),(997,1026919683100868776),(998,9150670554525783654568),(1006,810742502202245148),(1013,2842718),(1014,1666395090622799925),(1028,14564376781),(1029,1080992019110232231),(1031,819735405792378934),(1033,1035933475129811008),(1035,927821796849270862),(1037,963869287847886934),(1039,80273610948698),(1041,481935743771099215),(1043,105561237168192),(1045,2454431560583041301546289728946210),(1047,132503433502889),(1049,508965588073840688),(1051,11326598117525976858630),(1054,6937391252185562137352696987500616),(1057,1657386792460812367),(1058,8486475169637231820883),(1059,1085494515601866921),(1060,36574286111356581564579872),(1061,118210788769875),(1070,819754099772031030),(1121,118761684787223),(1140,1080969473349263407),(1141,716157562165182492),(1142,105562780467233),(1143,125359158403281),(1144,13893189833),(1145,1612398074985767010),(1146,3383583),(1147,136354877718617),(1148,1040455771018895529),(1149,423374103127654432),(1150,136355548889177),(1151,3449209),(1152,299615645461891771488432029721),(1153,247614002861602096447494873094),(1154,13872496542763753201752),(1155,1657386792527921231),(1156,119310837670039),(1157,3383390),(1158,123616834470152191827386402),(1159,544999332895195192),(1160,50033148035103),(1161,1116958686003912803),(1162,51682952740896),(1163,1080990364070625361),(1164,1080950781651853342),(1165,4243233078744483151910),(1166,544992735825428536),(1167,864771402066083873),(1168,1855549574715605048),(1169,16644751449),(1170,74962256293719262832951494),(1171,1040456872678252694),(1172,1026940026280861894),(1173,508965588745044048),(1174,13624746122),(1175,1026937277300465809),(1176,36574249204355436173115448),(1177,11142297321521979711530),(1178,11806425149669892284448),(1179,131951865233501),(1180,3506270),(1181,423355959239458838),(1182,232747236229651964539936358414),(1183,13960339527),(1184,108205613165563492789141574),(1185,12987016786332369494033),(1186,1121528813870399654),(1187,1693419988063158328),(1188,14362288217),(1189,1585384727384105040),(1190,111225640025567413313937456),(1191,1020099166546584232057572294688),(1192,932354531118497878),(1193,118209782210714),(1194,11437526296992653131814),(1195,36574286111353832382849049),(1196,131949046407185),(1197,29922832695026112912244742),(1198,1288059732078305294),(1199,1121528814205984944),(1200,963850593868234838),(1201,3514721),(1202,8855473062466562695215),(1203,3449143),(1204,36574249204342789171839005),(1205,2892123),(1206,86322065752154),(1207,864771402066083904),(1208,2028448957264014187371642338213922),(1209,1040449725382910154),(1210,3481903),(1211,15503769766),(1212,36574286084320138514137113),(1213,19647073926779507122053142),(1214,3449175),(1215,990898031565185172),(1216,232749654376493142173167067150),(1217,3800452647788931833870),(1218,96768768712843),(1219,79172421263441),(1220,9150548936445525671993),(1221,1040432131183337622),(1222,1117010367546597430),(1223,117659958239255),(1224,3416445),(1225,7896075762191498395694),(1226,10738720907),(1227,14315123807345938333762),(1228,12322848423038628798478),(1229,87421577379930),(1230,10671538315),(1231,136903694032953),(1232,1085473625686343855),(1233,2892111),(1234,3416411),(1235,27808651550416138681237526),(1236,34760011924706101771681818),(1237,108203104070562660382826534),(1238,9187528005075795230806),(1239,86867257745438),(1240,126450683011155),(1241,423374102322216989),(1242,11745411211),(1243,105558955417664),(1244,85769021038653),(1245,13208413754460270542886),(1246,9150666050926625734750),(1247,711631969956159518),(1248,86868331618334),(1249,11812593803),(1250,1085468127255675049),(1251,1040450275608486038),(1252,972895731307430035),(1253,1117024663345430617),(1254,423355959239426062),(1255,16711983288),(1256,101167351980179),(1257,132505715417264),(1258,1080983221473689744),(1259,132506654875817),(1260,127007553347719),(1261,3468280650622654742545),(1262,113813078196362),(1263,13893157002),(1264,4464621029226762141752),(1265,15906472108),(1266,117653516066849),(1267,9150454358654328406176),(1268,2028404384168011861222355525255174),(1269,2170465435547780508135207559380998),(1270,1116979576859156510),(1271,208919893803116),(1272,1116998267818156087),(1273,963817603619823671),(1274,106113543676058),(1275,4280153591239116816464),(1276,114363102060679),(1277,1666398390298755122),(1278,136352327213111),(1279,127008023109798),(1280,711635265403674654),(1281,114363102503051),(1282,544998783139414076),(1283,13208332681418425950255),(1284,208914994790429),(1285,11806461178466844147744),(1286,1589837195895308344),(1287,1116998823144915064),(1288,111230030490286139036721200),(1289,1117010361103884343),(1290,7084261359569871495198),(1291,20106946762928426961919654196513439778),(1292,132505110683753),(1293,8486326528305781694598),(1294,824246153117778006),(1295,824252750724522122),(1296,108208048306936699987705926),(1297,1080959577744744497),(1298,1035914782559445025),(1299,1711429987989159996),(1300,127558851551271),(1301,91819892490375),(1302,8486470663288824971398),(1303,1657386792460615728),(1304,8486326530506415587462),(1305,127008023109834),(1306,1116980129165262968),(1307,118211594215559),(1308,1026942225639629000),(1309,8855301946026721869968),(1310,163424407602926079720237907974),(1311,13691871387),(1312,968389382498336903),(1313,7505377983709173572520184189345890),(1314,75264487744119319828267208),(1315,13872496542212252172313),(1316,75264635363109006095352008),(1317,1914089222441615402),(1318,106115020226720),(1319,136904768684244),(1320,963886330949066886),(1321,114859759266021443621003296),(1322,1657386792527913033),(1323,136905573990569),(1324,6715263390866586460175),(1325,118209849516179),(1326,7626978365443625745080110658355225),(1327,544998783139381304),(1328,51683221241888),(1329,423388948615282714),(1330,86441553801710807428620317),(1331,6107578442),(1332,2028466290842674116885172300431366),(1333,1441187618644819997),(1334,111230030877608351911256112),(1335,1085497268139204777),(1336,1630365194696540234),(1337,1121528813870252208),(1338,9187564043225643098295),(1339,616568195125877223662843969680),(1340,1040449725517127830),(1341,190221619118106),(1342,114363102093451),(1343,106115557032050),(1344,1085494518957400233),(1345,1585333594590093344),(1346,869295894494961809),(1347,3407966),(1348,51682952347677),(1349,116010826260627),(1350,10551929453568162258958),(1351,1044962122311327951),(1352,10671570977),(1353,423369154989801494),(1354,118761685926023),(1355,423388948413816857),(1356,106113543618705),(1357,12987016786332369543185),(1358,1950088878576943126),(1359,136904768421977),(1360,8486475169637500305608),(1361,118211594469465),(1362,118211593576519),(1363,109413756493959),(1364,8486331036855090659496),(1365,23879015370781403396653070),(1366,13208413754460270772294),(1367,8486466157489234174016),(1368,1121523315976634537),(1369,1040455771153162409),(1370,1121523315976364201),(1371,8560329705974331457736),(1372,1040455772629491847),(1373,1121530463808970968),(1374,41210733353437602916793998320488333344),(1375,232760535631337505000222089233),(1376,132506722107596),(1377,1040450275608510671),(1378,1121528814205984976),(1379,3468343687822224572433),(1380,10551893412126692425745),(1381,100059182276637),(1382,96718234826095207838384153),(1383,1121502422772408497),(1384,6107627552),(1385,13651707639209487368242),(1386,136903627759817),(1387,15089887047995372142626),(1388,109412145684615),(1389,16617114724944771795730637837180223498),(1390,106114483200145),(1391,12765628834200219279389),(1392,4464535439940503601184),(1393,13208765039629923311714),(1394,7932870154652696526982),(1395,106115221553325),(1396,5829716114530350923806),(1397,614073271439935583372760580126),(1398,132505111232621),(1399,8855486620551492485288),(1400,7932924197847889428614),(1401,8486466158589753491590),(1402,8486466158589753491595),(1403,1026919682832425128),(1404,132506722107595),(1405,16617195862012337906097615151594356742),(1406,2028466291749552967052931537059858),(1407,63140682836628136580608174587552268354),(1408,2271889873848535090615370251567138),(1409,74961296563054194958008351),(1410,100616052662407),(1411,10738720791),(1412,74959267587867864047075448),(1413,111612242813067),(1414,1666430276203339874),(1415,132504104575136),(1416,819742003734659211),(1417,2068998919981883390543564107759622),(1418,75264524642109967228846280),(1419,136347495178271),(1420,136903694680181),(1421,846820504349002472911067013142),(1422,1558295504352436253),(1423,6775131975356348764950071230414920),(1424,931039717331005828323848421448),(1425,87421711761553),(1426,1441187618913452057),(1427,1711431637659377756),(1428,118761685942470),(1429,1657386792460353553),(1430,1012658830855501810954313785354),(1431,9187564043225576104141),(1432,1085473625686147217),(1433,1121523315976626377),(1434,1085492868750647503),(1435,12322848430735546228806),(1436,67963555842068352477073370509482319890),(1437,168229104672791),(1438,869298093987963025),(1439,916177787583101432530488442964),(1440,1540348726613663766),(1441,522479686363365468),(1442,117659959222411),(1444,13318999609771288756258),(1445,14020070494803673833564),(1446,297137347494716228791800496162),(1447,55311824528014958588583953),(1448,103916064104594),(1449,1855518784363036704),(1450,828762948495466634),(1451,103366625956794904088928263),(1452,1085495067505197165),(1453,136128068501605072126751667825461470355474),(1454,1085495067505270953),(1455,14020070482157679116345),(1456,202317723664461),(1457,127008023118031),(1458,118761684885527),(1459,1121502422705299632),(1460,8560329705972183711912),(1461,869295894763405457),(1462,12618090908207934595091),(1463,127005875372207),(1464,1121521666105204940),(1465,1121523315976560841),(1466,8560329705974532849870),(1467,136905372664009),(1468,104579684319966602952441882),(1469,14905509701243808317480),(1470,1841997539315113994),(1471,30225064158939170161885194),(1472,522480785271013458),(1473,1035883993079472151),(1474,100616455241875),(1475,118209782268051),(1476,1612416766616059942),(1477,108208048433055081739894822),(1478,927827294809727057),(1479,12886196257),(1480,1085481323207401670),(1481,111611168940171),(1482,932353985255563403),(1483,4169450606598625550368),(1484,9187564043226314367183),(1485,13208332681419164295238),(1486,1040455772629557383),(1487,14564352146),(1488,1040450275608486035),(1489,1040449725315375251),(1490,123314603015261730619539481),(1491,1855549574715605080),(1492,36574175430889938740510752),(1493,105563720744993),(1494,12618090910408166268950),(1495,1504264403250921486),(1496,6752224489640446550161),(1497,1121528813870399686),(1498,1121523865061171369),(1499,16443449524),(1500,106114751733806),(1501,1121523863249158325),(1502,136354006196424),(1503,7674741852705658241169),(1504,1657452763560935472),(1505,103916198355110),(1506,972895730300936330),(1507,972895730904776839),(1508,262473513392650549699564290058),(1509,941366134862651530),(1510,8412683687543810080918),(1511,1026938926433222791),(1512,299615645683329272013247643682),(1513,66528104644640),(1514,14020966698481915174944),(1515,117269494144196338226946082),(1516,122407096840658888262115334),(1517,122105197422654854925770786),(1518,990891434562527379),(1519,1666398390298886226),(1520,132502896590993),(1521,1085495617328111782),(1522,132502896615594),(1523,1035927981598785670),(1524,109413152407687),(1525,132502896558225),(1526,106115489988641),(1527,1044962122311000233),(1528,132502963200081),(1529,819742553758810166),(1530,34155401386895302713409567),(1531,869295895300268189),(1532,7121294492848293650486),(1533,1049465169229701254),(1534,869295894964723857),(1535,1040428282691272873),(1536,869298644146520118),(1537,100617327558790),(1538,11812593837),(1539,1441255788969852960),(1540,86871888756769),(1541,131955757547609),(1542,1121523865061097589),(1543,134702389682322),(1544,8597218681173656813736),(1545,1950085030084952078),(1546,118210788769938),(1547,968387729405657223),(1548,98416425255046),(1549,13892198475),(1550,968361341193633882),(1551,16616688737389691836617105506075492358),(1552,1040432681274695830),(1553,96217066455174),(1554,8523413684433464967302),(1555,279794095952418218034696757270),(1556,7933036814229268979851),(1557,1035927981598531718),(1558,118208238706835),(1559,963849492678492241),(1560,968361341193633816),(1561,1040455773166624934),(1562,5387070839943407804471),(1563,75264635363109004216041653),(1564,69823804979453883109982342),(1565,1080985420496978064),(1566,828762947891486858),(1567,114363102445643),(1568,14832722058),(1569,1049465171377447046),(1570,15369437304),(1571,1878064824006098994),(1572,423364756406353958),(1573,113813010128967),(1574,1035947225669755014),(1575,125908511481958),(1576,87971601817739),(1577,11745411227),(1578,132504104665261),(1579,13651113095330943262770),(1580,711647911263723535),(1581,927828394320977935),(1582,12322888959833724805134),(1583,96768768688167),(1584,9187559539074112323751),(1585,105559022370848),(1586,12617969311018801094687),(1587,864770297587572767),(1588,105563720646689),(1589,1585318751786762269),(1590,1585329197416046624),(1591,7600923311624432263215),(1592,7600923336362504347663),(1593,19948973322278186973741062),(1594,797233348962942992),(1595,98967590600818),(1596,12322906976431257542726),(1597,68915892971992665942253714),(1598,8412526042313250930856),(1599,6936795525814429106322),(1600,810742502202261534),(1601,864790096045736000),(1602,7084360468456138932288),(1603,132506721845420),(1604,103915661418662),(1605,8523413693231168536710),(1606,8892357580805170086086),(1607,127008760971335),(1608,131955220422673),(1609,136349911556124),(1610,16643735641),(1611,8486470648443270488198),(1612,87421711687819),(1613,968361891486474387),(1614,968365739173101703),(1615,968374537145409671),(1616,100617059385479),(1617,100616790917270),(1618,118208171556999),(1619,1278045),(1620,113257818792014),(1621,79172958330896),(1622,846778446919319706),(1623,7600878270131204579382),(1624,6936795525814429106327),(1625,8486321992267675230262),(1626,53199082463666751790989448),(1627,106115221594272),(1628,846776247157735571),(1629,127008962691278),(1630,1121502421899878560),(1631,131951999426590),(1632,127005405601927),(1633,15571148966),(1634,96768768532615),(1635,9187577558973266985127),(1636,409871001766641678),(1637,86869539495966),(1638,698140964632444952),(1639,70428415458710187276583046),(1640,13577348635934797389872),(1641,111225640025577860217970735),(1642,12064621012759039246370),(1643,711604479078096926),(1644,10603733025),(1645,72846488427326089379168412),(1646,711627570298839070),(1647,12765628834750780792858),(1648,69521204589671502350762184),(1649,10603962398),(1650,10604478497),(1651,1121523315976298665),(1652,1121502422369697965),(1653,1121502422369714342),(1654,423374102792110105),(1655,105563586011200),(1656,118761685573767),(1657,1117024664621293736),(1658,117661569327182),(1659,824257149844930711),(1660,927847086958428193),(1661,7114268759),(1662,7651139671),(1663,14362165337),(1664,963857189796782110),(1665,7121294485151041167390),(1666,8892199937224012447774),(1667,9187347845151808798750),(1668,86867257516055),(1669,15637799081),(1670,7932888169051206008966),(1671,118209782210694),(1672,1582191371073917348503010435743750),(1673,13893181578),(1674,136905372336297),(1675,91819892457606),(1676,127557711626329),(1677,16711983318),(1678,86871082803233),(1679,8892199938323725557814),(1680,1080977172481056822),(1681,7121262966551994310710),(1682,7600878300365559554063),(1683,10738720925),(1684,136904701567177),(1685,1425454),(1686,3506207),(1687,13208386729564038815782),(1688,128106460790951),(1689,117658213883932),(1690,869298094457921712),(1691,64983231206553371181047834),(1693,16175112368),(1695,203417369329699),(1696,75264635363083714307678375),(1697,1035945575932051590),(1698,8486466158037581258886),(1699,864776894657339417),(1700,96768768565387),(1701,1121530463808970936),(1702,6789226074074862731402),(1703,47152350125983441451794458),(1704,824254949747777674),(1705,10604380193),(1706,1121523862846480534),(1707,58337459954917691727519774),(1708,111829881547431942942285874),(1709,1117019159009247337),(1710,68915413334124902462079110),(1711,1026926829993599151),(1712,1116991675178483832),(1713,74962293182703809886544017),(1714,100615985512595),(1716,117655865303126),(1717,13355924648408021327914),(1718,8412584596255299461288),(1719,1121528811319910573),(1720,13651113095330339184727),(1721,963879732268687506),(1722,1116991675178483829),(1723,124806650757288),(1724,74962256293718160435437736),(1725,1026921332368310440),(1726,6040526935),(1727,8412526040113757872262),(1728,106115221545133),(1729,16443400372),(1730,131949516464240),(1731,136349911810141),(1732,10469916765),(1733,7121289990348647784615),(1734,30225396227355194209665034),(1735,1116992770998689846),(1736,1121502422705234089),(1737,103367400738063698075312153),(1738,108203325485551235583762502),(1739,13872496542763753201720),(1740,1012654900665982928595003260938),(1741,824258249020907674),(1742,8412584592956965920913),(1743,8412544060559849742471),(1744,18777373889420711876228171802628988962),(1745,103367622207080622914215958),(1746,134704402981043),(1747,824258249020907659),(1748,8523224525001234464906),(1749,8486367016716593528870),(1750,846777897297723539),(1751,968375087236792467),(1752,1040432681274720431),(1753,114363102224523),(1754,8523422683936205406358),(1756,1040437628540108969),(1758,1121531012960420020),(1759,136904768422068),(1760,136904701386921),(1761,9187559539074112315559),(1762,824246153117777944),(1763,98967590600728),(1764,98967590600810),(1765,1026919682631098536),(1766,927840490828922958),(1767,8486430115490425069607),(1768,75264524642109965081100456),(1769,1035891143395270746),(1771,702641815480746077),(1772,8485749997727039873047),(1773,6174670880),(1774,810742502202146832),(1775,12987052815129657344025),(1776,1035926881885814886),(1777,8855364982672039051352),(1778,9150620988537844391975),(1779,1085495066498539680),(1780,13577452218725958025232),(1781,11437373169657520111647),(1782,3367548648892260790728930442054176270729756678),(1783,869298093987979409),(1784,11806425149670160719904),(1785,11806208974138932191257),(1787,16711983320),(1788,869298093920878737),(1789,106114483224721),(1790,7895918079570966880271),(1791,1824012830908153922),(1792,1441218405574606873),(1793,1837523629790265410),(1794,411078048925814595148352666896638757109794),(1795,9150666051479267565734),(1796,963870386419318807),(1797,123617129618052973334986786),(1798,13872915380277273608248),(1800,10671595665),(1802,1914089222441812010),(1803,1585329197348552721),(1804,114855848939151958800687190),(1805,100617126535303),(1807,7895922621109853274198),(1808,9187564043776405405867),(1809,8892294512816187367510),(1810,1121502422235340957),(1811,117570471175457090184601610),(1812,869298093920854161),(1813,117657408552993),(1814,810745250980306975),(1815,891425031574052344718489354278),(1816,1085495067438227601),(1817,1657386792460812336),(1819,1121502422705283232),(1820,208914994651196),(1821,64684652639368610373615632),(1823,122406174417886809864421391),(1824,963875885588070457),(1828,4243233078744483184682),(1829,1010267275345448851108805279782),(1830,487304290122605574901487157182466651111458),(1831,13356379571894910541866),(1833,100061464150048),(1834,34456821063449881121734662),(1835,16643981405),(1839,222849155601896803509655912454),(1840,75264229273503114548084790),(1841,1540282755446235158),(1842,51680335159311),(1843,114363102478407),(1844,927827290380312637),(1845,1121528813870096557),(1846,510089331045096733532215312406),(1847,131955220938833),(1848,1002758937318736161087940681743),(1849,134705006960819),(1850,113255738122257),(1851,12987435621097715007505),(1852,1121530462466654392),(1854,1121528812259319953),(1855,86441664446142054620454934),(1857,100617059377297),(1858,4169387534761486311456),(1859,16617053857906804222867422093791944710),(1861,3468397761254389964825),(1864,9150404794861318774800),(1865,828762946549137542),(1866,7600923328665922953231),(1867,9664438288),(1868,995410430440046736),(1869,1080949679992610877),(1870,1080949679992332315),(1871,123617129618057371784257570),(1873,6491118844266153468700924303376398),(1874,1121528813870317752),(1875,963870381855465495),(1876,136128068440738034159215693611858126782470),(1877,15827716260403152658446),(1878,12027736552154121953286),(1879,423388397919535130),(1881,96722920708922994317451296),(1882,247616118039010515035940519970),(1883,2271877489007275099306782794203152),(1884,36574175430877293685628960),(1886,9187451442787450806451),(1889,13208332681419566997542),(1890,131955220652110),(1891,9150512902143969075257),(1892,74960116241692341310070841),(1894,423386199030833184),(1895,1080962878159519856),(1896,594245071879327059109264850984),(1898,132506721951920),(1899,868445),(1901,864776896603971648),(1904,1026919682966642856),(1905,108203104088588605979025455),(1906,7895855029178331422735),(1907,1080963428250927248),(1909,131954281152545),(1910,12885172255),(1911,98967590600794),(1913,10469253151),(1916,508958440845598752),(1918,869298093786652817),(1919,810742502202245153),(1922,106394622638968621696245792),(1924,1121502421430018193),(1926,106394622792125093887311904),(1929,761880),(1931,131951865233441),(1932,14020606473185700462652),(1934,927847637990088785),(1935,9187582049927437025461),(1936,6789212565475876470904),(1938,869295894763380881),(1943,66498041350774506225090708),(1945,12987624833858474328096),(1946,136905372475561),(1952,7674638263315078406280),(1958,113259362271313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546965,get4 s2546965 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546965 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0c64989690f5d 0x47c12982590f6e 0x1a2409e83310086 0x1342344c6b509e2) (w 0xb643448abd199a 0x13c426c813d0662 0x34dc43746898d6a 0x329c69b870292d3)) (q (w 0x47c6538ae912d2 0x2d424787a90246 0xcc435a84f10d12 0x195a09ec13d020e) (w 0x5e43be4689808a 0x337c3fa46b582f6 0x2a445c747039002 0x35aa4b4c13d0662))) (q (q (w 0x2b40aa4abd8aa2 0x56408c891f15d3 0x4f41988969171e 0x4f623484428233) (w 0x55c06489231759 0x1dd44be89531162 0x247e08c88bf11ce 0x4f223bc47f08ed)) (q (w 0x13144508969873a 0x2d1e49c87050b2a 0x22842a680c91cfd 0x2d3c3d08b031ac6) (w 0x5b445f88d3137a 0x247c49c8669100e 0x213c198811910fa 0x35ec3134b038232)))) (q (q (q (w 0x270c12c827911f6 0x20bc198887d11a6 0xcc443e816d0426 0x2c0c38f891f100e) (w 0x286a417c119137a 0x1e8423d8b470192 0x26f464b8b4f1162 0x239c403816d105e)) (q (w 0x46443e891f109e 0x213e08c88bf0662 0x1ac400183ab16ad 0x14cc30482b70546) (w 0x2e0438287110e9a 0x23842a889390eea 0x11ec447883505b2 0x247c40388db1162))) (q (q (w 0x22fc473882f012a 0x2f3426b46b18232 0x23840dc891b073a 0x1ac407588d3170a) (w 0x46446d882f11ce 0x1d7c5ad84c48d63 0x17e476683a509b6 0x286e49c870508f6)) (q (w 0x9641a1820d0f99 0x72c296836d068a 0x2dc54582f905f6 0x286c45880eb145a) (w 0x1ac4450890b0d92 0x234441a89bd11ce 0x247c403816d11b6 0x20bc04a833110fa))))) (q (q (q (q (w 0x1ac608c88bf109e 0x2bda417c1f70535 0x213e12a825703ee 0x3248fc007182d) (w 0x2a8a4c2cd5f130a 0x2be250dc39d08e6 0x1e123bdc77b0ace 0x3d023c2cac10ace)) (q (w 0x6746194a2d8516 0x2a2e1dd8ba1178a 0x3822551c25904a1 0x2bde1738ac19a12) (w 0x1eca581c0ef02a9 0x16244f54b4789ce 0x2d5e00283fe969f 0x16ba5adcb4502ad))) (q (q (w 0x289a5d0c197034a 0x1d444314bcd8696 0x2dd23a8c8550f12 0x7bc68a4c178b32) (w 0x37442cc857d199b 0x48409186fa9a13 0x34e61ff84449a6f 0xcaa69ec3d51215)) (q (w 0x27f44284d63949a 0x2bae1ea8aea93fb 0x1dfa198c3d50661 0x20026b3c16902be) (w 0x36de3fc87f51046 0x21ba6ddc16d10ed 0x37d63fc8dd582da 0x38da6ddcdbb1001)))) (q (q (q (w 0xf543f54e0986b2 0x383e1408dee8fd7 0x384e43b81790f7d 0x14861c883930a41) (w 0x2d7a70ec28f1979 0x2a1c530852d1322 0x70c352452d87aa 0x106c21046a587aa)) (q (w 0x2fe438487888837 0x2d7e64a8a608843 0x153a58bcb17100d 0x31e42dc8843073a) (w 0x1dac37687330cce 0x289c2e1844f0ec6 0x37dc524454f87de 0x1dae13d8cbc8e67))) (q (q (w 0x22ea524c06d0021 0x29c271ac893089e 0x96469d4e3d87de 0x2d7e1ea8b5e9c87) (w 0x200a722c3d51e19 0x23b2723c7f5089e 0x8841b648ed8d6a 0x39661468cbc9ca3)) (q (w 0x1e1a72dc34b0fcd 0x1f9c4038867021a 0x1fd272ec3d50f8a 0x37c258ec7d5163a) (w 0x3b1432546818d02 0x3a0603d86a49cf7 0x3a263cc81c30f11 0x211a55fc451157d)))))) (q (q (q (q (q (w 0x19c33d48478356 0x10d42818cdf0066 0x152438a86ed0e16 0x19e1ea83ef08a2) (w 0x3c1233dc3d5157d 0x1c2e1ea890b0e2a 0x852386c3d50e19 0x1c3a485c04b00ae)) (q (w 0xf5426884d508e6 0x12c60c484b08e1f 0x15fa55fc44f11b9 0x75c2c0457f839a) (w 0xfbc55f4e8d8782 0x2afe1ea8439086e 0x3a3e08f811d102d 0x19ea340c681144d))) (q (q (w 0x84c0cc467b82d6 0x3ac606887c09d43 0x37660e18dd90ffd 0x3aee46b81c310c5) (w 0x235c4318e811005 0x12be25787329d03 0x151463680c90819 0x1dd2206c3d5089e)) (q (w 0xf54570477587aa 0x1f1c0b8878095c3 0x3afe0ba87e282e3 0x1c52760c16d100d) (w 0xf545314ecb9a7a 0x337666e880094c7 0x5c233dc3ef0cf5 0x32a445041719ace)))) (q (q (q (w 0x21261ea88489953 0xbe464f80eb0331 0x51e1ea81469acf 0x12fa0a5c3d50295) (w 0xf542a544bf87aa 0x151e1ea85468a97 0x5120a4c3d50291 0xf540a6414587aa)) (q (w 0x250e1ea8942829b 0x1412283c3d50a0d 0xf54281450587aa 0x15261ea85488a07) (w 0x130a2a1c3d50a85 0xf5426244c387aa 0x13061ea84c0898b 0x253a284c3d50a11))) (q (q (w 0xf5421a494f87aa 0x10de1ea8436886b 0x10e2219c3d50865 0xf544e6443987aa) (w 0x24f61ea893c939b 0x29824d9c3d51365 0xf543674a6187aa 0x14961ea85248d9f)) (q (w 0x2a4a52fc3d514bd 0xf544874a9387aa 0x194e1ea8652921f 0x24e2543c3d5150d) (w 0xf543bb493987aa 0x2c7e1ea8b1e8eef 0x2ce24abc3d512ad 0xf5449d4b3987aa))))) (q (q (q (q (w 0x2cde1ea8b369277 0x20f238bc3d50e2d 0xf5448a483d87aa 0x4be1ea812e922b) (w 0x246a495c3d51255 0xf545c0491b87aa 0x2a5e1ea8a969703 0x1e1a676c3d519d9)) (q (w 0xf543b3478787aa 0x28161ea8a048ecf 0x114a6efc3d51bbd 0xf54419445387aa) (w 0x23ee1ea88fa9067 0x3922312c3d50c49 0xf546244e4987aa 0x260e1ea89829893))) (q (q (w 0x399273bc3d51ced 0xf547364e6587aa 0x3abe1ea8eae9cdb 0x2b1a731c3d51cc5) (w 0xf547454ac787aa 0x3ae61ea8eb89d17 0x3a124c0c3d51301 0xf5402e4e8587aa)) (q (w 0x1d1e1ea874680bb 0x1c624f0c3d513c1 0xf545a1471987aa 0x2c6e1ea8b1a9687) (w 0x31aa4ccc3d51331 0xf547994c6b87aa 0x24761ea891c9d9b 0x378a544c3d51511)))) (q (q (q (w 0xf545a04de387aa 0xf861ea83e09683 0x276a08cc3d50231 0xf546d549db87aa) (w 0x2de61ea8b789b57 0x61a4dec3d51379 0xf5477c418787aa 0x2ea61ea8ba89da7)) (q (w 0x2a6a73fc3d51cfd 0xf543584a9b87aa 0x352c2cc8dbc87ab 0x36f675589388d63) (w 0x1eaa755c5a51769 0x1c142614ed98646 0x263c56087ee9dbb 0x2b061d284c4931f))) (q (q (w 0x3b7e34189a50a09 0x3ba6192832318f9 0x2244449847b1639 0x37f66fe8790963b) (w 0x52a778c1b91c5d 0x1a40a54ef580d6 0x58e0b187c29def 0x22f2461c8c3086d)) (q (w 0x13bc36e4ef98a22 0xb3c1934efb89d6 0x16646668cc29e03 0x7641df8976999b) (w 0xaa61548dae9e07 0x179a4e4c0eb1391 0x1c5439f8549081e 0x3cc5e34daf88aa))))))) (q (q (q (q (q (q (w 0x18ec2d186aa978f 0x1ec21b46ab8c7e 0x1d962e987649e0b 0x3c1e224850f0a91) (w 0x3da785c4cb0c7d 0x152a786c0050016 0x3c4647a8f0f8e2a 0x1b5278ace7f089e)) (q (w 0x91278dc4950146 0x78c60f4f2383c6 0x91c04d8039003e 0x19ac0a581490492) (w 0x294a60fc2b90d16 0x294e701866315ae 0x26c00f80390cc1 0x39fc0a48249048e))) (q (q (w 0x1a8603d88f50d42 0x8c6562823114e5 0x23d608d817d02a1 0x38125a6c1ed1699) (w 0x307c1b54e059e46 0x51a60fc6d106da 0x25e0658103012e 0x3a8e368866b1d45)) (q (w 0x3b2e2708ecb0a85 0x349a791cdc111b1 0x2d643284d2782b2 0x1f940b787c29e4f) (w 0x31da795cd271e53 0x10f444f4f2d851a 0x20140b387c29e63 0xe742614f2b9e56)))) (q (q (q (w 0x3cb679683809e67 0x53479bc68b0ca5 0x3cee4c88a869e73 0x194a79ec6c11bd5) (w 0x8041a14f3f8da2 0x3d1656888bc9e87 0x10da7a3c25911f5 0x268e227854b1346)) (q (w 0x1f927a4c34b1be1 0x33b43e14f4b82fa 0x3d4606887c29e9f 0xdb41b481e115ad) (w 0x3d565d6886e9ea7 0x21f27abc0d30f5d 0x26942814f598232 0x7542c04f5b8e02))) (q (q (w 0x345e0eb8d169ebb 0x277a7afcc5302ad 0x22c2384f618056 0x3bc074896e88e3) (w 0x3d9623d8a629ec7 0x14227b3c7050eb1 0x246ae4f6988f6 0x146a24d5d801a)) (q (w 0x2d5c2204d45842a 0x2d5e2218b71189a 0x21427b5c71119bd 0x27f27b6c7af01ae) (w 0x338424449fd8442 0x10d43438ac899c3 0x2b2669e8b528d0f 0x14125a9c0690291))))) (q (q (q (q (w 0x11ec262450588f6 0x3dc6083893a9edf 0x376a7b9c2fb1591 0x3cfc1b44f75888e) (w 0xac0028d389eef 0x138c48a4f798dce 0x3df63a687749ef7 0x5944bd4f7f8c0a)) (q (w 0x34f439f497b81a2 0xe8c2b84f818bd2 0x3e1606987b29f07 0x1302763cec710d5) (w 0x25327c3c4e701a6 0x25363bb8ac90cce 0x19327c4c7050989 0x38c49d4f8b9e76))) (q (q (w 0x3e3e1318ac89f1b 0x3aa2623cc47150d 0x145c28a85090a66 0x208c1d3839f134a) (w 0x3aa61f7875f150e 0x3e462b1855d1701 0x3e4e0c881950b7d 0x1d7c7c883851d51)) (q (w 0x2a1c39a8f9308f6 0x1ec0a64ea987de 0x53421884c49f23 0x4343c34f938a12) (w 0x38a61a98e289f2b 0x17d27cbc6ef0eed 0x242c1a14f9988d2 0x46c16682c30262)))) (q (q (q (w 0x5bc0b387d70fee 0xd3c140837d0f6a 0x1ed27cdc159149a 0xdfc1a987d702de) (w 0x37ec7cd881b051a 0x292c3bb4f9b82b2 0x3e6c4f2886c9497 0x3e6e1a98c7e93cb)) (q (w 0x151a4f2c9e51c55 0xfbc4cc4e2b8a22 0x2eee1658bba9f3b 0x3e7e1a783511035) (w 0x18de31b8f010c7d 0x1dda780c32306f5 0x170c7c54fa18e6e 0x27ce4f98ac89f17))) (q (q (w 0x1fdc7d1c98f1399 0x27ce4f289f29f4b 0x1ca43bb4fa790ae 0x3eae086893a9f53) (w 0x6045428f9f06f9 0x1f5c4c78faa950b 0x3e7c1be81831f5b 0x3ebe3fb89e5051a)) (q (w 0x27947d783791f59 0x1b0432943798fee 0x2e965d285489f5b 0x27ce41f826313e5) (w 0x228a7d7c51118d9 0x21b454287911c2e 0x279469e871513e6 0x27947d149f390ae)))))) (q (q (q (q (q (w 0x20fc4f98dfd0fee 0x2a141bc88a2950b 0x98c7d3437993e6 0xde641f837910da) (w 0x15224f9c0b7055d 0x99471d4a8588ba 0x7c45b44dfd84b2 0x2bda0f8ccc30aae)) (q (w 0x194c62486c11bfa 0xde417d883f10ae 0x37f41208fa495ef 0x22aa71dc83f13ca) (w 0x199c1bc81f10e36 0x22a471d871b8eee 0x38ee41f88570386 0x3545a74af795ee))) (q (q (w 0xb9c2f2829f0542 0x199c2e188a905c6 0x22ac457871b0d82 0x229457b86530eee) (w 0xbec41f88571102 0x35671d87b506f2 0x263c38dcfad05cd 0x215c71d80d51bfa)) (q (w 0x3561bc82fb107e 0x22c4457894914bd 0xdc41b98f9f197a 0x3561bc82fb01aa) (w 0xbec06a8f8f10d9 0x3564f2883f06f2 0x95a1b8c44f0a95 0x23d44c7437383ae)))) (q (q (q (w 0x1f5c3c882e70192 0x194c535826f0d82 0x390469e86c91592 0xde642b89e510da) (w 0x263c08d817f02a1 0x2a643c84af78192 0x263c4f2851f150a 0xb9c0648af70fae)) (q (w 0x1dd44b3837910ae 0x28ba57bc93912c6 0xdec12c8281185e 0x2bdc17d88ab1c32) (w 0x1ddc69e86670ec6 0x2d2a1bcc37901aa 0x22bc45588b10a22 0x2bde69e87631146))) (q (q (w 0x206c106827504a1 0x2d0c30587430646 0x170c57b8d910a22 0x35469e88a30e7e) (w 0x1d0e45583790372 0x264c1bc81b91911 0x35606a823b0e86 0x152a3a1cba5152d)) (q (w 0x2caa4c9c45909de 0x264c5294a9784de 0x3d4c13682690e86 0x170c3da830319da) (w 0x27944408819114a 0x354436837910ae 0x34f43b187150d92 0x73412a40d59156))))) (q (q (q (q (w 0xde640d8e2304d3 0x2c023a1c9e515c1 0x48c70f499383d6 0x9344bd83430fee) (w 0xb0c643886d04b2 0x6e40d88bbb0646 0x388c602837892f7 0xde44bd87b486f3)) (q (w 0x15f42bd802b0c72 0xde24bdc8b10b32 0x2be42204379859e 0x2dd42558b3514a7) (w 0x215c4bd83791d4a 0x22b44588599114e 0x2b84436437981aa 0x2794255c2590506))) (q (q (w 0x25ee06a88ad10ae 0x215c4f284ab04a5 0x952255c0d5115a 0x212257bc9df0ab2) (w 0x268417d89230a22 0x2482580c62313ca 0x188c4c489219a7a 0xcdc58088a29313)) (q (w 0x25ec64385831312 0xde46b484ab041a 0xdea1bcc0d5115a 0x321c0fe81f51912) (w 0xa0c311820d0f9a 0x25ee14182528957 0x12ae06a88ad0956 0x83464385831311)))) (q (q (q (w 0x2c0612980d5115a 0x21b458082590e85 0x12ae1bc88570956 0x181439882db1c5d) (w 0x1ca43a6830115ae 0x1ddc3ba8ac911f6 0x206445288ab0aa2 0xb6e12c88a913ca)) (q (w 0x15cc3a1c1b904a9 0x15443bb85830e52 0x94c10688ab190e 0x22bc42b886d05b6) (w 0xde445480d5115a 0x3e7c1bd42db8956 0x229c1068d151dd2 0xb6c453c97b0506))) (q (q (w 0x35445684ab1162 0x35445388ac85b7 0x229e7ba85f48957 0x1cdc2dd85c10c86) (w 0x80445585510eee 0x35445689e504a6 0xf42dd497b9152 0x1cdc18086450b72)) (q (w 0x15443bb8ac911f6 0x21b44bd82591156 0x183430988b10956 0x22941bc88a905b6) (w 0x8ec457885713ca 0xc24487403d8aae 0xde61828f7685b7 0x228a255c4471229)))))))) (q (q (q (q (q (q (q (w 0x27946ed897b8a22 0x3b941234b01888e 0x22c2595c2590526 0xbec1918b4f9c1a) (w 0x2e9640d8f9f06f6 0x22c41bd8d6913dd 0x160c5d285a503fa 0x26266b4898893df)) (q (w 0x27be2e085ed13dd 0x22c44fd84811145 0x22a44f58dd10542 0x9244c181bb0382) (w 0x1e4440d806d0562 0xa24149828f1656 0x215c44088a504b2 0x155c45780d5115a))) (q (q (w 0x1dd43a686530cd6 0x2d3a0e0c03d107e 0xfbc2dc8551135a 0x27bc57382fb1146) (w 0x17dc2fa85830b82 0x22bc06a88ad0382 0x1d8c3aa88ab1602 0x22443bb87371a7a)) (q (w 0x3b8c4d688b08383 0x35442b85831312 0x1ddc394883f115e 0x9647d3481b807a) (w 0x704436881b0bee 0x2c0406a88ad1156 0x2c0406a88ad14a6 0x1d54509862c8383)))) (q (q (q (w 0x215c6b488b11a7a 0x7042cc88b10b06 0x3b8a06ac0d5115a 0x22a445788ab1f52) (w 0x215c0e0858301aa 0x292a01ec03d107e 0x37c08540d587de 0x5220e0c1490296)) (q (w 0x14446ed481b9e6e 0xbec1a9837a90af 0xd5c1aa8c7c9313 0x1d463a8885093df) (w 0x1422509c9b716f1 0x2184525c47b07de 0x2012580c85910aa 0x1fd43fc88011496))) (q (q (w 0x2cae55688749497 0x2d3e26d84df0db9 0x1d82343c06b0d0d 0x1d5452e47619f2e) (w 0x7dc7704a5d8d92 0x376a5bcc37f06fa 0x3b7449c4ba58a3e 0x27a265ec3a5185f)) (q (w 0x7a400a821f057e 0x4141b680970206 0x18343b340158296 0x7a6773837a812f) (w 0x227473783ef0d0d 0x2e0215fc79d11ba 0xb2c17a46878aa2 0x72c4658d7b1d9e))))) (q (q (q (q (w 0xa746e18ad29ad3 0x1b441b482fb05ea 0xd143ba86530e9a 0xd441ab88791d7e) (w 0x22b26b4c1d51ad2 0x139c393874d1486 0x1c643e0877509b2 0xbd418d82fb11ca)) (q (w 0x238c4658d7b1d9e 0x370c7be8ad29487 0x8341a1829d05d6 0x238c46e85511486) (w 0x35a40ea88d70396 0xe7442588ac9487 0x212e48d8f6514c6 0x35a608e811f0df5))) (q (q (w 0x22ec46e85191095 0x1f8c08388d70372 0x238c0e98a431ad2 0x362c6d6484b83aa) (w 0x362e42582f69487 0x213a6c8c2591591 0x232c6c582a71096 0x213e465884e9b17)) (q (w 0x212e4258d8b05f1 0x19a4364801506d1 0x34f449d80330cee 0x200c0b289cd1272) (w 0x21e4464882d1116 0x93c1098d66802b 0x32400a84e7115a 0x212c17682ef05f6)))) (q (q (q (w 0x1bea127c31d03ee 0x212c07380ed1386 0xc7412788e4863b 0x93e76787c103ee) (w 0x287c45684e70029 0xc644da82571ace 0xbec06488e5049e 0x1f0442582ed05de)) (q (w 0xc6c1908ece849f 0xbbc427424f849e 0x93e12781b11096 0x200c43c815f1275) (w 0x41c6b48d370fc6 0x32412b82f10686 0x46218cc84b1942 0xc6419982f303aa))) (q (q (w 0x23941278ca10662 0x19de0b287c0863b 0x52427c3370639 0x22b427388790626) (w 0x31ec07980158f82 0xbcc15682a71832 0x239406488cb04aa 0x212c1278213143e)) (q (w 0x296c00a4c7b863a 0x31ec0e986fb1486 0x287c47280c9109e 0xc74425824f0426) (w 0xc7675488ba802b 0x32f439384d91441 0x213e1d285510eea 0x35ec1538d0b1b7d)))))) (q (q (q (q (q (w 0x3284013820d05e6 0x54127884b1196 0x2e0423d88ba9443 0x350446b860b0aa2) (w 0x288460c82f303aa 0x238c00a824f1096 0x3cc37d4a2191ba 0x288445640eb81d6)) (q (w 0x3502510c84b01d6 0xd0c6308c7b85a6 0x54127884b05e2 0x84c35d80051a6e) (w 0x288410982571442 0x35a64da8a209943 0x3b3a6c5c9c31441 0x93c6c5822d18f6))) (q (q (w 0xc646b481cb002a 0x111218cca210426 0x2b7c2bb889d073a 0x1a0c34289a50e4e) (w 0x23c42658a4495bf 0x1ac44e8689088a 0x1e742a88adf028a 0x41c02281591176)) (q (w 0x238c3f1828111ba 0x369c69a83430ee6 0x3504767834f0c36 0x72c46b83191b02) (w 0x35a40dc82f103aa 0x141098ca11006 0x32412780151442 0x26ca00ac8cb1096)))) (q (q (q (w 0x11ec7ad414582be 0x14643f0415f8eb2 0xc667d085be849f 0x1d642618ea70ff1) (w 0x23c6297886e9097 0x2a3c51985ef1615 0x194a510c0f11852 0xcac1bd4a9d953a)) (q (w 0x31ee131824495bf 0xc7c3b98acf0701 0x2b3e13f8bfe8ee7 0x328653e80431821) (w 0x32844a98213199d 0x6b418d8b55000a 0x36cc5fd8be296ab 0x3a47af4be3800a))) (q (q (w 0x9542f784431886 0x32865f18bfb0332 0x110c4fc8d311ebd 0x9546988d389a83) (w 0x32846a084610bde 0x34c42214be397c6 0x2f8c12b8c111943 0x2d560d6859916aa)) (q (w 0xe1c1c585b91111 0x34c61f185aa97c7 0x3240718927115d 0xa3c63b4d39919e) (w 0x34e446c4d418512 0x362e03d84389ad3 0x3bda49ec0691279 0xf8c75e416982d2))))) (q (q (q (q (w 0xa9c6df85ab0726 0x94413c87ca87c7 0x3dfa4e2c2a7138a 0x113c4194dfd8aa2) (w 0x386619e82569c1b 0x1fdc3ff884f1001 0x387e2ca884f900a 0x226c44c8d591121)) (q (w 0xe02711c893113e 0x5646a98b8f1b3a 0x38ee7398e789b3b 0x1df2427c84f0fe9) (w 0x98c5174e4189c6 0x1d344ef8e229cf3 0x155c2c08e1f0eea 0x3cc17880c9053a))) (q (q (w 0x3b44e78d9d0052 0x34aa75ec2ed1806 0x3af61788ebd1c32 0x27da02ec05d1a55) (w 0x200c3e38519197e 0x32fc2f249f78ff2 0xe947b74ebf9006 0x18620c80609dbb)) (q (w 0x1fc2772cf5510d9 0x6f277bc80304c6 0x18242b986130902 0x1fcc4e087f90c0a) (w 0x1d2c39488050ff6 0x27146958a870eee 0x1ffc3e582170422 0x36fc35885830b4a)))) (q (q (q (w 0xc417882a7053a 0x3d4e17689cf1d7a 0x3da4e2c2131389 0x315c45c4f5596e2) (w 0x315c3f04f5b917a 0x3dbe7ad810d0fca 0x3dbc3ef810d116d 0x3dbe543893b0e96)) (q (w 0xa7431d860b1756 0x1ac42f58f530192 0xbb44e789c5054e 0x316a7cfc2f11d7a) (w 0x17bc3b289cd07f6 0x2eac291846d0472 0x3d541cb80550ba6 0x1406482ad1f3e))) (q (q (w 0x16943e582111ea6 0x1ac42f58d2b1b7e 0x2f0c75e89cf138a 0x15615382f105da) (w 0x12ce73984b31b49 0x3d541cb846d0961 0x15402884b30c76 0x17ac3e5833f1786)) (q (w 0xab46df86b10b4a 0x273c4e28005054e 0x1561788ebd05da 0x13e471d84ad0271) (w 0x48c078835700a2 0x1f2c2d18ebd00aa 0xbb44e78dbf0b4a 0x11a41fe446d854e))))))) (q (q (q (q (q (q (w 0x124148808f07fb 0x48c15381530316 0x27142f583e5072e 0x84402a800505e2) (w 0x36fc2d287cb1d7a 0xbb415386b1139e 0x26c426044b188da 0x62c0a94765997a)) (q (w 0x11b427c84b1009a 0x27142f585a30246 0x3af402a80f105e2 0x273c6df85a50f96) (w 0x11b617682a70d62 0x182c2fa85c10ecd 0x3af44ca80548963 0xbc44e285eb0316))) (q (q (w 0xa9c35889cf1d7a 0x14425944f985da 0xff402445a386ae 0x48c148804d011e) (w 0x1f2c108800507ca 0xe5c2d184f9054e 0x1f2c236863b1b4a 0x273c1538dbf0b4a)) (q (w 0x3af402a812305da 0x32646538a6080ab 0x2754091815302b2 0x14626805509b2) (w 0x18fa1fec0f11d7a 0x12ac221446d9886 0x14176846d09f3 0xff4091815302b2)))) (q (q (q (w 0x2d0a1fecebd01e2 0x33fc236c92b0a76 0x136431f8c0b0b06 0x15417684d91632) (w 0x1a021fec3fd01e2 0x22ac43687d70696 0x21022d1cc2f135a 0x168c426883f02be)) (q (w 0x18ec305846c82bf 0x57c26c8cff1816 0x160c14b8c99194e 0x175411c805d02bf) (w 0x5641f3804107f6 0x8e6108812302a6 0x1440268ce90315 0x57c0474297845e))) (q (q (w 0xf940a981590316 0x48c02483e7000a 0x1241ab823882bf 0x8440918153052e) (w 0x57c1a8823888db 0xa5c024843b08da 0xe742b387cb0422 0x15b42c0857d156a)) (q (w 0xa9c0a989b507fa 0x15417882ed0192 0x155c75e812301e2 0x279476988ac82bf) (w 0x1c143a68e230eca 0x33fa11cc9390eea 0x34642c18c0b1086 0x34f43a6873f1c46))))) (q (q (q (q (w 0x155c64582390eea 0x57c07880050192 0xbb41788ebd00aa 0x11ec7ad415f853a) (w 0x2c6c44942398c0e 0xff67b787f4852f 0x11b675e821319ed 0x12322d1c5131bb5)) (q (w 0x11b469545d5894a 0x273c0af8d9c8bd7 0x1c3445d468185da 0x2982386c80311ba) (w 0x20fe31d876589b2 0xbb4340850b1ce6 0x18ec25680c69083 0xa9c15684b30272))) (q (q (w 0x133c4e6884e818f 0xe6c62d863b094a 0x31c029804b1eaa 0x273c06482ad023e) (w 0x210434085eb02be 0x142d385a1078a 0xbb41538dbf1d7a 0xff42678e1e8097)) (q (w 0x20fc3058d83176e 0x169c1e2804b194e 0x14064829d0b42 0x1a042f5815f1d7a) (w 0x12e15382ed1b7e 0x27da1fec40d1d39 0x1514386440d9c8e 0x51a1fec07b07fa)))) (q (q (q (w 0x1f540868e7b0cda 0x329c20683fd1126 0x324484863b0c16 0x36fc07b85810b06) (w 0x31a1fec0050aae 0xf8c1fe811f00a2 0xab4420804b0f96 0x15475e82f1054e)) (q (w 0x17ac17689cf02be 0x3a6c1b5404b8d02 0x31bc44e405190f2 0x2e7c2ea863a818f) (w 0x12e199804a87fb 0x9042a885e911c5 0x2542206c5750ae2 0x1c9c76b840d0a22))) (q (q (w 0x34f43ba89cd0e7e 0x338c6ed440d873a 0x12ce4ff80f6895b 0xccc1bd81f907c6) (w 0x12c02a80051b7e 0xbb41788ebd02be 0x3dfa2a2c2ad054e 0x169e40287ff1382)) (q (w 0x34f44e6873f1d7d 0x3d5423180928bd7 0x10342a44463800a 0x182c2d38093088e) (w 0x12dc231863b099e 0x36fc2c189cf0192 0x3dc1fe893912c6 0x37a43ce4093800a)))))) (q (q (q (q (q (w 0x23a42f58ebf00d2 0x7fc69e873f0126 0xab414e83e303f2 0x160c3408ebd0192) (w 0x34ac15382ed1b7e 0x11b4025815f0a8a 0xbc415684b300aa 0x57c0258ebd000a)) (q (w 0x14026808c8097 0xc842d28dbe809b 0xbdc6da8dc280ab 0xa9c3e5832100aa) (w 0x183449040558096 0x302c2278cf4811b 0x1d345368ad28127 0x57e3bb87750cce))) (q (q (w 0x200a0ffc5110cf5 0x1b443458935028e 0xf8e1e88b4c85db 0x34aa206c3e714e1) (w 0x35c26144639546 0x3ba41bd44b389c6 0x15161298d6d041a 0x94a2f5c02913bd)) (q (w 0x2ba40a9466d866e 0xa046a481528d03 0x1aec344470d8302 0x132c62646898086) (w 0x111420984428997 0x20fe2bc89d48827 0x2106405892d15dd 0x33ac427c04b05ed)))) (q (q (q (w 0xf743544921863e 0x155c53a8d4b1766 0xd3c69a89a10cea 0x367c17a861f1afe) (w 0x273c4908d6f00aa 0x51c3f843dd863e 0x21ba176c68b05da 0x21d4436887b1ab2)) (q (w 0x37f443d461f90ee 0x241233ac87710ea 0x13842a346a989c2 0x213e42782f2920b) (w 0x213a496c5a50bed 0x30a0e7c1cf0642 0x5bc3df40c38ad2 0x23ae09188ea92a3))) (q (q (w 0x2ec24d6c007192d 0x83c5f249c1822e 0x1360d5804c841f 0x3a2a4c9c55f1325) (w 0xe2478d49c582ce 0x212e25b884a93ef 0x11da134c27f04d1 0x37dc52244778712)) (q (w 0x132e01484ca948b 0x1ac208cc6230231 0x1434446b18362 0x61e31181868d13) (w 0x153a3a3c6230e8d 0x19ec033454f8a22 0x57e311815e80cf 0x130233dc07b1a55))))) (q (q (q (q (w 0x13844244a6d8192 0x285650a87ee94eb 0x2b02551c25b1325 0xe645e24ab581c6) (w 0x30e461983bb000a 0x1a3c35682728733 0x246119809084e7 0xbca119c1b9109d)) (q (w 0x188c6228f21062a 0x1e72347c331063e 0xd3c34746ad80da 0x2b061988ce916ce) (w 0xcc2574c1ad18c1 0x7544904aef9242 0x34c431c49218662 0xb4c52181969637))) (q (q (w 0x248418f8cc718c2 0x17457781d30662 0x24545d28d329243 0x29de53b8c609487) (w 0x13ee198831f09f5 0x72c3478da70309 0x248427d82131b02 0xcc418f884f0ee6)) (q (w 0xd0c1ba8ac089f7 0x2674109846d0396 0xcc43b9831f109e 0x13ec53b89210246) (w 0xcc418f884f198e 0x72c1408ac088db 0xcc418f884f00ba 0x75402e431f88da)))) (q (q (q (w 0xcc202ec31f15de 0x298202ec05d07ba 0x26c218fc915171a 0x8e6623874b0472) (w 0x152c2a484e31e25 0xf765068e2a8663 0x4d60ac81351755 0x11b63d2849d0ff1)) (q (w 0x211a24ec35313cd 0x2ffa0edc1db03de 0x376a27dcbef03f2 0x2732347c16b08a2) (w 0x124c242477381a2 0x56409b8baa908f 0x26c6760887c9243 0x2392506ca15100d))) (q (q (w 0x29de4318879060a 0x2b063ff8d97100d 0x1fc4401826f0f01 0x2d9e788814895df) (w 0x2e36401807b1139 0x264a5d5c5111125 0xe9425f4bb19056 0x2f0e0be8b04976f)) (q (w 0x68c486830f06d9 0x310e1c786db0dba 0x17a42f2844f1d89 0x3136348872a988b) (w 0x1ffa637c1771229 0x21aa64bc85f01c6 0x12ba674c879089e 0x9fc49644a98952))))))))) (q (q (q (q (q (q (q (q (w 0x31946578c96895f 0x12fc2d884c1097e 0x24b651188fa8b63 0x151c2a5844d1c05) (w 0x2f54111865c995f 0xdac1b481e70ca2 0x33de1e98e0299d7 0x34663d28313100d)) (q (w 0x4b2698c0f10f49 0x3744f4412d879e 0x339206ec30701ca 0x2e3a4f4cb8f06a6) (w 0x27a64f481591bf2 0x23824abc47b12ad 0x34d643b88611416 0x35263bb86ef0871))) (q (q (w 0x36526b7c3ef0869 0x3b7c0a34d7f874a 0x284e3f58a129b2b 0x36763db830310dd) (w 0x36961b48df114ed 0x22ec46e8d5911ad 0x179a6dac8ad11c6 0x35fc45b4de984c6)) (q (w 0x37c645f88b91146 0x1f42011c0230ae1 0xc2418987cf00ba 0x387e07c80b89bfb) (w 0x2f926fecdfd0f45 0xc8c65b4e3b841a 0x101420585b8996f 0x7b40f18572880b)))) (q (q (q (w 0x257c20e8a7283c7 0x1e8c0ba87ae8817 0x32ce659886092bf 0x55a739c4e11229) (w 0x1cc42cb4e7b94fa 0x1a7634e820a9d17 0x1b5275ec1b91539 0x11e46b580390752)) (q (w 0x10e420283c90902 0x35bc411855119be 0x1ddc39b86ef07de 0x3b8a76fc9390e22) (w 0x5b46334f118b0a 0x3c4e2888eca98cf 0x3dea637c45118dd 0x17409d87af171e))) (q (q (w 0x187a78dc443088e 0x2a1c3a582f9053a 0x3c6c1df802b0052 0x3c6e02e886d12de) (w 0xe744378cef1351 0x1ebc271810710f6 0x1ebc27184f910da 0x2c145e1815702b2)) (q (w 0x25bc78d87f101da 0x2e3a27cc05d10da 0x26a602e8159160a 0x23ca78dc05d171d) (w 0x23a451748f38b06 0x3b40ab4f2190f2 0x3b6e76d8f649ea7 0x3d567a981070236))))) (q (q (q (q (w 0x21b443780690fe2 0x21ba7adc05d10f6 0x3d5602e887b1eaa 0x28f405080db0299) (w 0x3d6c7aa87f10a66 0x21bc23d8b81056e 0x2e7443a85510c3e 0x2a1c33487110e96)) (q (w 0x34ac43d85571272 0x4c408886905b2 0x21b427c878b12de 0x3d9227cc05d10ee) (w 0x28f42dd80a10c86 0x39243bb83f50e6e 0x155c2fe8b9d10ea 0x204443482d910f6))) (q (q (w 0x21bc43b801310da 0x95c10082b700ba 0x3df430f45fd83a6 0x1742fe8557173a) (w 0x2e7434388748bfb 0x17443b887b0aae 0x21bc43d847b0bfa 0x25bc27c805d10da)) (q (w 0x1a460f44f980ba 0x147c5e645fd84c2 0x181230fc8df0fca 0x2c1463446878c1a) (w 0x110a5cec05d02b2 0x16ac5e6c3b707be 0xedc1ff8b909c93 0xffa1dbc0050722)))) (q (q (q (w 0x1422085f50ba6 0x258c19887909723 0x3d56223893913b6 0x2e447aa8e1b1a55) (w 0x16b418d80091b22 0x1400384f9076e 0x2e740fe82fb0ace 0x3c0c0fe8e491e06)) (q (w 0x73c420884e876f 0x2f342d44841800a 0x104c7bc45a99082 0x210642781d30056) (w 0x11b40b48e970a8d 0x30f46a989230192 0x22920b4c00505ee 0x157445988cd1ae2))) (q (q (w 0x258c0b4446d8ac6 0x342c69589390cd2 0x210468985ad03ea 0x1c27c8f030b52) (w 0x1f620b4c3b7000a 0x2b021dbcf691366 0x2e7456445a993da 0x1c27c805d11d2)) (q (w 0x20ba420c2fb000a 0x74c12b8255041a 0x20be02e88411a56 0x277a11cc239150d) (w 0x20be4178005154e 0x1ffc3fc8d591001 0x1e7403488029083 0x2a9e00285ea914b)))))) (q (q (q (q (q (w 0x3d4a560cb9d0955 0x144c40387e70236 0x1e8445f88350bfa 0x2b046ed84e1111e) (w 0x111c002800709f2 0x2a1c3a5846d0ca6 0x252c5824ac1973a 0x206445885fd0fee)) (q (w 0x11b456087911102 0x194c54389630e96 0x1400384f91272 0x3d523c8cb9d088e) (w 0x1e446aa8dbf05f6 0x1400384f9173a 0xffa3c8caa702d2 0x1e4422085f1082e))) (q (q (w 0x20bc0b480051a56 0xa470c82f882d3 0x140b481d313be 0xbe40fe8d7a82d3) (w 0x2b223c8c56705ee 0x248c48a48199446 0x285a417c4471352 0x222c416821f093e)) (q (w 0x3804564862f11c6 0x1b4418986311202 0x102469e87550ca6 0x1f9a480c91514c2) (w 0x271428988071786 0x240445888bf1297 0x5a4002800709f2 0x1b6c15d490194c2)))) (q (q (q (w 0x3a146698ba908b2 0x1e9c3d887c10a1a 0x102448087b70f8a 0x1c27c891514c2) (w 0x11b469e873f000a 0x248c4d48a870e96 0x1ef41898ba88577 0x248c15d88db11ae)) (q (w 0x1400384f91352 0x1f146c988068577 0x240645888e7117e 0x3ada15dc2bb1a55) (w 0x29841d184090a1a 0x26a44918759122a 0x1ec43e189390e0a 0x1edc3da87b90f7a))) (q (q (w 0x176c0b4807f0852 0x248c69e8a5c942f 0x1c27c8a171352 0x252c5304a23800a) (w 0x248c51188b1117e 0x20bc15d8a171352 0x20bc4ec42bb82d2 0xc4c6e342bb8576)) (q (w 0x35341798901054e 0x26a44918ac905f6 0x9dc002800709f2 0x24e4382825504b2) (w 0x5a415d81d31d06 0x11a41488b908577 0x367c1538dc30523 0x73c0b4884f1552))))) (q (q (q (q (w 0x24d46da42a78576 0x1d2c32986d1053a 0x13e41488d2b150e 0x5a44d48005000e) (w 0xa9c18d800905f6 0x2e42148c2bb039e 0xbe2417c4690516 0x3340dc82ed01da)) (q (w 0x1cc41518e2f0142 0x15445eb86630d5e 0xb646da88dd056a 0x1ddc39486531eee) (w 0x2a1c3a5846d04ba 0x20b445688e311ae 0x1f0402e8ac904c6 0xa444178ac904c6))) (q (q (w 0xbec18d8009042e 0x1400384f9054e 0x26a469581cf0c46 0x2678181690576) (w 0x260048d1b0575 0x213c12c89a91ee5 0xaec00481d304aa 0x26002800709f2)) (q (w 0x33604580890261 0x13020b4c5fd0ca5 0x2e7c52042918e0a 0x1c0048bc701e6) (w 0xaee079891e854f 0xbb63c5852510f1 0x30aa27cc94912f1 0xfec64645fd800a)))) (q (q (q (w 0x273c26786ab094a 0x83413c8250905f 0x36cc024425183a6 0x13e53e83fb009e) (w 0x2452480c1ad1475 0x381a4a4c263129a 0x7f42d7494b83ae 0x177404b494d8afa)) (q (w 0x177669e87150a86 0x120a4bcca5f0fcd 0x1f3c4fd82e5013e 0x1f44331805d056a) (w 0x3e2c4198ad7043e 0x1b043a68b3f0aa6 0x365c2c886530eea 0x1bdc69e87550c5a))) (q (q (w 0x380c6ff89970e46 0x25e427084ed0a76 0x144428d851d1bfa 0x18343e987c90fb6) (w 0x17745d345538fce 0x18342a98c931a7a 0x9bc43b45538fce 0x5dc00845dd8f36)) (q (w 0x1f6e07480ef1862 0x25e618a8d771289 0xeec54785ef0885 0x30e40138bce9353) (w 0x104c1cd49cf9866 0x288e06887c4942f 0x28ee2d28b5d0c7d 0x285e1dd8c4f142d))))))) (q (q (q (q (q (q (w 0x31424b5c96b0a05 0x6040264a4182fe 0x322c0148ca2809b 0x3d7a52ec55712ee) (w 0x7547ae8c8b0052 0x84c5728c8a94fb 0x2a9e2c082570052 0xdbe433822106dd)) (q (w 0x2dfa560c9090c6d 0x111c50c4ae58b96 0x2cfe1ba8d6c9433 0x26825aec17f1935) (w 0x35ac4144b91967e 0x32225cec191032a 0x38ec64341f583ea 0xf7627883dc974f))) (q (q (w 0x270c57b81590e15 0x834774470b974e 0x345459f82531342 0x31f2385cd3b0e16) (w 0xe045268b0f03fa 0x2343e14af79a76 0x3447d5408d87ba 0x1f1443387e7100e)) (q (w 0x34ec02e8ee9011a 0x60471481590b06 0x2e9c57b82fb0e16 0x342c59f408d980a) (w 0x2e9c57b808d1342 0x6542dd408d9a76 0x48c37443dd8322 0x1c2e0aa815301de)))) (q (q (q (w 0x1d3a5d3cbd311cd 0x13bc223845715da 0x29843b18ba517a6 0x1f0c3f2879f1a7a) (w 0x2334446817f0302 0x2bb645e85111a82 0x30b44578cfd15a1 0x3ca2576c8bd15da)) (q (w 0x2bb40ac837f06a6 0x2bb602e8d41055e 0x2f4c26c863b11cd 0x144c1be815914c2) (w 0xb0c5fb87e5117a 0x2bb6576834f0592 0xb0c0f4818106f9 0x2bb402e8b51055e))) (q (q (w 0x484057815683d3 0x260c6b441e983d2 0x1a402e8865139a 0x3d442ca4aed84ca) (w 0x227c0ac805d10ca 0x1e7c402884d15da 0x6125e6c15903d2 0x1f0c0ac89811312)) (q (w 0x21945e688e31a82 0x1a4155829d00ba 0x21340f488050f3e 0xbec4c087c29313) (w 0x2bb44718d410702 0x3cac034805d10ca 0x29fc0e18f2295db 0x1a144b3837d05d2))))) (q (q (q (q (w 0xc2473f82fb11ce 0x17443280d11302 0x2bb444f81630f86 0x21343cf80691312) (w 0xaac0f48805053a 0x26065b58f2c82c7 0xc940fd849d1969 0x37ec02e8c77051a)) (q (w 0x3e5445e41fb9302 0x17443287c31303 0x7ec0c187e51e6e 0x201400582ab02c6) (w 0x26043f2416383d2 0x52c034879f0306 0xdf40ac80d11e6e 0x219442681e9100a))) (q (q (w 0x58c15782c316a2 0x21920b1c7c300ba 0x7a63e1805d0ee6 0x5c0d182030ca9) (w 0x1b6c4cb82470132 0x1644081810505ce 0x116422a85e1056e 0x19ac33c86c1093e)) (q (w 0x245454982db123a 0x13c4184865314c2 0x2334446883111ce 0x21343e1805d10ca) (w 0x266616870a802f 0x33f43cf88af0302 0x24e44b18a61150a 0x111c221889e8207)))) (q (q (q (w 0x12cc48a8ed3073a 0x60404c88af19fa 0x25f43e1805d10ca 0xb45bd40998eea) (w 0x2144c185e90db6 0x117427784991b5e 0x1e7a016c94304ca 0x199c081802d0132)) (q (w 0x1ddc69e867312c6 0x233444686531272 0x20143e1805d10ca 0x5c016c62303d2) (w 0x245200bc84d11c6 0x5540c0879f08ba 0x32401688e709e2 0x1f0c0f48805002e))) (q (q (w 0x2de200bc84d11c6 0x3cac00b402d9c6e 0x1f9408d89f4802f 0x238c79581030a3e) (w 0x242c16681308133 0x41c1a18b7906fa 0x3e543f283531276 0x58c46786530d16)) (q (w 0x1e7c02e886501a2 0x2644028f2b00d2 0x22f43e1884d002e 0x1f947d588bc8207) (w 0x1e7c79581030306 0x264402806901a2 0x174432884d002e 0xd4c59e40178f86)))))) (q (q (q (q (q (w 0x1744328f950fca 0x266329868b117a 0x110c0c08bbf17f9 0x4161a987088207) (w 0x11a408180991009 0x8a04cc7c30526 0x9642c18c490b66 0x17040e185f50be2)) (q (w 0x237c5cc874f11b2 0x33f427588af0aae 0x2644473845b08ae 0x2f4c6ed8a610e4e) (w 0x23344468775150e 0x10a43e1805d10ca 0x213404c879f1eea 0x3cac45e8511002e))) (q (q (w 0x40e06885948133 0x58e7a685110a91 0x362453f8325174d 0xa4c0828def17fa) (w 0x3cac081880502c6 0x26444f893912c6 0x174432884d117a 0xb9a00bc0170f86)) (q (w 0x35c18484b31452 0x1ddc39b8e4e8133 0xf442248bb08207 0x2454160821f093e) (w 0x2f4c564890f123a 0x5e444688311eee 0x1f0c278887b0626 0x7a60688e7e82c7)))) (q (q (q (w 0x198c0e182b505c5 0x97453986dd11b2 0x111c224825904b6 0x239c27584ef12ce) (w 0x1dd46ed8ced1eee 0x2234418816314c2 0xc0c7c788e3119a 0x21ec3e18179109a)) (q (w 0xd1c30c41fb802e 0x3e642e08ad70ece 0x3ddc275825904ba 0x20c45e98a6119da) (w 0xc0c7c788e3119a 0x5c43d8179109a 0x22f428881fb113e 0x5e456841fb8f86))) (q (q (w 0x80e45e801710f6 0x310c10d823318f5 0xc2c4ba86c91b5e 0x3a143bb8d3d05f6) (w 0x223441882631f1e 0x21ec0bc884d119a 0x239c27784eb002e 0x774427449f89e2)) (q (w 0x15c04744b39d4a 0xdb453582590fca 0x31dc79f801710f6 0xbc25982fb0636) (w 0x127c47184691476 0x22bc4738ad5178e 0x80c26c8cfd09e2 0x5c43d87c302f2))))) (q (q (q (q (w 0x3bea02bc1fb10ca 0x9740bc8e2b15ae 0x20c417d836d164a 0x5e442688cd111a) (w 0x1b2449c896310f6 0x912101c0171a7a 0x8ce426821b0466 0x2454286844d0db9)) (q (w 0x258c7838efb14c2 0x8cc47d42459272 0x25d443d884d04b6 0x2c92119c0170eee) (w 0x20c4331830b15ae 0x23341228d3d0d92 0x3c1c1018233111a 0x239c45e893912c6))) (q (q (w 0x15c44f85db02c6 0x1f0c0bc81fb10ca 0x2b220b1c01710f6 0x127a101c25d061e) (w 0x58c4718ed319fa 0x219402b889f0406 0x1f0c0bc884d03f6 0x21a02bc01710f6)) (q (w 0x24540808efb0822 0x21e49c86711bb6 0x3bec36d851b14c1 0x68c043845708b6) (w 0x219447382330cc6 0x33b417d83130616 0x2334446883113b6 0x21ec3cf826102f2)))) (q (q (q (w 0x15c3e1884d002e 0x5e44ed879e810f 0x1f0c02b8087061e 0x5e00b887b109a) (w 0x43c49d809f0a11 0x4b202bc9390e22 0x2a245d28f770cfe 0x2ea2043c51f1272)) (q (w 0x2fac3cf412d89e2 0x227c7698c6f11c6 0x12ac4fc4163802e 0x9c4578cfd02c6) (w 0x58e3e18f2b01de 0x24546178447127d 0x22bc67e80c91e56 0x7ee0b186e901d2))) (q (q (w 0x1e7c2898f4b02a5 0x227c5308c6f117a 0x3a44578cfd03f6 0x1f0c0b186e90242) (w 0x15e42d641639e56 0x119457c8c7716aa 0x5c2208443041e 0x31d464c861e83f7)) (q (w 0x7ec471845d0f3e 0x34f46ed8763088e 0x26d43a288bd0a22 0x58c00b821304a6) (w 0x96441941fb9e56 0x238c22780171386 0x83e0fd889f02c6 0x3d34119cef91bb5)))))))) (q (q (q (q (q (q (q (w 0x3cac46f820f17c2 0x7ec00b81630426 0x7ee7958f7082c7 0x2a3c47184471781) (w 0x3fc2fe89a91852 0x34f439f82590aae 0x2c00b821304a6 0xd0a07fc163000a)) (q (w 0x174178887b180e 0x95c69e86c901fe 0x84c795825304b2 0x58c40281fb002e) (w 0x19241b540ff8192 0x31d4636844f0bce 0x2f844e188e304b2 0x1e7c36487150e7e))) (q (q (w 0x3fc44f8ac71a7a 0x58c40280c91e56 0x21ea07fc0170426 0xd0c1a28a7f06d6) (w 0x9640f780271832 0x1b24083825304ae 0x32400b8d3d1276 0x236141808c804f)) (q (w 0x12120f7c24d190d 0x1724533849319fa 0x2334220810307ce 0x24441e7844711be) (w 0x7ee79588bd15a2 0x3c1c4118475108d 0xf3c0fd889f00ee 0x22f44888ad10a22)))) (q (q (q (w 0x1c5446f88cd1062 0x24ec4e680331a7a 0x25401382011e56 0x201406480ff0dd2) (w 0x238a0fdcf2b02c6 0x227c7a68c6d050a 0x5c6ed844713f2 0x83e69e87151e56)) (q (w 0x6dc22683a118f1 0x19543918319132e 0x2f6428684ff113e 0x22f44ef810f0a1e) (w 0x237c466888d1062 0x83c01989390de2 0xa4662893b139a 0x32400b81fb0026))) (q (q (w 0x201407f80270402 0x20da013cf2b02c6 0x227c15a82a500e2 0x3647328d3905c6) (w 0x20c449d814901be 0x194c360868b111a 0x395408888bc81ff 0x113c5d24163911a)) (q (w 0x7ee30d84b4836f 0x83e23e80db1f25 0x2562152c4bd086d 0x5c43d8c750506) (w 0x3b4c22782a48743 0x10460ba85a2854b 0x1216222804713bd 0x2b5c7c582bd1eed))))) (q (q (q (q (w 0x166471042bd921a 0x8ce7958232893f 0x4622d1cad706f1 0x135461082f70056) (w 0xbd47a7886485ef 0x9fc63b863b0592 0x2b2417d801704f2 0x16b626c8f2b004e)) (q (w 0x36bc3a785c311bd 0x1d8c466888d11c6 0x14ec1e78f2b1a7a 0x12c431d46198466) (w 0x2b2417d84470b5a 0x8cc29d84d91e56 0x2192258c6230c32 0x138457088af05ee))) (q (q (w 0x5c26c84b111ce 0x3cac0138ac905f6 0x3cc217bcf2b1e8a 0xf9c223839d0856) (w 0x8042de88de8963 0x1cdc25882530b5b 0x5c2fa85c10eee 0x8cc22382f704b2)) (q (w 0x18643a185748c33 0x29cc2fb88d90b06 0x8cc22387750e4e 0x186600b82f704b2) (w 0x298230fc1d51709 0x68c6ff86db09d2 0x9ac133845b08ae 0x99e69e86c9061a)))) (q (q (q (w 0x199e0e981d50231 0x15d40b180ff11b1 0x9c440281eb01be 0x1f9410f80c911ea) (w 0x2554535836905ce 0x6e43338865060a 0x1c9c4b3823b04aa 0x5c2ed82590eea)) (q (w 0x1e7c69e86c9061a 0xbdc30c88e704ce 0x22344668f2b0466 0xd463940ff9062) (w 0x19140b185bd0292 0x255417380df01b2 0x7ac0f088050c5a 0x87c013827111ea))) (q (q (w 0x237c53583690fca 0x23344468831060a 0x259c47f80170476 0x19a43bb87370eea) (w 0x1b24795830d1272 0x952013c79f1a7a 0x12c401388650cce 0x1864473826701fe)) (q (w 0x233444688310bb6 0x9641198f2b002e 0xf9c2d6402785ee 0x177c44f844104a6) (w 0x96401388e3089e 0x1ddc39b801705ee 0x2932013c233088e 0x8ac0618ee91722)))))) (q (q (q (q (q (w 0x3fe25785f504a6 0x23a0b1c017119e 0x6ac0f98f0900c2 0x227c22082550a8a) (w 0x1e7c0b188e3089e 0xe842238017119e 0x186013887b0466 0x18422e80ff11c5)) (q (w 0xe842238017119e 0x186013887b0466 0x3cac0c18d8917a5 0x184473802710f6) (w 0x2cc411a8c7681ff 0x17d47a680ff149a 0x21ec44f844f11c6 0x8cc22380270742))) (q (q (w 0x113c47185f71a16 0xe842238017113e 0x1f0a07fc233004e 0x23641dd88af0132) (w 0x15642fb88e31376 0x95422181b9073a 0x1c9c4be8967002e 0x21941d084470eea)) (q (w 0x239c013887b00ba 0x5e07f823300c2 0x9e2fb8ca104a9 0x18602e829912a5) (w 0x1ebc273893110dd 0x359c18d886d10fa 0xbec02e8213190a 0x75419e8db11566)))) (q (q (q (w 0x155c7ae839d002e 0x20e435d805d1072 0xfbc533409980ba 0x58e4db886f01ff) (w 0x31e20d5c60d1f15 0x154471e41e19f2e 0x1ac4618ef483e7 0x1434287899680d7)) (q (w 0x2c0c64d87a88467 0xd7c4af82719932 0xbde0ac86b519b2 0xe8628784490a85) (w 0xbdc3da847b002d 0x12be5488cd885ef 0x9c40aa8a6d0f69 0x24e453187050a7a))) (q (q (w 0x12bc083815919b2 0x1ad41af895f05ee 0x371a257c7b705ef 0x2f4431244b19e12) (w 0x18b42a0853d09d2 0x1d5438a860d14be 0x1ea2287cd3d0ec6 0x33946168b03132a)) (q (w 0x1bcc21b454182b2 0x1f0406b88628ab3 0x1edc27388be8b5b 0x130c262847b0bbf) (w 0x149405d85468987 0x1742ab8d088177 0x186602e89e68a4b 0xdea312c39d187d))))) (q (q (q (q (w 0x2ddc1cd46738586 0xe0c6a946799db2 0x2bdc76a438382b2 0x834695467f86fe) (w 0x1c7c0228444841b 0x1c7a35acba30776 0x1ba65c382570426 0xe74379c91b11c1)) (q (w 0x2d605a84d70e13 0x1c7c02287090889 0x5c37481b9016a 0x344c1e386b511b6) (w 0x2c0038be713be 0x1f9a05ac56d015a 0x3e34433415b82b6 0x2e8c4c588b10dd3))) (q (q (w 0x201c0ad80b511b6 0x2b40598121023a 0x56c37440ad820e 0x201c08f86891162) (w 0xdcc51a871f0d6a 0x1bcc00b40b3820e 0x95c22281b9073a 0x94a05ac8db008a)) (q (w 0xd14507887d1e8e 0x16fc1f384448d6b 0x15441ce81e31b1a 0x1c7c01888e11236) (w 0xae439487371b5a 0x2b2447d877705f6 0x9640dc81d311b6 0x234412982570d76)))) (q (q (q (w 0x5c02e887d0476 0x3af412b46e98d6a 0xd0c14e86e910ce 0x3d8412b46b58d6a) (w 0xac00289de8de7 0x2b437480b317ce 0x2f9a35ac2570d6a 0x1ba62b680071b5a)) (q (w 0x344c6b082a9078d 0x1ba41148be713be 0x2c00387450ada 0x56c07186b4878f) (w 0x35841dd83551162 0x219c3a2822913be 0x236c00583331b62 0x3b0435a415b878e))) (q (q (w 0x22c46c080e310fa 0x2dc1558a791ac2 0x36b41a188671832 0x1d141e388db02b6) (w 0x4ec056800b000e 0xab4155832a82b7 0xb2c1148d60878f 0x1d140ad83c70686)) (q (w 0x32435a415b815a 0x201c0a9815702b2 0x2b6056874502b6 0x2d20adc6f30e3d) (w 0x2ce056815b0166 0x2d600283d50bf9 0x15ec22185ef19e5 0x38c4ce8806878f))))))) (q (q (q (w 0x21f40bd86b50192 0x239404482830f42 0x111c21d88330092 0x22c40ea886704b2) (w 0x155c12983c70776 0x95c05980b50e8a 0x12647080ad02b6 0x12422083e714cd)) (q (w 0xf1c1dd88b108f6 0x56c12980b3016a 0x2b445f80170aae 0x190c5c040498e8a) (w 0x1ddc39b85b91046 0x2e6c0f0408987de 0x31cc34d83a90da6 0x1c9c1f783190412))) (q (w 0xe453d40ad8eea 0x2242408479015a 0x1cdc2dc85c90b96 0x24e43bb83190e22) (w 0x23842a888bf07de 0x234444788db002e 0x2ce02488a10476 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,117661637206151),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,131953677688944),(11,114),(17,59485062437019639940397353020015870024),(18,7674741847757318922380),(19,8892267506062165672111),(22,9187505475537887125664),(30,14362787926),(36,1117006518786801784),(37,136901480046743),(38,7121235941104731431051),(39,936862535705043083),(40,96722920871102612439957536),(42,1121521663823208620),(43,409868250168680467),(46,1581239),(48,968374535870005312),(51,2170445636063934524385666412019729),(53,6775032974612055878588697816588305),(67,2028404388097611111312656634716186),(68,4243233075995502854223),(70,132504104591451),(72,7674696811761380884625),(73,1080981572138246225),(75,66528171884636),(76,127005874454574),(86,9774940824157369249809953751065190910142424694794),(89,1117019163170521208),(93,12987210468605815357472),(97,130304208887976),(99,8855365002462174257199),(102,63173310847859545213141137),(106,486447589735653418),(110,164713282704414588596787910232872816140298),(117,8855405529915917942896),(124,117659959279767),(126,1540278906819895321),(127,58829979664463),(129,936862529195171882),(130,132504104444049),(133,123615100178952994481725446),(137,163418362162067680691423887366),(140,126456119214201),(146,68915413320611903885770907),(150,4464621008333490618393),(151,48382874091549),(154,66498004475292510776885281),(158,132505044304017),(162,35737349382173),(163,1288047087694594070),(164,1288047087694594062),(165,1288047087694561294),(166,1288046537603203086),(174,10551947454772330766350),(175,8855473062467837771824),(177,864749958166339648),(180,247607957531388113819781029905),(184,711654512695713825),(185,10470162465),(195,131956831871097),(198,80273610948643),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,111234457600773039487164461),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(213,544998784414605372),(219,62127708831773),(222,2089335797133173826439968242941962),(224,8296213649545309759541139105619982),(228,10847144912192706764806),(231,136901479964807),(237,8892371075109162901638),(238,1035923583082487942),(239,1035927981128999046),(240,481935193277063238),(241,1612345298024603689),(242,7302553858654636807934968194465862),(244,86441110935733452277014553),(247,8892375574860365389991),(248,1044962119559594158),(249,109412029935226482185691215),(250,1049442628838744233),(253,75263749811297729922900116),(255,481935193209561105),(257,292759817054060569),(261,1342130966025822218),(262,11611234350),(263,7018560560291902968517781446934547),(266,95669055742090),(272,136351656190009),(276,12685009069),(280,1121528813870252205),(281,14315123812294747291714),(284,1035891693687857202),(290,123314123359377918959812633),(295,85769021268059),(296,1085468127255699591),(303,13577348635934796931113),(307,2454419174532892307527483774992401),(308,132506654728361),(309,11806461178465904492561),(312,7932820615057198161944),(313,2271877482961575959455378239143952),(315,11745468561),(328,1932092624492707862),(331,846820507706404471017958989846),(332,864778550032515136),(337,1378131176279400466),(338,100949475293838794884833294),(339,13893034119),(340,968375087236817043),(343,100067639189650),(349,118211393020039),(350,8295785334684867015603541810364448),(351,594273483849859431770620157978),(354,1085473625216540847),(365,544999332492271641),(374,106394327428013047157358624),(379,50032141410328),(390,1441218405574549536),(394,1026919682631073959),(395,118479157797546218477649944),(396,58830449360938),(398,72539792432476691655942175),(399,927827294809686048),(404,136352328261814),(406,136351858475181),(407,9150449852303505703046),(408,193519885615136),(412,827016490278240978391219429393),(422,247607352920926877411749150748),(429,869290946961080477),(439,5030488226639925951156097682636832),(440,1585329197147611168),(441,127005338452103),(444,544971293066715168),(449,8892199941622528720929),(455,2434136767347830231678982132613144),(458,1117010919316668566),(460,571997215260460432665081200814),(464,1585317102519705677),(470,12027664488512367419398),(471,12027736546106405347334),(472,2069018727022511956627962493747206),(475,7018099994915562386023041481310234),(476,9150666051479267893455),(481,7896161342680993431751),(490,1117019163707261062),(491,111230326070596808081096751),(492,1121514518809747640),(493,136903694803081),(494,199018853261347),(496,126034796857422979273547858),(497,297137347494756763937762803746),(498,15637487750),(500,2028466291749516073564784185065478),(501,13960339531),(505,1751925546767704074),(507,12175256455500821782538),(508,262473514573408822846990909467),(510,136903359135890),(514,1630361895557537869),(517,1121528813870227632),(518,1630414673122517090),(520,50033148305437),(521,13893214406),(525,132505983885488),(528,72844901894741361357668368),(529,995390085313699978),(537,1504246261309063238),(538,1504246261309063182),(539,1504246261309030414),(540,1504245711217672206),(553,508965587066945553),(561,93469628833838),(562,16174932169),(566,24832032869),(568,8855378519866314465441),(570,2028466291749516060052333485178886),(571,2332724718724998253256490438705158),(577,12470404365078758055954),(578,13893157035),(590,9150454355355659141277),(591,1121528813869990059),(596,9187559539076595622088),(597,14026473504),(598,86866787565598),(599,4362346520),(600,75262753524965619476340760),(601,616566985314573361098494640262),(607,1540279456911474758),(608,1540279456911474710),(609,12618689902352678830102),(610,1540278906820018198),(613,126458401448087),(633,9187564032779745624237),(636,64681995983901793487945753),(637,1040455770481967273),(640,111829881506892948152139803),(641,1558296054712647754),(642,12765664863547799822362),(643,1558296054712582170),(644,1558295504352788506),(647,299616250293637376137941499937),(656,1810633),(657,1810588),(658,1121528813870129326),(659,7785373756),(660,284754017687187878264692801561),(661,1585333595462557769),(662,4464526432741584273439),(663,34760011924705551143452694),(664,57491443542417847953778846112267059206),(665,12765628834200420605963),(666,34760565381070958293868591),(667,8296213655892576140887563882840074),(668,355801964828901393),(672,118207969239064),(673,193520221225040),(674,9187505475537081852072),(675,193520221224992),(676,193520221159456),(677,193519952724000),(678,8486470661086043586694),(679,8522904727641685352508),(681,1116978477213294620),(682,224308023345251),(683,227),(684,1945599024791339022),(703,1121523314097250473),(710,13208413748962376736809),(713,13282160193960348811304),(714,355810211233259542),(715,13282196226605859799080),(721,1012671525831125986356962279456),(723,1035914783498846238),(724,931005871429635979609993838622),(725,1080992019110232232),(726,1080963973643952151),(727,9150666051479267508390),(728,846820507706706249576388157522),(744,13429734148749316948012),(746,16443400338),(747,16108069036),(748,15906611372),(750,864770300876505137),(751,136345482371159),(757,113809588043911),(764,4243215057748501389391),(766,126456052441227),(779,299616854756740847033538379810),(780,1116998823077904544),(782,16645005524),(783,1040432130981806227),(784,16443408564),(786,114363101438023),(787,97867944640573),(794,131957033476281),(795,9187523502581048852648),(809,432),(810,14351864145614343323654),(811,1035945575932575878),(812,14499438098204019736582),(813,14647012050793696149510),(814,14315123789751604543522),(815,14942159955973048975366),(816,15089733908562725388294),(817,15089887040847405711394),(818,4464630030376420966425),(819,100617059360889),(820,3514655),(821,3547439),(822,12685017263),(824,3514641),(825,869298094323687600),(826,1035933475196633138),(827,1080925487582421023),(828,75264524628593670117400757),(829,95662813470735),(830,3318043),(831,1085473624880963744),(832,10738720915),(835,1666398390298886194),(836,7896138809287613046923),(837,3547423),(838,14499591230488700059682),(839,50582836731921),(840,3187015),(841,3186983),(842,9187577545776375972001),(843,3186987),(844,3219787),(846,1819512526527094794),(847,3350827),(848,8377647825138995449960361045000223),(849,16624574905800796888285198),(850,463901001343385614),(852,13872496542763753201751),(853,75264524628593670587252920),(854,8855085735304879267855),(855,3186995),(856,1121528813870055597),(859,3383607),(861,127005875364010),(862,118207567044679),(864,3547447),(865,206716307021912),(866,604178819176509683061008597138),(867,80273610948709),(871,3394597262067920928800),(872,3547457),(873,14647165200672710262850),(874,2028448957264014187361744988487686),(875,3318087),(876,3318099),(877,14942313105852063088706),(878,15052993570294320398402),(879,711649014735487006),(881,1035908187906162790),(883,9187564044322335940742),(885,262466865186225991416331452422),(886,3383631),(887,3481935),(888,3514703),(891,3187027),(893,1080944184179867760),(895,3383639),(897,104579684166843116713918490),(898,3514711),(902,869290946021433483),(903,534855082268526168386226962446),(904,3514715),(905,702641815480746012),(907,75264524642036289949368352),(908,1117024656500129848),(909,30790016876566),(910,3023201),(911,1116972981198831736),(914,132502963716201),(915,3449191),(916,3481959),(921,9187577558973267247304),(922,3416427),(923,3481963),(924,277331515939561726010775109666),(926,80273610948714),(928,106114483216529),(930,11745444009),(931,1080990362527006776),(932,3088755),(933,3416435),(934,3449203),(936,911196412064140109638250856502),(937,10551929453568162258970),(939,4464634542775094181944),(940,12618090910408166268998),(941,122408203798455938494070850),(942,1711453627891933244),(943,27506272499040244306853919),(944,3948067152569081397327),(946,14563377184),(947,7785513052),(948,9150548929847785488473),(949,1121502421832769696),(951,62128581705807),(952,1035927975893524519),(954,420),(955,424),(956,132506990280785),(957,9150670554527931392200),(962,9150670554527931400392),(963,10551785325185745502233),(968,1049439330035351702),(980,80273610948632),(981,1121515068766748853),(997,1026919683100868776),(998,9150670554525783654568),(1005,7932816107058651807777),(1006,810742502202245148),(1013,347),(1014,1666395090622799925),(1028,14564376781),(1029,1080992019110232231),(1031,819735405792378934),(1033,1035933475129811008),(1035,927821796849270862),(1036,8855220860884946976800),(1037,17594266632206),(1039,80273610948698),(1041,481935743771099215),(1043,105561237168192),(1045,2454431560583041301546289728946210),(1047,5050926654774266365506549070626955),(1049,62129588273200),(1054,846849518089030855946956030024),(1055,72544146400066923960524944),(1056,111834124528259073936080926),(1057,1657386792460812367),(1058,8486475169637231820883),(1060,4464634533977927385120),(1061,103369872903525593663594566),(1063,136901547188390),(1067,6107562016),(1070,819754099772031030),(1106,8855148803294063091727),(1107,1085497264380280864),(1121,100953275899579284265820174),(1140,1080969473349263407),(1141,87421577379868),(1142,12886081569),(1143,125359158403281),(1144,475403735097492709566803607574),(1145,1612416773058781282),(1146,87421711728785),(1147,136354877718617),(1148,1040455771018895529),(1149,35738154827808),(1150,136355548889177),(1151,3449209),(1152,1080969475833340048),(1153,247614002861602096447494873094),(1154,1585333595462623264),(1155,1657386792527921231),(1156,119310837670039),(1161,1116958686003912803),(1162,5906235424),(1163,1080990364070625361),(1164,1080950781651853342),(1165,517972787932479526),(1166,66527433523256),(1167,118211392749703),(1168,66498004475292510776819745),(1169,16644751449),(1170,74962256293719262832951494),(1171,1040456872678252694),(1172,1026940026280861894),(1173,62129588469840),(1174,8855220860884947009568),(1175,1026937277300465809),(1177,11142297321521979711530),(1178,11806425149669892284448),(1179,131951865233501),(1180,428),(1181,17594266632214),(1182,14508844000472858901004305),(1183,13960339527),(1184,108205613165563492789141574),(1186,1121528813870399654),(1187,1693419988063158328),(1188,4464621016580431929376),(1189,9150666051479267565703),(1190,9150666051479267647654),(1191,124523824041323385426673696),(1192,7113809949),(1193,118209782210714),(1194,11437526296992653131814),(1195,36574286205931623916429337),(1197,29922832695026112912244742),(1198,1288059732078305294),(1200,963850593868234838),(1201,3514721),(1202,8855473062466562695215),(1203,3449143),(1204,132505043869767),(1205,1589821252104241226),(1206,86322065752154),(1207,864771402066083904),(1208,2028448957264014187371642338213922),(1209,1040449725382910154),(1210,3481903),(1211,15503769766),(1212,75264524642111064458494120),(1213,14362058838),(1214,3449175),(1215,990898031565185172),(1217,463901001410535438),(1218,8412584591307429970059),(1219,79172421263441),(1221,1040432131183337622),(1222,1117010367546597430),(1223,117659959279639),(1224,3416445),(1225,277330306866150144393750085666),(1226,10738720907),(1227,14315123807345938333762),(1228,1504245711217238030),(1229,87421577379930),(1230,10671538315),(1231,136903694032953),(1232,1085473625686343855),(1233,4169360520860974448654),(1234,3416411),(1235,27808651550416138681237526),(1236,8892371099301170503857),(1237,108203104070562660382826534),(1238,1035946124077547667),(1239,86867257745438),(1240,1116998271308333089),(1241,35737349390365),(1242,11745411211),(1243,105558955417664),(1244,85769021038653),(1246,1117024664419754118),(1247,711631969956159518),(1248,824246153520504977),(1249,11812593803),(1250,50033617788953),(1251,1040450275608486038),(1252,972895731307700371),(1253,1117024663345430617),(1254,17594266599438),(1255,69823878815974173573562542),(1256,101167351980179),(1257,132505715417264),(1258,1080983221473689744),(1259,132506654875817),(1260,127007553347719),(1261,292764765259038737),(1262,113813078196362),(1263,13893157002),(1264,544997684231733304),(1265,15906472108),(1266,14362001441),(1268,96217871818785),(1269,2170465435547780508135207559380998),(1270,1116979576859156510),(1271,8412566574709897232541),(1272,1116998267818156087),(1273,116010692018355),(1274,106113543676058),(1275,2028471242300489109506482273075206),(1276,114363102060679),(1277,1666398390298755122),(1278,136352328237113),(1279,127008023109798),(1280,711635265403674654),(1281,114363102503051),(1282,66528171753532),(1283,13208332681418425950255),(1284,208914994790429),(1285,11806461178466844147744),(1286,9150449851754554531870),(1288,111230030490286139036721200),(1289,927847082193584154),(1290,7084369466306188484638),(1291,8523364152535823220838),(1292,132498466873425),(1293,118203473354823),(1294,824246153117778006),(1295,824252750724522122),(1296,4888632711090444258377875238084747),(1297,1116958681976791063),(1298,1035914782559445025),(1299,1711429987989159996),(1301,91819892490375),(1302,8892267487367984668808),(1303,1657386792460615728),(1304,8486326530506415587462),(1305,127008023109834),(1306,1116980129165262968),(1307,118211594215559),(1308,1026942225639629000),(1309,1121528812863619241),(1310,163424407602926079720237907974),(1311,13691871387),(1312,106113543676043),(1313,117658213810208),(1314,9187559539076260069576),(1315,13872496542212252172313),(1316,44131105699797614385815567),(1317,12766074727397505351706),(1318,106115020226720),(1319,136904768684244),(1320,963886330949066886),(1321,132506722107599),(1322,1657386792527913033),(1323,136905573990569),(1324,6715263390866586460175),(1325,118209849516179),(1326,8523359645636050116774),(1327,66528171720760),(1328,6174736416),(1329,50583642456090),(1330,86441553801710807428620317),(1331,6107578442),(1332,2028466290842674116885172300431366),(1333,1441187618644819997),(1335,1085497268139204777),(1336,1630365194696540234),(1338,4464634533977860276256),(1339,9150666030035837517881),(1340,1040449725517127830),(1341,190221619118106),(1342,69823804974949733793915039),(1344,1085494518957400233),(1345,1585333594590093344),(1346,1585329197415661585),(1347,416),(1348,5905842205),(1349,8523368657784717525126),(1350,10551929453568162258958),(1351,1044962122311327951),(1352,10671570977),(1353,30790016974870),(1354,118761685926023),(1355,1657386792460492817),(1356,106113543618705),(1357,1585329197147217937),(1358,30239925518358),(1359,136904768421977),(1360,8486475169637500305608),(1361,2271889873847502041422045460684834),(1362,118211593576519),(1363,69823804938903893203738775),(1364,8486331036855090659496),(1365,23879015370781403396653070),(1366,13208413754460270772294),(1367,8486466157489234174016),(1368,1121523315976634537),(1370,103366957998188231465033759),(1371,8560329705974331457736),(1372,1040455772629491847),(1373,1121530463808970968),(1374,109412029908202684592807978),(1375,12323505955181630636046),(1376,616564264862611905651410272407),(1377,1040450275608510671),(1378,1121528814205984976),(1380,35737886392352),(1381,100059182276637),(1382,96718234826095207838384153),(1383,1085494515534741673),(1384,6107627552),(1385,13651707639209487368242),(1386,136903627759817),(1387,15089887047995372142626),(1388,109412145684615),(1389,16617114724944771795730637837180223498),(1390,106114483200145),(1391,74960522106096258303525032),(1392,544971292731113504),(1393,13208765039629923311714),(1394,269903271019470618472619507722),(1395,106115221553325),(1396,9187559539074112233639),(1397,74960116142554318387806238),(1399,8855301933380122583070),(1400,7932924197847889428614),(1401,8486466158589753491590),(1402,8486466158589753491595),(1404,132506722107595),(1405,16617195862012337906097615151594356742),(1406,2028466291749552967052931537059858),(1407,63140682836628136580608174587552268354),(1408,104579684274942151886290970),(1409,118208238706823),(1410,100616052662407),(1411,10738720791),(1412,74959267587867864047075448),(1413,111612242813067),(1414,1666430276203339874),(1415,132504104575136),(1416,819742003734659211),(1417,2068998919981883390543564107759622),(1418,75264524642109967228846280),(1419,136350046027809),(1420,136903694680181),(1421,75264635363109005356892328),(1422,104579979530957366427017294),(1423,827042477460455760500823244872),(1424,931039717331005828323848421448),(1425,87421711761553),(1427,1711431637659377756),(1428,118761685942470),(1429,886434588447054839993682411584),(1430,1012658830855501810954313785354),(1431,9187564043225576104141),(1432,1085473625686147217),(1433,1121523315976626377),(1434,1085492868750647503),(1435,1504253408134668358),(1436,8296332496021207130562548075782162),(1437,168229104672791),(1439,8412584596255232295073),(1440,188030850195478),(1441,63779258589276),(1442,117659959222411),(1443,927808049665204302),(1444,13318999609771288756258),(1445,14020070494803673833564),(1446,297137347494716231541116469282),(1447,15052993573043837698114),(1448,103916064104594),(1449,10551749296938616569873),(1451,75264118800224598531629260),(1452,1085495067505197165),(1453,963870386486984843),(1454,968380033428332691),(1455,136345616597024),(1456,202317723664461),(1457,127008023118031),(1458,118761684885527),(1459,3246987262537337356302),(1460,8560329705972183711912),(1462,12618090908207934595091),(1463,127005875372207),(1464,1121521666105204940),(1465,1121523315976560841),(1466,8560329705974532849870),(1467,136905372664009),(1468,8412584595705812050080),(1470,1841997539315113994),(1471,30225064158939170161885194),(1472,63779392733266),(1473,1035883993079472151),(1476,1612416766616059942),(1477,108208048433055081739894822),(1478,8855364983772758269967),(1479,12886196257),(1481,111611168940171),(1482,932353985255563403),(1483,4169450606598625550368),(1484,9187564043226314367183),(1486,199017712181283),(1487,14564352146),(1488,74962256293718157952106630),(1489,1040449725315375251),(1490,5368971293),(1492,4464621020978478514208),(1493,13825187918),(1494,12618090910408166268950),(1495,1504264403250921486),(1497,1121528813870399686),(1498,1121523865061171369),(1499,12618036865563303231567),(1500,106114751733806),(1501,136904768463029),(1502,136354006196424),(1505,824246153520488583),(1506,972895730300936330),(1507,972895730905047175),(1508,262473513392650549699564290058),(1509,941366134862651530),(1514,14020966698481915174944),(1515,117269494144196338226946082),(1516,122407096840658888262115334),(1517,122105197422654854925770786),(1518,990891434562527379),(1519,1666398390298886226),(1520,132502896590993),(1521,24294293571),(1522,132502896615594),(1523,1035927981598785670),(1524,109413152407687),(1525,132502896558225),(1526,106115489988641),(1527,1044962122311000233),(1528,132502963200081),(1529,819742553758810166),(1530,34155401386895302713409567),(1532,7121294492848293650486),(1533,1049465169229701254),(1534,869295894964723857),(1535,1040428282691272873),(1536,869298644146520118),(1537,100617327558790),(1538,11812593837),(1540,86871888756769),(1541,131955757547609),(1542,1121523865061097589),(1543,134702389682322),(1544,8597218681173656813736),(1545,1950085030084952078),(1546,118210788769938),(1547,75264524642109967430238414),(1548,98416425255046),(1549,13892198475),(1550,968361341193633882),(1551,71946493676246668789299004826024402958),(1553,96217066455174),(1554,8523413684433464967302),(1555,279794095952418218034696757270),(1559,48384350666774),(1560,968361341193633816),(1562,5387070839943407804471),(1563,75264635363109004216041653),(1564,69823804979453883109982342),(1565,1080985420496978064),(1568,14832722058),(1569,1961684097291905821438220548838494954839880609867885723680),(1570,13577884615418080722992),(1571,63779392602162),(1572,26391433527334),(1573,113813010128967),(1574,2957639),(1575,125908511481958),(1576,87971601817739),(1577,11745411227),(1578,132504104665261),(1579,13651113095330943262770),(1580,711647911263723535),(1581,927828394320977935),(1582,12322888959833724805134),(1583,96768768688167),(1584,9187559539074112323751),(1585,105559022370848),(1586,12617969311018801094687),(1587,105562780213279),(1588,105563720646689),(1589,193519952330781),(1590,1585329197416046624),(1591,48383813427217),(1592,7600923336362504347663),(1593,19948973322278186973741062),(1596,12322906976431257542726),(1597,11142342363015744405542),(1599,6936795525814429106322),(1600,810742502202261534),(1601,864790096045736000),(1603,132506721845420),(1605,8523413693231168536710),(1607,127008760971335),(1608,131955220422673),(1609,136349911556124),(1610,16643735641),(1611,8486322015906839584791),(1612,87421711687819),(1613,968361891486474387),(1614,968365739173101703),(1615,968374537145409671),(1618,118208171556999),(1619,1278045),(1620,136353267228750),(1621,79172958330896),(1622,846778446919319706),(1623,123323420558928413895180320),(1624,6936795525814429106327),(1625,1035927977571672118),(1627,136902151151776),(1628,846776247157735571),(1629,127008962691278),(1630,463919145969901590),(1631,131951999426590),(1632,127005405601927),(1633,15571148966),(1635,9187577558973266985127),(1636,409871001766641678),(1637,86869539495966),(1638,136905372786857),(1639,70428415458710187276583046),(1640,13577348635934797389872),(1642,12064621012759039246370),(1643,711604479078096926),(1645,72846488427326089379168412),(1646,86866720808990),(1647,12765628834750780792858),(1648,8486475167988299972808),(1649,10603962398),(1650,10604478497),(1651,1121523315976298665),(1652,1080977173152145472),(1653,7870515857364460345852436593000480),(1654,35737819283481),(1655,105563586011200),(1656,118761685573767),(1658,117661569327182),(1659,15053016097089691263042),(1660,927847086958428193),(1661,7114268759),(1663,14362165337),(1664,963857189796782110),(1665,7121294485151041167390),(1666,8892199937224012447774),(1667,9187347845151808798750),(1668,9187564043226314096814),(1669,15637799081),(1670,7932888169051206008966),(1671,118209782210694),(1672,1582191371073917348503010435743750),(1673,13893181578),(1674,136905372336297),(1675,1040427732398497942),(1676,1116979573369020446),(1677,16711983318),(1678,86871082803233),(1679,8892199938323725557814),(1680,1080977172481056822),(1681,7121262966551994310710),(1682,7600878300365559554063),(1683,10671595553),(1684,136904701567177),(1685,1425454),(1686,3506207),(1687,13208386729564038815782),(1688,968374535332282392),(1689,117658213883932),(1690,96723216019022085041291296),(1691,1080951332146298992),(1693,16175112368),(1694,413),(1695,203417369329699),(1697,1035945575932051590),(1698,8486466158037782855851),(1699,864776894657339417),(1700,43435675926542),(1701,1121530463808970936),(1702,6789226074074862731402),(1703,47152350125983441451794458),(1704,824254949747777674),(1705,10604380193),(1706,1121523862846480534),(1707,58337459954917691727519774),(1708,111829881547431942942285874),(1709,1117019159009247337),(1710,1026919682832433320),(1711,1026926829993599151),(1712,1116991675178483832),(1713,74960522092585459152912544),(1714,100615985512595),(1715,64986515114354248252702858),(1717,13355924648408021327914),(1718,8412584596255299461288),(1719,12322906976431257542670),(1721,963879732268687506),(1722,1116991675178483829),(1724,74962256293718160435437736),(1725,1026921332368310440),(1726,6040526935),(1727,886401642377635721902182555727),(1728,106115221545133),(1729,16443400372),(1730,131949516464240),(1731,136349911810141),(1733,12322780866295170981919),(1734,30225396227355194209665034),(1735,1116992770998689846),(1738,27808651527870649867649046),(1740,1012654900665982928595003260938),(1741,824258249020907674),(1742,105559156531255),(1743,8412544060559849742471),(1744,18777373889420711876228171802628988962),(1745,103367622207080622914215958),(1746,6490985163970653630572395663581216),(1747,824258249020907659),(1748,8523224525001234464906),(1749,1035933472109625382),(1751,1855545174051389472),(1752,1040432681274720431),(1753,114363102224523),(1755,927828390831603742),(1756,1040437628540108969),(1757,105563720335393),(1758,409845160357371918),(1759,136904768422068),(1760,136904701386921),(1762,824246153117777944),(1763,98967590600728),(1764,98967590600810),(1765,1026919682631098536),(1766,927840490828922958),(1767,8486430115490425069607),(1768,75264524642109965081100456),(1769,1035891143395270746),(1770,105559156334623),(1771,702641815480746077),(1772,8486213872887242481687),(1773,6174670880),(1774,810742502202146832),(1775,1585333595462565913),(1776,1035926881885814886),(1777,1080977170736316504),(1778,9150620988537844391975),(1779,1085495066498539680),(1780,13577312604387119996975),(1781,11437373169657520111647),(1782,3367548648892260790728930442054176270729756678),(1783,869298093987979409),(1784,886440030015614491292758392911),(1785,11806208974138932191257),(1786,105563720204321),(1787,16711983320),(1788,869298093920878737),(1789,106114483224721),(1791,1824012830908153922),(1793,1837523629790265410),(1794,411078048925822023393198867443441444667426),(1795,9150666051479267565734),(1796,1121502422235349149),(1797,123617129618052973334986786),(1798,62129588265008),(1799,869298093920870545),(1800,10671595665),(1801,12885770273),(1802,1914089222441812010),(1803,1585329197348552721),(1806,1121528811319795872),(1807,529901812135089096124200550547),(1809,13651626560120932646962),(1810,1121502422235340957),(1811,117570471175457090184601610),(1812,106114617417873),(1813,193520154116128),(1814,810745250980306975),(1815,891425031574052344718489354278),(1816,1085495067438227601),(1817,1657386792460812336),(1818,131955220496465),(1820,208914994651196),(1821,16174669997),(1822,13355951674954057736271),(1823,122406174417886809864421391),(1824,79170810601488),(1825,16175112241),(1826,12987624852554332733472),(1827,1080977170870444062),(1829,1010267275345448851108805279782),(1830,487304290122605574901487157182466651111458),(1832,11807033199941621514272),(1833,100061464150048),(1835,16643981405),(1836,1121502421430042769),(1837,1116978477548445757),(1838,86447346507248549999083611),(1839,222849155601896803509655912454),(1840,75264229273503114548084790),(1841,188022327369750),(1843,114363102478407),(1844,927827290380312637),(1845,1121528813870096557),(1846,62266764043590907841478678),(1847,131955220938833),(1848,1002758937318736161087940681743),(1849,66526292607008),(1850,113255738122257),(1851,1585380324437917713),(1852,13577312603837364183087),(1853,936862532618076299),(1854,1121528812259319953),(1856,594280738806936846278479700010),(1858,508942496047685664),(1859,16617053857906804222867422093791944710),(1860,8486322008206566809616),(1861,15053083657681976754216),(1862,1040455773166362759),(1863,927827845304074318),(1864,9150404794861318774800),(1865,828762946549137542),(1866,7600923328665922953231),(1867,9664438288),(1868,995410430440046736),(1869,1080949679992610877),(1870,1080949679992332315),(1871,123617129618057371784257570),(1872,96218744242310),(1873,1072111387911702669827462397966),(1874,1121528813870317752),(1875,963870381855465495),(1876,4243233072146943696927),(1877,1121528812863496361),(1878,12027736552154121953286),(1879,50032946708506),(1880,1080925486911315991),(1881,96722920708922994317451296),(1882,247616118039010515035940519970),(1884,4464621008333423632416),(1885,8855473083357954695207),(1887,13577884589029197217822),(1888,1116979577060073505),(1889,13208332681419566997542),(1890,131955220652110),(1891,9150512907648506642489),(1892,74960116241692341310070841),(1893,66526628208720),(1894,1585403422101864480),(1895,1080962878159519856),(1896,594245071879327059109264850984),(1897,62128313196576),(1898,132506721951920),(1899,868445),(1900,1121515068766822581),(1901,58034195243617188531666970),(1902,103367400792108542871592982),(1903,19109822912281631034617071769791774734),(1904,1026919682966642856),(1905,108203104088588605979025455),(1906,103371053648268698405306390),(1907,1080963428250927248),(1908,75264044855604722401665196),(1909,131954281152545),(1910,12885172255),(1911,98967590600794),(1912,891425033308082321392344514600),(1913,10469253151),(1915,8855301933373747224606),(1917,15052993573043099418649),(1918,869298093786652817),(1919,810742502202245153),(1920,1121502422705283248),(1922,12322785372643577421855),(1923,1585317101915709472),(1924,1121502421430018193),(1925,9187523502031762817175),(1926,117658348609675),(1927,226505301557280),(1928,886401642377635721902182293551),(1929,66526561099856),(1930,34155401386880458299793430),(1931,131951865233441),(1932,14020606473185700462652),(1933,12282216481),(1934,927847637990088785),(1935,9187582049927437025461),(1936,911196411547415061556288290863),(1938,869295894763380881),(1939,114856845238982774172123196),(1943,66498041350774506225090708),(1945,1540340479873966102),(1946,136905372475561),(1948,17044175241230),(1949,381),(1950,15975272211790069809183),(1951,321),(1952,7674638263315078406280),(1953,103366039650347),(1955,97311141625888),(1956,11806425149669288181789),(1961,100615985512583),(1963,864738961506164759),(1964,9150620994039631102016),(1966,1040455772025577647),(1967,96218408804502),(1968,113810661785735),(1969,7932964730244871307328),(1970,517964540790104090),(1971,15827824379233628250182),(1972,12765664862997775466522),(1973,15827788350986566361114),(1974,864791189852258327),(1979,35738154893344),(1982,371),(1984,62129386946608),(1985,13208337187768711700553),(1986,927789357228875799),(1987,12618117929806504124441),(1988,1932092074401251350),(1990,391843406298734618),(1991,508942495779250208),(1992,10551893420373029634070),(1995,335),(1996,1085497266461343889),(1997,58337386221990089908764818),(1998,12322906976431189925902),(2000,363),(2004,359),(2006,311),(2007,1585329197348937760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546965 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f4098842317b9 0x2d60d8811d06aa 0x4c643b81ab10f1 0x206a0adcf5710d9) (w 0xd6c672420980f6 0xd6e09d81591dda 0x354a1e3c4af0f5d 0x379c643442393d2)) (q (w 0x200c18e88dc8877 0x64c0c786a2863b 0x356c46e44af8322 0x145c2e687668d47) (w 0x83e087820e8a2f 0x10d235acb2b10f1 0x292440b46e995fa 0x3a240368dce8de7))) (q (q (w 0x1ab6356889c8e13 0x1f1a385c181196d 0x5643fa8803036e 0x36bc74347238306) (w 0x34f449d84eb09de 0x1f543d980d11512 0x21fc44a8815113a 0x60c391807b00ea)) (q (w 0x1c2c6928cb702b2 0x1c2e12c805d0526 0x2264391cb890c7d 0x115c75289030e12) (w 0x13ac27784e30e4e 0x2a243ba8ba509b2 0x1e3c03287b3112a 0x3894191805d0faa)))) (q (q (q (w 0x1e62032cc5b02b2 0x10bc75287090e46 0x1dd45d284d90e4e 0x194036877f1512) (w 0x564712832300ba 0x32dc11d8ee718b6 0x332c40340658e16 0x1d0e748878a8e17)) (q (w 0x3bc0038c9d1ebd 0x1dce6778cde8e9f 0x3b5233fc2830cfd 0xa0c69d8d6d03ea) (w 0x34ec6028ee883eb 0x2345af477f8506 0x7d44d0877f194e 0x7d633f815902fe))) (q (q (w 0x1d3c0ab85fd1a19 0x376a3c7c05d0eff 0x1ed6737879f994e 0x6042ab878f0772) (w 0x54c0fa815902fe 0x1f0e42b8c1c8f1f 0x39bc0bf81590f3d 0x1f960fa81530302)) (q (w 0x285c4ea8ed91309 0x37041dd8c23189e 0x155c0c0856d1666 0x55c0a9877f01d2) (w 0x1d3c0fa878f0fca 0x3dac49c41f580ba 0x48c611477f8a32 0x7d43c7c1210e9e))))) (q (q (q (q (w 0x1f963a78c2283eb 0x1f94402c0e902ad 0x1c9431647e58f1e 0x20c61818f769037) (w 0xbb241bcaf1101d 0xbb669e88fb0e2a 0x1ebc43e89fd0cc9 0x1f4426c8a888ccb)) (q (w 0xc5416983550c76 0xa7417d83430452 0x19947d682e905ce 0x23ec439886f0a22) (w 0x54c0ac899d0192 0x254c0fa80170e8a 0x6e44e182590f1e 0x19963f2821304ae))) (q (q (w 0x264438b8a2710c5 0xdac28886cb06de 0x1994428886110b2 0x2f9c00b815302b2) (w 0x254c0fa874f0426 0x1f944e182590f1e 0x2884033885486df 0x1f3c64c89010f12)) (q (w 0x218442c834b0a22 0x7d4429880d10a2 0x270c0a98159133a 0x31fc2ab874f17ce) (w 0x1e3c4a9836f068a 0x2a743f282130016 0xdbc1a28343053a 0x267406482570372)))) (q (q (q (w 0x19e3c787e50426 0x308a0fac4470a91 0x2b221b7ca331616 0x75452e42218442) (w 0x1ddc2a88e148ccb 0x1c5e44c889b0d97 0x1cdc06a8dd30b75 0x8042e085bb8eee)) (q (w 0x1d3e2e082010e2e 0x25a3c7cce11541 0x20e645c87e58a22 0x2b440ac802d1c25) (w 0x20e4470878f09b2 0x22e419b85c10ad2 0x278c1cb83910e9e 0x33fc2fc48478456))) (q (q (w 0x1c5c45c88471156 0x1d3c46a85c10402 0x342441c88e08e9f 0x4d42ca48398aae) (w 0x343c06482cd1002 0x155c64582f905e6 0x194a09ac05d1136 0x200403d824b0cd6)) (q (w 0x1d6c31548479a1e 0x312430688ff17b6 0x2adc47085830eea 0x6e442388ab162a) (w 0x21dc06182b1026a 0x34ac41c805d1502 0xcf410983910806 0x17644f185d7066e)))))) (q (q (q (q (q (w 0x8042e080050086 0x23143a785570456 0x4d644d88291112 0x19960ea8d670cc9) (w 0x26e441cc0bd0271 0x23443b83050eae 0x330430681990eaf 0x16742f688e10186)) (q (w 0x17042be89450b06 0xcdc1a088b90aae 0x278c21285d70bb2 0x85419e866510c2) (w 0x211e3a781350456 0x23842c1860d0ead 0x65c24f8c870186 0x211c12681cd03ae))) (q (q (w 0x175c212866510c2 0xcdc19e85d913c6 0x22e409a82150682 0x4d63a7822b0b82) (w 0x1d5e4a2824d093d 0x4e20f7c1ef0af9 0x56476640c18182 0x211e09b8025804a)) (q (w 0x39b404b8e5b0ca1 0x329c69e87631242 0x187419486c4909b 0x1b1649c8963108e) (w 0xdfa423c08f1d99 0x24e44b186c5004a 0x15f42ce85ed0186 0x155c68481db184a)))) (q (q (q (w 0x10c00580050e9e 0x84c19e8337007e 0x278c20e83970bb2 0xc7a012c22b0bae) (w 0x17b40ab808f1242 0x322c55b892305de 0x155c540802f00ba 0xe54064884c83b7)) (q (w 0x187416b81db1a1e 0x35520edc05d0b82 0x2ecc18d84b31212 0x76a1caca810b32) (w 0xcdc01f8043018a 0x123420e85d9067a 0x30c1ca800b072e 0x278c1c880251502))) (q (q (w 0x14109822b0bae 0x211a062c5570e9e 0x24e44b18c4904b2 0xbc1798d2b0372) (w 0x4dc09c8159059a 0x2a040618395018a 0x175c1c8841d004a 0xcf410985d913c6)) (q (w 0x14021803f066e 0x1d3c2ab822b0402 0x55c6348846804b 0xbc16b80a7011e) (w 0xcdc660833d0652 0xe4449c89630682 0x1d5c1cb861d083a 0x33040cc833d0cca))))) (q (q (q (q (w 0x7bc2ce80c30bda 0x175c3a78557042a 0x8ac01289e3084a 0x228406a88be807f) (w 0xbec3ba88ff128e 0x8042e0803f06f6 0x17b42c18757026a 0x1d3c2ab821503de)) (q (w 0x8ac01283370bae 0x262c7534025802e 0x105c220403f8192 0x9411589e308c2) (w 0x34ba012c22b0bae 0xf8c2f240438b0a 0x11646d040c58bce 0x320c0bc82f6826b))) (q (q (w 0x21dc7718850826f 0x14ac29841db90ea 0x7be49c871112c6 0x1dd210ac16f1511) (w 0xbde5d6822b92fa 0x4440a480371ed1 0x29841e482330caa 0xbdc06d80e1122a)) (q (w 0xe5649c87110cd2 0x21447848bf91bdd 0xf8e0b381790fde 0x105e4318f490f9d) (w 0x127220ecacb0f9d 0x5dc3c48d2307c6 0x1eb40bc885102b2 0x5e43d643e3883a)))) (q (q (q (w 0x219c2788a5e884b 0xd641be82fb0646 0x10740ac842510a2 0xd6600b83e30f5a) (w 0x1d421f1c2f7002d 0x179220ec5830b32 0x21842e18d3d0e7e 0x12760f68eb4884b)) (q (w 0x260a259c47b188d 0x39cc6c3452b80d2 0x974726459d9bb6 0x176618187bc8baf) (w 0x1e922f6c4e113c1 0x2c0c4b740fd81fa 0x1e5a332cc9b1932 0x351a362c7bb02ee))) (q (q (w 0x2c823a7c3c702f2 0xf447c147518e5e 0x20f623d883c8f2f 0x216c6ff8d8f0ea1) (w 0x2b423a8c86710a6 0x21641ac884789b2 0x21966858d5c909b 0x2982250c4a10911)) (q (w 0x297a439cddb0126 0xbdc45f887b8612 0xb74623488d81ae 0x11ec17b860d14be) (w 0x227e3d687b70f8a 0xcc2457c4a30911 0x32475148bd888e 0x2aec1678978919b))))))) (q (q (q (q (q (q (w 0xb3e13f82791d4a 0x205a439cca710e5 0x266c7b4873d07de 0x1fae3f581070242) (w 0x277a467c30506d1 0x394246cca35077e 0x11ec26287070da2 0x3244ef88bf073a)) (q (w 0x130a46cc8d902ae 0x237e4ef839d0456 0x2b242978d9d0849 0x109647d8e9b194e) (w 0xf9c2128ca711e1 0xa6c591808b0882 0x21f2212c15904b2 0x324212859911b2))) (q (q (w 0x484340815702b2 0x9642c181f9073a 0x9542be85811846 0x10962ab8ab9136a) (w 0xb9c35f87050985 0x28d40ab80c913fa 0x136461746bf90ce 0x24e246cc1cd0c6e)) (q (w 0x32446c48e39f12 0x15e41ce812102ae 0x239e5a2899c91b3 0x1afc46c88f19846) (w 0x6e42ab8ab9073a 0x22c4804425884a 0x110c4e18b950bde 0x15ec2b3886513be)))) (q (q (q (w 0x3a82212c557084a 0x1aec4da8a1f0c3e 0x237a30fc1d50012 0x55c00580c90c46) (w 0x187c01e84250242 0x1afe2ab8ab8884b 0x109630f842511e2 0xdec46f8d1b1dd1)) (q (w 0x302a432c8e7007a 0x182c6178cff1686 0x16bc68d8dcb05ae 0x9ec141824d06ee) (w 0xcdc242839d10ca 0x29c60c80c9007a 0x329c09081570aae 0x1afc611868102fe))) (q (q (w 0xdde212861f11ce 0xddc12983750685 0x48434081571832 0x109447386bf1846) (w 0x114c46343758c3e 0x37346af8ddd1d9e 0xa0413d8259069e 0x75c55343778506)) (q (w 0xf447385570fd6 0x10960a9815500ba 0x155c0eb8aa71ebd 0x53c65c80fa88a7) (w 0x322c18a824d1a2e 0x155c13d805d1976 0xdd41bb842508a6 0x5640bf8a42829f))))) (q (q (q (q (w 0x3ec737812102a6 0x17412a81d71a2e 0x14a46e3427b9c1e 0x6047378ca71dde) (w 0xd4c1a78c0102b2 0x3ec090827b02a6 0x9540eb8d17039a 0x9ee1ba805d007a)) (q (w 0x5fc0c08923063d 0x9ec33f849f02b2 0x53e1ba814f04a6 0x281213dcf3f06cd) (w 0x21bc3e883678a32 0x10964fe827a86ef 0xdde212837710f9 0x48c19a83731845))) (q (q (w 0x9641bb43358242 0xdde1a283550cda 0x35846ae84f90f75 0xbb2229cc831aea) (w 0x73412a826904b2 0xd740be84531246 0xcd40a9815906ee 0x4c443e417d868a)) (q (w 0x7346858cc285db 0x9ec7218ece866b 0x35747648dc90356 0x9ee19a8c831ac2) (w 0x27f43f58a911eed 0x96412a89c303ae 0x291c3d74335884a 0x10cc01b80dc86ef)))) (q (q (q (w 0xe7c1e88c2f086e 0x1cc43ad8b210c56 0xddc1838e0b0346 0x1bbc3ba88ff0bb6) (w 0x21a443888110eee 0x103c2e581310c1a 0x21dc3068a050c9a 0xcd4435885110fa)) (q (w 0xac42b68a871322 0x37601e837504f6 0x259c31682e710cd 0x2adc2c1877511fe) (w 0xb5c305861d0726 0x65c15580a70652 0x155c68b89fd0192 0x4c647381d70372))) (q (q (w 0x1dd44be8c8f0985 0x22fa13dc557007a 0x2b841db8e6907de 0x5645098b011a6a) (w 0x55c0aa81070236 0x194c3688a87134a 0xca4064827a8653 0x4c412a8259007a)) (q (w 0xc143b48a5e8263 0x9ee42e8c831ac2 0x4c413d8d0b17dd 0xdd40be855701ba) (w 0x1d3c43940dd829e 0x160414d802911ea 0xdd412a89451916 0x21da098c55719ce)))))) (q (q (q (q (q (w 0x208a0b1c86b02c6 0xb9a0bec0d50c92 0x33ea13dc8591b3a 0x11ec17b8cf502fa) (w 0xf43ba896704f6 0x5f668b80c90372 0xa7415582e9101d 0x1fac0be82010686)) (q (w 0x75c0dc877512ce 0x5f601e8d170192 0xca658a8c1716ed 0x12641e5819312e1) (w 0x193c26286070446 0x9ec23d82f70c9a 0x25f44b3839b0806 0x2a1c4c887750e9a))) (q (q (w 0x18ec305861b0372 0x23ec7bb82fb03ce 0x54c0ac82b102c6 0xbdc13d41638fd6) (w 0x3243ba896709b2 0x5f61a2817c866b 0x58c1c9859f149d 0x2d14236833502fa)) (q (w 0x75c68b80c91682 0x1d346ae81310372 0x155c3ba8ce712fa 0x3741ba8cbb007a) (w 0x155c53e40dd829e 0x376695837501ba 0x1b2a098cf3b144d 0x5e43dd414f8b86)))) (q (q (q (w 0x82a0becc8302c7 0x4dc42b4335843a 0x15a42b385f1088e 0x22d40d981b5035e) (w 0xdd609a8dda826f 0x6cc0da81af02f9 0xaf452a8e0282fb 0x2214410855b0b86)) (q (w 0x6d40d78c8304da 0xdde09b88cb0366 0x210c13682bd19ed 0x156c7068ed318da) (w 0x6bc64188851042 0x34f439f81b3036a 0x2b5a15ec1371196 0x23ec56485e503da))) (q (q (w 0x20842ad83771c06 0x6d40d78c83110a 0x34f439f8a550366 0xdde09b88cb0b86) (w 0xd2424d84551885 0x2d0c530854917aa 0x313c52a83770262 0x156c2e182bd112e)) (q (w 0x5f425b88851042 0x19c6408d2d12c6 0x6cc0da81af1906 0x34f43b1873f0d92) (w 0x188c09b88cb118e 0x5c1bb8b4a873f 0x234c15e8897189e 0x34f44b18763073e))))) (q (q (q (q (w 0x19c4638c811a5a 0x232c0d981b5035e 0x3b2215ec17d026e 0x18f454788d3030e) (w 0x298463684d9112e 0xbec2b3856b0aca 0x6d40d78c831f1e 0x34f438a817d0366)) (q (w 0x4dc46582bd1a56 0x179422c849c830f 0x20842ad86491bd2 0x3e3c7428263110a) (w 0x6cc0da81af1906 0x34ac69e873f02fa 0x61c09b88cb057a 0x5f628888b4826f))) (q (q (w 0x61e22e826f0bcd 0x6d426c8df70ed1 0x298409b81b3035e 0x6bc641816302fa) (w 0x215a09bc1b3036a 0x34ec22382930d8a 0x4dc2b485670be2 0x38443fe4137916a)) (q (w 0x2b440b386c51dfe 0x35d46fb84d90f76 0x144409b88cb1686 0x6cc0d788b5118e) (w 0x9942954137836a 0x5f61a9837e82c7 0x2c478682a70dbd 0x18ec17789fe835f)))) (q (q (q (w 0x346409641b38e66 0x1fc440181b3100e 0x129402e8b8f1a62 0x4b60d784c90726) (w 0x1f1c289896b0a91 0x10402284470266 0x624222844307ce 0x2f1c36f84cd08e6)) (q (w 0x1745c780b10992 0x6bc3fc84a3094e 0x4b40d784cd027a 0x2732096c0b1091a) (w 0xc2c1b6413380d2 0x1d436489eb047e 0x34f410180570632 0x1e6c00b8551139a))) (q (q (w 0x1e343be87990f26 0x62609983e70f2a 0x624099c1330f15 0x31a4099418980ba) (w 0x4ce064812d00ba 0x3dda0d7c2611279 0xd141fe87a10626 0x6bc177877d0686)) (q (w 0x4cc4ff81b905e2 0x6245458047008a 0x2f1c222805d18d2 0x324058812d0992) (w 0x62631e83d48267 0x110c3a28c110baa 0x11435d825705de 0x13245e38c23008e)))))))) (q (q (q (q (q (q (q (w 0x11140998d2b0162 0x34ac7c780ea8267 0xbec2218c2308d2 0x13245e3805d12de) (w 0x25bc3d481650162 0x2f1c096805d0162 0xf52075c1330992 0x119c4ff84a50e66)) (q (w 0x2f1c221892f08d2 0x11409982ef0992 0x3ae09b844501d6 0x27fc179804b1379) (w 0x622096c4c9178e 0x6cc1dc41659016 0x13245e3812d02ca 0x11a42338557094a))) (q (q (w 0x4cc0758443125e 0x3a4c09b8445008a 0x2c42648bc701d6 0x2c400480f681d7) (w 0x13346b940eb81d6 0x21f2075c0b101d6 0x3a5c2a440f79ce6 0x4ce07580f8825b)) (q (w 0x277a0b2cce31685 0x3ac5888133099a 0x28347c740eb8162 0x2e52099c8030fe2) (w 0x2c42474189899a 0x3c3a0d7c0eb01e2 0x27e426084470dfe 0x32401e80fb1246)))) (q (q (q (w 0x6ce0d780b108e6 0x325428981391925 0xda42a58549068a 0x10469e86c90e2a) (w 0x129c25183ff008a 0x4dc2238b3508c2 0x6ce0d984cd0886 0x10416581390f3d)) (q (w 0x295c1ff8327008a 0x129c25284a30d56 0x110c2238b3508c2 0x6cc0d784c9099a) (w 0xa44ee41b3826e 0x6cc07dc0fb168a 0x3ea0d9c1af0162 0x203a07dc1af0162))) (q (q (w 0x133431d882f186a 0x27f407d80ef0992 0x3ac05881b305f6 0x299c43741b3835e) (w 0x6ce0d983e708e6 0x1b8c69581c3184d 0x2a2c6188c23101e 0x2c406486fb1ec6)) (q (w 0x132407580ef035e 0x324533827a836b 0x2b3443a426f88e6 0x9bc0e18ebb0f7a) (w 0x9bc533885884df 0x1b243ba896708e6 0x2f9c695426f9a7a 0x3bc0d7826f04f7))))) (q (q (q (q (w 0x11c40a9426f81d6 0x2a3c61c83df06de 0x2c41378b630aae 0x9be07580ef035e) (w 0xaf6517871d1c2d 0x1141fd804704dd 0x6ce0d983e7036a 0x6bc0d98b4507fd)) (q (w 0x6d41cb848a836b 0x2a120d9c0b10366 0x1e2442c87cf0a26 0x133459441b590c6) (w 0x31fa137c0fb0992 0x2d7a179ced90d2a 0x1c441798ca70a06 0x11c0a9817f1272))) (q (q (w 0xe5c25283ff008a 0x6bc058847304de 0x132407581b307ce 0x1334528404581f6) (w 0x215a07dc1af0052 0x3ec22241b3888e 0x46c77f4045808a 0x6940d3815902a6)) (q (w 0x3ac05880450352 0x6245a240b18bd6 0x2c40228159035e 0x2bac3f8404581d6) (w 0x3ae22e82bc8163 0x1b8c39e81c31235 0x1c2460940fb901e 0x394a0c4cc490ca6)))) (q (q (q (w 0x6be44f888d06b2 0x2492137c1370735 0x4dc49442bd826e 0x3e09b800e85e7) (w 0x2dc2006c1370019 0x4dc4774313826e 0xdde09b892686df 0x2cd21cdc1370f95)) (q (w 0x4dc51c439f826e 0xf7e09b8d7a876f 0x35b2212c1371b3d 0x4dc0924453826e) (w 0x119e09b8dca824b 0x3ba2238c1371ab9 0x4dc5ab448b826e 0x126609b89ee891b))) (q (q (w 0x3b8224dc13716f1 0x4dc497449d826e 0x15609b8054893f 0xc52251c1370a89) (w 0x4dc1cc4315826e 0x129609b89ce8733 0x2cfa253c13712f1 0x4dc01644c9826e)) (q (w 0x13e609b8678805b 0x10da09bc137059d 0xa0425142cf8dd2 0x182c26c891914ae) (w 0x32fc3b38ad110ae 0x108c3fc8ce3011a 0x128e4f48d1c8847 0x213a0b8c9e902e1)))))) (q (q (q (q (q (w 0x10960d8831b084a 0x29c2294c2df1591 0xe2c1c3852b9f42 0x156e7cb8d8a8a8b) (w 0x15961c4838b17bd 0x159e3ba874d002e 0xe241c5860d1701 0x374404688828ad3)) (q (w 0x223c4eb82d90aae 0x138c3d845678ace 0x2b0c02289c68ad7 0xc6410082528c0f) (w 0x223a30ec38b070e 0x2042e08ae1158a 0x10e42198be3088e 0x24e454386f10e6a))) (q (q (w 0x159c4348387070a 0x187412c82850f1a 0xb9c0ac8b068c3b 0x2b14447830515c2) (w 0x8fc12184470b82 0x10e42198be30fe6 0x1bc436087351b16 0x24e43298a870632)) (q (w 0x21a41c58387070a 0x21fc2b3861d1a56 0x187e18986068c3b 0x37cc3d8463d965e) (w 0x1b443a586030c8e 0x398c4d387070e02 0xe2c1c3838501c6 0x38ec06e46478712)))) (q (q (q (w 0x21a425b86470fe6 0x220c11d80170ace 0x15943a486308c8f 0x13642c1888f060a) (w 0x22043038a8f1732 0x18742b388690c8e 0x1ec22b2c0170aae 0x12944408b4101ae)) (q (w 0x155c2b289390e0a 0x156a2b2c61d05b2 0x156e43f8387070a 0x238a2b2c5651111) (w 0x15da2b3c389070a 0x1ec230ec1c31f52 0x28642dc46478606 0x1bbc39b85710866))) (q (q (w 0xe143ba87770e4e 0x1594443838b070e 0x5ec1b6466d9112 0x96432986d10c8e) (w 0x17c4234878d0be6 0x1dd439385710b06 0x1cdc2dc85c1070a 0x221c444838b0eee)) (q (w 0x19b443f83870aca 0x5ec141886882f7 0x16e42c185c10be6 0x1ddc39387370ae2) (w 0xe2c1c383850eea 0x5ee2b288871112 0x221c0bd861d1075 0x5ee1c583850aca))))) (q (q (q (q (w 0xe2c1c3852b1111 0x18220bdc17b1116 0x34c3d8452b9efa 0x25f42b584be81a7) (w 0x144429644bf8eea 0x214c08d89528a5b 0xe1425f456582f6 0x159444084bf8712)) (q (w 0xe241c5852a8acb 0x15ae14e852b802e 0x174434834b1eed 0xbd417d817b10a6) (w 0x12fc44080f10ad6 0x21a42b287d302ea 0x5d60bd885300ba 0x5b456482fb109d))) (q (q (w 0x15dc0dc88690fe6 0x1740ba87750e4e 0xe141c5817b10a6 0x95441d44bf910e) (w 0x223c25f82590482 0x15dc07981b90232 0x273447187271102 0xe241c583850eea)) (q (w 0x21a40ba87f302da 0x221c0bd885300ba 0x1c9c4a043898192 0xe242958775053a) (w 0x214c1c58385110e 0xdbc4b9438582f6 0x15a4447436f8c0e 0x22242a2888b1732)))) (q (q (q (w 0xe2600b8557070a 0xe2444080d30acd 0x1fcc2ad81750fe6 0x80435d40d382ea) (w 0x214c1c583870632 0x34c41d838502f6 0x73c23340d39112 0x131c1e14175884a)) (q (w 0x1c4088814882f7 0x34c0658d98839f 0x27340878b2c870b 0x9140e78385028e) (w 0x204443887af171e 0x34c329868b0fe2 0xe264098318870f 0x27045e18c9912dd))) (q (q (w 0xf3401d83b08717 0x268c5b3809b0042 0x113c03d8bf51e2a 0x284c43643b181a6) (w 0xe7423984d28787 0x264a212c5710c12 0x12fe318862f0c1e 0x134e12d825d0cc5)) (q (w 0x205c36f8c230cf5 0x1516189863e8a57 0x2d740bf8b031611 0x15962788a608ab7) (w 0x39022b3c9f70981 0x2b441988c0b08ba 0xdd22b4cd3d0e2a 0x55a1b1c0d306c6))))))) (q (q (q (q (q (q (w 0x198a08bc0e7022e 0x3ddc101825b056a 0xc0c67682451526 0x3692101c0d302f2) (w 0x3e3a1bacd3d0d92 0x307a2b5c89d1d8e 0x9240c7852910b6 0x25d4329859500f6)) (q (w 0x3e3a2f8c0d30eee 0x19522f9c35f13fa 0x1ce069807900e6 0x46c2888cdf1371) (w 0xd141a188bb020e 0x82401c8e2680f3 0x1e4401460f81a6 0x1cc12582010c1e))) (q (q (w 0xa7404e82b517ae 0x29dc17382e315c2 0x20b44318ebb11ca 0x26942b585f31192) (w 0x25d43ba8967150e 0x1ce1af83750eee 0x1e64318eb11399 0xb8c71382b50cb9)) (q (w 0x1e4120806f05ce 0x2b844b3825b04ba 0x20b4464877506ea 0xd7c53b88e510c6) (w 0x3241bb407981a6 0x39c40a3460f807a 0x2c4a30ec0d30296 0x137c019810f003a)))) (q (q (q (w 0xbdc4e6893b11c6 0x18aa318c0d308f6 0x191e2c585710796 0xdb2033c0671a55) (w 0x78421c80810106 0x1b443bb86ef07de 0x2cdc36a40818ca6 0x332428185090066)) (q (w 0x11ec27284dd14d2 0x3b0c412408381a6 0x3902336c18f032a 0x19e6521831f08a2) (w 0x14ec11983cb03c1 0x13fc4cc453b81a6 0x19ee49c86f10d1e 0x3c12340c0d315b5))) (q (q (w 0xa0443c468f9f2e 0x1afe11d8a308d57 0x164a362c7870f81 0x29dc38c46d58e62) (w 0x1c062a888dc8dd3 0x1c1e49c86f1059d 0x1c2649b8f170a8d 0x48440247199816)) (q (w 0x1747758ad08e3b 0x1d2638e8c0b1176 0x302c3a485ad07c5 0xf8e45d871d115a) (w 0x117a2d6c6771005 0x389c37a81cf00c6 0x34c28682330da6 0x19de06989ea88bf))))) (q (q (q (q (w 0xa32dc0d30cb5 0x34c32f400381a6 0x198606986608cbf 0x1b6a29bc0d30a6d) (w 0x34c4cb46d381a6 0x1b7606986dc8db7 0x196232ac0d30ca9 0x34c59c465981a6)) (q (w 0x1c760698bd88deb 0x31ca30bc0d30c2d 0x34c0de474981a6 0x1d6e069882a837b) (w 0x37fa085c0d30215 0x34c6f6476981a6 0x1ec60698e028f1b 0x389a3ddc0d31c7d))) (q (q (w 0x34c72f47cb81a6 0x1fae0698afe8fa7 0x307a089c0d30225 0x34c77d47f381a6) (w 0x1a8606986a08ffb 0xe3a0e0c0d30381 0x34c5a7438f81a6 0x20860698d109017)) (q (w 0x32ba09ac0d30269 0x34c0b4482b81a6 0x20be0698ede82d3 0x28f2122c0d30489) (w 0x34c043483b81a6 0x99e0698266810f 0x3ad2056c0d30159 0x34c119484381a6)))) (q (q (q (w 0x143e069850e8467 0x1c6a069c0d30729 0xe564318d2b1d76 0x347a3adc3490eb5) (w 0x2c05a485380ba 0xe2e02e838a816b 0xcba210c05d0841 0x176c508432f80ba)) (q (w 0x21a603a866090cb 0x21ce3038b9f14f1 0x21fe6aa831b1e15 0x1e22440c0e311c5) (w 0x2352441c863150a 0x38c4e645bd8b7a 0x3a2448d8798910b 0xa8417448878f36))) (q (q (w 0x222e064814a9113 0x1d22447c6bd086d 0xfbc6b585b9043a 0x227e7d48d2e912f) (w 0x1cba45acb371015 0x17fc14848c78da6 0x35c16d8a931272 0x17fc17242918612)) (q (w 0x2faa2ffc3050c5e 0xc4432e48cb83aa 0xc3447d8ac90692 0x21d2469cd3d0d92) (w 0x3d5c4e648d9944a 0x16b62d6887891bf 0x2d62473c4471e4d 0xd14195865103fa)))))) (q (q (q (q (q (w 0x7f61c0837f149a 0x7f2195c6550cb9 0x111c228877d0526 0x34f44b187630a86) (w 0x5643b787c11272 0x7f63db8511078e 0x200a2a1c2850d55 0x2e20b5c79d02d6)) (q (w 0x14f47b246ab8942 0x23be0a0813f175a 0x23ea478c4db14d1 0x246a043c34b010e) (w 0xe946a448f58372 0xae41e98b4c9217 0x1c541b5836d06e2 0xc4c55d43718d92))) (q (q (w 0x1ac4643490d8816 0xfd433046b18b32 0x141c00c84810dba 0x36f449d8a631d5e) (w 0x6649c8711021a 0x203442d86610489 0x16540f480cf0196 0x7a649c8669039e)) (q (w 0x112421a84071bb5 0x14c2487c9390de2 0xdc2298c14900ee 0x8962f485e7044a) (w 0x197a1b8cb6f1a55 0xea421c40cb8196 0x38d421b443980ee 0x117c2984437957e)))) (q (q (q (w 0x8ca22fc93b0292 0x10d400e83cb0caa 0x73c08784ff0866 0x1134227845e8867) (w 0x24e438886690892 0x117e3f98652886b 0x391a27fc5111409 0x1c546718ddf1662)) (q (w 0x2c5c6a981591a7a 0x338c3b7453182ce 0x59c401870b0fea 0x338c4738dde8bd3) (w 0x17a438a87630b06 0x340c1468d3d123a 0x1c2c1848531068a 0x59c6a98ce5162e))) (q (q (w 0x378a298c05d06b2 0x13c416d45e9994e 0x21ea16dc7a11956 0xd6416d855b09e2) (w 0x5c298817700ba 0x324c43d87e682ef 0xd640b7801702ee 0x70c173417780ba)) (q (w 0x28cc32987df0d82 0x1c4c3868b931a56 0x2a6418480c901d2 0x33940b987e71606) (w 0x1741ac816f02b2 0x1f6c0aa417782ee 0xb6e0ac8a411c22 0x59c3858a5f002d))))) (q (q (q (q (w 0x5dc16d8b170612 0x341a0bbc05d06b2 0x355a16dcd5315ba 0x354c67282db1e12) (w 0x1d0465b8efe85b7 0x3e6a298c1591cb2 0x326c56e84670236 0x396402e85311c4a)) (q (w 0x1f6a298c15902ee 0x5560ac815518a2 0x5dc16d853102e6 0x38220b9c15902ce) (w 0x354c2588ce502b2 0x354c56e817319ca 0xcb4792417799ca 0xd4c5f644b180ba))) (q (q (w 0x5dc2588dc7051a 0x12c66a9817319ca 0x1f9418385cf0699 0xd7c288850f140a) (w 0x1f0409387a70f72 0xd6467283530706 0x143c3e0434d80ba 0xac41a682fb020a)) (q (w 0x5dc3e280170962 0x1edc3d38d5319ca 0x9c40aa417782e6 0x5dc0b9854102b2) (w 0x5ce161839a82ab 0x188c50285190aa5 0x9c63dd81a282ef 0x1b821a6c60b0c99)))) (q (q (q (w 0x154c3f143838cb2 0x1f740b08c808963 0x143e0aa8b8e82c3 0x95412b81f70939) (w 0x12760aa874e83ef 0x18aa298c6630db9 0x2f8469545418c1a 0x156e1428d2a8aa7)) (q (w 0xf1c47681790cc9 0x5640aa850f093a 0x1276656837c82ab 0x30c40e183030e35) (w 0xc0c173450f8192 0x1966131845e8b9f 0x68c29f821f0ca1 0x185c36985e30bca))) (q (q (w 0x178a10fc61516c2 0x87c22c8ecb0c86 0x1d5418382ff0c56 0x34f448e89910e7e) (w 0x1f8210fc4e1150e 0xefc5e5453f92a2 0x54230ac00513b2 0x349c4004617814e)) (q (w 0x14fe29f87bf02ce 0x190e45c85131bb6 0x194649d8b6514c5 0x22e2332c08d1a55) (w 0x1a441d7408d811a 0x14fc56846d38db6 0x113c42b46e19172 0x22e429f889b0e1b))))))))) (q (q (q (q (q (q (q (q (w 0x77a38dc08d11ba 0x1746788bfb176a 0xa0470b879a83bf 0x34f438a81df04aa) (w 0x23446e871b0c0e 0x136467f84f111c2 0x22e43df853f0dc2 0x13d42ab8398811b)) (q (w 0x77e046805d0c0e 0x133c17d839d0e45 0xe66064804505ce 0x11cc53183f914cd) (w 0x13ac277839909a2 0x3b5c568885709b2 0x194c3ba86c10e4e 0x1efc29f88c51172))) (q (q (w 0x77c46a81c30852 0x174430808d1a56 0x77c67f86e083bf 0x235429288dc83bf) (w 0x33fc06b8cbd1da6 0x174430853f1156 0x2340ef889b0f7e 0x3c74026879a87f3)) (q (w 0x29043f0864308a2 0x17445c81e91002 0x14fc0ef889b0f7e 0x2372026c08d1a56) (w 0x298463684d91d56 0x34f438a889b0a7e 0x372476b84ef83be 0x2c643f5404d809a)))) (q (q (q (w 0x31b41e784d909d6 0x1f84289864314c2 0x1c5446283231c4a 0x7a44008d3d0ec6) (w 0x226c3df805d1172 0x234695853f03be 0x6040488efc89d7 0x23746e4879b0512)) (q (w 0x31b4277844708a2 0x34f438a85130c86 0x17445c81e91002 0x14fc0ef889b0f7e) (w 0x246275808d1a56 0x114463780ef111d 0x2d743cd873d00da 0x13404887e11c22))) (q (q (w 0x7a4378880109d6 0x226c45c83f91272 0x1efc02e853f03be 0x2122026c08d1a56) (w 0x14fc76b80170c1a 0x13c402e88610612 0x2363df804d11c2 0x246a048c10f1275)) (q (w 0xc6200dc01b003a 0xba20efc0390076 0x4bc43741e981c6 0x12f437a412f8fb2) (w 0x9e4695428981b6 0x9461288d2a84f3 0x22fa184c57f1a55 0x17e442f43f9975a))))) (q (q (q (q (w 0xdb2275c85510b2 0x252c69544ef84b2 0x201c75488a089e3 0x1e5a27ac8bf11c2) (w 0xfa61f486610aaa 0x259c4be85ff0981 0x34c7b344c191fe 0x77c0a440d39a5a)) (q (w 0xcc20485668a4b 0x298438283c9003a 0x24e4617893b139a 0xbdc40e88b3122a) (w 0x352c78f8ea48aab 0x15fe00e88208acf 0xf2441e86910465 0x298448a87050eb2))) (q (q (w 0x17e43fc43c99272 0x17fe3fb87ff0fea 0x25f414bc2f7052d 0x35e275877501ae) (w 0x34aa275c43114e1 0xec485464397ca 0x2edc23b80710292 0x25f43778b37089a)) (q (w 0x298448a80e10d16 0x32f432987750eee 0x4346ca46e1874a 0x25f426083f88ddf) (w 0x19821fcc97d1dca 0x202c06d84c181c2 0x1c6e1e486311d5e 0x24e438d87110a65)))) (q (q (q (w 0x22dc64b86308e47 0x11da3a0c7ff104a 0xe9403b88e3166e 0x228441a88d118da) (w 0x1bc469e87151396 0xcc26f84e11272 0x235a3b7c9cd1276 0x31b23cbc8991da6)) (q (w 0x113c25e8289116a 0x1dbc450883511a2 0x1bc469e87151396 0x11da144c4e11272) (w 0x116448a476f9b5e 0x20f65eb88d28fb7 0x1fe4400847b0111 0x2162424c7f7137e))) (q (q (w 0x92a447c8611d52 0x2c0245ac191031e 0x161410f48e78ea6 0x23842278760843f) (w 0x228445f88e511b6 0x244641188a08ec3 0x246663689051141 0x2342129c2531a55)) (q (w 0x136403546c38d86 0x29ec2168f1280d7 0x248609d8cf8923b 0x18b2492c7cb0cb9) (w 0x1374369492785f6 0xbdc0a683cb003a 0x194c3458f9111c6 0x24e43888509080e)))))) (q (q (q (q (q (w 0x17920a6cf6508f6 0x1522203c55f0ac2 0x20aa224c4490a3a 0xc2c331851d8ffa) (w 0x1bc403546d38892 0x194c49c89150d16 0x72401c824a80d7 0x209e4138ed29253)) (q (w 0x2392497cf5d1a55 0x1aa48cc9051232 0x1584483406b88a2 0x13a441549078abe) (w 0x24c62248a830dba 0xf463a883d10c55 0x20b23a8c0df0295 0x196249ec18f18f6))) (q (q (w 0x16ec38b494180f6 0x250e62f8d2a8b77 0xc41f380571041 0x10a411d89df088a) (w 0x254666a83ac9297 0x2b4427484ed0fd5 0x34f43b1851110ae 0x10142e285e292b3)) (q (w 0x32e06780ca8b8b 0x1faa12bc2571a55 0x178e2a48547079e 0x110a3f5cbc70231) (w 0x3cc08c495f873e 0x1fae42387ea81e7 0x1942423c6690291 0x25ae2888ad109b2)))) (q (q (q (w 0x1eec32a8bdb11a5 0x34f4364830d00de 0x158c2b0864c91a7 0xa161428f9892e3) (w 0x20a4b9cf870f5d 0xe941078edd01c2 0x1c1437886690bf2 0x2892041c9390e22)) (q (w 0x139423a49798276 0x50403b8071197a 0x5544f285091216 0x337c1f78b3708eb) (w 0x13960aa89e5074a 0x50407083e918b9 0x19b42728cbd07e2 0x1c9c49c87110de2))) (q (q (w 0x5544f2847d0eea 0x20c1d08bb708ea 0x1c540aa89e509c2 0x24e438887051a7a) (w 0x50623d89728107 0x1fca15fc2bf1175 0xdb21d0c66b116a 0x1d42136c30104da)) (q (w 0xc6c154407780ee 0x1a2c461814a8553 0xfa638a86ed0e42 0x17d21f8c9c50f65) (w 0x360c2684475804a 0x102e205890d0626 0x1b8223ec4f716ed 0xa944e644e59016))))) (q (q (q (q (w 0x2732152c9390de2 0x89447d44f79f0a 0xc5a112cd3d0e7e 0x38d218bc68d0ffa) (w 0x4e22a5c54b1c56 0x2d1c450466d8832 0x274c5de8a788ea3 0xa046a948c38c0e)) (q (w 0x2f9a485c1590702 0x120a486c44517d2 0x125e3048605092e 0x1f24b9c96b116d) (w 0x19bc3d88c6d150a 0x371a03ec65b0cc2 0x242c192832306b6 0x13a4011413b8276))) (q (q (w 0x13446c1873286b7 0x1f6a337c3931db2 0x87c4f247db89da 0x11a4013421f82aa) (w 0x3641c183ac804f 0x19da485c0e301be 0x1d44bec2a1053e 0x1dd44b389cd05d2)) (q (w 0x86432f869c9303 0x50c35289830072 0x2eba34ec0d901be 0xee03881490076) (w 0x34aa038c3990cdd 0x18344ac466f9342 0x3a2470b8eba92b3 0x99613280ea930b)))) (q (q (q (w 0x152a4c4ce470959 0x262e48c8e5709c2 0x2264450860d18ad 0x14ec3488b1e9323) (w 0x22845d589048d23 0x265e42b88589327 0x23da05dc0bb0e11 0x21ea47bc4d90c0e)) (q (w 0x1c2e3d288070e16 0x19e618f867919e9 0xa4243dc8f71245 0x41c7b2429189ce) (w 0xa061408d2a89cf 0x34aa4ccc19d1741 0x74c69541cb8396 0x75e0eb8d2a83a7))) (q (q (w 0x34aa12ac2551a55 0xa0c695427f84fe 0x84e1098d2a8507 0x34aa0eac1d51a55) (w 0x9f469541cd839a 0x9361268d2a84fb 0xa5213ac2751a55 0x270c69542958476)) (q (w 0x77611d81dc9343 0x34aa114c2291a55 0x8ec5b447458e8a 0x269e6118d2a9347) (w 0x30e24ddc23b1849 0x2ffc69549c38476 0x271e6298d2a938b 0x34aa4e7cc9f1a55))))))) (q (q (q (q (q (q (w 0x353469549d39b02 0x27666a88d2a93ab 0x34aa373c23b0dcd 0x342c69546bb8d76) (w 0x114e2298d2a93bb 0x2aa24f0cccf1a55 0xb1469549e38476 0x9de13b8d2a858b)) (q (w 0x34aa4f3c23b1dcd 0x8ec4d649eb9af2 0x27be11d8d08935b 0x34aa4fccdf91a55) (w 0x3a3469549ff99ce 0x28466b38d2a941f 0x34aa509c23b1a89 0x122c695447188e2))) (q (q (w 0x126624c8d2a8917 0x34aa50bce291a55 0x8ec0f84015802a 0x28665678d2a83e3) (w 0x34aa1b9c3731a55 0x26d469546898d12 0x28866d88d2a936b 0x24b24f4c9e91a55)) (q (w 0x13ec695492d8476 0x129611d84a489f7 0x2062134c2691a55 0x132469548198476) (w 0x28966608d2a8993 0x34aa2fec5fd1a55 0x12469540b38166 0x199e3338d2a8093)))) (q (q (q (w 0x34aa514cea11a55 0x381c695403f807e 0x4de09b8d2a9463 0x34aa519cab91a55) (w 0x1d5c6954a399c76 0x19fe33f8d2a8eaf 0x34aa211c4231a55 0x5c469544a38946)) (q (w 0x8ee11d839482e3 0x34aa1cac8cb1a55 0x36e469541f783ee 0x28f65f58d2a9197) (w 0x34aa2a1c5431a55 0x252c6954027804e 0x24364868d2a9297 0x34aa09dc13b1a55))) (q (q (w 0x1dac6954285850a 0x27960aa89e48ed7 0x22320fec1fd0f65 0x181c01e488d89c6) (w 0x1e92521c4d909c6 0x146409847a592ae 0x29260dc825692af 0x29462b1855d0c09)) (q (w 0x15d462385831819 0x1354268839d08e6 0x194c36082e90192 0x21ba52bc7750e4e) (w 0x9a52ecce910ae 0x13841e440278ab6 0x29a643e886f0793 0x21f443c882710d5))))) (q (q (q (q (w 0x29b64b18ecc904f 0x16862d08b751561 0x1eba539c2630bc9 0xe744714a439486) (w 0x29f660d8a7094f7 0x235a53fc3471b19 0x2af440a47018e02 0x21da545c191103a)) (q (w 0x21e4435886f03e6 0x64449e4a9990ea 0x170c1a480c4953b 0x290e5218a60954f) (w 0x21e43c5845d1e41 0xeec209861e88bb 0xd2439f80c48c3f 0x3e3c7428d3d05fa))) (q (q (w 0x17b2554ceb904c6 0x27943ff89b1141a 0xed413745ed9006 0x13be36484ee876b) (w 0x24ca2cbcb490b2d 0x19d2558c20504b6 0x1492559c87d0c1a 0x18e329868b00c6)) (q (w 0x170432481f50be9 0x96412982010d96 0x1c5436483691592 0xd1c2eb41f59a7a) (w 0x34f436483691592 0x3932292c7750e4e 0x9e42794ab78602 0x11d623a825289e7)))) (q (q (q (w 0x11041ce8b8915f1 0x1b524afc39f12be 0x138c63146d595ae 0x65c4a24ab98f5e) (w 0x204c538419d833a 0x9ba55fc87910ee 0x1eae23e83130f56 0x11f418989c904dd)) (q (w 0x189622386249587 0x39ec22180c91e65 0x2b1e2ab89ee958b 0x18c2553c2b9154d) (w 0x2b3638d8acb8286 0x127c221804f0769 0x127e2718ee4876b 0x36a437d82fb1f1d))) (q (q (w 0x181c26c8c62959f 0x3e3c17d89d095b7 0x2bb62e58ed095d7 0x3e021d8c3b1172d) (w 0x267e1318f8f133e 0x8922accea30ab1 0x113c1318949106a 0x207c76e88169293)) (q (w 0x270464c832e95ef 0x1d3c0bc838a9383 0x28f21c5c8ed078e 0x1da45ed46678cce) (w 0x2be6224851c91db 0x1e6c57ec4511ce5 0x1eba57fc8e11136 0x1ef2583c86f1b46)))))) (q (q (q (q (q (w 0x2c263d987b71dba 0xa5e49c8705052d 0x2702544ca890fa9 0xd6c48a49c19786) (w 0x171421e844701ee 0x1f6c2c283e7073a 0x21d440983890d6a 0x21dc43e887110f2)) (q (w 0x1cdc3948d3d0e7e 0x88207bc4290eee 0x53c46d422184b2 0x1a8c4f8894686b7) (w 0x34f43aa886111c2 0x10f60db88988713 0x10b40e045c5829e 0x1c044988ba50632))) (q (q (w 0x20b4464889d1006 0x34f438a85c510c6 0x23920e0c6530d16 0x27a4604435b86b6) (w 0x1a8e52480428b8b 0x10c62281b908c5 0x1ca469e873f0b0a 0x2bb221ec43d0eee)) (q (w 0xa7c50486b589d2 0x11245418c6b0b1a 0x235c3808ad31b0a 0x1c5421e8863113a) (w 0x1ddc3948d3d0ec6 0x4ea21ec7750e9a 0x19240c3413b82ce 0x17743cd88fb150a)))) (q (q (q (w 0x21dc69e873f0e2a 0x17763a2847082cf 0x86c2f388fb19d1 0x34f439f85c70432) (w 0x27c65986088b8f 0x1d223a2c0d9013a 0x21c3f145c78b8e 0x27a641688c910f2)) (q (w 0xba2576ced31511 0x250e36080e31286 0x108a585c1270b89 0x72c4274b118276) (w 0x2ad445041cb8642 0x2634270880711b6 0x180a2d8c03d0b62 0x1f3255accb31b1e))) (q (q (w 0x244c46d47cd8506 0x2c4e33f8b8e9227 0x1c7a588cb1118d1 0x3d8412a471f8232) (w 0x2f145cf8a36962b 0x28de00382550056 0x218a43dc14f10f5 0x217a58bc1ab119e)) (q (w 0x2d2a58cc04312aa 0x21ec47e4b1f9d2e 0xd6c17d874710f7 0x3ac45b47478402) (w 0x1ad2432c865163e 0x215c0df864708ae 0x1c04365891b15a2 0x22ec4318d850f3a))))) (q (q (q (q (w 0xac41ce886511ae 0xa045dc846713be 0xd6c3a3837b04b2 0x1d8c3aa873f011a) (w 0x8343bb87291a7a 0x1f920dfc2010426 0x10c35ac8b70b86 0x1d6a3a3c2550372)) (q (w 0xa7c31684e9080a 0x2b4c374870110ae 0x22ec4318d8514ee 0x34f43aa882d11ae) (w 0x1dd43a687770e6e 0x194c3688389162e 0x1d6e0a7885e8dd3 0x1ba43a3825915c2))) (q (q (w 0x6fc1c480f706b6 0x8043bb8729066e 0x212c1ce89de837f 0x14fc1ad874789c2) (w 0x24e438281bf13ca 0x3b320dfc2010426 0x285c7664b218306 0x34f438a81c10962)) (q (w 0x3a9c14b41c186b6 0x16c4270847b0bfe 0x7042d8c15513ca 0x24e4382808d06b6) (w 0x2a642e186e88383 0x16ec1ad87770e6e 0x5b42f64b238712 0x70454c8b23164b)))) (q (q (q (w 0x1ddc39b8201037e 0x70635186b4837f 0x2b4c71c829d0c4d 0x2340e088bb1b0a) (w 0x292458c46278166 0x1ba41a28343053a 0x194c36086d1162e 0xe2405987770e52)) (q (w 0x2afc2da87e48d47 0x1cdc35180f710de 0x1d3431383890166 0x1d8c3bb87290eea) (w 0x183435440f79a7a 0x3dc4f285ad11b2 0x1d3431380b30eaa 0x1d8c3bb87290eea))) (q (q (w 0x9640af40f79a7a 0xd0c1bf89f9053a 0x10f425883531642 0x16c40598d3d0e2a) (w 0x2cc49c8705011a 0x118c4a7415f81ee 0x264458c844f0372 0x1ba41a28343053a)) (q (w 0x1b043688d3d162e 0x1dd43a687290ca6 0x1ddc39b8a990166 0x57c54c8b250712) (w 0x6fc07b87770e6e 0x57e483889481ef 0x5a0dfcd21132d 0x2b8c4ef40f781ee)))))))) (q (q (q (q (q (q (q (w 0x1ddc39489730aa2 0x5964f6816488c7 0x1d1c2fe84630079 0x24e438285fd02ca) (w 0x118e1a080f682cb 0x2b4406f84931205 0x191c30182e10aee 0x1c0449d8eaf0ea6)) (q (w 0x22ec4318d8515a6 0x70446488d71006 0x1a2c2148107011a 0x34f43aa80490ca6) (w 0x1dd43a687770e52 0x21e22d8c0f708c6 0x16c41c481650dd2 0x118c02480f7020e))) (q (q (w 0x38c17b4165802e 0xd644f28df50bda 0xa040e0816a8b63 0xd4c3bb837f0e52) (w 0x5642d884b1011a 0x1244f284e11616 0x5962318165002e 0x217c42c8abd10a9)) (q (w 0x22ec55e889c82d7 0x219415f41c191ae 0x2c841bf82590502 0x1c5421e84b106a6) (w 0xafe69e87630e7e 0x23944508e5718d9 0x41c0468989057e 0x5942318d3d0e2a)))) (q (q (q (w 0x2b843f842bf81ee 0x86c1b5443d8fde 0xd43a287490432 0x2a6449d814901be) (w 0xafc4c481bf1646 0x1b4434587370e9a 0x41c32987770eea 0xafe00b816501ee)) (q (w 0x87c45b891d1131 0x38c79c85c307ba 0x1ddc39b89390e22 0x87c3ff446393ca) (w 0x2272231c4630fd2 0x235c40188bb0106 0x13843618463105a 0x34f43aa853f0ec2))) (q (q (w 0xafc1ac89e5020e 0x3a9a041c0f702ca 0x24e449d87111ed2 0x1dbc45d40f7807a) (w 0x964471847b103a 0x277c0098b15073a 0x155401984df1a86 0x1a2c69e80e3151a)) (q (w 0x1dd43a6846d0ca6 0x3abc4058a9a82cb 0x203443188210cc2 0xdc75380db01c2) (w 0x3dc0a387530292 0x1c54329868b007a 0x1dd43a6846d1a7a 0x31b45ce843281ef))))) (q (q (q (q (w 0x194c345844f1da6 0x24e43788d3d0e2a 0x1cfc0af87770e6e 0xf9c48641479a7a) (w 0x15440a78a710402 0x1cdc45d88b71172 0x86c3a442bf8eee 0x34fc375814f0262)) (q (w 0x1364268847314ce 0x215c568851108aa 0x10a44e680c901be 0x44408787750e9a) (w 0x299c4d582e88867 0x110403e83e7038e 0x111c22c8829118a 0x9ec1008857029e))) (q (q (w 0x50c4ef839d077a 0x194c36085fd0866 0x1ddc3948d3d0e2a 0x1f615f8111021e) (w 0x1d9c26c860b0e65 0x23542e18ad10a22 0x29c460d8856838f 0x71c03e88611966)) (q (w 0x2b5415f87770e6e 0x71e39581e480fb 0x71a13dc7cb1216 0x6c4ef8655073a) (w 0x2b441e7827b139a 0x218c38088dd10ae 0x1f441688c911ae 0x10a4311810f0222)))) (q (q (q (w 0xafc3bb87290bfa 0x1b6a03ec2bf12d6 0xadc15183ed0d5e 0x29c430184df09b6) (w 0x21846598ad11ab2 0x11ec0b2810f10c6 0xf423680f70e82 0x17f421482bf00fa)) (q (w 0x1dd43a687770e6e 0x111c1f585b880fb 0x12b44008cbf137e 0x1f43bb87370ffe) (w 0x225a03ec0170106 0xfcc36d40f780ae 0x383428d8a550432 0x31b401d814f0b86))) (q (q (w 0x22ec45b88b90892 0x194c34588931166 0x1bc469e873f0e2a 0x3b1438b41659272) (w 0x113c0e088dc838f 0x162401141c1838e 0xb043088b7f0047 0x3c643b385510436)) (q (w 0x115444c8ec51136 0x1d8c39f815f028e 0x215c3bb87291a7a 0x225a15bc1110a22) (w 0x1c0444e88dd00ee 0x25ac0878111056e 0x1cdc329868b096e 0x10b42bf42bf8eee)))))) (q (q (q (q (q (w 0x43c0888503098a 0x239c23d80e3151a 0x7040c882bf007a 0x215c2888c91079e) (w 0x1c4439b854b02ca 0x6fc34587150e0a 0x194c69e89390eee 0x1f603e80171312)) (q (w 0x1fc209dc13b171d 0x4ec0e0c4a30846 0x25aa03ec08300fa 0x27746434083820e) (w 0x376a09dc2830f9a 0x99c56b86470f62 0x233c2a8860d04d6 0x22e4437879315c2))) (q (q (w 0x22fc40e88b3116e 0x34f43aa86530da2 0x14c2133c7770e52 0x13b427485cb0b92) (w 0x318c365858d053e 0x21d443b88131566 0x1ddc39488711022 0x321c2c18946857f)) (q (w 0xb061828ae104b2 0xa7c3f2806315c9 0x2acc3c582bf0b1a 0x21c443a88771026) (w 0xb0413387770e52 0x28e40138d3d0eaa 0x215c60d831880c7 0x12448988e10402)))) (q (q (q (w 0x9c09d826700c6 0x168c3f840639472 0x191c27486dd04cf 0x192c2e486650b1a) (w 0x338c4f689bf1c56 0x1ffc40388010ff2 0x1d8c39487e90ff6 0x1ddc03187150eaa)) (q (w 0x198a031c07d1a7a 0x1b74368830d04d6 0x21442e584ed09d2 0x2b4442b84570ca6) (w 0x21643c4813b0fca 0x203442d886110ce 0x1f451c802700c6 0x114c3374063802e))) (q (q (w 0xafe1418d150916 0x111c4ef88f314a5 0x21bc43a881310ae 0x7d21f5c7770e52) (w 0x22dc45c83f39b3a 0x17f451c82bf07d6 0x158c2b08766885b 0x11ec23c838e8867)) (q (w 0xffc533840308a7 0x10cc220840387ce 0xf3c23a825919da 0x2b442888857088e) (w 0xfac21686230bfa 0x28e403182bf0bfa 0x2b5c18b43eb80fa 0x11d412c88fb0692))))) (q (q (q (q (w 0x115c0f18bd5088e 0x7d4568851110ae 0x2164659878910a2 0x203442d885f10c2) (w 0x1b443b1872907d6 0x9c3298d3d0eee 0x28e403182bf0c46 0x31a2031c01700fa)) (q (w 0x9c03181590cfe 0xa84330406380fa 0x24c403b81cf062f 0x21c443788111566) (w 0x1a2c43e885110d6 0xfae69e87150ca6 0x1544498858d15ad 0x22cc45b88b9119e))) (q (q (w 0x216444988bf103a 0x34f438a86530da2 0xb02216c7770e52 0xb0669e87551472) (w 0x73c231c481112d 0x2384489882300ee 0x1a2c1608e571142 0x10b43bb87370ca6)) (q (w 0x149c10d8b7c8583 0x363c0b581cf1262 0x216c430886710aa 0x4ec1f5842d0582) (w 0x1c54329868b1472 0x4ee3bb87371a7a 0x1994498858d04cd 0x201c3fc87f5137e)))) (q (q (q (w 0x1fbc3f487fb0ffe 0x34f438a807d0276 0x5c03187770e52 0x22e41f9886e8277) (w 0xafc00b8859116e 0x118c04442679472 0x204c43b81cf00ee 0x1cdc329868b10d6)) (q (w 0x12443c740898eee 0x188c01e838f08fa 0x1982160c4d9112a 0x202c0ef810f0036) (w 0xc0c16088e7151a 0x215c0fa83cf080a 0x225444d855115a2 0x194c3458899102a))) (q (q (w 0x1ddc39b89390e22 0x28e415f82670112 0x208c2e842c1802e 0x184423c83490ece) (w 0x195439d86dd19d6 0x10d4087871d0cc2 0x144442b8433089a 0x2e740e78f0700ee)) (q (w 0x1b442ed80890582 0x1d8c38a86530d16 0x5c3bb87371a7a 0x2261338a39057e) (w 0x78c2dc8bd515c9 0x7d41f781cf0a22 0x32cc42a885102d6 0x22442d885f10c2))))))) (w 0x194c34586d104ce 0x1cdc3948d3d0ec6 0x28e415f80170eee 0x113))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,117661637206151),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,131953677172782),(11,114),(12,156547669236544085281509733718415139659805),(13,517972787932028935),(17,487303126865560148422092132722912822624297),(18,1941675),(19,1085481321864765486),(22,1121502422705201312),(29,100955857984381888701390859),(30,14362787926),(31,69823362090898597309833239),(33,108203325485551235583762470),(34,14161666199),(36,1117006518450847790),(37,136901480046743),(38,16711688298),(39,936862535705043083),(40,96722920871102612439957536),(42,136901480046764),(43,409868250168680467),(46,1581239),(48,968374535870005312),(49,1035941725963796526),(50,75263233198863280224198671),(51,14429708334),(53,968317352741691409),(56,32704556089745844000011707178544847674259743891494),(57,614090803521155609590000640032),(59,10551893424771143294983),(60,614090801749844775826272550943),(62,1080990366621220910),(64,32342123337935603393560593),(65,968359138142978079),(67,3689641567411534798874),(68,616566985831181273795817373727),(70,1581162),(72,409845160357314579),(73,1080981572138246225),(75,66528171884636),(76,127005874454574),(86,1193230081073897613502191620003064067022536714),(88,74960485185573310926422046),(89,1117019162834567214),(90,815239504021577872),(93,12987588777573664620576),(96,66498779238556251163148428),(97,130304208887976),(98,61146921975065661993044060364001869858),(99,8855365002462174257199),(101,14942015839136175546378),(102,63173310847859545213141137),(105,284756435538831614969550995487),(106,486447589735653418),(107,69520835506117905887191065),(110,8523359626942741372974),(117,4169446095849487859729),(121,1035946124077359225),(123,492746647713863988468795423432506226065414),(124,117659959279767),(125,569507429583138232027809628207),(126,12618284562992717029406),(127,58829979664463),(129,936862529195171882),(130,132504104444049),(133,15089589791726120427526),(137,10276976397484404739489798),(139,100615985537171),(140,126456119214201),(146,6641602578040927518875),(150,1585346239040585744),(151,864776896402620464),(152,62129588371516),(153,614090802119094960401670209566),(154,279804675123404139547209375778),(155,9187564043225642967086),(157,9150620988540394520608),(158,132505044304017),(160,846809019775171640059864023071),(162,35737349382173),(163,62263849084185059803783195),(164,1288047087694594062),(165,1288047087694561294),(166,20106906165921267037176037952750567446),(167,517976086736068650),(170,1761313),(173,963875877668773911),(174,10551947454772330766350),(175,202323964862565),(176,6641602578040927518753),(177,4169428061659701960721),(178,594280739692186894935718625311),(179,864770300876505120),(180,30225543778783187941187601),(181,896338109278121436934127927338),(184,711654507393957921),(185,101716839465128),(186,1121496924073320583),(187,5755929149781794578492),(189,8006841807123250741447),(190,106114684551325),(195,1657386792527601681),(196,69520835506133846121111594),(198,80273610948643),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,9187564043220945027206),(207,111234457600773039487164461),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(213,544998784414605372),(215,1116992770864250967),(217,14026498080),(218,106394327382983651711434784),(219,62127708831773),(222,255045873156951779398740230154),(223,1080977172480835616),(224,1121483171721125918),(227,8855473096552295809066),(228,10847144912192706764806),(229,136901479964718),(230,127004935774254),(231,10551947481160811274251),(233,100616522227758),(234,127005875298350),(235,127004801294382),(237,886434588447329560670866243631),(238,1035920284480225327),(239,58830448975883),(240,481935193277063238),(241,1612345298024603689),(242,7302553858654636807934968194465862),(244,11437373169107428753439),(247,2454456318477427859907135211257862),(248,1044962119559594031),(249,109412029935226482185691215),(250,596721859500934351363500261408),(251,101716906524718),(253,75263749811297729922900116),(254,9150512902144639901720),(255,481935193209561105),(257,2028466289331000243447085521903638),(260,355810211233259546),(261,1342130966025822218),(262,11611234350),(263,856757880895007686586643243027),(265,11476754478),(266,5905817625),(271,36574175471428931785343009),(272,1116992775024812064),(274,2434168957717639181860742751338528),(276,12684992558),(277,343),(280,1121528813870252205),(281,1747451637243011144),(284,1035891693687857202),(285,72544035498868365467181078),(290,15052993574142812094489),(294,97318256042030),(295,85769021268059),(296,1085468127121170478),(297,11812552750),(298,11812519982),(299,11409866798),(303,13577348635934796931113),(306,4169446095849420750865),(308,132506654679086),(309,11806461178465904492561),(310,11806425149669825126432),(311,14228750536),(312,2028369720335754596056372753874959),(313,2271877482961575959455378239143952),(314,106114751766574),(315,11611021358),(316,132503030833198),(317,32702437332454480851705722888155690388986840408074),(318,97318121644078),(319,132503030800430),(320,106114751537198),(321,132504104607790),(322,1085497266461089838),(324,41210936177537869197987733917244063775),(328,544998782669348889),(330,8855234387083904811055),(331,8486430078657456955414),(332,864778550032515136),(337,1378131176279400466),(338,4169356017258796933134),(339,13893034119),(340,1121514516997644435),(343,100067639189650),(347,21925089426073155082146867452189625773117686407195),(349,118211393020039),(350,9150666051479267770566),(351,1121528811319820334),(354,1085473625216540718),(359,55497297290311987246705503494408912910),(365,9187347831406972903454),(374,9150666030031340830780),(377,119311240388806),(379,517963990832963606),(388,1121523314097201198),(390,1441218405574549536),(393,136903762043084),(394,98967590600871),(395,123616908054458805644247046),(396,58830449360938),(398,8855148787351144816719),(399,927827294809686048),(404,9187564043226314358990),(405,247603725516224686323537100806),(406,136351858475181),(407,1116993322700849286),(408,193519885615136),(410,1342132619454013450),(412,827016490278240978391219429393),(422,208923651833916),(428,12214255649),(429,74962256289156282127835178),(433,2292159901028889030869387816869922),(435,544998782937825309),(439,1040453024387555530),(440,127005875372078),(441,127005002620974),(442,614090802119094909275252056096),(443,127008023109782),(444,544971293066715168),(449,1472695771055865862),(450,15089589791725851959306),(451,864777995981283392),(452,74962256289195869042794602),(453,105565398491169),(455,297135835857889432578000748568),(458,1085494516071407662),(460,59489240974911546821687636308655530022),(461,98968060395688),(463,132505379938511),(464,1072086299564922611997035716622),(470,12027664488512367419398),(471,12027736546106405347334),(472,18777536193265498640616949840273997855),(474,1040448076047851659),(475,121510599155912),(476,9150666051479267893455),(481,963883582840373274),(483,12885172248),(484,299616249887962148147464618016),(488,4192877687674134084470198527603607687471439926),(490,1117019163707261062),(491,111230326070596808081096751),(492,1121514518809747640),(493,136903694803081),(494,199018853261347),(495,100617327837352),(496,126034796857422979273547858),(497,131952066846832),(498,15637487750),(500,874050957662197947152369704974),(504,927791556856496159),(507,12175256455500821782538),(508,8539508526081454214167449569779734),(510,136903359135890),(513,4117670857264149651002989096796184),(515,202317723639856),(517,75264524642103917632946326),(518,1630414673122517090),(520,50033148305437),(521,13893214406),(523,792354167407137693795820625952),(525,132505983885488),(526,7464543298711831151550780046180406),(528,8892199930625599651856),(529,1121502420690911262),(530,61484056442545548688442607980019204146),(534,614087780321054734255986843680),(537,827484),(538,19109680905698101652654307808546906138),(539,12323506018403549233166),(540,12322888955435275247623),(541,1085495066498564256),(542,58035154667980295462191134),(548,193519348719648),(553,2434173908873739286990043128332312),(558,111230030706471565131251759),(559,247607654672743911656362598414),(562,16174932169),(563,98967590625448),(566,24832032869),(568,98967590600750),(571,2332724718724998253256490438705158),(574,136905372655817),(577,12470404365078758055954),(578,13893157035),(582,9187514495932623872204),(587,916177787546131378791088799762),(588,851277097871843374),(589,869298094256513184),(590,7121289988699044708506),(591,846815671486617176786514157590),(592,14564376787),(594,8523413693780991590447),(595,9187564043223227007144),(596,9187559539076595622088),(597,14026473504),(598,86866787565598),(599,247723820377620494),(600,1117024659453141020),(601,522480784801194034),(607,511804786755282129721090455014657052999714),(608,123615874942204089880166410),(609,12618689902352678830102),(612,869298643206938670),(613,126458401448087),(617,123616354697173141394153506),(626,67792960517181003908560911346530779167),(627,698121170335785047),(629,109411956121223640170160143),(631,1855580357618237472),(632,9150666051479267237934),(633,9187564032779745599534),(634,9150512888952648523863),(635,7600450414419017719822),(636,9187564034978500583605),(637,1040455770146414638),(639,66528171745340),(640,111829881506892948152139803),(641,1558296054712647754),(642,12765664863547799822362),(643,1558296054712582170),(644,1558295504352788506),(647,532362277265581463354391060527),(651,63779258458189),(654,123323420558923465891250201),(656,1810633),(657,1810588),(658,1338197175528056898270826529612242982835339296),(660,2398324453952643661847),(661,7600770207383070752783),(662,4464521929141956902943),(663,34760011924705551143452694),(665,12765628834200420605963),(666,34760565381070958293868591),(667,1012721393541430119660534218762),(668,355801964828901393),(669,117269752556261899925921871),(671,868385),(672,1693419988063158360),(673,797216856154308654),(674,1121523864994152632),(675,193520221224992),(676,193520221159456),(677,1585399024054894624),(678,8486470661086043586694),(679,8522904727641685352508),(681,132502560841774),(682,4243147501551309021206),(683,227),(684,30409132963114783496673342188215861262),(685,132503030603822),(690,66526627758105),(691,75264524642103369219375285),(692,8855401004871786881056),(693,5030631855191235327246594361122848),(710,13208413748962376736809),(713,13282160193960348811304),(714,355810211233259542),(715,2434166482744992814041768730624034),(718,1116978475333976096),(720,9187519004480456212649),(723,1035914783498846238),(724,931005871429635979609993838622),(725,1080992019110232232),(726,1080969474289303585),(727,9150666051479267508390),(733,8486430078658799296554),(734,13356478596660484194346),(738,86871887953953),(739,326705303759494837199029082324788224016390),(743,11437274089914821189654),(746,16443400338),(747,32702437332454480851705718958408879864043574444066),(748,1035883993750773815),(750,98967590617134),(751,136345482371159),(753,7708187194238272985746783735545888),(756,131955221037144),(757,113809588043911),(760,55009039670789640770813983),(761,9150404777818888462368),(764,4243215057748501389391),(766,126456052146222),(767,69521130762133117608853534),(771,127008090284239),(775,1040445325590577175),(778,127007485730951),(779,720663361889673363),(780,1116998823077904544),(782,1002817873374779577945752330262),(783,136904701567183),(784,16443408564),(786,113804889907271),(792,2332729671694228797331117286088726),(794,131957033476281),(795,9187523502581048852648),(798,1121528813870309583),(801,132502762373166),(803,113652235457531251960594505),(808,65289926773522866186215450),(809,432),(810,1751918947952836614),(811,1035945575932575878),(812,279804674422274725315143262222),(813,1787947744971800582),(814,14315123789751604543522),(815,1823976541990764550),(816,1841990940500246534),(817,15089887040847405711394),(819,1085468125242007598),(820,3514655),(821,3547439),(822,66498484158208914511577236),(824,3514641),(825,869298094323687600),(826,1035933475196633138),(827,264949393471234821048244518918),(828,7896134290842497769504),(829,3357663222829942972430),(830,3318043),(831,132504104468526),(832,2028456387322359838346022978994186),(835,1666398390298886194),(836,7896138809286270738478),(837,3547423),(838,14499591230488700059682),(839,360331405596942367),(840,3724370105957341643801223475814954530979266632),(841,3186983),(842,9187577545776375972001),(843,3186987),(844,3219787),(846,262474420197709230964178378775),(847,3350827),(848,1022662088029581465168818470943),(850,463901001343385614),(853,65592121722282586550730899),(854,8855364976076176875535),(855,3186995),(856,1121528813870055600),(859,3383607),(861,127005875322926),(862,118207567044679),(863,8486326530504804843567),(864,3547447),(865,206724829847640),(866,86447051044034763492139034),(867,80273610948709),(869,517973337956999210),(871,3394597262067920928800),(872,3547457),(873,58488060251110836929595731314622070809),(874,2271889873848535090622518217998370),(875,3318087),(876,3318099),(878,1837523629186318408),(879,711649014735487006),(880,2332732150294427396269865938714655),(881,1035908187906162790),(883,9187564044321865908271),(886,3383631),(887,27808651527870649867673622),(888,3514703),(889,62265066808017147323080719),(890,1012735900393213761052850970642),(891,3187027),(893,1080944184179867760),(895,3383639),(896,1080990362124550243),(897,104579684166843116713918490),(898,3514711),(899,2028466291749552971558727704526862),(900,1585399020699648088),(901,1116979576724447262),(902,62128514523168),(903,534855082268526168386226962446),(904,3514715),(905,702641815480746012),(908,1585399024592322672),(909,156546838469044242619863246397053558013962),(910,14942272545964605792262),(911,9150620989089345781894),(913,1282438506718238404850092983708352096428613658),(914,132502963716201),(915,3449191),(916,3481959),(921,9187577558973267247304),(922,3416427),(923,3481963),(924,277331515939561726010775109666),(926,80273610948714),(929,9150449851753615007760),(930,111834124636345461234655251),(932,1697298636805591089158),(933,3416435),(934,3449203),(935,12886179873),(936,1117005963258945614),(937,10551929453568162258970),(939,9187564043226314006574),(940,12618090910408166268998),(941,69519949760660094558060586),(942,1711453627891933244),(943,27506272499040244306853919),(946,14563377184),(948,222657816272968),(949,1121502421430042670),(952,1035927975893524519),(953,856712541380690738621169795098),(954,420),(955,424),(956,132506990280785),(957,9150670554527931392200),(959,481935193209544730),(962,9150670554527931400392),(963,10551785325185745502233),(966,411077715827796721407849408258558233034758),(968,1049439330035351702),(971,8855473096551423475744),(975,10469638176),(978,391225626700386098492039684126),(980,80273610948632),(981,9187564034428744695989),(984,224307083714632),(986,1080977170736742432),(989,14942074387581001416719),(993,7932816107058248679456),(997,14351814606019314769930),(1001,27202085446041802861789190),(1005,66528037380128),(1006,810742502202245148),(1010,66528171884635),(1013,69521167660138608953352224),(1014,1666395090622799925),(1017,8782530966035846037480816169443342),(1022,1837523629521862681),(1026,118208171557011),(1028,14564376781),(1029,1837523629521952844),(1031,819735405792378934),(1033,1035933475129811008),(1035,927821796849270862),(1036,8855085709464812511264),(1037,113647919167146770964578360),(1039,80273610948698),(1041,481935743771099215),(1043,9150666037733089607712),(1045,15054128486197316149280),(1047,2332742054721878788405404268511246),(1048,292766964819165209),(1049,62129588273200),(1051,7932816104309470052406),(1052,66497856869814173953056908),(1053,16322417255883433553510406),(1054,960678044181140013162401382432),(1055,72544146400066923960524944),(1056,111834124528259073936080926),(1057,30226576909058350736801826),(1058,8486475169637231820883),(1059,1932061834408574990),(1060,7895918095517644087326),(1061,103369872903525593663594566),(1062,14564114486),(1063,136901547188390),(1065,1085473625149415478),(1067,6107562016),(1070,819754099772031030),(1076,123614399202678192780468234),(1081,1040449725315334290),(1085,74962256185570741382225962),(1087,9187523502031762809013),(1088,391858252256043039),(1089,106394327382977051152007200),(1090,391843406298734606),(1091,69519949891265580780347408),(1092,11437499269896189689875),(1093,1288112508703596558),(1094,1116955935345401881),(1095,6715132804621482246175),(1099,7342497225312352008637223834566662),(1103,517972787999858726),(1106,8855148803294063091727),(1107,1085497264380280864),(1111,14832812243),(1114,166029410197518),(1118,193528072953888),(1121,74962293187200262151209110),(1123,1625854446699905096),(1125,1040437628204556334),(1126,1072111384775679615552410804238),(1127,11806461178467179749408),(1129,20106601838153628984715113385521438726),(1132,1035933478015516705),(1135,7083941572658568880142),(1137,47834259308566),(1139,7018421886832344047161012069326874),(1140,1080969473349263407),(1141,87421577379868),(1142,247616118039006004288682319906),(1143,103367400738063144695619599),(1144,16617195866965004757603847772827697158),(1145,1612416773058781282),(1146,752164366870962246),(1147,1117010918980239449),(1148,1040455771018895529),(1149,35738154827808),(1150,136355548889177),(1151,3449209),(1152,1080969475833340048),(1154,1585333595462623264),(1156,119310837670039),(1157,193140409412957761349448032266),(1159,43435876941838),(1160,74961001415156162498355282),(1161,1117019159479083107),(1162,5906235424),(1163,1080990364070625361),(1164,106394622792125093753053216),(1165,517972787932479526),(1167,118211392749703),(1168,927847081589350431),(1169,16644751449),(1170,2028377149487147582856308617043978),(1171,1693455172837998696),(1172,50184320121860138040179832348880232454),(1173,62129588469840),(1174,8855085709465080946720),(1175,1040455772025577518),(1176,15054128497742993547296),(1177,11142297321521979711530),(1178,11806425149669892284448),(1179,131951865233501),(1180,428),(1181,17594266632214),(1182,11142914320168420458531),(1183,13960339527),(1184,279804674938864631319263182879),(1185,1072109273029487190215083016223),(1186,1121528813870399654),(1187,1693419988063158328),(1188,74957570239678264253997088),(1189,34397790533355212293517456751487737862),(1190,9150666051479267647654),(1192,16617094427677771867898303765843034118),(1193,118209782210714),(1194,11437526296992653131814),(1195,508965587872350237),(1196,36574249298940924825133088),(1197,29922832695026112912244742),(1198,1288059732078305294),(1199,13208954240848360169510),(1200,963850593868234838),(1201,3514721),(1202,8855473062466562695215),(1203,3449143),(1204,132505043869767),(1205,968323949811458074),(1206,86322065752154),(1207,864771402066083904),(1208,25502195772),(1209,8486470603903519154202),(1210,3481903),(1211,15503769766),(1212,1035883993750577183),(1213,14362058838),(1214,2332742053813524032056022133964806),(1215,990898031565185172),(1216,156547669236452464418905822690118446866454),(1217,463901001410535438),(1218,7140002461224194863013769129549856),(1219,79172421263441),(1220,1080977170870042654),(1221,12987624852554332692512),(1222,1117010367546597430),(1223,117659959279639),(1224,916150590958427589092915658802),(1225,12987624833854648991776),(1226,10738720907),(1228,9150666051473898553478),(1229,87421577379930),(1230,10671538315),(1231,75263601773401251372195872),(1232,11812298798),(1233,8560329705972183662639),(1234,3416411),(1235,80273610948654),(1236,8892371099301170503857),(1238,1035946124077326383),(1239,86867257745438),(1240,1116998271308333089),(1241,35737349390365),(1242,11141210158),(1243,105558955417664),(1244,85769021038653),(1245,8523413684433464639535),(1246,1117024664419754118),(1247,711631969956159518),(1248,1116993323573420177),(1249,69823804979453883109654575),(1250,1040428282355720238),(1251,11141341230),(1252,972895731307700371),(1253,1117024663345430617),(1254,17594266599438),(1255,968374537145081902),(1256,101167351980179),(1257,106115221528622),(1258,6789226065277897228334),(1259,132506654875817),(1260,824246153117777966),(1261,292764765259038737),(1263,13893157002),(1264,70428415458710186940743726),(1265,8486331036855090610223),(1266,704545),(1267,1080963428250681391),(1268,8855301932278463332378),(1269,74962256293718160435380270),(1270,1116979576859156510),(1271,9187564043226314096687),(1272,1116998267818156087),(1273,116010692018355),(1274,106113543676058),(1275,2028471242300489109506482273075206),(1277,1666398390298755122),(1278,136352328237113),(1279,1121523315976249390),(1280,711635265403674654),(1281,114363102503051),(1282,66528171753532),(1283,13208332681418425950255),(1284,208914994790429),(1285,11806461178466844147744),(1286,9150449851754554531870),(1287,1040455773166034990),(1288,64986515114352048893673518),(1289,8486466158037648629807),(1290,7084369466306188484638),(1291,106113409359918),(1292,1085494515199189038),(1293,118203473354823),(1294,824246153117778006),(1295,824252750724522122),(1296,1040432681274720302),(1297,1116958681976791063),(1298,127005405274158),(1299,1711429987989159996),(1300,94018043166766),(1301,91819892490375),(1302,8892267487367984668808),(1303,1657386792460615728),(1304,9150666051479267491886),(1305,1040455772629164078),(1306,1116980129165262968),(1307,968370686170030126),(1308,16174653486),(1309,1121528812863619241),(1310,132502292406318),(1311,13691871387),(1312,106113543676043),(1313,69823103899582540781453344),(1314,9187559539076260069576),(1315,13872496542212252172313),(1317,12766074727397505351706),(1318,106115020226720),(1319,136904768684244),(1320,203417369485362),(1321,132506722107599),(1322,1657386792527913033),(1323,5050854846392788943917650935169062),(1324,6715263390866586460175),(1325,118209849516179),(1326,1080977173152006176),(1327,66528171720760),(1328,6174736416),(1329,50583642456090),(1330,86441553801710807428620317),(1331,6107578442),(1332,5030512985441080751283901831839776),(1333,1441187618644819997),(1334,1932180593409392672),(1335,1085497268139204777),(1336,1630365194696540234),(1337,13577312604388730609711),(1338,4464634533977860276256),(1339,9150666030035837517881),(1340,1040449725517127830),(1341,109407246106646),(1342,13356375016618169483345),(1343,30225543841840180532412426),(1344,1085494518957400233),(1345,1585333594590093344),(1346,1585329197415661585),(1347,416),(1348,927827291051507744),(1349,13356370514118053781539),(1350,10551929453568162258958),(1351,1044962122311327951),(1352,10671570977),(1353,30790016974870),(1354,118761685926023),(1355,1657386792460492817),(1358,1360219033223684131),(1359,136904768421977),(1360,8486475169637500305608),(1361,2271889873847502041422045460684834),(1362,118211593576519),(1363,61146921975065359761625190452133494818),(1364,279807093639054092367170912288),(1365,23879015370781403396653070),(1366,13208413754460270772294),(1367,8486466157489234174016),(1368,91277847448042775972798509),(1370,111834788935341736169455670),(1371,32702437332454480851705718958593374329127213252642),(1372,105558955261984),(1373,1121530463808970968),(1374,109412029908202684592807978),(1375,109416642148212796025290816),(1376,616564264862611905651410272407),(1377,9187564034428744687763),(1378,103370832354918000979804247),(1379,1121528813870039087),(1380,35737886392352),(1381,19109721470519122307736512807638884367),(1382,156546838469044242619863246397053557923850),(1383,39881525563300034289831845689639165984),(1384,6107627552),(1385,13651707639209487368242),(1386,136903627759817),(1387,15089887047995372142626),(1388,109412145684615),(1389,8523364149786036404256),(1390,106114483200145),(1391,74960522106096258303525032),(1392,544971292731113504),(1395,106115221553325),(1396,9187559539074112233639),(1397,55314222974075996373114912),(1398,927827292729311264),(1399,8855301933380122583070),(1400,7932924197847889428614),(1401,8486466158589753491590),(1402,8486466158589753491595),(1403,6937094159875941182507105991188502),(1404,15054128486196711784473),(1405,16617195862012337906097615151594356742),(1406,544983388969500689),(1407,9150512881255127375904),(1408,104579684274942151886290970),(1409,118208238706823),(1410,100616052662407),(1411,103370241671773881574621206),(1412,103371644007129451826708502),(1414,1666430276203339874),(1415,132504104575136),(1416,1121483178297901089),(1417,1085455481730088993),(1421,75264635363109005356892328),(1422,104579979530957366427017294),(1423,114853266070681784362557456),(1424,106394622638995564227960864),(1427,1711431637659377756),(1428,118761685942470),(1437,168229104672791),(1441,63779258589276),(1445,14020070494803673833564),(1448,103916064104594),(1449,10551749296938616569873),(1453,963870386486984843),(1462,12618090908207934595091),(1465,1121523315976560841),(1466,8560329705974532849870),(1467,136905372664009),(1472,63779392733266),(1473,1035883993079472151),(1477,108208048433055081739894822),(1478,8855364983772758269967),(1479,12886196257),(1486,199017712181283),(1489,1040449725315375251),(1490,5368971293),(1492,4464621020978478514208),(1493,13825187918),(1494,12618090910408166268950),(1495,1504264403250921486),(1497,1121528813870399686),(1501,136904768463029),(1506,972895730300936330),(1508,262473513392650549699564290058),(1514,14020966698481915174944),(1515,117269494144196338226946082),(1517,122105197422654854925770786),(1528,132502963200081),(1529,819742553758810166),(1534,869295894964723857),(1537,100617327558790),(1540,86871888756769),(1541,131955757547609),(1543,134702389682322),(1546,118210788769938),(1548,98416425255046),(1550,968361341193633882),(1563,75264635363109004216041653),(1565,1080985420496978064),(1568,14832722058),(1570,13577884615418080722992),(1571,63779392602162),(1572,26391433527334),(1573,113813010128967),(1574,2957639),(1578,132504104665261),(1580,711647911263723535),(1581,927828394320977935),(1584,9187559539074112323751),(1585,105559022370848),(1586,12617969311018801094687),(1587,105562780213279),(1588,105563720646689),(1589,193519952330781),(1590,1585329197416046624),(1592,7600923336362504347663),(1596,12322906976431257542726),(1597,11142342363015744405542),(1599,6936795525814429106322),(1600,810742502202261534),(1603,132506721845420),(1605,8523413693231168536710),(1607,127008760971335),(1609,136349911556124),(1611,8486322015906839584791),(1612,87421711687819),(1618,118208171556999),(1619,1278045),(1620,136353267228750),(1622,846778446919319706),(1624,6936795525814429106327),(1625,1035927977571672118),(1627,136902151151776),(1631,131951999426590),(1633,15571148966),(1635,9187577558973266985127),(1638,136905372786857),(1640,13577348635934797389872),(1643,711604479078096926),(1645,72846488427326089379168412),(1646,86866720808990),(1647,12765628834750780792858),(1649,10603962398),(1652,1080977173152145472),(1654,35737819283481),(1655,105563586011200),(1660,927847086958428193),(1664,963857189796782110),(1666,8892199937224012447774),(1673,13893181578),(1674,136905372336297),(1676,1116979573369020446),(1680,1080977172481056822),(1682,7600878300365559554063),(1684,136904701567177),(1687,13208386729564038815782),(1689,117658213883932),(1691,1080951332146298992),(1694,413),(1695,203417369329699),(1697,1035945575932051590),(1701,1121530463808970936),(1703,47152350125983441451794458),(1705,10604380193),(1708,111829881547431942942285874),(1713,74960522092585459152912544),(1714,100615985512595),(1719,12322906976431257542670),(1726,6040526935),(1727,886401642377635721902182555727),(1729,16443400372),(1730,131949516464240),(1733,12322780866295170981919),(1735,1116992770998689846),(1741,824258249020907674),(1742,105559156531255),(1747,824258249020907659),(1749,1035933472109625382),(1751,1855545174051389472),(1753,114363102224523),(1755,927828390831603742),(1757,105563720335393),(1759,136904768422068),(1760,136904701386921),(1762,824246153117777944),(1764,98967590600810),(1766,927840490828922958),(1767,8486430115490425069607),(1770,105559156334623),(1771,702641815480746077),(1772,8486213872887242481687),(1773,6174670880),(1774,810742502202146832),(1776,1035926881885814886),(1778,9150620988537844391975),(1781,11437373169657520111647),(1784,886440030015614491292758392911),(1786,105563720204321),(1789,106114483224721),(1794,411078048925822023393198867443441444667426),(1798,62129588265008),(1800,10671595665),(1803,1585329197348552721),(1806,1121528811319795872),(1807,529901812135089096124200550547),(1809,13651626560120932646962),(1813,193520154116128),(1814,810745250980306975),(1815,891425031574052344718489354278),(1816,1085495067438227601),(1817,1657386792460812336),(1818,131955220496465),(1820,208914994651196),(1822,13355951674954057736271),(1826,12987624852554332733472),(1829,1010267275345448851108805279782),(1830,487304290122605574901487157182466651111458),(1835,16643981405),(1836,1121502421430042769),(1838,86447346507248549999083611),(1840,75264229273503114548084790),(1843,114363102478407),(1844,927827290380312637),(1845,1121528813870096557),(1847,131955220938833),(1849,66526292607008),(1850,113255738122257),(1851,1585380324437917713),(1852,13577312603837364183087),(1854,1121528812259319953),(1856,594280738806936846278479700010),(1858,508942496047685664),(1861,15053083657681976754216),(1863,927827845304074318),(1865,828762946549137542),(1866,7600923328665922953231),(1867,9664438288),(1868,995410430440046736),(1870,1080949679992332315),(1871,123617129618057371784257570),(1873,1072111387911702669827462397966),(1874,1121528813870317752),(1876,4243233072146943696927),(1878,12027736552154121953286),(1879,50032946708506),(1881,96722920708922994317451296),(1884,4464621008333423632416),(1885,8855473083357954695207),(1887,13577884589029197217822),(1888,1116979577060073505),(1890,131955220652110),(1891,9150512907648506642489),(1894,1585403422101864480),(1895,1080962878159519856),(1897,62128313196576),(1898,132506721951920),(1899,868445),(1901,58034195243617188531666970),(1902,103367400792108542871592982),(1905,108203104088588605979025455),(1906,103371053648268698405306390),(1911,98967590600794),(1912,891425033308082321392344514600),(1913,10469253151),(1915,8855301933373747224606),(1920,1121502422705283248),(1923,1585317101915709472),(1924,1121502421430018193),(1928,886401642377635721902182293551),(1932,14020606473185700462652),(1933,12282216481),(1943,66498041350774506225090708),(1946,136905372475561),(1948,17044175241230),(1950,15975272211790069809183),(1952,7674638263315078406280),(1953,103366039650347),(1955,97311141625888),(1956,11806425149669288181789),(1961,100615985512583),(1964,9150620994039631102016),(1970,517964540790104090),(1972,12765664862997775466522),(1974,864791189852258327),(1979,35738154893344),(1990,391843406298734618),(1991,508942495779250208),(1992,10551893420373029634070),(1998,12322906976431189925902),(2007,1585329197348937760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546965 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1124226830308a5 0x1fc40fa8db714c2 0x1fe467187f5095a 0x1fbc3fd87ff1002) (w 0x34f438a86230112 0x4ec51c82bf002e 0x2c4a031c06300fa 0x1f4031808982b2)) (q (w 0xa9c08c804880c7 0x4ee1ce88f480fb 0xcec4ef8d431422 0xf5410988db11c2) (w 0x1f6153807d0232 0xa7421241f580c6 0x161407989cf09b2 0x22dc6f88ed30aa2))) (q (q (w 0x1ddc3948893117e 0x26f400a87750e9a 0x3ce0798c1484cf 0xa26448828901a5) (w 0x2af401d80570b8d 0xe74079828907de 0x1742a88a8b155a 0x24e437886530d16)) (q (w 0x57c3bb87370e52 0x1c69e873f002a 0x1a42079c9bd0026 0xfbc636844f09c2) (w 0x1f6c07988990f2e 0x57c49c86f10e2a 0x3ce69e873f002a 0x244c1f7803b01ed)))) (q (q (q (w 0x194c34580f31142 0x1ddc39b89390de2 0x99c4de8013002a 0x226c76b8c6c81e7) (w 0x1c544c480f301ef 0x26c2079c0151a7a 0x14fc46c8cf91afe 0x17400a80f313ca)) (q (w 0x22aa079c7770e52 0x2bf4451426795fe 0x34a144c8930f26 0x205444880d389c2) (w 0x8cc23c88228583 0x15c33086550dba 0x2e7478381cf1506 0x99c14482c107de))) (q (q (w 0x1c54329868b08da 0x1d343bb87371a7a 0x9fc1ef42338eea 0x94400289cf146e) (w 0x8cc68085fe84a3 0x464333801304a2 0x47c08e81a88467 0x2af410080b284cf)) (q (w 0x236c45f88a111c2 0x8ca059c7770e6e 0x3cc059866718d2 0x5c0fa806300ba) (w 0x111409d82568167 0x29c40a783e70402 0x3ce45b88b90aa2 0x4d42c48ad711f5))))) (q (q (q (q (w 0x6e423c85750dba 0xf9c1ce884f14ce 0x11c422084430636 0x9dc223845508b2) (w 0x3b5c0b38ddb17aa 0x20a446a88c510ee 0x1d8c32986d10396 0x1ddc39b80f30e52)) (q (w 0x4ee02e80151a7a 0x6c08687c91295 0x246c4e6893b073a 0x28a40dc80c91b4e) (w 0xaa442782f51d26 0x9dc23883df0636 0x7d615381cb00fe 0x1e2c53f86110045))) (q (q (w 0x2c9c1fa83ed08b2 0x215c70b814f0262 0x1d8c38a851114e2 0x1ddc39b87291a7a) (w 0x61c3ca40238aa2 0x7d4011856110e2 0x1cfc214805d096e 0x27845dd41879a7a)) (q (w 0xf7c10986890686 0x72c13b84711a86 0x41c1a141f5854e 0x298c119c201068a) (w 0x14440a78131053a 0x7d40118d5908f6 0x1d34214818708da 0x1ddc39b80f30eea)))) (q (q (q (w 0x8e09d805d002a 0x184409a80c51591 0x4c45938bd50692 0x21d428888570b86) (w 0x4ec01188251182 0x1cfc3b1873701e6 0x194c69e87770da2 0x8e00a862300ba)) (q (w 0x26fc6718a7d0a91 0x8c38a87370ffe 0x5469e87770276 0x5540fa8c688047) (w 0x9412940f380ba 0x178a098c55b050a 0x140c2b884790bf6 0x110c2c183e7073a))) (q (q (w 0x23142ed8a530882 0x1c4469e87630e2a 0x111c3bb87291272 0x13cc00741359bb6) (w 0x4ee0e582a91392 0x61e1cb846109e5 0xc6c3d584611405 0x72c12b8643062a)) (q (w 0x4d213fca2903eb 0x8c46a88b91dae 0x4d603180b301e6 0xa1652988f30885) (w 0x9fe153827f103d 0xaa456181871ddd 0xa120c3c1cb04fe 0x7d4371427f8aa2)))))) (q (q (q (q (q (w 0x2b4426c813b1452 0x1ddc39481b304fe 0x61e0118187054e 0x1c5445188bd04fd) (w 0x6ce3bb87291a7a 0x215c0fac44704fd 0x1ddc39480230366 0x50c29b41b3830e)) (q (w 0xa267b2880b0a66 0x215c22b847b0c62 0x1e64454851115a2 0x6cc3ff8825116e) (w 0x1a2c388874d08da 0x10a432989390eea 0x4d40c380230262 0x8e03180b301e6))) (q (q (w 0x3ce10681751451 0x3b74272820f0de9 0x22ac2278f07074a 0x20a446a88b91136) (w 0x1bc438a86530d16 0x57c49c87110e0a 0xada098cd3d0e7e 0x3b140e3896b14aa)) (q (w 0x38f469e873f096e 0x5943bb87370aa2 0x3de69e871501ee 0x3dc44c814712e5) (w 0x141207bc98902ca 0x71c14e8f190466 0x4d64488e231756 0x15c5ce801d0ca9)))) (q (q (q (w 0x73c6368d6f0a76 0x113c76983ef03c2 0x1cdc3a6815f026a 0x1cfc3b186f10e22) (w 0x4c40b2868b0e2a 0x24e43bb877501ee 0x544c486531a7a 0x109a07bc0630046)) (q (w 0x11ac2e980590836 0x207c1548ac3001e 0x1e4c2ad89a10802 0x9440e5889300d6) (w 0x366c17781f680b3 0x135455080f307fa 0x43426c87d50276 0x25ac5688447020e))) (q (q (w 0x94423e83c510ae 0x4ec39e413180b2 0x156c22384d91342 0x3b5c3cd8ddb14c2) (w 0x154421c8896826b 0x1364422413b87de 0x4d41f78ad114ce 0x11f402c813100d6)) (q (w 0x11e4056405984a2 0x208c10e80a30072 0x2af478385b90e06 0x1fd44df8cdd19c6) (w 0x1fec3ff88010ff2 0x24e43888d3d0e2a 0x792035c7770e6e 0x1b8426d84df118e))))) (q (q (q (q (w 0x228c2a88449074a 0x224c40e88b71172 0x1ddc3948d3d0e2a 0x2b63ba874d08da) (w 0x1392098c3f11121 0x22ac76e820f0982 0x22a209ac1cf11aa 0xfbc02b813b1d52)) (q (w 0x2e740e78f07026a 0x16423680ad0262 0x1c4439b874d00d6 0x1a2c38a86f10e0a) (w 0x34f449c87770eea 0x3dc2ed86230ca6 0x15e01180630166 0xe9423d83ef0ebd))) (q (q (w 0x23646fa8cf90382 0x8c02b89e50a7e 0x5c059806300ba 0x15e2898f648047) (w 0xac01489c702ad 0x19c2fe89df1a86 0x60476640598046 0x10b443740638cfe)) (q (w 0x3fc4ac88e080d7 0x176c031806b08f6 0x1c5401e89931316 0x1dd43a6846d1a7a) (w 0x18e011805900ce 0x17f44ef8ad91a85 0x22340fe406b80ce 0x564035803d06b2)))) (q (q (q (w 0x11ec48840ad80ce 0x2b42ef84e10a7a 0x564035853f007a 0x5c011806700c6) (w 0x1ae2898cde80c7 0x2b6653892314c1 0x23ac4cd877f102d 0x2ce0908123020e)) (q (w 0xf5203ec07d002d 0x1ac3eb40f79ea6 0x1ae45588a31122 0x3fe44980570fa9) (w 0x113c00a8a3d0315 0x1c44035859d01fe 0x74c58280171272 0x46c09181210e3e))) (q (q (w 0x17403380f7020e 0xe2c031802300fa 0x56011806300ba 0x55c4ef80291a85) (w 0x35a031c0670bfa 0x55c011407d89c6 0x35c0648b0881af 0x18c03e89390e0a)) (q (w 0x18e0118067007a 0x5a06bcaf70dc5 0x1f4584406380c6 0x1eda09ac0c901ef) (w 0xf403e8ca71eca 0x164031811b020e 0x16600b802300ce 0xd0c1778bbb1b7d))))))) (q (q (q (q (q (q (w 0x3cc02589b513c2 0xa9c6b2815713b2 0x8c0338059002a 0x84c50f815680c7) (w 0x5964e889d48277 0x3ddc0bacab910d9 0xd0c1a2816505f6 0x4ec02e80671806)) (q (w 0x23ec5578daa830f 0x9641a181b9068a 0x26744d0804b04ae 0x61a0d9c06700ba) (w 0x18c09d81b31ea6 0x18e011801500b2 0x4ee03382a71a85 0x2b240c3c25904a5))) (q (q (w 0x19c09d83c30367 0xbec091810700ba 0x48c090816501e6 0x8c00a805900c6) (w 0x8c02c805d0716 0x1ffc0a78800802b 0x22dc0a788b88047 0xf44c784c280b3)) (q (w 0x16602c88ba80c7 0x3ce5a88673055d 0x20043fa8abd0ff1 0x10f4403413b8ffe) (w 0x1fe465f80d482cb 0x218a0e0c8010fea 0x200a0e5c8610eb6 0x5ac43040238046)))) (q (q (q (w 0x21840d5886282d7 0x3e3401e41d390ce 0x79613e8c6883c3 0x83465b876b08cd) (w 0x8761a88c7e83fb 0x8ce3ff88490fe9 0x71c76e8ea911a9 0x2c9c3f0425180b2)) (q (w 0x2c1c43e427d9d3a 0x39a441887b28553 0x3da41f7824e856f 0x3674535424f9eca) (w 0x1c4415b824f0fb2 0xf0c32986d11272 0x1f42127c03d1602 0x21dc435886f0efe))) (q (q (w 0xcee4f685a68583 0x32407680d71439 0x12141ce806281af 0x24e438285570772) (w 0x263423d888081db 0x1c1401e884b0bbe 0x3b400a438b9272 0xdfc126894c81db)) (q (w 0xe960ac833706fa 0x28a2076c0ed002d 0xf0e2ab801509e2 0x2c8450b80b50935) (w 0x2d46538e44816b 0x3b449c8963066e 0x155c00a83a50786 0x27c42a788be816b))))) (q (q (q (q (w 0x3ddc4678ec714ee 0xe960df86530da2 0xd8a1e2ca310029 0x255415881931086) (w 0xf140dc81cd062a 0x9b43ed8ba909d2 0x1b442ab801502be 0x34f439f86530d82)) (q (w 0x24c20afcae1060a 0x22740e780770cc2 0x57c41688c91176 0x73e49c89630cd2) (w 0x2394450870d117d 0x7040df83a5039e 0x834100801514ba 0x2d41e1809501da))) (q (q (w 0xc5205ac0b5171e 0x23ea076c34f06a2 0xd5418a41cf830e 0x73c0b8836386ae) (w 0x13ec2d780ed05da 0xd0c2ab8017068a 0xcf405ac015016a 0x2b444c388ba81db)) (q (w 0x5c62708e7314c2 0x18e1ce822b00c5 0x2d4079828102e1 0x155c1dc803d0092) (w 0x274a115c0ed002a 0xbb6155800f065a 0x3b400a88cb0456 0x2c84653422b816a)))) (q (q (q (w 0xa041be8e6f0a92 0x258c15780f30586 0xccc11582ed1272 0x3b400a88cb016a) (w 0xdf413a817281e7 0xccc079815906fe 0x3b405a80151196 0x5ce086886e81e7)) (q (w 0xed41c980630579 0x266415789a11202 0x18e2ab80150772 0xaac007827702e1) (w 0xee401e84fb00c6 0x2d400a83730092 0x18e2ab80f301da 0x6fc2a4815f1cad))) (q (q (w 0xdb47638a77089e 0x1b4449c896311f6 0x57e0c38a5d0ca6 0x57a0b8c9fd05c5) (w 0x21320afc2af0362 0x2dc05784d102e2 0x194c360829d02be 0x155c00a85af0372)) (q (w 0xba40718a0c815f 0x262c01e40b785c6 0x3b407980b5015e 0x18e031893912c6) (w 0x5403181cd04ad 0x6e405b406381da 0x155c32986c10b5e 0x3cc05a829d002a)))))) (q (q (q (q (q (w 0x2be031835913ca 0x18c05781e51389 0x5c076801501e6 0xdbc4578e1e80c7) (w 0xe7c1ff805f0182 0x540138cdb08c2 0x9e0128213041a 0x17e22381050f3d)) (q (w 0x11bc74c841f0271 0x28a4013805f030a 0xb3401285f5144a 0x321c1bd82c50b36) (w 0x19fc14184670992 0x834031801513ae 0x17e1dd8484804f 0x2be12a85790909))) (q (q (w 0x4ba05ac20d190e 0x263c29740b78bbe 0x20e401e8ca7016e 0xf9c1ff8419082a) (w 0x330c1ce85ef0882 0x2d412c824d090a 0x9c109833700be 0x28a4106826908ce)) (q (w 0x5403185571466 0x3b64478854816f 0xde4079c4ff10dd 0x57c296885882bf) (w 0xe1c43540f381e6 0x1d5440d415f90de 0x18341068d3d0442 0x2dc031815f060a)))) (q (q (q (w 0x1de442b4171804e 0x73642c81878442 0x7340b88187117d 0x9405b802702be) (w 0x5cc160402580c6 0x1dfa013c7f10fa2 0x215442c87cf021a 0x21aa05bc7ef10c2)) (q (w 0x1fc443b886f1d52 0x18c044802482bf 0x5c6264867e804b 0x21f2079c34501e5) (w 0xd1405880f3039e 0x2c600a8a1902e2 0x1bba079c36304ad 0x1f4443789b70a32))) (q (q (w 0x18c058834282e7 0xb1456f40b1804a 0x18c50c828302e2 0x230a0b8c025002a) (w 0x283c4d489a11832 0x190c1cd4187802a 0x21aa0e6c0151432 0x21dc3c5886f03fe)) (q (w 0x6ce18281b2839f 0x215442c81ff0f11 0x154c0e781b310c2 0x22840ff87a08367) (w 0x154c0d988e1117e 0x297c50d80808367 0x27b43fa8781188e 0x283440388010ff2))))) (q (q (q (q (w 0xa742a981b30fe2 0x2c40128171030e 0x27ea040c0630aae 0x1d2c3648a0b136e) (w 0x38c17486b90d6e 0x2034069803c830f 0x61c069c85910b6 0x95c4d081b904b2)) (q (w 0xa740e682ab0352 0x12400a8373007a 0x1fe44f687a4830f 0x12401e81870fde) (w 0x21440718172830f 0x1adc277825282e7 0x3b4071830505ca 0x1fe44f684b28367))) (q (q (w 0x61c27a815f0366 0xa740b88081007a 0x22401280630162 0x1fe2012c01700c6) (w 0xd04012406380ae 0xfc02b87ce8103 0xfe01e893b01c6 0xfe44d285050bbd)) (q (w 0x1d4c07186830d0a 0x15c069886680af 0x1b7a02bc03d194e 0xdcc1dc880f03c2) (w 0x41c08e811f0aae 0x170c28c80968113 0x3e34431886110b2 0xf404484b100c6)))) (q (q (q (w 0x41c00a80490772 0x2262ab8081004a 0x24e44b182811d99 0x47408f89988163) (w 0x51416040d3802a 0x96405880d30962 0x239c01e8a0f04a6 0x2040128107002a)) (q (w 0x24e438886690aae 0x34c3e340b18112 0x292c01e877f141e 0x2c440087f90fea) (w 0x155c04489390e22 0x2260128107002a 0x29d2058c08104a5 0x15c65389ed141a))) (q (q (w 0x17744d48267007a 0x124058828304f2 0x224012810706e6 0x1262ab80150102) (w 0x22fc450877f0fcd 0x2dc1608ae111c2 0x47c1b989a680af 0x9641418057023a)) (q (w 0x5404480490162 0x1260408025020e 0x541b980d30b89 0x9601280490102) (w 0x9433f855318d1 0x5c040804902b2 0x27ac47c8370804b 0x12600a80250aae)))))))) (q (q (q (q (q (q (q (w 0x23fc26189471161 0xdb436486cd0dfe 0xe5463480b504b2 0x28440648c8b05f6) (w 0x1e441ce80291442 0x15f449783df0b06 0x83410985571502 0x1240ea809900ba)) (q (w 0x9435d8015004a 0x387a012c017002a 0x18e431f82d50942 0x1aac31b40298556) (w 0x2bc01482cd01f2 0x119c19b8f010556 0x9402f820d13fe 0x1222014c557002a))) (q (q (w 0xaac16b80b90c36 0x18cc05582d68093 0x15e15584d509ae 0xb5413788090c75) (w 0x167c02b8049017e 0x155c4ff84670af6 0x540128337041a 0x2dd426380b880af)) (q (w 0x15e431c863f05aa 0x27fc23382ab00ae 0x83400a80250aae 0x18cc59480f880af) (w 0x27fc233861b0af6 0x9410680150aae 0x15e4484863e80bf 0x15c05382d700be)))) (q (q (q (w 0x27fc23383370556 0x9410680150aae 0x3cf407640578052 0x135202fc1c10ca6) (w 0x293a040c57b0c6a 0x121c040857902f6 0x2f12040cd290172 0x2b02044c57b0c6a)) (q (w 0xf404080890af2 0x15c17d82cd00be 0xaac10982010372 0x27fc23383371e02) (w 0x9410680150aae 0xa651482550052 0x12605e80f90091 0x1104457866d07fd))) (q (q (w 0x240407c80cd0172 0xaac05e80490646 0x2d0c45c4049866e 0x18ec305827d021a) (w 0x1d8c74e884b09b2 0x24e469e803f0e0a 0x1f1a02bcca7007a 0x17e21187f11366)) (q (w 0xbec1918ac902e5 0x27fc233805f00ae 0x12401e820d0aae 0x119c51482ab0426) (w 0xe7412c820d13fe 0x187c2ab824d0b02 0x12600a8029004a 0x50c17283010a85))))) (q (q (q (q (w 0x208c3008e6f0346 0x10dc21a85110e3a 0x35463c85cb00ee 0x227445d83ef0632) (w 0x311441688c911ba 0x1bc4360873f037e 0x194c69e81c10cd2 0x12412c82011272)) (q (w 0x15f42c08583073a 0x119c1588029049a 0x54012855713fe 0x38cc45d4029841a) (w 0x38c471847b1172 0x34f40e0873f01da 0xf412c8583073a 0x283c512857d0b02))) (q (q (w 0x80400a81d71466 0x7f45c740498aae 0x94024802902b2 0xf401f80628053) (w 0xa61a080288093 0x1f7202bc0f510e5 0x3b3c6e48eef12ae 0x31fc1a280f30452)) (q (w 0x54014855709f6 0x1041db80c080c7 0x18ec2bc844505e6 0xd0c60782c30c72) (w 0x155c5b984fb01e6 0x20fc31d404184ae 0xa041a18c0f0c72 0x1de12b834f0646)))) (q (q (q (w 0xb4425a84d90d9d 0x13642aa4081868a 0x2041a182c7096a 0x148c653805f02e6) (w 0xed44c7861b007a 0x96402080770536 0x18c0d881a91342 0x155c27d8057091e)) (q (w 0x1060148015004a 0xd0c65889f314f1 0xeec184800f06ae 0x1de13a825280c7) (w 0x21844288a970f11 0x34f44a1873f10c6 0x3ac3c040818ca6 0x200c57788010ff2))) (q (q (w 0x4e46208c3a8113 0x1dc0448081045e 0x3cc1a1829d04ee 0x2a401e855709f6) (w 0x13ec00780f30686 0x5401280630aae 0x18e020800b0052 0x181c03bcca70ec9)) (q (w 0x2a7c4254081802a 0x24e4564870505f6 0x95c4ef839d0af2 0x96413a805f02e6) (w 0x20401e800b04a6 0xa42ab84fb001e 0x1040318015004a 0x18e03b863a80bf)))))) (q (q (q (q (q (w 0xd0c1aa82cb05a6 0x94020805f0556 0x3d1c4b740418052 0xd5c1a98499001a) (w 0x298202fcc7f068a 0x16c03bc1390a16 0x94268831309b2 0x7a4076405b86ae)) (q (w 0xe407281128103 0x1fbc0e08a4b05d2 0x1c4436080810fd2 0x322c0dc89390ca6) (w 0x27cc054805b007a 0xd5c1a18cb1053a 0x13ec02f8095001e 0xa400a81270aae))) (q (q (w 0x344d3405b8082 0x8a41ae405f86a2 0x8a4007405f80be 0x13642a3400f80be) (w 0xd0c65889f309a2 0x13ec02d8ca7001e 0x258c01480150aae 0x3c1a1405f9272)) (q (w 0x542ab84fb00b6 0xe43a4400f8052 0x25407281c11496 0xa7415782e90102) (w 0x6e418a8217001e 0x1c44360803d1916 0x2dc49c865300be 0x5402d855709f6)))) (q (q (q (w 0x1da007c0410052 0xd0c0cd831300a6 0x14e012863b09b2 0x322c0dc898f05d1) (w 0x213432986c100a6 0xb1c16482c30c76 0xd541a1829d0556 0x3c2ab8015004a)) (q (w 0x17a2029c0410052 0xb2c169863b09b2 0xb24161806280b7 0x3c029805b0686) (w 0x3e01480250082 0x3c08e811f134d 0x14e5d180568083 0xcfc024803f0f8d))) (q (q (w 0x41c00a804100a6 0x323c555403f801e 0x1b7c39e852b07de 0x47c4b68e8f032e) (w 0x1060838015023a 0x14e42e187830189 0x2b2473489b905fa 0x9d4028802711f6)) (q (w 0x85c129827704b2 0x34f439f86530da2 0x1f1c28c8702804f 0x1c4401380498ff2) (w 0x10409280b71272 0x188c2b6855709f6 0x3c01f8107002a 0x38d2013c0250052))))) (q (q (q (q (w 0x41c6538ddb12d6 0x1c440248753007a 0x41c05b89390cd2 0x3c01f802704ce) (w 0x2c4413b85dc801f 0xa41b9800f004a 0x32dc5c74027802a 0x3c013802502b2)) (q (w 0x5c00a802906e6 0x333432184a6801f 0x9e00a85570eae 0xa616482c31a95) (w 0x18f401e8d4f025d 0xfc6a9831e807f 0xa41a1810704ce 0x96409b855b09b2))) (q (q (w 0x6c45dd8c87057e 0x1d5c1ce81d7004e 0x16642ab8bb31986 0x54012800f002e) (w 0x213c18d81f6801f 0x54012800f03aa 0x55c1148cb0801f 0x8341b981a6804b)) (q (w 0x3c0908123002a 0x3740d8820d004a 0x5c00a800f00ce 0x37410686ba804b) (w 0x54012800f00ce 0x397445f400f802e 0x23443d8a60802b 0x126c0ac8183194e)))) (q (q (q (w 0x2292012c201066e 0xd6c1258069163e 0x258c011808d130a 0x25d469e87631272) (w 0x126c0ac80590eee 0x8040078025066e 0x9e4c28770804b 0x1a9446a85c30b75)) (q (w 0xa60e38e8100f6 0x80400781cb0046 0x182c13e4025804a 0x2b543288733021a) (w 0x34ca01fcd3d0ec6 0x136401f803d14ca 0x72c0c18ca714c2 0x56402c89390cd2))) (q (q (w 0x22940a78964807f 0x134013824b1892 0x1ddc4ba893912c6 0xcdc0168159007e) (w 0x9400782010046 0x8040e580230052 0x1d740464025801e 0x6ac0bb88b88053)) (q (w 0x236c0b187a0805b 0xd4c00a403f900e 0xb41b388ba8083 0xd141a984b10082) (w 0x1862020c9390cd2 0x329c5a540498306 0x2b4c0248015011a 0x19a40208343053a))))))) (q (q (q (q (q (q (w 0x1d3469e87631272 0xb401f40158eea 0x1060ae879c805b 0xb440188a51176) (w 0xd141a981d30962 0xf5a016c9390cd2 0xf426884d915a2 0x34f439f823913ca)) (q (w 0xfc6c74049801e 0x27cc56980490c1a 0xb41a18cb1053a 0x1dd43a68025002a) (w 0xd140144015801e 0x1b143f1402d86a6 0xb440188631d3a 0x2b741cd402d86a6))) (q (q (w 0xa341bd403f9e12 0x37645494049864a 0x1463ba896705c6 0xf743088a550031) (w 0x1d8c39f85c3164e 0x218c3bb87371a7a 0x217c3f788590f9e 0x5640268ca700a2)) (q (w 0xa1c5738dfb05f6 0x294401f80490736 0x19a40168343053a 0x1d3469e87631272) (w 0x1d8c01440198eea 0xa61a983451a7a 0x229445d80410fc5 0x19a41a980291006)))) (q (q (q (w 0x7e46df40299272 0x18e2016c32506f6 0x148425485ab0c42 0x994431403f9e5e) (w 0xd6442c878910c2 0xfe01f82fb00a2 0x220c1be82fb00a1 0x24e44b18ca7030a)) (q (w 0xb41cd803f1812 0xd0c63f829d0152 0x9400a80190052 0x1e443c4015801e) (w 0x3aec53b8dea8033 0x38c58340259006 0x24e438287f110fa 0x532014c35913ca))) (q (q (w 0x1dc43ff8c97027e 0x31ec12389331bca 0x27943bb897504c6 0x554236802906b2) (w 0xa60078a870e96 0x6475c814f10e9 0xe241ad80230396 0xa453b823a805b)) (q (w 0x8c01689e501c6 0x80400a800f0396 0x273434e81488053 0x21447888876807f) (w 0x29ca020c87510fa 0x1ca4020404983da 0x14e00780518eee 0xb42e180490ced))))) (q (q (q (q (w 0x31fc03a80950712 0xd1415c84070fe6 0xdd47c78263153a 0x4cc39f897500a6) (w 0x3c69e87770ca6 0x4cc00c8029002a 0x92014c00f002a 0x1263ba896700a2)) (q (w 0x26c2028ca0d0b51 0x170c131897919a2 0xe2469e873f001e 0xd64012804900a2) (w 0x1d544b3802913ca 0x540078d3d0eea 0xa7c37e8496804b 0x242c33b866103e6))) (q (q (w 0x26043a280df01c6 0x246c2c38589040e 0x76c40981c3029e 0x21d4408887110ee) (w 0x2352014c7770e52 0x25463f4049954e 0x70c499878d0402 0xd1417e80750092)) (q (w 0x2a7413684070fe6 0xa41318e851f1e 0x34f439f86c90ca6 0x3492028c77712ea) (w 0x29c4121891b0c4a 0x72c43086591cf2 0x216c42f88511966 0x1d2c39a8051101a)))) (q (q (q (w 0x14669e873f150e 0xf9c029c43f0fe9 0x29c41ce84470856 0x70c4df891b1cf2) (w 0x1ffc3f788010fe2 0x34f439a873f00a2 0xb8a028c623150e 0x149202bc29f05fa)) (q (w 0x1c0446e8ab1156e 0x1ca44b3805700b7 0x21e43bb877512ea 0x232443188d71d76) (w 0x540078051105a 0x25f2012c0250c46 0x246c2c482e90756 0x21dc0ed81c3029e))) (q (q (w 0x5b4028c87510e2 0xd644f2800f01c6 0x1dd44b387770e52 0x545c7802480bf) (w 0x965c189cc802b 0x97444f855f0ced 0x260c01f874501be 0x1d3449c8669139a)) (q (w 0x6443ba896700ae 0x90c11e83a080c7 0x19a445a803e80cf 0xfe3bb89751272) (w 0x2b845eb87cb05cd 0x3b1c44a881500ae 0x1ec3ba896718e2 0xf4c36a407780de)))))) (q (q (q (q (q (w 0x1d54467862d0c5e 0xb8a03cc3050d92 0x68a040c29f05fe 0x3b8c32f858d0abe) (w 0x37c10382050aa2 0x22d4352803f0e8a 0x1ddc3948975139a 0x259c0e180810e9a)) (q (w 0x11a409640898eea 0xe5c3c28099888e 0x24e44b1895f08ca 0x9c2053c7770e52) (w 0x1b2c6248223102a 0x1544150858d0cee 0x29c44d8991112a 0x22403a807b00d2))) (q (q (w 0x259c3bb87290102 0x3c0e187750e9a 0x81c3308e4a814f 0x1a943a280df03d6) (w 0x1dd43a689cd1306 0x1ddc39481c30ae6 0x228471887a08153 0x160c054807b00d2)) (q (w 0x20d448988e10ae6 0x1ca42ed81c3014e 0x120a053c00f0eee 0x1cac39786f70e3a) (w 0x311c24983d30b26 0xb7c1708a5f0c5a 0x183469e87550376 0x7ac31640ab81be)))) (q (q (q (w 0x9241258677060e 0x37c057c0ab0102 0x273454681490e8a 0x34f43aa89390cd2) (w 0x1d344b3877712ea 0x235446088250eea 0x1dec22040b18c1a 0x22643cc846508d2)) (q (w 0x236c058807b00d2 0x29e2ed800f014e 0x204c6d586471215 0x2d62af862c8163) (w 0x1d14058830511a6 0x1ddc3948d3d0eaa 0x18340e187750e9a 0x224037807b00ea))) (q (q (w 0x1d0c4b48daa8163 0x64c05840b9860a 0x1dc05c82e705c6 0x1dd44b3808900d2) (w 0x4f445040b18386 0x2a43d0839d00f6 0x244c4708169140e 0x2c4468883510fa)) (q (w 0x2c63bb87290bb6 0x1834570825d00f1 0x209446088db10ea 0x34f42ed80a70162) (w 0x3b541a140a7801e 0x172c01b832a817b 0x1a9436583190036 0x18a425585f6806f))))) (q (q (q (q (w 0x844c182e704b2 0xa8401b8677003a 0x281c30280810b06 0x26fc0e18ee30b1a) (w 0x1ffc4f688071002 0x1ca405387e90ff6 0x1dd43a689670eee 0x103c4fb40a7801e)) (q (w 0x20ec15a8a050c9a 0x8448d40bf814a 0x5240ef80bf038a 0x1d8c49c8669139a) (w 0x191c3ba874d0c0a 0x34f43aa87770e52 0xad43d88a04817f 0x1d4037883b0cc2))) (q (q (w 0x181432380a5017e 0x32cc4338d8f10c2 0x216c42f87ef156a 0x1ca43a680a7101a) (w 0x34f43bb87750eaa 0x295a060c015001e 0xbec071803d0626 0x259c0e182e305d2)) (q (w 0x37aa066c00f0eea 0x38bc1e683ad03da 0x34e0e18a070ae6 0x13546c1839d1715) (w 0x38c01e831309a2 0x35600781c30192 0x238c2c185450079 0x3763bb87290aea)))) (q (q (q (w 0x1a444c8e7d0f31 0x154405440eb80f6 0x1ddc4ba88b5007e 0x1e6c4b480dc807f) (w 0x1b9406985510c02 0xbec3dd86610e5e 0x33417381930542 0x176c4af839701aa)) (q (w 0x259c3bb87290c46 0x1ec03a81c30eea 0x2a6007806900de 0x78c01bc677006d) (w 0xb9c17480a10566 0x246c1e6827b1276 0x225440a85511dc6 0x1ec03780a91136))) (q (q (w 0x176c0e1803f00ea 0x259c3bb87290c46 0x94066c00f0eea 0x23c00383e481ab) (w 0x8d4061823718fe 0x11a41458a530bea 0x3ac44c87991bc2 0x33406a807b00d2)) (q (w 0x8142cb408f801e 0x30e4c186a503d6 0x1ca413f84470959 0x3563ff88010eee) (w 0x3543fa842f0959 0x281c1e687ed0186 0x1ffc40089bf1dc6 0x1d3404787e90ff6))))))))) (q (q (q (q (q (q (q (q (w 0x3c3bb87750e52 0x5406086230bb6 0x17041a2834c811f 0xc94537837b0c82) (w 0x13f442c40dd90a6 0x18145c082b50c9e 0x216c10b81bd0c26 0x1dd43a68d3d0ec6)) (q (w 0x9643f9885081d7 0x21747308d1501ba 0x37642d880d0bb6 0xf340f586611d15) (w 0x246c44f82490042 0x3cc07580dc81e7 0x27340a4874503be 0x213440686230bb6))) (q (q (w 0x1d8c49c86690ca6 0x1d343bb89751a7a 0x2184659885f0eea 0x3ae234827e81bb) (w 0x37407acd2514b2 0x1fbc3bb872910c2 0x3c060808f10be 0x21c4139408f802a)) (q (w 0x1a941b281e70432 0x25e443a40c19306 0x319c03f80c081bb 0x176c4c182590702) (w 0x38ba060c2fb02b2 0x3b1c2a880b903c6 0x377205cc5db13e2 0x31541c08293051e)))) (q (q (q (w 0x248405480b881f3 0x1a43dd872f01f2 0xa8414f80c100f6 0xb9c17482fb0326) (w 0xd6407181590386 0x259c3bb872913ca 0x291a054c00f0eea 0xe043de88db05f6)) (q (w 0x2c3c6f0828f1c3a 0x34f43aa80a901ba 0x23c4f28159002a 0x2e6682843a8153) (w 0x285417384bd14bd 0x70c48d877512ce 0x110c2348c6881f3 0x160c3fa839d0172))) (q (q (w 0x200477185351236 0x1ffc0e187770e52 0x5644f283590152 0x5600a800f011e) (w 0x1f12047c14f0119 0xba4068808d0086 0x23c1008343053a 0x1dd44b387770e52)) (q (w 0xda047c1c3069e 0x2242c682a100ea 0x239438088dd15a6 0xac4047882d1192) (w 0x1dd43a687770e52 0x170c3f280588113 0x22da02cc8d711aa 0x68c32e87cb0c3a))))) (q (q (q (q (w 0x97c02c8205040e 0x235c46a88db0b86 0xac404488251182 0x34f439f89390cd2) (w 0x246c49f806480b3 0x3c0412c81c31306 0x21a43fe4065869e 0x36bc4ae80330212)) (q (w 0x1ef43ef8787042a 0x19441288c111ae 0x279c0458183009a 0x16465b8f0104b2) (w 0x24e43348d3d069e 0x1361e6890a8067 0x16244a0890b1301 0x1dd43a687370052))) (q (q (w 0xf342af82070322 0x246c3bb87291dc6 0xb400c80598386 0x1bc5e440198712) (w 0x18c203821b00b2 0x24d454e830118f6 0x1b2401482631d0a 0x1cdc4ba8d3d0e7e)) (q (w 0x70c3ba874d0eee 0x232402d8878805b 0x64311802d105a 0x1ca44ba82b10386) (w 0xc1402440198eee 0x21d41318e85126a 0xcc00c882511ae 0x6669e873f0d92)))) (q (q (q (w 0x3c044f3808b00c9 0x1822019c34f196e 0x19dc15082e9013e 0x98c63d89830036) (w 0x162440380330fe2 0x26fc0e18ee30086 0x1fec3ff88031002 0x1ca44ba82b10032)) (q (w 0x1dd43a689670eee 0x181431d8d8e8033 0xd0c14e82c90586 0x1d341a781cb0402) (w 0xce659884d0eea 0x111c1f38e671235 0x72c73c8a7100ce 0xcc42886591a4a))) (q (q (w 0x1fbc4318cb310c2 0x64406885b10be 0x1ddc329873f0e6e 0x6600a800f1a7a) (w 0x91a019c1c31891 0x222202cc77712ea 0x335c564405b81b2 0x1961a78f0080c7)) (q (w 0x81410381bb1249 0x25d402c8249139a 0xa4c03240678eee 0x21d42ec8ac88113) (w 0x19c03487990112 0x230441282b1001e 0x90402d87ba80cf 0x19443a8bdb004a)))))) (q (q (q (q (q (w 0xac4053806704b2 0x1dd44b38019002a 0x1ffc4608825001e 0xdac43b402591aa) (w 0x1e6c10580890436 0x1b9439880d30aa2 0x1a432d86610d36 0x176c02d807500f6)) (q (w 0xd40c886230386 0x22403187f080cf 0x260c03380d518b6 0x34f436480150066) (w 0x1dd44b387770e52 0x64053800f004a 0x21dc075878a8113 0x1c942b9408b98e2))) (q (q (w 0x22c12e825b12b6 0xfc03a806f00d2 0x176c15881b100b6 0x1dd44b387770e52) (w 0x393201fc2590386 0x26fc3f8825d04b6 0x19401f87e90ff6 0x29c311808904b2)) (q (w 0x642ed80150562 0x940e187770e52 0x1d140de4025801e 0x9244e68207040a) (w 0x1d343bb897500b2 0x1ca407a40898eea 0x23e43087ef0eee 0x3cc428825b0379)))) (q (q (q (w 0x176c158862300ca 0x29e12c885b101a 0x219c55a8d8f017d 0x2243a281df014e) (w 0xac404789cd0292 0x1ddc4ba89390cd2 0x216c40687750e9a 0x218465987ef10be)) (q (w 0x540078019004a 0x29341498d528033 0x19dc29f402582b2 0x16c03a808b0602) (w 0x70c01989831bd6 0x279463380dd00fe 0x11b44b387770e52 0x55400787750e9a))) (q (q (w 0x201c5dd834280ff 0x3e4509829d0b06 0x200411988411dc6 0x1d34012807f0ffe) (w 0x3c3bb87750e52 0x55400a82b10362 0x1fe00c835913ca 0x21dc060801d006d)) (q (w 0x64c43888131b56 0x16c174836503ce 0x38c06e81c31bd6 0x3c3ba896713ca) (w 0x2ac407c85d6803b 0x20044df87f10386 0x743f487fb0ffe 0x1ddc4ba8729004a))))) (q (q (q (q (w 0x54158800f00fe 0x176c00c835913ca 0x961a7849c803b 0x8c0718a1304a1) (w 0x960d880250402 0x7449c870511b2 0x5640aa89e506b2 0xde00780150032)) (q (w 0x24e4382802500bd 0x540ac815513ca 0x3c00e801906b2 0x1624150832a80b7) (w 0x3afc4208ab10036 0x11b402d88010fe2 0x260c0c880350b5a 0x34f439f82b10066))) (q (q (w 0x1dd43a6877712ea 0x7449c8705004a 0x5640aa89e506b2 0xdc00780150032) (w 0xd940288878806b 0xd644f280e31bd6 0x1dd44b387770e52 0xdc0e180351dee)) (q (w 0x5540ac8015004a 0x1c1400c835913ca 0x56007801d1272 0x6672c8dfb1b99) (w 0x1e3200ec60d00f1 0x9613682fd05be 0xd60838b831275 0x1e0c3d0858b1215)))) (q (q (q (w 0x2342348ee31236 0xde23281c30f0a 0xdc066831309f1 0x1ddc394895f072e) (w 0x15ca01bc00f0386 0x20b43808a07009a 0x16e0e187770e52 0x246c2c387a71215)) (q (w 0x70c068808d1dc6 0x1ddc394803700b6 0x1bc49d8b530412 0x19a43a9803d0292) (w 0x5401a81071272 0x13448d4037801e 0xdc44d88151dc6 0x1ddc39480350386))) (q (q (w 0x524037893b0412 0x5408389390cd2 0x19c0194037801e 0x2c431180cd007e) (w 0x1ddc3948d3d0d92 0xdc01a814912ce 0x1dd408389390cd2 0xb2019c015001e)) (q (w 0xcc02d802900ae 0x1bc01b80350386 0x41c104893b0292 0x1cdc49c8669002a) (w 0x1dd43a689670eee 0xa8433b4029801e 0x30c306858d0c0a 0x1dd43a687ed0d4a))))))) (q (q (q (q (q (q (w 0x3b8c0e1891b079a 0x28fa016c7770e52 0xe74019c4450826 0xd60e188011236) (w 0x260c2f087690a91 0x246c1e6893912c6 0x8c10281a30386 0x1d344df87ed0ff6)) (q (w 0x200c2c487e90eea 0x1ddc39488011dc6 0x8e00780290ffe 0xa43ff80350029) (w 0x2e943e34035801e 0xb462c842f020a 0xea43fd87e90bb6 0xde00781c31236))) (q (q (w 0xdc40184eb0045 0x1ddc39b80350fea 0x70c400891b137e 0x8e00780290ffe) (w 0xb450a802105cd 0x1fec3f489670186 0xf343ba874d0fda 0x1ca477181c31236)) (q (w 0x8fc031402d8eee 0xcc3fa84310b7e 0x26fc39b85db005a 0x200448d839d0eee) (w 0xb63f887ff0386 0xf9c218844700a5 0x98c5388e791306 0x8c3f8802d1006)))) (q (q (q (w 0x26fc0e1891b073a 0x5401487ff1002 0x1ddc39b8d3d0e7e 0x24f44084023801e) (w 0x312c2bb40298322 0x90c11f85e707ce 0x218c0e585c314e2 0x1dd43938d3d0e7e)) (q (w 0x217c6598a870e6a 0x11a4142402d90c2 0x5243c48855005a 0x1fbc42f8b530412) (w 0x1a2c39380231966 0x5408386530eea 0x947424023801e 0x21ac44e80c7126a))) (q (q (w 0x36401e8377112a 0x1d449d87530192 0x1a2c69e86c900f6 0x96329866b0052) (w 0x68a016c61f0771 0x183a019c72f033e 0x194c345893b0ea6 0x1dc1208ae0806b)) (q (w 0xde03d886b1142 0xf201fc5290491 0x3ab4632404d910a 0x1b5c3dd847f16da) (w 0x1cfc01484070066 0xc0417e87050cd6 0x3a1449c86531a7a 0xce03a82631f1e))))) (q (q (q (q (w 0x2d400e40539d72 0x7202bc3050c1a 0x1fa43f8816504ba 0x764038d3d0ff6) (w 0x16e01e82910f65 0x5243e081470f6d 0x273406889390cd2 0x17e4e680d10f66)) (q (w 0x1ff200cccb70031 0x1e1c0858ba508aa 0x60c3d987d51512 0x3b145548c710032) (w 0x1ec5c68895102a 0x15b402f8c5b00ea 0x3c49c86690046 0x51c01d87d280bf))) (q (q (w 0x24e43788669036e 0x364329866b116a 0x19a40a489cd01be 0x2ba01dc00f1272) (w 0x232446e88e51b0a 0x34f43aa86c10076 0x194c33588b50ada 0x2a344e680df01b2)) (q (w 0x3c49c86690292 0xee4e680d10f66 0x22847628bab012d 0x8c02f803b00f6) (w 0x1834057403b801e 0x1b0443e887710e2 0x19ac45a8d3d0eaa 0x17e06f80d90ca6)))) (q (q (q (w 0x2732031c6770495 0xfc12e80571446 0x273469e87550ada 0x194c335800f116a) (w 0x15e26c870e807f 0x22fc72b83ef14c2 0xb74528867680cf 0x18b41258081060e)) (q (w 0x234033860d0156 0x17c4eb89a30b06 0x1d54360856d007e 0x176c3ba874d1a7a) (w 0x3c45a814913de 0x36406486530cd6 0x2a3401e89cd01be 0xfe2ab89390cd2))) (q (q (w 0x226c65480af1141 0x36406f803f112a 0x27345468149116a 0x19ac49c86690ada) (w 0x34f43aa86530d82 0x3c2ab89ef0bb6 0x43428c8650807f 0x160c315889309b2)) (q (w 0x16c69e87551346 0x32a445089d70faa 0x316c03d8037020a 0x8c01d89ef007e) (w 0x2eba01bc00f0aae 0x200c49c86f119ba 0x18b201dc0370fea 0x275c4d185831402)))))) (q (q (q (q (q (w 0x27bc00e89ed100e 0x8c2b6803b0bb6 0x3c69e87550aae 0xdc4c4403b806e) (w 0x28245f88ba4807f 0x4143e38d3d0ec6 0x27bc00e89ed0526 0xec62d803f0bb6)) (q (w 0x15b40078557006e 0xb4026401d8046 0x18c443740378aae 0x19ac01486230066) (w 0xaa2019c00f0ca6 0xcc02989390e0a 0x22ea019c00f0852 0x11ec53d403b8c62))) (q (q (w 0x229430a88bb1376 0x9401e81430066 0x3c01b8557005a 0x96011801d0ada) (w 0x2441d78d3f0705 0xe2c2ef83cb0972 0xf43ba874d0aaa 0x111c11f81028067)) (q (w 0x1cfc2e1892b0bca 0x20b401d403f9a7a 0x37044d18583007e 0xca01dc4290ada) (w 0x1d403784290ada 0xd40a1808d0076 0xdc2ab802d007a 0x3c011801d004a)))) (q (q (q (w 0x38c2148032804b 0x273403a806f007a 0x38c01289ef0ada 0x742ab84a5007a) (w 0x3f2012c00f0046 0x1fe423d89390e0a 0x742ab84a50fee 0x7600780250046)) (q (w 0xf469083e91f5d 0x2134431885901da 0xc34269402590aa 0xb632986d10be2) (w 0x216405b867b0841 0x24c4016885113ae 0x219c692885b101a 0x24e44b187ef0412))) (q (q (w 0x9442a855713de 0x1fbc011800f1a4a 0x210c4824025803a 0x29cc22c8aa70b22) (w 0x98c73c89351d0a 0x194c368893912c6 0xb62e18d3d0e7e 0x11ec31884550511)) (q (w 0x216442b8ad10a22 0x216c40687ef0ada 0x24e438886690852 0x2134303803d10c6) (w 0x74011802510c2 0x39cc1e889048067 0x363c433803d131a 0x2b1c69e87150eaa))))) (q (q (q (q (w 0x9430380330bb6 0x8c2b6801d109a 0x32435e401d801e 0x113c2ca8ed30d1e) (w 0xc840e8884e8047 0x194c4668594804b 0xd6131803380f6 0xde43c802310d5)) (q (w 0x24c201dcad70a39 0x21b201fc30d09a6 0x21e44358c71054a 0x8e4358023009b) (w 0x13641f48faf10dd 0x21dc67485c30762 0x1ec2b6805d1022 0x132029c035096e))) (q (q (w 0x14e02e8053006a 0x3e3c742873f154d 0x31c44d805b9a7a 0x15b4029881510d6) (w 0x188c007801d00ba 0xde01b804c80a7 0x2b5c5a186110db9 0x1c9c22c81e31086)) (q (w 0x3a1441985511b5e 0x226c69e87751f1e 0xd444c8895102a 0x174029803704c6) (w 0x210a01bc00f003a 0x3a143ed8b430622 0x2284654889b1f1e 0x8c01a8895102a)))) (q (q (q (w 0x3c00e803700ba 0x20ac3fe87c08047 0x22ea01ac4491192 0x2b5c33186131c72) (w 0x2324390876d006a 0x21e412e825b105a 0x1c7201bc00f00ba 0x1bb445d84370042)) (q (w 0x2b5c5ed80350e2a 0xda40a58149068e 0x232401b86d10d16 0x21e412e889d105a) (w 0x52a01bc00f00ba 0x2f6c390868b0196 0xc43e0830b0da6 0x213c52d81d90df6))) (q (q (w 0x96c12e803705f6 0x227441688c9001e 0x1f0201bc05d10f2 0xdac1b68ad7061e) (w 0x1c8401a86a10d92 0x232400780370742 0x17443c889d105a 0x227418e88ac806b)) (q (w 0x77c1c2851c806f 0x273410487c112c6 0xd43808939121e 0x227441688c9001e) (w 0x258c01f403591ba 0x194c49c845f0da2 0x21e401b803511ca 0x23244168b8d113a)))))))) (q (q (w 0x3c00e805d0046 0xd646f886c8047 0xde345888b1d45 0x16a01fc0bf1701) (w 0x3832026c7e90c46 0x3c02e87f104c6 0x8c3fa88031002 0x211c3534023803a)) (q (w 0x316c1a18249020e 0x102c12c828b044e 0x36fc73582ef05d6 0xca40dc887f094e) (w 0x16644a280251766 0x3c011801d0aae 0xa7 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1805962143481282566),(4,117661637206151),(6,98967590600843),(7,46),(8,657604719695413264),(10,1035927980457803891),(11,114),(12,9187406396344205713486),(13,517972787932028935),(14,100066162270240),(17,1080977170870722592),(18,136904701305001),(19,871582331692406599486032633888),(20,1360219041746509859),(22,2292177235212343970121558536765472),(25,55311271125693298064490527),(26,7896071189862663053326),(27,1072111384775679615552410869774),(29,58488060251114161770824137917870637081),(30,14362787926),(31,11053899732084137392468698866683282106958414602254),(32,7261716725887102557673309623287855),(33,108203325485551235583762470),(34,14161666199),(36,61149153057454735384096570442124754978),(37,136901480046743),(38,41375426269329674915657163278515437598),(39,936862535705043083),(40,3992255378891163058134755708571472623516901398),(41,75264155594601112313004063),(42,136901480046764),(43,532359555005559852862892752910),(44,26391433527310),(45,2434168959229608050058531740860448),(46,1581239),(48,968374535870005312),(49,50180527306311890557759231846288310278),(50,136902151151792),(53,12766110782587434352666),(56,32704556089745844000011707178544847674259743891494),(57,614090803521155609590000640032),(62,8486430115492908425241),(65,968359138142978079),(67,3689641567411534798874),(69,59487841347506197263693383551112314895),(70,1581162),(73,1080981572138246225),(75,66528171884636),(76,12987593310314577526800),(86,136353804419104),(89,927828944815702123),(93,12987588777573664620576),(94,8892375576509901258906),(98,61146921975065661993044060364001869858),(107,6937153599133374494556157409050739),(121,27587181605881204564528582821091183470666145972234),(123,103371644007166287345803286),(125,569507429583138232027809628207),(127,7600761183137962770458),(130,132504104444049),(139,100615985537171),(140,126456119214201),(150,1585346239040585744),(152,963883576062492703),(154,103371644007166289761951831),(157,109416273105226239079432222),(158,132505044304017),(160,846809019775171640059864023071),(164,1288047087694594062),(167,517976086736068650),(170,1761313),(173,963875877668773911),(175,7600923336365927227456),(176,6641602578040927518753),(179,864770300876505120),(181,109416273105239433219063850),(186,117660629598240),(190,106114684551325),(196,69520835506133846121111594),(198,80273610948643),(204,94018043199622),(205,98416089710726),(206,9187564043220945027206),(210,92918531571846),(211,95117554827398),(212,99515601338502),(215,1116992770864250967),(218,106394327382983651711434784),(219,62127708831773),(222,255045873156951779398740230154),(223,1080977172480835616),(228,10847144912192706764806),(238,1035920284480225327),(239,58830448975883),(241,1612345298024603689),(247,2454456318477427859907135211257862),(248,1044962119559594031),(250,108207753118461191105863761),(253,75263749811297729922900116),(257,2028466289331000243447085521903638),(260,355810211233259546),(261,1342130966025822218),(263,856757880895007686586643243027),(270,58337386221991740048621714),(271,36574175471428931785343009),(274,2434168957717639181860742751338528),(280,1121528813870252205),(285,72544035498868365467181078),(290,15052993574142812094489),(295,7018243623467056189062014541496346),(309,11806461178465904492561),(311,14228750536),(328,544998782669348889),(330,8855234387083904811055),(331,8486430078657456955414),(332,864778550032515136),(337,1378131176279400466),(339,13893034119),(347,7600761162795521073184),(349,118211393020039),(350,9150666051479267770566),(359,55497297290311987246705503494408912910),(365,9187347831406972903454),(379,517963990832963606),(390,1441218405574549536),(393,136903762043084),(395,123616908054458805644247046),(396,58830449360938),(398,8855148787351144816719),(404,9187564043226314358990),(407,1116993322700849286),(408,193519885615136),(410,1342132619454013450),(412,827016490278240978391219429393),(413,9150620975343369338910),(428,12214255649),(442,614090802119094909275252056096),(451,864777995981283392),(453,74961296842312557837991967),(455,297135835857889432578000748568),(460,59489240974911546821687636308655530022),(470,12027664488512367419398),(483,12885172248),(484,299616249887962148147464618016),(490,1117019163707261062),(492,1121514518809747640),(493,136903694803081),(496,126034796857422979273547858),(497,131952066846832),(507,12175256455500821782538),(508,8539508526081454214167449569779734),(510,136903359135890),(513,4117670857264149651002989096796184),(517,75264524642103917632946326),(518,1630414673122517090),(520,50033148305437),(521,13893214406),(523,792354167407137693795820625952),(526,7464543298711831151550780046180406),(537,827484),(548,193519348719648),(558,111230030706471565131251759),(559,247607654672743911656362598414),(562,16174932169),(563,98967590625448),(566,24832032869),(571,2332724718724998253256490438705158),(574,136905372655817),(577,12470404365078758055954),(582,9187514495932623872204),(587,916177787546131378791088799762),(591,846815671486617176786514157590),(594,8523413693780991590447),(599,247723820377620494),(607,511804786755282129721090455014657052999714),(613,126458401448087),(626,67792960517181003908560911346530779167),(627,698121170335785047),(634,9150512888952648523863),(635,7600450414419017719822),(636,9187564034978500583605),(640,111829881506892948152139803),(641,1558296054712647754),(643,1558296054712582170),(644,1558295504352788506),(647,532362277265581463354391060527),(651,63779258458189),(657,1810588),(658,1338197175528056898270826529612242982835339296),(665,12765628834200420605963),(666,34760565381070958293868591),(672,1693419988063158360),(675,193520221224992),(677,1585399024054894624),(678,8486470661086043586694),(683,227),(684,30409132963114783496673342188215861262),(690,66526627758105),(691,75264524642103369219375285),(692,8855401004871786881056),(693,5030631855191235327246594361122848),(714,355810211233259542),(720,9187519004480456212649),(734,13356478596660484194346),(743,11437274089914821189654),(746,16443400338),(757,113809588043911),(761,9150404777818888462368),(764,4243215057748501389391),(771,127008090284239),(779,720663361889673363),(783,136904701567183),(786,113804889907271),(792,2332729671694228797331117286088726),(798,1121528813870309583),(809,432),(811,1035945575932575878),(812,279804674422274725315143262222),(815,1823976541990764550),(816,1841990940500246534),(820,3514655),(821,3547439),(824,3514641),(826,1035933475196633138),(828,7896134290842497769504),(830,3318043),(832,2028456387322359838346022978994186),(835,1666398390298886194),(837,3547423),(838,14499591230488700059682),(841,3186983),(842,9187577545776375972001),(843,3186987),(844,3219787),(847,3350827),(854,8855364976076176875535),(855,3186995),(856,1121528813870055600),(863,8486326530504804843567),(864,3547447),(865,206724829847640),(867,80273610948709),(869,517973337956999210),(872,3547457),(873,58488060251110836929595731314622070809),(876,3318099),(878,1837523629186318408),(879,711649014735487006),(881,1035908187906162790),(883,9187564044321865908271),(888,3514703),(889,62265066808017147323080719),(893,1080944184179867760),(896,1080990362124550243),(898,3514711),(899,2028466291749552971558727704526862),(900,1585399020699648088),(901,1116979576724447262),(904,3514715),(905,702641815480746012),(908,1585399024592322672),(909,156546838469044242619863246397053558013962),(913,1282438506718238404850092983708352096428613658),(915,3449191),(922,3416427),(924,277331515939561726010775109666),(934,3449203),(935,12886179873),(936,1117005963258945614),(940,12618090910408166268998),(946,14563377184),(953,856712541380690738621169795098),(954,420),(962,9150670554527931400392),(980,80273610948632),(981,9187564034428744695989),(986,1080977170736742432),(989,14942074387581001416719),(993,7932816107058248679456),(1013,69521167660138608953352224),(1017,8782530966035846037480816169443342),(1026,118208171557011),(1029,1837523629521952844),(1031,819735405792378934),(1033,1035933475129811008),(1035,927821796849270862),(1036,8855085709464812511264),(1039,80273610948698),(1043,9150666037733089607712),(1047,2332742054721878788405404268511246),(1051,7932816104309470052406),(1053,16322417255883433553510406),(1054,960678044181140013162401382432),(1057,30226576909058350736801826),(1063,136901547188390),(1087,9187523502031762809013),(1091,69519949891265580780347408),(1107,1085497264380280864),(1114,166029410197518),(1129,20106601838153628984715113385521438726),(1137,47834259308566),(1140,1080969473349263407),(1141,87421577379868),(1142,247616118039006004288682319906),(1143,103367400738063144695619599),(1144,16617195866965004757603847772827697158),(1147,1117010918980239449),(1149,35738154827808),(1150,136355548889177),(1154,1585333595462623264),(1156,119310837670039),(1159,43435876941838),(1161,1117019159479083107),(1162,5906235424),(1163,1080990364070625361),(1164,106394622792125093753053216),(1165,517972787932479526),(1167,118211392749703),(1168,927847081589350431),(1169,16644751449),(1171,1693455172837998696),(1172,50184320121860138040179832348880232454),(1174,8855085709465080946720),(1176,15054128497742993547296),(1179,131951865233501),(1180,428),(1181,17594266632214),(1186,1121528813870399654),(1188,74957570239678264253997088),(1192,16617094427677771867898303765843034118),(1193,118209782210714),(1200,963850593868234838),(1201,3514721),(1207,864771402066083904),(1208,25502195772),(1211,15503769766),(1213,14362058838),(1215,990898031565185172),(1226,10738720907),(1229,87421577379930),(1231,75263601773401251372195872),(1233,8560329705972183662639),(1238,1035946124077326383),(1239,86867257745438),(1243,105558955417664),(1244,85769021038653),(1245,8523413684433464639535),(1246,1117024664419754118),(1247,711631969956159518),(1248,1116993323573420177),(1249,69823804979453883109654575),(1253,1117024663345430617),(1254,17594266599438),(1259,132506654875817),(1261,292764765259038737),(1263,13893157002),(1265,8486331036855090610223),(1266,704545),(1268,8855301932278463332378),(1270,1116979576859156510),(1271,9187564043226314096687),(1274,106113543676058),(1277,1666398390298755122),(1278,136352328237113),(1282,66528171753532),(1283,13208332681418425950255),(1294,824246153117778006),(1299,1711429987989159996),(1301,91819892490375),(1302,8892267487367984668808),(1303,1657386792460615728),(1306,1116980129165262968),(1309,1121528812863619241),(1312,106113543676043),(1313,69823103899582540781453344),(1314,9187559539076260069576),(1320,203417369485362),(1321,132506722107599),(1326,1080977173152006176),(1327,66528171720760),(1328,6174736416),(1329,50583642456090),(1332,5030512985441080751283901831839776),(1333,1441187618644819997),(1334,1932180593409392672),(1337,13577312604388730609711),(1339,9150666030035837517881),(1345,1585333594590093344),(1346,1585329197415661585),(1347,416),(1351,1044962122311327951),(1352,10671570977),(1354,118761685926023),(1360,8486475169637500305608),(1361,2271889873847502041422045460684834),(1362,118211593576519),(1363,61146921975065359761625190452133494818),(1373,1121530463808970968),(1374,109412029908202684592807978),(1375,109416642148212796025290816),(1378,103370832354918000979804247),(1380,35737886392352),(1381,19109721470519122307736512807638884367),(1382,156546838469044242619863246397053557923850),(1383,39881525563300034289831845689639165984),(1384,6107627552),(1386,136903627759817),(1387,15089887047995372142626),(1389,8523364149786036404256),(1396,9187559539074112233639),(1397,55314222974075996373114912),(1398,927827292729311264),(1400,7932924197847889428614),(1401,8486466158589753491590),(1402,8486466158589753491595),(1404,15054128486196711784473),(1405,16617195862012337906097615151594356742),(1409,118208238706823),(1414,1666430276203339874),(1421,75264635363109005356892328),(1422,104579979530957366427017294),(1437,168229104672791),(1445,14020070494803673833564),(1453,963870386486984843),(1465,1121523315976560841),(1467,136905372664009),(1472,63779392733266),(1479,12886196257),(1493,13825187918),(1494,12618090910408166268950),(1497,1121528813870399686),(1514,14020966698481915174944),(1515,117269494144196338226946082),(1517,122105197422654854925770786),(1529,819742553758810166),(1534,869295894964723857),(1537,100617327558790),(1540,86871888756769),(1541,131955757547609),(1543,134702389682322),(1546,118210788769938),(1548,98416425255046),(1550,968361341193633882),(1563,75264635363109004216041653),(1570,13577884615418080722992),(1571,63779392602162),(1572,26391433527334),(1573,113813010128967),(1574,2957639),(1581,927828394320977935),(1584,9187559539074112323751),(1585,105559022370848),(1589,193519952330781),(1590,1585329197416046624),(1592,7600923336362504347663),(1597,11142342363015744405542),(1599,6936795525814429106322),(1600,810742502202261534),(1605,8523413693231168536710),(1609,136349911556124),(1612,87421711687819),(1618,118208171556999),(1619,1278045),(1620,136353267228750),(1622,846778446919319706),(1627,136902151151776),(1635,9187577558973266985127),(1649,10603962398),(1654,35737819283481),(1655,105563586011200),(1660,927847086958428193),(1673,13893181578),(1674,136905372336297),(1676,1116979573369020446),(1687,13208386729564038815782),(1691,1080951332146298992),(1694,413),(1695,203417369329699),(1705,10604380193),(1713,74960522092585459152912544),(1719,12322906976431257542670),(1726,6040526935),(1733,12322780866295170981919),(1742,105559156531255),(1749,1035933472109625382),(1753,114363102224523),(1757,105563720335393),(1759,136904768422068),(1760,136904701386921),(1762,824246153117777944),(1764,98967590600810),(1767,8486430115490425069607),(1770,105559156334623),(1771,702641815480746077),(1773,6174670880),(1786,105563720204321),(1789,106114483224721),(1794,411078048925822023393198867443441444667426),(1800,10671595665),(1813,193520154116128),(1814,810745250980306975),(1815,891425031574052344718489354278),(1835,16643981405),(1836,1121502421430042769),(1844,927827290380312637),(1847,131955220938833),(1849,66526292607008),(1850,113255738122257),(1851,1585380324437917713),(1854,1121528812259319953),(1858,508942496047685664),(1866,7600923328665922953231),(1867,9664438288),(1871,123617129618057371784257570),(1874,1121528813870317752),(1876,4243233072146943696927),(1879,50032946708506),(1881,96722920708922994317451296),(1884,4464621008333423632416),(1887,13577884589029197217822),(1888,1116979577060073505),(1890,131955220652110),(1894,1585403422101864480),(1897,62128313196576),(1899,868445),(1901,58034195243617188531666970),(1906,103371053648268698405306390),(1912,891425033308082321392344514600),(1913,10469253151),(1933,12282216481),(1946,136905372475561),(1948,17044175241230),(1952,7674638263315078406280),(1953,103366039650347),(1956,11806425149669288181789),(1961,100615985512583),(1964,9150620994039631102016),(1970,517964540790104090),(1974,864791189852258327),(1979,35738154893344),(1991,508942495779250208),(1992,10551893420373029634070),(1998,12322906976431189925902),(2007,1585329197348937760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546965 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1be42728387092d 0xbe40018661053a 0x77c07981b9038a 0x19ac3a680c90136) (w 0x1dd42ca8209121e 0x21dc43a88130ca6 0x21ac638881110e2 0x3dda001c62300ba)) (q (w 0x258c22486d30076 0x23043de803b9272 0x22d4019825d04b6 0x17e03d86530cd6) (w 0x6f201dc03b0f7d 0x15441a3852503be 0x97412d809b0076 0x3ddc329866b116a))) (q (q (w 0x77c067883a80cf 0x6844628a510f72 0x26c3ba874d0aba 0x213c0dc80f280ef) (w 0x19c2a882fb03be 0x188c16c80770076 0x96c10485950136 0x19ac45a803304ba)) (q (w 0x176c02f807b0ca6 0x1b4c56b83688077 0x1c5457c825b04ba 0x724031405f8d92) (w 0x18e12e8bd70d26 0x38bc1e68c4d0759 0x1d4120891b1a5e 0x184c58640678aa2)))) (q (q (q (w 0x3cc0dc81bd05f2 0x524064809b03be 0x96c12e8067139a 0x19ac49c86690aa2) (w 0x1dd43a687270ca6 0x213c3968ef080cf 0xd1c17d81e30d1a 0x188c47d8ac90692)) (q (w 0x1cb203bc7750e4e 0x38bc2e483f70d32 0x8fc12086cb0632 0x12dc09884f700de) (w 0x1c9c03b825d00ce 0x205444d87750aa2 0xc01d8899112a 0x3c02986230bb6))) (q (q (w 0x1f12001c023003a 0x1a4c494403b80be 0x9745ed8bd70cbe 0x144402b4053916a) (w 0x3244378c6307de 0x17443b807b0b2a 0x15c0af886c80af 0x234401d405780ba)) (q (w 0x194c33588b51a7a 0x25c4476403b801e 0x2a8c3168361140a 0x1d5449c89631506) (w 0x1b441868d3d0ec6 0x181202fc60d0ca6 0xa8c6c5824b0b6e 0x18c3578021003e))))) (q (q (q (q (w 0x17c01d402197ae 0x19ac45a856d0bb6 0x3c019807b0ca6 0x74011800300ae) (w 0x82c1254033801e 0x144428f81148077 0x24e4378802080af 0x19ac45a87750e9a)) (q (w 0x27ea010c07b0ca6 0x1d446980a30142 0x1dd43a6893b139a 0x92c2d9809680f3) (w 0x400f860500ae 0x50c04d80630546 0x2f6c33e87750e9a 0x311a000cbd70d5e))) (q (q (w 0x52200fc09d013e 0x7c5ed80010f76 0x1d4469400180f2 0x7c000845f00af) (w 0x19ac345830d00f2 0x3c44d86530da2 0x205444a856d05b2 0x2284306805d10d6)) (q (w 0xce00e80330006 0x183443b8813007d 0x2044438887510fa 0x7402e82d918e2) (w 0x1fe0018033001e 0xe3424a8739012d 0x1abc15189fb0906 0x9745ed8bd70db2)))) (q (q (q (w 0x19ac45a87f304b6 0xea040c6d1061a 0x96c5eb81bd0d2e 0xee33588b50fe6) (w 0x181425d856f0c55 0x20412582a313f6 0x2f5c08880390d5e 0x19a40a487f30076)) (q (w 0x34f43aa866b1272 0x1b4418687750e9a 0xe603c801f0ca6 0x1acc3028b3b1eed) (w 0x6f432f8613068e 0x77c12d80f3038a 0x238446d89130fe6 0x22d43ba874d11a2))) (q (q (w 0x26c329866b00f6 0x1fca01dc5950412 0x22d446088d50042 0x26c329866b00f6) (w 0xfa010c5950412 0x19ac45a80390aa2 0x20ea01cc60d0ca6 0x294469781df038a)) (q (w 0xe42af855d118a 0xec306830d0042 0x165410488b50136 0x194c33586d100f6) (w 0x863ba874d0e4e 0xe403c801f00ad 0x225440a88a11952 0xcc03f80211132)))))) (q (q (q (q (q (w 0x7416c800f0006 0x1562001c0230bb6 0x111c12c828b18b6 0x320417782310816) (w 0xca41ce887f1b7e 0x942ab8bb30afa 0x1fd402e87f10b32 0x74011800f0006)) (q (w 0x23ec74f8ac88043 0x24e44b1893100be 0x176c2b68021100e 0x1fc43fd87e90046) (w 0xc3fa801d00ba 0x338c4174021801e 0x1fec3f488010ff2 0xc3fa80210ffe))) (q (q (w 0xbec3228f76804b 0x6e411e884f0d96 0x184c346872d1c5e 0x96c3ba87270c46) (w 0x4ea019c07704ba 0x1cd403b8025047e 0x8c2ed89bf150e 0x1743f887fb0fd2)) (q (w 0x843ff800f003a 0x1abc41e40238006 0xcec5c080a50546 0x26fc368860d061a) (w 0x1ffc01188070ca6 0x1fa43fd87f10042 0x17416c800f0006 0x2b3445d4003803a)))) (q (q (q (w 0x158453988c88043 0x2b6c0ad40238abe 0x1c8a012c05d139a 0x10a44db886f1596) (w 0x21b42b688711022 0x9401cc05d0c3e 0x21ba012c05d10ee 0x32435f829d0a02)) (q (w 0x19a402e89cd0292 0xee3ba874d1272 0x8fc6d58c4b145d 0xf9c0a7803b0486) (w 0x9455f88751026 0x1cfc153800f10f2 0x21dc54387351a7a 0xe401a402580ba))) (q (q (w 0x6f201ac05d0c7a 0x15433a82170c26 0x44435f80f3053a 0x27340a480c90136) (w 0x19ac49c86690c46 0x21dc43888110ca6 0x22a01cc05d10ea 0xd443a803900d2)) (q (w 0x21dc01285db10de 0x1c9c153805d001e 0x9600e80030eea 0x18c30380e11159) (w 0x14445688bd509b2 0x1d8c329866b0da2 0x1cfc01186590ada 0x19a40a4809b1a7a))))) (q (q (q (q (w 0x237445d89cd1272 0xa416c80370cb2 0x8c02e86530cd6 0xd60078d3d0e7e) (w 0xcd4530869f1015 0x31470285cd0c92 0xae455383491156 0x188c7c78e8504c6)) (q (w 0x1cfc01186530cd6 0x22b201cc00f1a7a 0x1bc30f80390042 0x3c0148023006a) (w 0x19ac214805d05b2 0x15b469e873f0ca6 0x1ac417580bc8043 0x92c08382590402))) (q (q (w 0x16643358149006e 0xd62ab89450372 0xd4034809914a5 0x194c00780210b32) (w 0xc49c89630cd2 0x2c32010c025003a 0x235c38086bf0066 0x273432c80c911ba)) (q (w 0x19ac01487750e9a 0x1cfc011805d0ca6 0x2ba40ee40359a7a 0x3c7c782fb109e) (w 0xe8c2e484768077 0x19c5c0891b0d96 0x1dc0198241047e 0xec46e88d70e02)))) (q (q (q (w 0x8c01a806f00ea 0x10a402e800f0052 0x194c33582a70c46 0x1efa01acd3d0e7e) (w 0x38406787bd00ce 0x3ddc1a38bdb0cbe 0x2944018884f05f6 0x345414e8c0303ba)) (q (w 0x32404d82590d7e 0x27340a488b5006e 0x24e43348623001e 0x1dd43a686530cd6) (w 0x17042de40378bb6 0x90411f85f50aea 0x213c17d8ac904b2 0x160c373839d07ce))) (q (q (w 0x26452984430882 0x8401a803700d2 0x258c3938735004a 0x3c49c8775150e) (w 0x7400182a70852 0x962348a2c8043 0x1b9c0ee81ad1b7d 0x7c4694035909e)) (q (w 0x1d4458860d00f2 0x21b40a0886e803f 0x24e4382805d10fa 0xfe71588be806f) (w 0x234c0a4805308bd 0x19a403c80db01c2 0x1b44186866b1272 0x1d542a040538ca6))))))) (q (q (q (q (q (q (w 0x15630384d91a7a 0x2a3c26c8583007e 0x24e44b185570c0e 0x117a01bc03700af) (w 0x36c070814300c6 0x395c318871b17aa 0x1d8c329866b0da2 0x11ec29988351a7a)) (q (w 0x22c445f89390e22 0x11b42b6800f11c2 0x117a02fc7750e9a 0x14c455801f0002) (w 0xc3433589390cd2 0x630686530da2 0x7e0c981950d0d 0x1d3400f846d0001))) (q (q (w 0x15c01b805f0eea 0x15b421482d9001e 0x60018021003a 0xf5201bc05d1eb1) (w 0xaec08c88bf0106 0x7400180210002 0x22fc27383d480a7 0x2408c88b11cae)) (q (w 0xc00e800100a6 0x98c02640018042 0x1b72010c05d0fe2 0x2b5c28b858f0a2a) (w 0xc444f68ebf1696 0x1d8c3fc8021100e 0x34f47c78e850e7e 0x1fec3f4880304c6)))) (q (q (q (w 0x4400805d0fe2 0x8600e856d001e 0x2a3c403858300a9 0x42ab80030c7a) (w 0x338c1f0404d8042 0x1d6426c8abb0c16 0x2ecc4d787f9073a 0x2a1c3fb80210aae)) (q (w 0x200402689390e0a 0xf243fc40218002 0x1343fb8021100e 0x1fec00184290ada) (w 0x6c4a840218002 0x31ec1248587040a 0x6e13185730aee 0x6c0dc884f1a31))) (q (q (w 0x1fc43fd87e9096e 0x6e0f182fb00ba 0x182c4f68cc7109d 0x1fdc3fc847b0c06) (w 0x3a1417d82b90036 0x1fc421488031f1e 0x194c33589bf00ba 0x1ffc3ba874d0e4e)) (q (w 0x3c00088010042 0x3d0200dc01d0006 0x1e04017800d08d2 0x96413083210636) (w 0x1dc23e80350dbe 0x1fc43fd87e9054e 0x26b42ed87ff00ba 0x201c3f587f8805f))))) (q (q (q (q (w 0xbe3ff89bf005e 0x1fc43fd87e90065 0x464403403380ba 0x1fe423d86030066) (w 0x176c01787f70012 0x26fc3ba874d0036 0x440080210ffe 0x6007801d0006)) (q (w 0x1a02001c2910f5d 0x44438388e30896 0x3e4426e847b041e 0x21f443c83f910de) (w 0x38c4358c711022 0x24e438887050cd2 0x6e3ba874d08da 0x5646048dfb02c1))) (q (q (w 0x860af89e4803b 0x32dc00e8e2d02f9 0x3aa43ec401d82b2 0x289c45c402f8fc2) (w 0xbc08681290256 0x55458e831d1f22 0x1d8c49c87110cd2 0x72017c9e51a7a)) (q (w 0x401080339b82 0xdf42c18926809b 0x5641c5839d0af6 0x6c3068d3d0eaa) (w 0xd4c4f2835902aa 0x13400d84f5005e 0x27941ac80e302aa 0x6e2ab800f0002)))) (q (q (q (w 0x36ec67c8ea91be9 0x6c000835f13ca 0x8601080008037 0xbe77981051aa5) (w 0x8600d80010042 0x3c2cc81f11d49 0xb3c2048502809b 0x14e1d3868115f6)) (q (w 0x13402984dd1d81 0x44447184d908da 0x1bc4388874d021e 0x1dd479c847b05ee) (w 0x1ec2578dd51272 0x6c010835f1242 0xd640718155001e 0x3ce200dc00113ca))) (q (q (w 0x1d42010c0e318e2 0x3ce462d807b0032 0xd640718159052e 0x41c007800113ca) (w 0x8200cc01b002a 0x44f2835902da 0x6c00a8107001e 0x660008f1b0032)) (q (w 0x7200dcb8f0001 0x344a00ec1591cb2 0x155c4dd82bd000a 0x17400c838b073a) (w 0x3c00081550066 0x746a940198036 0x22ec10f88be803b 0x74477881d116e)))))) (q (q (q (q (q (w 0x1d3423689390e0a 0x38c79c81550eea 0x41c4f2805d06b2 0x6400d805d002a) (w 0xbc00d40158002 0xb6a00ac001002a 0x1c2c1ac401982b2 0x400a801900ba)) (q (w 0x33bc63640018036 0xf0460a401590d6 0x3b4c26c899e8033 0xa6420888ea8037) (w 0x6c436401d9336 0x55a00dc891115a 0x5443c40219832 0x1bec7a48712802b))) (q (q (w 0xce6368e68805f 0xadc181844f0f81 0x329c75981bf1bb6 0x3c32986d114ba) (w 0x21aa026c0011c22 0x1f0c0ab4055836e 0x89476240578002 0x1ab474a818f0bce)) (q (w 0x34f402c8c490e7e 0xd0a02cce6f11d2 0x16431d8201181e 0x39da02cc6231212) (w 0xff402c84d109b2 0x2b24096834505f6 0x24e452e8963125a 0x2c4dd8e6f11d2)))) (q (q (q (w 0x39bc007856d00ae 0x305202cc557009a 0x16400383c101de 0x31143e040598002) (w 0x2b242c1841d0606 0x1cfc52e85a11346 0x23a42ab80591a7a 0x3a12026c00f009a)) (q (w 0x258c1f180338066 0x2bb438440599272 0xff41ec8aa109b2 0x329c75982fb00b2) (w 0x1b4449c89631c22 0x3ebc37d40598ca6 0x152a02fc81f102e 0xf44b183310126))) (q (q (w 0x452e805900c7 0x166007804d1272 0x303c0d68b1b0c75 0x84005806798fe) (w 0x8041a282fb0686 0x29740c4892d1032 0x164474804d0002 0x19c1a1400b801e)) (q (w 0x2064100834505f6 0x1c52e8189125a 0x13402c88e90016 0x258c0194007801e) (w 0x329c52e893913d2 0x86083811b0017 0x1e000800f000e 0xce0078acf12dd))))) (q (q (q (q (w 0x464c80390e31 0xc449c896305b2 0x1b476280c48073 0x92415c821b0d5a) (w 0x4b4496836d1892 0x6e401c88e91cde 0xcc2ab8a5d1916 0x24e44b1856d0c46)) (q (w 0xa469e873f0da2 0x1c4a986530cd6 0x1f42019c00f0002 0xbd417d8eb300aa) (w 0xab41f180e7022e 0xe47a980328073 0x400786530da2 0x6b44f14033800e))) (q (q (w 0xbec025884f18c2 0x13664c8eb302ae 0x4b400d803b0671 0x297402f804d1cde) (w 0x24e44b186f112a6 0xcc32986d10072 0x3d4c0078001000e 0x3c01080070002)) (q (w 0xb46e440078002 0x6a40d281a7031a 0x3c36386fb12de 0x15b430f803d16b6) (w 0x270a00dc001000e 0x59a010c00f0aae 0xb669e873f08ba 0xb47088cef1485)))) (q (q (q (w 0x16c4dc402d87c6 0x98c47d856d1c22 0x367442c403387c6 0xcc01cc03d0ad2) (w 0xa401682631592 0xf8c01086530cd6 0x1c311800f0036 0x28ac4bb401b8002)) (q (w 0x1c000801b077e 0x1145528c628037 0x21440e181571b56 0x3d243d1402190ea) (w 0xb675983030f82 0x105a019c0271891 0xd0a016ce11005a 0x30da01dc1990336))) (q (q (w 0x1361a18c7f181e 0xbec02682010065 0x23a44968819068a 0x1b440108ad5005a) (w 0x3c49c865312c6 0xb600d80070002 0xba019cb5b12dd 0xea017ce1116b6)) (q (w 0xbc496834516b6 0xb401986530da2 0x142016c001001e 0x1b041f188511eda) (w 0xbe3ba87270ca6 0x26e432b85510819 0xe41f18e851c22 0x3a141318f8f0092)))))))) (q (q (q (q (q (q (q (w 0x1cfc39a8029005e 0x194c69e8a870cd6 0x188c0078805007a 0xb41f1801b000e) (w 0x17ac0ab401b8002 0x6c002c005005b 0xe3a00dc0070002 0x3d94530847919da)) (q (w 0x298c757826308b2 0x34dc00e86c71bae 0x41c5f9899b0532 0x76090811b0246) (w 0x21ba017c0ef123d 0xd2c3ec40339db6 0x27a40198f651d0a 0x1c017803d194e))) (q (q (w 0x6c00e811b020e 0x6e00780010c46 0x6e41788f4318f5 0xd1417d884f02ae) (w 0x19ac0078e851f1e 0x302c715401d8ca6 0x258c0ba801d1176 0x6c00089531272)) (q (w 0xe67b28960803b 0x4844cd8dd715e2 0x7408381230236 0x4003801b054e) (w 0x27940aa849e800f 0x24e438283c702f2 0x40ac81510192 0x46c3a7401b800e)))) (q (q (q (w 0x1c000801b003b 0x15b44a4856a800f 0x23f425f401b80e6 0x23945418ac904b6) (w 0x15ac2b6801b14ee 0x24e44b1882700e6 0x19ac0148d3d0eaa 0x12600780070ca6)) (q (w 0x1c9c2ab89c30081 0x124003800f0eea 0xc428404190f2 0x1c43e8041007a) (w 0x1062f983e28007 0x27f44e18f8f0475 0x1360ab80c90aae 0x3a020c0410075))) (q (q (w 0x1240038001009a 0x2d6c020404d8006 0xc0268375068a 0x140038001001e) (w 0x7ba001c0010092 0x1bec45d89370026 0x6c2b5802311ca 0x1cfc49c8963002a)) (q (w 0x194c33580291a7a 0x34dc75c82988027 0xf200aca3517e6 0x298200dc033005e) (w 0x6c2f9893711fa 0x46c0908013002a 0x3c00181070246 0x29a2001c0070002))))) (q (q (q (q (w 0x21b42b684e11da6 0x21c443c803710fa 0xc003800100c2 0x224c1e488908027) (w 0x26f42b689491142 0x254c69e873f0046 0xc0038001001e 0x10bc02940158026)) (q (w 0x143421585090136 0x39cc23d8bad0eb2 0x254c45689cb1232 0x1bc4382871112c6) (w 0x1bec45d89390062 0x2274464882d11ca 0x1c000801507c6 0x2bac01d40158006))) (q (q (w 0x6e0078e85068a 0x29842238ac512f5 0x254c00d8923122a 0x5400389390e0a) (w 0x4e00080030026 0x22b44de856d0791 0x254c46488e51176 0x400a84290026)) (q (w 0x47a98003000e 0x2c00740138006 0x4009811b020e 0x48c090832f054e) (w 0x1c00080030026 0x400e8a908007 0x1532001c003000f 0x20dc4b786e30a1e)))) (q (q (q (w 0x27bc007400b833a 0xea418b82448027 0x70c50387af05d2 0x1b0439388751026) (w 0x21ac43786530eea 0x56408887110a2 0x209445b82030f79 0x173c3d9401b9182)) (q (w 0x2af43df401d9b9e 0x70c1738d9d0606 0x1b040b5801d0036 0x6e54387350ca6) (w 0xff434a8cad064d 0x111c5508a3b0baa 0x11f45308ddb09b2 0x35bc08087b6803b))) (q (q (w 0x1b44ed8085122a 0x326474b826108a2 0x19c45d58ca71dae 0x54a011c9390de2) (w 0x6c1008023003a 0x15340648031002a 0x3c00585570026 0x3722005c0030002)) (q (w 0x205c40786e30a6a 0x6740d481a5034e 0x11441984015801e 0x6e03e87b30efa) (w 0x2c01e8b5b0029 0x140a005c0030002 0x17e423d851111e2 0x1ef43db80e5089a)))))) (q (q (q (q (q (w 0xcc43d387ad0f66 0x1c44382807d01ee 0x1efa00ac93912c6 0x763d687bd0a6a) (w 0x11b42ab80130029 0x201401e87750e9a 0xc000800b012a 0x21f42b287ae8017)) (q (w 0x329c5308c9314d6 0x258c4fe8ecd1c22 0x432986d11272 0x248c0d7400b8016) (w 0x4d40ab4015807a 0xc00989390e0a 0x2c652803d0aae 0x465280150002))) (q (q (w 0xca400a400b8016 0x8e64c80ac802b 0xa600589530001 0x8b411a8ca7114d) (w 0x34108834306ae 0x1c14073804b01ae 0xc6c19081571272 0x40078329006a)) (q (w 0xa4001800b0aae 0xde53689388063 0xc401b89c10159 0x3d4c00580010052) (w 0x7ea005c0010016 0x9400687ab059a 0x9bc3c28e7d07b6 0x3a407d804f0a46)))) (q (q (q (w 0xe741d984cb099a 0x3844234813d02ae 0x3c2ab89c30002 0x119c23087aa804b) (w 0x16941a182111b66 0xd1431d863f181e 0x9844ed88fb05f6 0xe7426580fb110e)) (q (w 0x3a400785571386 0x104c18940298002 0x940108029099e 0xc00785571386) (w 0xa600580450002 0x1e843be8e970ac9 0xa44fe802113b6 0x42ab89c3004a))) (q (q (w 0x860058003001e 0x9607d839d1829 0x86000802102ad 0x2bcc1c8848d16ed) (w 0x155c0098331088e 0x8401e893912c6 0xfa014c00b0006 0xa449189fd14be)) (q (w 0x14010893912c6 0x2b42002c00b0002 0x28746e2881f09c6 0x36fa010c00101ce) (w 0x2dcc2cc82ef0ace 0x210c47d4029928a 0x3a5c22d826104d6 0x8c5308915003e))))) (q (q (q (q (w 0x1d34772803f0d86 0x1c144b186d10eaa 0x24e43298d3d0eea 0xd5c0c5401f9246) (w 0xc842348343001a 0xd457a80470636 0x12c01484650cae 0x3c40108995003e)) (q (w 0xc000800f0192 0x55c002800b0aae 0x40028f530002 0x1b1c0c680868007) (w 0x48c08388eb0532 0x48400c40058242 0x6604387d88017 0x7e6538f65103a))) (q (q (w 0x93c005c0ef0015 0x46c08389390e22 0x860008003000a 0x21ac437877310ed) (w 0x34fc53180188047 0x6621987750e9a 0x136400c84731529 0x8c0028ca714c2)) (q (w 0x41c08d89390e22 0x3fc03e801c8033 0x3c0108019007a 0x4001811b020e) (w 0xac19f82f88033 0xb640918837182a 0xc00080f10242 0x3d946be40198032)))) (q (q (q (w 0x258c388854700d6 0x6400ecca71272 0x4001811b020e 0x400280028033) (w 0x141de89de800b 0x6400080030246 0x1d34236801e800b 0x41c01e80330eea)) (q (w 0x1400080030236 0x266c6eb8038803f 0x64002801f0012 0x41c091811b0242) (w 0x2001c0010006 0xa002c15902a6 0x1942334003800e 0x54a003cdc1052a))) (q (q (w 0x84400340098302 0x1740d8821c800f 0xa54032800c8033 0xdc6e080070032) (w 0x3c0048e6f00ae 0x2ff2003c0030002 0x1740c082931ac6 0x275c49c89631d9a)) (q (w 0x155c02e80070026 0x2003c0030002 0x7e00180138012 0x400f89f50f69) (w 0x3e7460e401f8006 0x4640b86f30022 0x119c0c4825900c9 0x8602e82010422))))))) (q (q (q (q (q (w 0xc8c1fe87651541 0x329c0108019001a 0x1534008815302fe 0x1bc4046847d1e6a) (w 0x1c00f80091272 0x3b3400780010006 0x449c89630012 0x1e00088050006)) (q (w 0x4602e80631271 0xc2ab805d0029 0x1c5400880130036 0x174003803d1a7a) (w 0x329400040078006 0x5fc33c4007800e 0x1c01e800902a6 0x1e001805d0002))) (q (q (w 0x1c00180b30119 0x60458140118002 0x221c5318e748027 0x3054268839d08e6) (w 0x329c5308ddb09b2 0x3c00580ef0026 0x46c083800300ba 0x4400080070242)) (q (w 0x1c083811b003a 0x1c452240078002 0x2ec6ed84d9122e 0x194c360893912c6) (w 0x329c56a87750e4e 0x24e44b181b5004e 0x10c3d0400b80ba 0x2ec47b88fd150a)))) (q (q (q (w 0x258c65380270016 0x2343ba87271272 0xd4c01d400b80ba 0x270c00540119482) (w 0x2402e800f0aae 0xc0038ca50022 0xfec27c40098002 0xe62005c00d0882)) (q (w 0x1b0401286e30386 0x270c3ba87270ca6 0x2a006cca50aae 0x203a005cdb30032) (w 0x1364223800b001a 0x32940078a611bb6 0x329c79a805d0002 0x40038ca50022))) (q (q (w 0x23da005c0030012 0x1c9c5308ddb03ea 0x329c004800b0eea 0x1c652808d0022) (w 0x440280010006 0x141c3128dda8013 0x41c4cd8dd701f6 0x1c44090811b0246)) (q (w 0xbc2ab84a51272 0x174000800f0012 0x2d6a004c0070006 0x138c3d4400b80ba) (w 0xf40088ca714c2 0xc004800b00ba 0x5fc30b400d8002 0x3e2858ca712fe))))) (q (q (w 0x137c22084030f6d 0x2984482844709c6 0x11b469e87150662 0x17401e87750e9a) (w 0x24005800d001e 0xb40008003000e 0x1c00180010016 0x138c63540078012)) (q (w 0x3d9438a87d90f6e 0x41c08d8ca71a7a 0x4004803d000e 0x14001c00300ba) (w 0x1f640b787b6800b 0x329c08389e51eca 0x400180050236 0x2e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h29 h31 h48 h55 h59 h61 h62 h71 h76 h93 h95 h97 h112 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u125 (R u93 Z3163 93) 125) 127)
  have u117 := (R u127 (R u125 (R u93 Z3165 93) 125) 127)
  have u109 := (R u127 (R u125 (R u93 Z3166 93) 125) 127)
  have good : Claims4 f s2546965 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3976 u117 117),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1023,(R (R (R Z1904 u97 97) u109 109) u117 117),Z2932⟩,⟨⟨Z362,Z4081,Z362,Z362⟩,Z1216,Z2083,Z3460⟩,⟨Z585,Z1399,Z2294,Z3718⟩,⟨Z811,(R (R Z1657 u95 95) u128 128),(R (R Z2646 u119 119) u123 123),Z3897⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4002,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1088 18),(R u98 Z1948 98),(R (R Z3016 u121 121) u126 126)⟩,⟨⟨(R u1 Z423 1),Z4112,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1251,(R u98 Z2145 98),Z3536⟩,⟨(R u93 Z656 93),Z1429,(R (R (R Z2376 u109 109) u112 112) u126 126),Z3764⟩,⟨(R u18 Z898 18),Z1752,Z2682,Z3916⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4024 u109 109),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1135,(R (R (R Z2008 u71 71) u111 111) u119 119),(R Z3123 u128 128)⟩,⟨⟨Z504,Z4141,Z504,Z504⟩,(R u18 Z1306 18),(R Z2193 u59 59),Z3579⟩,⟨Z729,(R u125 (R u93 Z1493 93) 125),(R u48 Z2453 48),Z3827⟩,⟨Z934,Z1792,Z2753,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4045 u117 117),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1190,Z2040,Z3327⟩,⟨⟨Z530,(R Z4160 u117 117),Z530,Z530⟩,Z1355,(R u48 Z2229 48),Z3644⟩,⟨(R u48 Z781 48),Z1617,(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨(R u18 Z971 18),(R u98 Z1838 98),Z2878,(R Z3956 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3981,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1044 u29 29),(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z395,(R Z4093 u117 117),Z395,Z395⟩,Z1223,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3465⟩,⟨Z619,Z1404,(R Z2302 u61 61),Z3726⟩,⟨(R (R Z828 u76 76) u112 112),(R u34 (R u1 Z1668 1) 34),Z2654,Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4007 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1107 82),Z1958,Z3091⟩,⟨⟨(R u65 Z440 65),Z4118,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1264,(R u98 Z2154 98),Z3543⟩,⟨Z674,(R Z1443 u76 76),(R u63 (R u48 Z2388 48) 63),Z3789⟩,⟨(R u82 Z903 82),Z1765,Z2694,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R Z244 u71 71),(R Z4029 u117 117),(R Z244 u71 71),(R Z244 u71 71)⟩,(R (R Z1154 u31 31) u55 55),(R u48 Z2013 48),(R u62 Z3197 62)⟩,⟨⟨Z512,Z4145,Z512,Z512⟩,(R u82 Z1323 82),Z2200,Z3614⟩,⟨(R Z748 u31 31),(R u62 Z1515 62),(R (R u48 Z2459 48) u64 64),Z3833⟩,⟨Z941,(R u34 Z1800 34),(R u62 Z2761 62),Z3941⟩⟩,⟨⟨⟨Z308,Z4065,Z308,Z308⟩,Z1197,Z2047,Z3337⟩,⟨Z551,(R (R Z1367 u31 31) u59 59),(R u48 Z2235 48),Z3663⟩,⟨Z785,(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3876⟩,⟨(R u18 Z982 18),Z1854,(R (R Z2884 u55 55) u64 64),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3987,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u93 Z1057 93),(R u34 Z1923 34),(R u62 Z2971 62)⟩,⟨⟨(R Z403 u71 71),Z4103,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1227,Z2117,Z3491⟩,⟨Z633,Z1412,(R u62 (R u48 Z2332 48) 62),Z3739⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1735 98),Z2665,Z3907⟩⟩,⟨⟨⟨Z194,(R Z4011 u121 121),Z194,Z194⟩,(R u82 Z1115 82),Z1971,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4122,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1288,(R u98 Z2161 98),Z3559⟩,⟨Z718,(R u93 Z1478 93),(R u63 Z2396 63),Z3800⟩,⟨(R u82 Z910 82),Z1770,Z2706,(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z281,Z4035,Z281,Z281⟩,(R (R Z1177 u95 95) u119 119),(R u48 Z2020 48),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z518,Z4149,Z518,Z518⟩,(R u82 Z1331 82),(R (R Z2219 u111 111) u123 123),Z3619⟩,⟨(R (R Z773 u95 95) u111 111),(R u93 Z1528 93),Z2499,Z3849⟩,⟨Z952,(R u34 Z1811 34),Z2776,Z3946⟩⟩,⟨⟨⟨Z315,Z4071,Z315,Z315⟩,Z1205,(R Z2063 u112 112),Z3397⟩,⟨Z557,Z1381,(R u48 Z2242 48),Z3686⟩,⟨Z791,Z1643,(R (R Z2615 u55 55) u59 59),Z3881⟩,⟨(R u82 Z998 82),Z1867,(R (R Z2906 u119 119) u128 128),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3995,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1077 18),(R u98 Z1938 98),Z2989⟩,⟨⟨(R u1 Z414 1),Z4108,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1233,(R u34 Z2128 34),Z3517⟩,⟨Z646,Z1421,(R u62 Z2339 62),Z3760⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1742 98),Z2678,Z3912⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4019,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,(R Z1984 u55 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z455,(R (R Z4128 u109 109) u117 117),Z455,Z455⟩,(R u18 Z1299 18),Z2172,Z3574⟩,⟨Z722,(R u125 (R u93 Z1483 93) 125),(R u63 Z2402 63),Z3813⟩,⟨Z917,Z1780,(R (R Z2721 u55 55) u61 61),(R Z3932 u76 76)⟩⟩,⟨⟨⟨Z289,(R Z4040 u109 109),Z289,Z289⟩,Z1182,(R u48 Z2028 48),Z3319⟩,⟨⟨Z524,(R Z4155 u121 121),Z524,Z524⟩,Z1341,Z2223,Z3635⟩,⟨Z777,Z1538,(R (R (R Z2539 u97 97) u117 117) u121 121),Z3860⟩,⟨Z963,(R u98 Z1828 98),(R (R Z2804 u117 117) u126 126),(R Z3951 u109 109)⟩⟩,⟨⟨⟨Z319,Z4075,Z319,Z319⟩,Z1212,Z2070,Z3439⟩,⟨(R Z561 u76 76),(R (R Z1393 u95 95) u123 123),(R (R Z2271 u76 76) u112 112),Z3703⟩,⟨(R u48 Z796 48),(R Z1653 u95 95),Z2630,Z3885⟩,⟨(R u82 Z1009 82),Z1875,(R Z2911 u128 128),(R Z3971 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3977,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1026,Z1905,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z363,(R Z4083 u109 109),Z363,Z363⟩,Z1217,Z2086,Z3462⟩,⟨Z588,Z1400,(R Z2297 u61 61),Z3719⟩,⟨Z817,(R Z1658 u128 128),Z2647,Z3898⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4003,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1089 18),(R u98 Z1949 98),Z3071⟩,⟨⟨(R u1 Z424 1),(R Z4114 u109 109),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1256 u29 29),(R u98 Z2148 98),Z3539⟩,⟨(R u93 Z658 93),Z1433,(R (R (R Z2378 u109 109) u112 112) u126 126),Z3773⟩,⟨(R u18 (R Z900 u2 2) 18),Z1754,Z2690,(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4026,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1141,(R (R (R Z2009 u71 71) u111 111) u119 119),(R u62 Z3194 62)⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z4142,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,(R u82 Z1316 82),(R Z2195 u59 59),Z3582⟩,⟨Z735,(R (R u93 Z1494 93) u95 95),(R (R u48 Z2456 48) u64 64),Z3829⟩,⟨Z935,(R Z1794 u97 97),(R u62 Z2755 62),(R (R Z3937 u76 76) u121 121)⟩⟩,⟨⟨⟨Z302,Z4046,Z302,Z302⟩,Z1191,Z2041,Z3328⟩,⟨⟨Z531,(R Z4162 u121 121),Z531,Z531⟩,(R (R Z1363 u31 31) u59 59),(R u48 Z2230 48),Z3649⟩,⟨Z782,Z1620,(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨(R u18 Z972 18),(R u98 Z1839 98),(R (R Z2880 u55 55) u64 64),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3982,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1048 u29 29),(R u34 Z1917 34),Z2965⟩,⟨⟨Z399,Z4095,Z399,Z399⟩,Z1224,(R (R Z2112 u97 97) u109 109),Z3467⟩,⟨Z620,Z1406,Z2329,Z3733⟩,⟨(R (R Z829 u76 76) u112 112),(R u34 (R u1 Z1669 1) 34),Z2655,Z3903⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4008 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1109 82),Z1959,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z441 65),(R Z4119 u117 117),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u93 Z1267 93),(R u98 Z2157 98),Z3546⟩,⟨Z675,(R Z1444 u76 76),(R u63 (R u48 Z2390 48) 63),Z3793⟩,⟨(R u82 Z906 82),Z1766,Z2696,(R Z3922 u76 76)⟩⟩,⟨⟨⟨Z275,Z4030,Z275,Z275⟩,(R (R Z1155 u31 31) u55 55),Z2014,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z513,Z4146,Z513,Z513⟩,(R u82 Z1325 82),Z2205,Z3615⟩,⟨(R Z749 u31 31),(R u62 Z1516 62),(R (R u48 Z2460 48) u64 64),Z3835⟩,⟨Z948,(R u34 Z1801 34),(R u62 Z2762 62),Z3942⟩⟩,⟨⟨⟨Z309,Z4067,Z309,Z309⟩,Z1199,Z2053,Z3339⟩,⟨Z554,Z1369,(R u48 Z2236 48),Z3670⟩,⟨(R u48 Z786 48),(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3877⟩,⟨(R u18 Z983 18),Z1855,Z2897,Z3962⟩⟩⟩,⟨⟨⟨⟨Z88,Z3988,Z88,Z88⟩,(R u93 Z1063 93),(R u98 Z1932 98),(R u62 Z2972 62)⟩,⟨⟨(R Z404 u71 71),(R Z4104 u109 109),(R Z404 u71 71),(R Z404 u71 71)⟩,Z1228,(R u34 Z2119 34),Z3495⟩,⟨(R Z639 u29 29),Z1413,(R u48 Z2333 48),Z3756⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1736 98),Z2670,(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4012 u121 121),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1119 82),(R Z1979 u55 55),Z3111⟩,⟨⟨(R u65 Z449 65),(R Z4125 u109 109),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1290 18),(R u98 Z2163 98),Z3560⟩,⟨Z719,(R u125 (R u93 Z1480 93) 125),(R u63 Z2398 63),Z3801⟩,⟨(R u82 Z912 82),Z1777,Z2707,(R Z3928 u76 76)⟩⟩,⟨⟨⟨Z282,Z4036,Z282,Z282⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2021,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z519,Z4150,Z519,Z519⟩,(R u82 Z1332 82),(R Z2220 u123 123),Z3620⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u93 Z1529 93),Z2511,Z3854⟩,⟨Z960,(R u34 Z1813 34),Z2795,Z3947⟩⟩,⟨⟨⟨Z316,Z4072,Z316,Z316⟩,Z1208,Z2064,Z3399⟩,⟨Z558,(R (R Z1389 u95 95) u123 123),Z2247,Z3688⟩,⟨(R u48 Z792 48),Z1644,(R (R Z2616 u55 55) u59 59),Z3882⟩,⟨(R u82 Z999 82),Z1868,(R (R Z2907 u119 119) u128 128),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3996,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1081 18),(R u98 Z1942 98),Z3007⟩,⟨⟨(R u1 Z417 1),(R Z4109 u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1234,(R u34 Z2131 34),Z3521⟩,⟨(R u93 Z647 93),Z1424,(R u62 (R u48 Z2341 48) 62),Z3761⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2679,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4020,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,Z1985,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z459,(R Z4129 u109 109),Z459,Z459⟩,(R u18 Z1302 18),Z2174,Z3575⟩,⟨Z724,(R u93 Z1490 93),(R u48 Z2446 48),Z3816⟩,⟨Z922,Z1789,(R (R Z2722 u55 55) u61 61),(R Z3933 u76 76)⟩⟩,⟨⟨⟨Z293,Z4042,Z293,Z293⟩,Z1184,(R u48 Z2029 48),Z3321⟩,⟨⟨Z525,Z4156,Z525,Z525⟩,Z1343,(R u48 Z2224 48),Z3639⟩,⟨Z778,Z1540,Z2541,Z3861⟩,⟨Z964,(R u98 Z1829 98),Z2859,Z3953⟩⟩,⟨⟨⟨Z320,(R Z4076 u121 121),Z320,Z320⟩,Z1213,Z2076,Z3445⟩,⟨(R Z562 u76 76),Z1394,(R (R Z2275 u76 76) u112 112),Z3704⟩,⟨(R u48 Z797 48),(R (R Z1654 u95 95) u128 128),(R (R Z2641 u119 119) u123 123),Z3886⟩,⟨(R u82 Z1010 82),Z1882,Z2920,Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3978 u121 121),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1027,(R u34 Z1906 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z378,Z4088,Z378,Z378⟩,Z1218,Z2088,Z3463⟩,⟨Z590,Z1401,(R Z2299 u61 61),Z3722⟩,⟨(R (R Z825 u76 76) u112 112),(R u34 (R u1 Z1663 1) 34),Z2652,Z3899⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4005,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1094 18),(R u98 Z1950 98),Z3085⟩,⟨⟨(R u1 Z426 1),Z4116,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1260 u29 29),(R u98 Z2151 98),Z3540⟩,⟨(R Z666 u109 109),Z1438,(R (R (R Z2379 u109 109) u112 112) u126 126),Z3774⟩,⟨(R u82 Z901 82),Z1763,Z2691,(R Z3919 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4027,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1151 u31 31) u55 55),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u62 Z3195 62)⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R Z4143 u117 117),(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,(R u82 Z1319 82),(R Z2196 u59 59),Z3601⟩,⟨Z746,Z1500,(R u48 Z2457 48),Z3830⟩,⟨Z936,(R Z1795 u97 97),Z2756,(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z306,(R Z4047 u121 121),Z306,Z306⟩,Z1192,Z2043,Z3333⟩,⟨⟨Z532,Z4163,Z532,Z532⟩,(R (R Z1364 u31 31) u59 59),Z2231,Z3651⟩,⟨Z783,Z1623,(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨(R u18 Z974 18),(R u98 Z1841 98),(R (R Z2881 u55 55) u64 64),(R Z3958 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3983,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u93 Z1051 93),(R u34 Z1918 34),(R u62 Z2966 62)⟩,⟨⟨(R Z400 u71 71),(R Z4097 u121 121),(R Z400 u71 71),(R Z400 u71 71)⟩,Z1225,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3488⟩,⟨Z622,Z1407,(R u48 Z2330 48),Z3735⟩,⟨Z830,(R u34 Z1723 34),Z2656,Z3904⟩⟩,⟨⟨⟨Z158,Z4009,Z158,Z158⟩,(R u82 Z1113 82),Z1962,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4120,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u93 Z1273 93),(R u98 Z2158 98),Z3547⟩,⟨Z694,(R Z1445 u76 76),(R u63 (R u48 Z2392 48) 63),Z3794⟩,⟨(R u82 Z907 82),Z1768,Z2697,(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z276,(R Z4031 u121 121),Z276,Z276⟩,Z1156,(R u48 Z2016 48),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z516,(R Z4147 u121 121),Z516,Z516⟩,(R u82 Z1328 82),Z2211,Z3616⟩,⟨(R Z750 u31 31),(R Z1521 u29 29),(R (R u48 Z2461 48) u64 64),Z3837⟩,⟨Z950,(R u34 Z1802 34),(R u62 Z2767 62),Z3943⟩⟩,⟨⟨⟨Z310,Z4068,Z310,Z310⟩,Z1200,Z2056,Z3341⟩,⟨Z555,Z1370,(R u48 Z2240 48),Z3680⟩,⟨(R u48 Z787 48),(R (R Z1631 u31 31) u64 64),Z2594,Z3879⟩,⟨(R u18 Z985 18),Z1860,Z2898,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3993,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1072 u117 117),(R u98 Z1936 98),(R u62 Z2977 62)⟩,⟨⟨Z406,Z4106,Z406,Z406⟩,Z1231,(R u34 Z2122 34),Z3496⟩,⟨(R Z643 u29 29),Z1414,(R u62 Z2335 62),Z3758⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1737 98),Z2671,Z3910⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4013,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1120 82),(R Z1982 u55 55),Z3117⟩,⟨⟨(R u65 Z450 65),(R Z4126 u109 109),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1293 18),Z2166,Z3561⟩,⟨Z720,(R u93 Z1481 93),(R u63 Z2399 63),Z3803⟩,⟨(R u82 Z914 82),Z1778,Z2710,(R Z3929 u76 76)⟩⟩,⟨⟨⟨Z283,Z4038,Z283,Z283⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u48 Z2025 48),Z3317⟩,⟨⟨Z520,(R Z4153 u117 117),Z520,Z520⟩,(R u82 Z1334 82),(R (R Z2221 u111 111) u123 123),Z3632⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u93 Z1532 93),Z2512,Z3858⟩,⟨Z961,(R u98 Z1826 98),(R (R Z2800 u117 117) u126 126),Z3949⟩⟩,⟨⟨⟨Z317,Z4073,Z317,Z317⟩,Z1210,Z2065,Z3434⟩,⟨(R Z559 u76 76),(R (R Z1390 u95 95) u123 123),Z2252,Z3691⟩,⟨(R u48 Z793 48),Z1646,(R (R Z2619 u55 55) u59 59),Z3883⟩,⟨(R u82 Z1000 82),Z1872,(R (R Z2909 u119 119) u128 128),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3997 u109 109),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1083 18),(R u98 Z1943 98),(R (R Z3012 u121 121) u126 126)⟩,⟨⟨(R u1 Z420 1),Z4110,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1235,(R u34 Z2132 34),Z3524⟩,⟨(R u93 Z650 93),Z1425,(R u62 (R u48 Z2343 48) 62),Z3762⟩,⟨(R u82 (R u65 Z866 65) 82),Z1746,Z2680,Z3914⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4022,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1130,(R (R Z2005 u111 111) u119 119),(R Z3121 u123 123)⟩,⟨⟨Z491,(R (R Z4130 u109 109) u121 121),Z491,Z491⟩,(R u18 Z1303 18),Z2179,Z3577⟩,⟨Z725,(R u125 (R u93 Z1491 93) 125),(R u48 Z2448 48),Z3823⟩,⟨Z924,Z1790,(R (R Z2724 u55 55) u61 61),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4043,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1187,(R u48 Z2031 48),Z3323⟩,⟨⟨Z528,(R Z4158 u117 117),Z528,Z528⟩,Z1344,Z2226,Z3641⟩,⟨Z779,(R Z1552 u126 126),(R u34 (R u18 Z2551 18) 34),Z3863⟩,⟨Z966,(R u98 Z1836 98),Z2871,Z3954⟩⟩,⟨⟨⟨Z323,Z4077,Z323,Z323⟩,Z1214,Z2077,Z3447⟩,⟨(R Z563 u76 76),Z1395,Z2283,Z3706⟩,⟨Z805,(R (R Z1655 u95 95) u128 128),(R (R Z2642 u119 119) u123 123),(R Z3895 u76 76)⟩,⟨(R u82 Z1011 82),(R (R (R Z1899 u97 97) u109 109) u117 117),Z2921,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3979,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R u34 Z1910 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z379,Z4091,Z379,Z379⟩,Z1222,Z2094,Z3464⟩,⟨Z618,Z1403,(R Z2300 u61 61),Z3724⟩,⟨(R (R Z826 u76 76) u112 112),(R u34 (R u1 Z1666 1) 34),Z2653,Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4006,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1103 82),Z1955,Z3087⟩,⟨⟨(R u65 Z434 65),Z4117,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1262 93),(R u98 Z2152 98),Z3542⟩,⟨Z671,(R Z1441 u76 76),(R u63 (R u48 Z2385 48) 63),Z3787⟩,⟨(R u82 Z902 82),Z1764,Z2693,(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4028,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1153 u31 31) u55 55),Z2011,(R u62 Z3196 62)⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R Z4144 u117 117),(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R u82 Z1322 82),Z2198,Z3613⟩,⟨(R Z747 u31 31),(R u62 Z1513 62),(R (R u48 Z2458 48) u64 64),Z3831⟩,⟨Z937,(R Z1796 u97 97),Z2757,Z3940⟩⟩,⟨⟨⟨Z307,Z4048,Z307,Z307⟩,Z1196,Z2044,Z3335⟩,⟨⟨Z550,(R Z4165 u121 121),Z550,Z550⟩,(R (R Z1366 u31 31) u59 59),Z2233,Z3661⟩,⟨(R u48 Z784 48),(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨(R u18 Z981 18),Z1852,(R (R Z2883 u55 55) u64 64),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1052,(R u34 Z1922 34),Z2969⟩,⟨⟨(R Z402 u71 71),Z4099,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1226,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3489⟩,⟨Z631,Z1411,(R u48 Z2331 48),Z3738⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R Z1729 u2 2) 34),Z2664,Z3906⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4010,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z1114 82),Z1965,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z4121 u121 121),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1285 u121 121),(R u98 Z2160 98),Z3553⟩,⟨Z695,(R Z1446 u76 76),(R u63 Z2394 63),Z3799⟩,⟨(R u82 Z909 82),Z1769,Z2699,(R Z3925 u76 76)⟩⟩,⟨⟨⟨Z277,Z4032,Z277,Z277⟩,(R (R Z1176 u71 71) u95 95),(R u48 Z2019 48),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z517,(R Z4148 u121 121),Z517,Z517⟩,(R u82 Z1329 82),(R (R Z2217 u111 111) u123 123),Z3618⟩,⟨Z751,(R u93 Z1527 93),Z2488,Z3848⟩,⟨Z951,(R u34 Z1810 34),(R u62 Z2768 62),Z3944⟩⟩,⟨⟨⟨Z314,(R Z4069 u109 109),Z314,Z314⟩,Z1202,(R Z2059 u112 112),Z3385⟩,⟨Z556,Z1375,(R u48 Z2241 48),Z3684⟩,⟨(R u48 Z790 48),(R Z1632 u64 64),Z2598,Z3880⟩,⟨(R u82 Z997 82),Z1866,Z2904,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3994,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,(R u98 Z1937 98),(R u62 Z2978 62)⟩,⟨⟨(R u1 Z411 1),Z4107,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1232,(R u34 Z2125 34),Z3498⟩,⟨Z645,Z1418,(R u62 Z2337 62),Z3759⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1739 98),Z2673,Z3911⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4014,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1121 82),(R Z1983 u55 55),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),(R Z4127 u109 109),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1297 18),Z2170,Z3572⟩,⟨Z721,(R u125 (R u93 Z1482 93) 125),(R u63 Z2401 63),Z3806⟩,⟨(R u82 (R Z916 u66 66) 82),Z1779,Z2719,(R (R Z3930 u76 76) u109 109)⟩⟩,⟨⟨⟨Z287,Z4039,Z287,Z287⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u48 Z2026 48),Z3318⟩,⟨⟨Z522,Z4154,Z522,Z522⟩,Z1337,(R (R Z2222 u111 111) u123 123),Z3633⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u93 Z1534 93),Z2513,Z3859⟩,⟨Z962,(R u98 Z1827 98),(R (R Z2801 u117 117) u126 126),Z3950⟩⟩,⟨⟨⟨Z318,(R Z4074 u117 117),Z318,Z318⟩,Z1211,Z2067,Z3437⟩,⟨(R Z560 u76 76),(R (R Z1392 u95 95) u123 123),Z2257,Z3697⟩,⟨(R u48 Z795 48),Z1649,(R (R Z2620 u55 55) u59 59),Z3884⟩,⟨(R u82 Z1007 82),Z1874,(R (R Z2910 u119 119) u128 128),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3998 u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1087 18),(R u98 Z1944 98),(R (R Z3013 u121 121) u126 126)⟩,⟨⟨(R u1 Z421 1),(R Z4111 u121 121),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1239,(R u34 Z2134 34),Z3525⟩,⟨(R u93 Z652 93),Z1427,(R u62 (R u48 Z2345 48) 62),Z3763⟩,⟨(R u18 Z890 18),Z1751,Z2681,(R Z3915 u121 121)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4023,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1132,(R (R Z2006 u71 71) u111 111),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z495,(R Z4131 u109 109),Z495,Z495⟩,(R u18 Z1305 18),(R Z2191 u59 59),Z3578⟩,⟨Z726,(R u125 (R u93 Z1492 93) 125),(R u48 Z2450 48),Z3826⟩,⟨Z926,Z1791,(R (R Z2726 u55 55) u61 61),(R (R Z3935 u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4044,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1189,Z2034,Z3325⟩,⟨⟨Z529,(R (R Z4159 u117 117) u121 121),Z529,Z529⟩,Z1349,(R u48 Z2228 48),Z3642⟩,⟨Z780,Z1606,(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨Z967,(R u98 Z1837 98),Z2875,Z3955⟩⟩,⟨⟨⟨Z353,Z4079,Z353,Z353⟩,Z1215,Z2080,Z3456⟩,⟨Z564,Z1398,Z2285,Z3716⟩,⟨Z806,(R (R Z1656 u95 95) u128 128),(R (R Z2645 u119 119) u123 123),Z3896⟩,⟨(R u82 Z1012 82),(R (R (R Z1903 u97 97) u109 109) u117 117),Z2922,Z3975⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
