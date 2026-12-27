import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2536600 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 12685090997) (lf 68725718605853) (lf 3490145)) (node (lf 14362787991) (lf 103916399599773) (lf 1908841) (lf 133050571571216)) (node (lf 1876141) (lf 128656686547147) (lf 66528305946681) (lf 16241279011)) (node (lf 11611234445) (lf 7852466261) (lf 3457327) (lf 128657222615126))) (node (node (lf 5033517067) (lf 101167352037526) (lf 6510338127) (lf 3178861)) (node (lf 14631010459) (lf 696397) (lf 130307900334283) (lf 15435874328)) (node (lf 15503532199) (lf 15906513101) (lf 3195139) (lf 11677958190)) (node (lf 792729753094504590) (lf 48934106587159) (lf 3440955) (lf 16241279072))) (node (node (lf 13892722831) (lf 12416614568) (lf 63229100089443) (lf 3506553)) (node (lf 10551960966121102950414) (lf 127008023060679) (lf 15906709681) (lf 15369207836)) (node (lf 15637749927) (lf 53331750412365) (lf 3178773) (lf 119859250413626)) (node (lf 11879653521) (lf 53332287348821) (lf 3342661) (lf 15436054630))) (node (node (lf 3422740499) (lf 103366643761306) (lf 1892455) (lf 9663873040)) (node (lf 6509830173) (lf 14027399367) (lf 134156727894226) (lf 1875998)) (node (lf 129205167038635) (lf 102157552558725185994768402) (lf 3178789) (lf 1015875)) (node (lf 133603213631667) (lf 12765570287955624935450) (lf 3293523) (lf 133603213631667)))) (node (node (node (lf 1630345) (lf 1499191) (lf 53332555702301) (lf 3309923)) (node (lf 32437673631771) (lf 4094042145) (lf 13282196222757233557544) (lf 245784)) (node (lf 30239724216359) (lf 6241755211) (lf 1693419987324829752) (lf 102266258800686)) (node (lf 12684992653) (lf 7852433429) (lf 3162419) (lf 14630518874))) (node (node (lf 112161730035853) (lf 66524279136309) (lf 6376087583) (lf 3285391)) (node (lf 85837127663781805736280084) (lf 1745097) (lf 129758144512170) (lf 1015832)) (node (lf 15503646887) (lf 44535523139655) (lf 3293443) (lf 117659958689846)) (node (lf 1450033) (lf 12617996333166656798742) (lf 3375425) (lf 15436914790))) (node (node (lf 44532435656719) (lf 33539064422427) (lf 133606435250403) (lf 3375485)) (node (lf 18144022470673) (lf 14430101703) (lf 1908913) (lf 10469965852)) (node (lf 8560118009301034123400) (lf 53331750363153) (lf 3424537) (lf 126456320278586)) (node (lf 63225610018867) (lf 66526426882073) (lf 3424585) (lf 1015928))) (node (node (lf 5570453523) (lf 4094124077) (lf 56631493189671) (lf 95667175669776)) (node (lf 1319068) (lf 15638143177) (lf 133605831098546) (lf 983070)) (node (lf 128655344107691) (lf 133605092925651) (lf 3309861) (lf 13825253454)) (node (lf 1482805) (lf 120410684874907) (lf 3424599) (lf 1482805)))) (node (node (node (lf 1368215) (lf 1396146674501828646) (lf 121510733455517) (lf 3506535)) (node (lf 50029859659795) (lf 175925887369248) (lf 1925227) (lf 12482723864)) (node (lf 10846928735012546469922) (lf 7315529805) (lf 68726792364093) (lf 119858445107246)) (node (lf 26941189349391) (lf 14295916693) (lf 3359031) (lf 128657491050586))) (node (node (lf 43432789811215) (lf 66524279136297) (lf 53332555800657) (lf 3424627)) (node (lf 121508719763613) (lf 1630279) (lf 68726792478797) (lf 100066027552796)) (node (lf 2751782921) (lf 12322848423588720623630) (lf 3482023) (lf 15369420854)) (node (lf 3288702993) (lf 118211661586583) (lf 3506497) (lf 16242221170))) (node (node (lf 7674566190327676371080) (lf 1414163272302936090) (lf 827491) (lf 3506557)) (node (lf 2214846489) (lf 5973286983) (lf 64329148555315) (lf 12214255646)) (node (lf 58827831877675) (lf 14027448465) (lf 3490077) (lf 13825065027)) (node (lf 63225878470707) (lf 53332287234073) (lf 3457359) (lf 63225878470707))) (node (node (lf 30238650343447) (lf 68723570860061) (lf 1612345298024710182) (lf 113259361976336)) (node (lf 417827) (lf 99739700883462732043010058) (lf 66528306159669) (lf 12482723875)) (node (lf 3020251149) (lf 133055269994707) (lf 3260711) (lf 133054732320846)) (node (lf 4094107701) (lf 120960977551514) (lf 3391835) (lf 4094107701)))) (node (node (node (lf 2885804043) (lf 828762948696850582) (lf 121510666272924) (lf 3359083)) (node (lf 85231410240267290920763402) (lf 680003) (lf 1630362445917470762) (lf 14630469656)) (node (lf 11745435815) (lf 14832738507) (lf 1711436585126035516) (lf 126455514972206)) (node (lf 1360113478899384334) (lf 16443482325) (lf 3522871) (lf 827488))) (node (node (lf 43433863536651) (lf 3825541145) (lf 12986944728738600452128) (lf 3252619)) (node (lf 18144022421519) (lf 12027736546106405347394) (lf 15906726093) (lf 117658213859356)) (node (lf 3825541129) (lf 114363102478478) (lf 3178765) (lf 12214829110)) (node (lf 97318524493969) (lf 972895731106496662) (lf 3195205) (lf 1876092))) (node (node (lf 1543675923) (lf 103916399583387) (lf 1876195) (lf 3441023)) (node (lf 6509830175) (lf 5436416009) (lf 1666395641519685682) (lf 14362001438)) (node (lf 90068884478223274941366282) (lf 63227623530515) (lf 3440927) (lf 15435874371)) (node (lf 92487031319405306755432466) (lf 1794139) (lf 3260753) (lf 92487031319405306755432466))) (node (node (lf 47830836371475) (lf 8389107757) (lf 127558852821190) (lf 9664503824)) (node (lf 1417385) (lf 129206509478091) (lf 112434528969722038816768052) (lf 14630469667)) (node (lf 7315267629) (lf 6241820755) (lf 3309867) (lf 14362083414)) (node (lf 7852236853) (lf 53332555817037) (lf 3318163) (lf 7852236853))))) (node (node (node (node (lf 1171593) (lf 16443187381) (lf 68725987057749) (lf 3514795)) (node (lf 84628054252200188107210772) (lf 103915929829532) (lf 66527500755017) (lf 9664659472)) (node (lf 1876149) (lf 128657491853515) (lf 1693419988130267224) (lf 983075)) (node (lf 15906218155) (lf 5973385237) (lf 3522863) (lf 133055269191766))) (node (node (lf 9887797121271134789642) (lf 100617260679318) (lf 6510338079) (lf 3244397)) (node (lf 14631256219) (lf 827477) (lf 130307900137643) (lf 15704342552)) (node (lf 12282355879) (lf 15906611405) (lf 3227907) (lf 102266795671606)) (node (lf 96768768688270) (lf 47834326425623) (lf 3506491) (lf 983136))) (node (node (lf 113811198713999) (lf 1531963) (lf 106993846205060452603936802) (lf 3539321)) (node (lf 10551960965571011592206) (lf 14430052551) (lf 1941713) (lf 126454307012636)) (node (lf 12416589993) (lf 53331750412361) (lf 3277077) (lf 12483035194)) (node (lf 797232803100295312) (lf 53332287348809) (lf 3162439) (lf 15704457322))) (node (node (lf 5570224147) (lf 102816283967642) (lf 57731273482311) (lf 85771570872336)) (node (lf 53328528744465) (lf 14564270279) (lf 134156727894194) (lf 15435874334)) (node (lf 129205167055019) (lf 102158438002440724053245970) (lf 3195173) (lf 117661569302606)) (node (lf 102266796671155) (lf 12765570287405265141786) (lf 3342675) (lf 102266796671155)))) (node (node (node (lf 1237135) (lf 31339772796951) (lf 68725987057693) (lf 3342691)) (node (lf 50029859676187) (lf 3825606689) (lf 15638257865) (lf 286744)) (node (lf 56628003282983) (lf 7315497035) (lf 68727329366109) (lf 11677491246)) (node (lf 8707709976289488486540) (lf 14564368595) (lf 3277107) (lf 14630559834))) (node (node (lf 1171471) (lf 3825655849) (lf 6376054863) (lf 3482023)) (node (lf 85837127663781805736280076) (lf 1745101) (lf 129758144315562) (lf 10469228572)) (node (lf 1384489) (lf 44535523139599) (lf 3326211) (lf 119858981978166)) (node (lf 3288719405) (lf 12617996332616565440534) (lf 3408193) (lf 15704342629))) (node (node (lf 82209907429036952849072140) (lf 32439015923739) (lf 128658297356515) (lf 3391869)) (node (lf 2214846493) (lf 15503843527) (lf 1712305) (lf 10469998620)) (node (lf 1400875) (lf 12396576851988690042896) (lf 3490073) (lf 128655343566906)) (node (lf 63225878454323) (lf 66526963769429) (lf 3244363) (lf 63225878454323))) (node (node (lf 10182981059645553156114) (lf 4094124061) (lf 1612345848116297798) (lf 100065222246416)) (node (lf 1319056) (lf 1663051) (lf 2007157) (lf 1015838)) (node (lf 1417261) (lf 133605361361107) (lf 3326245) (lf 15369617486)) (node (lf 3825639475) (lf 120960977617098) (lf 3490135) (lf 3825639475)))) (node (node (node (lf 1630359) (lf 1396146674501828630) (lf 121510733389981) (lf 3211625)) (node (lf 32437673615371) (lf 175925618933792) (lf 59930565173291) (lf 548888)) (node (lf 10847144907794660253730) (lf 5436448781) (lf 1711436585663037532) (lf 11677728814)) (node (lf 26941189316623) (lf 14832836821) (lf 3408183) (lf 133055537627226))) (node (node (lf 43433863553039) (lf 66524279136281) (lf 53332555735073) (lf 3506547)) (node (lf 8117288054694580748428) (lf 47834058006599) (lf 68726792478765) (lf 102265050841116)) (node (lf 3825606697) (lf 12322848423588720590862) (lf 3514795) (lf 126456051843126)) (node (lf 3288670225) (lf 118761685926086) (lf 3522881) (lf 983141))) (node (node (lf 7674638247921714299016) (lf 11584825526706189451290) (lf 860261) (lf 3359103)) (node (lf 53328528793625) (lf 7047028807) (lf 64329148424243) (lf 12482723870)) (node (lf 58827831894059) (lf 1728595) (lf 3522845) (lf 14362001475)) (node (lf 63225610002451) (lf 66526963769369) (lf 3490127) (lf 63225610002451))) (node (node (lf 47830836387863) (lf 4094074909) (lf 128108608643271) (lf 117657408552976)) (node (lf 811043) (lf 99740291179273090748661770) (lf 68727329415221) (lf 548899)) (node (lf 7315234859) (lf 133055538430163) (lf 3309863) (lf 13825409102)) (node (lf 3825639445) (lf 120410617757850) (lf 3440987) (lf 3825639445)))) (node (node (node (lf 5033287691) (lf 101167352135846) (lf 121510263619740) (lf 3391851)) (node (lf 85232590957988797898440714) (lf 811075) (lf 1630362445917274154) (lf 786456)) (node (lf 127005338443943) (lf 15906480331) (lf 3129438) (lf 128654538260526)) (node (lf 1360112928808026126) (lf 16443416725) (lf 3211577) (lf 1876064))) (node (node (lf 43433863667727) (lf 8120639529) (lf 12986944728738332016672) (lf 3375481)) (node (lf 17044242358287) (lf 118211393167559) (lf 15906726061) (lf 119857237147676)) (node (lf 7046897705) (lf 114363102445710) (lf 3244303) (lf 12482797626)) (node (lf 11879702697) (lf 118761685827734) (lf 3227973) (lf 128658296356966))) (node (node (lf 1812111379) (lf 102816351084699) (lf 1908965) (lf 3473791)) (node (lf 18143888220177) (lf 7047159881) (lf 1666395090623021106) (lf 14630469662)) (node (lf 90068884532266470469812234) (lf 63228026216531) (lf 3473695) (lf 15704342595)) (node (lf 102816619602099) (lf 51133398278171) (lf 3342673) (lf 102816619602099))) (node (node (lf 47832447049751) (lf 8389107741) (lf 127558852821158) (lf 15369109520)) (node (lf 1482921) (lf 129207314784459) (lf 112434676543674628493180980) (lf 786467)) (node (lf 7315365933) (lf 7852433491) (lf 3326251) (lf 14362124374)) (node (lf 12416622771) (lf 68725987057755) (lf 3375457) (lf 12416622771))))) (node (node (node (node (lf 1237129) (lf 16443220149) (lf 53332555767837) (lf 3539297)) (node (lf 84628054252200188107210760) (lf 4094107697) (lf 66527500754985) (lf 9664692240)) (node (lf 125356406571176) (lf 1679437) (lf 1693419988130267192) (lf 1015843)) (node (lf 12685025453) (lf 7852499029) (lf 3211569) (lf 14362280022))) (node (node (lf 95118293082253) (lf 1515577) (lf 6376087639) (lf 3309933)) (node (lf 1286173) (lf 11953940565911115726914) (lf 129207851638955) (lf 16241279000)) (node (lf 127005875364007) (lf 14832738445) (lf 3260675) (lf 12214362166)) (node (lf 96768768655502) (lf 12617996333166656897094) (lf 3522875) (lf 1015904))) (node (node (lf 13892968591) (lf 33539064487979) (lf 106994141352965631956762658) (lf 3187075)) (node (lf 1318945) (lf 15503794375) (lf 1941681) (lf 128653330300956)) (node (lf 12416524425) (lf 53331750412305) (lf 3211543) (lf 12483076154)) (node (lf 1466419) (lf 66526963769431) (lf 3211591) (lf 15704490090))) (node (node (lf 3422773267) (lf 1548349) (lf 57731273482279) (lf 9663922192)) (node (lf 6509830169) (lf 15638012103) (lf 134156727763122) (lf 15704342558)) (node (lf 102266259734699) (lf 102158438020455122562727954) (lf 3227941) (lf 119860592590926)) (node (lf 133053122248883) (lf 121510733439179) (lf 3359063) (lf 133053122248883)))) (node (node (node (lf 1368207) (lf 31339772698647) (lf 105180088500219139439820828) (lf 3424615)) (node (lf 50031738724379) (lf 175925887434800) (lf 15638257833) (lf 11677319192)) (node (lf 56628540153895) (lf 5167996941) (lf 68727329366077) (lf 113261375242286)) (node (lf 1433647) (lf 14832804051) (lf 3309875) (lf 15369715802))) (node (node (lf 17043571204107) (lf 3825655833) (lf 6376054815) (lf 3359091)) (node (lf 103914654638235) (lf 1876173) (lf 129207784521898) (lf 10469269532)) (node (lf 3288670247) (lf 44535523106831) (lf 3350935) (lf 12214599734)) (node (lf 3288719401) (lf 119311441748167) (lf 3440961) (lf 15705350250))) (node (node (lf 82209907429036952849055752) (lf 1414163272303001642) (lf 133056343867619) (lf 3416479)) (node (lf 53328528793629) (lf 15503909063) (lf 129757943038128) (lf 286750)) (node (lf 32438747504683) (lf 14027448525) (lf 3522841) (lf 12483231802)) (node (lf 63225475784723) (lf 53332287332377) (lf 3342667) (lf 63225475784723))) (node (node (lf 1237015) (lf 8389107771) (lf 1612345848116297766) (lf 102264245534736)) (node (lf 319523) (lf 58829979639883) (lf 68727597867123) (lf 11677319203)) (node (lf 3288703019) (lf 133605361377491) (lf 3162407) (lf 126457662455886)) (node (lf 4094074931) (lf 990912328639266970) (lf 3539287) (lf 4094074931)))) (node (node (node (lf 1630375) (lf 1396146674501730326) (lf 121510666338508) (lf 3309929)) (node (lf 50029859659787) (lf 581699) (lf 58830516477995) (lf 13825064984)) (node (lf 10847144912192706764834) (lf 7315628109) (lf 1711436585663037500) (lf 11677769774)) (node (lf 1360113478899417126) (lf 16443449557) (lf 3424567) (lf 14630715482))) (node (node (lf 25840603750411) (lf 3825639449) (lf 12986944728738600517712) (lf 3539315)) (node (lf 8117414157133615939732) (lf 56630687899719) (lf 13429720636300764741676) (lf 10469531676)) (node (lf 3288670217) (lf 12322848423038629232654) (lf 3547567) (lf 128655075131446)) (node (lf 11215841098488869093392) (lf 972895731106496662) (lf 3547567) (lf 1876088))) (node (node (lf 7674638256168252850316) (lf 1414162721943142426) (lf 893029) (lf 3383707)) (node (lf 2214846481) (lf 5973352521) (lf 1666395641519816786) (lf 548894)) (node (lf 58827026554891) (lf 63227757764691) (lf 3359007) (lf 14630469699)) (node (lf 92484965266054652776169490) (lf 66526426767385) (lf 3539279) (lf 92484965266054652776169490))) (node (node (lf 47832447000599) (lf 8389107765) (lf 128108608413863) (lf 119856431841296)) (node (lf 434217) (lf 99740291233316286277107722) (lf 68727597867093) (lf 13825064995)) (node (lf 4094042157) (lf 1744981) (lf 3162411) (lf 13825441870)) (node (lf 7852204085) (lf 1810525) (lf 3490139) (lf 7852204085)))) (node (node (node (lf 2885902347) (lf 101167352135830) (lf 6510338139) (lf 3441003)) (node (lf 120409073885339) (lf 598083) (lf 13355929156955920744490) (lf 827416)) (node (lf 12282306727) (lf 13758980237) (lf 3162371) (lf 133052584837166)) (node (lf 792729753094504590) (lf 1761367) (lf 3359035) (lf 15435874400))) (node (node (lf 9961593105863934074890) (lf 8120639513) (lf 12986944727638820388896) (lf 3424633)) (node (lf 10551960966121102983190) (lf 127007486189767) (lf 1067481769849749676) (lf 10469769244)) (node (lf 11879653543) (lf 113813011087502) (lf 3457297) (lf 113262180548666)) (node (lf 11879702673) (lf 118211594469526) (lf 3260741) (lf 133056342933606))) (node (node (lf 3422724115) (lf 103366643826858) (lf 1941733) (lf 3506559)) (node (lf 53328528777241) (lf 7047028745) (lf 134706483716307) (lf 786462)) (node (lf 102816082665643) (lf 63227757748243) (lf 3490079) (lf 16241279043)) (node (lf 133602945179827) (lf 12765570287955625001034) (lf 3162451) (lf 133602945179827))) (node (node (lf 10256777044238889312274) (lf 68723570745373) (lf 127558852591782) (lf 126453501706256)) (node (lf 1876137) (lf 129207314800843) (lf 134706483601589) (lf 15435874339)) (node (lf 11879686315) (lf 5704933397) (lf 3359023) (lf 15369683030)) (node (lf 12685058227) (lf 53332555816989) (lf 3408225) (lf 12685058227))))) (node (node (node (node (lf 1368201) (lf 9002857885867424759956) (lf 68725987057741) (lf 3162467)) (node (lf 1269787) (lf 4094107681) (lf 13282128667113555558440) (lf 10469212184)) (node (lf 1368103) (lf 5436448843) (lf 1693419988130136120) (lf 100067235512366)) (node (lf 11879686285) (lf 6241820693) (lf 3244337) (lf 14362312790))) (node (node (lf 112161729937549) (lf 3825655861) (lf 6376087631) (lf 3342701)) (node (lf 33537319477275) (lf 1679561) (lf 129758144512202) (lf 983064)) (node (lf 15503581351) (lf 1695823) (lf 3285391) (lf 113261912113206)) (node (lf 96218677297294) (lf 12617996333166656897046) (lf 3350935) (lf 15435874405))) (node (node (lf 1187857) (lf 33539064487963) (lf 106994141370980030466244642) (lf 3219847)) (node (lf 18144022470681) (lf 127008023109831) (lf 1908945) (lf 133051376877596)) (node (lf 15637881001) (lf 53331750395921) (lf 3375385) (lf 15369453626)) (node (lf 32439284441139) (lf 53332287348761) (lf 3342663) (lf 16241328242))) (node (node (lf 5570256915) (lf 4094124085) (lf 57731273252903) (lf 9663963152)) (node (lf 6509830161) (lf 14564335817) (lf 1099011914909499570) (lf 16241279006)) (node (lf 128654538801323) (lf 120410953392339) (lf 3260709) (lf 13825212494)) (node (lf 133053390684339) (lf 121510733373595) (lf 3408215) (lf 133053390684339)))) (node (node (node (lf 1630351) (lf 30239992635415) (lf 105181121517887267174711324) (lf 3457383)) (node (lf 32437673615379) (lf 175925887434784) (lf 1049465172316979368) (lf 12214255640)) (node (lf 56628540203047) (lf 6241787981) (lf 68727329235005) (lf 117659421818926)) (node (lf 26941189349415) (lf 16443416787) (lf 3326259) (lf 126458467762266))) (node (node (lf 25840603766799) (lf 8120639543) (lf 6375989279) (lf 3391859)) (node (lf 103914386186381) (lf 125358554317000) (lf 1941613) (lf 95667980976156)) (node (lf 3825541159) (lf 12322848423588720623686) (lf 3449251) (lf 12214640694)) (node (lf 3288719377) (lf 119311441748119) (lf 3473729) (lf 16241279077))) (node (node (lf 6493974569610265067656) (lf 1414163272303001626) (lf 133056612303075) (lf 3441021)) (node (lf 18144022437905) (lf 5436416071) (lf 1990771) (lf 11677319198)) (node (lf 58827026571307) (lf 14027448521) (lf 3244315) (lf 12483264570)) (node (lf 32439284424723) (lf 66526963769417) (lf 3359055) (lf 32439284424723))) (node (node (lf 17044108140563) (lf 68723570860077) (lf 1612345848116068390) (lf 9664225296)) (node (lf 352291) (lf 58829174300683) (lf 66528306159701) (lf 12214255651)) (node (lf 4094009387) (lf 119861130461395) (lf 3211559) (lf 128656685744206)) (node (lf 7852171315) (lf 120960977617050) (lf 3359067) (lf 7852171315)))) (node (node (node (lf 1812062219) (lf 1396146124410372118) (lf 121510666338460) (lf 3342697)) (node (lf 50031738740763) (lf 614467) (lf 1630362445917470794) (lf 14362001432)) (node (lf 100617059377319) (lf 14027432139) (lf 1711436585662906428) (lf 15369355310)) (node (lf 1360113478899417102) (lf 14564368533) (lf 3506487) (lf 14630748250))) (node (node (lf 43432789794827) (lf 8120639541) (lf 12986944728738600517664) (lf 3309941)) (node (lf 8117414155484147122316) (lf 56630687948871) (lf 13429788191944442740780) (lf 113260167282716)) (node (lf 7046832169) (lf 114363102478534) (lf 3383707) (lf 12214796342)) (node (lf 11879702701) (lf 118761685926038) (lf 3178821) (lf 1015909))) (node (node (lf 7674638256168252850312) (lf 103916399648939) (lf 958565) (lf 3408255)) (node (lf 53328528793617) (lf 7047094345) (lf 1666395641519816754) (lf 13825064990)) (node (lf 90067113590792198824411146) (lf 63228026200147) (lf 3408159) (lf 786499)) (node (lf 92487031301390908245950482) (lf 14564360392) (lf 3244369) (lf 92487031301390908245950482))) (node (node (lf 30238650327059) (lf 4094009373) (lf 127008828350631) (lf 9664462864)) (node (lf 10773348927599370633250) (lf 120410416455883) (lf 68727597867061) (lf 14362001443)) (node (lf 3288702989) (lf 5973385299) (lf 3244331) (lf 119861129461846)) (node (lf 4094074901) (lf 53332555817045) (lf 3244381) (lf 4094074901)))) (node (node (node (lf 5033385995) (lf 828762948696850582) (lf 6510338135) (lf 3457387)) (node (lf 12483526811) (lf 630857) (lf 1630361895557480490) (lf 1875992)) (node (lf 127005875314855) (lf 14832771277) (lf 3187075) (lf 11677925422)) (node (lf 96768768688294) (lf 48934106587207) (lf 3391803) (lf 15704342624))) (node (node (lf 11745239183) (lf 94300641405253634983526424) (lf 1859683) (lf 3449251)) (node (lf 10551960966121102983182) (lf 13893181639) (lf 1941737) (lf 10469810204)) (node (lf 12416524455) (lf 1712209) (lf 3490065) (lf 117660227125306)) (node (lf 11879686289) (lf 1777753) (lf 3293509) (lf 15436021862))) (node (node (lf 1812127763) (lf 103366643826842) (lf 2007269) (lf 3539327)) (node (lf 2214830097) (lf 99135754527527676485877768) (lf 133605898215603) (lf 827422)) (node (lf 129204361732267) (lf 63228026183699) (lf 3522847) (lf 983107)) (node (lf 133603213615283) (lf 12765570287955625000986) (lf 3277139) (lf 133603213615283))) (node (node (lf 14429905047) (lf 103916399665309) (lf 127008761233574) (lf 128652524994576)) (node (lf 1482925) (lf 119860593524939) (lf 134705476960436) (lf 15704342563)) (node (lf 12684992683) (lf 6241853525) (lf 3440943) (lf 126458199326806)) (node (lf 16443154611) (lf 68725718605909) (lf 3440993) (lf 16443154611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaba3e5c36d0765 0x19542aa47cd85ce 0x2f43e7c5a90aab 0x15fe31f857e8fa3) (w 0xa423e9c6550b51 0x25c05e47d58f9e 0x16ce29a85b28faf 0x14cc2d847d98526)) (q (w 0x97a3edc55d0526 0x18fc31e47dd810e 0x1d0a3f0c5ad0fbf 0x112423c47e3812e) (w 0x1f9e00583ba8fcb 0x18fc2ff47e98676 0x1fb621d87eb8c7a 0x108c21d47ef8a0e))) (q (q (w 0x15542fd47f181b2 0x1fd632e851a8fe7 0x1fe62ae87f78a66 0x194c28d47fb8182) (w 0x1ffe31d87fd8a6e 0x141a400c6550c75 0x1fcc3f84803847a 0x17ec32a8652900b)) (q (w 0x10ec404c51b100f 0x167632a859c9017 0x11c4307c5310c1d 0x201640280bc901b) (w 0x1642407c7d30af9 0xf4c34b48019002 0x204e17e83ea9023 0xcea40ac36d07d5)))) (q (q (q (w 0xc5c3e648178016 0x157a40dc33b1033 0x180c29f455f8a6a 0x20760b181a68a7f) (w 0x1a6a40fc0450246 0x78412e48218792 0x1ffe3ff85069047 0x20962c0862b0ab5)) (q (w 0xcea413c2b10679 0x1b410e48298562 0x11c408382229057 0x20be04b80be905b) (w 0x206c19e483181b2 0x107421186da9037 0x1e2421486dc9067 0x54c0cb48339066))) (q (q (w 0x36406a8676906b 0x20e6093847c906f 0x15842c4c6450b11 0x84241dc0f703ae) (w 0xe54270483d845e 0x123a41fc369076e 0xa32420c2e508ea 0x80c27f484384da)) (q (w 0xb8417383ba908b 0x21261a682ae908f 0xa3c05f82650fb9 0x14dc29885a90ab6) (w 0x3022bec57d0b02 0x16a23eec0d300e2 0xa3c126884b8b3a 0x2062426c0d904da))))) (q (q (q (q (w 0x18e42dd484f8716 0x103620682a50bee 0x302428c12508f5 0x17f2429c2910f9e) (w 0x180242ac64b0c9a 0x21662d888578c06 0x174a42dc62b0ba1 0x14bc2ca45d38c06)) (q (w 0x21763f984388a5f 0x217e325864d0b55 0x17ec430c6550bdd 0x2196326859e90c7) (w 0x14b42e048678aae 0xcda434c56b054a 0x196428d486b858e 0x14c6298858090db))) (q (q (w 0x1d8a437c5af0332 0x1b62438c6d7085a 0x21c6438842f0856 0x141a439c6550b21) (w 0x21cc2d448758fc2 0x21e60e2824e90ef 0x21ee2288455092d 0x156443ec63f0bd1)) (q (w 0x1792440c3a910ff 0x221631d88838caa 0x196a443c52f0ab1 0x160628d85810c56) (w 0x14d42c148898332 0x1ca411787848b07 0x223609282229117 0x1cb439483c50e6d)))) (q (q (q (w 0x2246326864a911f 0x1e8a299c5330ab9 0x158a2aec72d045e 0x166e07b859b0c8e) (w 0x159c0ec85270b15 0x159e3be81048a4f 0x4123bec5b70549 0x14b42b548938f72)) (q (w 0x7cc2e0852d81ee 0x107c36e41f3854a 0x117c271456b885a 0xa4244bc459112b) (w 0x58c0cf489990b2 0x22760b184aa9137 0x12a244fc8650b25 0x21bc14848a18892))) (q (q (w 0x173e32a85ce90df 0x19342f848a38bf6 0x13a2453c5e7114b 0x216c2ad48a98892) (w 0x46c246847c9157 0x15fe2bf8594915b 0x69a2cac8810181 0xd6c3c748af824a)) (q (w 0x9b413586ca9163 0xa443e986529167 0x22d613d87d38a36 0x22de357827b0e41) (w 0x8fa45cc7db0181 0x1b6211fc7b30b36 0x15ae2b587790846 0x166e3ce84230dc5)))))) (q (q (q (q (q (w 0x1b9c45dc4410dc9 0x22fe220879e917b 0x22f645e84230f42 0x230637084230f35) (w 0x230e22c845f09c1 0x1c7a32ec6030cb9 0x231e38788c5878a 0x1af43d284010f11)) (q (w 0x186632a86189193 0x942465c2cb0675 0xa4a466c27102a6 0x18fc31848cf835e) (w 0x234618b83028c63 0x16a4316c6550c59 0xfcc18c830091a7 0x50c0e148d587de))) (q (q (w 0x145c42f828e8387 0x18bc326859290bf 0x10f63f5843c91af 0xcea46cc63b0a11) (w 0x117425e48db867e 0x7ec100825e897b 0xa3c425824e91bb 0x2386072869691bf)) (q (w 0x1584471c6450a39 0x554472c0f70002 0x120428248e7829e 0x23ae277850691d3) (w 0x1ba2476c3d30a0d 0x193431748ef89da 0x23c60a9819a8c5f 0xa42477c8ef0dd5)))) (q (q (q (w 0x2407c197101e 0x84a28ec51f0a3a 0x18ec0e285370b22 0x14de009833a8a3f) (w 0x14222c8c4ed09b1 0x5a2479c2151002 0x8f434b48f582fa 0x8b411786a691ef)) (q (w 0x1d340a9871e91f3 0x23f6117870691f7 0x1a221dac2b10769 0xd3c15748ff8466) (w 0x240e0e882549203 0x23b229ac5350b49 0xf4c21e85a58466 0x23b60878470887b))) (q (q (w 0xcf2226c4590899 0x108c36b490585fa 0x10bc36e49078842 0xbf4483c9070ece) (w 0x58c0d149099066 0x1a24211869a9217 0x1cb421186d0921b 0xa3c43b8212921f)) (q (w 0x1c4c21186ce9223 0x1e7c21186e49227 0x187e315861e922b 0x245e0bf81850345) (w 0x93a09ec13d0345 0x193430d491983a2 0x246e1a7833a8c37 0x177248ec5350499))))) (q (q (q (q (w 0x247e2db85dd8c8a 0xfca490c4ed0ee9 0x1204284492385fa 0x249e006833a924b) (w 0x1832494c36d07e5 0xb1c19e492b8c7e 0x4400a83bc925b 0x24c61c982ae925f)) (q (w 0xeea499c2bb066d 0xb8c1db4935802a 0x24e618c83ee926f 0xef2427c84f0775) (w 0x3e4120493b8592 0x74444f8212927b 0x238c2db489f9206 0x2392471c2a50002))) (q (q (w 0x88a0e7c1c7039e 0x784131493f83c2 0x21a643480f69283 0x250e386842b0e1d) (w 0x251638784250e21 0x1c4a225c4590895 0x10da4a3c70d0842 0xaac20c48999132)) (q (w 0xdb41db4417882e 0x25261cc84e08833 0xcda4a5c36b07de 0x24dc1de494d85fa) (w 0x253e017866a926f 0xfca293c52701ed 0x1cc05e49399272 0x19342ab4951885a)))) (q (q (q (w 0x93c43380be92a7 0x1ffa4aac26d01aa 0x202421b495789da 0x256e452865692b3) (w 0xfec4aec51b07ba 0xc041f5495f883a 0x84c44380c092c3 0x259613d828e92c7)) (q (w 0x140a43ac875051d 0x11e4270848109d6 0x254e4a985f092cf 0xd1405f87f30875) (w 0xd9c17f49698062 0x324343496b855e 0xb1c1de40c98cc2 0x25be1fd83e092db))) (q (q (w 0x10da09ec13d034d 0x138a4b8c3df10c6 0x12ec082497383c2 0x34c346497589fa) (w 0x10ec451832e92ef 0x25ee443821292f3 0x220603d88810179 0x10ea4bec48d08f5)) (q (w 0xf4c21b497f8686 0x260e1fd87209303 0x197628d865d0bd5 0x1fe43eb49858752) (w 0x262632b851a930f 0x25624c5c40b12b1 0xf4c346498d87f6 0x192c3268656931f))))))) (q (q (q (q (q (q (w 0x195e289864b8a36 0x10da2e0c5c10549 0x47408249919306 0x89403682210976) (w 0x18ec2f485070752 0x194c32c86550c7e 0x1c5c27584fd0a36 0x2656072868c9327)) (q (w 0x414090c12112f9 0x11e400a847a92fb 0x25f407c8974932f 0x3e622484e109fa) (w 0x146a3fbc7f70be9 0x9b438449758cb6 0x17ae30185ea9333 0x197a4c2c07b1309))) (q (q (w 0x266e28d82550a6a 0x267630285b312c9 0x197c2ccc5b50b31 0x1b3a4cfc51b0426) (w 0x1a341fd895901a6 0xeda4d1c7131343 0x268a4d2c3b30026 0x269438983bf083a)) (q (w 0x26a60728958934f 0x25144d149ab8d1a 0x251638889a70e22 0x268e19c800f066d) (w 0x251438989a7118d 0x2c19e49458e22 0x26b649d82c9134f 0x26224a2c9450e41)))) (q (q (q (w 0x194428c49af8c9a 0x38421b86010c06 0x1c8435784af116e 0x1c3c4628713083e) (w 0x10441c98713134a 0x19464a283eb07ea 0x1b3c45b80d910e9 0x264c47e81e3013a)) (q (w 0x1c3c15b871f118e 0x1c4c27584fd0e32 0x1c341ca89a51286 0xbf427084e91296) (w 0x3e44a286510942 0x4c11040f98e2e 0x12e41574651802a 0x3e638b80f9116f))) (q (q (w 0x86c4a2c0110439 0x29c05a86ae9327 0x29e0628265010e 0x17cc4c8851907be) (w 0x195431f85fb0c92 0xadc1d285e50bd2 0x231c26189a30e1a 0xda41c8838d0e1e)) (q (w 0x12e439082af07f6 0x3e41a984af0e2e 0x2646389841d0e32 0x10433480d70d9d) (w 0xac415b870d0676 0x231c2618437074a 0x195432685fb0bce 0xfec1ee85ef0be2))))) (q (q (q (q (w 0xabc1b4870f0e42 0x10744c882eb0636 0x1c6407c83530e2e 0x1ec05e45e78e26) (w 0x1c5c1b588b68bdf 0x179e07c85e70e22 0xa9430386450b6d 0x16fc2fc86368b6f)) (q (w 0xe9a2f8c2a509f6 0x88a326c5ff10fa 0x59425648b78026 0x16ee2dd82a49323) (w 0x167a4d8c2cb08fd 0x26be128859f935e 0x11fa4d9c20504bd 0x11244dac2cb124e))) (q (q (w 0x77c17f8990936f 0x11244cb848d020a 0x264426189b69323 0xabc1b5838f09c6) (w 0x3e438b84bb0972 0x95207cc5e70892 0x25c1f044c3812e 0x16fe2df82a48bcf)) (q (w 0x13fa4c8c4290a35 0x26de27084e903fe 0x140a4dcc3d71349 0x10744d549bb8fd6) (w 0x1c4c1fd89b9118e 0x228c21c49bd8e42 0xa924dfc0310662 0x27061b2891f923e)))) (q (q (q (w 0xea4241805906fa 0x179423580a9074a 0x16d432a86110aa6 0x180430285fb0c06) (w 0x231c3868437056e 0x26e438789a31286 0x1abc389827b01c2 0xfd4209831f0e42)) (q (w 0x1c2c49c83eb010e 0x10fc18284cf0e2a 0x1c4438f82fb094e 0x3e438b82af137a) (w 0x180c2fa40598e32 0x96c4cd8708860b 0xfcc0a5808706fb 0x84a2a9c1c50956))) (q (q (w 0x267421b45e580f6 0x1c4c46389a08beb 0xbfc25346018e42 0x25bc05385168c23) (w 0x17fc2f9864f086e 0x167c12740a787f6 0x26941df89a08b3f 0xa3a300c6010e26)) (q (w 0x1804390464f8fc2 0x120c1a089c08c03 0xe94235832f00c6 0x17a430685d10752) (w 0x196432d863f0c56 0xbac2e8c51b056e 0x133c38a870b0aa6 0x154a2f4c71106ea)))))) (q (q (q (q (q (w 0x231c2f4870d05fa 0x1384272843f0e26 0x1c6438f805901f2 0x154e38786010e22) (w 0x133c38a870b0ba1 0xbac38f805906ea 0xdf22e8c6010e32 0x13a425481c50296)) (q (w 0x1c4c46385d1087e 0xfbc40980870e1a 0x3e42a9839907d6 0x1c3c300871100b2) (w 0x2744cc828e86fb 0x102c32a86af0b52 0x39428d89590ca6 0xe4c1f7868d047a))) (q (q (w 0x1c7c39089a5077e 0x1804388837d0e26 0x107c389405980b2 0xbf44d6437d8e1e) (w 0xdf4389841d0e22 0x10e202cc059128e 0xdf61fd8991100e 0x154e28d895b07bd)) (q (w 0x265c46384810a05 0x9b412945d18e3e 0x174431e863f0b42 0x21c12d8709134a) (w 0x714275814b1296 0x1384390839509d2 0x94e38982ab05fe 0x18fc31e82cb12cd)))) (q (q (q (w 0x138427588c7014e 0xeca053c41d0e3e 0x1c4405385a1858e 0xe64390825305fa) (w 0x138445083950736 0x3e422484a705d6 0x1c5c4db871300b2 0x2fa02cc0590892)) (q (w 0x116c42040a78062 0xe6622f884484a7 0x123a27fc45f09fd 0x3bc0ac448f88b6) (w 0x121e229848682b3 0xbd227dc45709f5 0xa5c17942f5852e 0xbc614b82f085e7))) (q (q (w 0x12220adc0ef02b5 0x115c27c448988a6 0x76607881d889f3 0x7520ebc0f103ad) (w 0x3b408841d581e2 0x12de22a84b68223 0xd9225ac4550969 0xa641b043658532)) (q (w 0xd8e14c836286c3 0x4520abc0ef02ad 0x3b4089411581da 0xae614a82b88227) (w 0x110a222c0f30889 0x3cc223444381e6 0x174621187dc888f 0x25ba2f4c4290fad))))) (q (q (q (q (w 0x108c4184601883a 0x18f6078883a8c1b 0x239a11fc703047d 0x10844bc465381de) (w 0x196621789688cab 0x201232dc41d1319 0x10744b847d78846 0xdf6211837c8fbb)) (q (w 0x2294c5290001 0x1484000452b8a56 0x148e29180008a43 0x3da000c5250001) (w 0x158c07b45258ac2 0x158e2b280f68ac3 0xa9207bc56901ed 0x16f415245658b72))) (q (q (w 0xb7e2e482de854b 0x152228dc65f0a35 0x18fc16f45498c7e 0x14f6315853c85bf) (w 0x15422a5c6030a95 0x16d42a645518c06 0x15a632286068a9b 0x15b22dac6450b85)) (q (w 0x19142ba456d8c8a 0x148632385208aeb 0x15922b0c6470ac1 0x18e429145658c8e) (w 0x158e31c85628a47 0x15c22dcc6390b75 0x18a42ec45718c52 0x631480008b77)))) (q (q (q (w 0x1782152c6290549 0x17e429445bd8bf2 0x16fe2fc85be8a53 0x163a2bdc5a70af5) (w 0x169c295458f8b4e 0x111614d84448a57 0x111a221c29b0885 0x114422244478536)) (q (w 0x110e2288442888b 0x113a223c451088d 0x504129444f88b2 0x169e21685ee84a7) (w 0x26122e1c0d70cb1 0x11744be45c9885a 0x178609481e28bb3 0x88a2f7c2cd06dd))) (q (q (w 0x9ac14745f9801a 0x181e176895c8c07 0x18a6241848510d1 0x1632315c7fd0b51) (w 0x22141d346398a52 0xbdc4d1463f8a0e 0x191e2cc82128c8b 0x13a232cc38d1291)) (q (w 0x2fa1c7c4e3071e 0x1b3a32fc3351156 0xc0c19b47e1817e 0x201e03c852a900b) (w 0x9e429648318182 0x210631582929077 0x1392422c52b0bc5 0x1fe405e488586a6)))))))) (q (q (q (q (q (q (q (w 0x9b404e87089157 0x239e4b2828f0d5e 0x145a4a1c2cd0779 0x16cc14749479122) (w 0x18fe03a863e9293 0x145a4adc62b051d 0x1b41dd495d89a6 0x20ae0e2882a92d3)) (q (w 0x189231fc2330c7d 0x5ec312c4b50b7e 0x1584309848692df 0x25e617e83f092e3) (w 0xae24bec3e91345 0xfc22e3c52b0b8e 0x26361758985810e 0x169a4c8c2eb07d5))) (q (q (w 0xd4c1db4999810e 0x268613687d2933b 0x4124dec00f0779 0x247c1b149c18e2e) (w 0x271609d84869387 0xf5a4e3c7ff0a06 0x14b431349c98556 0x272e072828e8c4f)) (q (w 0xeca4e6c9950875 0x188c25a49cf86e6 0xb042458478896b 0x274e4c7871e93a3) (w 0x3da4eac44913a1 0x274c4d549d784f2 0x276e22484a693b3 0x140c28481f509f5)))) (q (q (q (w 0x260e4c189d893bb 0x4424ecc2c108f9 0x11bc2848131041a 0xa941a1848305be) (w 0x24ac38587150ae2 0x16fc4eb41118fbe 0x145409d848303e2 0xd9427689570a06)) (q (w 0x1c8420381110bbe 0x1bb43858715095e 0xde44c488910fbe 0x21f41d283a900c6) (w 0xcba098c2b710da 0x14aa16fc30f0612 0x15c6199832f0036 0x6a411b89d70521))) (q (q (w 0x15c419f8433099a 0x120424185bf0b82 0x13b44ab85030276 0x4442ef83650e42) (w 0xde4031813105be 0x1f7c2e983a50752 0x21b43fa85b310fa 0x1c2c38a82b70a36)) (q (w 0x1c3c4c1871f0dda 0x13ec3ff4111918e 0x277424380f50276 0x15942df86130c6e) (w 0xd9207ac86d0fbe 0x4c61d283a900c6 0x178a05cc0b90d9d 0xea403183650ae2))))) (q (q (q (q (w 0x264424b44fb874a 0xd4c4b384490e36 0x262430d886d0fbe 0x15c6158871d0e22) (w 0x3e607c848b0fc9 0xca407c84970e35 0x177422281310562 0xd0c2df877d0c12)) (q (w 0x12bc38c870b0e2a 0x1fc436740f98e3a 0xd0c2df40f981f2 0xa1c13c843b01ee) (w 0x255c28a823b046e 0x101c20180f909da 0x1c2c38a84af0e42 0x1c3c4c1871f0dda))) (q (q (w 0x21b443e8111118e 0x215c4c488910c36 0xacc27d40f98fea 0x1fec36743298686) (w 0x1f7c4e344fb8746 0x7744e0496790da 0x3dc10e848d02d6 0x4cc11288fd099a)) (q (w 0x143c148828f0352 0xe9c036896709ee 0xcfc219832d09f6 0x146c2d986ed0e2a) (w 0x13ee38c886d10fa 0xbbc29580790d9d 0xcc417589db0e36 0x142c2b883a70172)))) (q (q (q (w 0x4c427d843b12ce 0x184c30485dd088a 0x16fc2e0877d01ea 0x1c641fa87150aca) (w 0x174c194871d10ae 0x1bb4436887d0fea 0x101c39040f58e16 0x184c4b340f581ea)) (q (w 0x2e419942ef8aca 0xd0c159843b0752 0x1c8420384ed05de 0x1c7c385871501ea) (w 0x444463870f1306 0x215c2e9886d10fa 0x1c8205cc0f90fea 0x141a05cc0b90806))) (q (q (w 0x75207ac503138a 0x184c07a40f98416 0x17dc20741118aca 0x1a41b042b38b72) (w 0x162194c4d709aa 0x129a02cc36d13aa 0x2732207c4b905f6 0x1c5427682ef0686)) (q (w 0x11843fa88570e16 0xa9c15589b885df 0x1c741b6805912c2 0xfd438f832705de) (w 0x101c4c187110172 0x5e414840598806 0x8dc07b82790a2a 0xbbe37687150866)))))) (q (q (q (q (q (w 0xccc197801b05e9 0xca4231844109f7 0x1df42e585dd05de 0x121424185b90b7e) (w 0x1c544ab84ed0a06 0x18c428d85b30e16 0x2624448886d0fbe 0x100c20387f50ba6)) (q (w 0x118e18e805085df 0xdc295806f0d19 0x10cc2e080bf017a 0x1bb438587150686) (w 0x10ea219c403080e 0x21c367843312ee 0x10ce1fa836d07de 0x1c7c02c82ef0e31))) (q (q (w 0x215c219871d073a 0x2e428d855f0fea 0x16639089830e22 0xf5a05cc07f1285) (w 0xc2424b42ef85c6 0x263c02c4433862a 0xdb44d240598e3e 0x16602c89aa8acb)) (q (w 0x15c628b8855086d 0x17de1478859086d 0x16638f898f00b1 0x184e23f82e508f5) (w 0x13fa326c64d086d 0xc64308468d840a 0xeea308c44913b6 0x7f40f24855859a)))) (q (q (q (w 0x250e131826111fb 0x2f24b3c2a71391 0x16a4149497790ba 0x264632585169307) (w 0x145202cc0590e25 0x21c43c49ab84da 0xe924dcc3ef09ca 0x140428b49c1856e)) (q (w 0x2676036899c938b 0x86a4e3c30107e1 0x104415749c983c2 0x15dc0ac49cd8826) (w 0x202421c45778ac6 0x8840fd81e69013 0x12e425341e78446 0xe4c18f87cc93ab))) (q (q (w 0x275e136828e8f9b 0x13524eec26d0521 0x27024efc86d0c62 0x252232ec65d06b6) (w 0xc7c15749c184ca 0x26161fa898493c3 0x111a4f1c1e104bd 0x15a429249e58b6e)) (q (w 0xb1c23c49e7888e 0x27ae1c5881293d3 0x5923f0c02b0fc1 0x4b443449ed8306) (w 0x6d42b0858493df 0x1fa616487e88b0b 0xfc24f8c33f1011 0xae41d249f3939a))))) (q (q (q (q (w 0x27ae1c989ea93eb 0x215c4ca898f086d 0x27524c7c7130fea 0x25f41f842f985f2) (w 0x209a4eac2fd1026 0xd4c04383a50fc2 0x209e17e881307e2 0x145a4fbc2c7124d)) (q (w 0x1fac21b49f989da 0x1214086846c93f7 0x27fe03d80c093fb 0xce2500c1eb0c79) (w 0x24fc3844a0385d6 0x16fc31b84f8940b 0x18de18c893089f3 0x144c0fc838109f1))) (q (q (w 0xd344804a078a32 0x24ce1a789329413 0x21aa3ecc7d90c09 0xaec4024a0b8606) (w 0x263e4c7871e941b 0x127a507c58b03a9 0x71426d4a118296 0x28561e2843a9427)) (q (w 0x1fb6281833f0fd9 0x209a50bc2cb0679 0x18142fd855f1106 0x275419f87130876) (w 0x164386898f07ea 0xd9c38788c7104f 0x204c1a6834f055e 0x1c441fa871713aa)))) (q (q (q (w 0x1c34389898f07f6 0x13b43f649d580b2 0x11fc240871f13ee 0x247a3f6c2c713d2) (w 0x13b4281832905ae 0x18ec317843b0e3e 0x11043fe89890bf6 0x1c2c38a87ed0e32)) (q (w 0x263c1fd84070806 0x1c3c38d87210e26 0x1c4c4e980590e1a 0x140c16b81108fdb) (w 0x4462fd863b0876 0x140c24082cb08f1 0x10ec19f89b4923f 0x1c3448f864110ae))) (q (q (w 0x1c7c38984ed00b2 0x1c7439089d5089e 0x147416b877c923f 0x2fc1d1801908d6) (w 0xd4c1f780871156 0x142c26b84d500d2 0x268c175849f092e 0x18bc495843b067e)) (q (w 0x21b42fd85330c36 0x11043fe87f51312 0x1c2c38a891f0e32 0x101c20183f50dda) (w 0x1c4c4c783fb0e22 0x1fb438d80590e1a 0x1c7439089d5089e 0x113c3f6839d118e))))))) (q (q (q (q (q (q (w 0x1c8438e871313aa 0x236c3eb43a38d9e 0xb2449d800b00da 0xefc1f780870d9e) (w 0x1c341fa856506da 0xfec38883a300b2 0x1c6e389898f0e42 0x11f238ec1291361)) (q (w 0x11f23f6c1290596 0xb2c1a7848b124e 0xfbc17b836b055e 0x26e2463c71707e2) (w 0x1c7c08884eb0a1e 0x1f842ab855510ca 0x1c2c38a833b12fa 0x274384808708c2))) (q (q (w 0x100c20388c70596 0x1c4420586af0746 0xfd4389872107f6 0x44602c870d131e) (w 0x162c12781eb03ad 0xb4000826d11ce 0x16cc2af8535017e 0x19a4302807b00f2)) (q (w 0xcfc1a8843b0fae 0x27438486cf0222 0x1bb438588c7010e 0xe8c38d870f099e) (w 0x102c35780590e1a 0x1c4c39083fb0e22 0x2812088c98f07ea 0x1ec41887070126)))) (q (q (q (w 0xac3f0800d0d9e 0xac415a833b0b82 0x1c541d383a500da 0x266a334c6ed0e16) (w 0xe3c00081c50032 0x18c09882af0bbe 0x2f405f82b1057e 0x1f8438486cf0676)) (q (w 0xd4c1f78087013a 0xcfc4d182f70cd2 0x17ec29985eb0876 0x209c22587fd0fea) (w 0x1c2c38b81110e32 0x133c20384030dda 0x1c341d1871b0e1e 0x1c4420586af00b2))) (q (q (w 0xfd4389872107f6 0x1c6c38788c5131e 0xe2c1b940598e26 0xe8e4dd843a8223) (w 0xe9a334c33f0fad 0x265402c46ed86b6 0xd6c1d240598e26 0x1c3627688748e13)) (q (w 0x1c4e1ee88a70755 0x258a38ac1c50435 0x166410a471780e2 0x694093844a8e33) (w 0xb241dd471b82c6 0xc4c1c181f28e3f 0x2ac054813302ee 0x2ae20585f48153))))) (q (q (q (q (w 0x5de13d840b1131 0x98a0f9c23d0e6d 0xf4c32d431382c6 0x17d600881a48707) (w 0x206a390c62b1085 0x24ec16483bb0716 0x209e1e989588fc3 0x17da421c0650c79)) (q (w 0x14aa2fbc3d3047a 0xa3a44cc08f0126 0x145a453c23704ea 0x7d613a828f03ea) (w 0x23160d581ad0a49 0x231e04880950a51 0x239e1338235051d 0x247e0d581ad01ed))) (q (q (w 0x7f613081fd04c5 0x13824bec4ed09a9 0x6924c7c3950716 0x9b44fc4995807e) (w 0x26ee039868e936b 0x263a4e9c1bd0345 0x23d40d349d58892 0x1cc2ca48f5834a)) (q (w 0x27de0de81a48b2b 0xf72502c11b08f5 0xbfa50cc43710c6 0x286e25684a90636) (w 0x9a50ec7310209 0x9e05980b50312 0x52c0a981a71225 0x24ec036800b113e)))) (q (q (q (w 0x8cc1f48087125e 0x20cc483890d0dd2 0x242448a84230ad6 0x102c46d843c8167) (w 0x37437486eb11de 0x1aac164893b0016 0xfa405986d3013a 0x15ac4198907121a)) (q (w 0x1b432340b38846 0x13ac2d2893b0c86 0x1b9c27484e1038a 0x2424230844b0166) (w 0x2434374823307d2 0x108c2b58833120e 0x142428f84e48167 0x206c2278481072a))) (q (q (w 0x24bc005847f08fa 0x1b8c4b682c700da 0x1ba448682330166 0x15ac460890907d2) (w 0xefc2118833120e 0x268c42388488167 0x241c419893b06ce 0x1aaa05ac8c10ad6)) (q (w 0x10419d418984e2 0xe4c1f7443d8592 0x1fc2b5451f855e 0xef4059890f0c8f) (w 0xef2059c56b0766 0x205e483856b102e 0x227e48389ad0ad5 0x1f3444f80b307dd)))))) (q (q (q (q (q (w 0xecc36e8833102e 0x15ac16488c10ad6 0xd3c19b4817920e 0x18b431d8802869f) (w 0x1fa426a890d077e 0x241c2b586e911de 0xd4c48388c11412 0xdb445e86e706ce)) (q (w 0x200e2b58833102e 0x15aa05ac00b0169 0xaba40bc9070592 0x205c4a683211266) (w 0xdb41b3844d094e 0x20cc483856b1182 0x1f341d943219212 0x26b240bc813129a))) (q (q (w 0x15ac40189090642 0x172a190c461120e 0x2c40d48038ac6 0x113c4e882ae913f) (w 0x1b8c460890905ee 0xd9c1b689070642 0xeea50fc8330ad6 0x8cc38c4a218022)) (q (w 0x191c281890f0c86 0x1ba4477890d00da 0x28841df8a1f12da 0x11e423f8481020e) (w 0x1b8c16386e7089e 0x241c484856b0642 0xfbc1c9889e8e33 0xdb43e5896d0166)))) (q (q (q (w 0x1b7441988c10e32 0x241c19086e3058e 0x2d419e40b38ad6 0xc843718907058e) (w 0x23ca059c56b0166 0x11e423f8481020e 0x11f431d8924816b 0x714109892f10e6)) (q (w 0x8cc05a844f09ca 0x205c1ca890d0f46 0x191c48783bf00da 0x2cc21182c70b42) (w 0x15ac4b688c11066 0xb1c2d0889f120e 0x241c2b5896d1182 0xcec26581a4816b))) (q (q (w 0x85408789130016 0x8cc03680b50b36 0xef4323890f0f46 0x2cc2118907121a) (w 0x13b43d243218ad6 0x21cc31d8507072b 0xefc059842308f3 0x85408383208e33)) (q (w 0x1e8c119806d0e32 0x24341de8647121e 0x2cc21187a10766 0x263c44f43218ad6) (w 0xecc1de844b0642 0x241c2b588c1102e 0x15ac16480b51066 0x63c24c40b5920e))))) (q (q (q (q (w 0x2304022881a8643 0xeb44198367120e 0x70a1d9c0b50ad6 0x1d0c1308221030a) (w 0x12bc0a58153099a 0x13520e1c497093e 0xd4c30e8631072a 0x166c45e87a30f42)) (q (w 0x241c17b82af13a2 0x108c22788c106ce 0x20cc05a836d0166 0x8521cac9090ad6) (w 0x43c119807108f2 0x22f41ca81c3121e 0xba43d1800d0b36 0xabc21e890d13a2))) (q (q (w 0xfa440c8915089e 0x1e84175890905ee 0x244c1d783bf06da 0x20cc1b3881b0766) (w 0x2cc21189071182 0x2ce05a856b075a 0x2cc19b89331091 0xd9c48388c1075a)) (q (w 0x2ce419856b016a 0x241a0e1c9a70775 0x2d41b382af069a 0x1fa446088330ad6) (w 0xd36059856b120e 0x241c1a682bb0385 0x24020e1c0b30ad6 0x241c460836705ee)))) (q (q (q (w 0x70c2b58833016a 0x15ac48380b30fd2 0x2d649c851e8167 0x70e1de83b705c6) (w 0x278215dc1110775 0xb841f983f1071a 0xe56468833a869b 0x14521d9c84f0675)) (q (w 0x9b43d244798966 0x15ae1b684e88a3f 0xdb427081ff09d1 0x18760b788e48b37) (w 0xdb42cd81e309d1 0x1c6609282208c8f 0xa4240bc22d0d31 0xeea06fc26b01be))) (q (q (w 0x20ce164893b0716 0x6bc424c3510ced 0x12b44f684a6909f 0x22f6163847e913f) (w 0xd3619e834d0671 0x2392460c2fd0959 0x110426a48d18216 0x24062ba852491e7)) (q (w 0x652483c62f09b1 0x74410849098b06 0x24b41d9896c921b 0xeb440d43b3858e) (w 0x1144472438b8716 0xb1c23e43ad8536 0xba417283ba921f 0x34007847e9227))))))))) (q (q (q (q (q (q (q (q (w 0xedc16080b4922b 0x211c50640b5877a 0xcfc50142c1854e 0x24961c68370908f) (w 0x246a496c10f0f39 0x96c111491b857e 0x12a418d84ac9267 0xcc01d86648637)) (q (w 0x1b5c01786708067 0xadc19940338066 0x278601d87fa934f 0xe9a496c92d0e59) (w 0x9ec35e49ed80f6 0x102c21b4a038f4a 0x287e25d84a8941b 0x146a511c07b12c5))) (q (q (w 0x2896136891d923a 0x289e0ab85290af1 0x28a60d1800d033d 0x1b840824a2b82ba) (w 0x138c1c78398945b 0x27ee4fd85068733 0x972517c44908fd 0x4fc0cf4a318402)) (q (w 0x245c1304a338286 0x7ec5184a3582ba 0xfec1fe86ca9463 0x279624189e487fb) (w 0x28de36483d30d0d 0x28e63ca83d30d31 0x111251dc913091d 0xcd2222c52d0c16)))) (q (q (q (w 0x48c111460b8562 0x28fe1fd87dc947b 0xff435d840b0f2d 0x1dc6490877087fb) (w 0x290634284ed0d01 0x1cca521c2b70e4d 0x58c50d4a458882 0x221627588849437)) (q (w 0x692464c3fd1191 0x292648a8a47824e 0x17d2525c1191329 0x57c50f45f58016) (w 0x7ac03080f882bf 0x1fd42e9833081f3 0x68a526c42705da 0x8b43444a4f8056))) (q (q (w 0xc1c4f74a518da2 0x294e05989a893df 0xf8252ac0e50d11 0x2741f74a5785da) (w 0x296e0a9849894b3 0x1a2252ec3fb0db5 0x1f9206ec6ab01ba 0x88252fc2e905c6)) (q (w 0x17bc4db4a61828e 0xb2c37082ff0556 0x2dc0c445ef8892 0x266c4328087049a) (w 0x28b40c0817f1312 0xe6c0f186eb14c2 0x19641b584e109fa 0x21c42f782fb055e))))) (q (q (q (q (w 0xb1400a8013132e 0x112437086d3059a 0x2de0e2814b0596 0x77c0b081211459) (w 0xdba05bc449016e 0xb3416282af05f6 0x1b8405b84e9071e 0x287c2ec40b78892)) (q (w 0x12a41b584e109fa 0x2dc18d82c5055e 0xc6c17f84490dc2 0x2de1658449016e) (w 0x486224836f136d 0x13040ef81a502c9 0x12b44ed81830bb2 0x484224838f122a))) (q (q (w 0x1b84166899708ea 0x1762090c0b70892 0x6261b584e109fa 0x1b840c4840f055d) (w 0x2dc25689db0306 0x14a05bc1210892 0x66c0ca80330352 0x6261e4863e8243)) (q (w 0xaba05bc2c5016d 0x5920f1c4b90916 0xb1627181df024e 0x28b416284fd03c5) (w 0x11fc0a086e10306 0x60e05b87e50892 0x1b5c09084270b01 0xabc17c8317063a)))) (q (q (q (w 0xfa436d86e10916 0x59448a800704be 0x52c08387e50d9e 0x26dc102818313b6) (w 0xb140ff86e109fa 0x112405b847f01fe 0x2dc224847f024e 0x138c1c784fe8243)) (q (w 0x28b40b085e102cb 0x112423f81410242 0x1f92090c0b70fca 0x48425480b7097e) (w 0xbf419c40b78892 0x39411688408243 0x110440689748283 0x78e1e288208307))) (q (q (w 0x78c35383c70f45 0x1e14408877883c7 0xac0ce420583c6 0xf1436c419d8296) (w 0xe6e03a8688858b 0xfa61fa83ef1191 0x1b7223ac57b0b99 0x12fe41b866501ce)) (q (w 0x26243ff8287128d 0x1c9a143c3fb0cb6 0x26ec39444c18076 0x17661cb83d689ff) (w 0x27b22f0c4290bcd 0x109437645e7885a 0x18fe03f8a3c8bdf 0x20ba053c42f014d)))))) (q (q (q (q (q (w 0x10b44ff44298852 0x1bb621187f48d9f 0x26da1d6c0f30759 0xa644e1480d9186) (w 0x13e622b84f89023 0x289a32ec4270cb9 0x3840bb482181de 0x20be00589bc82ef)) (q (w 0x2342389c4250e25 0x114c314483781da 0x165621685948c53 0x1c22418c42d1061) (w 0x109c3034425884a 0x17de07285f68c0f 0xf6291853b0079 0x1a4229dc12303cd))) (q (q (w 0x21c6391870980e2 0x11b2468c3f507dd 0xbf41a649478882 0x1dd41a28684936f) (w 0x198c1a286b69377 0x1dd415b87c09387 0x27fe005822093db 0x412513c0450a6d)) (q (w 0x17bc3bc4a2d8f6a 0x1e1a51ec7a10f12 0x127a530c78309da 0x58c5144a6385da) (w 0x694129833a94cb 0x299e0f0839884a7 0x1ee2534c35b09a9 0x29ae3da87b109da)))) (q (q (q (w 0x412536c4590209 0x13b439b4a6f83b6 0x285e0228a1694e3 0x29ba539c36d09c1) (w 0x29d613182610502 0x25160f089451391 0x4408e8a6f0439 0x29e6518824094ef)) (q (w 0xedc1de82e31261 0x27fe00689fe9263 0x86a53dc2eb07e5 0xd4c4684a7d824a) (w 0x88408f8a6e91a3 0x192c4fc4a7f843a 0xf7c44285168c97 0x1ff41828649110b))) (q (q (w 0x234426c4a818fea 0x2a1615b86d69507 0x1b92543c2fd1345 0x84a05bc6e7016e) (w 0x28cc5364a8983a2 0x26cc4b94a339462 0x1fd42e983349367 0x2a3604486ba9517)) (q (w 0x2a3e3b382ed0f11 0x1a5a546c0971519 0x1a42548c07b00e2 0x209e0598743104e) (w 0x23604680970d55 0x1a4436980730e7d 0x13fe54884fe9527 0x2a4608780710d41))))) (q (q (q (q (w 0x20960cb88250851 0x209254ac7a90209 0x242428d4825805e 0x70e1b681c29213) (w 0xb9617282e90f95 0xb8617082e70f95 0x24a417286370ac9 0x197a172c36d07de)) (q (w 0x1ec10a42e9885e 0x65400c861c8cbf 0x52c0ca4a978332 0x34434d4a9984c2) (w 0x2a761a884cc9537 0x2a7e11680d1051d 0x882550c4c50951 0xec3b34aa394ee))) (q (q (w 0x28f62f58a3c954b 0x2a9e0d7802f1171 0x1392420c22f1081 0x3fc49e4aa983c2) (w 0x24f608c81a481ff 0x1b62412c1531049 0x2cc3fe4aab805e 0x5940f483ac955b)) (q (w 0x7140d681ab0036 0x20f40ca819b00c2 0x1ca4445810f042a 0xe644c94aaf887e) (w 0x784512873e9327 0x16645578993038a 0x1e1c059851b0b06 0x11043c18495087e)))) (q (q (q (w 0x2abe2cc883c9327 0x2ac6286850112b5 0x1de405989a90d2d 0x140c27684469567) (w 0x2ad629286290ad2 0x2ad411b84f70ffd 0x81455984070806 0x6b40d5886d0fbe)) (q (w 0x1e1437b877b0ea6 0x2ace3c387790166 0xce412984a31539 0x68e1a880430346) (w 0x13ac53089730e7d 0x1f7c147850504da 0x2cc28d886d0b66 0x138c53042538f0e))) (q (q (w 0x20f428281c509d6 0x146c43685990fbe 0x13dc4f344a38166 0x299439f49e789da) (w 0x279a55bc78704da 0x2ae628b851902f2 0x1a5c32185b31395 0x1e14242823b0a12)) (q (w 0x2aee0d48ab70ef2 0x272a55ec4030b7d 0x255c4f24abf847a 0xd0c2db49e58a12) (w 0x68c2768763088e 0x6c40bc86730a2a 0x8dc1458ab51016 0x2ae4203840313ca))))))) (q (q (q (q (q (q (w 0x262443688910fbe 0x1bdc3bd87531576 0x1e1c3bc80b30f0a 0x6a4559870f156e) (w 0xa420d1c2050f02 0x2adc28d85b311c2 0x26822dbc7790166 0x58c339873f01ce)) (q (w 0x10fc2db8aa1037a 0x1e1c3bc80b30f02 0x208c53045b78346 0xa34282814b04ca) (w 0x1f7c394873f032a 0x128c39085310b66 0x2cc4ba851b10da 0x42c242823b0f0e))) (q (q (w 0x1c3c0d18785087e 0x9d441d410b8b6e 0x20ee55f86968e43 0x2a624f2c7790f0a) (w 0x140c3bb8465013a 0x9e439f89e7050e 0x1ae44f2826504da 0x16cc3ef820502ee)) (q (w 0x25d428d886d0a62 0x1dec2db870f0216 0x1de405987850dee 0x20ea085c1a30f0e) (w 0x14120bbc51b0b66 0x25cc53041a38a1a 0x844394428789d6 0x23dc47082928b6f)))) (q (q (q (w 0x20ea47bc7790f0a 0x27bc25149e784da 0x143c394849b1012 0x94c1e583cf1562) (w 0x1dec3a985090a0a 0x25d430f87790dee 0x5d4453886d0fbe 0x1e1c28d85b3051e)) (q (w 0x27c426642538166 0x27be05984af0a22 0x20241e584070c51 0x268c3b149f19016) (w 0xbac4f8833f068a 0x161c0da89ef0936 0x94c24084850ac6 0xa3c0ba8a290296))) (q (q (w 0x1d4c0c688e1114e 0x25d430f86f70ef6 0x2cc28d85b30352 0x128a129c7790f0e) (w 0x14141438729021e 0xa1e059886d0fbe 0x97441181c50b6d 0x27bc4c9849b0296)) (q (w 0x119441d82650512 0x94c38782870902 0x1de43c289e70e7e 0x6a42cc89750c3e) (w 0x1e1c28d85b311ee 0x42c22087830166 0x210c1284253887e 0xa1e2498179144a))))) (q (q (q (q (w 0x6d2144c123033d 0x161c2df81530692 0x28940b6856301ee 0x101c271843b038a) (w 0x146427584f50a02 0x14d421f82870a2a 0x22443fa88570a36 0xa1411d822f1312)) (q (w 0x1cfa0dac28b046e 0x89444581b5128a 0x146c2d988f704a6 0x1d4c05987790f0e) (w 0x1e0c3c286f70ef6 0x56a085c10b0882 0x100c2e041b58032 0x6d40cc4253880e))) (q (q (w 0xf3c4bf41b5832a 0xa2e2038abc850f 0x121a249caad0b51 0x1112251c505079e) (w 0x26c2222c4ed09ee 0x124c4f24587824e 0x1e0e08a81948b6f 0x281241dc49311ed)) (q (w 0x10fc524448d891a 0x128a421c10b0efe 0x14b431d87ff0c2e 0x1c3c0d687fd088a) (w 0xa1405987791086 0x9e43c2883b0352 0x1bdc3bd85b704ea 0x1b62085c7870216)))) (q (q (q (w 0x8a429644a389fe 0x1840ec42298462 0x23de03388109087 0x1e0a4bcc09d12f1) (w 0x1ae23c1c5250ada 0xfec205877712f2 0xb4427d497f87ea 0x101c4bf82530ec6)) (q (w 0x1d4c21d843907f6 0x13ee2e687810ef6 0x5a24c9c0411195 0x187c24c416981fe) (w 0x279629582529363 0x23d24f3c33f1345 0x89438a48f5808a 0x48c0d24715824a))) (q (q (w 0x27c2502c04513e3 0x2cc0bb49f193fe 0x1e1c39f826d0f0a 0x251444541778ef2) (w 0x1ff42d4828f044a 0x1de40bb88e10166 0x25fc10289589117 0x1e1c3bc88e10166)) (q (w 0xf2c4ac497f82ee 0xa1c1a0828b0b7e 0x216c27d897f0ec6 0x1d4c3fe89750bf6) (w 0x5dc47087850166 0x6b4296891f0ef2 0x6a43c08ab70e1e 0x1bdc13c877b1076)))))) (q (q (q (q (q (w 0x13ee3c3888b04ea 0x18ec28688e913dd 0x842474c0b30ffa 0x1c3c39481c5031e) (w 0x52c514882304ba 0x166430f88e90932 0xa1427d851b12ea 0x2cc085888b04ca)) (q (w 0x20ec0d487850f0e 0x42e3bc817711c2 0xa2c282813701ed 0x23a41e7863b0cae) (w 0x9e414287ff0ffa 0x42c53085b704ea 0x1d4c41d81a911c2 0x1de405986f70ef6))) (q (q (w 0xa22085c7850f0e 0x24c28e41778376 0x12d62b184b48513 0x13ee21180d912b5) (w 0xdbe274838f06dd 0x22121c7c3451011 0x6922b1c891114a 0x52c0d045b78056)) (q (w 0x1bde3fc80a68343 0x11b423882d30911 0xa2604782888e1f 0x1dc28e47298a4a) (w 0x1fe61e784348ef3 0x110a41dc1531239 0x13c426b48858ad2 0x222e30480f70886)))) (q (q (q (w 0x652470c0350a51 0x25c2b1414d829a 0x158e04b887907f6 0x94412680651401) (w 0x23a62fa871890f3 0x127a313c627096d 0x247622089890c36 0x10a2387c6170e1d)) (q (w 0x238448f497f8076 0x292611786b093df 0x1e5231cc63903b1 0x141a530c7c907f6) (w 0x18ec1478a998a1e 0x3da558c5a91543 0xd143b94ab3918e 0x2ad621b8439078a))) (q (q (w 0x26e291854f0135 0x69255bc529123d 0xa641d54ab9808a 0x69402c4abb852a) (w 0x6a401581070326 0x3c40328638957b 0x291e0228a468c73 0x8ac560c1b30525)) (q (w 0x1ec4bd85a69587 0x2b161fd851692f7 0x1492563c2b711d9 0xdc04d4ac9844e) (w 0x2b3623f86c29597 0x1a0a567c045034d 0x2ad421b8ad1878a 0x1b244e18a14956b))))) (q (q (q (q (w 0x1f244dd8a1495a7 0x285655a8ad30816 0x264255ac0310ff5 0x1304368499187f6) (w 0x23e40f9868e8983 0x26e37c809a83e7 0xe6e1ce84ff0735 0xf7a569c03b0181)) (q (w 0x222256ac3050742 0x7040824889821e 0x2b5445541c1837e 0xe9a56ac9590fea) (w 0x256445585eb07b6 0x230c3d843db8fea 0x1a141fd86749187 0x297652e86ea95af))) (q (q (w 0x17021bec34506f9 0xee2202c409080a 0x181c3ad44098c16 0x20f2305c2990eaa) (w 0x2b522bfc19b0afe 0x26ec4044ad5812e 0x2b6e0e2859e95b3 0x26bc29981910851)) (q (w 0x25c13687f51342 0x115c229850295bb 0x41c112822095bf 0x256a570c1990526) (w 0x2b8e37486d1045e 0x2b963bb807b0e55 0x144c28b831112dd 0x229418383e092df)))) (q (q (q (w 0x2b9e1fc89891012 0x412574c72104a5 0x25c39141ff83fe 0x20960d7882495d7) (w 0x175e2dc85d70695 0x1f247dc8fb0f85 0x15b408a407d8a8a 0x12ec0c54545918a)) (q (w 0x167a012c02502c2 0x153c04c418b83a2 0x1fe204cc0670a46 0xf1428444bb8686) (w 0xd6c4af454f845e 0x2bb615b84708ff3 0x1dca524ca490d91 0x28b2577c727045e))) (q (q (w 0x21a250eca1d045e 0x2bc63c586f90eaa 0x130a1aac35511c5 0x5f408244c382a6) (w 0x2bd6087894695e7 0x1b2437480891199 0x1baa466c74d0f92 0x1b4a57bc74f0852)) (q (w 0x295257cc73d0076 0x1cc1ed4a5581b2 0x33434343db878e 0x1dca06ec0dd01a6) (w 0x198257dc69507a6 0x2bec1a2868307a6 0x1f22330c4370872 0x1dd257ec6a907a6)))))))) (q (q (q (q (q (q (q (w 0x227a57fc6b70816 0x2c49f4b0185fa 0x2c164c7880c9607 0x1e5a57bcaf70f2d) (w 0x1f0a583c74f012e 0x54c3e248cd919a 0xb1c1dd4b098e9e 0x23663fe88d89617)) (q (w 0xbbe1db82ef0779 0x270a586c2c71035 0x1d32587c9bb0816 0xdb44174b11904e) (w 0xb9622d82e49627 0x269a1cdc2090735 0x76c4d9442b8856 0xa1e2108286934f))) (q (q (w 0x1892012c1bf0049 0x3cc22241bf88aa 0x18962168a22888b 0x220225ac4550969) (w 0x1d5404d442d885a 0x220606a8aa68137 0x25da313c4550c4d 0x3c40e744238846)) (q (w 0x25de21789e0839f 0x1bda4d9c4271515 0x107c50a442f885e 0x158e20e8562883f) (w 0x12ea37bc44909c1 0xa0401244218842 0x109e2138a56804b 0x2642222c4570889)))) (q (q (q (w 0x384055441d883a 0x3861a283308157 0xdc41c682ab138d 0x3c15d437191aa) (w 0x5f40b342bb905e 0x12ee54286e282fb 0x1a224c8c0cf0cc5 0x31c4c840c98192)) (q (w 0x45c44d40c78192 0x1cfc1e28742822f 0x226e0008a0e8e7f 0x26463d283c50f0d) (w 0x1f124b4c2b112d1 0x28dc35e49c78882 0x283e044824e93c3 0x15bc08a427184e2))) (q (q (w 0x296a2b0c0f10ac2 0x4b42b0845108aa 0x9440cd817503da 0x14c40a988350986) (w 0x155c2ad88650c36 0x36c332455b812e 0x31e06380c90d56 0x1d32064c02b1209)) (q (w 0x57408240db8e7e 0x1cfe07286908ac3 0x13ea1b7c1e106dd 0x8f43524a1584ca) (w 0xd4c1fa864c9447 0x42a326c3f307e2 0x295e1df83c5076e 0x136a542c62b119d))))) (q (q (q (q (w 0x1a62545c0f101e6 0x8ec5604aa7847a 0x140448f82929583 0x2024183896f0b7e) (w 0x16a41fd88a712be 0xf3c1e587fd0c92 0x2c5e2768570962b 0x18f258cca09066d)) (q (w 0x109c36b4b1b82da 0x1b6c52e8b1d8dca 0x2c862208a62963f 0x1b82591c6590829) (w 0xd4419d4b2581b2 0xd561ae8354964f 0x113254ec1a91539 0xbf4482889f0596))) (q (q (w 0x2cae53389449653 0x158247ac12311e9 0x2cb60d281a70286 0x24ea597c2650519) (w 0x23ca1b9c83306e6 0xd4c2c8483386a6 0x2cc60d4819e91e7 0x20f21cdc39b0945)) (q (w 0x61c01444a38392 0x1f9a014c05100ae 0x1c43544051801e 0x1b5c30386e4830f) (w 0x25c1ef47e78db6 0xc43424b338166 0x1a2413685f6966b 0x2cde05986dd0dd2)))) (q (q (q (w 0x1b6a59cc0d90f3d 0x2ce43724b3b81b2 0x18ae31589d69673 0x1fde21380b30fed) (w 0x2a060598adb1501 0x1dcc56dc23d0d29 0x2a7c03887d0967b 0x2cc4d047d18166)) (q (w 0xa9c15484149343 0x2cc0f9862a8553 0x2cfe4a984268c57 0x2712540c0971501) (w 0x26244ac84fb1122 0x16040cd49c58166 0x1e222c0c0b3021e 0xc8c5914b419676))) (q (q (w 0x2cda308c6110892 0x9b41fa8a8107ea 0x2c8e06c8a9a9503 0x2cc1a2885d014d) (w 0x178619585e090bb 0x2cec3ca826d1389 0xfd454087890db6 0x22942f08af69503)) (q (w 0x146c4c488090abe 0x2cc37587970486 0x1dd43d283f501b2 0x8522f0ca810dd6) (w 0x158a118c231021a 0x2a062ab856390ca 0x1a8a59bc0b31011 0x215c3cf87c31302)))))) (q (q (q (q (q (w 0xfd405987f50c0e 0x1a6451c89a89303 0x2ce24d4c0b30f12 0xfd44d489810c0e) (w 0x26a611e869e9303 0x37435e80cb0db9 0x295454d86dc9673 0x2d0e11b85249537)) (q (w 0xa4a529ca530d29 0x7cc4ad4b4583e6 0x24d449f495b8166 0x6a411288e8926b) (w 0x15860ef8560968f 0x21524dfc345137d 0x2bec5294b498bea 0x202436e4b4b8ece))) (q (q (w 0x5c04c4b4d8166 0x218419883dd084e 0xd1421c85fb0b9e 0x26fa04cc0b305da) (w 0x24421349bf8166 0xf3c18283411022 0x1bb440486070796 0x1d345a7c0b30cb6)) (q (w 0x133c1fa839d0da6 0x1d2c3a1874f0e8a 0x178439e87430e7e 0x216c036840896a3) (w 0x181c4ba8ab506a6 0x1b7433b82ed0062 0x102605987670f3e 0xf2c1e7834710d1)))) (q (q (q (w 0x202413a82790366 0x19c44e288410cb6 0x1bd43b986d70e4e 0x21a605987690ea2) (w 0x1b5436680990cc9 0x19e45a74ab58dca 0x2ad41be867f0d06 0x2acc213437d90d2)) (q (w 0x6c40d988a509ee 0x21044c483bf0ffe 0x19dc396855d0812 0x1bec3b3879f0dba) (w 0xdf43d187990eae 0x97a1bec0b3073a 0xdf2204c2610ac2 0x105c05284cf07ea))) (q (q (w 0x78431f437d8bc2 0xdf456c87a48ac3 0x2cc5a883f50ac2 0x15861e588f686fb) (w 0x1ba436f87e7163e 0x6f4093899490d3 0x12fa1bec37d11ef 0x19d21bec37d11ee)) (q (w 0x1d943c483f5071e 0x1e2459d88f70166 0x2cfc05f437d86fa 0xfd4588438f8166) (w 0x7d455b48f78bc2 0x22442d48067012a 0x26243fe8607071e 0x1b74396803b1082))))) (q (q (q (q (w 0x1bec3b3879f0f46 0xe3e05987990eae 0x25644c488a510d1 0x2cc5a683410686) (w 0xcd41a983b490d3 0xed605982ed0c0e 0x2c544cac3cb1021 0xed437f87ab0f86)) (q (w 0x14cc03680bf0122 0xefc16a834110b6 0x25d43fa89770c16 0x133c1ce89591012) (w 0x2d2c43480b30076 0x1641c784cf073a 0xe3e05983f506fa 0x18c1e783411021))) (q (q (w 0x2564404897706ee 0x1bac3d287c90c0e 0xe3c3db87750f8a 0x16426783f5073a) (w 0x24fa1c7c0b306fa 0xe3c1dac12900fe 0x7d4578438f91ee 0xf3c1a088910b52)) (q (w 0x1ff40d681ab0796 0x21044ac88091312 0xed405987950e56 0x1e5c3c487110e82) (w 0x17841fa838f0eca 0x1cfc3a1437d86fa 0xdf654d837c871f 0xd4c1fa89811695)))) (q (q (q (w 0xdf42258659101a 0xed6166883886fb 0x11b2305c0d7137d 0x1c841498447025a) (w 0x1df42e085010ad2 0x9e41e5862912de 0x27144ac88a70682 0x16a44958809050e)) (q (w 0x21b406c889110ae 0x1b4c4c487f50ffa 0xfd430887430e92 0x1bc41be8491099e) (w 0x1d3439d87450e7a 0x111e05985e10e9e 0x227239fc1a91451 0x2692404c3230632))) (q (q (w 0x12fa408c38d0726 0xa3414781a900aa 0x97c13280b103e6 0x137c1ef808700a2) (w 0x22941fa89a506a6 0x2cc3fe85a91312 0x15f202ac81107ae 0x2c60cd857f038a)) (q (w 0xc9418c8055094d 0x204420a831f0646 0xdf41548447082e 0x43c54886e280ab) (w 0x1fc1eb8934863f 0x154154c2a91022 0xec0584055888e 0x52c08786db1676))))))) (q (q (q (q (q (q (w 0xc6440484ab0e22 0x1e3c40884150646 0xdf411786110f12 0x1cac2f087410eca) (w 0xaa405980550f2a 0x15602a85e10e82 0x1ba2058c73f0525 0x154a154c7a301b2)) (q (w 0x1dc43b943198166 0xc9605989fa8647 0x88c11281c511bd 0x2f21bec1250e32) (w 0x2cc06040bd8166 0xe9605983a48183 0x10da1efc0b30875 0x2cc05f44158166))) (q (q (w 0x30e05980c2817f 0xf721f0c0b307c1 0x2cc21c43dd8166 0x10d60598434882f) (w 0xeaa1d4c0b30751 0x2cc1d343ab8166 0xf8e05983e2874f 0xcca198c0b30661)) (q (w 0x2cc19743338166 0xcd60598334865f 0x1fea21bc0b310a5 0x2cc45c44398166) (w 0x111e05988b48877 0x2562255c0b312c5 0x2cc4aa45538166 0x15fe05989568afb)))) (q (q (q (w 0x1ffa2f0c0b3133d 0x2cc28d46118166 0x1c46059886c8a37 0x1fd239fc0b31311) (w 0x2cc4ba47718166 0x62605981888feb 0x4c23fdc0b31335 0x2cc45541318166)) (q (w 0xb7e05982de8ffb 0x1622fbc0b30bed 0x2cc4fa40598166 0x2026059880a8fff) (w 0x60a405c0b31449 0x2cc4ef41838166 0xe8e05983a290a7 0x5023f7c0b30fdd))) (q (q (w 0x2cc32b41418166 0x192e059864a8caf 0x21022cfc0b30b3d 0x2cc41d48418166) (w 0x1f4e05987d29077 0x2422434c0b31239 0x2cc571486d8166 0x22ae0598ad4913b)) (q (w 0x2aa444c0b31111 0x2cc55e40ab8166 0x22e60598ae6916b 0x2aea46fc0b3135d) (w 0x2cc44048f78166 0x198605986609103 0xf6a484c0b315b9 0x2cc38b43db8166))))) (q (q (q (q (w 0x62e059818a8e2f 0x2832070c0b301c1 0x2cc46c491d8166 0x24d6059898a91b3) (w 0x2a124aac0b3162d 0x2cc2b849578166 0x256605989868ae3 0x19324b1c0b315a5)) (q (w 0x2cc50c464d8166 0x25d62f583a88167 0xe6e27f839b0da1 0xeaa43fc87f0755) (w 0x2aac3394981856e 0x262601880c0930f 0xcca15dc00b0575 0x2704302433392d2))) (q (q (w 0xf341e885c092d3 0xa4c42c83de879b 0x37c3e780be87a3 0x1fc38f40df8112) (w 0xd041fc84168e3f 0x266e04480be9317 0x29d24cfc06f0a55 0x39435249af813a)) (q (w 0x15542fd83de937f 0xde403388e29383 0x656097819493bf 0xe1e1c3805b11c5) (w 0x17c00e812f0c39 0x30405f8199032e 0x18760f8855f0b06 0x1e0a451c8a3082d)))) (q (q (q (w 0x18741484195832a 0x2f230ec5b30526 0x16e037808300b6 0x1e0e2d9858315c1) (w 0x1cfa471c55f0a35 0x26fc3d049f59122 0x27ee0b1813c937f 0x2532506c1530ff5)) (q (w 0x1c82173c2e705c6 0x2866149828f025a 0xcf2512c3fb07b9 0x48c1104395872a) (w 0x11fe092847e94eb 0x1092061c87f0185 0xd6c1f14a858bd6 0x2aae22087c29523))) (q (q (w 0x2fa4a9c95307c5 0xcea559c5d50abe 0x188425b4ab58012 0x5ec0b98250956f) (w 0x2ace55983309577 0x2af604b89530851 0x2fa4c1caad1305 0x219c1284ad3805e)) (q (w 0x2b66318871095ab 0x1f4256ec3f5082d 0x58c05847d181a2 0x1ce039869495c3) (w 0xc24179847502b1 0x2ccc1f1816f0042 0x14d41828255049e 0x25c26d86350c66)))))) (q (q (q (q (q (w 0x95606889508043 0x1ff2179c5eb0ee1 0x241c39f447580f6 0x3bc079849e920f) (w 0x25264a4851a95c7 0x233c573cae100b1 0x2c561fd8414919f 0x182a58bc7cf0179)) (q (w 0x1f6c05f460b85da 0x2c7e3e780c08fb7 0x10ea599c61f0fe9 0x1842934b3b845a) (w 0x2d2e0f68526967f 0x25c25a6c127159d 0x174c3b84971826e 0x25e64e68978969f))) (q (q (w 0x14625a8c3fb166d 0xc1c1784b5393ea 0x640a888e496ab 0x1dc429980bf04a2) (w 0x17025abc73f10ca 0x2cda1e0c3c10786 0x25d43b84b598816 0x23925adc2b712eb)) (q (w 0x20c09a817503ee 0x4d6042829300b6 0x195a0fbc26d16a5 0x6cc5a1465789da) (w 0x2396148828f0362 0xce419d82e30c6d 0x180e065860285c7 0xa3a09ac135051d)))) (q (q (q (w 0x32c2234637962e 0x127e599849e96a7 0x10941d48ae50db5 0x2d76117874c9667) (w 0x14545afc3150969 0x2d8e0e887fa96c3 0x21de544887713ad 0xa5c14d84970eb5)) (q (w 0x2d9e13380f696cb 0x8ac1348729017d 0x260c3e9855f044e 0x99c29247298a36) (w 0x2da605d8779049e 0x1ff42f082891591 0x146c29a81cf16d2 0x2b260bc8b5e839f))) (q (q (w 0x9a41158037039d 0x16a414882930e52 0x9141474729955a 0x91609681330422) (w 0x10ea231c31708c5 0x1c5a5afc22d00e2 0x2f25b4c22d01a2 0xec19a47f38fe6)) (q (w 0x2616175898496d7 0x2db603d887f0d9d 0x67c5b7c1b70209 0x1e725b8c1db02ee) (w 0x23441d348bf917e 0x2dce388887d0aa6 0x606029818102cd 0x1e6a5baca5d0db9))))) (q (q (q (q (w 0x58c2544b25964a 0x1b2c4cd86ea8953 0x238c2144b778e9e 0x22ae1fd88aa96f3) (w 0x1b41478b170dd1 0x2c5e4e4893f044a 0x1b41478b1f0dd1 0x27264e4893f044a)) (q (w 0x2c7e09f88dd0209 0x2dee19e83170675 0x167a493c015124d 0x1932415c7fd1056) (w 0x1d9404e8941094a 0x11f436b844b07b6 0x51c49f806d0026 0x2df64a280e5023a))) (q (q (w 0x2741a98a3f0ec9 0x80c46e8aa9010e 0x25145958b7d0482 0x39411e80ab0d6e) (w 0x1d9c3b183c50d2a 0x294a101c7730eea 0xdb41df876507f6 0x88c00a892f1442)) (q (w 0x1dd43b381e100fe 0x38c40442038406 0x16c01a809a81c7 0x272458b8905162a) (w 0x2c02c82050dd2 0x24fc08b807f0026 0x2942aa854910ae 0x16b42d8811d0286)))) (q (q (q (w 0x272c08282830b52 0x225c12182650402 0x3fc3e4822503c2 0x1c7c102405b928a) (w 0x16c442b83df077e 0xcfc1a88683119e 0x16c41184a51346 0x1a9c4a282251656)) (q (w 0x232a02dcb2b0896 0x24fc23e800b098e 0x16a04dc1290596 0x4c49f405b8552) (w 0x25a44114117802a 0xcfc252811d87be 0x2c102833b067a 0x45c4a2822500fe))) (q (q (w 0x12941e2811c8483 0x1f8419e833f0216 0x904111800d124e 0x78444b805b14aa) (w 0x26c2258945044a 0x2cba02dc1171656 0x129455688230b52 0x249c02c833d109e)) (q (w 0x25141128123001a 0x19da08ec1170896 0xd4402c824192ae 0x1b7419d881d01a2) (w 0x47449f800b0d36 0x26c225811700b6 0x16e4a28b2b044a 0x34581409b8406)))))))))) (q (q (q (q (q (w 0x80e30787f4823b 0x5fc58f8a6d1129 0x80409f81e11282 0x78410e822313c6) (w 0x5fe12c8a28827f 0x11416482f70679 0x15261e284148403 0x287a427c3c507bd)) (q (w 0x3445af489582c2 0x217606b885c919f 0x37a2bbc0ef0aed 0x114c4b840cb8196) (w 0xf6e06983da81bf 0x2cca493c29913bd 0xa641aa4969873a 0x25c60768a1886ab))) (q (q (w 0x2fa04cc60b0131 0x182e01781af0faa 0x1f5615b803116d9 0xc924e4c0451279) (w 0x23fc36849df878a 0x278e0d580de91ff 0x260242cc8590a91 0x22d432f498180f6)) (q (w 0x16de0d485b6916b 0x24541638b0d1441 0x9bc23c4a19917a 0x11e659a86ea84df) (w 0x154a50fcaad0bf5 0x1ba251fc809161e 0x8b44a44a538706 0x9b4540860c94ab)))) (q (q (q (w 0x1b7452986ea8c1b 0x1caa529c6890db6 0x1ce2540c69900e2 0x1d32554c6a900e2) (w 0x1842581c691047a 0x25c39e4b0f8466 0x2fa58bc6d70eca 0xd1459b4b1f91c6)) (q (w 0x7ac31c40d781ae 0x2cce5ae8722965f 0x2fa59ac22f13ad 0x2a9436e49c19382) (w 0x2d761fd8774954b 0x22cc359827b0e9d 0x2d765ae876496bf 0x2dba5bec62901bd))) (q (q (w 0xadc1d24b6f8376 0xfc449283f296ff 0x2e0600a881c924b 0x290c399807b0dc5) (w 0x12ec1d383a50bce 0xd0c12944bb874a 0x1492521c41507be 0x4cc28c81f502f2)) (q (w 0x15da28cc291051e 0x93c126801d02da 0x1a2411e86e88aef 0x2a616a80a89707) (w 0x10325c2c1671045 0x166428d440d862a 0x6261ad8188970f 0x1d04045808d0d65))))) (q (q (q (w 0x29c335408d951a 0x1dc403d85330e4e 0x54c46f4a8d8ffa 0x2bae575872a9713) (w 0x105c3f883c30809 0x1564948054880b 0x14923f8c23d0d0d 0x89c11588c5029a)) (q (w 0xc1c1888496829b 0x4ec097846c9717 0x1a9c47c89ca971b 0x1d2c22087489397) (w 0x29165228734971f 0xe525c8c3c51011 0xb9c1574b93802a 0xb641c342e793d6))) (q (w 0x122630b8488972b 0x56a5cbc5d30669 0xbcc1d54b998af2 0x2e6e0f9857e8757) (w 0x27564ea8a5f055d 0x71c34501c5 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(16,19109802617489906538005272892369387551),(18,1058448728380383377),(19,66498447071048940483936400),(20,62871669612204502599975048),(25,113259361722383),(30,193138595101796551330933891082),(40,14497276047),(42,8966113033551817031834),(44,1425454),(45,133604555841719),(57,927789357228875799),(62,14462634693044667080722),(70,981886983817388059),(76,145656971797817566969107077688709546737681),(77,133603213631566),(83,10551893412126692425745),(84,25942769225122153660669548427196984680334556897306),(85,563003285641297949),(88,1441248099434954784),(89,29319845736440270149992480),(90,69823878784448976383066262),(91,127001244287006),(92,127008023134391),(94,1288047087694594070),(95,1288047087694594062),(96,1288047087694561294),(97,26297162157915291007500302),(99,10470162465),(100,1058466322848464911),(101,2176931990524217401358),(107,436899746691670033),(109,117660227149882),(110,10469777441),(111,31738066224962816346259490),(112,12322861933837510909966),(113,436897547668365329),(122,113652309244507546731610184),(123,14905419600110310195234),(124,1378133375638200343),(127,1515693),(133,1753174),(136,133055538471123),(137,1324114368627277863),(138,1324114369164148775),(139,133604018970807),(142,133603213631631),(144,1058466322915647630),(152,846853145309220565352855535686),(154,29233222134314316329596796922178171858345584148490),(158,96218677321870),(159,1094477526070411414),(160,53330005327897),(166,7870322672225898957079418149060642),(171,10994520702001000833034),(172,10994736874783114616842),(173,10994736881380184383498),(175,129207784300717),(178,133605830852786),(180,128655344214187),(187,100617059385513),(190,128654740144299),(191,851283145722814619),(192,579418809022215563668775616648),(193,517972787932479526),(195,68173412163607),(196,36574286205931623916429337),(197,517946946456313882),(202,411078048925822023393198867443441444667426),(206,792729752825061391),(208,792729752825872427),(209,113643639274789055085649976),(218,747805852612901954708832616486),(223,32947139672586426409041964),(224,125356406612113),(225,8966144560948835467414),(231,136123914096138964260731154650880610000906),(234,11289668611578937106450),(235,11289920813158069854226),(236,11289920815357093109778),(241,729175),(243,1089973376687325334),(249,1491001),(250,14020966716625668972576),(251,68726725247035),(254,102816485294234),(255,1103507265045233832),(256,986406529787338927),(257,359),(258,1753177),(276,123617129618052973334986786),(280,11437526317883373985814),(287,36269877760486248263516184),(288,648571126657966112),(290,792375319070627035314632597536),(297,123315045737123898500644930),(298,1288077324264357913),(311,14020088509751536082989),(312,11585118260681968443421),(323,12987052816778052313120),(324,14351864159359312584731),(325,122408351372412926619615298),(338,14794739153262386675778),(340,983073),(345,2515266406971510306941989988876316),(348,1468229558850879559),(349,133055538454671),(352,8634058129426230091926),(354,963836847221055518),(367,1504253408134668358),(368,1094495120404390089),(369,8412710712440176369806),(370,1094502817254269082),(371,8670996655769617293516),(372,23879015370781403396653070),(375,118211728785558),(376,12175256455500821782538),(377,343),(378,12175328519691929477130),(380,129207784562893),(386,3514715),(393,1058448728716075162),(396,50583642456090),(397,129207784546474),(399,1035858154019414039),(400,109411771653782901061181479),(401,133054732345422),(402,36574286124867380446691360),(404,916177787583101432530488442964),(407,1504246261309063238),(408,1504246261309063182),(409,100953275899579284265820174),(410,1504245711217672206),(422,8412701699742960402574),(423,113813011112134),(426,284756435391235138336973930506),(432,12470404365078758055954),(433,12470512451469814947858),(434,12470512453668838203410),(439,8966135553199758074039),(440,8929278094399113904282),(441,1089990971021189270),(446,571983612963129055019895357466),(449,4612231007314720849945),(451,2028471240184721324206693776793610),(453,8412692696942356586638),(455,12482723873),(458,1053962173465280654),(460,133605830893746),(461,14362787863),(465,36574286156395326617550880),(466,1540279456911474758),(467,1540279456911474710),(468,1540279456911376406),(469,47834259308566),(470,3652689537967054798858),(473,8523422700980246069390),(474,127558852731055),(480,123314123386405015691821122),(486,123314123386405014953541657),(488,3579064711051085217824),(493,436899197472727065),(494,1558296054712647754),(495,1585320401054597152),(496,1558296054712582170),(497,1558295504352788506),(500,115459191160925),(510,119857237205085),(514,67797767440828522424378892325744795677),(516,73450656103665879947215002),(518,2211030263823540322784191168659484),(519,129207784661197),(522,1585320401323098144),(523,1585320401323032608),(524,1094495120471548054),(526,563013731606028348),(527,106393072887286448926679072),(528,12987052816778924777545),(529,29319845686869884500394006),(530,12618090910408166268998),(531,12765628834750780792858),(532,10551947470165694996494),(533,12322888959833724805134),(534,26599578080272879938953242),(535,355801964828901393),(537,1630361895557636173),(538,1585320401323098192),(539,2213825479221526577166),(540,17594266599438),(541,2066251526631850164238),(542,118211460325521),(545,194620672491619),(546,37783396502000237560561704),(547,68722698223645),(549,15705358563),(550,16242229475),(551,16242262243),(561,7564079388915934544008),(570,391843406298734618),(572,79173159346191),(575,1040455772025577647),(579,1621353597059530792),(580,1837534625711849512),(582,127008761045161),(583,128108541313192),(585,321),(591,58830449360938),(593,11437526324480443850790),(596,1062978719843836079),(597,16926990841650492131688462),(602,32947139636544433371283490),(603,1639378441399271468),(605,103371644007166285533864018),(606,130307833036972),(607,1179681),(608,927841582420713487),(609,94904624852840169098043423),(636,297140974714950986839901093940),(637,53330340937759),(639,117659958239255),(652,7870515857365382719099762496520224),(653,432),(654,1751936541212688394),(655,6442950715),(656,1769950939722170378),(657,1787965338231652362),(658,14315123789751604543522),(659,2312442300355490579888528234397714),(660,1823994135250616330),(661,1842008533760098314),(662,15089887040847405711394),(663,3449143),(664,3481903),(665,3514655),(666,3547451),(667,114363102060686),(669,1089973376687399062),(670,3481873),(671,3514641),(674,2069053383902744706180982057000994),(676,12987052816778924843040),(677,3514649),(678,3547417),(679,13872496536165609562167),(680,3514653),(681,53332488683552),(682,3383583),(685,5821316506247402456388216608251918),(686,12214599737),(687,3547423),(688,20106885878558996460207921833785753627),(689,1032515439619671655611281924127),(690,133605361385687),(691,963869287847886934),(692,3187043),(693,1094498968963571890),(694,3186983),(696,37783211944482009621430304),(698,3186987),(699,52174349017582079009859655311515041832),(701,3350827),(702,37781108803954884980383758),(703,563016481593032760),(704,463901001343385614),(705,3547439),(706,247603725700719154157431570448),(707,127008761307311),(708,3186995),(711,3350835),(712,13651153631026661179442),(714,26599578080260235488075790),(716,3547447),(717,1094498968963571893),(718,3383611),(719,32989308665882),(720,1040450275608510671),(722,13872496542762679066649),(723,10551929453568162258970),(729,3547457),(730,3187015),(731,96218407903247),(732,14647165200672710262850),(733,3285329),(734,3318099),(735,14942313105852063088706),(736,15052993570294320398402),(737,3579064710499651502097),(739,252563344724350999822212415498),(740,396364600662482975),(743,3383631),(744,10551974489564368805902),(745,3514703),(747,247613398288011824690650169360),(748,14564262037),(750,3187027),(752,30790016974870),(754,11437373169657520209951),(755,12617969311018801094687),(756,10551947470165694996502),(757,3514711),(759,12618090910408166268950),(760,2515308503280075497729613917339700),(762,11812593815),(763,544988887400284185),(764,100617260548239),(768,12765709902292852490266),(769,1441184320109928477),(771,481935743771099215),(773,2213820975621899239441),(774,73446855664506345344983054),(775,3481959),(776,66528238829624),(777,127008761258150),(780,3383659),(781,3416427),(782,8782530966338077492384473463119886),(783,3481963),(786,26296202859679909463449614),(787,37480722140563735033741346),(788,2454431560583041301546289728946210),(789,100063947218976),(790,3383667),(791,3416435),(792,3449203),(795,2213861508018545573910),(796,34456821090472030252523530),(798,282280554095039643588122443794),(799,118209782366383),(802,120410483581133),(803,8966135553749580988598),(805,563016481593065532),(806,542278793642921171429886263318),(807,207261968826400),(808,13356171447),(809,264949393987766175309473579026),(810,29319698112943136233275424),(811,563016481593196636),(812,133605831188693),(813,563003285842886688),(814,4243215057748501389391),(815,11437373169657520111647),(816,12987435648586110173216),(820,63169953139549035506647062),(838,16443408573),(871,10551929453568162258958),(886,28723388447),(891,1099011915513651410),(900,837701420219359255),(902,37783396492985339107278880),(903,123323642009937538569273382),(904,420),(905,27808651550416138681237526),(906,1040432130981044275),(907,16926990841650492131713038),(908,1040432681274695830),(909,8375664079363223412878),(910,127008761307319),(911,118761685901495),(912,15089999657227509891106),(916,2028436574840827119644608366379039),(927,416),(952,428),(956,117570471175457090184601610),(958,14315123807345938333762),(961,130872972157180921396854798),(997,1094495120471548102),(998,125359158403281),(999,2629919),(1000,270246216292581401),(1001,4026925088),(1002,255041945254986797511415685137),(1003,29319698112917294823981078),(1004,194067560792096),(1005,2066251526631850197006),(1006,29319845736440270149648410),(1007,3449209),(1008,1026938926433222798),(1009,837722313356206107),(1010,1094503917638443206),(1011,8634058124470709272606),(1012,118761685909711),(1013,3088737),(1014,127558852665527),(1015,36574286124865180886564896),(1016,85770027606044),(1017,1589788262728417302),(1018,424),(1019,481935743771074586),(1020,4612203985716957077578),(1021,32438948806682),(1022,17594266632214),(1023,846849518089030855946956030024),(1024,3088695),(1025,12212194965348715659298),(1026,8634058125577939419334),(1027,123615875086320927760375818),(1028,53332220182560),(1029,68723436568618),(1030,133605831114962),(1031,2213825487468602064910),(1032,14832820437),(1033,1058466873409683663),(1034,1094495670428688586),(1035,119852807692343),(1036,1026940026280878283),(1037,8412692695292820635790),(1038,1058448728514674830),(1039,1058459724436398255),(1040,19949416053143706691321866),(1041,1094478076094898346),(1042,32342123247850964247633937),(1043,837736057318883360),(1044,114363101986887),(1045,55617339480852335115362330),(1046,108205613165563492789141574),(1047,14430126223),(1048,8296213655892576140887563882840074),(1049,13651540937845836177511),(1050,11142315338119512449038),(1051,2089335797133173826439968242941962),(1052,127558852591791),(1053,481918149437308975),(1054,1396182408629731366),(1055,1094498968695120022),(1056,66524144861216),(1057,11289920815357093109783),(1058,1526756559844163594),(1059,113808983597131),(1060,114912857423888),(1061,2629947),(1062,37782510797050629058805791),(1063,12987052816778589241376),(1064,1044962122311065775),(1065,63779392733266),(1066,127008090284182),(1067,3514721),(1068,11843354684208932642848),(1069,3481935),(1070,3579082724898160984081),(1071,4612208486565724749856),(1072,3383643),(1073,2892123),(1074,3416379),(1075,2580767),(1076,517972787932512298),(1077,1040449725382910154),(1078,26391433527334),(1079,2213825487468333629454),(1080,837769590141607959),(1081,3383607),(1082,4464634531777025081376),(1083,37783174879837282938126358),(1084,52174511276858908223245567086349860904),(1085,199018786103370),(1086,3449175),(1087,1292580927314640918),(1088,252227419736555537),(1089,3383639),(1090,213862125977699),(1091,2547999),(1092,463901001410535438),(1093,549957784193497929607120731413282958934050),(1094,1040432131183337622),(1095,117659958714422),(1096,3416445),(1097,98967590600828),(1098,129207784399021),(1099,16309330098),(1100,15089733922307694649371),(1101,163425616602537183590800834570),(1102,100059584921630),(1103,1058470170803519662),(1104,1094504467595583658),(1105,1508759207657734176),(1106,3416411),(1107,1441220608355901472),(1108,1094503917571162290),(1109,37782510941182860168790047),(1110,127006881996969),(1111,1040432130981970062),(1112,8486484121853924925523),(1113,10469482555),(1114,93694961005834405492809743),(1115,109413689344166),(1116,436899196801646618),(1117,1053905541636317214),(1118,1040455773166624934),(1119,1053968764360220768),(1120,1058470171944542378),(1121,15369650290),(1122,14315123789751940145186),(1123,14942272563556993196059),(1124,14631010397),(1125,127007553347726),(1126,11585609222867454459951),(1127,247724369865023502),(1128,120406858768467),(1129,3039553),(1130,1053962723422486682),(1131,3039543),(1132,66527433523256),(1133,113812742193233),(1134,102816753819802),(1135,32989308600346),(1136,122406174417886809864421391),(1137,287),(1138,960738189015586722443776229393),(1139,1441184319908610073),(1140,1040432681274704047),(1141,13872496542212319518776),(1142,13208332681418425950255),(1143,7852679198),(1144,11142315338119445266446),(1145,13651540942794041221170),(1146,1053956124741918895),(1147,188022327369750),(1148,466999),(1149,1053944579064004651),(1150,133053592027315),(1151,100063678767134),(1152,11031603344631304355874),(1153,11585073224686030372890),(1154,1058466322848465038),(1155,63779392602162),(1156,4612095878432226017311),(1157,1058448728581857422),(1158,11437499272096421175334),(1159,1044962121573064870),(1160,2213861520664204410902),(1161,128107534688406),(1162,15503999119),(1163,103915594293390),(1164,11585073225236054728730),(1165,13893181582),(1166,12987070831177165439005),(1167,14905419600110645796898),(1168,927808051544481870),(1169,1058466323049865370),(1170,1089991520709853338),(1171,247616118444883924500303011850),(1172,1094495120404332698),(1173,3449191),(1174,1035927976296177703),(1175,14430126247),(1176,8412710711340798935190),(1177,6899906536318566621334),(1178,563003285641101341),(1179,118211594494102),(1180,120410617782426),(1181,118211594543254),(1182,96768768680078),(1183,1094477526070509718),(1184,1094477526070542490),(1185,1089973926376063130),(1186,133603213639863),(1187,13208386729564038815782),(1188,4026990624),(1189,1094498968963555482),(1190,1058466322915647686),(1191,6715263390866586460175),(1192,10551929440923711389721),(1193,1292583126337929242),(1194,309521584070576447957808676896),(1195,30789479956497),(1196,409860003831472150),(1197,12214304800),(1198,114852565067372739238002739),(1199,563003285842837578),(1200,8634067138824709456076),(1201,10551893420373096783894),(1202,1441220603993653277),(1203,1777869),(1204,103371201177185291808202822),(1205,68916704768358342830153928),(1206,1040449725517127830),(1207,63140865388218089759925032312006836290),(1208,123624471534807939987857440),(1209,1099011914909311159),(1210,48384350666774),(1211,355810211233259542),(1212,71032804604059206840443037),(1213,26296202859679909463449626),(1214,13651153631026661310546),(1215,86441553765684210439553055),(1216,103366957998188231465033759),(1217,3758489632),(1218,120402764980251),(1219,963849490866233359),(1220,10551893412126692392977),(1221,12986944727088460570656),(1222,120960976511003),(1223,133605831155925),(1224,117656066662489),(1225,127007553347729),(1226,20106885878558996460207921833785753618),(1227,15571149026),(1228,10552235715936553009183),(1229,10551803340134145040398),(1230,118761684885527),(1231,123615100178952994213257226),(1232,68723436552224),(1233,13960339658),(1234,14497276114),(1235,8966135536155247419546),(1236,15368921145),(1237,1711436585663037499),(1238,118211594543306),(1239,68916852234211894783967389),(1240,1914089222441812010),(1241,409871001766641678),(1242,14020088512500852293691),(1243,8670996655768945770638),(1244,777500098112323837167787278395),(1245,927820696397815889),(1246,118211594076303),(1247,16241279009),(1248,29319698112917294823981070),(1249,7600761199081552486428),(1250,37783396411922744837668895),(1251,1053910490243981411),(1252,113811266068649),(1253,1441217857966276663),(1254,1026942225773822109),(1255,8929206035155875692742),(1256,127008761372873),(1257,96218677125262),(1258,8966176092744169758924),(1259,1441220604195176480),(1260,1044962121573015718),(1261,1094504467595583690),(1262,1441220604195110944),(1263,36574286124867380379582496),(1264,10469711900),(1265,31738066224962816346284066),(1266,2535548817784198423396313035063306),(1267,13893189713),(1268,1044962122311327951),(1269,1058466323519676623),(1270,1035941172315086919),(1271,2028404384168196360188290884845583),(1272,101167352119471),(1273,8412701696994047139994),(1274,381),(1275,96218408689806),(1276,14020088512500852293692),(1277,1058448728514699406),(1278,13208413748962376736809),(1279,12349530255),(1280,282280554205729115229634494482),(1281,10469769277),(1282,113811735838895),(1283,517249969341432039186687935647780430217282),(1284,125358554357967),(1285,70730683825120790760251596),(1286,481917599077490714),(1287,11584825526706189361181),(1288,1630397080533745738),(1289,1666430276136091730),(1290,103910358843423),(1291,127007486197935),(1292,8523422707028097401039),(1293,8670987648019868377263),(1294,819754099772031033),(1295,353),(1296,118761685827751),(1297,133049028067385),(1298,12765709902292852555850),(1299,114363102257303),(1300,11812593834),(1301,102816149790893),(1302,98967590600824),(1303,1094503917571063974),(1304,102816753819818),(1305,8375664084311025746090),(1306,842269349196808334),(1307,85768417255452),(1308,119853277724761),(1309,1049465171444301974),(1310,129666223359703027364331542),(1311,7600761199081552543776),(1312,1089950282781990928),(1313,8276094665860160089353458796740640),(1314,8634112154473641828406),(1315,127007485984943),(1316,100066027577372),(1317,96768768680081),(1318,481935193277063182),(1319,96768768688143),(1320,12214280222),(1321,14629994526),(1322,32989040082969),(1323,945838393240854617),(1324,990912328639144093),(1325,13355929156955920621615),(1326,119853277749278),(1328,119854821285981),(1329,13355924648408021327914),(1330,129205167063215),(1331,1094498966815842487),(1332,13651113095330339184727),(1333,16242221173),(1334,124806650757288),(1335,8412557571359201657000),(1336,819723859510845494),(1337,1099011914909573335),(1338,101167352111254),(1339,8412557571909225906343),(1340,102816753729704),(1341,120410617364555),(1342,1040432681274720431),(1343,69823878640316744065187990),(1344,981884780364947479),(1345,111833718681875605451677746),(1346,15827824379233628250182),(1347,129207314809039),(1348,11437499272096421175318),(1349,203417369329699),(1350,62266394973562410019053594),(1351,981897975645864011),(1352,12765664862997775466522),(1353,117660226895895),(1354,1035926881885814886),(1355,411077715929231053555777641852316439298066),(1356,113643639274780257918885944),(1357,33),(1358,1062977069300981809),(1359,1441184869798633497),(1360,1020159311048953521966351319072),(1361,8412557571909225906326),(1362,113256140496911),(1363,119854888337465),(1364,100063879880727),(1365,1053908291220725859),(1366,413),(1367,1950125162796302374),(1368,124523971651311920491200544),(1369,24181431311140196295327758),(1370,114363101986953),(1371,1747464832456163372),(1372,113811266068646),(1373,1414190210337841178),(1374,27506087995559712257204238),(1375,1441218407722090521),(1376,1441218403963764753),(1377,1441182120080048145),(1378,14020088509750865256508),(1379,108202661326189092844003375),(1380,32947139713105627372126242),(1381,14955417426364607916704153666395979791),(1382,8338820125312871612444),(1383,113811198918822),(1384,648571678628700176),(1385,10551749296938616569873),(1386,1292566082363932698),(1387,981863890114289680),(1388,371),(1389,113257818472505),(1390,1585388571379499040),(1391,206716307021912),(1392,11806974655902626807840),(1393,199018785882147),(1394,8043744286519219970071),(1395,11806974655894640771104),(1396,2535548817784198423396314847182882),(1397,8043618185727237677083),(1398,13208332681419566997542),(1399,113261912113209),(1400,539769061058762446553242501160),(1401,1026919682966642856),(1402,108203104088588605979025455),(1403,10552519497143533436942),(1404,927843781712404495),(1405,113256207949902),(1406,8322293849),(1407,927827291655610446),(1408,8670987648569691291822),(1409,12482723897),(1410,133605831155922),(1411,981886981669904411),(1412,1053944575707963435),(1413,1040450275608486038),(1414,69823878775441777262977166),(1415,544999332492271641),(1416,102260755873824),(1417,133605361377423),(1418,12987070831177367224352),(1419,981897980947316763),(1420,1026937277166207174),(1421,2312442299146564760276648040136722),(1422,104580717400684026562592794),(1423,17594266632206),(1424,109412029908202684592807978),(1425,270367),(1426,1876001),(1427,113812742217870),(1428,73148683042801838890270862),(1429,133605830910135),(1430,68915671633582329186009230),(1431,34456821090474779031592970),(1432,96218677297201),(1433,102266795671609),(1434,11806479223651947700256),(1435,53332488618016),(1436,1277985),(1437,16624501051264459453153294),(1438,13825065017),(1439,2312442300355490579888528234397719),(1440,14630469665),(1441,117270269065076169429549090),(1442,175934074650656),(1443,1040432130981044273),(1444,1040450275608232111),(1445,2312442301262406305528384630046738),(1446,127007485976746),(1447,335),(1448,563003285842821152),(1449,68722698215453),(1450,12175256457150223441930),(1451,1193225992035504769351963476334033625973735442),(1452,563003285104230429),(1453,463919145969901590),(1454,981897974974750798),(1455,12483526717),(1456,63140865388218089501526482497327923234),(1457,517946396431958042),(1458,199027308986435),(1459,122105197404644304371384354),(1460,247725469376651278),(1461,12322780866295170981919),(1462,26297162157928485549760526),(1463,125356406612143),(1464,68915671624574580175487142),(1465,66194370657973198062354454),(1466,14630494238),(1467,10552375365462783164430),(1468,409860003831472142),(1469,113813212414094),(1470,20106703297252134850209573165670432802),(1471,12618036865563303231567),(1472,1058455326389821582),(1473,466974),(1474,73450877464594764998754476),(1475,311),(1476,481918149437284378),(1477,1630361895557537869),(1478,1612345298024603689),(1479,8634112156672665083962),(1480,544988887064903712),(1481,1053962173465026702),(1482,16617236411973846406574652797659201545),(1483,1932087675817869326),(1484,14905446625006609326090),(1485,819723859779280984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536600,get4 s2536600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136a52fc09707c5 0x31c4c14ad995b2 0x89459688dd013a 0xf425cec1a50352) (w 0x1efc3ce83d1847a 0xf443cf4b9f8d42 0x2e7c43487c30d46 0xcfc17584bf03c6)) (q (w 0x8640098a27067a 0x6a4567814b03b6 0x113c38e8045034a 0x48c193809b103e) (w 0x96c009821883c7 0xc9c04d8925067a 0xf460918acf008a 0x5740f181bb0209))) (q (q (w 0x48c02281a5159e 0x1f1c511898283c7 0x6a45ce81e3137e 0x26c0228123034a) (w 0x8941e841e3864e 0x21a406a82eb1306 0x1ec43d487ad0dc2 0x6a4567814b0cf6)) (q (w 0x1c740228123034a 0xc9c04d881f089e 0xf440f1810a87a3 0x5ec40182f083c7) (w 0x1b0a1e8c4550616 0x1144220819504ee 0x3b409783d10932 0x160c0cb886d0036)))) (q (q (q (w 0x7c43fa861f0a36 0x19f4186804c825f 0x2e3409c8b5505e2 0xd7429586530b9a) (w 0x71426b84db08ae 0x52c24a815504ba 0x1fd4307812f01de 0x260c0f8873f0c5e)) (q (w 0x13614b87d304ca 0x1a04097c02f0c39 0x1ebc38081398dce 0x31c28d8297009a) (w 0x4e63ae8138809b 0x194c12e835d1425 0x11044348b8d0296 0x1cfc31787f50c1e))) (q (q (w 0xbc409786e285e3 0x9944c181f10a36 0x1fd430f8ae30fa6 0xc3456986d4861b) (w 0x19bc178867c861b 0x42c28d8139061a 0x1f4c132898303e2 0x21ec3fa861f15c6)) (q (w 0x27408580c7009a 0x1fd430f83d9010e 0x6541788138809b 0x5ac4c384550536) (w 0x59c0cb849b093e 0x7c413282610296 0x16410489830fa6 0x187c571851b0b06))))) (q (q (q (q (w 0x249417584bf0fea 0x14cc29f8209009a 0x164227871d0ee2 0x136193809b03c6) (w 0x1ff405f8035100d 0x31c3318665080a 0x21c04e8677067e 0x19bc33c89251346)) (q (w 0x18a209cc6730cce 0xdd425f84b1114e 0x133450486850d06 0x63c257846d0902) (w 0x4e41758869092e 0x199c340867d0882 0x6bc0d5867b0cde 0x215c299804d0352))) (q (q (w 0x183c28d85b30ee2 0x113c38e87f50c3e 0xc9c04d81e300b2 0x4be0d7812e809b) (w 0x1bfc33f86e501aa 0x146c026875b0f56 0x4e2026c1e300b2 0x14cc42b80bf005e)) (q (w 0x31c04380590ee2 0x4e617e8925013a 0xbf44d184c70fd9 0x6bc22386ea82cf) (w 0x31c09c86650d56 0x13417e8925013a 0xc9c04d81e300b2 0x4c49984ac809b)))) (q (q (q (w 0x2414492844d002a 0xc9c04d82fd02ce 0x10455a40c78082 0x9840be81808273) (w 0x25240d48265034a 0x4c11082251306 0x10419d80150012 0x1341a880c7013a)) (q (w 0x3a401440c79536 0x31c09c80410c8a 0x29e2014c04d06a2 0x268c4ff84a5028e) (w 0x1c7422784c71196 0x136193809b0fda 0x17e4402889514dd 0xa9c48d82bf0016))) (q (q (w 0x26c226848f098e 0xa40a3845b064e 0x29a43bd40c7809a 0x115c228878b0f5e) (w 0x51e1e283a48273 0x27fc32884c70675 0x52453740c7818e 0x2a8c53b80050436)) (q (w 0x1e6c3fc87b88293 0x22540a487b10f1a 0xcf418182eb0996 0x27fc3288b7b0676) (w 0x26c026844d0052 0x13608580c7064e 0x29ac07383fb13bd 0x1e343cd87b90f6a)))))) (q (q (q (q (q (w 0x76c45b40c78cf6 0x48c40f8b2d072a 0x255c56840e7808a 0x255c34241498cb6) (w 0x5244ab867482cf 0x16425f824102ce 0xc9c04d80c701ce 0xa4085804d044a)) (q (w 0x1dc44048a3c809b 0x1efc427879c818f 0xd4402640e78efe 0x59e1ed86e88293) (w 0xad418783f70bad 0x1a6c21288090aa6 0x1dc42f58a9b040a 0x1a7435086930d4a))) (q (q (w 0x11c19386990d2e 0x10920b5c029009a 0x18a20bec2f31052 0xfe41fb817503f2) (w 0x25244c1861111b2 0x1d743de87a10aa6 0x5f611e817d0e02 0x5d40d684f115e1)) (q (w 0x23641c282d7061e 0x20244a489830c22 0x6063c987890aa6 0x8140c0817d0215) (w 0xa402680411536 0x1e8a0bec16b047a 0x5f43c2879502ce 0xa402c814902d6)))) (q (q (q (w 0x524465402980b6 0xa602680410052 0x48c026804113ed 0x4bc28d40298052) (w 0x1362f583a68083 0x16e4eb87cf0bd1 0x1aa43758b0712a1 0x59e01786848293)) (q (w 0x24ea0b5c00b0a6d 0x6dc0cf417d80fe 0x1aaa0c0c12302ba 0xfc41fe41958b4e) (w 0x37435e41db87ea 0x86e015843883c7 0x1072120cb5f1291 0xa9e4a485530a02))) (q (q (w 0x42a15fc5f70d0d 0x132423d42f1934a 0x49c48a81a5061b 0xb3c4b8825286bb) (w 0xd4c0e283a5107a 0x1ad435f83e904be 0x1b2435e83c50d96 0xdd4043819486eb)) (q (w 0x16cc2af85991106 0x1fbc321863b04ca 0x29244ef850710ea 0xf1406e8b2b0d62) (w 0x21d20cac6c90d7a 0x3740ca8b5f0fe2 0x65636486bd078a 0x27921bac7f10d91))))) (q (q (q (q (w 0xf7c00e82cf00be 0x9341d283a70a92 0x16744418857049e 0xf461e285a90b62) (w 0x2d7c1e8837513ad 0x1ad435686bf0d66 0x1b2435e80dd0d96 0x13841a984e3038a)) (q (w 0x2b321bac19509d6 0x153c08384670562 0x220c3ef883d074a 0xf142d485ad10e6) (w 0x37a1e8c6c90d7a 0xe942a7846705a6 0x166444187df107a 0x105430285fb0bfe))) (q (q (w 0xa3c14982790a1e 0x2cac3588a4907a2 0x13840e2835306ea 0x65427584f709c6) (w 0x1b2c36486ad078a 0x14720cac6bd01ba 0x1f74059805f003e 0x20341b686bb1192)) (q (w 0x4b40368525107e 0x1ab435f883d0426 0x1af406e86c90d6a 0x9e413a81950216) (w 0x2cac52486b10d96 0x2a6420a437596be 0x165c43988570c76 0x37436586c906ea)))) (q (q (q (w 0x2d7c5958a490d7a 0xf4658289a486eb 0x1b2c1ba87d91629 0x1aec1a986bd01ba) (w 0x65408583d106da 0xdd65af8b2b1492 0x2cc1ba801f0c71 0x22cc13a89e10fba)) (q (w 0x1af406e84cf0d6a 0xdb435d88c906a6 0x1b2c0ca810b07a2 0xf441b688c9057e) (w 0x1b2435e81950216 0xdb432d86ba832b 0x3741dd83bd077e 0x1af43658009000a))) (q (q (w 0x8941108a48857f 0x37449f824086eb 0x141fec6bd06ea 0xcec51f4405800e) (w 0xf144fb81a50996 0x2b1a223c6c90d72 0x1aec48286b70406 0x1ac422386af0cb6)) (q (w 0x24230844b080a 0x1b2435c83c50006 0xafc35e80dd0d96 0xe0038195087e) (w 0x1b0c23e848111b1 0x1af41e283750006 0x1b240048007000a 0x1b3a001c2bf0d72))))))) (q (q (q (q (q (q (w 0x157c2cc8293116a 0x21c1f440058b66 0x1acc5af85530b3e 0x71426f81e114ae) (w 0x1af406e81950d92 0x1c8451b8a42857f 0x260c4a48857035a 0x1ad435686bf0ee2)) (q (w 0x894120809b0d96 0x48c35782bf043a 0xafe35e80dd07fa 0x198c35b835102d5) (w 0x1af406e888112ee 0x6a44c1437580da 0x1aac1ba86af0bea 0x1b2406e82bf0fe2))) (q (q (w 0x127436242bf8d7a 0xbac252814b06eb 0x99430c83eb04ba 0x18ec1fa88c90a22) (w 0x1b24283832510ea 0x1b2c35e8195087e 0x139427582bf1492 0xefc1e282f087fb)) (q (w 0x21d41fe8b5e85e3 0x1b2427284eb05e2 0xbc615f8a490d7a 0x101600285ed0bcd) (w 0x1af435d88c90fb9 0x1aac20286b8888f 0x2924358844706da 0x10161a98087057e)))) (q (q (q (w 0xdb435d88c90631 0xd4c20283c50216 0x1af4364808705e2 0x12941ba42f183c6) (w 0x105428581db05d6 0x16a42d8861910ae 0x52c132828f10ea 0x10fc364826304be)) (q (w 0x292436586bd032a 0x29244f08241057e 0x76e17881e3057e 0x295c0f183e90aa5) (w 0x1af40ca81db09be 0x25ec35542f18d92 0x292435882f1010e 0x76c0e281e3057e))) (q (q (w 0x3a40e0805685e3 0x19540ef833f1386 0x20bc49d86b70482 0xfd446483eb05d6) (w 0xafc52480030d82 0x1b2435e8a5703c6 0xbc408583bd0562 0x154c0ca81db09be)) (q (w 0x78c0ed84df14ae 0xe35e81950d92 0x3744398ab10aa5 0x1af436481c50426) (w 0xafc52486b10d96 0x2a8202bc00300da 0x3762f688830b66 0x2d7c12f840507f9))))) (q (q (q (q (w 0x1ae2074c05704ca 0x232406e836d074e 0xd4c001806d0d96 0x3a443a84eb09ca) (w 0x15c15f8a490d92 0xa3c2d88857082a 0xafc52486bd01d2 0xe35e81e3146e)) (q (w 0x1b1c364857f0d95 0x1b243f889e10006 0x15e00887e08007 0x1a9a006c8bd001a) (w 0x173c19740dd80e2 0x218c1ee40e98bf6 0x76e09189f6832b 0x3bc0798a630dfd))) (q (q (w 0x1e7c3fb876683c7 0xafe14480bc8483 0x2472178c0d5085d 0xb5c5be4375878a) (w 0x23640fc8175070a 0xc3c4a489830c22 0x1c0450f841507be 0xf4c11e80e50eba)) (q (w 0x260a1eec7c70d4a 0x1e821f4c1ad0472 0x18c1f143dd87ba 0x1dc418280910ffa) (w 0xfd4451833087fb 0xfce1f983ef05d6 0xbac2fd8add07d5 0x21c05f8ab30aaa)))) (q (q (q (w 0x154405443eb87e6 0x1dc449a8b591292 0x2c40e40a98816 0x219c4cd40118022) (w 0x7ec446427184e2 0xfce4cf83cc83f7 0x1c84202c22f1291 0x111e16b80de885f)) (q (w 0xa2c2df83cb0aa5 0x6c41a4834701ee 0x2ab42d488a71582 0x69400a833a8693) (w 0xd3e15e834e88cf 0x1ff44a482470bc1 0x23a40ee8b6e88f7 0xf244ba447d94fa))) (q (q (w 0x7341ac84da892b 0x1884311851d0b72 0x5e409b84b70c4e 0x66c43682d30036) (w 0x183c28d8583128e 0xc2c39f862f0fea 0x26e20e6c441093e 0x15fc4df84eb06da)) (q (w 0x14d42d989d70c22 0x26221acc26d0a36 0xf72199c0310666 0xfe43be449b945e) (w 0x3a421a449d87ee 0x10d62b583dc81d3 0xf7226fc9d50ac9 0xc439344e18ac6)))))) (q (q (q (q (q (w 0xc43b9450b8cd6 0x117c0ff45118d06 0x13a627483dc83ff 0x15ac24f844107b9) (w 0x96c3e1844b072a 0xbac3df814b02c6 0x14de1648045067a 0x1ed429b8057159d)) (q (w 0x24140514057808a 0x1f2229bc2c9008a 0x187c24b84d70a1a 0x62c38887f50c62) (w 0x1cdc1ee81d10882 0x112c1ca88f50c8e 0xbac04387bf0f86 0x1d341648045067a))) (q (q (w 0x1cda02bc0570a6e 0x21c1ce802908ea 0x15e5a680570f0a 0x1a9a09ec0450279) (w 0x11448b40cf819e 0x4f40fe8261145a 0x4f41548056827b 0x29343ca40578dd2)) (q (w 0x344488413d8f86 0x994353807103e6 0x250413087370dd2 0x1f4a0c5c263038a) (w 0x48c59882650552 0x98c130818b11fa 0x21c178418b82c6 0x1a0c374818b0ee6)))) (q (q (q (w 0x98601f816300ae 0x33e34180cf0dd1 0x14cc070898d014d 0x1fd43b883f510b6) (w 0xac3d18345166e 0x33c34187730dd2 0xd143d140cf807e 0x9843b9802b027a)) (q (w 0xfc34140cf819e 0x2572067c045019e 0x2ab42cf83190c92 0x98601d8b1e827b) (w 0x1dd43b289090e79 0x5e425a42f184c2 0x25c136824e88eb 0x14fe13f8a6c8a6f))) (q (q (w 0x4cc0e882270aed 0x158e45083dc8aa3 0xf721b6c36d07b9 0x77c1ee41dd83ba) (w 0x13f627e83dc83bf 0xf72271c4e307b9 0x139c1ee44e589ca 0x112622483dc89cf)) (q (w 0xf72227c4cf089d 0x133c0f244dd89ba 0xda61b483dc83cb 0xf721b5c36b07b9) (w 0x24a41ee41e183c2 0x1136267844c8ad7 0xf722dcc94b07b9 0x24fc1ee45cd901a))))) (q (q (q (q (w 0x175e26789ce8b9f 0xf722f3c7e507b9 0x276c1ee45f78cb2 0x188e3e583dc8c33) (w 0xf72321c98f07b9 0x166c1ee46478c8e 0x79e26781e68b37 0x29021ccc39907b9)) (q (w 0x299c1ee4659899e 0x5960b283dc8ce7 0xf722b2c56507b9 0x25141ee467b94e6) (w 0x1a5e4b983dc8d03 0xf72351c82307b9 0x10641ee46a5934e 0xb9617283dc8833))) (q (q (w 0xf72170c2e107b9 0x1bdc1ee41c38386 0xaee26782ba8d5b 0x2ca21b9c4cf06e5) (w 0x20541ee46af899e 0x102620483dc8d73 0xf72191c4cf0645 0x133c1b846bb9282)) (q (w 0x1afe45483dc86e3 0xf7204dc09b07b9 0x133c4a1413f827e 0x44626781108d83) (w 0xf7208ec11d07b9 0x45c1ee46c3912e 0x1b162678924822f 0xf7202ac05507b9)))) (q (q (q (w 0x18341ee46c7970a 0x1b264ea83dc8c1b 0x14ea09cc4cf0271 0xf441ee453b899e) (w 0xdbe1b783dc87a3 0xf72063c4cf018d 0x11f41ee44cf9626 0xf7626f83dc88fb)) (q (w 0x137e55685a91689 0x1e92088c111125d 0x10043fb46e195fa 0x1b9e1b688d48803) (w 0x178237bc22f11b1 0x11044d8470183a2 0xf143ca475d8fea 0x2abc28d477b8f12))) (q (q (w 0x1e1601588da8eff 0xefc39c8b9b0e6d 0x27e420685148f27 0xbcc2f7440d89da) (w 0x1e8600d8a908bdf 0x127428e8095017e 0x1e44048553059e 0x1dc418285330bde)) (q (w 0x1a3c06886d08f53 0x13960e284e48f5f 0x119a3d8c1f30269 0x1412233c04306a2) (w 0x842327c22f0c9e 0x70402941138226 0x1ee639883450cd6 0x1b4439c87f31239)))))))) (q (q (q (q (q (q (q (w 0x29641f786b1010e 0xdb41de806d0f5e 0x191c311872d077e 0x17dc1b685cc8c47) (w 0xc743dc86548bef 0x206415787270e5a 0xb2400483bf0c86 0xac426785650586)) (q (w 0x17dc35c862305d6 0xb0e39887af0b36 0x232a2fbc9670ac9 0x21c22489610cd2) (w 0x247439c462387de 0x1c1c4b185550bf6 0x112c17e80110e4e 0xb0c3d7806d0c46))) (q (q (w 0x1ac41df84cf0d72 0x1cb41b686d114b2 0xba2161c5650bee 0x258440e87070982) (w 0xef449d82b10e4e 0x1ebc36885f70586 0xfbc04386b905d6 0xb0e1b6892f099e)) (q (w 0x1cdc39c81f306b1 0xb0c3918565077e 0xd6627584e48587 0x2f406080170f61) (w 0xf9c0e1806d0d1e 0x16cc39286ef0e5e 0x1054302854d0abe 0xefc3d787310e5a)))) (q (q (q (w 0xf9e36882c307ea 0x19ac26089f70e0d 0x217405f84cf125e 0x1b441f38055010e) (w 0x18142af836d0e4e 0xefc3d7872d082a 0xb8a02ac2c307ea 0xb0c39887cd099e)) (q (w 0x275a02ac56500aa 0x15427f42c3844a 0xf9e30a80f485c7 0xf9a272c35b0ffd) (w 0x1c94397828b14e2 0x1b43c143e78e6e 0x17de53087a289ff 0x216430ac22f051d))) (q (q (w 0x19561e9869e8c47 0x1dfa334c4850a09 0x1644cb8a95021e 0x40c07e845b08b2) (w 0x1a7a22dc7310202 0x28745c3821300ea 0x19ec2b386c3038a 0x1cc407e81030202)) (q (w 0x159e22c845f0d2e 0x1e6c32a89a90afd 0x3f444985670f6a 0x15fa2b3c1030202) (w 0x224c3da879b0caa 0x1956081810101fa 0x195632a89a90f69 0x1dac59b830313cd))))) (q (q (q (q (w 0x12a43d68b250c0e 0x7141a987b508b6 0x195436188c30d2e 0x11642b3878d07f6) (w 0x1e6c22e82ad08be 0x40c08080fd1126 0x16a455f869e855b 0x1d1c3cd826d155a)) (q (w 0x40407e8893055a 0x14ea07ec7b50206 0x1fc1b9410180fe 0xab617983a68207) (w 0x1c7a0cac195082d 0x25c4a94303875e 0x8141d344598bd2 0x1b4085871110fa))) (q (q (w 0x1d0a181c30306a6 0x1f2222dc78908b2 0x2b5c20b445d9322 0xbac0ca445f8cee) (w 0x4c0b5833d067e 0xc0c04040138016 0x6561fd80128103 0xebc3f483691411)) (q (w 0x108a254c0fd0102 0x21da046c45b011a 0x1bac34486d3045a 0x9c464808d0da2) (w 0x1b400880a301d6 0x23617584bf06a6 0x1b7436d8a5d0025 0xbc0d7843a8027)))) (q (q (q (w 0x28e3958675102e 0x108e01781af1675 0x10ee35487390d0a 0x1cb433b84230d35) (w 0x4c051843b032a 0xcf419f808d00b2 0x1b425f800b0fd2 0xe44155830306a6)) (q (w 0xec425485d7071a 0x10f2009c081075e 0x4c040808d86a2 0x4c00589048027) (w 0x5aa009c0810762 0x3f404083671412 0xec400583948147 0x2e00980810146))) (q (q (w 0x141428484ed08b9 0x20607e82ae8027 0x206a051c0fd12d5 0x3f4082419581fa) (w 0xaae07e89cc820b 0xeca157c0fd0fc1 0x3f41a6430381fa 0x2d607e80b4867b)) (q (w 0x28221a6c0fd0715 0x3f4537438b81fa 0xe5607e89308723 0x2a8a1d7c0fd14fd) (w 0x3f40e143b381fa 0x108e07e8b0c8387 0x2c6221dc0fd13e5 0x3f4204443d81fa)))))) (q (q (q (q (q (w 0x70607e81c08813 0x25e222dc0fd135d 0x3f457944a981fa 0x175e07e8b708acf) (w 0x2dba32ac0fd1431 0x3f44db467b81fa 0x1a7e07e86c88d2f 0xb9a006c0fd0019)) (q (w 0x3f41ee42e781fa 0x3f607e847c87bb 0xddc033884506c9 0x5c15b8b5b0756) (w 0x17921b2c4390ffa 0x2e54042447d8aba 0x260a361c30f0106 0x2d3c5b546c9841a))) (q (q (w 0xa6414d897c8e0f 0x1640a9849e8e63 0x1d1e39d829b052e 0x2c2a3b5c3c70d25) (w 0xcd22d0c5a10016 0x127c2e9814b149e 0xa6c14b82950ee2 0x124420875e8eff)) (q (w 0x1dc42e98335065e 0x6f43378297052a 0x1b52024c77f0352 0xa543b885d316d6) (w 0x12402c832f852e 0x51c3a940498ea2 0x166441e8107121e 0xa543b8851b0bd6)))) (q (q (q (w 0x19ec523477f8532 0x12040d1828c8f07 0x2d94117877f031e 0x186c3af8757107a) (w 0x127c2d4863b0b32 0xa5c556851b0e7e 0x16402484910536 0xa362d087528347)) (q (w 0x77c3b087830345 0x1d5a0d1c049038a 0x1d7c117825d142a 0xa6c24f814b0daa) (w 0x257c3ab477f852e 0x68e0d1877e8f07 0x11452384cb1195 0xefc1e2828c8997))) (q (q (w 0x1cc4316863b0a0e 0x1d5c3b0822f09da 0x1a4a146c0490ebe 0xa340d1477f80ea) (w 0x17ac3bf88f68347 0xa6c0e884db0c66 0x91c2f2428d8532 0x1a4c1168a9f04aa)) (q (w 0x17b42d9855f0b32 0x1b54123c07b11ee 0x1d7a12ac1a30e76 0x156406f87df0a12) (w 0x174433781c70362 0xac0218b69119e 0x1d1c230829d0de6 0x1a4c11685a1077e))))) (q (q (q (q (w 0x68c39d82550ea6 0x9c35a40438092 0x1f5c07580870112 0xe4c1cb833f06a2) (w 0x10c0ca8b7b0676 0x16841df82c70eae 0x1d4c34980d100e2 0x1240d1873b04aa)) (q (w 0x34c34940278daa 0x57c24681fe8087 0xdb422486ad0d7e 0x2b844eb873a8093) (w 0x124512875481d7 0x16a4430862d0e62 0x1d7c3b0822f01d6 0x9c3ad8299052e))) (q (q (w 0x18ec2d286928093 0x1243ab41958c5a 0x1d8459a875e8093 0x19bc0de890b0e76) (w 0x17b401580310b66 0x1d4c03d88f716da 0xa543ab80430092 0x10e013875b0532)) (q (w 0x1262d082470ea5 0x68e22482f90d3d 0xbf40e3c9eb0879 0x843a98755058e) (w 0x1240d181d1051a 0x9c3ad82990536 0x860218751031a 0x1d6c0108a650e75)))) (q (q (q (w 0x234c0754043804e 0x1d842b1822f0e62 0x1d6c0b184c50ebe 0x6f433780d5004e) (w 0x8439d40438086 0xa5c52f40218086 0x3343ab40438532 0x1d4c1558b6d0d6a)) (q (w 0xe2c21e886b057a 0x248c1f8802b071a 0xa6414a82fd0d2e 0xf72024c0270eb6) (w 0x1c1a066c449081e 0x71a06ac297052a 0x71e17e85a1058e 0x1ec16580c90185))) (q (q (w 0x12404381c70ea6 0xa6414a80d50ea2 0x8438580270eb6 0x1d841fd8756804f) (w 0xa5c14a807b0e26 0x12601387550532 0x1d5c54d83fb0165 0xefc14c82970ec2)) (q (w 0x1d5402487530b42 0x3543a84027804e 0x8438580270093 0x13b40ca40218daa) (w 0xf4c34940278e62 0x19ba061c7570ebe 0x133407481c1068a 0x1294250875103fa))))))) (q (q (q (q (q (q (w 0x15ac49182e10b9a 0xfd4155841105ca 0xa5c14a8a59013a 0x39434940c986da) (w 0x32439d826d1292 0xa6414b895f0eaa 0x30c3b080ab0d6a 0xdb41e840c38eae)) (q (w 0x112c4af87550193 0x1d5c14c82970186 0xbcc1d240d58ec2 0x9c06a8753078a) (w 0x1d7c3ab8761045e 0x860108299052a 0x9e14c8295028d 0x11242d086430ca9))) (q (q (w 0x3963b583a481ab 0x1d7c349823d0185 0x19bc0e080528187 0x170c0048317063a) (w 0xef43a883010b36 0x1fc0be844b077e 0x1c9426780b90aca 0x1ae436a87570042)) (q (w 0x30c1b683ef010e 0xe54209809e8013 0x24bc03f81c30b9e 0x241b680210e4a) (w 0x1d4c17980268013 0x263af87570012 0x1d82013c1bb0349 0x1d5414c82970f06)))) (q (q (q (w 0x28cc33940098012 0xa6414d8ad880a7 0x3943a940c38012 0x283a072c299052a) (w 0x1fc3a940e984d6 0x1c9414c82950756 0x20b20a3c06d0042 0x30c38881c51256)) (q (w 0xa6c14a8759028e 0x3920cac0210e4a 0x17cc015887d0606 0x11640218abd00da) (w 0x1b5406c8299052e 0x19ba021c1950eae 0xac017812106a2 0xaf421e41c18daa))) (q (q (w 0x21c1f8843b0822 0x7044cd80bf0d6a 0x1b5406c86ed0a66 0x1d5417e81950eae) (w 0xfba021c73b0086 0x122051c2fb0146 0xa2021c6d50086 0x1c941978751038e)) (q (w 0x10e02181950042 0x26ca0e0c3730011 0x1b5414b82950076 0x1a4a0ffc0430eaa) (w 0x1d5436a875707b6 0x7fc3a881c10ea6 0x1c92021c1470086 0x113c0ca80210e3a))))) (q (q (q (q (w 0x1b5402480430012 0x22bc036821a8087 0x127c0e2814b111a 0x36414d82970186) (w 0x1d5c01087250daa 0x126021870b032a 0x1fc28482250e31 0x168448783bf0902)) (q (w 0x262433740c3824a 0x1c64474806d037a 0x8439286d501b2 0x1d820a3c1950eae) (w 0x3640a3822501d6 0x10c38587570daa 0x1d7a024c0490eb6 0x39402487510186))) (q (q (w 0x16cc2af85eb0c76 0x136c31a86330c5a 0x2414c829b038a 0x654021870b0eae) (w 0x302004c0210e4a 0x16cc2af82930b6e 0x17b431f80e48093 0x29f403682250092)) (q (w 0x1b5406c8009111a 0x8439281250eae 0x260ca80430e16 0x8601b8095017d) (w 0x9a021c009133d 0x14fc20440278236 0x13c25f894881cb 0x4141128143028a)))) (q (q (q (w 0x9fc140811d0d02 0x1a8c13280ad015e 0x141c27880de809f 0x6b429640ad8a12) (w 0x20441f740af8356 0x27c1f840eb86ce 0x4761f283948237 0x27ec51a81fd0209)) (q (w 0xbf42b5414582c6 0xedc1c982ee828f 0x70656a80bc832b 0x2cba0ffc927074d) (w 0x1b3c10b865f002e 0x242af85990b4e 0xfe41fb85f08437 0x172408542478012))) (q (q (w 0x1e8a12ac2b1058e 0x1ce2135c55d11b2 0x2cc1fd85f70dee 0x1e5437b872a8167) (w 0x12fa059c26b0166 0xbac05980c508c6 0x179c24084b90c32 0x4a4003835306da)) (q (w 0xefc34f849b077a 0x112442a82cd122a 0x1b24397861c800f 0x25dc01d819901da) (w 0x243fa85310a36 0x98400e87788167 0x1b418140c58012 0x86a146c10b04d7)))))) (q (q (q (q (q (w 0x10e428d89830326 0x2442e3421b80f6 0x1ff41d583c3002e 0x241ad85ef0872) (w 0x11ac1688502852b 0x2bb437e42978906 0x127214cc0ed01e6 0x14cc1a180210ef2)) (q (w 0x243b888090aa6 0xac04381448537 0x2f214ec6cf0b4e 0x276215ec213110e) (w 0x4cc43c42cd9226 0x16cc29a8291051e 0xb9630b848685c3 0xbbe4ba832d1011))) (q (q (w 0x14c447889ef10d9 0x1b3a17dc0090fea 0x25da180c6150f9e 0x10402c431780da) (w 0x7bc123431d8012 0x17ec2838415162a 0x15642aa82cf0fbe 0x169c21687d712f6)) (q (w 0x24329424780f6 0xe360048522865f 0x14a2000c0090001 0x2429543958012) (w 0xede0048830872f 0xa92159c0090565 0x242df42a58012 0xf46004877c8787)))) (q (q (q (w 0x14721edc0090b81 0x2429043dd8012 0xfde0048a0687cb 0x231a208c00909f1) (w 0x2444c44138012 0x10f60048820885b 0x18a222cc009106d 0x240df44638012)) (q (w 0xa2e004828a837f 0x94a235c009152d 0x2447042538012 0x123600487788907) (w 0x25ba144c0090511 0x2431c449b8012 0x12960048aca8943 0x187204cc0090131))) (q (q (w 0x241e644b98012 0xe1e0048386879b 0x73a262c00916ad 0x2409a41cf8012) (w 0x13e60048728826b 0xf21e0c0090781 0x24521403d8012 0x10600480408a3b)) (q (w 0x226a097c009025d 0x2405445218012 0xafe00482be8153 0xd220e6c0090399) (w 0x2457443498012 0x1276004849c8a47 0x10321f9c00907e5 0x243d4440d8012))))) (q (q (q (q (w 0xd9600483648a53 0x852004c0090d85 0x13c35d452b9086 0x18441ac85e0809f) (w 0xa44124819686b3 0x16cc2c180bf0493 0xa463b8851b0a66 0x14fe33b860b0db9)) (q (w 0x169a2b1c1a90fa5 0x1f0a2b2c07b10fe 0x1f1439a874b166a 0x1aac5ac86ea8ad7) (w 0x74c10b459b8dba 0x16fe4dd83de8b6f 0x7e42e0c17501bd 0x236427d89830686))) (q (q (w 0x7e606c8b910c22 0x1ce411787870e0a 0x17461b683ee8b8f 0x23ac0e983dd07a1) (w 0x34435445e78426 0x125c0b9843c81a3 0x251a24bc2ed14c6 0x21c13042038406)) (q (w 0x1d3c04d8317027e 0x1b1c1328948862f 0x1b4024851a8bdb 0x112c0f08125111a) (w 0x89437580ff0bda 0x5fa07fc74f0ce6 0x9741898053030a 0x78418b805902c6)))) (q (q (q (w 0x1a0437580ff0e9e 0x34437540538486 0x2d3c215405380a6 0x1e1c1a2804708f2) (w 0x1dc4269804c81a3 0x8cc03a8b0f0bc2 0xb3c1878926809b 0x141c269821280eb)) (q (w 0x5b450040ff845e 0x1492119c133030b 0x1f4c4c182790476 0xc4e55685a9114e) (w 0xaba18bc03f13ed 0x82c3fe42af80fe 0xfe41c3420b8b3e 0x20c20a83df05b2))) (q (q (w 0x165c2a58857010a 0x1c5c10982bd002e 0x2216cc07101a6 0x2f420a83df012a) (w 0x34c2a5853310ae 0x134c3ee400980e2 0xa940ec809507f2 0x15042a1858907ba)) (q (w 0xb7402e838900d6 0x7bc06980850106 0xb5c2f384a080bb 0x10541ef809507f2) (w 0x15342aa8605017a 0x14240f7805d0a8e 0x2432085970b4a 0xf4c069807105b2))))))))) (q (q (q (q (q (q (q (q (w 0x1761ee85248013 0x1d72035c06d0771 0x2a43e94083839a 0x12bc3ae408584f6) (w 0xadc5cb87708153 0x7360fd871881a7 0x7be48c884b0c29 0x84143848d0939)) (q (w 0x1c143db853310ae 0x37c28241fb87f6 0xcc41848b3684f7 0xb663b885d30682) (w 0xf4216ec09107b9 0x7b414743098b6a 0x162198c1d5046a 0x6a448f838791d2))) (q (q (w 0x1f61f2807c8713 0xf421e9c3fb0cad 0x84246829b0796 0x161214dc7710a66) (w 0x20f41338269025a 0x146a1fcc6151082 0xf942e244d38972 0x5ce0b984b48a83)) (q (w 0x6940d381430acd 0x150e1df85a08287 0x26aa2a5c26d0c95 0x14b41ed454d89da) (w 0x16960de80588acf 0x10422e2c3f50c95 0xa9c0fa83430702 0x2d4432d8ac5027a)))) (q (q (q (w 0x224445c826d07f6 0xe0655685a90e7e 0xd361dd834d0779 0xc62208c02911e9) (w 0xbd218cc7fd133a 0x1ff217ac38d0b96 0x7c24f438d8122 0x104c48f45cb803a)) (q (w 0x17b60db80588bcf 0x1620aec15d00b1 0xbbc21c41818302 0x1844287894885df) (w 0x162287c23d0aa6 0x2c402c429d853a 0x5160a280588163 0x39607282810811))) (q (q (w 0xe9a140cae10da5 0x1f7c297887d01fe 0x1bb42948a8481ff 0x5c18781fe8a53) (w 0x10e42a985eb059e 0x1e243b889750ffa 0x17bc37c878b018e 0x1da437a8074818f)) (q (w 0x5c17785531012 0x17ac1d387fd0872 0x1d9c1d480178ee2 0x1d63b88b5b0bd6) (w 0x1d43b682ef0f39 0x13942da849c80eb 0x20242f58425059e 0x1b6a0ffc7710aa6))))) (q (q (q (q (w 0x1b6437186d70cba 0x10961fa85528753 0xdc05f801f01a5 0xb7c1a18b7f06aa) (w 0x20242af887d10b6 0x146c38887f50aa6 0xe542b942df856e 0x13963f1878886ab)) (q (w 0x27022a8c2850aa1 0x9a447245b5810e 0x2b041ca83dd01ee 0x23c04986050b66) (w 0x19ac1a285c307be 0xf7e39386ef0e5e 0x120428488011219 0x2c5438285288bdf))) (q (q (w 0x36c16f45f1878a 0x1b4c39e87450de2 0x1e41cb42df8216 0x7fc14a88b90782) (w 0x6de0db8a2a83ff 0x16a44d0855113ad 0x17ce39f8865155a 0x3b607780ed0335)) (q (w 0xa0230cc55f0181 0x1e845bc4281966a 0x1cb43918aeb03fe 0x18bc5458771060a) (w 0x139230ec35b0e7e 0x187403d85a7052a 0x14cc31781391516 0x42c1ad87710e7e)))) (q (q (q (w 0x18760a18718852b 0x1cda314c22f048d 0xf7e391888f07be 0x14441e280170b91) (w 0x14cc1ef807b0d9e 0x227200bc10b0ee2 0x15f434145c984da 0x1b3a2bec74d0dd2)) (q (w 0x5c45387370a22 0x146c2d987710a66 0x172436940178216 0x1ec1714017802e) (w 0x1efc1b2877285c7 0x1d603a83c50e06 0xb822e4c35309d1 0x18d628d86338356))) (q (q (w 0x231231cc9a102a6 0x2b7c3d94641914e 0x4940e6861c8c87 0x2cdc19583e0839b) (w 0xac4fb85108657 0x1b401581cc8c3b 0x1dc429987fd017e 0x2c1c1fd8826839b)) (q (w 0x73427280970e9a 0x26845a389d68ca7 0x16cc32987410f2e 0xa1c14d46538a36) (w 0x262c3a2874d0e46 0xfe232ac77110ae 0x9e413d465d83a2 0x229c4c1828704f7)))))) (q (q (q (q (q (w 0x2ccc3a6861509da 0x25c5758b070de2 0x16cc3b8885709ca 0x19be556863b0a36) (w 0x17dc1fd81fb0e71 0x14cc05f87fd0656 0x2cd43d241fb8ee2 0x17de3d1832b8e5a)) (q (w 0x118433781fb0e86 0x146c2d9873f114a 0xefc199466f8ca6 0x2b457283450667) (w 0x18540ba870107f2 0x13e4117828703a2 0x1e243a087950e56 0x194c33786f90f16))) (q (q (w 0x215c2e9853308c2 0x146c2cc85b30ee2 0x2a6c0c68aad0c76 0x1c841e583da87f3) (w 0x2bdc1fd865b054e 0x262c14384b9035a 0x10a427287450e9a 0x1dc442b853304c2)) (q (w 0xfe402c803b01da 0xa9e54d851b0b06 0x13bc133864f0229 0xf6c462856f090e) (w 0xe5c1ee83e50c2e 0xe544454487835a 0x23c4125c19b0496 0x23c0d681ab090e)))) (q (q (q (w 0xb6413082490126 0x2d043a08795050e 0x3b4153878b0f12 0x160c1fc80590076) (w 0x146c31788570b66 0xa9e230873f0ee2 0x1f221fcc44906b9 0x19543a1460d8c1a)) (q (w 0x195615383f88ca7 0x152421089950c0d 0x2c543a2874d0e96 0x244583898b07f6) (w 0x194a337c4e5012e 0x1ff40e681fb0bee 0xa9c32a81e30cde 0x215c39f861b114a))) (q (q (w 0x17de28d85b30ee2 0x1b432d800701b5 0x25fc57b84e50cde 0x16401d826112ee) (w 0x1dc429988570bee 0xe22003cb23054e 0x89439582a78516 0x18544e28287114e)) (q (w 0x9b442b85b309f6 0x1e5c3b8851b1342 0x1e245a087410f2a 0x1e00386f90f16) (w 0x141413c83d501bd 0x2c0c4a489830afe 0x2ab431d86f10d22 0xe26453874d09da))))) (q (q (q (q (w 0x24621eac07f06f9 0x17de39b87c904da 0x275a1bec06d06f9 0x1c5429b4653954e) (w 0x17a42ab886500b6 0x19be13681ee8cab 0x25c136837d0ca9 0x26004869086fb)) (q (w 0x3f40cf83f902d1 0x1c320b4c1bd024a 0x1e5434c8a39047a 0x19ce015826a8cab) (w 0xbac0ff88490671 0x4e41ad8a911516 0xd401783030216 0x2294317806d0056))) (q (q (w 0x118439f895916f2 0xbc402c41ff812e 0xc0e0038b17039a 0x1d3432d80c301b5) (w 0x73404b8b0709ca 0x6fa061caad0c76 0xb5418883cb02f6 0x2d4432d83d3158a)) (q (w 0x1d343a7874309da 0x2244061805903fe 0x124418180070e7e 0x139406d865a8187) (w 0x73445e8097160e 0x150c085417b824a 0x1d0c2f883fb0aa6 0x7fc3a2874d0e9e)))) (q (q (q (w 0x1dc442b817b00b2 0x30c2278303000e 0x1c9c59a87748187 0x1d3a0bdc73d0ee6) (w 0x7fe3a68b330afe 0x7fc4ac867316f1 0x5ec14a85a1077e 0x1184061851b0b66)) (q (w 0x9a45b340c3800e 0xf741ca88e51582 0x24241be8058852b 0xd440b389c08607) (w 0x1f120b3c059067e 0x120c2c6437d8606 0x1dd22a1c1ed03ae 0x1f4434a46738606))) (q (q (w 0x1dd413686730e4e 0x19ce003873d162e 0x1d0a340c4490e39 0x19b40978605162a) (w 0xefc47a8059011a 0x1d3c37887450b42 0x4be06186730d02 0x1a4e3a180db1629)) (q (w 0x1d3c0978aad0bf6 0x10a62ad8428825f 0x2e222adc3030d09 0x1c1450683fd0a86) (w 0xce41758303012e 0xac412855b06a2 0xdf423082090852 0x1a0409788f500b2))))))) (q (q (q (q (q (q (w 0x22097c0c30ce6 0x1bc43a283bf0156 0x1d3c3918b330e86 0x259c50540098e9a) (w 0x16c3d240ab8b42 0x7cc4b6806d0fae 0x2ac19f838b06d2 0x25c2d081a3077e)) (q (w 0x19cc06185a10012 0x4dc2934009825e 0x9e414985e50a9e 0x13dc2d985990fbe) (w 0x18142ff86230122 0x1a4c1fd824713be 0x1d14085874301b6 0x1c8c599874d0de2))) (q (q (w 0x2ae09780c30e9e 0x11743d286290e71 0x1e8a0d1c7c90f6e 0x22ac39642479156) (w 0x8bc03d805a8607 0x25c0d182470606 0x24055812f0216 0x19543c440098186)) (q (w 0x16e3cb874104da 0x1d9402d868111e9 0x2ac31c80588157 0x9b402d86810f22) (w 0x1d943c582090f2e 0x1e0048741000e 0x27a41df81070bdd 0x252202dc5a1117a)))) (q (q (q (w 0x1cac117879704da 0x243a08795000e 0x6f423340079536 0x9840e680588013) (w 0x30e24685248157 0x4be1df85a101b5 0x3820d1c1a90341 0x2ac01880d7130a)) (q (w 0x174c39e87430cda 0x4940f340e18ee2 0x13243288838848f 0x1240158225034a) (w 0x494123806d0872 0x121c12540498a36 0x160c0768093011e 0x9840d581ad0a36))) (q (q (w 0x19e4125c28705b2 0x6bc33b86710d06 0x12402c80330522 0x1cfc2fd862f01c2) (w 0x1c2488461155a 0xd0420384168067 0xc0e1e6851c8093 0xd0602482350a5a)) (q (w 0x8d408a891f10dd 0xfcc28e42358472 0x275c2d888570092 0xf941ca856f046a) (w 0x8fa021c26d0086 0x8e60e582358682 0xa4c14785c10a09 0x1d3c11284ed114e))))) (q (q (q (q (w 0x1bc423081bd11d2 0x2d7c205864a86fb 0x195a1e6c74f0d66 0x229c48f84b50516) (w 0xb640d681ab0e9e 0xdf402c8af90972 0x1cf43a68743050e 0x16cc24887450de2)) (q (w 0x2ab431d85fb0a36 0x23a416187c886fb 0x2a0c0fa42c3837a 0x10c11f84f30396) (w 0x1f240d681ab13ae 0x1644bb803b0522 0x21c049808f0586 0x1c0c3b987a30156))) (q (q (w 0x16cc10484610f66 0x18bc55686490a36 0x49418b42c38e7e 0xfce0c888de87cb) (w 0x17ec3ba87b70495 0x101c25a424b955a 0x13b4453864b0a2a 0x6b40d5824b04da)) (q (w 0x160c2d980ed0492 0x92e55686490a36 0x1dd414486411341 0x10a601d87690dea) (w 0x119e4538b610c95 0x6ac3d2826d09da 0x3b4124824b035a 0x146c2c185b30852)))) (q (q (q (w 0x2682125caad0c92 0x2fc3ba826d07e6 0xf9402c824b0156 0x157c317837d0586) (w 0x1184019851b0e7e 0xca2019c491000e 0x16a423342c38886 0xdf62ab85551122)) (q (w 0x35c1e781b30a45 0x1d140ff884109f6 0x2ccc391874d0de2 0x1fac28240d78e9e) (w 0x9d429180df082e 0x1cf21f2c7ef079e 0xcc336874301ae 0x14e40b8802281af))) (q (q (w 0x1234126804b0092 0x24c2ce853d10ae 0x10dc2d485af0b62 0x32c13689dd0afa) (w 0x14443e481d1068a 0x8e38187370d06 0x12e4d088410e71 0x12c3b940238046)) (q (w 0x123415f40238046 0x168c29285330197 0x6cc0d88551044e 0x5641ca857882e3) (w 0x23c0b8884d02b3 0x7440d8857d0126 0x1cdc34185110f92 0xcca0b8c7b30e06)))))) (q (q (q (q (q (w 0x1dc4404855f0ba6 0x235c08942bf8a36 0x2152089c5731116 0xe5404985c3077e) (w 0x42c03680770226 0x6c40d986250956 0x1edc34281d1045e 0xcce23087390e0a)) (q (w 0x5e1a282bf002d 0xf7c44782370e19 0xdf44c4806d10aa 0x1e4c33581b10366) (w 0x9b401984910dde 0x44a0d9c4ed01ae 0xb6c077816d0516 0x1c3442f8453026e))) (q (q (w 0x744117864f109a 0xccc13684ed0366 0x35c011817108c2 0x21da0d9c4910066) (w 0x11e4117866f0176 0x8c0b881b30a16 0x8e248803301ae 0x1da439385f30ee9)) (q (w 0x35c01984910046 0xb6c448840c8047 0x193c0b8c5ab06fe 0x2cd4138870d10be) (w 0xc413684ed03a2 0x19dc3d2872d0aba 0xc63cc87a30ece 0x1ecc38180410d05)))) (q (q (q (w 0x1cfc317824a8367 0x104338424b84c2 0x6cc12587690dea 0x118406b80310046) (w 0xcc248800707b2 0xc6420874c8047 0x18ec1e7827504f5 0x1bc455681ff1292)) (q (w 0x1d343a784ed1666 0x1c8c3a1803101af 0x17ca018c03308c2 0x1cdc3e487b30922) (w 0x160c062814c8367 0x146c4a4880b041a 0x74413681b312ee 0x1c0c3b987370f92))) (q (q (w 0x177c161414d8f66 0xa2c15283c50c12 0x124143840307ce 0x22443ef885713f2) (w 0x16ac2d685b10c5a 0x6ce276872f0b52 0x16140bc89f50a29 0x229c4ee89d70266)) (q (w 0x1ce413684ed0366 0xf64230872f0dde 0x28c21d41b38922 0x1f6c0ce89028147) (w 0xb3415580a3010e 0x41c036810b0d96 0x20f454485e501d2 0xa4c2d488730b3a))))) (q (q (q (q (w 0x2b2051c22f03a2 0x215c31d828715fa 0x4b4486859710e6 0x118413482670b0a) (w 0x1edc382822f008e 0x5b41ca811281d3 0x167441e824d025a 0x3a430a85a910e6)) (q (w 0x12442308093011e 0x1edc382822f03a2 0x240c01b815881d3 0x164c2998865017e) (w 0x1614096890d0b2e 0xaf4134826700ee 0x1edc05180e903de 0x6f402384910e0a))) (q (q (w 0x28e11781d100b2 0xf3c229839704a5 0x217c049808f01de 0x19bc426870d0c9e) (w 0x8bc051826d09da 0x124412581b303a2 0x8c0238031029a 0x8e23080070066)) (q (w 0x16441e78407124d 0x18b4386885f0126 0x16a40e8826d0cde 0x1c9c57783230eea) (w 0x8c3b486f502f6 0x8e0198031029a 0x193c42f808902e1 0x13b43378b350e1a)))) (q (q (q (w 0x1e94396855d04da 0xc401187990f46 0x8e00383d90066 0x12e41128237054d) (w 0x146c0fc85530686 0x66a018c4611722 0xc2019c115003a 0x1d141fc805915f2)) (q (w 0x28e3a7874d0de2 0x36c0518b3303f1 0x1c23080cd0216 0x1d0c3a686f10046) (w 0x20409486128147 0x3a6224840f0b72 0x3a607480870155 0x3b40fc82891685))) (q (q (w 0x6ac31d85830c86 0xa44556851b035a 0x44e1e2803b04c2 0x3a601180e9000d) (w 0x17ec21680490781 0x4a61778aad0ffa 0x5363d987030f92 0xb8c0a683c505dd)) (q (w 0x1c066810b01d2 0x2312074c0a30046 0xa444a48289046e 0x25220a6c03b04c2) (w 0xfe402c41598aba 0x8c3d2826d029a 0x1e8c3cc86fb0146 0xb3c09840a381d2)))))))) (q (q (q (q (q (q (w 0x231448f85dd0516 0x271411b85eb0806 0x2e4427d86ed1342 0x1ffa074c3c504da) (w 0xd4c16b830f0612 0x1ab4284884f0a92 0x13d444187df10ae 0x16a42d685b109d6)) (q (w 0x9b423089d710ea 0x1dd40858b3d078a 0x1cf43b48007019a 0x8c05187670ee6) (w 0x182c04386c48047 0x28e02c82fd0d06 0x1a9c01582b10b29 0xd440908337040a))) (q (q (w 0x42c17e84cb0146 0x1d343e4826d038e 0x1fb424083a28147 0x3362768a87067e) (w 0x21c005853b02cd 0xaac21d8813150e 0x109408d400b85fa 0x42c1e280cd0016)) (q (w 0x2e17e834f038e 0x1d0c13685c50235 0x21c1a8853e819b 0x164066843b150e) (w 0x1e943a1826d0996 0xbf4051834f0016 0x16d2005c023000e 0x336357802b067e)))) (q (q (q (w 0x28e01180a3000d 0x3fc32685591331 0x1c8c0e3810b00f6 0x25ea08dc2fd025e) (w 0x10ec0e8822f010e 0x4c61368b5f0e72 0xf144aa86230e71 0xbf450b41318262)) (q (w 0x2a1c06683f082cf 0x42c09883c507ea 0x2c08d8167038e 0x8c00382fd069e) (w 0x1ec43b40a38146 0x15740e3810b0f4a 0x8c05187430e5a 0x3fa005c00b000e))) (q (q (w 0x161c58040a380f6 0x1c011800b0892 0x8e117847a8017 0x1d0a005ca9b0015) (w 0x2dda066c74d079a 0x233432587750076 0x6a411288e900b2 0x1f4c4a485330a6a)) (q (w 0x2c5af87710a36 0x192c39c40ff87ea 0x292404489190bee 0x2d7c28d89490a6a) (w 0x22607f83f5019a 0x3363a685490e85 0x1dcc3e1803b11e1 0x1e7c55288f081ff))))) (q (q (q (q (w 0x160c06680ff0a92 0x164556851b0bf6 0x184c0858851020e 0x3fe22789d10916) (w 0x4a208dc0db03fd 0x1cdc3d187c900f6 0xcaa098c7b30e06 0x17ec0bd81310a92)) (q (w 0x46c098caad0b52 0x113c4e880ff0216 0x1c04482ab0016 0x152c3d2408987ea) (w 0x2241c782a901b2 0x16cc1c4408987ea 0x11843a6874f0a36 0x3fe1d881e681b3))) (q (q (w 0x157c060806d048d 0xfb417583350baa 0x21c158861d01fe 0x59e1ea847f024a) (w 0xec4bb804300f9 0x24c047816700b2 0x1e8c3e480ab04da 0x11843d987030ee6)) (q (w 0x10e1ce8209089e 0x48c04380ff07dd 0x3fe22781cd08fe 0x3b409683550229) (w 0x23c4049808f106a 0x118412580ab0076 0x59e28d85830412 0x237c0b8c2891189)))) (q (q (q (w 0x54c13689a1114e 0x1da437a876f0eea 0x59e55685a902ce 0x10c0b380ff00b1) (w 0x10e00580070112 0x2ec1db83c10a39 0x2ac09480490126 0x1c0c3b987a30f92)) (q (w 0x14cc55685fb0f66 0x194423f40898ee2 0x59c0098059044a 0x42c4cb84810112) (w 0x113c556863b0086 0x5a009c00b01b2 0x89c0a88585008e 0x275c41d880b0266))) (q (q (w 0x1f240e884f904da 0x1c0c3a687370f46 0x16a42b5817b0f66 0x5e009800b155a) (w 0x1d0c39180d71081 0x11e1a282be8087 0x1ce438287b70cb9 0x36611d858481af)) (q (w 0x229c137872f0dde 0x35c2768b3513ae 0x1144151832881ff 0x424385df08ae) (w 0x3b416c8093011e 0x3fc01d88f104c2 0x17ec2d48287008e 0x18c42978aad0c92)))))) (q (q (q (q (q (w 0xe7428d85830e22 0x5c021832b0096 0xf64230817b0ad6 0x4c55685a9000e) (w 0xd1407f40438016 0x19242d481131722 0x12c388852f155a 0x15ac00b811b0656)) (q (w 0x16a4021810b02f6 0x2c2308013155a 0x100c0bc81be8027 0x157403d8700802f) (w 0x4e54d80128087 0xa1c1ed83cb0a39 0x113c38e40ff8092 0x932094c00b0237))) (q (q (w 0x8ac0e7826902a2 0x169c36785e50126 0x14bc29a800d0216 0x1c4428d81d10a66) (w 0x1f0c09487370ee2 0x113c3d987030e9a 0x15cc08a41298016 0xa443e9848308d6)) (q (w 0x59c2a282fa82cf 0x59e0a9823b046e 0x1c120cec2d70565 0x59e0b380f11016) (w 0x6ce005811b0025 0x23640ba84f1088d 0x202442086150c22 0x1d0c09787231666)))) (q (q (q (w 0x16a097c4610de2 0x16e2d08793045e 0x6f61f382d70a05 0xf14051873909da) (w 0x1c442308b910a92 0x42c556863b0bf6 0x1cb2051c44f00b6 0x16c08580a30086)) (q (w 0x146c2d981b3025e 0x4c005844f0252 0xd141f540139536 0x10e3b986830a22) (w 0x23ec01d8635101d 0x9b4021816900b2 0x1ecc085836d0f92 0x1dcc10487a30e9a))) (q (q (w 0x10c044874c8087 0x1c00580130552 0xdb403f896c8087 0x11cc54e829080b7) (w 0x296c19b802b095e 0xbac30d83510672 0x10424f873f0d06 0x10fc47a805911f6)) (q (w 0x1f0c3a687030f66 0xaa4021871d0016 0x1f2413689ca8087 0x1e8c3a68aad0b52) (w 0x2e2021c0430e6e 0xc402c408986da 0x2ac17781690176 0x42c06d874f01c2))))) (w 0x10c00380130112 0x1d0c39e86f10e8a 0x63 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220454363217930),(1,1277980),(2,15975272211790069760031),(3,127008224264223),(4,13892968593),(5,129208119935007),(6,127008761372879),(8,129205167054999),(9,127006076198943),(11,309517956961076211292463235121),(16,10551947481160811274251),(17,4464377808454443851798),(18,1058448728380383377),(19,127005338443918),(20,117661637238967),(24,69823066979073343071977503),(25,6126015639875505131857889691025419),(30,23575750736072334194630666),(32,3689560502618242146321),(33,127006076239903),(35,7932536844291819167761),(36,12987070831176561827872),(37,819721656594726944),(38,4464630028179209642009),(39,842273747042017394),(40,14497276047),(41,102816619135090),(42,986406528108871734),(43,932347938948333688),(44,1425454),(45,8523382168583600005234),(46,30225064149929771279728650),(53,972895731106496535),(57,927789357228875799),(58,4665464274594034706920154733994006),(62,25993897523210070901538826),(64,14228750536),(65,20605366676720917908702815054700265506),(66,37782621648639761320222746),(68,1040451924875731058),(70,14430101649),(76,17780392065163277217872536828129804305),(77,102816619053134),(83,10551893412126692425745),(84,1067416340786896938),(86,62476170258210127769589112657001414690),(87,15089887040847741313058),(88,1441245343005392928),(89,6714970653592272502815),(90,8523382168583801094294),(91,127001244287006),(94,1288047087694594070),(95,1288047087694594062),(96,1288047087694561294),(97,2028377149487147582856308617043978),(98,7890052946971171092316472484290583),(99,539806538902922684068173963286),(100,124259512541298),(101,963203790937091817228588015626),(102,12987345548005589073952),(103,102816082419832),(104,7895764966532841070609),(105,463918595677175822),(106,1058472920455176306),(107,53175407829021422398900191860348944400),(108,2454419167278820808946402225045520),(109,117660227149882),(110,65974388908055),(111,31738066224962816346259490),(113,436897547668365329),(114,68613440133636077340803186),(115,12987543773460409483296),(116,1393961290517281101645286683576474435204677663),(117,120410953392282),(118,166029410197518),(122,113652309244507546731610184),(123,14905419600110310195234),(124,1378133375638200343),(126,1040432681274695794),(127,1010265462141227400649450840096),(128,968376186748395635),(129,981902930159788147),(130,12081004712),(133,1753174),(136,981904030208155763),(137,2454424131129527553814089085222943),(138,1324114369164148775),(139,109413957820530),(141,1053969320290738291),(142,8154447287109207810198),(144,1058466322915647630),(152,510087517951217975343773384735),(154,3568508561317665567574710873074544053856681994),(156,1666451723256750181),(158,37783175028475312430604314),(159,842273745968218226),(160,53330005327897),(161,833264898855452814),(162,1058448727105191982),(163,8670956121173276180594),(164,10552519497143533887520),(166,2454419173928208009768587397169183),(171,10994520702001000833034),(172,100062001070112),(173,10994736881380184383498),(174,102815948431406),(175,129207784300717),(178,124256894992498),(179,27587192745363106411289588687167299570556182192146),(180,8523233532201562939506),(181,13960339607),(184,247605841431597456648491491355),(185,32947139636544433304174626),(187,100617059385513),(189,11806844050964147191840),(190,118211594543287),(191,851283145722814619),(192,102816619536430),(193,517972787932479526),(194,2312442300053332911963914759372818),(195,68173412163607),(196,36574286205931623916429337),(197,1058448728514576504),(202,121510464995478),(206,2515278788487634052560778707959836),(208,792729752825872427),(209,788221203784802347),(218,747805852612901954708832616486),(219,12550791341),(222,4192787843658517486748318233310220923838275638),(224,18136064199188913963876374),(225,986406526230118514),(227,1058472920723677391),(234,11289668611578937106450),(235,11289920813158069854226),(236,11289920815357093109778),(237,100617059180686),(238,100617462112370),(239,102816485367922),(240,102816619585650),(241,1630431714076123171),(242,100067639189619),(249,1491001),(250,14020966716625668972576),(251,68726725247035),(252,2454424131129564483342029243564063),(253,7018253519730310263172531013017626),(254,102816485294234),(255,837769593967280186),(256,986406529787338927),(257,517972787999858726),(261,18136064266755552825303066),(269,282276625233717865230715060255),(276,123617129618052973334986786),(280,11437526317883373985814),(281,282280554205729115229970063378),(282,32154429981206925804014529522585909396643256746016),(284,2157847268606505399315070307695934054433090165706789765152),(287,36269877760486248263516184),(288,8634004020802041372698),(290,792375319070627035314632597536),(292,792372901218956279758641651726),(297,15053106169082507141192),(298,8523328116583991533599),(304,355810211233259546),(309,1040449725315268631),(311,14020088509751536082989),(320,6490952957882115503517121709867038),(323,12987052816778052313120),(324,1751932692922097691),(325,14942425704640249831496),(326,1040445322906222615),(328,2176931999320511864846),(330,6490670684883363956996053819072522),(331,113652235457531251960594505),(332,1612415116274950179),(333,1349331213576606419231832020547063060069867543),(334,708172733762614003680923615263),(341,121510733349021),(342,48384350765078),(343,118211393020046),(348,1468229558850879559),(349,119861197004915),(352,8634058129426230091926),(354,963836847221055518),(364,436892599731879950),(366,14351976735605900140554),(367,529900603356559677067782209568),(368,8782565638935489725668479102959648),(370,1837526379173314600),(371,1058466323519627468),(372,23879015370781403396653070),(375,29319698144468330805977110),(376,65894058065251029718655002),(377,343),(378,32039854976035746497052682),(380,129207784562893),(381,17780452830676257372643791779796344850),(384,36573216047057574356574222),(385,8276094665860160089348510792810521),(386,3514715),(390,127008761061542),(393,117270416733627991049125920),(395,11745411217),(396,65289926773522866186215450),(397,129207784546474),(398,6419917316307506421777),(399,1035858154019414039),(400,109411771653782901061181479),(401,113257550340174),(402,36574286124867380446691360),(407,32342455257719094366240786),(408,792374110107909430037184716818),(410,1504245711217672206),(414,986402131404865678),(416,479138343840596640478122039811007288967193),(420,2535600812172690388554471153336337),(422,968387732626915470),(423,127007486197961),(428,63473070155292609173970966),(430,15503999151),(432,12470404365078758055954),(433,12470512451469814947858),(434,2312449737668424247267662166745110),(436,118211795902578),(437,120410819158130),(438,120410953375858),(439,8338910223695779127410),(440,8634062632476034154611),(441,981902930159517811),(442,106390084357094681826557981),(446,390664928867130294257962794742765569982496),(448,37782510941178462122278938),(449,4612231007314720849945),(451,1040432681274703918),(453,14228791503),(454,409845160357314579),(456,842273747646120104),(458,222653386473482),(459,224852409729034),(460,124257230536818),(461,14362787863),(466,1540279456911474758),(467,1540279456911474710),(468,69521278372140892583297054),(469,47834259308566),(470,3652689537967054798858),(471,8523238036351483216022),(473,842274297670369430),(474,127558852731055),(475,1012721393541430119660534218762),(480,15052993577442018517068),(481,1824012830304206920),(488,1747451636638908488),(489,4612231017211466883163),(493,1837523629186318408),(494,213857293451274),(496,1558296054712582170),(497,1558295504352788506),(498,93547158688892175056152168894401340796468004322033696),(500,25841274978329),(507,63140865398124028221031242144504447048),(510,409868250168680467),(512,4612167953620597448730),(514,66524480462880),(516,6936818041063652671602),(519,129207784661197),(520,1053959974441902255),(521,1824007879146070043),(522,1585320401323098144),(524,986407080079573106),(526,563013731606028348),(527,106393072887286448926679072),(528,12987052816778924777545),(529,8523373161384681005198),(531,12765628834750780792858),(532,6490881141036903083166385865711631),(533,12322888959833724805134),(534,1842004685469507611),(535,1012672735531866478068896120864),(537,1630361895557636173),(538,1017933926738837618),(540,17594266599438),(542,2140029502325308669962),(545,194620672491619),(546,37783396502000237560561704),(549,15705358563),(550,15436898419),(551,15705333875),(556,255045873156951779398740230154),(557,8080516178031825715357),(558,14362312793),(559,12987489691780497276944),(561,299613227610234533879222730786),(570,32947139636544433706827810),(572,79173159346191),(573,2176968032515577339926),(574,93698466067369987991289887),(577,14942074387581001416719),(580,1837534625711849512),(582,14351814606019314769930),(583,128108541313192),(585,321),(586,544983388365463574),(587,7342497225312352008643822783447050),(589,7707625169460216035147098670899272),(590,14315123814493904920648),(591,58830449360938),(592,4206118886174890352650),(593,11437526324480443850790),(594,1825612476385536330874805383479311),(596,8670956116774760177821),(602,32947139636544433371283490),(603,1639378441399271468),(604,1072086298937728802744458010638),(605,103371644007166285533864018),(606,130307833036972),(607,1179681),(608,927841582420713487),(609,94904624852840169098043423),(610,145657469609199642671983077534381105168402),(613,15503843503),(615,120410952818802),(617,30224916589484681816432654),(622,134705409843314),(623,12214206496),(624,1032479775902164654429017956383),(625,134155586650226),(626,981886979790856219),(627,1099002567986659442),(628,124258908258418),(637,53330340937759),(638,134704470073458),(639,130872971697813208642543630),(647,4612231007314519523353),(648,927820696128839695),(652,7870515857365382719099762496520224),(653,432),(655,6442950715),(656,17531416866987304116437002),(657,309515236545922659105659748386),(658,14315123789751604543522),(660,2332724721747608004249684594130975),(661,6288304630892586417713187142393894),(662,15089887040847405711394),(663,3449143),(664,3481903),(665,3514655),(666,3547451),(667,11585118278274758623263),(672,179772432990218),(676,12987052816778924843040),(678,14020088512500852424763),(681,53332488683552),(682,3383583),(686,12214599737),(687,3547423),(688,20106885878558996460207921833785753627),(689,11878760480),(690,26297162157928485549760538),(691,247613398103517349159771635746),(692,3187043),(693,11806970151753713795104),(694,3186983),(696,37783211944482009621430304),(698,3186987),(699,52174349017582079009859655311515041832),(701,3350827),(703,563016481593032760),(704,463901001343385614),(705,3547439),(706,247603725700719154157431570448),(708,3186995),(711,3350835),(712,13651153631026661179442),(716,3547447),(717,85767275937822),(719,32989308665882),(720,127008090284239),(722,11879456814),(723,10551929453568162258970),(729,3547457),(731,11437499269896189689875),(732,1017933926604423282),(733,3285329),(734,3318099),(735,106393072833232258281963552),(739,4340886302836922328684611395772447),(740,124256760250451),(741,58830448975883),(742,124259042738290),(743,842273746773524594),(744,990912328974418034),(745,3514703),(747,6899906540717217235110),(748,14564262037),(752,30790016974870),(754,11437373169657520209951),(755,247615512838154373681889140763),(756,10551947470165694996502),(757,3514711),(758,11879686190),(760,7139707796735202150890486196600863),(761,309519770349819125342000234528),(762,11812593815),(763,11585374999400195514394),(764,100617260548239),(768,12765709902292852490266),(769,1441184320109928477),(771,481935743771099215),(774,36271980882986876612632590),(775,3481959),(776,66528238829624),(778,1441218405239021600),(780,1950076232918024206),(781,3416427),(783,3481963),(787,37480722140563735033741346),(789,100063947218976),(790,3383667),(792,3449203),(793,71946777714159531832676183560560132128),(795,2213861508018545573910),(798,282280554095039643588122443794),(799,118209782366383),(801,25233760344),(802,120410483581133),(803,8338914727845095194738),(805,563016481593065532),(809,96722108912602951256072224),(811,563016481593196636),(812,648584874647511056),(813,563003285842886688),(815,11437373169657520111647),(816,12987435648586110173216),(820,13872496542763081728041),(829,12081045679),(838,16443408573),(841,106393368170289171337265184),(843,1058466322848104590),(850,8338770595064497520754),(860,990912328974811250),(861,842273747041992818),(864,842273197286178931),(868,247724370401951767),(871,10551929453568162258958),(880,1015897),(883,8634062633025789968498),(886,28723388447),(900,837701420219359255),(903,123323642009937538569273382),(904,420),(909,8375664079363223412878),(911,118761685901495),(912,15089999657227509891106),(927,416),(942,517973337956999210),(952,428),(957,119852807954519),(962,113812741693455),(969,119309226369078),(1001,4026925088),(1002,255041945254986797511415685137),(1003,29319698112917294823981078),(1007,3449209),(1011,8634058124470709272606),(1014,127558852665527),(1018,424),(1021,32438948806682),(1022,17594266632214),(1028,53332220182560),(1029,68723436568618),(1033,1058466873409683663),(1045,55617339480852335115362330),(1047,14430126223),(1049,13651540937845836177511),(1052,127558852591791),(1053,481918149437308975),(1054,1396182408629731366),(1056,66524144861216),(1059,113808983597131),(1063,12987052816778589241376),(1065,63779392733266),(1067,3514721),(1071,4612208486565724749856),(1074,3416379),(1076,517972787932512298),(1078,26391433527334),(1080,837769590141607959),(1090,213862125977699),(1092,463901001410535438),(1093,549957784193497929607120731413282958934050),(1095,117659958714422),(1096,3416445),(1098,129207784399021),(1102,100059584921630),(1103,1058470170803519662),(1107,1441220608355901472),(1110,127006881996969),(1112,8486484121853924925523),(1117,1053905541636317214),(1119,1053968764360220768),(1120,1058470171944542378),(1122,14315123789751940145186),(1124,14631010397),(1128,120406858768467),(1130,1053962723422486682),(1132,66527433523256),(1134,102816753819802),(1135,32989308600346),(1137,287),(1139,1441184319908610073),(1142,13208332681418425950255),(1143,7852679198),(1145,13651540942794041221170),(1146,1053956124741918895),(1148,466999),(1149,1053944579064004651),(1151,100063678767134),(1152,11031603344631304355874),(1153,11585073224686030372890),(1155,63779392602162),(1158,11437499272096421175334),(1165,13893181582),(1167,14905419600110645796898),(1168,927808051544481870),(1169,1058466323049865370),(1171,247616118444883924500303011850),(1173,3449191),(1174,1035927976296177703),(1178,563003285641101341),(1179,118211594494102),(1180,120410617782426),(1182,96768768680078),(1188,4026990624),(1190,1058466322915647686),(1191,6715263390866586460175),(1194,309521584070576447957808676896),(1195,30789479956497),(1196,409860003831472150),(1197,12214304800),(1199,563003285842837578),(1201,10551893420373096783894),(1202,1441220603993653277),(1204,103371201177185291808202822),(1206,1040449725517127830),(1211,355810211233259542),(1215,86441553765684210439553055),(1216,103366957998188231465033759),(1217,3758489632),(1221,12986944727088460570656),(1225,127007553347729),(1226,20106885878558996460207921833785753618),(1232,68723436552224),(1233,13960339658),(1238,118211594543306),(1242,14020088512500852293691),(1245,927820696397815889),(1246,118211594076303),(1250,37783396411922744837668895),(1251,1053910490243981411),(1252,113811266068649),(1257,96218677125262),(1259,1441220604195176480),(1262,1441220604195110944),(1264,10469711900),(1265,31738066224962816346284066),(1270,1035941172315086919),(1272,101167352119471),(1276,14020088512500852293692),(1278,13208413748962376736809),(1279,12349530255),(1281,10469769277),(1282,113811735838895),(1286,481917599077490714),(1288,1630397080533745738),(1293,8670987648019868377263),(1296,118761685827751),(1300,11812593834),(1302,98967590600824),(1304,102816753819818),(1305,8375664084311025746090),(1309,1049465171444301974),(1311,7600761199081552543776),(1314,8634112154473641828406),(1317,96768768680081),(1320,12214280222),(1321,14629994526),(1322,32989040082969),(1325,13355929156955920621615),(1326,119853277749278),(1328,119854821285981),(1336,819723859510845494),(1338,101167352111254),(1341,120410617364555),(1342,1040432681274720431),(1344,981884780364947479),(1347,129207314809039),(1349,203417369329699),(1350,62266394973562410019053594),(1351,981897975645864011),(1353,117660226895895),(1354,1035926881885814886),(1357,33),(1363,119854888337465),(1364,100063879880727),(1365,1053908291220725859),(1366,413),(1371,1747464832456163372),(1372,113811266068646),(1373,1414190210337841178),(1376,1441218403963764753),(1377,1441182120080048145),(1380,32947139713105627372126242),(1385,10551749296938616569873),(1389,113257818472505),(1393,199018785882147),(1395,11806974655894640771104),(1397,8043618185727237677083),(1399,113261912113209),(1402,108203104088588605979025455),(1403,10552519497143533436942),(1404,927843781712404495),(1405,113256207949902),(1406,8322293849),(1407,927827291655610446),(1408,8670987648569691291822),(1411,981886981669904411),(1412,1053944575707963435),(1416,102260755873824),(1418,12987070831177367224352),(1419,981897980947316763),(1421,2312442299146564760276648040136722),(1422,104580717400684026562592794),(1423,17594266632206),(1424,109412029908202684592807978),(1425,270367),(1427,113812742217870),(1433,102266795671609),(1434,11806479223651947700256),(1435,53332488618016),(1436,1277985),(1439,2312442300355490579888528234397719),(1444,1040450275608232111),(1445,2312442301262406305528384630046738),(1448,563003285842821152),(1449,68722698215453),(1452,563003285104230429),(1454,981897974974750798),(1457,517946396431958042),(1461,12322780866295170981919),(1465,66194370657973198062354454),(1466,14630494238),(1468,409860003831472142),(1471,12618036865563303231567),(1472,1058455326389821582),(1473,466974),(1476,481918149437284378),(1477,1630361895557537869),(1479,8634112156672665083962),(1480,544988887064903712),(1481,1053962173465026702),(1484,14905446625006609326090)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2260098089000d 0x13ec5c8826d1375 0x28e07e8169044a 0x1da437a80e90ee9) (w 0x118405180590226 0xc4009800707b2 0x22602180890216 0x5340d48225070d)) (q (w 0x1e9413689a113ae 0x1e643b38aad0b52 0xc402180890df6 0x14ac41e40319536) (w 0x161407f812d0b1e 0x9d40ba88570a5e 0x13ec3768711008e 0x1bc43a2874f1082))) (q (q (w 0x7e2023c7230e7a 0x2ccc023810b01b6 0x10c23086f10e7a 0x11e0c680130062) (w 0xa1c1df80df11b1 0x215c20c87750e0a 0x5d4036826d04ce 0x12c23d84fb0dda)) (q (w 0x1184044c055045e 0x8e03d80228147 0x1bbc11d842d0989 0x9b44eb88a704a6) (w 0x171c1a1807b00f2 0x5ec2b5864305de 0x2e4455685a90c76 0xf1401884610262)))) (q (q (q (w 0x2ae00580430216 0x4c00380470146 0x42a023c0310086 0x86c03680870386) (w 0x1c8c599897704c2 0x22405540a38e7a 0x118402380590146 0xc40218013000e)) (q (w 0x157428f8948808f 0x2a6c01880470e86 0x1d3c28786908063 0x11e02d810b078a) (w 0x2263fe808716e5 0x28e37f80e90f89 0x164051815302cd 0x824230822501fa))) (q (q (w 0x672051c51b0b06 0x236430189d7070a 0x22403c80a30c22 0x16a431d830f0c86) (w 0xf645568b910aa6 0x42c0058047078a 0xb82023c00700b6 0x268402c81ab02a6)) (q (w 0x146c3d288f504da 0x1d0c005879f0412 0x10c01880470f32 0xd62005ca9b0026) (w 0xefc117896d00da 0x11e2d0805506da 0x42c1e2839b0111 0x10c0038013008e))))) (q (q (q (q (w 0x5aa02ac00b0062 0xefc04387d7067e 0x42a02dc06d0b42 0x1d0c39680470046) (w 0x10c005803100aa 0x222003c0070026 0x2a6c003400b878a 0x9240768170800f)) (q (w 0x10a43fe4013817e 0x14cc55685a90182 0x9043c440238ee2 0xac0d080588063) (w 0x25c5bc84c316c6 0x10e28d853503a2 0x2e4202ac8e700f9 0x404543810b067e))) (q (q (w 0x126a044c44d1602 0x2d4432d82870796 0x1d0439e84ed07f6 0x17ec3a2874d0e9e) (w 0xe02051caad0c92 0x1e543e48773012e 0x11e40ed80588157 0x2de44bf83810056)) (q (w 0x2e63b88533012e 0x10b446f823b02e5 0x9b44eb88a70a2a 0x1e5c276804901fe) (w 0x16a405c86f90f16 0x2e655686490bf6 0x2e45ae89b50ee9 0x2ab432480a30156)))) (q (q (q (w 0x229c55d80d88173 0x29c2a689d71342 0x1e8c3d2876712fe 0x13943a186fb0f32) (w 0x2ab432485a90f12 0x146c29a87710a66 0xc1404b81fa81b3 0x2cd439540df8ee2)) (q (w 0x2ac0bd80df0f2e 0x16a406c80a30172 0x75447940a3955a 0x984043805f07de) (w 0x16444f811d12ee 0x1134104810100fe 0x2ccc334842e8157 0x229c2c780ab0e46))) (q (q (w 0x1cf416f84ed01fe 0x1bc43a6874f0e92 0x18ec2fd85a90e8a 0x1c3888631155a) (w 0x135c27985768157 0x1c44318821d038a 0x145205cc51b0a6a 0x15dc26880d988ea)) (q (w 0x202c0a5817681bf 0x37c0f481cb145a 0x6340af85f50172 0x14d43248491089a) (w 0x12438187b30a36 0x89413685fb0ee6 0x2ab42d489d70266 0x241a05cc9a10352)))))) (q (q (q (q (q (w 0x13cc0e581f511a2 0x6ac0438341047e 0x4cc05c805904c2 0x1f243b989d71342) (w 0x17ec2d487b30e06 0x2e61048aad0c92 0x10b411d8abb0a59 0x9b44eb88a70a2a)) (q (w 0x1bf43e084ed01fe 0x34434240df8f4e 0x48c080831701a3 0x4c069805481c3) (w 0xec1758093011e 0x16444f802304c2 0x11343db870501c2 0x8242c187710a66))) (q (q (w 0x192428d853501be 0x8e55685a90bf6 0x268428b80170a29 0x8c276804904da) (w 0x19242fd8491050e 0x101c23a4017955a 0x229c28b85150476 0xc8c13689d71342)) (q (w 0x2e400b86f50eea 0x2ab432485a90922 0x25dc06288c4802f 0x7442f982271016) (w 0x1f2439b89d71342 0x2ab42d487b30e06 0x149414480a68047 0x9a4096810f0b0a)))) (q (q (q (w 0x74430a883d04ce 0x1f0439c87b70e0a 0x1bbc11d847480ab 0x9b44eb88a70a2a) (w 0x1542768b350092 0x5c0bd80230096 0x19242fd85a90156 0x14bc3b88533155a)) (q (w 0x1244051840f0e22 0x2b2200bc007089a 0x229c28b85150476 0x13b413689d71342) (w 0x1d0c37d87a30f4a 0x16a432480170047 0x4f200bc491155a 0x1f243ca8a61012e))) (q (q (w 0x17cc502873680ab 0x6a402a8b01031a 0x1d343e4826d1342 0x126a02ac4910f66) (w 0x2d4432d83cb079e 0x28e556864907f6 0x141432b84850a45 0x2ccc25783cf0c2a)) (q (w 0x22425381ff0e46 0x13b4051874105fa 0x1d14378874f0e92 0x18ec2d48491089a) (w 0x91406140a7955a 0x240c13382690032 0xabc02587390c2a 0x25642f8802b0216))))) (q (q (q (q (w 0x2c1c3db870515ee 0x2ab42fd85a90f2e 0x1c4429787710a66 0x12d2055c51b0a6a) (w 0x8ec20381790df2 0x229c4e28515083a 0x13b413689a113ae 0x2ab432485a90156)) (q (w 0x99c14485248157 0x18544818ac10362 0x1edc382873901ae 0x12c257814b0a9a) (w 0x2240c684a7095a 0x29c0558b0105fa 0x16a4248844d00aa 0x1c442978aad0c92))) (q (q (w 0x8c003851b0a6a 0x124455685a90c92 0xd241a54017802e 0xc4c32b8b370962) (w 0x16242dd828b01fe 0x8e2c5858d0b1e 0xf2c2318b8b166d 0x7fc28282790a46)) (q (w 0x824117861513fa 0x135c034802303aa 0x18c430d88a7052e 0x16cc42b863b1256) (w 0x214c55687110e7e 0x2e3c28d84ed0ee2 0x1d343a5874f0e92 0x1dd2011c7450de2)))) (q (q (q (w 0x1563e088f501c2 0xa4431081ab096d 0x226130803b0512 0x2243ba83511345) (w 0x127c342830b05d6 0x164584804114b6 0x110438287b700aa 0x1cfc30d87c10f8a)) (q (w 0x10c2f1836080ab 0x41c03b837b0a5a 0x136c26b826704d2 0x27f40d485e10bca) (w 0x7441178615121a 0x18c402a87390096 0x1c442d985991256 0x1c143e2851b0882))) (q (q (w 0x8c3e087c90f6e 0x135a021c007002e 0x1c0c3d9826f0472 0x544259849880ab) (w 0xd04279823e8113 0x15638187b300aa 0xbea053c1a91409 0x24c04781cb08b2)) (q (w 0x16447d8b891076 0x2ae3e187030f66 0x82402a80a70ee5 0x252409987110c62) (w 0x149202ac9a104da 0x17dc11380930196 0x22405580550e6e 0x192429a861b0266))))))) (q (q (q (q (q (q (w 0x26844a4853310ae 0x2ab4220851b0e7e 0x1c0c3df87c30ee2 0x8c021826d0f66) (w 0x36202ac007002e 0x192420382370476 0x2ab44d089c51292 0x29e37f808984da)) (q (w 0x24c04780f100b9 0x27c402c8b891076 0x145422a8179014e 0x6a411282370476) (w 0x2ab44d089490c92 0xa5c2b340ab84da 0x2914399872f0dde 0x8bc11b823b04de))) (q (q (w 0x192449584070806 0x27144a480a70c76 0x13b41368aad0e22 0x10c02a84ed0156) (w 0x8e00380170046 0x4cc21983790acd 0x192c453829704de 0x1924495861b1292)) (q (w 0x268442985a90c76 0x2ab4388873f04da 0x1e8c3ce87a509da 0x1e7c3a186fb0f32) (w 0x1c00b8023117e 0x8e086883c802f 0x17441fa86e10aa5 0x23d418e834a8087)))) (q (q (q (w 0xe943ba82b505fa 0x1ce41a985db16fe 0x1ec1f783f1076e 0x2dcc1fa830f0176) (w 0x42c22e8b910a92 0x2ab42fd80870086 0x1f043b885eb0a66 0x24c3d287050f6e)) (q (w 0x5c583874f0f92 0x1fc0e14043800e 0x8840ee814280ab 0x29e03f81230c7e) (w 0xb414a40ab80b2 0x29d40918142805b 0x260c0d187fa8173 0x48c31f8225038a))) (q (q (w 0x89441540c594ea 0x2e40ee82228197 0xabc17840b98246 0x1ff403680c500b2) (w 0x3140a4810a818b 0x14cc3cb8b790056 0xe5c2f140c58ee2 0x3143a740d386c6)) (q (w 0x10c3fe8aa90086 0x35e1b6817c818b 0x71400a8399043d 0xcec22587c5141a) (w 0x1dd434283510242 0x2e402c803b15a6 0x14cc03680bf0056 0x1c3a787710ffa))))) (q (q (q (q (w 0x3160628043002e 0x10c0628aa90ff9 0x213c19f8a868087 0xac01d80aa818b) (w 0x1d343ca87a30c1a 0x82c4a440d9802e 0x13843d140df8e6e 0x38613685e90aae)) (q (w 0x275c4ee80610465 0x21942d4853704a2 0x25c13685570aaa 0x2fc01582ae81d3) (w 0x25c3d980e101d2 0x1dcc104874d0f2a 0x25c06f801701b2 0x10c3a6826d0f2a))) (q (q (w 0x4cc03c818481b3 0x1ff446f859f1292 0x82406c810b1342 0x1e54136809701be) (w 0x10c00b87b30e9a 0x37e1cb80fe81b3 0x25404885fb09ca 0x1d143788741155a)) (q (w 0x25c553894881c3 0x196a070c0e104da 0x1394074c71f077e 0x3f60708b170e82) (w 0xabc015807d0181 0x14cc11e8209073a 0x23c37c87711292 0x3f413680970126)))) (q (q (q (w 0x2e2070c0e1162e 0x1b402c80bf0056 0x1dc43fe82610a66 0xfe01f80588173) (w 0x32e13680cb1291 0x10c06c80e10171 0x3a43a140b9802e 0x2e406587410e7a)) (q (w 0x2e606c804301c2 0x1d0427283fb1621 0x2ab42d48aeb166a 0x18400c807c81c3) (w 0x167c46f823d0dde 0x21c413689d7166a 0x14cc07087fd017e 0x2e455687710b52))) (q (q (w 0x6606c8043073a 0x1d0205cc2790fa5 0x38655685fb0d26 0x36407080970ca5) (w 0x10c00c8aad0b52 0x32c54987fc812f 0x25e0218019012e 0x169c2f280950941)) (q (w 0x5c3a087231666 0x237c03c8b1a8197 0x2bac39787fd0b3e 0x12c4eb8b350476) (w 0x229c04b80cb04da 0x1c442d485330a5e 0x640858aad0ee2 0x66021801701b2)))))) (q (q (q (q (q (w 0xff41f183ff01a5 0xc1401b82ed084e 0xde3b88533017e 0x12e1188b4b0425) (w 0x123425080230a49 0x8e04a80910096 0xfec32d83bf0631 0x16448f84b88123)) (q (w 0x1cf44a6828b11ea 0xe945bf82b1056a 0xcfc05d83ef06a6 0x3345c88b7307ea) (w 0x1bc43a2874301b6 0x17ac2fd851b0e92 0x2ab42d488a70ee2 0x15408580870e9a))) (q (q (w 0x5c00c8043010e 0x2be40554097800e 0xc4a055c02b01ae 0xd424183dd123e) (w 0x32e55685a9114e 0x1ff405f80ab1525 0x5c3b88533012e 0x7c17a40978032)) (q (w 0x2ae2158335060e 0x2aa02ac08700a9 0x1dcc03a82b70176 0x1efc38187710ba6) (w 0xc441e040cd8f46 0xedc0fb8553166e 0x1a5c1f8802b07ea 0xf6424880cd05fa)))) (q (q (q (w 0x14cc0478093010e 0x1e8c38187b30ee2 0x2ec1db83c0819b 0x1dcc03a804916fe) (w 0x17ac2998aad0bf6 0x1efc38187b30ee2 0x23ec31940d38f46 0xd4c069841100b2)) (q (w 0x33422585b90b9a 0x24c043820907b2 0x15428d89a10216 0x1e72066c7b304da) (w 0x24ac14c836500ea 0x2243cc40758e22 0x202c0b680f708ae 0x41ca858b03ae))) (q (q (w 0x24ac4d081330532 0x9b44a482370e22 0x9b44a4820915b6 0xfd414485188113) (w 0x3141f886fb0f32 0x9b4248808905fa 0x16a40478093010e 0x34e55686490bf6)) (q (w 0x75c41d8a7500b1 0x1d403680010b16 0x1c4449582090532 0x9b44a48237044a) (w 0x9b44a48adb0112 0xb4065803c80eb 0xe9c1e286fb0f32 0x17ac55685a90872))))) (q (q (q (q (w 0x4c02c402d8ee2 0xf61e288f50c86 0x1e64009841100b1 0xc9c01680bb007a) (w 0x16e42e6835300ea 0x21c1ec80d30896 0x16a4085808f0126 0x1dc42998aad0c76)) (q (w 0x33411b851b0b06 0x4e13680551292 0xb622b84550a29 0x6400b80070025) (w 0x8d2009c043012e 0x27740f5813302da 0x21942d485fb049e 0x18dc0e085570aaa))) (q (q (w 0x1c0c3d9826d017a 0x16401d82e8807b 0xac435c80a705d6 0x26f41de809f0556) (w 0xf403681c3126e 0x1dca01ec36d0412 0xf63d1803d01ae 0x1560b6802d0c79)) (q (w 0x4cc324823700c2 0x25243fe859f11be 0x82401e89a1155a 0x7ac02a403d84da) (w 0x237c099864900f2 0x2ab44a487fd0b3e 0x4c01e810b1342 0x5c104809704da)))) (q (q (q (w 0x1292009c0190086 0xf62f0843900ca 0x1c8c378841b014a 0x51c075873d00da) (w 0x70c2e889390896 0xf64003836d0c8e 0x4c59980170032 0x8c45a54019810e)) (q (w 0x1784297827900ca 0x42c03d87111292 0x1d1400b80430032 0x1c3a4874d0de2) (w 0x1ff40098b330e46 0x18ac00987230e12 0xaba003c0430026 0x2c8c0034013808a))) (q (q (w 0x160c07684b8800f 0x66218849a802f 0x202201ec03d0ff9 0x10e12a84390f0a) (w 0x108c302802b0c31 0x17441fa8393082a 0x1b42d083bf00b6 0xd8202ac36d12da)) (q (w 0x16e26d84d706f6 0xcba03ac3790aa5 0x14bc10b81d30392 0xe545cc40798e22) (w 0x1604444801d02da 0x2cda044c0770176 0x13b4051408f87ea 0xd4c53d849e8127)))))))) (q (q (q (q (q (q (q (w 0x25e388863109b6 0x198c4f080e30d6d 0x102c330409f8d0e 0x215c51f809f15fa) (w 0xf24026409f8ee2 0x29e0b18058809b 0x162066c12300b1 0x49c02c4045808a)) (q (w 0x35e08c805881a7 0x16206cc83900b1 0x69402c40db833e 0x38e0dd805881c3) (w 0x162074c1a700b1 0x6e402c40eb824a 0x406456805881fb 0x162083c71b00b1))) (q (q (w 0x286c02c41139452 0x47631f80588233 0x162091c9d300b1 0x24f402c41258bea) (w 0x4a65198058824f 0x162096c17700b1 0x2d2402c412f8812 0x4ce1da80588263)) (q (w 0x16209ec17f00b1 0x175c02c414394fa 0x5261008058828f 0x1620a6c9c900b1) (w 0x292c02c41518cf6 0x57e5c0805882a7 0x1620b1c35d00b1 0x4402c41679572)))) (q (q (q (w 0x5a60c580588023 0x162067c0cf00b1 0x6dc02c405780ae 0x5b6265805882d7) (w 0x162013c02700b1 0xa0402c40e581ca 0x5ce18b805882e3 0x162009c01300b1)) (q (w 0x62434440098012 0x5de13287d280b3 0x5e622b845109ad 0xeaa0bdc01501c1) (w 0x6b459f417f8562 0x260c108821504ea 0x166455685a9051e 0x1c8417241858a36))) (q (q (w 0x62e06681728313 0x1baa0c6c28b123d 0x1b4c5c1894904da 0xc0a003ca9b000e) (w 0xd145c840498092 0x1f0c3b7867f033b 0x6861e1891e833f 0x1f043e289ed0305)) (q (w 0x34606887c08347 0x189a0d2c243000d 0x9dc24f830b04e6 0x6c6132895a834f) (w 0x1a0d9c1a909bd 0x77c00341b78d82 0x6ee13f80068373 0x1a0b0c161000d))))) (q (q (q (q (w 0x27400340a7814e 0x6fe12d8006813b 0x1a0e0c25d000d 0x98c00341cb84be) (w 0x56e0d2815a839b 0x7520e7c1a503b1 0x6940ab41d1834a 0x7560f0800682af)) (q (w 0x1a0aec15d000d 0x96400341d784ae 0x76e2e7800683b3 0x10f2083c107000d) (w 0x46400341dd834a 0x3e60d280f88233 0x1a0efc8dd000d 0xe4400341e19462))) (q (q (w 0x6d60d281b483cf 0x1a0f5c3af000d 0x1a9400341ef8766 0x4a6094800683ef) (w 0x1a012c025000d 0x69404c412f825e 0x7e635d80068133 0x1a0fdc45b000d)) (q (w 0x2b9c00341ff8952 0x26e04d80068403 0x1a09ec13d000d 0x4fc0034147828e) (w 0x81644a8006827f 0x1a08bc117000d 0x694290415f82be 0x8361b780068417)))) (q (q (q (w 0x1a014c029000d 0x4400341818302 0x5a60b480068023 0x1a0fec1fd000d) (w 0x15c00340cf819e 0x5ae0b5800680af 0x1a072c0e5000d 0x514003404f809e)) (q (w 0x84e0d2821a828b 0x1a10bc29d000d 0x69424b400780a6 0x86e0d2833080a7) (w 0x12a01ec1a50079 0x694044404b834a 0x8e0d280228113 0x61210fc1a51695))) (q (q (w 0x291426d4185834a 0x69603b806100c6 0x1cdc39c83750d61 0x10d40df86e68463) (w 0x3f607e81528467 0x1cbc39c80850d61 0x4c01441538dde 0x6c60d881ca8027)) (q (w 0xcec1f7833f011d 0x532047c2c906ce 0x26043b9414d81c6 0x223c1e286e90f7e) (w 0x135211ac10b0976 0x8de522873914e2 0x166c1df806b0ff9 0xcec1b3833f1012)))))) (q (q (q (q (q (w 0x1140a482c90102 0x1b7c04286ea80d7 0x169c00181498d9a 0x1ac08582310473) (w 0x2ab428d85fb0abe 0x562035c0451236 0x1b92035c06b1406 0xee437188ef1066)) (q (w 0x3c08583bf017e 0x49420f8a3f0056 0x17ec07180fd024e 0x18c428d855f155a) (w 0x144405f42318e22 0x1694149884114a2 0x2a4266423b8352 0x24d419f87c10f8a))) (q (q (w 0x5ec1dd40a99012 0x28ec05483bf00a2 0x2a609280a70296 0x2a408585a70291) (w 0x8c40a9823b0006 0x146c2af8aad0b52 0x29c043809d00d6 0x25944fe81a68153)) (q (w 0x22fc0ac86bd0eba 0x1e7437d879f0aba 0x183c054872d0f46 0x27455687f50b52) (w 0x2a6053814b0362 0xe2c48d86450101 0xbcc11a4149808a 0xd4c1b581590292)))) (q (q (q (w 0x10d40e584e904ca 0x5ee053844b0152 0x4141b584fd09cd 0x8d20a4c14d0292) (w 0x1dc42f584350b92 0x5ac22580a90292 0x169c36e4149814e 0x146c2af81490e5a)) (q (w 0x10d4085817b010e 0x2a6053844b0152 0xcf417b808f0101 0x39c43487c28103) (w 0x6cc266408f9722 0x2ab42fd808f067e 0x20408580a70296 0x12f417580fb091e))) (q (q (w 0xbdc05381e51236 0x2a40df8045067a 0x22fc04b408182d6 0x2aac3df408f8f3e) (w 0x13b44e387c0812f 0x241c31884db012e 0x20446a83530e22 0x714053814b011e)) (q (w 0x19da040c0a9037e 0x1b743ce87670faa 0x42c17982350e5a 0x53446a823306a6) (w 0x75c040812f01fa 0x29c22580a9037e 0x2a611d872c8103 0x14cc054823b02a5))))) (q (q (q (q (w 0x1ac55687710b52 0x6dc043809d0226 0x158c09e406b8102 0x2a60e081cd04ca) (w 0x54408280d701b5 0x20403580a90372 0x1dd2035ca9b02d6 0x54a040c7a501a2)) (q (w 0x2a628d855f0472 0x78400880cd0431 0x17b40f381c10506 0x29c09681fb0226) (w 0x346009806a8023 0x23c2c883bf0b7d 0x3840e280cf00a2 0x17ec066811d02e6))) (q (q (w 0x52c3888631155a 0xdc400888d506a6 0x33406d408f8022 0x7dc0b2408f811e) (w 0x5dc0e540d783aa 0x6a42f680e303ce 0x4422580d7011e 0x4603580d11536)) (q (w 0x6fc06681250445 0x23e03580110226 0x27c36e8b530d79 0x38c0f3811d0102) (w 0x23c0d485ed0b4a 0x44009809d1672 0x2e4c0b3401180d6 0x4445104045808a)))) (q (q (q (w 0x5615d80e1002a 0x112035c1c50395 0x1c9a022c8410352 0x206399872b1642) (w 0xeea047c8410da1 0x85a04fc05102be 0x512068c10b11c6 0x2f406080870056)) (q (w 0x3862d9820081af 0x1f24073c51b045e 0x39c3ca40fb8e72 0x1b41df809e81cf) (w 0x155442b80d7162a 0x8bc10085a90b62 0x5a40438090813f 0x3ec06880e7013e))) (q (q (w 0x16cc28080b0813f 0x1cac28d865b0146 0x3ec04f872f0e6e 0x5c204fc0a70922) (w 0x1b443748a510926 0x27e008809f01f6 0x27c2ae80e10a35 0x12fc01f8122813f)) (q (w 0x2cda01fc0a7013e 0xd24390829704a6 0x185422084ed1582 0x1e443cb86751082) (w 0x1e5437c878b0f1e 0x2ab431d851b0b66 0x127a04fc7f50c1e 0x1f0c0a58b51108e))))))) (q (q (q (q (q (q (w 0x33c02b87c9012e 0xfc004809f008a 0x2b0429640578022 0xf2c1ed85b3114e) (w 0xd1c28d84b3079e 0x19ac1e9865b16a2 0x1cd439b872b0e72 0x2402b86ef0e5e)) (q (w 0xf6a02bc011007e 0xbac296895f06ee 0xcfc1fb83390966 0x7d41a38ac305aa) (w 0x1a0c3e1865b16a2 0x33c3ca87c914c2 0x192402287b30e06 0x2428d8aad0b66))) (q (q (w 0x15e02b8011007e 0xf6c2d98ac10e41 0x146c1e783cb138a 0x196c1fd8b51068e) (w 0x1cdc39587390cd6 0x15c377872f0da2 0x1e8a02bc0110012 0x4402b872d008a)) (q (w 0x2600484bf007e 0x110407f89fd0e41 0x1e3c3c887970c2a 0x1d943ca86f90f16) (w 0x17ec28d85b30e56 0x1163fa860f155a 0x6a400280150215 0x1628d822f1082)))) (q (q (q (w 0x181c010835f00a5 0x29843b987c3012e 0x187c28d855f000a 0x55a002c0450fea) (w 0x3fc20e816f0af6 0x1ce453880810042 0x1cbc39a87370e4e 0x146c2af8045000a)) (q (w 0x1fd430f8aad0bf6 0x3fc4fe842e800b 0x1ba437586d71176 0x1b4436686df0dc6) (w 0x183c55685fb000a 0xfc00480110fea 0x4340e7883c800b 0xf4390858f00ee))) (q (q (w 0x185407f88a712ca 0x1e2c3c78797045e 0x16cc3b287950df2 0x2ab42fd851b0b32) (w 0xff414d804a807b 0x1dd4176898b050e 0x1c143db87c10f8a 0x2ab42fd851b0b32)) (q (w 0x144093812e808b 0xf140858091010e 0x994022865b077e 0x210430a81a902ea) (w 0x11628d85b3045e 0xddc1a182dd07a1 0x844c584270c0e 0x1dcc3e1865b16a2))))) (q (q (q (q (w 0x1ecc38187c914c2 0x146c2af803d008a 0x1dc41828aad0bf6 0x257c1e28994807b) (w 0x262c143865b07fa 0x1cac393873905da 0xf439787350e6e 0x158201ecaad0bf6)) (q (w 0x154c2a484211316 0x297436b87e7163a 0xf436f86e90db6 0x1dc42fd8305000a) (w 0xfc0048011155a 0x9d40118036800b 0x2c84025807b0f4a 0x2104010817503ba))) (q (q (w 0xff42af85990c3e 0x2a3c28d87f50aba 0x1d9c3cf87a302b2 0x1e743cc86fb0f12) (w 0x44002872d0dba 0x1654d803f0012 0x113408c80098026 0x13c05040138022)) (q (w 0x44053801303f2 0x67c3c04013800a 0x19d40ce87768047 0xf1429440378eca) (w 0x181a01ec6f50ec6 0xf741ed849d06ae 0x8414383fd072e 0xf417681e31316)))) (q (q (q (w 0x157c09c8023006e 0x187c55685fb0a36 0x8e38886310fea 0x47400a80e303cd) (w 0xb141d440158302 0x560c580150046 0x2c840a580cd01d1 0x1efc3ca87730f86)) (q (w 0x8e3fa861f019e 0x8c0c584bf0029 0x2400980050022 0xff40108052802b) (w 0x22fc54787671536 0x5436e87890f3e 0x146c3fa855f0c3e 0x2600880130012))) (q (q (w 0x240ea811d0419 0x1400880130896 0x261168982800b 0x1ba2008c68d09c5) (w 0x75c0084013811e 0x1bac4b286aa8023 0x197a00ac6e911fe 0x3f4082402383e6)) (q (w 0x1ec1d5403782ba 0x25a43bd888f06b6 0xf63b885eb0216 0xeaa01fc47d0e59) (w 0x1ec5ac8439065a 0x1ba43d187c90ee6 0x1e540458084808b 0x1ecc38187a30f92)))))) (q (q (q (q (q (w 0x1ac404584008097 0x1cd439c87270e56 0x264332404f8da2 0x14227816280a3) (w 0x15e0db8053814e 0x362040c16d0009 0xac08384c902fe 0x1cb2042c07b0602)) (q (w 0x21439c888f126a 0x99444e80e50006 0x402042c10b0396 0x1cda013c027001e) (w 0x3940428003008a 0xdac0858011004e 0x1446a86e706a6 0x15c0e580a70102))) (q (q (w 0x11601381048023 0xc02784050095 0x6ec0224003913a 0x72c13280110006) (w 0x2040ae80a7000a 0x75c013812e8007 0x6ec01b4011800a 0x72c0018b39097e)) (q (w 0x36a001c0570022 0xc0fe815101a6 0x13240834003800a 0x460b184cf0266) (w 0x42c54680a90db9 0x27406981730022 0x14c0408003010e 0x89446c4011800a)))) (q (q (q (w 0x33c41784dd040e 0x4c408383bf0bb2 0x414240848b0992 0x5740b180270266) (w 0x14c00181bf03b2 0x14436e4027800a 0x2dc36d86d716ea 0x34c0b98a8d0d9a)) (q (w 0x2040018087014a 0x42c008800500a6 0x2a40184037804e 0x9c08580371192) (w 0xc04380810022 0x5cc25f4003814e 0xe002800301a6 0x3c008c4c901b1))) (q (q (w 0x14069811301d2 0x4a418640038006 0x36c0a385ed0286 0x1400180eb00a6) (w 0x45c0088124801f 0xc075800f03b6 0xc7c2f04003800a 0x16388852f0422)) (q (w 0x3e21c8089017d 0x3da008c9010369 0x842013c78f0826 0x135a018c1c9044e) (w 0x1f4278858b0436 0x2ada000c32f0002 0x1d7424f830b07ba 0xd424688c4806f))))) (q (q (q (q (w 0x21040078031042a 0x1f2438287b7045e 0x1c4429787710a66 0x3b40074045821e) (w 0x1fd429887710a66 0x114c07980ca801f 0xd34158846f08e2 0x1fd4307806d00ee)) (q (w 0x7cc10a802b021e 0x14bc0878491001e 0x852025c0030e22 0xc442088c5091a) (w 0x14bc57787690dea 0x13e01a803b0e22 0x13c02580230215 0x11408787110a5e))) (q (q (w 0x8e0018491001e 0x120c1d6891f0171 0xbac15883fd08e2 0xd443ca83390676) (w 0x1a0c018812b0d2e 0x1ecc3818a2d0ee6 0xec01a802f0046 0x43c022800f0056)) (q (w 0x113410284910006 0x1c4429787f50c1e 0x12e16d81888047 0x1854095857f0a0a) (w 0x1f0454a84ed045e 0x8c37e87a70f7e 0x81455685a90c76 0x12c2834023889a)))) (q (q (q (w 0x16a431d86150a0a 0x1ac41e404b845e 0x252438882650a5e 0x1b8c37488ff021e) (w 0x2bba011c0030046 0x14143958b6b1246 0x11942348413003e 0x1cdc39786ef08b2)) (q (w 0x66c00e815a803f 0x241c26b8353003e 0x23142ba858903a2 0x5c02f81ab123e) (w 0x1bbc2488439017e 0x174c299851b0e5e 0x14c4556863b0ee2 0x5e38886310fea))) (q (q (w 0x1cac19c82eb07f9 0x1304065869706a2 0x19ac45380170056 0x29c455680410b52) (w 0x1ccc36887390e6e 0xc01186ef0e5e 0x53c0618078803f 0x60c4fe808302aa)) (q (w 0x1c143db87c50882 0x43c25187f50c1e 0x3da011c7110a5e 0x2bd41ca89fd08a6) (w 0x6940aa814f0882 0x10e40768581001e 0x18c43fa860f0a62 0x1c44297810f0946))))))))) (q (q (q (q (q (q (q (w 0x5541cb870e80a3 0x22242c081a5026e 0x11b438886310872 0x14e3fa860f021e) (w 0x32c02bc4530a09 0x2ab431d81a5045e 0x14427687110c62 0x8bc10a821101e2)) (q (w 0x43c388852f0046 0xec59387728047 0x14c34182b10056 0x25c3e1804111da) (w 0x183c01187b30e06 0x6b402540238fea 0x1efc3e084ed1082 0x2ab401186fd0f4e))) (q (q (w 0x6c02e40238006 0x16043ae849f0966 0x135c25181d3065e 0x1bac45d810f13fa) (w 0x1b8c47786e90dca 0x183c01186cd0dbe 0x1c44318852f0fea 0x249a011c0030037)) (q (w 0x7b43258515062a 0x2fc2e580690416 0x135c32487710a66 0x183c14b87110c62) (w 0x146556863b0fea 0x1cb40f682530c95 0x14401a820b072e 0x1cd426b829700d2)))) (q (q (q (w 0x1ce4522873714e2 0x1cbc39986d1046e 0x183c31880230dde 0x2ab43fa87110c76) (w 0x117a00fc003003e 0x14e19d833f06a2 0x122202ec02b0d2e 0x6641698137072e)) (q (w 0x7a034c1830406 0x43c436401f9536 0x1fd4298819680f3 0x2f434b802680fb) (w 0x1b2401582790eda 0x1f4c05985330212 0xc3b8886d00fa 0x1e9c37e801f03d2))) (q (q (w 0x16a013c7c10dc6 0x2fc03b820f0826 0x16f40c984390d9e 0x1c4431887710a66) (w 0x120c24685b680b7 0x14bc02d819b006a 0x110c3fa87110a62 0x9c48f88c50ad2)) (q (w 0x124400f81e90006 0x9e37187a70dfa 0x1c400481910871 0x1b8c00180270d42) (w 0x9e43d980108013 0x260c3e988410456 0x14c4087807901de 0xc24880450fea))))) (q (q (q (q (w 0x9e03b85b68023 0xac402e804f0ee5 0x6ac01383ad08e2 0xd40178011035a) (w 0x7c0f4800f0076 0x1dc442b810f0922 0x1c4429787f50c1e 0x1aa008c0030012)) (q (w 0x1ba400a883d0376 0x16a4087801f0022 0x24388852f155a 0x1a5c39540098006) (w 0x1cb401584c10126 0x1cbc24881e9002e 0x29c439b80030da2 0x24399801f0e72))) (q (q (w 0x7f2008c0230013 0xd4419c82eb1422 0x187c01584c1129e 0x5e39a86d10fea) (w 0x1cdc11b8a7100a1 0x1c443188739002e 0x1b44399872f0dde 0x240088735148a)) (q (w 0x2654d801f0006 0x460048087163d 0x42a00bc8b10ac9 0xcec1588017011a) (w 0xbc33e83510242 0x9843b680110056 0x4600480870006 0x1a0a00bc4ed0095)))) (q (q (q (w 0xbc33386790196 0x114406586a6803f 0xcec15888ed01e6 0xac022801f06a2) (w 0x1fd43078491001e 0xc3fe807700e2 0x443fe80710d2a 0x24043800304c2)) (q (w 0x1b6c5ba83e0801f 0x12b4460801185d6 0x7e2268009010e 0xd4409080110671) (w 0x16040d7802b0cca 0xc00f814b00f2 0x463718009010e 0x12b417f809d0029))) (q (q (w 0x242c0814b0636 0x4455685a9089a 0xc3718771060a 0x74c1ca4015801e) (w 0x4c528891f0422 0x4436b80150072 0x1c44182852f0062 0x1b7c371810f0ee2)) (q (w 0x3e001800f0d9a 0x1cac17586010e59 0x2fc01581210672 0x19ac299830506a2) (w 0x98402087710e4e 0x1bbc39786d10e72 0x240438003001e 0x46001801b001f)))))) (q (q (q (q (q (w 0x1cbc37780cb0e6d 0x1ff405f81a50e72 0x157c31880110da2 0x3c043851b0e22) (w 0xa32004c0030012 0x146c2af87fd0b4e 0x13c0c98840801f 0x852008c03b0ee6)) (q (w 0x1b240cc40158326 0x562cc80148037 0x7e47c851b09be 0x8bc2768057002d) (w 0x4c0d680168047 0x1ba455686df0d9a 0x9e0268688802f 0x66a018c1870871))) (q (q (w 0x37421c4039865e 0x118400d81ad0046 0x3b421c8aad0c76 0xc428d85830006) (w 0x4600180090022 0xc0048461002d 0xa008c0110dd6 0x2a2c2a04017803e)) (q (w 0xb441cf838d0572 0x18c4063803d0ef6 0xdca00dc10b0e22 0x1b403d810b038e) (w 0x7e00480110872 0x44004826b002d 0x1ec00b40238056 0x5e00f80230216)))) (q (q (q (w 0x7e34183511325 0x1ec22e80430f49 0x2c3cf40238216 0x74c06540318f86) (w 0x7c0058799007e 0xcf4175803115c6 0x3c2cc861b010e 0xbc015851b0e7e)) (q (w 0x34085807b0872 0x340118003089e 0xc9c00d400b889e 0x2c01a810b00f6) (w 0x42c03d84610872 0x4400b844f001a 0x3d2005c0030012 0x8a425a8617053e))) (q (q (w 0x140c0f8827d0276 0x1f7c4aa83250a26 0x17f42ff840b1122 0x7fc1e280c50d56) (w 0x1b6436e88ef0dd2 0x118417e81c7069e 0x1bac36f86cd0022 0x3e248800b0012)) (q (w 0x23bc3748a510649 0x168436e8b75077e 0x3c00580110012 0x23bc02c86e8802f) (w 0x3c36d80170db2 0x9c374400f8016 0x3c227800d0db2 0x2e00480110016))))) (q (q (q (q (w 0x16cc05988a7015d 0x1cbc37780ff0a36 0x1dc442b86d10e6e 0xc39687390e4e) (w 0x6f42a4400d8016 0x42c396888f1722 0x17ec31d8a710e6e 0x1ce400685a1155a)) (q (w 0x24230800b0f26 0x146c27f89768013 0x584082400b8076 0x88c0e681df023e) (w 0x144429400d843a 0xdc0c78068801f 0x3b402f84410b96 0xa3a008c51b0b06))) (q (q (w 0x6ac0d683410e42 0x16a42fd80178092 0x15b408a80388037 0x2d200fc1ad118a) (w 0x340e2859106a6 0xf2c03a84d88047 0xa1c44583c309de 0x215c3d287c905b2)) (q (w 0x1c4431881790ee2 0x1e8c00d86a6804f 0x18c40bc8aad005f 0x160c07680270e22) (w 0x12440d581ad0a36 0x221426b403188c2 0xc445384ed118a 0x340e28179004e)))) (q (q (q (w 0x21c0d581ad01da 0x16cc2c1863100da 0x1c444bb82610016 0x124401d84610a36) (w 0xe542b68032801b 0x3b40d6891f118a 0x360068002804f 0x2bf4354823d0159)) (q (w 0x1e943e482870f92 0x18ec3b8885708c2 0x146c2c180ed155a 0xc00581ab0076) (w 0x2ab43d9802e8063 0xc28d858301da 0x192c016818c8067 0xa1c4f18505050a))) (q (q (w 0x192431d877110ae 0x146c2d988a7155a 0x7c3cf403989da 0xcc45380390f32) (w 0x16cc23082090062 0x3b44bb826100be 0x2c01d851b0b06 0x360048003001a)) (q (w 0x9a018c15b0335 0x11dc102402780be 0x8941dd81eb0442 0x9d42b8885f077e) (w 0x3b400f403389e6 0xe601d851b0b06 0xf941e783cb0031 0x22443ef82850a0e))))))) (q (q (q (q (q (q (w 0x662ab855906fa 0x19c03286310b21 0x30405e80cb0e22 0xf60d581ad0032) (w 0x1f7c01fcafb0a0d 0x2b6c3b982930b5a 0xf4020c7731242 0x1bd43b484610006)) (q (w 0x343ba87731242 0xfc3b9403d8922 0x27e40128afe807f 0xfc112828503d6) (w 0x8c316863b0c92 0x19c43ba87731242 0x179a011c003035e 0x8c5ae87650066))) (q (q (w 0x1da404380730216 0xc03687750dea 0x18403185908047 0x2fc38880cb0c62) (w 0x6ac0d680190046 0x1bd43b484610006 0x12443ba87731242 0x24006803d0082)) (q (w 0x19c03285908033 0x18c43fe84390196 0x17c00f40238e22 0x18c483401f8176) (w 0x120c05f402580c2 0x8c012891f003e 0x7c06584d2803f 0x157c4538023004a)))) (q (q (q (w 0x1dbc28d85b30b06 0x118410480030032 0x1dcc49086f50ed2 0x1d9c004800d0eea) (w 0x13bc0d0400d801a 0x2bf4308401989e2 0x134c0f782250032 0x215c2c1828701da)) (q (w 0x1dc428d82d900da 0x1edc3e4820512ee 0x1e9422680030076 0x6600680090eea) (w 0x1efc25c81ab0021 0x9844bb87b30f86 0x146c2c1803b01da 0x63c0d180008023))) (q (q (w 0x6ac0d685cb006e 0x1edc3e284b90882 0x3b402f80110f82 0x82401d897704c2) (w 0x18c428d85830b66 0x643ba80030e22 0x9a000c00d0012 0x1e9c3df84b9114e)) (q (w 0x462c180ed0b66 0x6602f82b70155 0x12e43d9802f0005 0x160c0768aad0f66) (w 0x7e001851b0076 0xa841bc84b50cad 0x16240e8859106c2 0x6b448f88c50b7a))))) (q (q (q (q (w 0x160c07684b90356 0x2a013c5b3114e 0x114c0168505050a 0x174c1048019004e) (w 0x2ab4324863b0ee2 0xec07687110c62 0x98402f851b0b06 0xc2005c4ed12ee)) (q (w 0x6ac46284590aea 0x662c180ed0972 0x8400c820b02f1 0x4400f88a70016) (w 0x25dc13080ed00be 0x1dc429982090076 0x18c428d85830b66 0x2e24880030e22))) (q (q (w 0x135c1d084650a05 0x9c0cd81d10b22 0x231404a801d0b12 0x14cc05f84b90032) (w 0x2ab431d85830ee2 0x16cc45387110c62 0x4601180250a36 0xc8c01180250196)) (q (w 0x1db43b486f50ee6 0xc10484910016 0x135c07c89488017 0xe5427982750b1a) (w 0x172c0d5806908b2 0x1f0c3df80970972 0x3b438886310f66 0x17c28d85830076)))) (q (q (q (w 0x12e200ec97704c2 0x3b43d387bb0072 0x17c28d85830076 0x3a00fc97704c2) (w 0x160c07680110882 0x82a007c4ed0a36 0x11443d581790b96 0x74453801f001e)) (q (w 0x25dc13080ed00be 0x146c2c185b30076 0x32a008c7110c62 0xc8c0078023004a) (w 0x1db43b486f50ee6 0x34000800b0022 0x600482090006 0x6b429680ff0db9))) (q (q (w 0x2e36f86cd0356 0x229c0058b831305 0x146c42b85b30dd6 0x1ba400186d70ee2) (w 0x131c4a640018002 0xb2c3f680290206 0x2e00080090236 0xa438f82e70205)) (q (w 0x4005844d05f2 0x196404b400d8012 0x89426d84d912ae 0xd4c2fc89ff038a) (w 0x2340be807f055e 0x2c38886310006 0xa400680090002 0x654d80010012)))))) (q (q (q (q (q (w 0x2fc0368087027d 0x404d800312c6 0x404d80030076 0x5c39c400991c6) (w 0x2e397872d0d1e 0xef2006c1ab0309 0x294c1b6807f022e 0x143c374400f8002)) (q (w 0x3c36c4011878e 0x1a2400080070022 0xa003c0090dba 0x50439340098166) (w 0x2600487670d2a 0x1a7435480df0d4d 0x2a0403880950d36 0x1b407681c30016))) (q (q (w 0x16cc2c1808700be 0x146c130897710ae 0x4001803b0ee2 0x6140c984388017) (w 0x1a54393877500e2 0x7cc00587690dea 0xc00080090356 0x2bbc10940099536)) (q (w 0xc00089770e4e 0x2a6c004810b0736 0x295413c81848013 0x2ab400d81408017) (w 0x1b4436f86cd0dd6 0x2434486d70dba 0x2a6c00380031536 0x1e94116800a800f)))) (q (q (q (w 0x1e6434d872d125a 0x2600080030df6 0x26c02a80470f45 0x26b2005c001064e) (w 0x224048400f86da 0x1a6c34586a90d42 0x2c003401180e2 0x410980028017)) (q (w 0x25241698188802f 0x1ce446c83e9092a 0x1cbc3478737111e 0x42c1cd80170dde) (w 0x26c0f980030016 0x11840008007064e 0x6e01580528017 0x25b4160836907ad))) (q (q (w 0x17ec00d843900da 0x16841638aad12ae 0x6e000800301aa 0x151c2af80350269) (w 0x1cbc347888f0b52 0x2ab428d84390dde 0x6c085839b0426 0x26c0f980030016)) (q (w 0x2e0008007064e 0x61428684450641 0x1cfc0d5804b0c36 0x4c44e83e9155a) (w 0x1b4405b86e90dd6 0x2c36686df0d12 0x26c0f9800308c2 0x2e0008007064e))))) (q (q (q (q (w 0x1c00082fd001d 0x260c00a8438801f 0x32a009c0030a36 0x1cdc39c8439071a) (w 0x4c377872f0e56 0x26c0f98003001e 0x3e0008007064e 0x1b41b681951025)) (q (w 0x2fc04a80188027 0x146c4a4855f04ea 0x1cdc39c806f0196 0x1bbc397868f0e66) (w 0x3c0098a810022 0x2c0f980030922 0x400383270136 0x1cdc1c18738801f))) (q (q (w 0x854004868f0e56 0xc4c184390326 0xc9c04d851b0b32 0x1a2c10f40118002) (w 0x1c403b80050d3a 0x22002c0010006 0x1a3c39b87390706 0x6b40088a81000a)) (q (w 0x3244c189490356 0x7cc001800f0896 0x1c193809b0016 0x19c06540058002) (w 0x1ce421c87fd055a 0x1bbc3978737111e 0x14085839b002e 0xc9c04d81f30006)))) (q (w 0x23a002c001000e 0xc36f86cd001a 0x1bac08786d10002 0x1436886e30dd2) (w 0x26c00181f30016 0x2a6c0008007064e 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h67 h69 h76 h79 h95 h96 h97 h120 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2536600 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R u82 Z1325 82),Z2339,Z3762⟩,⟨(R (R (R Z561 u73 73) u76 76) u79 79),Z1534,Z2647,Z3915⟩,⟨(R u82 Z912 82),(R (R Z1901 u69 69) u97 97),Z3087,Z4011⟩,⟨(R u82 Z1108 82),(R u34 Z2131 34),Z3540,Z4119⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1392 u95 95) u123 123),(R u63 Z2390 63),Z3810⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R u34 Z1723 34),Z2732,(R Z3934 u76 76)⟩,⟨(R u67 Z953 67),(R u98 Z1943 98),Z3319,(R Z4033 u126 126)⟩,⟨(R Z1178 u119 119),Z2174,Z3593,(R Z4138 u112 112)⟩⟩,⟨⟨(R u67 Z333 67),(R (R (R Z1446 u76 76) u96 96) u124 124),Z2499,Z3863⟩,⟨(R Z749 u31 31),Z1780,(R u120 Z2898 120),Z3954⟩,⟨(R u82 Z1000 82),Z2013,Z3412,Z4055⟩,⟨(R u120 Z1227 120),Z2224,Z3641,(R Z4157 u126 126)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1497 u95 95) u125 125),Z2594,(R Z3895 u76 76)⟩,⟨(R u32 Z793 32),(R u98 Z1826 98),(R (R Z2959 u123 123) u125 125),(R Z3974 u79 79)⟩,⟨Z1058,Z2086,Z3488,(R Z4101 u126 126)⟩,⟨Z1274,(R Z2300 u61 61),Z3704,Z1274⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1341,Z2344,Z3773⟩,⟨Z621,(R u32 Z1620 32),(R Z2673 u56 56),(R (R Z3919 u76 76) u79 79)⟩,⟨Z922,(R u34 Z1910 34),(R (R Z3096 u59 59) u64 64),Z4018⟩,⟨(R u82 Z1119 82),(R u34 Z2137 34),Z3553,(R Z4124 u112 112)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1398,(R u63 Z2398 63),Z3823⟩,⟨Z694,(R u98 Z1736 98),(R (R Z2748 u119 119) u125 125),(R (R Z3939 u76 76) u126 126)⟩,⟨(R u67 Z963 67),Z1959,Z3325,Z4039⟩,⟨Z1182,(R Z2195 u59 59),Z3614,Z4142⟩⟩,⟨⟨Z362,Z1455,Z2525,Z3873⟩,⟨Z779,(R u67 Z1790 67),(R u128 (R u120 Z2903 120) 128),(R Z3959 u124 124)⟩,⟨Z1021,Z2029,Z3434,Z4059⟩,⟨Z1239,Z2233,Z3654,(R (R Z4167 u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z426 1),(R u32 Z1502 32),Z2610,Z3900⟩,⟨(R (R (R (R Z826 u76 76) u79 79) u96 96) u112 112),(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125),(R (R Z3979 u79 79) u124 124)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2093,Z3495,Z4106⟩,⟨Z1288,Z2320,Z3719,Z1288⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z1363 u31 31) u59 59),Z2362,Z3791⟩,⟨Z631,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2700,(R Z3924 u76 76)⟩,⟨(R Z938 u3 3),(R u34 Z1917 34),Z3197,Z4024⟩,⟨Z1132,(R u98 Z2152 98),Z3572,Z4128⟩⟩,⟨⟨Z309,Z1403,Z2446,Z3837⟩,⟨Z713,Z1746,Z2761,Z3944⟩,⟨(R u18 Z973 18),(R Z1982 u55 55),Z3335,Z4043⟩,⟨(R u32 Z1196 32),Z2211,Z3618,Z4148⟩⟩,⟨⟨Z401,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3878⟩,⟨(R u32 Z783 32),(R u34 Z1801 34),Z2921,(R Z3964 u79 79)⟩,⟨Z1032,(R u120 Z2047 120),Z3456,Z4079⟩,⟨Z1248,Z2241,Z3684,Z1248⟩⟩,⟨⟨Z518,Z1510,(R (R Z2620 u55 55) u59 59),Z3906⟩,⟨(R u18 (R u1 Z838 1) 18),Z1874,Z2969,Z3985⟩,⟨(R u18 Z1082 18),(R (R Z2114 u73 73) u97 97),Z3503,Z4111⟩,⟨(R u18 Z1299 18),(R (R Z2326 u111 111) u125 125),Z3735,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z1388 u95 95),(R (R Z2379 u112 112) u126 126),Z3801⟩,⟨Z639,(R u34 (R u1 Z1668 1) 34),(R (R Z2722 u55 55) u61 61),(R Z3930 u76 76)⟩,⟨(R u67 Z949 67),(R u98 Z1936 98),(R (R Z3201 u61 61) u64 64),Z4028⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2160 98),Z3579,(R Z4133 u112 112)⟩⟩,⟨⟨Z316,(R u32 Z1411 32),(R Z2459 u64 64),Z3854⟩,⟨Z729,(R Z1769 u3 3),(R u120 Z2782 120),Z3950⟩,⟨(R u18 Z984 18),(R (R Z2008 u111 111) u119 119),Z3372,(R Z4049 u126 126)⟩,⟨Z1214,(R Z2220 u123 123),Z3633,(R Z4152 u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z1481,(R u98 (R u82 Z2577 82) 98),Z3883⟩,⟨(R u32 Z787 32),(R u34 Z1812 34),(R (R Z2935 u59 59) u61 61),(R Z3970 u79 79)⟩,⟨Z1046,Z2074,Z3463,Z4091⟩,⟨Z1260,Z2276,Z3692,Z1260⟩⟩,⟨⟨Z525,(R u32 Z1515 32),(R (R Z2641 u119 119) u123 123),Z3910⟩,⟨(R u82 Z906 82),Z1881,Z2989,Z3997⟩,⟨(R u18 Z1089 18),(R u34 Z2122 34),Z3524,(R Z4115 u112 112)⟩,⟨(R u18 Z1306 18),Z2331,Z3756,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u82 Z1329 82),Z2341,Z3763⟩,⟨Z588,(R (R Z1552 u96 96) u126 126),Z2655,(R Z3916 u124 124)⟩,⟨(R u82 Z914 82),(R (R Z1903 u69 69) u97 97),(R (R Z3092 u59 59) u64 64),(R Z4013 u124 124)⟩,⟨(R u82 Z1109 82),(R u34 Z2132 34),Z3543,Z4121⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1393 u95 95) u123 123),(R u63 Z2392 63),Z3813⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R u34 Z1726 34),Z2736,(R Z3935 u76 76)⟩,⟨(R u67 Z960 67),(R u98 Z1948 98),Z3321,Z4034⟩,⟨(R (R Z1179 u95 95) u119 119),Z2185,Z3595,(R (R Z4139 u112 112) u124 124)⟩⟩,⟨⟨Z336,Z1447,Z2511,Z3864⟩,⟨(R Z750 u31 31),(R u67 Z1781 67),(R u128 (R u120 Z2899 120) 128),Z3955⟩,⟨(R u82 Z1007 82),Z2016,Z3417,(R Z4056 u112 112)⟩,⟨(R Z1229 u96 96),Z2228,Z3642,(R Z4160 u124 124)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1499 u95 95) u125 125),Z2597,Z3896⟩,⟨Z795,(R u98 Z1827 98),(R (R Z2960 u123 123) u125 125),(R Z3975 u79 79)⟩,⟨Z1064,Z2088,Z3489,Z4103⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z2302 u61 61),Z3706,(R (R Z1282 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1344,Z2345,Z3774⟩,⟨Z622,(R u32 Z1623 32),(R u120 Z2679 120),(R Z3920 u76 76)⟩,⟨Z924,(R u34 Z1911 34),Z3194,Z4020⟩,⟨Z1126,(R u98 Z2145 98),Z3559,Z4125⟩⟩,⟨⟨Z300,(R u32 Z1399 32),(R u63 Z2399 63),Z3830⟩,⟨Z695,(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),(R Z3940 u79 79)⟩,⟨Z970,Z1962,Z3327,Z4040⟩,⟨(R u32 Z1184 32),(R Z2196 u59 59),Z3615,Z4143⟩⟩,⟨⟨Z377,Z1464,(R (R Z2537 u81 81) u97 97),Z3874⟩,⟨(R u32 Z780 32),(R u67 Z1791 67),(R u128 (R u120 Z2905 120) 128),(R Z3960 u126 126)⟩,⟨Z1023,(R Z2034 u56 56),Z3437,Z4060⟩,⟨Z1242,Z2235,Z3665,Z1242⟩⟩,⟨⟨(R Z484 u2 2),(R u32 Z1503 32),(R (R Z2615 u55 55) u59 59),Z3901⟩,⟨(R (R (R (R Z828 u76 76) u79 79) u96 96) u112 112),Z1852,Z2965,(R (R Z3980 u79 79) u126 126)⟩,⟨Z1076,Z2096,Z3496,Z4107⟩,⟨(R u18 Z1290 18),(R (R Z2323 u111 111) u125 125),Z3722,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z1364 u31 31) u59 59),Z2364,Z3794⟩,⟨Z632,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2707,(R Z3926 u76 76)⟩,⟨(R Z940 u3 3),(R u34 Z1918 34),(R (R Z3198 u61 61) u64 64),(R Z4025 u112 112)⟩,⟨Z1135,(R u98 Z2154 98),Z3574,Z4130⟩⟩,⟨⟨Z310,Z1404,Z2450,Z3840⟩,⟨Z719,Z1751,Z2762,Z3945⟩,⟨(R u18 Z981 18),(R Z1983 u55 55),Z3337,Z4044⟩,⟨(R u32 Z1199 32),(R (R Z2217 u111 111) u123 123),Z3619,(R Z4149 u124 124)⟩⟩,⟨⟨Z402,(R Z1472 u61 61),(R u34 (R u18 Z2557 18) 34),Z3880⟩,⟨Z784,(R u34 Z1802 34),Z2922,(R Z3965 u79 79)⟩,⟨Z1038,Z2064,Z3458,Z4081⟩,⟨Z1251,Z2242,Z3686,Z1251⟩⟩,⟨⟨Z519,(R u32 Z1512 32),Z2623,Z3907⟩,⟨(R u18 (R u1 Z840 1) 18),Z1875,Z2972,Z3989⟩,⟨(R u18 Z1083 18),(R (R Z2115 u73 73) u97 97),Z3505,(R Z4112 u124 124)⟩,⟨(R u18 Z1302 18),(R (R Z2328 u111 111) u125 125),Z3737,(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z1389 u95 95) u123 123),(R (R Z2381 u112 112) u126 126),Z3803⟩,⟨Z643,(R u34 (R u1 Z1669 1) 34),(R (R Z2724 u55 55) u61 61),(R (R Z3931 u76 76) u112 112)⟩,⟨Z950,(R u98 Z1937 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4029⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2163 98),Z3582,(R Z4134 u112 112)⟩⟩,⟨⟨Z320,(R u32 Z1412 32),(R Z2460 u64 64),Z3858⟩,⟨Z735,Z1777,(R u120 Z2783 120),Z3951⟩,⟨(R u18 Z985 18),(R (R Z2009 u111 111) u119 119),Z3385,Z4051⟩,⟨(R u120 Z1215 120),(R (R Z2221 u111 111) u123 123),Z3635,Z4153⟩⟩,⟨⟨(R u1 Z411 1),Z1490,(R u98 (R u82 Z2583 82) 98),Z3884⟩,⟨Z788,(R u34 Z1813 34),(R (R Z2938 u59 59) u61 61),(R Z3971 u79 79)⟩,⟨Z1048,Z2076,Z3464,Z4093⟩,⟨Z1262,Z2283,Z3696,Z1262⟩⟩,⟨⟨Z531,(R u32 Z1516 32),(R (R Z2642 u119 119) u123 123),Z3911⟩,⟨(R u82 Z907 82),Z1886,Z2990,(R Z3999 u112 112)⟩,⟨(R u18 Z1094 18),(R u34 Z2125 34),Z3525,Z4116⟩,⟨(R u82 Z1316 82),Z2332,Z3758,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u82 Z1332 82),Z2342,Z3764⟩,⟨Z590,(R u32 Z1617 32),Z2656,(R Z3917 u126 126)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1905,(R (R Z3093 u59 59) u64 64),(R Z4015 u126 126)⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),Z3546,(R Z4122 u124 124)⟩⟩,⟨⟨Z287,Z1394,(R u63 Z2394 63),Z3816⟩,⟨Z671,(R u34 (R Z1729 u2 2) 34),Z2745,(R Z3937 u76 76)⟩,⟨Z961,(R u98 Z1949 98),Z3323,Z4036⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2191 u59 59),Z3596,(R (R Z4140 u112 112) u126 126)⟩⟩,⟨⟨(R u67 Z345 67),Z1452,Z2512,Z3866⟩,⟨Z777,(R u67 Z1782 67),(R u128 (R u120 Z2900 120) 128),Z3956⟩,⟨(R u82 Z1010 82),Z2020,Z3424,Z4057⟩,⟨Z1235,Z2229,Z3644,(R Z4161 u126 126)⟩⟩,⟨⟨(R u1 Z423 1),Z1500,Z2598,(R Z3897 u79 79)⟩,⟨(R u32 Z796 32),(R u98 Z1828 98),(R (R Z2961 u123 123) u125 125),(R Z3976 u79 79)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2089,Z3491,Z4104⟩,⟨(R (R Z1285 u73 73) u81 81),Z2307,Z3716,(R (R Z1285 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1349,Z2351,Z3787⟩,⟨Z628,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u120 Z2680 120),(R Z3922 u76 76)⟩,⟨Z926,(R u34 Z1912 34),Z3195,Z4022⟩,⟨Z1129,(R u98 Z2148 98),Z3560,Z4126⟩⟩,⟨⟨Z302,(R u32 Z1400 32),(R u63 Z2401 63),Z3833⟩,⟨Z700,(R u98 Z1740 98),(R (R Z2752 u119 119) u125 125),Z3941⟩,⟨(R u18 Z971 18),Z1965,Z3328,(R Z4041 u112 112)⟩,⟨(R u32 Z1187 32),Z2198,Z3616,Z4144⟩⟩,⟨⟨Z379,(R (R Z1469 u31 31) u61 61),(R (R Z2538 u81 81) u97 97),Z3875⟩,⟨Z781,(R u67 Z1792 67),(R u120 (R Z2908 u119 119) 120),(R Z3961 u79 79)⟩,⟨Z1025,(R u120 Z2040 120),Z3439,(R Z4063 u124 124)⟩,⟨Z1245,Z2236,Z3670,Z1245⟩⟩,⟨⟨Z512,(R u32 Z1504 32),(R (R Z2616 u55 55) u59 59),Z3902⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,Z2966,Z3981⟩,⟨(R u18 Z1077 18),Z2102,Z3498,Z4108⟩,⟨(R u18 Z1293 18),(R Z2324 u111 111),Z3724,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z1366 u31 31) u59 59),(R (R Z2376 u112 112) u126 126),Z3799⟩,⟨Z633,(R u34 (R u1 Z1663 1) 34),Z2719,(R Z3928 u76 76)⟩,⟨(R Z941 u3 3),(R u34 Z1922 34),(R (R Z3199 u61 61) u64 64),Z4026⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),Z3575,(R Z4131 u124 124)⟩⟩,⟨⟨Z314,(R u32 Z1406 32),(R Z2456 u64 64),Z3841⟩,⟨Z720,Z1754,(R Z2776 u56 56),Z3947⟩,⟨(R u18 Z982 18),(R Z1984 u55 55),Z3339,Z4045⟩,⟨(R Z1205 u56 56),(R Z2218 u111 111),Z3620,(R Z4150 u124 124)⟩⟩,⟨⟨Z403,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨(R u32 Z785 32),(R u34 Z1810 34),(R (R Z2933 u59 59) u61 61),(R Z3967 u79 79)⟩,⟨Z1039,Z2067,Z3460,Z4083⟩,⟨Z1256,Z2243,Z3688,Z1256⟩⟩,⟨⟨Z522,(R u32 Z1513 32),Z2630,Z3908⟩,⟨(R u18 Z891 18),Z1877,Z2977,Z3993⟩,⟨(R u18 Z1087 18),Z2117,Z3517,(R Z4113 u126 126)⟩,⟨(R u18 Z1303 18),Z2329,Z3739,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1390 u95 95) u123 123),(R u63 Z2385 63),Z3805⟩,⟨Z654,(R u34 Z1714 34),(R Z2725 u61 61),(R Z3932 u76 76)⟩,⟨(R u67 Z951 67),(R u98 Z1938 98),Z3317,Z4031⟩,⟨(R Z1176 u95 95),Z2170,Z3589,(R Z4135 u112 112)⟩⟩,⟨⟨(R Z323 u3 3),(R u32 Z1413 32),(R Z2461 u64 64),Z3860⟩,⟨(R Z747 u31 31),Z1778,(R Z2804 u126 126),(R Z3952 u112 112)⟩,⟨(R u82 Z997 82),(R (R Z2010 u111 111) u119 119),Z3395,Z4053⟩,⟨(R u120 Z1218 120),(R (R Z2222 u111 111) u123 123),Z3637,Z4155⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3885⟩,⟨Z790,(R u34 Z1815 34),Z2946,(R (R Z3972 u79 79) u112 112)⟩,⟨Z1051,Z2080,Z3465,Z4097⟩,⟨Z1265,(R Z2297 u61 61),Z3697,Z1265⟩⟩,⟨⟨(R Z536 u3 3),Z1520,(R (R Z2645 u119 119) u123 123),Z3912⟩,⟨(R u82 Z909 82),Z1892,Z3001,Z4005⟩,⟨(R u82 Z1103 82),(R u34 Z2126 34),Z3536,Z4117⟩,⟨(R u82 Z1319 82),Z2333,Z3759,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1337,Z2343,Z3765⟩,⟨Z618,(R u32 Z1618 32),(R Z2670 u56 56),(R Z3918 u76 76)⟩,⟨Z917,(R u34 Z1906 34),(R (R Z3094 u59 59) u64 64),Z4017⟩,⟨(R u82 Z1114 82),(R u34 Z2135 34),Z3547,(R Z4123 u126 126)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u32 Z1395 32),(R u63 Z2396 63),Z3817⟩,⟨Z674,(R u98 Z1735 98),(R (R Z2747 u119 119) u125 125),(R (R Z3938 u76 76) u124 124)⟩,⟨(R u67 Z962 67),Z1958,Z3324,Z4038⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2193 u59 59),Z3613,Z4141⟩⟩,⟨⟨Z353,Z1453,Z2513,Z3868⟩,⟨Z778,Z1789,(R u128 (R u120 Z2902 120) 128),Z3958⟩,⟨(R u82 Z1011 82),Z2026,Z3432,Z4058⟩,⟨Z1236,Z2230,Z3651,(R Z4165 u124 124)⟩⟩,⟨⟨(R u1 Z424 1),(R u32 Z1501 32),Z2604,Z3898⟩,⟨(R u32 Z797 32),(R u98 Z1836 98),(R Z2963 u125 125),(R Z3978 u79 79)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2091,Z3493,(R Z4105 u112 112)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2311,Z3718,(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1355,Z2354,Z3789⟩,⟨Z630,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2697 u124 124),(R Z3923 u76 76)⟩,⟨Z935,(R u34 Z1916 34),Z3196,Z4023⟩,⟨Z1130,(R u98 Z2151 98),Z3561,Z4127⟩⟩,⟨⟨Z308,(R u32 Z1401 32),(R u63 Z2402 63),Z3835⟩,⟨Z705,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2753,Z3943⟩,⟨(R u18 Z972 18),(R Z1979 u55 55),Z3333,Z4042⟩,⟨(R u32 Z1190 32),Z2200,Z3617,Z4147⟩⟩,⟨⟨Z400,(R (R Z1470 u31 31) u61 61),(R (R Z2539 u81 81) u97 97),Z3876⟩,⟨Z782,(R u34 Z1800 34),Z2912,(R Z3963 u79 79)⟩,⟨Z1027,(R u120 Z2043 120),Z3445,(R Z4064 u126 126)⟩,⟨Z1247,Z2240,Z3680,Z1247⟩⟩,⟨⟨Z513,Z1509,(R (R Z2619 u55 55) u59 59),Z3904⟩,⟨(R u18 (R u1 Z836 1) 18),Z1868,Z2968,Z3983⟩,⟨(R u18 Z1081 18),(R (R Z2112 u73 73) u97 97),Z3500,Z4109⟩,⟨(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3733,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z1367 u31 31) u59 59),(R (R Z2378 u112 112) u126 126),Z3800⟩,⟨Z634,(R u34 (R u1 Z1666 1) 34),(R (R Z2721 u55 55) u61 61),(R Z3929 u76 76)⟩,⟨Z948,(R u98 Z1932 98),(R (R Z3200 u61 61) u64 64),Z4027⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2158 98),Z3578,(R Z4132 u126 126)⟩⟩,⟨⟨Z315,(R u32 Z1407 32),(R Z2458 u64 64),Z3848⟩,⟨Z722,Z1763,(R Z2779 u56 56),Z3949⟩,⟨(R u18 Z983 18),(R (R Z2005 u111 111) u119 119),Z3341,(R Z4048 u124 124)⟩,⟨(R u120 Z1212 120),(R (R Z2219 u111 111) u123 123),Z3632,(R Z4151 u126 126)⟩⟩,⟨⟨Z404,Z1478,(R u34 (R u18 Z2561 18) 34),Z3882⟩,⟨Z786,(R u34 Z1811 34),(R (R Z2934 u59 59) u61 61),(R Z3969 u79 79)⟩,⟨Z1044,Z2070,Z3462,(R Z4085 u112 112)⟩,⟨Z1259,(R (R (R Z2275 u76 76) u112 112) u124 124),Z3691,Z1259⟩⟩,⟨⟨Z524,(R u32 Z1514 32),Z2636,(R Z3909 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1880,Z2978,Z3995⟩,⟨(R u18 Z1088 18),(R u34 Z2119 34),Z3521,Z4114⟩,⟨(R u18 Z1305 18),Z2330,Z3745,(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z1391 u123 123),(R u63 Z2388 63),Z3806⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R u34 Z1719 34),(R (R Z2726 u55 55) u61 61),(R Z3933 u76 76)⟩,⟨Z952,(R u98 Z1942 98),Z3318,(R Z4032 u124 124)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2172,Z3591,(R Z4136 u112 112)⟩⟩,⟨⟨(R u67 Z332 67),Z1418,Z2488,Z3861⟩,⟨(R Z748 u31 31),(R u67 Z1779 67),(R u128 (R u120 Z2896 120) 128),Z3953⟩,⟨(R u82 Z998 82),Z2011,Z3397,Z4054⟩,⟨(R u120 Z1224 120),Z2223,Z3639,(R Z4156 u124 124)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3886⟩,⟨(R u32 Z791 32),Z1824,Z2958,(R Z3973 u79 79)⟩,⟨Z1053,Z2083,Z3467,(R Z4099 u124 124)⟩,⟨Z1268,(R Z2299 u61 61),Z3703,Z1268⟩⟩,⟨⟨(R u67 Z558 67),Z1532,(R (R Z2646 u119 119) u123 123),Z3913⟩,⟨(R u82 Z910 82),(R (R Z1900 u69 69) u97 97),(R (R Z3017 u124 124) u126 126),Z4007⟩,⟨(R u82 Z1107 82),(R u34 Z2128 34),Z3539,Z4118⟩,⟨(R u82 Z1323 82),Z2335,Z3760,(R u82 Z1323 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
