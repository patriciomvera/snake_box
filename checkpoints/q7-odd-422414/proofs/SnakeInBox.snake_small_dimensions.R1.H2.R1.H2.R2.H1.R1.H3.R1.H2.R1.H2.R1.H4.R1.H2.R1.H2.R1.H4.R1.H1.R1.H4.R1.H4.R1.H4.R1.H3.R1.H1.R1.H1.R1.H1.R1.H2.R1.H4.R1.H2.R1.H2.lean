import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 155655) (lf 12282380454) (lf 106994141352965631956762658) (lf 95667175669776)) (node (lf 116560313417877) (lf 5973352521) (lf 1657386792527921232) (lf 13825064995)) (node (lf 1302673) (lf 7583965261) (lf 3211543) (lf 15369683030)) (node (lf 1417261) (lf 8120901717) (lf 3342675) (lf 1417261))) (node (node (lf 109962438312073) (lf 1414163272303001642) (lf 1612345848116297798) (lf 95667712540696)) (node (lf 100066162573463) (lf 58829979639883) (lf 2007157) (lf 126455514972206)) (node (lf 1876141) (lf 102158438020455122562727954) (lf 3211559) (lf 15705350250)) (node (lf 25841409253391) (lf 12765570287405265141786) (lf 3162467) (lf 25841409253391))) (node (node (lf 1171471) (lf 811075) (lf 66528037642313) (lf 95667980976156)) (node (lf 50029859659795) (lf 6241787981) (lf 1693419987324829752) (lf 12214796342)) (node (lf 100067236446375) (lf 7852433429) (lf 3359031) (lf 16241328242)) (node (lf 1466419) (lf 761941) (lf 3408241) (lf 1466419))) (node (node (lf 113811198828687) (lf 47834057990151) (lf 129758144315562) (lf 100066161770526)) (node (lf 10478164998020038606860) (lf 12322848423588720623630) (lf 3326211) (lf 15435874371)) (node (lf 58827026571307) (lf 12617996333166656798742) (lf 3195205) (lf 58827026571307)) (node (lf 3825639475) (lf 6376087631) (lf 3219847) (lf 3825639475)))) (node (node (node (lf 2617319431) (lf 31339772813337) (lf 133056343867619) (lf 113259361976336)) (node (lf 30238650343447) (lf 5973286921) (lf 13577312604388730732592) (lf 15435874339)) (node (lf 1253521) (lf 7583965201) (lf 3490077) (lf 133055269191766)) (node (lf 4094042157) (lf 5973286937) (lf 3539287) (lf 4094042157))) (node (node (lf 1269903) (lf 12550815914) (lf 128108608643271) (lf 113259898847256)) (node (lf 1253401) (lf 120410416455883) (lf 7852679221) (lf 11677925422)) (node (lf 30239724216359) (lf 133605361377491) (lf 3309867) (lf 16242221170)) (node (lf 1360112928808026126) (lf 120960977617050) (lf 3424615) (lf 1360112928808026126))) (node (node (lf 43433863553039) (lf 1679561) (lf 128108541542600) (lf 113260167282716)) (node (lf 102815008792731) (lf 14027432139) (lf 7315628093) (lf 119859250413626)) (node (lf 3288670247) (lf 14295916693) (lf 3522871) (lf 3288670247)) (node (lf 32439284424723) (lf 761885) (lf 3539313) (lf 32439284424723))) (node (node (lf 10035389090457605750792) (lf 98531217785703672605851654) (lf 62129722712141) (lf 117658348077086)) (node (lf 1288081172555055126) (lf 114912858267791) (lf 3482023) (lf 983107)) (node (lf 10994736874783114616866) (lf 119311441649815) (lf 3211591) (lf 10994736874783114616866)) (node (lf 7852236853) (lf 6375989279) (lf 3506557) (lf 7852236853)))) (node (node (node (lf 2617434119) (lf 66524279119897) (lf 860261) (lf 126453501706256)) (node (lf 47830836371475) (lf 15638012103) (lf 1666395641519816754) (lf 983075)) (node (lf 417827) (lf 1728595) (lf 3473695) (lf 126458467762266)) (node (lf 90673421238059478307651596) (lf 119311441666201) (lf 3318163) (lf 90673421238059478307651596))) (node (node (lf 1663131) (lf 4094124085) (lf 127558852821158) (lf 15369175064)) (node (lf 10330573028832560988168) (lf 14698520779) (lf 134706483601589) (lf 117659958689846)) (node (lf 56628540203047) (lf 1744981) (lf 3408175) (lf 15435956326)) (node (lf 96218677297294) (lf 1810525) (lf 3359083) (lf 96218677297294))) (node (node (lf 9961593105863934074886) (lf 1876181) (lf 59930565173323) (lf 15369207836)) (node (lf 120409073885339) (lf 15906513101) (lf 208914457788476) (lf 128655343566906)) (node (lf 7046832169) (lf 16443482325) (lf 3391803) (lf 7046832169)) (node (lf 92487031319405306755432466) (lf 121510666338460) (lf 3473779) (lf 92487031319405306755432466))) (node (node (lf 1812127763) (lf 127008023109831) (lf 7584194605) (lf 126454441230366)) (node (lf 10671579279) (lf 114363102445710) (lf 3178761) (lf 15369617486)) (node (lf 129204361732267) (lf 118761685827734) (lf 3244363) (lf 129204361732267)) (node (lf 31339772796951) (lf 1585318752055656528) (lf 3441023) (lf 31339772796951)))) (node (node (node (lf 40133852274697) (lf 1531963) (lf 1908965) (lf 9664659472)) (node (lf 84023517546404981246148614) (lf 15638143177) (lf 134156727894226) (lf 117659421818926)) (node (lf 1417385) (lf 50033618214931) (lf 3195173) (lf 14630715482)) (node (lf 1433647) (lf 50033349713947) (lf 3473761) (lf 1433647))) (node (node (lf 1207006484530167821) (lf 11658617006051033448476) (lf 66528037642343) (lf 133051108442136)) (node (lf 32437673631771) (lf 15772377291) (lf 66527500640313) (lf 126456051843126)) (node (lf 88859811120682653817520134) (lf 6241853525) (lf 3178801) (lf 133056611369066)) (node (lf 62125695688721) (lf 6241869853) (lf 3539307) (lf 62125695688721))) (node (node (lf 113811198713999) (lf 56630151028807) (lf 1630361895557480490) (lf 133051376877596)) (node (lf 14698373275) (lf 44535523106831) (lf 3195139) (lf 13825065027)) (node (lf 15637749927) (lf 48934106587159) (lf 3309885) (lf 15637749927)) (node (lf 102266796671155) (lf 778327) (lf 3375481) (lf 102266796671155))) (node (node (lf 5570256915) (lf 1646665) (lf 130307430383788) (lf 10604183582)) (node (lf 10671595665) (lf 5436465225) (lf 3326221) (lf 133054732320846)) (node (lf 12550791339) (lf 5973401673) (lf 3490127) (lf 12550791339)) (node (lf 1396146674501828630) (lf 193520221225040) (lf 83572547584016) (lf 1396146674501828630))))) (node (node (node (node (lf 548871) (lf 12282380438) (lf 106994141370980030466244642) (lf 100065222246416)) (node (lf 1237015) (lf 7047094345) (lf 1657386792527921200) (lf 14362001443)) (node (lf 10537345169) (lf 62127843418129) (lf 3490073) (lf 126458199326806)) (node (lf 3288703019) (lf 5973385241) (lf 3359063) (lf 3288703019))) (node (node (lf 1269901) (lf 1414163272303001626) (lf 1612345848116297766) (lf 100065759117336)) (node (lf 117658348617879) (lf 12175256455500821782594) (lf 8121131123) (lf 128654538260526)) (node (lf 1876149) (lf 120410953392339) (lf 3309863) (lf 917605)) (node (lf 1360113478899417126) (lf 121510733373595) (lf 3309923) (lf 1360113478899417126))) (node (node (lf 17043571204103) (lf 598083) (lf 66528037642281) (lf 100066027552796)) (node (lf 50031738740763) (lf 7315529805) (lf 7852630109) (lf 12482797626)) (node (lf 126455515512999) (lf 14564368595) (lf 3408183) (lf 126455515512999)) (node (lf 32439284441139) (lf 6241820701) (lf 3457393) (lf 32439284441139))) (node (node (lf 1187857) (lf 56630151012359) (lf 129207784521898) (lf 102265185058846)) (node (lf 990878240020267148) (lf 12322848423588720590862) (lf 3350935) (lf 15704342595)) (node (lf 58827831877675) (lf 12617996332616565440534) (lf 3293509) (lf 58827831877675)) (node (lf 4094074931) (lf 6376087583) (lf 3375485) (lf 4094074931)))) (node (node (node (lf 1543626759) (lf 66524279136309) (lf 133056612303075) (lf 117657408552976)) (node (lf 47830836387863) (lf 99135754527527676485877768) (lf 1990771) (lf 15704342563)) (node (lf 86871888822416) (lf 114912858316945) (lf 3359007) (lf 14362280022)) (node (lf 7315267629) (lf 8120901657) (lf 3359067) (lf 7315267629))) (node (node (lf 1400975) (lf 12550815898) (lf 128108608413863) (lf 117657945423896)) (node (lf 48929945346057) (lf 129206509478091) (lf 8121131093) (lf 102266795671606)) (node (lf 56628003282983) (lf 119861130461395) (lf 3326251) (lf 983141)) (node (lf 11745444006) (lf 120960977551514) (lf 3457383) (lf 11745444006))) (node (node (lf 25840603750407) (lf 1745097) (lf 1049465172316979368) (lf 117658213859356)) (node (lf 120407194837147) (lf 14832738507) (lf 208914994790492) (lf 12483076154)) (node (lf 3825541159) (lf 14832836821) (lf 3309881) (lf 3825541159)) (node (lf 63225878470707) (lf 121510733455517) (lf 3359091) (lf 63225878470707))) (node (node (lf 936828446616682632) (lf 98531217821732469624815622) (lf 62129722712109) (lf 119857371365406)) (node (lf 1288081172555055118) (lf 114363102478534) (lf 3514795) (lf 117661569302606)) (node (lf 10994736881380184383522) (lf 118211661586583) (lf 3342663) (lf 10994736881380184383522)) (node (lf 12148170901) (lf 6376104025) (lf 3359103) (lf 12148170901)))) (node (node (node (lf 4764917767) (lf 66524279021593) (lf 893029) (lf 128652524994576)) (node (lf 30238650327047) (lf 13490512009) (lf 1666395641519685682) (lf 100067235512366)) (node (lf 811043) (lf 50033618231379) (lf 3490079) (lf 128657491050586)) (node (lf 15906218155) (lf 119311240331416) (lf 3375457) (lf 15906218155))) (node (node (lf 1663147) (lf 4094124077) (lf 127558852591782) (lf 126454038577176)) (node (lf 14563877013) (lf 129207314800843) (lf 134705476960436) (lf 119858981978166)) (node (lf 56628003266567) (lf 5973385299) (lf 3457327) (lf 133056342933606)) (node (lf 26941189365777) (lf 6241869909) (lf 3391851) (lf 26941189365777))) (node (node (lf 10671497359) (lf 125358554317000) (lf 1630362445917470794) (lf 126454307012636)) (node (lf 12550660251) (lf 15906611405) (lf 3129438) (lf 12483166266)) (node (lf 7046897705) (lf 16443416725) (lf 3473723) (lf 7046897705)) (node (lf 102816619602099) (lf 121510666272924) (lf 3539315) (lf 102816619602099))) (node (node (lf 3422740499) (lf 117661570236615) (lf 110016382146554406048989228) (lf 128653464518686)) (node (lf 10671546511) (lf 113813011087502) (lf 3211529) (lf 126457662455886)) (node (lf 12550774955) (lf 118211594469526) (lf 3342667) (lf 12550774955)) (node (lf 31339772698647) (lf 193520355475544) (lf 3473791) (lf 31339772698647)))) (node (node (node (lf 9740205152083657170950) (lf 33539064487963) (lf 1941733) (lf 85772107743256)) (node (lf 118208171548823) (lf 15638012041) (lf 134156727894194) (lf 119858445107246)) (node (lf 1482921) (lf 63228026183699) (lf 3227941) (lf 15435874405)) (node (lf 26941189349415) (lf 12765570287955625001034) (lf 3490145) (lf 26941189349415))) (node (node (lf 10537279629) (lf 581699) (lf 62129454243913) (lf 10201530392)) (node (lf 50029859676187) (lf 1679437) (lf 1693419988130267224) (lf 128655075131446)) (node (lf 100617059377319) (lf 7852466261) (lf 3244337) (lf 15704457322)) (node (lf 62125695672337) (lf 6241869909) (lf 3309933) (lf 62125695672337))) (node (node (lf 11745353871) (lf 43435608825863) (lf 129207851638955) (lf 10469965852)) (node (lf 51129237069837) (lf 43435743043599) (lf 3227907) (lf 14362001475)) (node (lf 127554691580040) (lf 48934106488855) (lf 3350935) (lf 127554691580040)) (node (lf 133053122248883) (lf 778319) (lf 3424633) (lf 133053122248883))) (node (node (lf 5570453523) (lf 5436416071) (lf 62129722695761) (lf 11677319203)) (node (lf 1302685) (lf 7583965263) (lf 3244303) (lf 13825409102)) (node (lf 129205167055019) (lf 8120901719) (lf 3539279) (lf 129205167055019)) (node (lf 1396146674501730326) (lf 1859683) (lf 85771570872336) (lf 1396146674501730326))))) (node (node (node (node (lf 1161964990027153414) (lf 12282282134) (lf 133606435250403) (lf 102264245534736)) (node (lf 17044108140563) (lf 5436416009) (lf 1657386792527724592) (lf 14630469667)) (node (lf 1286297) (lf 7583965257) (lf 3522841) (lf 128657222615126)) (node (lf 4094009387) (lf 66526426865689) (lf 3424599) (lf 4094009387))) (node (node (lf 1400973) (lf 1414163272302936090) (lf 1612345848116068390) (lf 102264782405656)) (node (lf 117659959230615) (lf 12175328513094859710530) (lf 66528306159669) (lf 11677859886)) (node (lf 125356406571176) (lf 133605092925651) (lf 3326247) (lf 1876080)) (node (lf 1360113478899417102) (lf 120960977617098) (lf 3342691) (lf 1360113478899417102))) (node (node (lf 25840603766799) (lf 630851) (lf 108807456308923179341512744) (lf 102265050841116)) (node (lf 10404369013426366930962) (lf 5436448781) (lf 7852630077) (lf 113262180548666)) (node (lf 126456052383911) (lf 14832804051) (lf 3424567) (lf 126456052383911)) (node (lf 63225610018867) (lf 761933) (lf 3482023) (lf 63225610018867))) (node (node (lf 44533509398543) (lf 56630687883271) (lf 1941613) (lf 10603749406)) (node (lf 1302559) (lf 12322848423038629232654) (lf 3416479) (lf 917571)) (node (lf 58827831894059) (lf 119311441748167) (lf 3342661) (lf 58827831894059)) (node (lf 4094107701) (lf 6376054863) (lf 3391869) (lf 4094107701)))) (node (node (node (lf 2617368583) (lf 66524279136297) (lf 1876069) (lf 119856431841296)) (node (lf 47832447000599) (lf 14027399367) (lf 64329148424243) (lf 917539)) (node (lf 319523) (lf 114912858284177) (lf 3408159) (lf 14630559834)) (node (lf 7315365933) (lf 66526426767385) (lf 3391835) (lf 7315365933))) (node (node (lf 1663119) (lf 12550750362) (lf 127008828350631) (lf 119856968712216)) (node (lf 10330573011789929414664) (lf 13893214411) (lf 8121131061) (lf 12214362166)) (node (lf 56628540153895) (lf 133055269994707) (lf 3457325) (lf 1876088)) (node (lf 11745443982) (lf 990912328639266970) (lf 3178857) (lf 11745443982))) (node (node (lf 43432789794823) (lf 1745101) (lf 128108407095464) (lf 119857237147676)) (node (lf 12550643867) (lf 15906480331) (lf 208914994790460) (lf 15369453626)) (node (lf 2751782921) (lf 16443449557) (lf 3326265) (lf 2751782921)) (node (lf 63225610002451) (lf 121510733389981) (lf 3391859) (lf 63225610002451))) (node (node (lf 1543675923) (lf 118211393167559) (lf 7315742765) (lf 10604027934)) (node (lf 1288081172555022350) (lf 936862535504150670) (lf 3547567) (lf 119860592590926)) (node (lf 102816082665643) (lf 118761685926086) (lf 3424585) (lf 102816082665643)) (node (lf 16443154611) (lf 6241853521) (lf 3383707) (lf 16443154611)))) (node (node (node (lf 4765048839) (lf 11511025036863824265240) (lf 958565) (lf 9664593936)) (node (lf 47830836371463) (lf 14564335817) (lf 1666395090623021106) (lf 11677491246)) (node (lf 434221) (lf 63228026200147) (lf 3522847) (lf 14630649946)) (node (lf 15906218125) (lf 1794139) (lf 3408225) (lf 15906218125))) (node (node (lf 909820593553129612) (lf 4094124061) (lf 127008761233574) (lf 128653061865496)) (node (lf 972861642219094152) (lf 14698537163) (lf 66528306077785) (lf 12214640694)) (node (lf 56628540137479) (lf 6241820755) (lf 3506479) (lf 15436021862)) (node (lf 62125695688749) (lf 6241869901) (lf 3441003) (lf 62125695688749))) (node (node (lf 11745239183) (lf 1630279) (lf 1630362445917470762) (lf 128653330300956)) (node (lf 14698143899) (lf 1695823) (lf 3162371) (lf 133053390143546)) (node (lf 7046766601) (lf 1761367) (lf 3506491) (lf 7046766601)) (node (lf 133602945179827) (lf 121510263619740) (lf 3309941) (lf 133602945179827))) (node (node (lf 5570224147) (lf 126457663258823) (lf 130307900154029) (lf 10604118046)) (node (lf 87421510402190) (lf 1712209) (lf 3227913) (lf 128656685744206)) (node (lf 129205167038635) (lf 1777753) (lf 3359055) (lf 129205167038635)) (node (lf 30239992635415) (lf 193520355475536) (lf 3506559) (lf 30239992635415)))) (node (node (node (lf 109961364504713) (lf 33539064422427) (lf 2007269) (lf 86871619387416)) (node (lf 118209782161559) (lf 1663051) (lf 134156727763122) (lf 11677769774)) (node (lf 1876137) (lf 102157552558725185994768402) (lf 3309861) (lf 15436914790)) (node (lf 26941189349391) (lf 12765570287955625000986) (lf 3514795) (lf 26941189349391))) (node (node (lf 11611021453) (lf 614467) (lf 62129454243881) (lf 86871887822876)) (node (lf 50031738724379) (lf 5436448843) (lf 1693419988130267192) (lf 12214730806)) (node (lf 127005875314855) (lf 7852499029) (lf 3162419) (lf 16241279088)) (node (lf 11215841098488869093392) (lf 6241869901) (lf 3285391) (lf 11215841098488869093392))) (node (node (lf 13892837519) (lf 56629748359175) (lf 129758144512202) (lf 10603487262)) (node (lf 51131384569883) (lf 12322848423588720623686) (lf 3260675) (lf 14630469699)) (node (lf 1400875) (lf 12617996333166656897094) (lf 3547567) (lf 1400875)) (node (lf 133053390684339) (lf 778271) (lf 3449251) (lf 133053390684339))) (node (node (lf 15944596496403) (lf 5973286983) (lf 62129722695729) (lf 12214255651)) (node (lf 10671562897) (lf 5436465169) (lf 3490065) (lf 119861129461846)) (node (lf 15772016811) (lf 5973401625) (lf 3162451) (lf 15772016811)) (node (lf 1396146124410372118) (lf 63229100089443) (lf 86871082516496) (lf 1396146124410372118))))) (node (node (node (node (lf 1006706695) (lf 100617260679318) (lf 128658297356515) (lf 9664225296)) (node (lf 17044108140551) (lf 7047159881) (lf 1657386792259289136) (lf 1876003)) (node (lf 1286289) (lf 62127843385361) (lf 3244315) (lf 14362214486)) (node (lf 7315234859) (lf 8120901705) (lf 3490135) (lf 7315234859))) (node (node (lf 1663117) (lf 1414162721943142426) (lf 1612345298024710182) (lf 10201096216)) (node (lf 117659959279767) (lf 12175328519691929477186) (lf 7852679253) (lf 133052584837166)) (node (lf 1368103) (lf 133605361361107) (lf 3162411) (lf 16241279077)) (node (lf 1360113478899384334) (lf 990912328639266970) (lf 3359079) (lf 1360113478899384334))) (node (node (lf 43432789811215) (lf 11953940565911115726914) (lf 108807751456828358694338600) (lf 10469531676)) (node (lf 10671595675) (lf 7315628109) (lf 7852499005) (lf 117660227125306)) (node (lf 126456052433063) (lf 16443416787) (lf 3473719) (lf 126456052433063)) (node (lf 63225878454323) (lf 6241755165) (lf 3506545) (lf 63225878454323))) (node (node (lf 10035389090457605750796) (lf 98530627489893313900199942) (lf 7584194667) (lf 113260301500446)) (node (lf 17044242358287) (lf 114912858300615) (lf 3449251) (lf 16241279043)) (node (lf 10994520702001000833058) (lf 119311441748119) (lf 3162439) (lf 10994520702001000833058)) (node (lf 7852204085) (lf 6376054815) (lf 3416479) (lf 7852204085)))) (node (node (node (lf 4764852231) (lf 66524279136281) (lf 827491) (lf 9664503824)) (node (lf 30238650327059) (lf 14564270279) (lf 1666395641519816786) (lf 16241279011)) (node (lf 352291) (lf 114912656949392) (lf 3440927) (lf 15369715802)) (node (lf 7315234829) (lf 119311441764505) (lf 3490139) (lf 7315234829))) (node (node (lf 1400987) (lf 102816283967642) (lf 127558852821190) (lf 10201374744)) (node (lf 10330573028832560988180) (lf 129207314784459) (lf 112434528969722038816768052) (lf 113261912113206)) (node (lf 30239724199943) (lf 133055538430163) (lf 3359023) (lf 128658296356966)) (node (lf 11745411214) (lf 120410617757850) (lf 3309929) (lf 11745411214))) (node (node (lf 43433863667727) (lf 1876173) (lf 1925227) (lf 10469810204)) (node (lf 14698127515) (lf 14832771277) (lf 208914994659388) (lf 126456320278586)) (node (lf 3825606697) (lf 14564368533) (lf 3359035) (lf 3825606697)) (node (lf 92487031301390908245950482) (lf 121510666338508) (lf 3424627) (lf 92487031301390908245950482))) (node (node (lf 1812111379) (lf 127008023060679) (lf 7584194637) (lf 15369224222)) (node (lf 10671579287) (lf 114363102478478) (lf 3383707) (lf 13825253454)) (node (lf 11745468587) (lf 118761685926038) (lf 3162443) (lf 11745468587)) (node (lf 1499191) (lf 1585318752055656528) (lf 3408255) (lf 1499191)))) (node (node (node (lf 22541666230281) (lf 11511308765289616048152) (lf 1876195) (lf 133050571571216)) (node (lf 47832447049751) (lf 15638077641) (lf 133605898215603) (lf 113261375242286)) (node (lf 10773348927599370633250) (lf 63228026216531) (lf 3178789) (lf 133055537627226)) (node (lf 129753983303820) (lf 51133398212635) (lf 3440993) (lf 129753983303820))) (node (node (lf 1207006483456327693) (lf 4094074909) (lf 1908841) (lf 10201464856)) (node (lf 1269787) (lf 15772278987) (lf 66528306077753) (lf 15369420854)) (node (lf 88859811084653856798556166) (lf 7852433491) (lf 3522863) (lf 15704391786)) (node (lf 62125695688745) (lf 761947) (lf 3457387) (lf 62125695688745))) (node (node (lf 13892722831) (lf 47834058006599) (lf 1630362445917274154) (lf 10469900316)) (node (lf 120409073901723) (lf 44535523139599) (lf 3187075) (lf 12483231802)) (node (lf 11342766217) (lf 48934106587207) (lf 3522875) (lf 11342766217)) (node (lf 133603213631667) (lf 778331) (lf 3252619) (lf 133603213631667))) (node (node (lf 3422773267) (lf 126458200129735) (lf 130307833233612) (lf 133051511095326)) (node (lf 10671595673) (lf 5436465229) (lf 3244301) (lf 13825343566)) (node (lf 15772000427) (lf 5973401685) (lf 3457359) (lf 15772000427)) (node (lf 1396146674501828646) (lf 193520355442768) (lf 3539327) (lf 1396146674501828646)))) (node (node (node (lf 109962438246537) (lf 32439015923739) (lf 1892455) (lf 10200834072)) (node (lf 118209782210711) (lf 58829979623499) (lf 133605831098546) (lf 15369355310)) (node (lf 1482925) (lf 102158438002440724053245970) (lf 3326245) (lf 15704342629)) (node (lf 26941189316623) (lf 12765570287955624935450) (lf 3539297) (lf 26941189316623))) (node (node (lf 11611119757) (lf 680003) (lf 66527500754985) (lf 10469269532)) (node (lf 32437673615379) (lf 6241755211) (lf 1693419988130136120) (lf 133053121708086)) (node (lf 127005875364007) (lf 6241820693) (lf 3309875) (lf 983152)) (node (lf 11216124826914660876304) (lf 6241869853) (lf 3375473) (lf 11216124826914660876304))) (node (node (lf 13892968591) (lf 56630687948871) (lf 129758144512170) (lf 95668115193886)) (node (lf 10478164998020038606868) (lf 100948774286038799349235726) (lf 3293443) (lf 1876035)) (node (lf 32438747504683) (lf 12617996333166656897046) (lf 3178821) (lf 32438747504683)) (node (lf 1482805) (lf 6376087639) (lf 3187075) (lf 1482805))) (node (node (lf 116560313385109) (lf 7047028807) (lf 62129454063665) (lf 12482723875)) (node (lf 1302681) (lf 62127843434513) (lf 3522833) (lf 14362124374)) (node (lf 15772115115) (lf 66526426882073) (lf 3277139) (lf 15772115115)) (node (lf 100617327796375) (lf 106993846205060452603936802) (lf 9663963152) (lf 100617327796375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb723a1c32906d9 0x1d1e17d874587b6 0xbba3a4c29504a5 0x6923a5c2f3051a) (w 0x17b42d3474d808a 0x142e2f6850a8e9f 0x10e43a8c38b0c65 0x1cfc1c586368ea7)) (q (w 0x1d5e18582ee8eab 0x1d4439a475980b2 0x1d6e2ee85da8ea3 0x10ba3aec2950725) (w 0xe44129475f880a 0x14be2f6852e8ec3 0x176e2ed85dd0b2d 0xf741fb476387ee))) (q (q (w 0x1d9e21c84ba8ecb 0x1da638880c30d9d 0x3b43b5c50b0b25 0x134a3b2c7650edb) (w 0x144c275876f8bea 0x134a3b9c0ed0ee3 0x17643bac4ef0bd6 0x1de62f685d88eef)) (q (w 0x134c2c985ed0bd5 0x153a3bec3f70ef7 0x1dfe2c9854f8bda 0x1e0639883090c21) (w 0x1e0e33a83090bf9 0x45c2b185910a39 0x1ddc25f4785848e 0x1e2627485aa8f0f)))) (q (q (q (w 0x1ddc3b3478b884e 0x1de63bc85408f1b 0x11323c7c2b30749 0xca41d2479182b2) (w 0x1e5616487488f27 0x17b42df479785e2 0x94a3cdc5eb0f33 0x14523cec30b061a)) (q (w 0x167427e451589da 0x68a3cfc5c709fb 0x14bc2df47a18262 0x1e960eb82288f47) (w 0x1e9e38a83b90cad 0x1ea629985c50a21 0x80a3d5c25505e1 0xc241fb47ad8106))) (q (q (w 0xf5c1ec86fc8f5f 0x1ece06180ea8f63 0x19aa3cbc79705e5 0x6923dac3d707ba) (w 0x9c438847b782ca 0x177c29e47b98dfa 0x45c0e785170a7b 0x1eee04f80f4839f)) (q (w 0xc941b7834d0931 0xa44215844a8f7b 0x12b411884cc8857 0x6dc22184828897) (w 0xa3414a83708f7f 0x12043cc85a68f83 0x119c21c84250b4f 0x6b401684608f33))))) (q (q (q (q (w 0x1f1604480ec8f87 0x1f1e2f285e70b29 0x16c34947c987ea 0x1f362ce859a8f97) (w 0x15e22bbc5c50aed 0xb8c29a85798b3a 0x139e27385448f9f 0x162a2a2c76b07e9)) (q (w 0x1f462c9858b8bda 0x15423e9c4eb0aa9 0x1f4c2c747d58bce 0x33406786c88fa7) (w 0x1f662c585e28faf 0x134a3edc27105d5 0xe3c3b045f18be2 0x1f7627485328ec3))) (q (q (w 0x1a623efc52f0bc5 0xf9c37547e187b2 0xf9433447e38cce 0x15023f1c7e307d2) (w 0x1de40fd45418bda 0x16162ee85848fcb 0x1f9e1b0850f8a1e 0x17ca2c1c5ed0b05)) (q (w 0x14ce26985330b8a 0x13b429b47e9834e 0x1fae0b781ac8a6f 0x13be277859307e9) (w 0x1fb6358837b0d81 0x144a3f7c5e70bc9 0x1c0409244eb89d6 0x1fce2af82468fe3)))) (q (q (q (w 0x138e08b84e30a3d 0x147e20b841d0935 0x1fd61d7836b05e5 0x1fde115802f0451) (w 0x139627285e5099d 0x164a3fcc77b07e9 0x1b1a3fdc1a70a5e 0x1f1c1fc47fd87b2)) (q (w 0x15d62f685748f8f 0x179c2c647ff8b26 0x200e13682f09003 0xbaa402c5770a21) (w 0x3b2403c2f1005a 0xad41d247e78fce 0x202e21c84249013 0x20361ec83dd0cd1))) (q (q (w 0x19ca407c3dd0ce1 0xf7433b881187fa 0x2060f580809027 0x126240ac3dd0cdd) (w 0x6b240bc417083a 0x206e02f881982f2 0x1b3c33880b90ca5 0x17d62ce85f4903b)) (q (w 0x74c11445138a26 0xa54164830e903f 0x170a410c2f105e6 0xdec354482389d2) (w 0xb4423c48258d32 0x93418748278836 0x128c25f48298496 0x16c62f685b09057)))))) (q (q (q (q (q (w 0x20b611a81650449 0x173a417c7a30905 0x17b42e545cf8bba 0x174e27685d28b97) (w 0x17b635981310e21 0xbc2418c5cb0b7d 0x15042f1483385ea 0x20de2ef84d4906b)) (q (w 0x20e608b80050a2e 0xe2c25f483b82c2 0x20fe2518678907b 0x6a22e6c5e70b99) (w 0x3fc314484182ca 0x135c26a80049087 0x135e146827689ab 0x1702422c38b07f1))) (q (q (w 0x124a2e0c4d10fde 0x1de426048478946 0x135c177484983f6 0xd141ea44d785e6) (w 0x1b5c0b286a89097 0x213e1ed86f8909b 0x1bea428c3db0d5d 0xf6c376485387b6)) (q (w 0x13b42ab485587ae 0x155e25184ce89db 0x20f242bc2b308b9 0x4c4213483d841e) (w 0x102620b840890b3 0x88c42dc54f0bc5 0x217e1e484ca90bb 0x118a274c4e90a8d)))) (q (q (q (w 0x218601785478062 0xbca431c4650999 0xb423148658566 0xf6437548678056) (w 0xf6c3d882b310d3 0xc240dc848690d7 0x21be21c84c090db 0x21c61ed83dd0ccd)) (q (w 0x692439c7b50566 0xf7433048758082 0x21e60e5849490ef 0x145a434c3db10d1) (w 0x21ee08b857d0bbe 0x19ca43ec3dd0cbd 0x17142db487f87ba 0x13a627485aa8b6f))) (q (q (w 0x8822d5c5e70b65 0x1e8c0d245b389da 0x220602e88508f47 0x1b22441c3db0d89) (w 0xf5c388488587ae 0x22261eb8712910f 0x210a445c3db0de5 0x210e429820f07b6)) (q (w 0x157c2bec5df0af9 0x15be2ef856e911b 0x223e12382a30abe 0x1342448c2b3075d) (w 0xca41d7489388ce 0x225e2338484912b 0x69a2d4c5dd0b51 0x9c4179482f905e))))) (q (q (q (q (w 0x226e01482ee9133 0xbba44ec34b04a5 0x174c24a489f80c2 0x174e0fe83fd0a92) (w 0x81a450c2cb0751 0x1f7c26842078382 0x1f7e0b28467034a 0x157a451c06105e5)) (q (w 0x20de1238005106e 0x22960e181c91071 0x229e37e80bd0c95 0x1bd2203c417080d) (w 0xf6c34b48a987b6 0xf4412683d29157 0xf4e01882f287a3 0x8aa2e3c59d0b8d))) (q (q (w 0xca41b748ad83ae 0x22c61a88498915f 0xbaa459c3270752 0x11430148b58566) (w 0x1dac1f948b78d26 0xeba45dc0e91173 0x22c07448a19142 0x10b420448bd87ce)) (q (w 0x23062f3850c917f 0xfca461c4a30f0d 0x20042f748c58ef6 0x2326269839b118f) (w 0x2c2465c3d7076e 0x10ca00bc0170426 0xe92466c297051a 0x114a467c3a90062)))) (q (q (q (w 0xa4c01048d188ce 0x234e06180e88043 0x234c2c6c8c10b19 0x20da460c0c3073e) (w 0xe7a189c3190626 0x8a218cc2a10176 0x1dac1fb422983da 0x235e05c80e891ab)) (q (w 0x10e41c587630981 0x236613883728ec7 0x226a46dc3b7073d 0x1f441f9489b8062) (w 0x144c07547d1873a 0x156c2b9451389a6 0x237600282a509c2 0x126a2cdc5c70b35))) (q (q (w 0xc1424045c783ae 0x1dc407448df8876 0x238602387728ee3 0xfda471c2fb0901) (w 0xe2c1f948e585f2 0x23a61d888c491cf 0x1dca475c0c30ee1 0x17d42c348ed8082)) (q (w 0xfca2fac36109a6 0x23be2f285e70b2a 0x2312478c5ef09a5 0xedc46248f38792) (w 0x17942f385ee91eb 0x17be26585e589a6 0x3d22b2c565048d 0x17cc26948f780ba))))))) (q (q (q (q (q (q (w 0x169e2d384208be7 0x1fe2277c4ef0bd5 0x16742c345eb876e 0x17d604b85f48b0f) (w 0x134c11384ed0bed 0x15262ae854891f3 0x23ee26981f90bee 0x88a47ec77b07dd)) (q (w 0x9d41b648ff846a 0x240e17d83f49203 0x126424f81ed0965 0x241e13b82ea920b) (w 0x8022f3c5e711e1 0x101448249098286 0x1f263e484d09217 0x170c2e2859907ed))) (q (q (w 0x25c07445c38902 0x1e6e3cd84d2921b 0x91c2d085df0abd 0x243e21c84208abf) (w 0x2446231802f0755 0x10ba47ec2fb11f9 0x245621b891384e6 0x1e4621787910869)) (q (w 0x8942a8c5e70aa1 0x23d61eb88f48bcf 0x91a113c0c3044d 0xabc1d245638ac6) (w 0x245e1f184d2855f 0xfba2edc5db0975 0x223412349198986 0x163e2ce858e911b)))) (q (q (q (w 0x7e248dc0d9075d 0x1544111491d812e 0xedc27789168aa3 0x134c463839c89df) (w 0x245e138836c918f 0xb8a48fc03308b9 0x1064215492184aa 0x12ce20e84b28857)) (q (w 0x1132224c4190891 0x106c23c444d8832 0x11de20d847688f3 0x11120b4c10f02d1) (w 0x8ec13544458822 0xa9e11e82a684d7 0xa8a152c23d0549 0x43c0b542a3847a))) (q (q (w 0x111e208844682d7 0x742257c415095d 0x104c23941d18222 0xc8611f832088e7) (w 0xc7a18ec23f0639 0x43c0b3431f847e 0x4e6086813882cf 0x9a209bc10d026d)) (q (w 0x8ec13342698476 0x1006089840084cf 0x100a1ffc11307fd 0xf743e244038226) (w 0x21de44088768f8b 0x236a440c3e311a5 0x210c43848d387ae 0x73e08881ce9087))))) (q (q (q (q (w 0x20ea46dc23d11b9 0x8fc189483b821e 0x1f461eb87d08627 0x12277c3dd09dd) (w 0x138400244df89be 0x136626c800489c3 0x1226dc4db0009 0x145c08b400589ba)) (q (w 0x145e28c811689bb 0x45a28cc51b022d 0x14b40c841178a3a 0x91e2b082468323) (w 0x134a145c56d0515 0x177414544d38bee 0x6462e281908517 0x1422281c59d0a05))) (q (q (w 0x157427f45098b3a 0x14162ae850489ff 0x159a28dc5df0b41 0x177c293451d8bbe) (w 0x13662f084d88a4f 0x91a28bc5e10a2d 0x175c27a42478bc2 0x136e2eb84da89eb)) (q (w 0x1228cc5d70a31 0x164426f40058b7a 0x14b62c8856289bf 0x149227cc55b09f1) (w 0x156c29545258ab6 0x15362ad854c8a57 0x1002270c55b09c1 0x9041ff44018482)))) (q (q (q (w 0x100e120840287ff 0xffa200c40f0801 0x103c20143ff881e 0x102e20b840a8807) (w 0x2432215c1590855 0xf8c460455b87ce 0x15861f385f48abb 0xe841b180e705c9)) (q (w 0x17cc40085850aee 0x23fa2b1c8f10be2 0xa844644567817a 0x16463cd84848adb) (w 0x14fa2cec58d01d5 0xaa4483453f89be 0x16f61a288b08b43 0x171624d8347093d))) (q (q (w 0x17ca2ebc0eb0cbd 0x1a8c35288d10b6e 0x25404884e08bbb 0xe7a2f0c0ed0bbf) (w 0xefc05e84d10fb2 0x1e6c24045f5846a 0xc661df83188bef 0x16021dfc4b30939)) (q (w 0x49c219479b89c2 0x164623385908fb3 0x22c605b83110751 0x64c23c48c186be) (w 0x117446ec4631193 0x245c173840911ff 0x20c1b842e786da 0x24360e087ac920f)))))) (q (q (q (q (q (w 0x16ea491c52d0b5d 0x6360c684730a5a 0x215a239c0470a25 0xacc1d5451388ca) (w 0x249606b83aa8b77 0x1eae1b080410f55 0x233a493c0310751 0x11bc3c249298646)) (q (w 0x119c240492b88e2 0x13842b58268925b 0x23fe15988fe925f 0x9aa498c31106dd) (w 0x223418f49338ad2 0x2236007826a863f 0x10dc49ac1270861 0xb742b4888c926f))) (q (q (w 0xe1c1f6824705c2 0x121c0a784bc9273 0x119c265493b8886 0x19040828620927b) (w 0xfd41fb83b90716 0x1aa417d876f0f9a 0x2506197836c927f 0x1fe249fc93f0d49)) (q (w 0xb724a1c6a505f6 0x1172446c2e1111a 0xafc16e4945880a 0x2c27049478582) (w 0x624266494985c6 0x112c0b3494b890a 0x253e17d877c929b 0x254e41289518d4a)))) (q (q (q (w 0x1244247807b0639 0x255e06783aa92ab 0xfda4acc2a705b9 0xa744ab495b85f6) (w 0x1a5434e893912bb 0x24e61d8838106aa 0x1a8c4afc2b912ad 0x1a6c1d8893907fa)) (q (w 0x25541e48641078a 0x17c43b785cf0af2 0xf1425187f30afa 0xe1c1aa86950d3a) (w 0x9541b849398702 0x114a4b0c42112ab 0x254a4b1c2c7057e 0x1aa44a8893f1272))) (q (q (w 0x254619488ce9273 0x254c4a889390d4d 0x24e649f869b0762 0x24f2477c8ef099d) (w 0x33c44a493d8946 0x24e649c8942927f 0xb82040c0810169 0xa442184943853a)) (q (w 0xf241f94951886a 0x25962a280e892a7 0x8b24b3c0cd0459 0x11bc240496982ea) (w 0x92c137894092d7 0x25be041893092db 0x1dca4b8c29d0755 0x75c10049738106))))) (q (q (q (q (w 0x25de1e483f492eb 0xf361e683cb04a5 0x117423182d31191 0x25642b787f29193) (w 0xf14491844692b3 0xfdc0a882870782 0x1f34240848507ea 0x111e2f9876f1046)) (q (w 0x1f261e482350f91 0x2482491c1410861 0x248607a83710082 0x1d223cac3430f29) (w 0xe923a4c34b059e 0x2ac0764979865a 0xac44ab497b80d2 0x1374293816692fb))) (q (q (w 0x17c42e7848e92ff 0x260e05b87709303 0x10024c2c0f90c01 0xb3c12949878abe) (w 0x262e17d892c9313 0x100a4c6c0d70459 0xcac24c455f8abe 0x2646073839c931f)) (q (w 0x264e201851b09b9 0x23fc464824d12f1 0x2656138842e92f3 0x175a4cbc3430f1d) (w 0xc441d780b701aa 0xbbc12a804106ba 0xff421045d785d6 0x15c179499984aa)))) (q (q (q (w 0x267617a87f89337 0x15be3f9856f0549 0xd1e1a883470f1d 0x267e3ed802d05e1) (w 0xacc4bc49a184e2 0x268e2cd848492f3 0x12a625481c50921 0xd7c1ae801304d1)) (q (w 0x118c01582ee934b 0xd2c4cb49a7856e 0x26a615a87da932f 0x108a4d5c2470ad1) (w 0x3b2096c43f025a 0x1754257443f812e 0x3c13444af8a5a 0xb2e165889c8bab))) (q (q (w 0x12ba4d6c4370865 0xbba0f4c1e90676 0x180402b84af856e 0x26be1fa82f50612) (w 0x7a626881e90995 0x1a9449c89af0d2d 0x20944ce89a0935f 0x26ba4d8c9390d2e)) (q (w 0x42430049af8ef6 0x1dd42df84810612 0x18844d786a308ce 0x26c435084390716) (w 0x180635486a5118a 0x201a310c2ab0ead 0x237c44746a984da 0xff42f985dd1046)))))))) (q (q (q (q (q (q (q (w 0x119c49c86950d3a 0x1dca2eec6a30d4a 0x17c42c283610baa 0x15943f9851d0bbe) (w 0xf141e083ed060a 0x177e1bd83f68bab 0x94a3abc2b312ad 0x24a44d0829712fa)) (q (w 0x102c2ee86a1132a 0xf041d8869f0eae 0x1a6c1e48641078a 0x24e434b8601076e) (w 0x17541fb469f8d4e 0x180433d86950d3a 0x20943ba85931272 0x1a7c34c87570bba))) (q (q (w 0xec449c86970d4a 0xedc34d83c50782 0x1a9c30083c90c82 0x1ebc1bd84468bab) (w 0x119c3ba85930612 0x1a5434e86a50bba 0x1a7c34c89850d46 0xec406583ab0566)) (q (w 0x197c49c86970d36 0xf2432086a70baa 0x18041db83c1078a 0xec41948808888f) (w 0x1a6c22389390d2e 0x175a223c601076e 0x161c1fb82f5056a 0x1dd43b7859309d6)))) (q (q (q (w 0x24e434b84470d32 0x209430083b70d36 0xd0c1974447888e 0x10bc14c87908bab) (w 0x176e2ed83f68baf 0xd7a2eec2d104a5 0xc5c1ae4601862e 0x1a5e23285ee8cf7)) (q (w 0x80234ec7d30449 0x1ddc260469f8382 0x14f629e81d08d43 0x7ea18cc59d0631) (w 0x268c3d7459d8a92 0xf2447746a38612 0x12b4255892a8d4b 0x1dde05e839c8eaf))) (q (q (w 0x11e2412c4050f21 0x3d2447c4b3023e 0x3543fac2b50fea 0xf5c1ec86b30d62) (w 0x8b2494c87710a2 0x118435d493982f2 0x1af24bec46508ce 0x40430149858372)) (q (w 0x26c6014822c935f 0x188a4d9c1e5022d 0x26d607f86c10716 0x1a8a4dbc09b0c45) (w 0x261435e897d136a 0x14c016802b0c06 0x5ec117487790ee 0x26d607d864292fb))))) (q (q (q (q (w 0x23d23e5c8770f95 0x32c35948778716 0xe2c4db40cb8c86 0x118a4dbc6c10fda) (w 0x8d426849b9880a 0x26f60ae81ac9377 0x32e1e483b70195 0x26fe22084431255)) (q (w 0x1a4c4e0c02f0359 0x270e4d787cb130a 0x8dc35f8315137d 0x1d5c35c84cf128a) (w 0x121c23284410872 0x1ad433e86ad090a 0x121c22188970d76 0x166441186c11386))) (q (q (w 0xe7c14e85950fde 0x2dc06a86b3073a 0xc241fa85930b16 0x26d406589af0d7a) (w 0xf5c06a86b28197 0x97435c40cb8196 0x95403e882509be 0x9e400c828b015a)) (q (w 0x1afc4df86bb022e 0x12b423384710eae 0x1a9426884ab0946 0x1ad433e86ad0d6e) (w 0x5c2ca87ef0b2e 0xc241fc859f0a0a 0x3ec32183c90d7a 0x180c04180ff0c46)))) (q (q (q (w 0x3d44db86c10202 0x225a00bc7cb0196 0x5e435d8693130a 0x5a00cc22d02fe) (w 0x208c00c86ab046a 0x1af418483f90b32 0x190c1e481010c06 0x32c07a89b701f6)) (q (w 0x231200bc9290f96 0x2fc27040198716 0x2b606084de80fb 0x1262065c2ab0eb1) (w 0xd212ec34d0686 0x101412e403582fa 0x141602f82f28517 0xb822cbc08b0fcd))) (q (q (w 0x101446e46a58ffe 0x12d42654759928a 0x1f9e05e882c8f97 0x237605d83e301d5) (w 0x24a643e81270361 0x2034138802905e5 0x70442e498590e2 0x119442ec49d09a2)) (q (w 0x109a173c46105ce 0x153c3a7882d1252 0x224c2de85e31026 0x8d4173887f080e) (w 0xba406c802f0cc6 0xdb431e880f04aa 0xd441e680b7130a 0xe941d783b10696)))))) (q (q (q (q (q (w 0x1ed412983230cea 0xad440a880d10e2 0xc2c18687b510e2 0x216c44942e790e2) (w 0xbba174c235105a 0xb9c438874f80ae 0x203e1d787b485cf 0xb9a3f2c7e510dd)) (q (w 0xb9e3da8871056a 0xbcc3a48029074d 0xdb41d3c2b505d6 0x1ed4438880d102a) (w 0xc243e3889290b7 0x226c167830e8f8f 0x216c13682e7101e 0x21c4404880d10e2))) (q (q (w 0x21c43da82b50f6a 0x216e0e58490901f 0x10e424788310901 0x1f1a418c679107e) (w 0x20c23e3c2350792 0x204c33a830908ce 0x203c18883290cee 0x17f43da880d10fe)) (q (w 0xb444d3480f85ce 0x205413682531027 0x21cc438845d101a 0x20c441388b49063) (w 0x102422e84630326 0x21c440683290646 0xdb2418c8730f6a 0x21be3c788b50e92)))) (q (q (q (w 0x1024232823510b9 0x36423184610cc6 0xb3c1298347005e 0x21cc1d780b70762) (w 0x21bc13683cd0c7a 0x1ed4438878f101a 0x20c41d7889b102a 0x1ed4438880f10e6)) (q (w 0x11942424347883e 0x102c29784610b7e 0x19d44ca81b9034e 0x21c415a87b4901f) (w 0xb4c1e683d49063 0x21bc23083ab0646 0x205446684350816 0x1ed44c288950fb6))) (q (q (w 0x9c441882f30056 0x21c41a38671101a 0x94c14b880e90bb 0x1f6c17a83ab059e) (w 0x225413882f30082 0x261417385fd102a 0x17c43e802b0f6a 0x2034138883105e6)) (q (w 0x49c43883470ce2 0xe9c48b42cf90ba 0x9c4167832305cf 0x203440a83470ce2) (w 0x2122167c7b510e2 0x10bc21a8437024e 0xe9e2748426868f 0x13a60ae85370349))))) (q (q (q (q (w 0x1e8e44b81650f45 0x6b2167c3dd059d 0x17541b847b58066 0xeac1a28988901b) (w 0x2056146880f875e 0x127c24c81ed03b1 0xbc43ca83709063 0x212623684cc8f2b)) (q (w 0xdcc1b7828f04e9 0x2176194849e84eb 0xca424c81ed093d 0x7b40ec849e83db) (w 0xc2437b486f8652 0xb3c02d81ae90e3 0x215406a82ce90e7 0x3ec3e3864890fb))) (q (q (w 0x210c41547c787b6 0x10b4203482b90a6 0x20aa43fc86f0e86 0x224a415c8530716) (w 0x72c11a81fd106a 0x21fc07d884f0c92 0x1bdc3e3837507d6 0x21541ec86eb0c12)) (q (w 0x20c439812703de 0x21f4167805b01ea 0x40445483db0d8a 0x5f40d643eb859e) (w 0xb3c02d83eb0f8f 0x1eea1f5c87d1272 0xfac428887d00b6 0xf641ed86eb059e)))) (q (q (q (w 0x203e380880e87d7 0x18407a836b075d 0xa3440782b51146 0xf6415a88a3113e) (w 0xb3c06a82cf07d6 0x1844e080f4901f 0x7f241ac2cf07d6 0x1c5c0e583fd074e)) (q (w 0x101c08d81d9093e 0x1ee4138836b028a 0xcc38988a304aa 0x6b4364812702fa) (w 0x20c030881b035e 0x1bf441a809f0d66 0xfac1eb880f07b2 0x5640a043a7859e))) (q (q (w 0x1f921f5c42f086a 0x1c5438c820f0716 0x118416983d48e2f 0x203e13884348fcb) (w 0xbba41ac255084d 0x94a40ac2f3102a 0x9c41f5487384de 0x46c0ee820290ff)) (q (w 0x1c5244fc2050286 0x68c080860d0372 0x1a6c16785530fba 0x59441683d7074e) (w 0xf5c34d80b70e26 0x10e438c4553874e 0xfec23287150b4e 0x154c2d3c46308c2))))))) (q (q (q (q (q (q (w 0xbd412a87b90262 0xbc1aa889b05e6 0x31c326869b0062 0xe9c06a83d70d92) (w 0x169a451c2cf01a6 0x49c10245a785ea 0x9543dc85a70aa6 0xbc1aa889b05e6)) (q (w 0x1b24063864d0062 0x35445186b301a6 0x31e1eb82cf01de 0xfe644b859b07f1) (w 0x1c5a2a9c1b90c09 0xe9c34d862d0262 0x3d404d808307ae 0x99a2cdc2cf018e))) (q (q (w 0x1fd22d3c23b1356 0x166c38bc2cf018e 0xb3c06387bb002e 0x1ee62e684928b37) (w 0x18323fac5370345 0xf5c34d48a387ae 0x24a60e581f68d37 0x105c20c89950e39)) (q (w 0x228c0dc8896930b 0x16c42df82cf0202 0x8b4442816508b2 0xcc17882f5053a) (w 0xfac15b888907f6 0x9c416780c70f76 0x1c5c4438899074e 0xe9c34d40c78b36)))) (q (q (q (w 0x2362063c717018e 0x166e13888990f2a 0xd961a183650f2d 0xbba34dc3d70e29) (w 0x103c41c42ad855a 0x31c34d47958482 0xf6c37840c78e2e 0xb3c43e80f48d37)) (q (w 0x9bc3a14717818e 0xd4425f825306ea 0x7e40e0849d0942 0x20c34d88531086) (w 0x22841d4809f10a2 0x1c5c07780c710aa 0x16d42a4875b059e 0xfec20384590b72))) (q (q (w 0x86414e809f10de 0x22a41d388ab02ca 0x1c5c07783af0572 0x12fe0638855059e) (w 0x195a2dac3db0c51 0x176441545b9846a 0x72c42181f90a82 0x214404184bf109e)) (q (w 0x1c5c04d85b5013e 0x220a25fc0c7059e 0xebc01984bf045a 0xb3c38b80ef10aa) (w 0x4c42e944bf818e 0x15041f5888a8a83 0x8b40bf88a90816 0x20c1d388ab0382))))) (q (q (q (q (w 0xb3c04f885101de 0x213c38b836b0622 0x31c42a84bf0652 0x1c5c16780ef0456) (w 0x150c2e6884681df 0x20c429884303f2 0x3bc44181cb0622 0x27c4288329109e)) (q (w 0x215425f82cf0e2e 0xf6c37b40c7818e 0x12fe262822081df 0x8d407d83db0c91) (w 0x5741164541859e 0x16d646483aa8a87 0x18222e9c37512a9 0x15043ef469b87b6))) (q (q (w 0x1f94454822d1106 0x6e4015804101f6 0xe9c45580530d36 0x215407883ab0762) (w 0xdc2029c2cf005a 0x14c077454184de 0xb407883af0646 0x14e16780c710aa)) (q (w 0x1aa2077c39306dd 0x174029469b8f82 0x1f82029c2cf018e 0x167a063c053074e) (w 0xb44422846109d2 0xbbc3a5830f0e16 0xf243ef870510d6 0x3fc325862b046a)))) (q (q (q (w 0x14c43482cf01f6 0x31c0dc806307b2 0x18e02987fd0612 0x3d4168c0ff0149) (w 0x14c3d882cf01ae 0xd14456832c874f 0x13a615a891b0756 0xb3c03180d7074e)) (q (w 0x17402987b110d2 0x18e0298869059e 0x182a1d3c86b1029 0xb3c03186a98202) (w 0x13a2031c3d900a6 0x21a407f80a501ae 0x35c031804101ea 0x29602987b1059e))) (q (q (w 0x170207ac1b90d51 0xec42338897046a 0x1ec443482b50756 0x31c07a80a50ffa) (w 0x182c18480fb0c96 0xb3c02983d90202 0x2941d38704814b 0xf6438087b110d2)) (q (w 0x354031804100a6 0x18e02982cf0f62 0x21d2052c8c91221 0x49c34f40c782ba) (w 0x14dc27681a30442 0xb3e1a2832c81eb 0x18c02983d90e0d 0x70c118822080a7)))))) (q (q (q (q (q (w 0x81e093820680c7 0x4e2196c4670999 0x12421d3c4d90a42 0xb3423144e987fa) (w 0x13c2fe45c188be 0x114304469f8092 0x6a234fc69f0cce 0xbec2e146a98a66)) (q (w 0x1c0602787728b87 0xfda38bc1310fd1 0x195a352c2fb0d4a 0x2e432447b191e6) (w 0x195a3e0c6c50cce 0x1f7e36986750172 0x1a7a3f0c2fb05c1 0x16cc26947e580d6))) (q (q (w 0x59c26f85288b67 0x1fa6366812482cf 0x8b43fec0290359 0x19bc092816d1057) (w 0x20e6337812482db 0x10c2421c95104e5 0xbf44384845880a 0x196c1c5861a909f)) (q (w 0x1c641c5862c90a3 0x2156184876290a7 0x21a627185a50801 0x1f42435c2a105b9) (w 0xcbc0774871876e 0x1932077c249049a 0x1be243ac3b70792 0x128c30b487d8946)))) (q (q (q (w 0x22161fe86b89107 0x1a8a443c4670ce5 0x47c0b648898716 0x247c22f416d8232) (w 0xa24004801a9117 0x228e017822a8013 0x1152454c4390905 0x19aa455c8f10b56)) (q (w 0x3441d448ad8542 0x17de23385f69223 0x115248fc2990899 0xedc335495582ca) (w 0xa64147875e9313 0xaac40989449357 0x38c31e42ab880a 0x119423c85f5032a))) (q (q (w 0xaac15b87588beb 0x241415c832a8557 0x1014337824b04de 0x5b40eb89228657) (w 0x20e422685f50cc6 0x94c2e285bd08be 0x17d6202866f0b82 0xd4c2fa811908f1)) (q (w 0x9cc19284990962 0xae433583e10062 0x117c2e0832b04a6 0x1014337829d0066) (w 0x1d62195c2ab0cce 0x7541014353849a 0x12c608d844d1246 0x126c0ec813d0409))))) (q (q (q (q (w 0xdac25884b31072 0x5fc1398353120a 0x64c155866f02fa 0x10141958463128a) (w 0x14cc3f281a884e7 0x219c0be80250cbe 0xa34195846302ba 0x9bc15587e30526)) (q (w 0x10141398951024e 0x1134124875884e7 0x101421a81590066 0x12ca146c2730ebe) (w 0x762155c49b0b8a 0x5b608f813f02da 0x17f434f81b9105d 0x10dc43382b700d6))) (q (q (w 0x9cc21a81270ebe 0xa3422f846508c6 0x126c0b6865f080a 0x92c14b829b0966) (w 0x1d7c21a8159089a 0x65408f867504e6 0xa3422f85c108f2 0xacc177416d880a)) (q (w 0xff43c585f284e7 0xa6e14b844c851b 0xcae1bd837d0c75 0x1c2c1a9c38b0c55) (w 0xdf4375432b8656 0xa4448044b18c52 0x1e2421145c586da 0xac0d545d18ba2)))) (q (q (q (w 0x197e0ee82008beb 0x1874337c38b0cf1 0x1f8e01787fc8f17 0x17f431e830912ed) (w 0x1f0a409c109020a 0x17d40d747c382fa 0x20be0b686768beb 0x1eea4bbc159035d)) (q (w 0x16c40c49af81a6 0xec41d48874936b 0x1af417d86ae9383 0x271605c86429387) (w 0xd4a4e3c04f0d5d 0x534004435386f6 0x5361ef86008013 0x10fa1f1c3e30f65))) (q (q (w 0xf6c2e1443f87ce 0x180608987948b87 0xc7a3cac8171209 0x8f42b7431f847e) (w 0x59e08781668adf 0x24aa2d0c2490b41 0x10444df47b38826 0x1d5e2098756920b)) (q (w 0x17822cbc3e70b2d 0xfa42b143e787ce 0x17861ed895a8ac7 0x1f821efc3df0cf5) (w 0xf6c481467b87b6 0x1a961ed86a48fc3 0x15b247ec3db11f9 0x3fc409456d87c2))))))))) (q (q (q (q (q (q (q (q (w 0x136c27d80509027 0x24ae1d883a89207 0x19224adc3fd0845 0x6ba4dfc5fb05fa) (w 0x254422649c9824e 0x170423c49518862 0x10e43a049cb88be 0x10e439d49cd8e66)) (q (w 0x1cb409249cf8e5e 0x210e421843493a3 0x1a8a26bc2b709ad 0x128c38446a388ce) (w 0x2756150845893a7 0x1e1240fc8a3103d 0x27410147858426 0xaac09e84069147))) (q (q (w 0x25d60eb897513af 0x18f2247c317091d 0x128c39449d9820e 0x277609289db8e5a) (w 0x4923cfc79f00d1 0x74c09249df882e 0x278e251873c93c3 0x19da4f2c4a30d81)) (q (w 0x10e425e49e7907e 0x5ee0bd882a93d3 0x13824f5c3290931 0x3441d549ed810e) (w 0x27c615b846293df 0x246a4f9c13d0811 0x5e44b349f58572 0x27de17d867492cf)))) (q (q (q (w 0xdbc1b9828f1139 0x27e60dc85fc913b 0x2782495c3111255 0x27ee1018205027a) (w 0x155a421c13d1085 0x97c33345578bca 0x27f625681168bcb 0x133a4ffc5931025)) (q (w 0x178c1c388e30eae 0x28063ba88fd0b7e 0x280e33b816d0ce5 0x2252502c1cb03f1) (w 0x492503c02f0066 0x1c8409246318c62 0x282e37881249413 0x283637981310d5d))) (q (q (w 0xf8c507c0b90c99 0x30c5074a1181d6 0x49c0ae81aa941f 0x25c044862a9427) (w 0x1aac0b286ba942b 0x14c00c8638942f 0x2f4061863c8033 0x286e05d86449433)) (q (w 0x2854311808b0d61 0x287638e8124942b 0x134a50fc29d08ad 0x22741d447f58fea) (w 0x1d0a44ec3291142 0x1712148c2910532 0x16f43a18429056a 0x225414882530596))))) (q (q (q (q (w 0xa4619483a91142 0xa663f0804f0ed9 0x128427184710999 0xfec201849b0b4a) (w 0x17160b482208853 0x10540a581e7022d 0x288e02780ec9443 0x1e92512c46712a9)) (q (w 0x1a741cf47a582e6 0x289e02280ea8d3b 0x182a514c0530ee9 0x6e417a86eb0e9e) (w 0x10e4241848111c6 0xa7451485bf0e0e 0x114422e87048e9f 0x114614e83fb08ca))) (q (q (w 0xbec37585a111fd 0x264a2d0c70705ea 0x62c4c9c4a3095a 0x14b2515c4cf09a2) (w 0xacc37e4a2d8782 0x133c255831e945f 0x4241954a318aae 0x28c4262878d1467)) (q (w 0xedc46588d300f2 0xc2422886fd0c16 0x120c18283010b42 0x1c141fd86ff090e) (w 0x17cc411870b0872 0x23c43f7876f0b1e 0x11463838053083e 0x157a262c30112d5)))) (q (q (q (w 0x12f41c083870946 0x414195455f8982 0x168424084c30f1a 0xedc1e486fd0c96) (w 0x1c141fd86831456 0x157c0a788f10fde 0x1d6c2f98823098a 0x1c1c21c80530be2)) (q (w 0x1b6c37f841f0e16 0xe1c29645a188a2 0x45c4c9878d0702 0x53c2d081e50312) (w 0x1d6c22884c50abe 0x1b6c2f985f11046 0x1c1c21c86830dfe 0x274a228c0530e16))) (q (q (w 0x13022d0c4a10b8e 0xc24305870b1466 0x287a4b5c0530bee 0x6b4177899382ba) (w 0x15c1784a1f80b2 0x66c21282551457 0x287c34c874f08ae 0x16dc375860b0906)) (q (w 0xbec18488230f12 0x14c2fb85f305ea 0x1c2c21c845108ce 0x287c30544518e0e) (w 0x28c6184874f8dd6 0x234c5174a3585ea 0xf141e08564945f 0x6040ae89ca946f)))))) (q (q (q (q (q (w 0x28ee2e282211473 0x8a251ec16b0345 0x171c0eb82ab02fe 0x171e1c388e48453) (w 0x222a472c3c51459 0x47c4e54a2d88ca 0x70411081d902ba 0x4fc2fa4a3f8936)) (q (w 0x290e22887031483 0x261a522c5a30801 0xa0c160833d0946 0x225c44984cd0906) (w 0x12b4434428388ce 0x3409c433d8946 0x261a434c1a3034a 0x24dc0d14987860a))) (q (q (w 0x157c1808488926f 0x10c44bb8950948f 0x291c237855e92ef 0x1f2e3e583ee88df) (w 0x1c24214823309c5 0x7dc49481c10386 0x10dc2218431024e 0x1a0c1ff846f0b4a)) (q (w 0x134c2a4870307f6 0x28a42df85d90bc6 0x1bfc22887070e16 0x28c2523c0530db6) (w 0x119c44b82f505f6 0x16dc52186b1148e 0x1c1c51485bf0be6 0xcf434b4a3180a6)))) (q (q (q (w 0x21a40ae815f08be 0x110422188e50a4a 0x11bc52385a30b4a 0xfec341870507fe) (w 0x16fc2ec85f30fba 0x1bfc228870b1452 0x1a6402987070db6 0x24dc241446f9462)) (q (w 0x1a64237846702ca 0xfec2f987dd1462 0x1c1c02984510e06 0x1222237ca290b7e) (w 0x133447284b7060a 0x1226119847109a2 0x1346106820b09c5 0x149609f886712ed))) (q (q (w 0x10c421b8a2d0905 0x112c3df84e28d2f 0x68c0ae845f08ca 0x149434c8697024e) (w 0x134435885f30fba 0xffc2d185a50912 0x1a0c37f86db0e0a 0x14c228870307f6)) (q (w 0x178c2df870b0e0e 0x17ba244c46f1452 0x12dc08b893791ca 0x120c18282330886) (w 0x119c44b82830896 0x16fc2f1846f0912 0x1a0c37f86db1452 0x1c2c383805308a2))))) (q (q (q (q (w 0x8b401882ee8507 0x68c0d3815d0082 0x10c40938a1f0d32 0xc2421b86eb0c16) (w 0x225c24182f505f6 0x17cc2df85370b6e 0xfec233877509a6 0x1c1c02984510e06)) (q (w 0x1a5a237c2830d8e 0x1c1c228870307f6 0x68c51c8a3c8913 0x16fc24481270a66) (w 0x169434c852b1452 0x11bc38283ff02f6 0x11441fd82830d8e 0x13142af428380a6))) (q (q (w 0xfbc25a85ee88df 0x110423e847f11ca 0x1b6c1ff85a308de 0x1c1c02984510dfe) (w 0x16fc2c982830e16 0x24da237ca290bb2 0x168c24d84410942 0x1c2420081c112d6)) (q (w 0x17d4093892903ee 0xfec37f86db0d8e 0x1c1c233870b08a2 0x14c23784d30a92) (w 0x28a42ec8a430d62 0x157e4b587068913 0x12240fb81c10fed 0x10c40938a430d62)))) (q (q (q (w 0x134c2a4855f086e 0x28a42ec846f00a6 0x10c6228870307f6 0xcf43058a330f0d) (w 0x10c434c81b50372 0x1bfc237855f0886 0x1c1c02984510d06 0x28a42ec82830e16)) (q (w 0x72c21489d28863 0x11c451d84cd0382 0x13b410584d10312 0x149436384d30d62) (w 0x1a0c37f819902f6 0x1c1c029870307f6 0x53c51485e30e16 0x14ac38282830862))) (q (q (w 0x10a622883ff0b4a 0x138c0f288631115 0x10a434c81b5067a 0x1bfc38283ff0b4a) (w 0x1c1c22883fb0d06 0x53c51485e30e16 0x28d2214c2830862 0x1c1c23385f71316)) (q (w 0x11be02985f30b6e 0x133447281891365 0x53c22084b70bde 0x17bc1f684ba8913) (w 0x11bc34c81b5067a 0x10a423384890bee 0x114434186ff0db6 0x16fc385870700a6))))))) (q (q (q (q (q (q (w 0x53c51485e30bb2 0x18aa141c2830862 0x28fc4e944298212 0x16ea218c6c70942) (w 0xf2437e864b01a2 0x182a228c3b1076e 0xbd418482f100b2 0x1c244e9885a896f)) (q (w 0x14ae068864a8a4b 0x31e23080c705dd 0x116c11680b7145d 0x104178455f853a) (w 0x49c21681a70b77 0x1d6c21884bc8c57 0x10c626985f109da 0xd23c3c8670f8d))) (q (q (w 0x33c15c80550076 0xedc1e486fd0c96 0xee1dc87f8806b 0x1faa3e3c0551031) (w 0x20f421447eb80aa 0x274c29285cb0bb2 0x19a2214c70b0506 0x1a7445380c301f2)) (q (w 0x23fc0ae829d0dfa 0x16406581ad0eb2 0x1392065c03500a6 0x23f44788431096a) (w 0x1c2c02980cb0dd6 0x1ac421480350432 0x41c32540f99482 0x12e45004431846a)))) (q (q (q (w 0x3e4375820d11fa 0x1b6c01a84310196 0x10a438580530d06 0x1baa01aca410d62) (w 0x225c17a82fb143e 0x119c2f988230b6e 0xd602980350e0a 0x22aa065c5b708a9)) (q (w 0x1c14415846702ba 0xa0c01a86c702f6 0x12dc375403580a6 0x121c48782fb04aa) (w 0x10e414188230f12 0x3e638580530be6 0x1c12214c3b707e9 0x182c18485910f0e))) (q (q (w 0x3e43818053006a 0x10c602f81ac806b 0x1ac40e0813f0401 0x23c42e685250922) (w 0x274c0bd86c7096f 0x14c14184050e12 0x1d3a01ac0350e16 0xbd417d83090b6e)) (q (w 0x1c1423385910be6 0x1c0a01ac053006a 0x12da01ac03501f2 0x1e1c202870913a6) (w 0x14c141817b0d8e 0x138451b40f98e16 0x19a43fc8093096f 0x1a0c37f86db00c2))))) (q (q (q (q (w 0x13842b5826a80c3 0x1bac171801309cb 0x7dc0fd807300c2 0x49c09f80410d62) (w 0x11040ae81ab035a 0x11bc22a847f0912 0x208c2bb85b70fde 0x134c2f988f10a92)) (q (w 0x1b6c07c870508ce 0x14c14186830dfe 0xd620f80350e16 0x1e2421181270be9) (w 0x10e402982830be6 0xd638580350e06 0x10bc03581090041 0xbd418484370c16))) (q (q (w 0x4640ca84850906 0x10422f89cb08ca 0x49c0d181a702ba 0x208c26985370d2e) (w 0x14c01a86990be6 0x1ecc1c083ee80c3 0x121c242893b0882 0x11942af80c681f3)) (q (w 0x114407c84cb05ea 0x134c29b86830db6 0x1fbc40085f31046 0x1dbc3e685f10eb6) (w 0x1c244e98491038a 0x23c42e685250d8e 0x1c2c01a869900a6 0xf0448240c78506)))) (q (q (q (w 0xbec243848501f2 0x1b6c0e280c70dd6 0x1d6c2f988230d06 0x12443b787cd0be2) (w 0x14c47885cd0e12 0x31e141870b13a6 0xedc26781e301f1 0x18ac43282f50dfa)) (q (w 0x17cc41186830db6 0x10b43b787cd0fde 0x80409381a70082 0x12440e080c70d62) (w 0xa0c47885cd0e12 0x17c43ad840513a6 0x14c26985370e16 0x19a207cc0350d32))) (q (q (w 0x13c305813f8202 0x69c07c86eb0092 0x31c3588201024e 0x1c244e984910382) (w 0x1c2c1418061080a 0x23c42e684d30a6e 0x18602980350d32 0x117415985eb0df9)) (q (w 0x112c27140c780a6 0x1f2c2288a370d8e 0x31c23284810882 0x1c2c34186ff0db6) (w 0x23c43f785f31046 0x31e029876f0f9a 0x31c07cc2f5134d 0xd434c81b5036e)))))) (q (q (q (q (q (w 0x19ec027813e818f 0x12041248914827f 0x11740c9846508f2 0xbec09f829d08c6) (w 0x15dc41180c70dd6 0x6e430580530be6 0x31e01a869900c2 0x7841c083870f65)) (q (w 0x4fe23e84bd0976 0xf040f1887b0639 0x4fc2f784cd076e 0x274c4c0849100f6) (w 0x6d406384050e12 0x1fbc3ad8061036e 0x1b6c47885f10b9a 0x14c14186830dfe))) (q (q (w 0x18601a86990e16 0x1d5c2d383810f19 0x13142438483060a 0xe1c2d3407b8872) (w 0x12fc46f40c78702 0x126c2d386c70382 0x12844e984ab0b42 0x1ec0cd80c70f1a)) (q (w 0x14c34186ff0db6 0x4cc3858439098a 0x1a6409886b10256 0xa7433d4195806a) (w 0x121c232819f08ba 0x108c0ca82fb11c6 0x208c2bb8789121e 0xa0c26985f309da)))) (q (q (q (w 0x10e401a869900a6 0x13442b241958e16 0x6560ca870288a3 0x10e424382fb00f5) (w 0xc1448c88de80f7 0x31c3c684ab0b4e 0x1b1c0f28220818f 0x4fc1c081d70f66)) (q (w 0x1d5c3c684bd0402 0x66c06388e304b2 0x4cc09586b100f6 0x243c21181270262) (w 0x1e243ad87cd098a 0x17c43b784ed1046 0x1bfc36d84d30be6 0x1a6402982830d06))) (q (q (w 0x10243858439006a 0x1860308703032a 0xbd417d889b0dd5 0xf2429586fc80f7) (w 0x1ec2fb87cb076e 0x1154363815d045a 0x16dc3f787cd144a 0x119c2f988f10ede)) (q (w 0x1a6438580530506 0x1843824035806a 0x11344894035806a 0xd601a870680c3) (w 0x22aa03dc0b90c95 0xbf43fc40c788ce 0x26f2095c64b0792 0x239408b41338082))))) (q (q (q (q (w 0x6561848428827f 0x14c18483c90ff1 0xa0e19588c48337 0x20da214c09309a9) (w 0xd04036800b0502 0xfcc1fa84cf058a 0x38406f80eb01d2 0x142427587cd0bc6)) (q (w 0xf2411185550a9e 0x1b61ee82350172 0xf7406183b712c9 0x3861dc877681bf) (w 0x1fe2162c1cb0aa1 0x4a40fb43418612 0x39c0fe445f841a 0x2fc26a446f8352))) (q (q (w 0x4bc09484dd0913 0x884031846f0466 0x13b42a4853711f2 0x209c4d3412f89a6) (w 0x10a60478428897f 0x133a284c38707dd 0x5942d94525876e 0x137428d83fe8a57)) (q (w 0xffc25284908a9f 0x137a252c5a3022e 0x285433445518096 0x157e0b282208aab) (w 0xa9c12c82f905b9 0x31a12cc5730aca 0x24343b842dd87fa 0x16ce02783e28b43)))) (q (q (q (w 0x8122e5c13b0cbd 0x6a407681270106 0x18ae25186588bd7 0x1bea0e8c53f03a1) (w 0xfcc1fa837b05fa 0x136c28380c48a7f 0x3b43d481a8818b 0x67c0d784468a0f)) (q (w 0x7420cfc041024e 0xbb20e8c11100ee 0x11d4230468384aa 0x1a5e43a87f888eb) (w 0x186234cc0450bf5 0x14fe29f83f306f6 0xf2432d89bf0bbd 0xbec30a453f8a7e))) (q (q (w 0x22ea2efc84f0c12 0xdec39f469d8176 0x1ac61fa83f30612 0x1bb2381c7010df5) (w 0xfcc1fb83b705fa 0x1d3e4e386608e17 0xd5450a808d0c39 0x1d660458a228eaf)) (q (w 0xd662c783590739 0x20da3d4c17f13e1 0xc6c19982bd0096 0x14541ce839f11ba) (w 0x134c46288010502 0x2ec1dc88f10ff2 0x1dbc1ac87708637 0xee434e4359918a)))))))) (q (q (q (q (q (q (q (w 0x1a7640b8728873b 0x1832394c99d00d5 0x2ec38a4819876e 0xf0c2b2484f8cae) (w 0x30c1ac43c3878e 0x7043d688d686b3 0x1eb609e865e878f 0x216e20a84110975)) (q (w 0x13da431c9f30cbd 0x25c35944f589ea 0x30441b44f78dfa 0x133c161818c90f7) (w 0xaf41cf418d8996 0xed447887f91002 0x229e17a89648587 0x1cea455c0c30d55))) (q (q (w 0x1f451b484d909a 0x26628080989177 0x1422280c1d51145 0x97c213450985f2) (w 0x1bd423386f6921b 0x24561db87129227 0x20921d6c3110759 0x59411348258492)) (q (w 0x2466098895a844f 0x19da49bc1050ca9 0x4ac305496b81fe 0x19ac0278a108257) (w 0x1b5a4bbc6c90dda 0x267636786d313d2 0x15161dc854511b9 0x19d20a0c14112a1)))) (q (q (q (w 0x69c07589b393f2 0x1c624e3c5370a2a 0x1b5c39d865b0fce 0x1df447989be8fcf) (w 0x237646e897693a7 0x27c636981650e6d 0x228a095c12b0dd5 0x198a040c09d0102)) (q (w 0x1b4a4f9c6c5009e 0x6e430445538aa6 0x237432249f98dee 0x182a508ca111403) (w 0x287e383864b0336 0x26fc46e85670cc5 0x13ac3e6897707ea 0x1a7c29885350faa))) (q (q (w 0x14c643a869f034e 0x183203dc07b0d8d 0x1c5246ec5fb0a8a 0x18722a2c6570a8a) (w 0x18a431686250b66 0x28be3928124945b 0x1bea518c7010ded 0x1832519c6290716)) (q (w 0xe9a51ac6050b66 0x121c0d38443021a 0x16cc38a43a78372 0x30c36b4a398da6) (w 0x1c3c0924a3b8e32 0x28fe1c586d6947b 0x214c5198a2d0b66 0x18641c585f8945b))))) (q (q (q (q (w 0xfcc1fa8a3305fa 0x145427f897a9487 0x26e40c9894492f7 0x292608385f8948f) (w 0x2802525c0450c09 0x1892500c66313e6 0x41c3064a3f947e 0x293e1e4865a949b)) (q (w 0x195a528c3c90c91 0xedc5214a538792 0x182c513866894ab 0x344075866a944f) (w 0x21dc33c4a57816e 0x1b5c05689fc90ef 0xf8c043867f0d86 0x27f620a80ed01d6))) (q (q (w 0xfd451982fb0ea9 0x296e3bd8a5987e6 0x1832141c8750505 0x69a024c6ed0092) (w 0x1c5430680490372 0x1bdc42a86f28093 0x297631486fb0c12 0x1dc4182804b1175)) (q (w 0x1a0437786f70ee6 0x16144604a5f8db2 0x230604585f10ee2 0x17c43b985850f55) (w 0x12ea530c08b0f57 0x17c43ad85ef08f6 0x1df417a87aa88f7 0x230647488c08f57)))) (q (q (q (w 0x1d9634f85df0ec9 0x245438a81b90d45 0x1832351c3b71032 0xdf446048e9808a) (w 0x298e38086ec9183 0x298a114c4050451 0x1eac045837d11ea 0x298e045837d1182)) (q (w 0x299609e80a30409 0xeac1d784971191 0x218e08d88629193 0x242c3de81ff10b9) (w 0xca440b840512a2 0x3a43b58a589217 0x299e1d280b70762 0x9d404182b91192))) (q (q (w 0xeba464c90b1212 0xd2c1ea4a6794ce 0x233c1ba8765020e 0x10b453387430562) (w 0x80c100849f0106 0x13c3e04a698652 0xf3428a80ed01d2 0x10cc52c826f0b3e)) (q (w 0x227414883b103fe 0x205c5338031119e 0x9743ca42918652 0x8144578373085a) (w 0xca453482910106 0x97612e83928523 0x299a464c3291191 0x1e5404188b30062)))))) (q (q (q (q (q (w 0xa46148840704ea 0x66401a83291192 0xd2459ca630152 0x281c4e548c994c6) (w 0x299a534c119080a 0x29a413a80830572 0xca41488a678652 0xa4605488b31192)) (q (w 0x11418481b90f45 0x20c453889a8f47 0xec405b8143040a 0xacc3c788951216) (w 0x9c417348a78652 0x1e542de880885cf 0x229c1738809880e 0x1182453c329102e))) (q (q (w 0x281c44d88b3904e 0xb9c40482b3112a 0xca440b88a70232 0x298c0cc8291006a) (w 0x164c3f087068523 0x1bac1db85b30a16 0x25da173c6fd0d8e 0x167c28a8a011102)) (q (w 0x1fa41db855c8dd7 0x1bac52c455d947a 0x6e451c46eb90ea 0x14540d386fd946a) (w 0x29741fb859f0a6e 0x25da404c69f0bbe 0x14542c58a111322 0x1bac52c859f0b26)))) (q (q (q (w 0x2954429458b90ea 0x3ac285859307ee 0x2dc083869f0bbe 0x37c42948a781c6) (w 0x177c3b288c9947e 0x1c2a375c6eb020e 0x290c52a881910a6 0x164c47387e68e17)) (q (w 0x21d4286850b0faa 0x30c1c587d08fcf 0x28f43f489d1076e 0x242e17189f891cf) (w 0x126c1b58825111d 0x106c20283250406 0x1a7c3b6870a904b 0x223e1018083020e))) (q (q (w 0x1a7c2ef890b034d 0x14dc2ba8255020e 0x9242cf85930f22 0x229c1d883cf14b2) (w 0x25440908127007e 0x75424b88e700fe 0x298c1738325111e 0x2a414883110b16)) (q (w 0x8142168372807f 0xf3c137825c879f 0x1bac041837306de 0xa4417380a9007e) (w 0x27f43c6403f94c6 0x53c36786d70da6 0x1240d388090186 0x14540938a2d01d6))))) (q (q (q (q (w 0x20c2cf82050a6e 0x604375869f0e16 0x2a42c588e7020e 0x97604186ea8093) (w 0x754024831104ea 0xb9c05481991212 0xfe01f8a630522 0x12624b836b0869)) (q (w 0x10d609e825d0409 0x14540d386fd13f1 0x1a7c385859f0a6e 0x49c188858b020e) (w 0x10d412e820504ea 0x2a4173803f04bb 0xfca01fc29114c6 0x89c30942e78d46))) (q (q (w 0x3b4022860d0c0a 0xb9c2cf851509da 0x1cec3d18618886b 0x10d451f838b0eaa) (w 0x235c42844358152 0x1f9c462858b947e 0x37c38946eb90ea 0x11440c46fd8da2)) (q (w 0x1f742c981a907ea 0x23a23f3c5110a16 0x5943f380ed1102 0x1a8c0dc83f88fcf) (w 0x1f9c51f86d30c0a 0xbd414d875f0dfa 0x8041388127100e 0xdb21fcc1991212)))) (q (q (q (w 0x20a4433875d092e 0x1a8e15b880705e6 0x214c3aa81950c31 0x12ba37ec0a90716) (w 0x5dc23a830f11da 0x9b41b58817024a 0x75421a82b70d46 0x20c05483f90382)) (q (w 0x298c148803f006a 0x12741a6891682ef 0xb241868253064a 0x9c402b889905e2) (w 0x245a186c41f130a 0x7fc0248433123e 0x65a024c271061a 0xcc013855d08ee))) (q (q (w 0xbc414e82b70592 0x1ca2186c05705e6 0x494083803d10ea 0xc341b58021102e) (w 0x12448481d500ae 0x2a40cc808302ee 0x298c148803f006a 0x1262eb83708043)) (q (w 0x23641388985092e 0x8140a18177883e 0x66401a80210406 0x1baa010c03f14c6) (w 0x1bf4173430d8152 0xd36148877b061f 0x18121fcc0410ed9 0x3a4022860d0186))))))) (q (q (q (q (q (q (w 0xdac1df443381da 0xadc25782f31052 0xefe041811b11da 0x9c400e844902b5) (w 0xefc0ff86a304da 0xd4010803f0152 0x41c34b401d94c6 0x56e02b84af05ea)) (q (w 0x7601f8291003a 0xe4c445849706dd 0xe4a1dfc829104e 0xdbc23c824d849a) (w 0x269c015849708c2 0x1a8c13683bf095e 0x74101815b056e 0x46401f82910152))) (q (q (w 0x7653180350042 0x56e08d89d70401 0x20c21a81070619 0x740ad81c10522) (w 0xc2c156426d8042 0xd343de805704a6 0x9b40bb869b080e 0x47401a801d02b6)) (q (w 0x76531803f0042 0x277a010c1d70fed 0x75c40f82ab0f4a 0x7201fc81f12ea) (w 0x2e4174401d8042 0x15c44c415b8792 0x3b446488d484db 0x22643ed804105ea)))) (q (q (q (w 0x1b432d4291856e 0x1b5c37486910e56 0xfdc17d8a50855b 0x13c35242e987e6) (w 0x9c44c280488617 0x1cec3d1873e8093 0x194a186c6d70c32 0xfda1a6c62b0ece)) (q (w 0xa4417a886507f2 0xa463b28271100e 0xae41d88957149d 0x1dec18486fd07ea) (w 0xa441c587550c32 0x257c38c42918152 0xefe1d883b7149e 0xa6437d82b704d9))) (q (q (w 0x1b12136c73f077e 0xfe651882fb14be 0xbd41fc82711455 0x1dec1c583f307ee) (w 0x266a136c29104da 0xa6c1784291856e 0x13c37d8271132a 0x66442685070082)) (q (w 0xfcc1fc83f6886b 0x26a44b643f98ef6 0x26542eb87910536 0xa6e20f8271130a) (w 0x10d414d838b07f1 0x9b42058951024e 0xe0c2b2426d8106 0x12c03e8301060a))))) (q (q (q (q (w 0x1dc42c983f5118a 0x1cfc3ba83bf0ee6 0x1b5c37486910e56 0x29615980a4877f) (w 0xe2c1fc80f90ef9 0x1cfa07cc409077e 0x1cd439d884d05ba 0x41c18743bf8e82)) (q (w 0xbc41b589c10752 0x10405b87cd061f 0x1dc43b782f50762 0xfe43be88c50ee6) (w 0x9b407c83bf0716 0xd400e81990106 0x9e4135426d94c6 0xeac32d856b079a))) (q (q (w 0x1c6405b80b900fa 0x16cc07582e3010e 0x164c28a857501da 0xc2c1fb829d0b3e) (w 0x1cb4374804f05f6 0x30c438426b8d22 0xd0c3ae88b50e32 0x2364138831106e2)) (q (w 0x107c054826b0df6 0x296404388ba84d7 0x14542c980ed01d6 0xbec171857b0aea) (w 0x9541388a33009e 0x9ac1ba838906e2 0x1ba4348872b0e7e 0x1fca135c0a90dae)))) (q (q (q (w 0x1bdc1e084d505f2 0xb04372868d0e46 0x1a0436c84b68617 0xc2c17d83050dde) (w 0xc2e3bd83f307ee 0xc2a21ac1071381 0xfe4185c085010e 0x9b4135838b07f3)) (q (w 0xcba135ca63006a 0xdc41a1875d116a 0x2a413588d904e2 0x9b45318035003a) (w 0x12620f804884d7 0xbec12a87cf0351 0x28cc1b8884d009e 0xfe41ba838b0eaa))) (q (q (w 0x102c4a881270092 0x74054819904d6 0x9ae1368a63006a 0x9ac136801d113d) (w 0x46c3d6426b8332 0x10405b830e84db 0x20c07680e901f2 0xec400e826b04da)) (q (w 0xbd427587cd113e 0xfe43be876f118a 0x9ac1368a63006a 0x1f9207cc199003a) (w 0x9441381a9095e 0x272c445815d0056 0x55c2698537077e 0x3e41c5865f024e)))))) (q (q (q (q (w 0x46c08c886304da 0x3e600e819904d6 0x22e2135c1d3103d 0x2dc06c80e910ea) (w 0x20c4ef810712d2 0x25440ff87f6861f 0xc3e135830f065f 0x1d94187840b065d)) (q (w 0x20341e7430f8106 0x3640188463117e 0xcbe102817f045a 0x150a1dfc419085d) (w 0x14dc4e381a9016e 0x1a7c2ef83f70b3e 0x282a1e7c205024e 0x11da1fcca2f129e))) (q (q (w 0x8b40cb80d901de 0xf3c1fc8173007a 0xc3c10181d3065e 0x298c00e80f9006a) (w 0x26c444c403d8152 0xa6c20582b702fe 0x298c01e80ef806a 0x151a01ec0f9003a)) (q (w 0x8b20bac96902ea 0x8120cbc98302e6 0x220c3b341438286 0xc3e30c87810c2a) (w 0x27844ee878d0e39 0x74e0e98a2f13a2 0x74c0a18083032d 0x740cc803d1212)))) (q (q (q (w 0x1dec174403d81f2 0x65e3b281071462 0xadc0bf88b30fb5 0x65c0e9c80f0816) (w 0x46409e89fb0106 0xc2c0cb43cf823a 0xc3c1b584348617 0x2dc020804505e2)) (q (w 0x1dc43b982f50bb2 0x20c3be88c50eea 0xc3c013806a87f3 0xbd4020804505de) (w 0x9c2a181a8804f 0xbd429b85d91136 0x55c3be84d30eea 0xc2c1fc8205024e))) (q (q (w 0x298c01e8035079e 0x20da013c0f9003a 0x95417282e3057a 0x20c042808706e2) (w 0xdd45198703009e 0x2a419583890706 0xe2c39586910dd2 0x15dc4a183aa807b)) (w 0x293c28888530fae 0xa6407683b1076e 0xa6617d804f0432 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741134342),(4,1188999232510689289),(11,12215115830),(12,1089954680828477532),(14,73448995761540121384706073),(16,16308986039),(19,55314185841883323599937561),(26,1753174),(29,51683154067485),(30,100952906419767200817864729),(31,1094503364862337202),(36,1040455773166624918),(41,95),(48,8523413693231168815272),(49,1414162722278776874),(54,30225580726323327115976733),(61,7896044218846057586715),(62,123615100291544634567647238),(64,65289927314005407328051336),(76,118477903405421912725274630),(82,129207784661199),(86,122407096840658888262115334),(98,222849156487367541195838472198),(99,508965588342390826),(101,1914089222441812010),(111,409871550515503126),(112,12765570287405265018909),(119,8929264577001349775446),(122,130872971751863002314694698),(124,56221802832031655645143065),(139,14905419600110310195234),(149,7896134290842497826902),(150,13208413748962376736809),(151,16617256657240110539194005292897812511),(153,11744403471),(155,10847144907794660253702),(156,10847144912192706764806),(159,247616118039010507887974088738),(160,1040455770951762088),(161,1035928531287474326),(166,12618090910408166268950),(173,4169446078257234698269),(179,19949416053143706691321862),(180,1342130966160048171),(181,1342130966965354539),(182,1094503917570736158),(186,129207784399021),(187,8966158069548157657238),(189,15772115119),(198,63140682836628136580608174587552268354),(200,128452353101016640017219596),(202,1585329197550362641),(203,62265509304667441354498070),(205,7583539217),(207,51680335159311),(231,282280554095039643588122443794),(232,34456821090472030252523526),(233,73148535450834850771468454),(244,63140763971218915807341201539184787522),(246,1094498968963571893),(259,100615380688935),(275,94904624852840169098043423),(276,1094503917570973879),(291,14499591248083033849922),(294,119310770569368),(300,555396320233986056471704830170188298682434),(302,296761951136082007115597174809152041902111),(307,12027664488512367419398),(308,12027736546106405347334),(309,12550856885),(310,1089998115900416169),(313,1058466322915647630),(314,1035946125889749142),(321,981902376981168222),(325,1094503917571219669),(326,4243233078744483151910),(328,129206509420689),(332,31073787624871928634315058924319137814),(333,8929264587448589607080),(337,1486237360290627659),(338,1486246156383649867),(339,1486246157188956235),(341,133605830852786),(342,837755300651352095),(343,1058466873409683661),(353,51683154042906),(354,4243174508307478405146),(357,1026942225639629000),(359,133055739773139),(360,117659959287959),(366,4243260102541874806826),(371,106394106184177753357221935),(372,12987435655184253698136),(390,8633913975199651717151),(391,113647956303813902884020240),(393,247615514129579597174357114886),(396,264947581521495545444095442958),(397,2332724720840913540437530678386717),(398,12470404365078758055954),(399,282280555275775397087943393298),(400,12470512453668838203410),(405,14362542169),(406,1711431637659377724),(407,73148683096849432532410518),(414,299616854350871959857212489762),(416,62128715956241),(419,571996609764109550677930729494),(422,931004058040897553765512183836),(425,117657945710681),(428,3468402267056731807775),(434,8412692696942356586638),(462,3468397761804078653462),(467,33617905235851188246957671226936283393400863047686),(470,990912328102002771),(479,127008962789574),(481,15052993575241854238749),(483,86444948034147767676035101),(486,1026942225773822109),(488,14832844956),(489,113812742299790),(495,12618090910408166268998),(497,1288079525166702606),(499,123623216985055448724135950),(501,1040455772025569454),(511,194620672491619),(512,194621209362531),(513,194621209395299),(515,15705358563),(516,16242229475),(517,16242262243),(532,14351864157160289329175),(533,15637995687),(536,13892968618),(537,708167595791243879978815971350),(543,1288077325875011598),(546,13282160193960348811304),(547,11677712430),(549,1711434386102509621),(550,15638003880),(552,20106601885204116591857456178595725346),(559,11437526291494759424041),(567,6288294709540321106910483858055195),(569,423381797762711569),(572,15906472108),(573,36574286196926074264944721),(580,117570471193471488694116358),(583,13651113095330339184727),(594,549957784193497929607120731413282958934050),(596,1666395090622799925),(599,129206576603278),(600,963883580156223566),(601,16443408564),(607,1067482319471370412),(610,202317723664461),(616,123617129618052973334986786),(617,3539038),(618,1751936541212688390),(619,1058472370632253582),(620,1769950939722170374),(621,1787965338231652358),(622,14315123789751604543522),(623,1823994135250616326),(624,1842008533760098310),(625,15089887040847405711394),(626,252565762575990229080561827846),(627,3449143),(628,13651113095330943262770),(629,3514655),(630,3547451),(631,6107562015),(634,2203913),(635,8043744286519219970071),(636,3350797),(638,3514641),(639,3547409),(640,1094492919233421465),(641,3514649),(642,113813011087535),(644,12987052815129657335881),(645,3383583),(647,2810143),(649,1058470171944542317),(650,3547423),(651,14499591230488700059682),(652,14647165183078376472610),(653,3187043),(654,3187015),(655,16309330098),(658,208914994651196),(659,3186987),(661,3948026603128125538351),(662,14942313105852063088706),(663,3383599),(664,296760455348869224208834860362983111254054),(665,2482270),(667,3547439),(670,14352080331592878678034),(671,12987435655186334072919),(672,1040450275608436886),(673,12550619179),(674,65892213057603128082554894),(676,3547447),(678,3350841),(679,262474119626695491017844785186),(680,122406174417886809864421391),(681,837748699420827695),(682,7896026205551489368087),(683,544998783139414076),(685,1288077325875011610),(687,11585037196439035723823),(688,396364600662482975),(689,27506272499040244306853919),(690,15052993570294320398402),(691,1414180314733232157),(694,481935743771099215),(695,32040223946947669793529928),(698,3383631),(699,3481935),(700,3514703),(702,3187027),(705,3383639),(706,3449175),(707,3514711),(709,708157923277918347322682761238),(710,2842911),(711,3514715),(712,508965588073840688),(715,3247018808625449869326),(717,8523422700980246069390),(718,1950089428668301334),(720,824210412278112282),(723,247614002861602096447494873094),(724,3449191),(725,3416427),(728,3383659),(730,1058470171944501402),(731,3481963),(732,85769423659067),(733,114363102445583),(734,133605831188693),(736,129207784546474),(737,508966138500808783),(738,777516413555760094553181634604),(739,1585333595596775497),(741,8929061901823508865193),(742,3416435),(743,3449203),(744,1670892643272114214),(745,118207567044679),(746,133055538471123),(747,1040456873416532166),(749,4464634540575400067152),(750,1067478470241165512),(751,13825605713),(752,193521630511183),(754,7600770183740147687454),(755,423371354281426970),(757,747802228676403827209073319950),(758,8486484158686758821927),(759,63778922938460),(760,3440734),(761,3473502),(762,1433766),(763,508965588745044048),(768,3652689537967054798854),(784,1058459725644046478),(792,810742502202212376),(823,86867391528985),(829,1504264403250921486),(833,936862535503691847),(844,5756032695184325312527),(846,15369650290),(847,927828394320977935),(848,544992735825428536),(852,423364206314962958),(856,1585318752055648273),(896,423381798836494358),(901,12987489725870190493790),(907,3800452647788931833870),(929,1094495120471548102),(930,1504246261309063238),(931,1504264403250921542),(932,125359158403281),(933,113813011112078),(934,11142049619144025038865),(935,7600878300365559554063),(936,126454038577241),(937,8486186887577791701081),(938,10201464921),(939,6715326495140123959319),(940,86441664482188444832096281),(941,3449209),(942,119311240405144),(944,1026940026482163865),(945,36574175471425634928361497),(946,510079054068537131085829758998),(948,8486484160886587252763),(949,2892063),(951,3506270),(952,51679127093270),(953,51679127060494),(954,3383390),(955,104575551798932480008347677),(956,3088695),(958,6308954192),(959,2892091),(960,126453501706321),(961,86871082934302),(962,164713282643592123120496281013406914592793),(963,15772434607),(964,3481959),(965,86871619870750),(966,4464634545523806421080),(967,1058466873409683663),(969,1094495670428688586),(970,133605831114962),(971,8412692695292820635790),(972,36574175489444981240283174),(973,1526756559844163590),(974,1026937277300465809),(975,13614057440757258764296),(976,11142297321521979711530),(977,4169446078257234698257),(979,119857237327965),(980,129207784562875),(981,7637375433265077542934),(983,1585329197550338065),(984,85769423929432),(985,279807395206457740615961870370),(986,13624533134),(987,11142315338119512449038),(988,1878064824006098994),(989,968374535870169230),(990,1094498968695120022),(991,13577348635934796931113),(992,7600896314770914394139),(993,15839617199),(994,1288059732078305294),(995,12550791313),(996,486440442171711517),(997,940940819793613608618845503568),(998,3514721),(1000,414381199403401242),(1001,2842939),(1002,3416379),(1004,127558852591655),(1005,1040449725382910154),(1006,3481903),(1007,837756402579406875),(1008,193521630543951),(1009,1433755),(1012,837768498281513018),(1013,11745468561),(1014,117659958714422),(1015,3416445),(1016,963869287847886934),(1017,14315123807345938333762),(1018,423364756406353958),(1019,1532082),(1020,6308986960),(1021,1589797059895279630),(1022,11745443995),(1023,2892111),(1024,3416411),(1025,968388282987126926),(1026,2744607),(1027,13960339654),(1029,13208413754460270542886),(1031,1040455773166624934),(1032,8633787858466026315806),(1033,1585351189058011166),(1034,8412701699742960402574),(1036,119856431865872),(1037,13893066927),(1038,8486340030308973068315),(1040,977394931881607310),(1041,3481969),(1042,601710496618517144748649013426),(1043,15906513068),(1044,14295900304),(1045,12550791338),(1046,11585037195888474431514),(1047,1058472916629209118),(1048,1094498968359354550),(1049,113812742193233),(1050,1612398074918617126),(1051,247613398103517356855681761286),(1052,810742502202261534),(1053,2170465435547780508135207559380998),(1054,1693419988129865753),(1055,86869271273502),(1056,11142315338119445266446),(1057,8523413693231168676009),(1058,1094503917638443174),(1059,1666398390298755122),(1060,1711431637256339501),(1061,121510196510876),(1063,981870488190181403),(1064,85772108242972),(1065,119856968712281),(1066,36574175471425633317494801),(1067,1062978719844098255),(1068,13208332681418425950255),(1069,206716307021912),(1070,1094498968963571890),(1071,208914994790429),(1072,15772434587),(1074,1058466322848465038),(1075,15772434575),(1076,747804643539490373091471999016),(1077,100949253964441708053258310),(1078,1657386792259018769),(1079,8966135553749580988598),(1081,8523422700980582056135),(1082,14631010397),(1083,86867525746713),(1084,13651108582383788974135),(1085,16617195854582279560451134474103775238),(1086,1089984367642452046),(1087,8523413693780991590574),(1088,1288079525166702614),(1089,1089950282781990928),(1090,8486321992267675230262),(1091,1053929181807484958),(1092,36574175493943630917476369),(1093,15839617250),(1094,6775131975356348764950071230414920),(1096,1058466323049865370),(1097,1711429987989159996),(1098,1094495120404332698),(1099,1657386792460615728),(1100,1040449725315760270),(1101,13960339611),(1102,8966144560948835467414),(1103,8929260061856581927062),(1104,120410617782426),(1105,118209782366361),(1106,2028404386284037923462673126932486),(1108,13577348635934797389872),(1109,6863008500583537827867),(1110,8043492043707663343646),(1111,1094495120471548054),(1112,120960976576539),(1113,1058460824954568874),(1114,1058466322915647686),(1115,6715398548333900587023),(1118,1288077324264357913),(1120,986340001279369241),(1121,544998783139381304),(1122,6308986968),(1123,423388948615282714),(1124,65893320042388786971402262),(1125,6107578442),(1126,127007620407462),(1127,14765744338),(1128,1630365194696540234),(1129,190221619118106),(1131,10551960980964509982742),(1132,1040449725517127830),(1133,32039412254177977467813894),(1134,539789010548476445969701011470),(1135,1657386792527913033),(1136,423381797762678801),(1137,1657386792527921231),(1138,1824012830908153922),(1141,423388396711567382),(1143,522469239996219452),(1144,3407966),(1145,6308954141),(1146,745560),(1147,113810125045910),(1148,423370803921633306),(1149,423369154989801494),(1150,62128581705807),(1151,1058470171944542412),(1152,8486475169637500305608),(1153,193138595101796551330933891078),(1154,299615645683329272013247643682),(1155,118761685827607),(1156,1035928531555958952),(1158,13208332681419566997542),(1159,13208413754460270772294),(1160,990912328639144093),(1161,128656685768782),(1162,128657491050589),(1163,1040450275608510671),(1164,108203104088588605979025455),(1165,120410617757883),(1166,11437373169657520209951),(1168,6774859662702258768415708425093199),(1169,8560329705972183711912),(1170,990912328102273183),(1171,120960977617099),(1172,11437499272096421175334),(1173,120406858768467),(1174,1657386792460812368),(1175,252563344724350999822212415494),(1176,118761685434451),(1177,14462706768234112671750),(1178,127558852821031),(1179,128653128974364),(1180,12550791322),(1181,113652604392412726822567977),(1182,14020070494803673833564),(1183,1094495120404332701),(1184,8929206035155875692742),(1186,1094504467595583690),(1187,12322848430735546228806),(1188,67963555842068352477073370509482319890),(1189,114861530189507708257435693),(1190,940924499295048782534463029291),(1191,62128715923535),(1192,127008760987814),(1193,193520355442717),(1194,13355929156955920621615),(1195,120960977551517),(1196,3724368744495445259213762556098501381221564482),(1197,13208386729564038815782),(1198,120960977182795),(1200,108206830817305543899406434),(1201,1630361895557636173),(1202,3468402261005659488278),(1203,12550791325),(1205,133051175551006),(1207,118761684885527),(1208,120960977158219),(1209,83019436384270),(1212,8929282601847367581903),(1213,8782516118010110126727959729545230),(1214,1058448728716075162),(1215,247605539200129040543652315170),(1216,522480785271013458),(1218,125908511481958),(1219,2312474500096467119162447748497474),(1220,119857371389982),(1221,1657386792460812367),(1222,120409073991839),(1223,9003105606939157643476),(1225,1630414677014839403),(1226,1044962122311327951),(1227,1058466323519676623),(1228,13208765036330985783399),(1230,13872987473606244515896),(1231,1040449725382910150),(1232,127008023118031),(1233,1589832798117167152),(1234,6937391252185562137352696987500616),(1235,129207784571087),(1237,1094503917571219657),(1238,127006881923177),(1239,968376736504078478),(1241,711647909250457630),(1242,12550791327),(1243,819742553490006070),(1244,1094503917571096746),(1245,1711427238203187229),(1246,11745214507),(1247,927827294809628700),(1249,113261912137782),(1250,6715317436811363737627),(1252,11745214503),(1253,129207784276138),(1254,1089997561312190569),(1255,1053968764226060393),(1256,98967590600824),(1257,927827294809735256),(1258,13355924648408021327914),(1260,86871149625372),(1261,16242221173),(1262,1089970077414260853),(1264,8412557571359201657000),(1265,133049028092016),(1266,100063410806838),(1267,133051511119902),(1268,13872496542763753201720),(1269,1099011914909573335),(1270,123615100178952994213257234),(1271,990912328102273181),(1272,1053944574902657067),(1273,7600896314764337471503),(1274,129207314825403),(1275,86866855059486),(1277,8523422685585472848022),(1279,1855567166700240926),(1281,1040418382992457758),(1282,11437499272096421175318),(1283,133605361377451),(1284,1053941280395296874),(1286,8486430115490425069607),(1287,981870484633411611),(1289,11744403495),(1290,963870386016215063),(1291,8633913996085943459883),(1292,711654509138894875),(1293,6862891406993494630427),(1294,1035926881885814886),(1295,117658214334550),(1296,14905496164052754554914),(1297,10551960991960700018710),(1298,13355951674954057474095),(1299,708166385832406597224523751450),(1300,413),(1301,114363102445713),(1303,98967590600816),(1305,113259898937422),(1307,1837523629790265410),(1309,981886981401468955),(1311,102264782659642),(1312,15503646895),(1313,12987435652987310817372),(1314,222109000056931),(1315,1094503917571096749),(1316,86321863524368),(1317,6862837345655286128655),(1318,119857304256528),(1319,10469965917),(1320,113260167405646),(1321,10469900381),(1323,708158225583182778808392171534),(1324,1585380328733392988),(1325,113259898978396),(1328,62871779995393982162264089),(1329,423386196883005465),(1330,8523359632990726766744),(1331,4929207431702441693435469245431839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29641e483b70189 0x15d428a859301d6 0xdc412a82e30af6 0xa640418085010e) (w 0x1cfc519804f05f6 0x2a419586e90d22 0xe2c1ba80f90432 0x9c41b84087804e)) (q (w 0x7407780868617 0x169a043ca6301f2 0x67421384850602 0xff423384550342) (w 0x5d40bf89ca81df 0x1dcc02580ef0e76 0x16fc39f872b0106 0x16a447885ab0eea))) (q (q (w 0x1cea077c2d50be2 0x278424a83fd02ea 0xdbc18882030382 0x15e42e6803d01de) (w 0x1cb43a0876f11e2 0x21c204832b0ea2 0xdd407c801d0152 0x9c1c583890706)) (q (w 0x74c37d408794c6 0xcac39f80830532 0x47408c813d13f6 0x74e0bf846282eb) (w 0x49c14687a90e75 0x3bc1b8820504aa 0x1d043b78579007a 0x5d4204832b0ea2)))) (q (q (q (w 0xe0c1c4838b010e 0x7407c802706ea 0x1bb200eca630152 0x3a402789f30186) (w 0xa3c1c9402781da 0x1a8201ec36f06e6 0x8cc19e40878872 0x28943df88930996)) (q (w 0x16542d888230fde 0x119c1f985930b32 0x1df44c380c681df 0x59407783c50782) (w 0x1994245816d0ce6 0x19d433c866d0cba 0x8cc08b40ef883e 0x178c47287b3099a))) (q (q (w 0x84c10883050782 0x230c3be88c50eea 0x19b432e8665107e 0x45a07cc6790716) (w 0x84c45488e5036a 0x12b426183050b7e 0x1df446287750d42 0x3bc33884390f1a)) (q (w 0x197433280f90cee 0x19d433c838b0cda 0x1f3423d83ee81df 0x3bc33140f98ede) (w 0x61443440ef803a 0x45c2668523036a 0xc141e088e50f66 0x84c10885370bc6))))) (q (q (q (q (w 0x134c3ba877d118a 0x19d433c883f1186 0x199405481ef0f16 0x8433b866d0cba) (w 0x5b620f801d01de 0x19d433c883f0f19 0x19dc0b686710cde 0x7600e80ef0042)) (q (w 0x17e40ad81070c35 0x18d431b80ef8f46 0x6e43fd416d8c4a 0x28a0bac0450f5e) (w 0x754101849f104a 0x84e20286311116 0xaac30d81c100d9 0x17e4109811f020e))) (q (q (w 0x10144a8812702ea 0x1894313861f0c5e 0x3bc31a42138c6e 0x7431b86250426) (w 0x203c533825c81df 0x84e09e840514ca 0x84c31a87a31491 0x8040e0806d0c36)) (q (w 0x187c31780ef027a 0x7431286370c4e 0x924280806081df 0x209c23c8125134e) (w 0x1512030c41b080a 0x1a7c29888dd0372 0x70408481050bbe 0x291c15582b70572)))) (q (q (q (w 0x49c4458061023e 0x195a030c40512a2 0x1b94346872300da 0x49c0ba82138da6) (w 0x25cc10182050382 0x56c30a4175808a 0x5d430985fb0c0a 0x4240778061020a)) (q (w 0x12fc421425d81de 0xa6608c84051116 0x20c08487ab0ec9 0x4f4102809d006a) (w 0x289a077c0ef04ba 0x119c252407b80f6 0x85408a844b038e 0x110422188e50a96))) (q (q (w 0x17642f185cd0976 0x230c3ba88f101f2 0x18dc31c863b0946 0x18bc30f86270c4a) (w 0x107c0778105038f 0x3e212ec1ef003a 0x17ec30a88830792 0x293c46240f982ea)) (q (w 0x71c12e810901f2 0x7bc00e841f01de 0x3e602285ea81df 0x69c0388011074d) (w 0xc240dc80eb0ee6 0x16fc20f81ef008a 0x14dc3b784eb0eea 0x189c31d8a4909a6)))))) (q (q (q (q (q (w 0x1b20e3c01d0c6e 0x71c30d80b90b42 0x18bc30f86270c4a 0x27410241c7803a) (w 0x71c030813d0532 0x293c1a0861880c3 0x7ac05a425d8e7e 0xdc413781dd003e)) (q (w 0xd40eec09d1146 0x4141ba825d06f6 0x18413680ef038e 0xab405c85a080c3) (w 0x18214cc6d70cb6 0x1b1a030c1c70212 0x1e8c2fc41c78f46 0xcf631286370c6a))) (q (q (w 0x1c1430581c70e0d 0x41400f8080838f 0xdc4192813d04de 0x71c04e836f040a) (w 0xdd4186837b067a 0x56c0838850803f 0x7c31286370c6a 0x42400e80ef00c2)) (q (w 0x184077801d003e 0xdec0ee81c6803f 0x9b41ba830d067a 0x56c084816c82b7) (w 0x740778061003e 0x18621c886c803f 0x18cc3ba85bf0c6e 0x3be00e863b0bf2)))) (q (q (q (w 0x3ba0adc09d113d 0x17ea0b6c01f020a 0x5b40ba88c50792 0x50e04e814282eb) (w 0x704156837b006a 0x55c04041c79212 0x2741b78205064a 0xd41bd829883bb)) (q (w 0x5d41ba81c703ba 0x7c077819902da 0x1ec1bd825c82db 0x13ac0ba815b020a) (w 0x3bc0cc816d0ede 0xf1c036401f803e 0x189c30f862f0c36 0x18943b784eb020e))) (q (q (w 0x7c084801f003a 0x1c6c0368652803f 0x1ee36786890dc2 0x1a1c36f806d0ca1) (w 0x70409287e9081a 0x1cdc4f184e881df 0x128c196415b8e7a 0x5b639887330e5e)) (q (w 0x187433a877513fd 0x7e00f8175803a 0x19320e3c1090c09 0x18ea0eec8d71102) (w 0xba43d8426d803a 0x1c5214cc7750b26 0x1c8c39e86570636 0x17ba186c6e50d1a))))) (q (q (q (q (w 0x42412e432d88ce 0x150a136c26d020a 0x1140ca80f914ae 0x13ac3ba85931492) (w 0x7c26985370ede 0xfa07cc01d0c6e 0x7c01fc1d70452 0x296415987da83af)) (q (w 0x164c17a832b0c6a 0x1fe4462832d0c5a 0x18e4251831b0eea 0x3e430d83c903ae) (w 0x187c317826d0c6e 0x292207cc01d0c4e 0x18cc3ba85bf00c2 0x29620ebc01d0c6e))) (q (q (w 0x164c232863510ae 0x1dd42f7832d0c5a 0x18e420484a30636 0x75c30d83c90042) (w 0x9b400f80f90c6e 0x74313861f0c5e 0x424197860a803b 0x2314041830906f6)) (q (w 0x21d418687710ff2 0x5fc11680b701b2 0x9b400e803f020a 0xf2432840f9803e) (w 0x28bc504832d024a 0x12430541d793ba 0x424173869f06f6 0x2dc06c80eb008a)))) (q (q (q (w 0x5cc3fb822d03fe 0x25442c984eb03ae 0x9ac20587750ede 0x7401f810501f2) (w 0x65a01fc01f04da 0x27401a837b0f56 0x46408e89fb0106 0x74136801f007e)) (q (w 0x164c29f812a807f 0xc2452940f98eea 0x1764462877d061e 0xdec50f412b8eea) (w 0x4140a181738256 0x9b400e803f0042 0x720a1c199003e 0xd2405a4197820a))) (q (q (w 0x8141b781570102 0x5cc095809d06ea 0xfc0108143032e 0x42400f826d003a) (w 0x3ec00ec175003a 0xad402e82ee803f 0xfe1e489be8043 0x274c52183c910a1)) (q (w 0x2222040c7750b26 0x225c2dc40b588ce 0x195a07ac16501ea 0x1c520a1c5fb0612) (w 0x23cc0a141579126 0xdf432541758efa 0xcac0ba41978c36 0x195c0dc80f48453))))))) (q (q (q (q (q (q (w 0x2d207ac5fb0caa 0x1b4436986d70372 0x159a05ac6250c0a 0x9ae42980e10fa6) (w 0x9b61c580610bf1 0x21d207ac14301e9 0xb9e4e988c5014a 0x1eec0928031148d)) (q (w 0x4f444588670836 0x27c101820503aa 0x1014173430d880a 0x7c00e830d0656) (w 0xc3602e84ae85cf 0x27c13a803d1052 0xc6e00f8174807b 0x22bc18881c104d5))) (q (q (w 0xcac04f803d0406 0xc6c1ba8851147e 0xf600f801d05ce 0x1df417a80210bbd) (w 0x2272010c01d0506 0x157c38980b70e42 0x3d411a85670446 0x13b410181c1016a)) (q (w 0xfdc2cf85991046 0x27c10181770bbe 0xf400f801d0042 0x1c2c3bf85668043) (w 0x22bc0e0817710a6 0x28fc195809f0406 0x74010837510a2 0x1f4c3bb4021803e)))) (q (q (q (w 0x5d442888530ace 0xc441948875016a 0x1ef410187950382 0x841148407013e) (w 0x8600e801f007a 0x222c2ef84650f91 0x8141b8842d04e2 0x214451f832b013e)) (q (w 0x7c00e817506ea 0x27c0248080807b 0xf420581750656 0xf6010801d003e) (w 0x9743a8826d0ea9 0x17cc411801f0256 0x740808021007a 0x288200fc01d01fe))) (q (q (w 0x7bc3ab4021821a 0x1261f0886a807b 0x171a040c3d701c1 0xf5c0ca40b587b6) (w 0x3d6087897e81c3 0x2592095c3e50eb1 0x444452419587ba 0x8a61eb839c83df)) (q (w 0x1ac212ec3e90e01 0xfa4239426b87b2 0xa0e1ed850884db 0x8b212cc3db04b1) (w 0x3ec0ba42e78066 0x7407f832b0202 0x1cfc0ad87308637 0xc3e184830e865f))))) (q (q (q (q (w 0xcf63dd802b0459 0x7419e80f1135d 0x49200ec31b003e 0x1794338401f8326) (w 0x18641bf85f881e3 0x27c40dc8612824b 0xc3c38a419382ca 0x23143be85d9076e)) (q (w 0xdec363431b8eea 0x1df40828352867b 0x293a07cc5df01f2 0x8d40b64341820a) (w 0x1764479834c82db 0x41c32943498eea 0xd363be88f30f02 0x1c5407d88c10ce9))) (q (q (w 0x18dc47988f50cae 0x542d343538e0e 0x6e430843938846 0x954483439d8e62) (w 0xf1e3a8834c874f 0x5b6367816d0ca5 0x9fc1e7c56b04cd 0x2384021807d0846)) (q (w 0x185436983fd051a 0x1cf437287370e62 0x1dc43b985f10b52 0xf66184881887af) (w 0xf6e1c583090bf1 0x10e41c583090bb5 0x1b3c31286050946 0x46c2e543dd8daa)))) (q (q (q (w 0x203c0ac829a87c3 0x2e41114159932a 0xdd4498429b846a 0x1484000813887cb) (w 0x60888517039e 0x4207841312a9 0x6a40c481e30292 0x5943db8227044a)) (q (w 0x14443ea85ab0fba 0x19c2000c0c30a1a 0x4e633a86790f1a 0x182c2fe8a610bf1) (w 0x1df43d782f50bbe 0x27420a4c76f0f9a 0x1c1a0e7c7f106f6 0x1b5a112c73f06f6))) (q (q (w 0x174424a4227867a 0x8140e08311024e 0x10e404e88a306de 0x1b3c368862507fa) (w 0x266431a433d8daa 0x27c07f83710c72 0xff4041896087d3 0x187431c863511ae)) (q (w 0x202a1f7c37510a2 0xdc41028255024e 0x23842d3409d813a 0x1fe41b889630106) (w 0xf6c2fc8255002a 0xff408384210846 0x18e431a862f07de 0x10e41f4809d0c3a)))))) (q (q (q (q (q (w 0xe041c5837506aa 0x16ac3b784eb070e 0x562f885a911e2 0x95424a8207084d) (w 0x2761b783710622 0x20aa00ec01d088d 0x4e2102c01d02f2 0x108a09cc78b13ce)) (q (w 0x16a43a887550ea6 0x12ba103c5f10efa 0x56a1edc2b71166 0xc6c1a6830f12f2) (w 0x10241bd80f90efa 0x17c43ad88f10b9a 0xc6e1a0832a82b7 0x1cfc30c87af04d6))) (q (q (w 0xd43b787cd02b6 0xdd43c3833c82b7 0xc2425180a90bb6 0x181436a83dd0872) (w 0x102436b86d30d9e 0x1d6c187877c8153 0x414319430f8be2 0xe2c00a816d067b)) (q (w 0x17340ad832f061e 0x5b610288f10fde 0x56c05484090f0e 0x2a6102801d0382) (w 0x7fc39d83fd0139 0xc3c1ba85f50f0e 0x2a439f87350e82 0x23c42f885cd0b52)))) (q (q (q (w 0x7040ad8409003a 0x2a61958348813b 0xd0c14c875d1455 0x9541b8837306ea) (w 0x7fc2f885a9084a 0x10e405485f5024e 0x4e4156807b0426 0x27408381010212)) (q (w 0x1ee102801d0382 0xc3c07d87ab0ce9 0x2761bd817301f2 0xc3c054c31b0ff1) (w 0x27439f86190612 0xf74369409d806a 0x54187415b8dae 0xd540b6811107ae))) (q (q (w 0x1cea00ac205013a 0x5439f874105ba 0xf1c02081ad02ba 0x4e43c3815b0ee6) (w 0x7404e88a3013e 0x80c0418409040a 0x5603d8201024e 0xfcc174881510e9)) (q (w 0x13ac3e681230b16 0x1dc43b781d70fbe 0x1e1c0d6802f0066 0x42409c87eb00aa) (w 0x20c00a81070202 0xf84204807b0406 0xd4a00ac01d040a 0x5d407d81050292))))) (q (q (q (q (w 0x2a43be407b86f6 0x27639f86190612 0xbba03dc03500f6 0xbd42ef805f0f6a) (w 0x24543cc87548153 0x21d43c38105078e 0xdbc4578255092e 0x1df43fc837506e2)) (q (w 0x17d403d81ff024e 0x4e600e80150152 0x1c64070876b07c5 0x10402d889d0cf2) (w 0x27440b781ad0ffa 0x1cb439f86d70c32 0x4ec0ff807b0272 0x7410281d50bea))) (q (q (w 0x1ebc33a405b802a 0x1eac3e680fb0bfa 0xdec07c876f02ea 0xd402d82030106) (w 0x2174464407b813a 0x1df4103878b07f6 0x101c15c8894813b 0x37c38c885d019e)) (q (w 0x2a404e86d70cf2 0x1ec451809f0216 0x80c1008083024e 0x5400e820500b6) (w 0x1fac077883880b7 0x424051407b83aa 0x17d409d807b0406 0x5402d81070202)))) (q (q (q (w 0x296a04ec01d040a 0x21d424f836b05e6 0x5f45038033080e 0x80c04e8055035a) (w 0x4242fa813b00f6 0x5402d81070202 0x7200ac205003a 0x1a0a00ac0151482)) (q (w 0x5f4218401d85ea 0x16e1a8849c80ab 0x1ee34586e30f65 0x12204ec1e50f65) (w 0x44c24a409f85f6 0xee432940a38222 0x37e15988148153 0x45a077c3bf0bad))) (q (q (w 0x1b1207cc52d02c2 0x42e33386490536 0x281201ec03d0aa9 0x119c03d41398ef2) (w 0x4ee439874280f7 0x1aec321882d0d55 0x55e0ab87128293 0xd1a0adc05307e9)) (q (w 0x4c4354416d841e 0x12d42fb416f80a6 0x14c17d88fd065a 0x5d60298a5882e7) (w 0x1fe20ebc8870ce9 0x14c46241ff80a6 0x80e4fb86668403 0xfca102c1050141)))))))) (q (q (q (q (q (q (q (w 0x213c18c420780a6 0x84e02987370cea 0xa6630881310c05 0x14ca02dc34500b5) (w 0x22412e429b80a6 0xb761c0831e855b 0x1dd42c9810502e9 0xba61e883b100a6)) (q (w 0xc3e1a2834b1201 0x296a18cc1b508a1 0x4c435e431b80a6 0x414312431f8e62) (w 0xd0e02985f08683 0x164a1a2c1310c85 0x14c46343479452 0xd2e45686728693))) (q (q (w 0x3a21a6c87d0df5 0x14c07640e980a6 0xd46029835c81db 0x3aa1a9c05307ed) (w 0x14c3d740eb80a6 0xe7e029839e86bb 0xfc21cdc0530735 0x14c1b043bf80a6)) (q (w 0xd8e029836286c3 0xe821afc05306bd 0x14c17043a180a6 0xb8e02982e285c3) (w 0xb9216fc05305bd 0x14c3b942e580a6 0xf4602988c2878f 0x1d8a1ebc05311ad)))) (q (q (q (w 0x14c47d43dd80a6 0xfa602984d287c3 0x1dba1f7c05311e1 0x14c2f943f180a6) (w 0xfd6029888c87e7 0x23e21fbc0531291 0x14c3b843f980a6 0x11260298946886b)) (q (w 0x1f22228c0531241 0x14c4ac447380a6 0x111e029844688eb 0x1df223bc0531349) (w 0x14c3bb447b80a6 0x129602985f6893f 0x2602146c0530519 0x14c42a44af80a6))) (q (q (w 0x12fe029878c896f 0x17ba265c0531025 0x14c2ab44d380a6 0x31e02980c689d3) (w 0x1642280c0530a55 0x14c097450780a6 0x142602987ca825f 0x1fd201dc0530075)) (q (w 0x14c1ac451180a6 0x145e029871686b3 0xb0a0cfc053033d 0x14c2f342c380a6) (w 0x14ae029897a8a43 0x21a162c0530589 0x14c196408780a6 0x77602981dc865b))))) (q (q (q (q (w 0x254a219c0530865 0x14c350453180a6 0x9e02980268a67 0x5229fc05311e5) (w 0x14c477401580a6 0x1516029894e8a87 0x288a2a3c05311d5 0x161c1b0405380a6)) (q (w 0x285401e86608aab 0x143e2878362807b 0x155e32982350d9d 0x157607488811435) (w 0xb8a2afc04701d9 0x1dac0ad43a7874e 0xe0c1c485648ad7 0x56c16384848707))) (q (q (w 0xb1e18085930b7e 0x56a1c4c04f05c5 0x1a22c5c2f7076a 0x21427045918612) (w 0x142c2c983528b2b 0x169e02982fb0b43 0x16c619a8079106d 0x1be19f806f106d)) (q (w 0xefa19fc7ff02b5 0xefe1bd83f10f9a 0xfba2d9c51507d1 0x46c22645b98fde) (w 0x7ac059807e889b 0x8ac01280e3069e 0xfe2012c0cd045a 0x1ffc171407f82ca)))) (q (q (q (w 0x22d2059c2fb06a6 0x1d32071c295051e 0xc5c1a441eb8372 0xa562c683a0851f) (w 0xd3e2bd851501d5 0xb822c6c1cb03f9 0xa541f1434f869e 0x11407542958186)) (q (w 0x172e04b83c68b8f 0x1b222e8c0b70869 0xd0a0eec1dd0aba 0xec40ad455d8b9e) (w 0x176e41183f28baf 0x22e1bf808b06bd 0xd8c2f2c58707e1 0x17ae2a483e88bcf))) (q (q (w 0x13322f7c0970869 0x13ac07545f18b72 0x17d602785f387e2 0xe822fbc7b907dd) (w 0x20041de83bb10f6 0xfbc2b6826104ae 0x12ba12bc2a10ac6 0x1162130c415081e)) (q (w 0x95a1ddc10f0226 0xc5c2b182610476 0xa841f785ab0776 0x9862bb83f284af) (w 0xfca1ddc3b7040d 0x119c2f843bd8b6e 0x5160a281aa8ac7 0x56a2f8c3b70fc1)))))) (q (q (q (q (q (w 0xee41cf460b8612 0x18ae1db81fe8c4f 0x69c0d481930aa5 0x1d419988368327) (w 0x2c2c782c3093e 0x10d41f884eb01d6 0x7fc10082810172 0xaf615e82a28503)) (q (w 0x127e1bb83790ac9 0x189a2a9c3c903fd 0x15541f840bd817a 0x134a313c25f0aab) (w 0xc4c1a844d38946 0xef61de84588627 0xf7c1b084f70cd5 0x49c14d81a688b3))) (q (q (w 0x1c5406186d28537 0x18c60bf822c89ef 0x186232fc1cb07f1 0xc82337c5f9041e) (w 0xd8e1b083630666 0x118a341c5b307c5 0xf7234bc2b702fa 0x13c17243dd85f6)) (q (w 0x25c287843e8d37 0xeac42583ae8d43 0x1a9617d85068d47 0x19d2109c2130e29) (w 0x1aa633986671316 0x1614100892b06bd 0x176c24346b18686 0x14c402869a8d8f)))) (q (q (q (w 0x1bf64c481fe8dd7 0x102a2dcc5b91125 0x1c064078899056e 0x84a381c1090c65) (w 0x1bdc32b8675009e 0xd661db83588427 0xd8217fc2ff05c5 0x1c2e1be8707811a)) (q (w 0xb2617982c905e1 0x81a38bc1090c2d 0x106c00f472986f6 0x9e0728026803f) (w 0x16c2125c24b061d 0xd5422c430f847e 0x1d2c2ee82ee8837 0x16c6119884888b3))) (q (q (w 0x65e23d8553032d 0xfe23d803f0401 0x19aa23cc4791115 0x1aca2eec61d10ee) (w 0x1b123a5c62d0112 0x1d3633386ed0186 0x7fa0a2c1710289 0x7840e8417190ea)) (q (w 0xa023a9c1fd03f6 0x168407542818772 0x19d402786f68eaf 0xf7610783dc8eb3) (w 0xeba3aec1090c19 0x118a167c3ab059e 0x1e1200fc45d003e 0x8461c2838d0422))))) (q (q (q (q (w 0xe041c3809d0a49 0xbb412a8424813b 0x1e84098804108fe 0x24fa1c2c2f502de) (w 0xbec369438d8572 0x117615c8792884b 0x1af435c88a90d81 0xd4c17c8a3688c7)) (q (w 0xdfc3134525840e 0x1d7e30e8669007a 0x1b2405d8a190c89 0x5942904763941e) (w 0x1d9e45586b28ecb 0x10823b5c7630869 0x5432143938726 0x22541744421841e))) (q (q (w 0x1086210861a8edb 0x108a3b7c3110735 0x13c20a9c1530296 0x164400480110912) (w 0x14ac0d380ed01d6 0x6e429b851509fe 0x1e7c24344f1808a 0xdba144c2870512)) (q (w 0x1b3a2c8c325071e 0x1aea3b8c6d107fa 0xdec23d4773910a 0x1dde0b287a08eeb) (w 0x38e4cb80e304a5 0x5aa037c28500dd 0x104350416b8a52 0x1a8615b8504850b)))) (q (q (q (w 0x26ac129477984e2 0xedc1df428b8516 0xc5c06183a0877f 0x7042ae84948ef7) (w 0x17ce02285f28efb 0x1c34393848f0dfd 0x19d2247c415081e 0x195237fc615008a)) (q (w 0x1f0c32a477f894a 0xbec471892d08ca 0xa743f183aa8f0b 0x196c3c2843907ea) (w 0x10a402943f585f6 0x1e1407f863c8f0b 0x1fcc28e83f5088e 0xf141e0837b10a2))) (q (q (w 0x11ec05a83b110ea 0x191c31f864f03fe 0x208c17d86430cb6 0x1f3427583f30aee) (w 0x23f21fac01507e2 0x111a1e0c3c10702 0x10c451b84e3036a 0x54422085090896)) (q (w 0x141c25285930bc6 0x36417a86451452 0x194440a82ef005e 0x196c323863f0c9e) (w 0x1e1623383f50c92 0x12ac3df80f903d5 0x1f741838303095a 0xfcc283832d0b7e))))))) (q (q (q (q (q (q (w 0x18f41d881b91452 0x1741d584470bf6 0x1e14014805f00ae 0x191c31f864f08ce) (w 0x3e61fa86490cb6 0xeac23082d30d45 0x3e432a80290056 0x110409f850885a7)) (q (w 0x178c3df84810896 0x111c51485930b7e 0x191423281810862 0x36417a846107b6) (w 0xb4c40a82ef005e 0x191c31f864f0ca2 0x19541fa86490cb6 0x50c27740f981f2))) (q (q (w 0x192402b805d0c7a 0x60607c864d07ea 0x202c169c0150689 0xc0e32d83f30f12) (w 0x2264183c3bf0c95 0xbd432d83030ca6 0xc0e179825505de 0xbbc17a83070cb5)) (q (w 0x192407c864d0302 0x10e43bf430787ea 0xc1c138865300aa 0xbcc17a83030c82) (w 0x3e4326818105de 0x3e61fa86490cb6 0x49c0d882d3088d 0xbd417882551016)))) (q (q (q (w 0x10e41f98789094a 0x18f20c0c65b0ca6 0xc4c041809511ee 0xc04182837b06c2) (w 0xc432d863f0c9e 0x9541a185850c9a 0xbd44d0864b05e2 0xadc32a8181056a)) (q (w 0x192407c8033005a 0x119c284418187ea 0x604252865b10ea 0xad451485930bc6) (w 0x192407c82b70caa 0xa1207cc65707ea 0xdec299418184aa 0xf1423a42858872))) (q (q (w 0xb4e1f881ff0af2 0x28dc482894b09a1 0x82c17d88fd0782 0x12ec22085e30b7e) (w 0x2912181ca290bb2 0x5943db87a10aa2 0x15440b78400860f 0x6dc26e81170a36)) (q (w 0x5945128307036a 0xc4e2528674860f 0x9c44c282c904a5 0xd1648b83250593) (w 0x1a2a1dfc38b0e75 0xf6e087811313aa 0x1154087894d0a31 0x14ec28d85270802))))) (q (q (q (q (w 0x104421c81bd0a72 0x16dc3f7818902a2 0xfcc1f78507094a 0xc1451b41bd88ce) (w 0x185a1fac20108f6 0x3ec08086590336 0x2241f044018e7a 0x10c410787408863)) (q (w 0x100433b81c10d7e 0xdec2984431802a 0x4a40d984dc88ab 0x10a40ae81a9034a) (w 0xf1c1f48537045a 0x1afc39386e70d1e 0x19dc30b8045002a 0x1a9c21886390212))) (q (q (w 0x540ed81df0802 0x2240848638834b 0x2dc00a86bf086a 0x6cc2f986168367) (w 0x2dc20086770d4e 0x171c38b41a5834a 0x8aa0d9c5b30d4e 0x6940d98431816e)) (q (w 0x1fec30541b392d6 0x174411544758372 0x1afc20086770112 0x6cc31c81a5002a) (w 0x6ce068822a834b 0x1f62200c4d909e5 0x83c38581fb04aa 0x3dc33b44ef811a)))) (q (q (q (w 0xd742a984f10cb2 0x1c5c373868f0612 0xfc43e686d507d2 0x13c60d286a70e7a) (w 0x138c0af80370321 0x14cc3df84f908fe 0x131c1ae847b07ea 0xf241e284ad0986)) (q (w 0x6441e838b041e 0x1f343ad84f10c72 0xfcc1f883431046 0x69436a873d0e82) (w 0x1b9c34780150d7e 0x159200cc6a70e4e 0x80423d83b305f2 0xfc43e6858b0706))) (q (q (w 0xec44b8867a806f 0x10d403a83a08323 0x6961f8858f0182 0xa741d8833f05c1) (w 0xe9219fc3af0752 0x142c14e85930bae 0xcfc05b80eb069e 0xd3e10781fa867f)) (q (w 0x1c1a1d2c2fb0aa5 0xcc179437f86fe 0x13ce2ca838289e3 0x1be433b804705fd) (w 0x9544ca80f7037a 0x10bc38486390ac6 0x27341bd838b096a 0x129432c84370e82)))))) (q (q (q (q (q (w 0x66420587390aa6 0x11ec1f985770032 0x45c11886d481ef 0x11f4266818902f6) (w 0x64393868f02a2 0x70c4828740837b 0x5ec35f86d50b8a 0x12142648471002a)) (q (w 0x640cc86e70d1e 0xfbc3ea8a290b7e 0x12d43a042ff889e 0x28a42f182ff037a) (w 0x14a407b847b0672 0x1c9c0ff86e711ca 0x1b540e185c4837b 0x66400a817b0d7e))) (q (q (w 0xfbc3ea844f0032 0x138c49d874082f7 0x13240c584c302f6 0x14a40de8481090e) (w 0x1b9c34788e5146e 0x16fc1a1875b0e4e 0x3de07b81ff1452 0x11ec07b83870e81)) (q (w 0xbec39e40f78e7a 0x19da0bdc0f70df2 0x13bc2b0863901fa 0x1ccc138870906f6) (w 0x954215873d1016 0x1640d782f1024e 0x16a42c284e70032 0x5435f82f50686)))) (q (q (q (w 0x660bd80f70e82 0x6430b83090e79 0x8d4274401981ee 0x126130804880b3) (w 0x3de02383a70abd 0x3f64948a130441 0x5ee1d983b50fe5 0xc1a097c165025d)) (q (w 0x16dc0e581c30392 0xfa41f9812f0a6e 0x197c45885f68317 0x11c35741bd8396) (w 0x11c37d41c38c06 0x9ac30c42618c32 0x17e4030863284d7 0x2e452542ff8c76))) (q (q (w 0xf1c34c8435078e 0xaae1558018860f 0x8021d9c49b0031 0x273c39b442b8666) (w 0x126e25184ae88fb 0x62252c1070c91 0x75400c43298652 0x126624c801883ab)) (q (w 0x6224ec49d0031 0x122c2054405880a 0x125e24b80188817 0x620edc48b03b5) (w 0xc9c00c4325864a 0x12be44a8018864f 0x62204c48b0811 0x122c4a044c98f2a))))) (q (q (q (q (w 0x14262de801889df 0x62285c9450031 0x263c00c45198e86 0x14ee24589788a4f) (w 0x622cac86f0031 0x27ac00c41ed83da 0x171624589da8b7b 0x27722e8c48b13c5)) (q (w 0x20c400c45d78916 0x185e50380188be7 0x6231cc8af0031 0x26e400c4641913a) (w 0x56624581588c8f 0xcba0bbc1770031 0x1e4c00c432f8916 0x4ee09d80188c97))) (q (q (w 0x621a6c48b0699 0x122c2ea464f908a 0x196624587008bab 0xb3a28fc51f0031) (w 0x117400c42cf8916 0x19de3b6801888bb 0x621c6c38d0031 0x122c247428b8516)) (q (w 0xd161a280188917 0x62247c5910031 0xff4065401980b6 0xdec38c405b87e6) (w 0x1b4414686ce8197 0x19d43c184848b23 0x1a66040865a8d1f 0x20ca351c43912b5)))) (q (q (q (w 0x246435546a78082 0x190a35fc6d10d9e 0x151436246d5820e 0x72c03f46e78da6) (w 0xdd429f86428df3 0x936124824c8e03 0x162383c5450d79 0x17940a640598792)) (q (w 0x4ac1be85a0829b 0x16860e0849c8257 0x1c26041830b0079 0x145a261c4c303fd) (w 0x1a6438c4717808a 0x1acc34186608d33 0x26b436347278d56 0x142419484c88d8f))) (q (q (w 0x132406c83a88993 0x1af2264c3290b2a 0x249c32547338b4e 0x12842d047398652) (w 0x1aac11a85430446 0x190c33b80b701b2 0xec419483cd0596 0x1ce42f0859f09da)) (q (w 0x88e1ba86af0d6e 0x88c1c883b10635 0x1982111c6bd0e72 0xad411142cb802e) (w 0xe4444d84ae8723 0x88c39c86b70e92 0xbd40ca86608447 0x224405b889b01aa))))))))) (q (q (q (q (q (q (q (q (w 0x13241948917080e 0x18e404187390762 0x1fbc4dd43918446 0x11841eb84650a1a) (w 0x185c35586610c86 0xe8c4fa80d5071a 0x18e404187390762 0x12ba1c6c3290446)) (q (w 0x1af215cc38d0572 0x133c2f487cd0fc2 0x8d41c886af0762 0x101c13783cd0c86) (w 0x1adc11185190992 0x26dc100438d8e72 0x12740e0806d0cc2 0x1ad4355838d0942))) (q (q (w 0xec419486ad0cfa 0x9bc1e686430c72 0x88c28c84c9080e 0x1b615c87390d6e) (w 0xb437581b10d25 0x198448d8617053a 0x101c216806d002e 0x95426483290572)) (q (w 0x88c31c80830a32 0xb4a00bc3910d5e 0x1ad423d837706f2 0x5c01a83950d5a) (w 0x1b635e844f05f6 0x5c01a835b0e0d 0xc5c23b406d80da 0x180c18486bc8447)))) (q (q (q (w 0xdd423d8701020e 0xb4e38386ae8573 0x3f21bbc20f07a1 0xc5c2fb40fd8396) (w 0xe46233805a871b 0x147a1d1c2f50c55 0x27a1e6c12303b2 0x261421786f104aa)) (q (w 0x27e20c84170e3a 0x62429685590471 0x22a446f829f0176 0x27c46583491072) (w 0x1a742938311136a 0x16e449e84ad0956 0x105c38783b7065a 0x1b7c2068251083a))) (q (q (w 0x178c2df872d0432 0x119c1f985771452 0x27e0918121023a 0x24f42de87290fe1) (w 0x48408e841d082e 0x178c2c9872d0246 0x264c11642399452 0xf2432880d113de)) (q (w 0xfbc2d582390762 0xc640fb423988ce 0x22a446f81c1098a 0x12ac28f84390262) (w 0x248c196893d143a 0x1c3c04f83b7088e 0x103420b84670472 0x1adc36f86870832))))) (q (q (q (q (w 0x48c090811d002a 0x28a42f185bf0e5a 0x11e204fc3e90a92 0x1c84090824f082e) (w 0x124204fc725013e 0x72c4c283fd0bae 0x173c36686b7079a 0x54090809f0686)) (q (w 0x28da11cc11d0246 0x16c425d84d10882 0x73c2e283d1127a 0x1b7c343840d0e5a) (w 0x47409181210d6e 0x1b3451485e30bb2 0x5404f83cd0e4a 0x11042d8813e839f))) (q (q (w 0x1cb42e281730896 0x178c36f8687081a 0x1bc447186a502a2 0x28a42df81cf0472) (w 0x5404f83cd0d9a 0x27209fc72508ce 0x17642f184bd041a 0x28a421c84bf09a6)) (q (w 0x1adc36f8687130a 0xf342e2872d0e4a 0x1c3c1db8015013e 0x93c09f872111fe) (w 0xe343f8409d882e 0x105c47f870f013a 0x4740918121049e 0x1c8436686b70396)))) (q (q (q (w 0x27c1e685c5027e 0xc0c1e8409d802a 0x1adc36f8687081a 0x27c1e685c50e5a) (w 0x1c9404e86f1002a 0x12e43d988e2823b 0x1adc36f86870416 0x16fc2ec893b0782)) (q (w 0x27c1e685c51452 0x27437882fb002a 0x1cb408e83870e4a 0x24a449a871c813b) (w 0x17642a4809d13d2 0x1cb42e28a2907d2 0x1c9404f86cd079a 0x5435b8419082e))) (q (q (w 0x27e0dc8716813b 0xbb208ec79d1455 0xf1a090c0570f3a 0x23341a24123808a) (w 0xf1a09fc41f0cb2 0xcac1af41738b76 0x20c01a83430b0a 0x16cc21941cf8622)) (q (w 0x48604e81208473 0xd412a83110bcd 0x29a127c36b0106 0xc2418940a7802a) (w 0x94633985fd0cea 0x29c192836b0239 0x121418f429f813a 0xf1c4d94303834e)))))) (q (q (q (q (q (w 0xfa42df85370606 0xbd423084651452 0x17c01582eb088e 0xfaa181c041056e) (w 0xc0a189c779080a 0xdac189829f0106 0xbca14fc015014e 0x29c1b5829f056e)) (q (w 0x13bc4148172853f 0xadc1d182ea8607 0xa7c04183030cd6 0xa44053836706d6) (w 0x1a3a148c0a706d6 0x145441180ed1366 0x11940ad859f0b32 0x111c1d584610762))) (q (q (w 0xacc35080290056 0x22d417a88650082 0xa4419188b50f3a 0x274053836b0106) (w 0x19c403086788523 0x1862030c5fd0cea 0x16a404f86130d46 0x3b214fc1310686)) (q (w 0x48c30842eb8dfe 0xa7c45b83c68247 0x13ac03082eb0246 0x21fc51483f10b7e) (w 0x20c0908505088e 0x102c191836b002a 0x18614880a70652 0x182091c3bf0c69)))) (q (q (q (w 0x26241964061856a 0x6c214fc6730cea 0x4c422381b189e2 0xbae0e081fd024e) (w 0xa7e1488061053d 0x198404182eb0765 0x101c1b5829f0942 0x5433883e90a92)) (q (w 0x145a14fc0a70522 0x17c02b84471366 0x1a8c33c42eb8082 0x206c22383038262) (w 0x204424a81cb0cc6 0xc4433a82eb053e 0xd0c2e785a90ce6 0xa4400a86610ce2))) (q (q (w 0x78410f853c853f 0x7ec0fe807702f6 0x163c2a483a10736 0xfec1f883e9077a) (w 0xa7413c8297132a 0x4fc44c82c9024e 0x19ac332866d0622 0x111a03bc325083e)) (q (w 0x111c4d986c70536 0x19d403b804100be 0x18404183250f3a 0xa4433980150cc2) (w 0xdac1b3899f05ea 0x1de04e80a7053e 0x1dc09fc40b02b1 0x1de14880a7053e))))) (q (q (q (q (w 0x51a13cc4f10359 0x40c3b5893910fe 0x20a402b82f30062 0x5404180a1100e) (w 0x13bc148840b00ee 0x184053836706d6 0x6c602f81b0828f 0x13ac219810303b9)) (q (w 0x2840d8844707e2 0x1841b580770106 0x40e00a80a7028e 0xbcc21a80b705cd) (w 0x20c08183c70082 0x40e03b80a706d6 0x12c30382990ea5 0x206c22388b7008a))) (q (q (w 0x10d41e385490432 0x27408e404587d2 0x21fc24b822e823b 0xbca0a3c05f0056) (w 0xf4a0a3c14705ce 0x47402281470052 0x40c19280770106 0x11600a80a706d6)) (q (w 0x111a08ec08302e5 0x13ac020843304f2 0xc943ce83f1078e 0x20c022811d013a) (w 0xdac081807700c2 0x62c3094045814e 0x1814303860f0bfe 0x1de34c86d680c3)))) (q (q (q (w 0x1dc41e82ff0c6d 0x101c1d9822f0942 0xd0c3ad83f10b1e 0xe6a03bca290b7e) (w 0x7f42f681310152 0xfc42c780770382 0x182a03bc34309ce 0x180c35986430772)) (q (w 0x1f3403b80a78d7a 0x1de0d683f1088e 0x1dc4d082f502e1 0xc4019810101f6) (w 0x54188808300ba 0xd9c1b584ef053a 0x1de02281cf056a 0x1dc0808829100d))) (q (q (w 0xadc0e7836b008a 0xbca03bc04501fe 0x11403b824f01e6 0x1de184831e808b) (w 0x2741b4838f0f2d 0x198c098858c8153 0x139c11c86710cc2 0x5410240f38686)) (q (w 0x47604e82528207 0x1d220a3c09d0ec1 0x2742cd4173813a 0x6c604e8814835b) (w 0x19020e7c09d06c9 0x27409d4205813a 0x8e604e879c8277 0x37a127c09d08b1))))))) (q (q (q (q (q (q (w 0x27414540df813a 0x27604e80e284a7 0xc82046c08d069d 0x179c19980790f36) (w 0x10d4026825f0c4e 0x1bc05840e3878e 0xe2037c2c1015e 0x13ac03380eb01b6)) (q (w 0x13e41f8803989fa 0x104c23584690aca 0x6e41448339090a 0x1c42008008815f) (w 0x3ac034810d0022 0x13fc29581a701da 0x2bc2e485370a2a 0xd1c0dc835d02b6))) (q (q (w 0xe427a801a8023 0x121c0c781550156 0x3b41ae815b090a 0x1f342df806700d2) (w 0x14d429784fd09d6 0x13d401c401b8372 0xd740ad80ab0012 0x1a427587cd01da)) (q (w 0x7ac0b083f109fa 0xc121801b034e 0x1040dc8011048a 0x8fc120849a8007) (w 0x245c022830a8013 0x8fc12088788023 0x17941a8401b8aba 0x8ec42c403986f6)))) (q (q (q (w 0x15dc3a340678482 0x1a611e823b07e6 0x3bc37480090809 0x1b84371801104e2) (w 0x16a42db806711a2 0x90411e834307e6 0x8ec01c40098dca 0x2436d86e9047e)) (q (w 0x1a436c40098d2a 0x1ba2004c6e50012 0x8ec1a185a9121e 0xe637286e10482) (w 0x2dc1d080d90db9 0x19e11f823d12fa 0x1b8c1f985b711a1 0x90411e806700d3))) (q (q (w 0x241f8858f0dca 0x19e11f82410efa 0x6e033801b0d85 0x22033c7470db1) (w 0xe400d84050d2e 0x1b9411e823b00ce 0x8f403483f10af2 0x1ab2004c6e50482)) (q (w 0x1f6a004c009002a 0x248a00dc01102e6 0xe6202811b03aa 0xe400f813d03b1) (w 0x27b200fc4050c9e 0x139201cc009010a 0x1d5c038801304fe 0xbec02785a70166))))) (q (q (q (q (w 0x42431440678012 0x12ba042c60900d3 0x4640a240ab8566 0x2ce187835e815f) (w 0x95413885610069 0x474129854081b7 0x764226801e8233 0xaac08d8140803f)) (q (w 0x1704166817d003e 0x17cc19281190492 0xc941b7401f880a 0x7a08cc2530232) (w 0x46420282cd03a6 0x1704019850b002a 0x6b200fc4050232 0x24ba08cc0350106))) (q (q (w 0x179c1bc80c1001e 0xc5c0a683c7086a 0x54c0fc411b8012 0x61c0b380f50126) (w 0x12341cc83bd08a6 0x139c1f785ab07fa 0x2406083430b52 0x44c486868881eb)) (q (w 0xbf4092413d821a 0x5ea092c197007e 0x11ec10082f90852 0x9f402441418012) (w 0x51600483ed02f6 0xb9426c82f91265 0xf1c2bc809305c2 0x81a0a9c00907e2)))) (q (q (q (w 0x4242ef41558f4e 0x5ce16a837508f6 0x8b2077c27101dd 0xc60bf86470062) (w 0x5f62aa82d908f5 0x7f4010813509bd 0x5fe0048097123a 0x60606f81811169)) (q (w 0x1cda0c7c20f0e7d 0x1d540aa419787fa 0x3fc514859301f6 0x74e098808c82ab) (w 0x136a0eac0091075 0x2400241f98012 0x8ee00484de800b 0xf9a11ec00909c1))) (q (q (w 0x24296423f8012 0x90e00487f28483 0x91a122c0090ac9 0x2426a42478012) (w 0x94e00484d88493 0x7a213cc00907ed 0x2448241e98012 0x2b600480ac8513)) (q (w 0x59a03ec00900f9 0x2447241678012 0xa460048a368517 0x154212cc00904b1) (w 0x2421442978012 0x7be00481ee8537 0xf0a14fc0090911 0x2406242ab8012)))))) (q (q (q (q (q (w 0x636004818c818b 0xe0a0e8c00903a1 0x2424f42b78012 0xa0600482808593) (w 0x842166c0091205 0x2429242118012 0xde004803685b3 0x62a173c00907e9)) (q (w 0x240bd418b8012 0xbae00484f282f7 0x38a097c009025d 0x2403740e38012) (w 0xc7c2ce83e88013 0x177a037c6bd088e 0x15e404184510202 0x1bdc06983f107c2))) (q (q (w 0x5435e818f0022 0x213c4b3844685ff 0x20042bc83a10d36 0xc441f783f10542) (w 0x95431c836f0e2a 0xc2e13887370dee 0x111a0d5c1790355 0x7f409381ab04ba)) (q (w 0x5435e83e90a92 0x20c33a86f70382 0x6ae13880d9040a 0x11c22387c70c29) (w 0x1c5415082e50d36 0x9541f885790356 0x9c439b86750dee 0xac6158891a8357)))) (q (q (q (w 0x195c17f83750a7d 0x3fc31b42e581f6 0xc40d582e585ca 0x70417241ab8382) (w 0x8a4158871485cb 0x20c1ba814706ce 0x185c0d5822e8563 0xbfe194836d01b2)) (q (w 0xbfc189c84f0869 0x40c05086570562 0xac60418675002a 0xbfe06c8617045d) (w 0x20c07281030625 0x1af40c7806e8627 0x177c315418f802a 0xac01988990202))) (q (q (w 0xb9417f822f0e2a 0x26d40c742e581a6 0x20c04d863705ca 0xad412583d48137) (w 0x36448d83a91142 0xac418981030652 0x81204dc09b0cea 0x1e9c1a4418f81b2)) (q (w 0x802125c715109e 0x92e3d3824b07ca 0xac604d818f020a 0x704223831f03f9) (w 0x18dc044822b1272 0xfa42a486bd0562 0x33412542b1802a 0x33604d818f0562))))) (q (q (q (q (w 0xdc40d682e90049 0x8ac11681ab0056 0x9604d818f019a 0x24e4223887f0425) (w 0x9401880e5002a 0x3340d58373092e 0x84a0d5c09b031e 0x5e40158447035a)) (q (w 0xc401281ab045e 0x26c0c780e5019a 0x940aa8674804b 0x10d2012c09b031e) (w 0x5435e86370112 0xc2c1b841558cea 0x6b437b815502e6 0x19d406680290062))) (q (q (w 0x26c01280b701a6 0xc60728762804b 0x26e00885d511b1 0x141a066c2b50361) (w 0x15c0c9415585ea 0x143c2ad41738082 0x25c2f3418f812e 0x17c3f181b08327)) (q (w 0x182c301405f856a 0x1842fe41ab8d7a 0x7fc0b980770c2a 0xac02b81ab045a) (w 0xfc43e680cd00ba 0x102405283e90a6e 0xad4257805f088e 0xeac1d8801b002a)))) (q (q (q (w 0xc24001401b856a 0xe30186bd0d76 0x17f4338813108e9 0x172a030c6610cea) (w 0x33402b80030082 0x111c00a801b006a 0x1e0c0ff400380be 0x33402e80570006)) (q (w 0xe15a83ab0762 0x15aa030c061088d 0x1de0c0843f05ea 0x6ac18481b91345) (w 0x111c03b86030d7a 0x191c0308465006a 0xec4001802b08c2 0xb3c1d783110756))) (q (q (w 0x10402b805d0036 0xad400a805f019a 0x76408f88268007 0x1024127864b0032) (w 0x294230827309ae 0xa40178015056a 0x18f200cc00301b2 0x1be4302401b8aa6)) (q (w 0x3ac2e388b70c26 0xae22383f109d6 0x13ac04b88b701d5 0x165401a83f1060e) (w 0x33c05b80150056 0x64203800301b2 0x1aa015c05f088e 0x8e409082770526)))))))) (q (q (q (q (q (q (q (w 0xad42ca85f3064e 0x101c01580230052 0x5400180d90032 0x15cc23482a28047) (w 0x1aac11e8955077a 0x1dcc35d86bd142e 0x16ac04b80910cfa 0x2dc0a4405787de)) (q (w 0x3641f484ed019e 0x111c00c80150006 0xf3c146406180be 0x1afc098823d0876) (w 0x1be436986cf0cfe 0x1ac084863480d7 0x15c030808f0112 0x13ac2d480eb0016))) (q (q (w 0x8c1f88343086a 0x2dc1ca82d50056 0x36400c805f088e 0xd8a011c0150006) (w 0x7bc2be82650016 0x161c0db803509ba 0x16540f181c90312 0x1d941f8816f0a22)) (q (w 0x59409886f907f2 0x19cc33886630cea 0xe54330866d0cba 0x5400c8023080e) (w 0x36405b805f088e 0x11ca00cc00301aa 0x1be4339846108ca 0xbc05b805f088e)))) (q (q (q (w 0x5433082ef05ea 0x33c31e8029056a 0xc06c80d50cc6 0x280c11a87648047) (w 0x111c31e86630046 0x36406780b700be 0x8e001801901aa 0x190c35582350a41)) (q (w 0x17bc015c447142e 0x36406780b700be 0x6444c80350046 0x540018029056a) (w 0x1e3c1d8819480af 0x2dc04b818f0622 0xbbc17a82f304aa 0x15c44c80350046))) (q (q (w 0x640018029056a 0x190c23986aa8033 0x15c23084650032 0xa406c82ef05ea) (w 0x54001802f019e 0x20c0764003856a 0x8e19483a88033 0x202a014c2490485)) (q (w 0x59a017c0870ba6 0x11241644057830e 0x9ec160830e80bf 0xd4c003800880c3) (w 0x2c407487c5040e 0x22428184eb0f9a 0x1bec1078628800f 0x1ae12484dc8013))))) (q (q (q (q (w 0x165a03bc2fb067d 0x7fa058c25f06fa 0x93404e40cd8762 0x414324409d8022) (w 0x134060823c819f 0xdc01c83c7086a 0x7fa01bc67d0d6a 0x15e417b82e1057e)) (q (w 0x9240bd403987e2 0x1d14170800f04fa 0x134a06ac0c1072e 0xe0410040d9876e) (w 0xe04121411f8486 0x14ca090c29b0282 0x50630c866f0716 0x1372043c0870ce9))) (q (q (w 0x57c2488249082a 0x526300810f0396 0x13a20b9c2530ad1 0x20c0fd4181846e) (w 0x1242017c131005e 0x420c3c45f0a9e 0x472054c1ad0152 0xdd4008418f84de)) (q (w 0xdc40e78372832b 0x11c426884bc8357 0xe1c24084c30522 0x1c7c345873b08fa) (w 0x25bc1a441b98e6e 0x83425e41c9886a 0xe040c6807b0512 0x154c42f83c9070e)))) (q (q (q (w 0x1c7c34584a30a7e 0x1ee51485e30bb2 0x1ea0c6c3110bed 0x41432a83c90302) (w 0x1ee39d80150d76 0x8a0c0c5450de9 0x245432a859501a2 0x73e100853f0762)) (q (w 0xe4c17d81b90fc1 0xe04121851b0806 0x1c7c0e784c5070e 0x101c39d83550d76) (w 0x16fc2c9847d0e6e 0xd0c2d48a290bb2 0x6e603d80150e5e 0x164c2a3858b0241))) (q (q (w 0x1ce438941cf9452 0x1bd43f083b1039e 0x1a2c1ba83870022 0x19cc00a86bb0e3e) (w 0x6e403d873b01fe 0x73e51485930da2 0x10415483e30e25 0x4405487db028e)) (q (w 0x11ec2a282f50dea 0x6e407f8673039e 0x1cdc1f884eb0da2 0x19541d286f4839f) (w 0x1cdc07f81030006 0x23641ba818083b3 0x1cdc19481d90c72 0x10d20c0c1b900f6)))))) (q (q (q (q (q (w 0x15e41da80d50242 0xbec1f8838703fe 0x1c7c34586f50a8a 0x10c43e841d98e6e) (w 0xdd446c81770622 0x167c28a80190022 0xdd40208915040e 0x1c4c0ec80110152)) (q (w 0x1ec0dc81cf0302 0x19cc00a86bb0e76 0x8a449b401981fe 0x6438280970e26) (w 0x3fc33980150d76 0x5de1bd873a8153 0x2a600c87050152 0x5de00c81770e09))) (q (q (w 0xd7a0c0c3c9126d 0x14542c1855b1162 0x5dc103859f0b26 0x1aec00c8705012e) (w 0x2a407f8673002a 0x4141ea41b98302 0xc4405b81b91142 0x142bf83210662)) (q (w 0xd8421f800f0d16 0x14542ad807900f6 0xd7c05483950b3e 0x60410385930b06) (w 0x19cc00a86bb012e 0x6600c870501fe 0x6203cc0b70d61 0x1ee091801982ee)))) (q (q (q (w 0x7f2054c04d00f9 0x152402081239392 0x1cda0bbc3e9078e 0xc37a807b0a8a) (w 0x60617a847a80f7 0x41c30983090e6d 0x80423d83b90caa 0x18d41df807b0e26)) (q (w 0x30421a40198032 0x34007828c80f7 0x53c0a581a28373 0x2441ad82788347) (w 0x5f60be83c6839f 0x9ec00782c10165 0x10d41e382010b0e 0x1c3423d83f10aaa))) (q (q (w 0x182059c14d0d0a 0x80423d86ef0d02 0x10d41e3800f02fa 0xd841f8858706be) (w 0x5ea030c3f10b0e 0xf7c13d82230a3a 0xfc4100847b0b0e 0x76616d88d0829b)) (q (w 0x148a057c015015d 0x83409bc1370476 0x15240e58a0503fa 0x5ec30541e387d2) (w 0x8f2103c249059a 0xb0c1648091012a 0xeb204ac14d0236 0x17c3f0414d8762))))) (q (q (q (q (w 0xc1423d405f839e 0x1aec12b86b28427 0x43c08681a88447 0x28c3b380948453) (w 0x25618b83ef0b9a 0x28c04a80970235 0xc5c1f785cd0916 0x1fb41694095806a)) (q (w 0x1bec2af8618845f 0xfc43ba84eb0cf2 0x1bec13082e2846b 0x1dd42bc835b0cf2) (w 0x8d61f8823508f6 0x8de04b806d0d5d 0x1a4439a80e30df5 0xb22125c06106f6))) (q (q (w 0x8f42d241cf839e 0x216c395424d8806 0x190c14086b2849f 0x95e35a867d0d56) (w 0x9860ff82d7073d 0x1aac090c0b50241 0x1f342c586cb0dae 0xedc130426587e2)) (q (w 0x9861f884eb01d6 0x15b207bc37501ed 0x1b44394828305ba 0xedc1dd86cb0dae) (w 0x30606180c10b16 0xf8a0cac1950069 0x4411340018002 0x3bc008426f86ea)))) (q (q (q (w 0xbdc1e2815a81df 0x5a411d852884e7 0x14542bc80f682d3 0x3de1f483f108f6) (w 0x13417c825b05bd 0xffc2d1823b0516 0xeac188829d092a 0x96e22783b10752)) (q (w 0x164c03e82730591 0x5f45148435009a 0x1b0404b8277878e 0x3da13cc72b0d22) (w 0x104c47140f785fa 0xe0416c427b8822 0xa0613980b5048a 0x10d41d880b70045))) (q (q (w 0x236404182838402 0xa26008832906ea 0xd2149c09301d9 0x1e421a429b840a) (w 0x25c151c37b00f3 0xf1c05484348553 0x24c047823c8153 0xaa401a42b18152)) (q (w 0xb3e01180348553 0x30c14f870d09b9 0x24415f88da85b3 0x246005828f0ef6) (w 0xfc42c780c304c1 0xbec06a87e084c3 0xc440458034857f 0x20c04b829a8117))))))) (q (q (q (w 0x8e4401811c8537 0x1884319848f023b 0x20c35c86110112 0xb6e03b873e8473) (w 0xb763f083b108b9 0xedc47a83750391 0x105420984cc85bf 0xb962ed827a85c3)) (q (w 0xa4a174c4250d89 0x6941244293809a 0x7fc150814504c6 0xba4368847b0092) (w 0x1b2c33f86cf0d8a 0x14541d380ec8093 0x5162c985750b3e 0x97c071805f0a89))) (q (w 0x1b2c36786d305d2 0xfc42bc8a290b26 0x17e1a185a9027a 0x43c08980c70d15) (w 0x9dc13981ce81c7 0x1aac33e82d31386 0x28a42c986af0d6a 0x9ec3f10af2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663473045342135771150),(1,1794255),(2,220454363217926),(3,1062182780099225830383681789977),(4,927825091356991543),(8,127008090284239),(10,183),(11,986406528108871734),(12,1917034),(13,86871888232478),(14,932356183070220359),(15,1058472920454709362),(16,1819518574713471015),(17,990912328974418034),(18,118210050277488),(19,86446239810705904330072086),(20,30226244885683268952932358),(21,70729023456002026835984410),(23,7261870225915882372859095769604143),(24,981886983817388059),(26,1753174),(27,6715024713830700933145),(28,5302231054),(29,6107562013),(30,963870386419859479),(31,113260167823448),(34,14161666199),(36,70730646877573497041141791),(41,1288072927291629590),(42,15772278959),(43,4021651442138723008518),(44,66528171483165),(45,517973337956999210),(47,4665464296355326649281989157797919),(48,927789907588669462),(49,1414162722278776874),(51,2292172283451744102246786865053727),(52,113259429085208),(53,30225064149929771279728646),(54,71032472395981558443851799),(55,8486322024703603441686),(59,8080619722334240235534),(60,986336702744485910),(61,50029859618835),(62,15089702383366206349318),(63,481917599077490714),(64,1558295504352665629),(66,113254932348944),(67,5829716119477885009950),(69,12618536832744187748377),(70,11437526309087280939033),(72,3858185466848698294028083097479201133080797199),(74,4422095188154644040071282854314015),(76,118477903405421912725274630),(77,8523377664983972364403),(78,8671010166568365187224),(79,4169428061659701960721),(81,203417369329699),(82,129207784661199),(83,12987489712676319395894),(84,15089792469102850465814),(85,8670956121173276180594),(86,14942272545964605792262),(87,129208052736173),(88,3800421135784538742798),(89,8043298378478862458902),(90,193522167308361),(94,1558295503815794717),(96,871580516680057425146258120731),(98,27202970916779489044348934),(99,62129588420650),(101,119852807954519),(102,1810512),(103,113259965956124),(106,55497297295264956514134079960275738651),(108,66528171884635),(109,8523328116583991533599),(111,1058466322848104590),(112,193521630535697),(113,15704399907),(116,157232243359766),(117,157232243359758),(118,157232243326990),(119,127008761372879),(120,8486430102296889712670),(121,4665494006918778561878724394213398),(122,10688513161489111981268767336894274006150851846171),(123,118202801840145),(124,1277980),(126,777520042879117319142489129015),(129,10604486807),(133,94908277736063161128828978),(139,14905419600110310195234),(140,1040445322906222615),(141,284757040001736913736708644886),(142,7933054828629254611086),(143,14315218391735279910984),(144,58488486233713854094288963519931211799),(145,11437769533703728807958),(146,64685132110586143599943759),(149,3210093800229515288601),(150,13208413748962376736809),(151,264949393729525270725957795871),(153,11744403471),(155,30829305680793253087166470),(156,13909362977973501091862),(157,69823546729544850863652978),(158,7600896327960423219231),(159,1053969320827805811),(160,5608458773932340879376),(161,85771571306524),(162,106695673542748772845740046),(163,119311441690777),(164,503637011892226689829007205183768970280966),(166,986399379404070995),(169,2069018729138242771878410778198030),(170,114906549280816),(171,14020579458185006104636),(172,1040455773166624883),(173,23623073872),(179,2140029502325308669958),(180,32038231518424479794610182),(181,1819512527466627115),(182,571996609764109550677863374870),(183,463901001343385614),(184,14631010384),(185,179772432990214),(186,193527872159836),(187,788160174715297814),(189,1747451637243011144),(190,396364601266266134),(191,51509958133631061579194132508990234642),(192,1712216),(195,276895188119542529707702894009510433681369394770706466),(197,279806791333785190817274806303),(198,116006262300722),(199,1040449725651321031),(200,100953386305342292135370766),(201,391858252256043039),(202,127007485272150),(203,1053905542240329827),(205,7583539217),(207,3288653839),(209,1360118426701742121),(210,50032745373715),(213,968387732626915470),(214,1040449725315334286),(216,986402131404865678),(217,120409074057373),(220,517972787932028935),(222,66499000275189672045895722),(225,7600878292668978028559),(227,102264849514512),(228,7969961764346052993050),(232,4206118886174890352646),(233,93696215596118192817561625),(234,264949393471234821048244518918),(235,128653464543262),(236,109411956121223640170160143),(237,100067639189619),(238,10552519497145680912406),(241,20106906165908874219174759964470296582),(244,7707612789455434058513330266013768),(245,11142342353119804121105),(246,1017933926738862194),(247,30225322453892447099748358),(252,218255339962374),(255,753744),(256,753752),(257,113260301525022),(258,986406526230118514),(259,479136349998588107522163215959571717808134),(264,299611715936415142285970522137),(265,7584022601),(273,579421831557859770564293869599),(274,14362214489),(275,117660227149882),(276,166029410197518),(279,117661570089014),(282,927828394321305680),(283,581898014753630906328421752855),(284,319903644571791598959655585270308098203664),(285,222653386473478),(286,224852409729030),(287,15090724729618878947342),(288,1824012830304206920),(289,1747451636638908488),(290,1837523629186318408),(291,1769969634775760968),(292,213857293451270),(293,69520835199859387263082518),(294,4206335084794386464774),(295,25233760344),(296,1053929183887818782),(297,216056316706822),(299,8043618185734082969631),(300,8276050094276458866470414835114060),(301,276897381643281205193666166389141507499139108134182930),(302,43433863667734),(304,50033081147423),(306,460568704096617165563743166487),(307,12027664488512367419398),(308,12027736546106405347334),(309,1585346241725431895),(310,43432789884945),(311,1040445325859037242),(313,23622967373),(314,1035946125889749142),(316,6715155322619619139615),(317,202317723639887),(320,1837662170134642767),(321,8080642240882736881686),(322,544997684231725112),(324,8523382168583599439903),(325,222657816272968),(326,517972787932479526),(327,517964540790104090),(328,224307083714632),(329,1288072927828500487),(330,3357676757270472679438),(331,14942074387581001416719),(332,8486322008206566809616),(333,8080367521303252688919),(335,14351832620417824284678),(337,986354844686344214),(338,1486246156383649867),(339,1486246157188956235),(340,986405974258933791),(341,1837523629790265373),(342,355814610286403609),(343,1058466873409683661),(344,15089792469104259776543),(347,1837523629521862681),(348,14564114486),(350,1486237360491970635),(351,58492806419148593447383702105800040475),(353,6107537434),(354,517946946456313882),(355,226506979254320),(356,1837523629521952844),(357,12214255646),(358,23575750736072334194630662),(359,990912324880449622),(360,117659959287959),(361,113261912195126),(364,4421711386238358975924283461820422),(365,8080619726182530932750),(366,106394143082208534408863823),(367,118203607146522),(368,25502195772),(369,1504246261309030414),(370,7584129103),(371,224307956187224),(372,113262180573242),(373,247614909260620719114252640262),(385,7261493861920498951963019883962398),(390,129206576603295),(397,13825671260),(398,12470404365078758055954),(399,1035927977369919527),(404,120410953375858),(405,14362542169),(406,63779258589276),(407,13651644583309428523058),(414,126454374121496),(416,102265117949976),(417,420),(421,8634058098081557733406),(422,113257550340174),(428,50033618018335),(430,193521630511121),(443,544998782736457753),(447,12618117929805699014681),(450,59489078611643519304379446552884011050),(452,12322785372643577421855),(456,517976086736068650),(457,59485062437019639940397353020015870024),(462,1035907085977919535),(466,7583948829),(477,23623065688),(478,58830449360938),(483,2080555022),(488,66528171720760),(491,1288061931101593622),(492,981863891188031569),(493,1630431714076123171),(494,4464621029225755238425),(496,30790016974870),(500,432),(503,416),(504,428),(505,424),(508,32438948806682),(511,194620672491619),(513,194621209395299),(514,129208120270962),(515,15705358563),(516,15436898419),(517,15705333875),(525,846816880043695580120248672326),(528,702645112874147868),(533,6174711891),(538,2080587798),(543,1288077325875011598),(546,13282160193960348811304),(547,1425454),(549,1711434386102509621),(554,193522167373853),(559,11437526291494759424041),(561,13577839566227331530800),(567,6288294709540321106910483858055195),(573,720976),(588,134155586912370),(594,113259429085212),(596,1666395090622799925),(600,963883580156223566),(601,16443408564),(603,4464621029224211488785),(610,202317723664461),(613,193524315070494),(617,66528171884636),(625,15089887040847405711394),(627,3449143),(629,3514655),(630,3547451),(635,981886980864598043),(640,481918149437308975),(642,113813011087535),(644,124259646742642),(648,26391433527334),(649,1058470171944542317),(650,3547423),(651,463901001410535438),(656,32989308600346),(664,23623041053),(665,66527433523256),(667,3547439),(669,8670987648570161225843),(671,720925),(674,7584022607),(675,50031738740758),(676,3547447),(678,3350841),(681,655389),(683,1035930179346415677),(685,1288077325875011610),(689,63779258589244),(691,1414180314733232157),(695,32040223946947669793529928),(700,3514703),(702,3187027),(705,3383639),(706,3449175),(707,3514711),(709,193520154042445),(711,3514715),(712,70730646787462470421659686),(714,8338914727845095194738),(723,4169360520859430936598),(724,3449191),(725,3416427),(728,1711431637256331309),(730,1058470171944501402),(731,3481963),(734,1099002568590942322),(737,508966138500808783),(739,1288055334031802385),(743,3449203),(744,66528306159728),(750,119857371873310),(751,13825605713),(752,193521630511183),(757,311),(758,8486484158686758821927),(760,193521630535759),(761,1017928976990388338),(762,43433863667738),(763,63779392602162),(768,3652689537967054798854),(773,193521630543889),(779,120410953048178),(784,1058459725644046478),(789,745552),(792,15772115098),(796,986407080079573106),(807,1058473471284396146),(815,517946396431958042),(829,1504264403250921486),(833,50031738740750),(839,13577515286163439878174),(847,927828394320977935),(849,108203325485551235583762470),(851,113812741693455),(852,13577857593823336398878),(856,986372986695770134),(874,100065289355292),(883,113262180630586),(892,4243233054552609906714),(894,119857371283486),(897,126453568815128),(900,69823436008529866393845783),(901,1540278906014588953),(915,8043618185734217187342),(916,193522167414871),(921,55009371775236660860805142),(931,1504264403250921542),(933,8043600154838469697559),(934,8043708259925788049435),(935,7600878300365559554063),(936,126454038577241),(938,10201464921),(940,927828392173494287),(942,119857035821072),(943,529893348768790964247219265566),(947,8043618185727237677083),(948,8486484160886587252763),(951,1558361475721683018),(952,8634112156672665083962),(953,8634112154473641828406),(954,8120885328),(955,91277847448039477437923375),(960,126453501706321),(961,86871082934302),(964,3481959),(965,86871619870750),(967,1058466873409683663),(976,11142297321521979711530),(987,11142315338119512449038),(992,7600896314770914394139),(998,3514721),(1005,1040449725382910154),(1006,3481903),(1008,193521630543951),(1014,117659958714422),(1029,13208413754460270542886),(1032,8633787858466026315806),(1038,8486340030308973068315),(1040,977394931881607310),(1045,12550791338),(1047,1058472916629209118),(1050,1612398074918617126),(1054,1693419988129865753),(1055,86869271273502),(1056,11142315338119445266446),(1059,1666398390298755122),(1064,85772108242972),(1065,119856968712281),(1068,13208332681418425950255),(1072,15772434587),(1074,1058466322848465038),(1082,14631010397),(1087,8523413693780991590574),(1088,1288079525166702614),(1097,1711429987989159996),(1100,1040449725315760270),(1104,120410617782426),(1118,1288077324264357913),(1127,14765744338),(1128,1630365194696540234),(1129,190221619118106),(1132,1040449725517127830),(1135,1657386792527913033),(1146,745560),(1147,113810125045910),(1160,990912328639144093),(1161,128656685768782),(1164,108203104088588605979025455),(1170,990912328102273183),(1172,11437499272096421175334),(1182,14020070494803673833564),(1195,120960977551517),(1197,13208386729564038815782),(1198,120960977182795),(1220,119857371389982),(1222,120409073991839),(1230,13872987473606244515896),(1238,127006881923177),(1241,711647909250457630),(1245,1711427238203187229),(1246,11745214507),(1249,113261912137782),(1250,6715317436811363737627),(1252,11745214503),(1253,129207784276138),(1260,86871149625372),(1266,100063410806838),(1268,13872496542763753201720),(1273,7600896314764337471503),(1274,129207314825403),(1282,11437499272096421175318),(1286,8486430115490425069607),(1290,963870386016215063),(1291,8633913996085943459883),(1292,711654509138894875),(1300,413),(1309,981886981401468955),(1318,119857304256528),(1320,113260167405646),(1321,10469900381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x4de0a5810d026d 0x52e4408a4d03b9 0x28a405485930501 0x1bb42a3870d0d0a) (w 0x302054c5470e32 0x30651484350b26 0x17cc2c782d70edd 0xfc41e3862b076e)) (q (w 0x1b1406084050d92 0x2a600a80a90d92 0x1a1438682b10501 0x28a42c982610e32) (w 0x1bb43a682de8183 0x1b120e7c0e50182 0x73c33f86c904ca 0x1bb2054c0150152))) (q (q (w 0x73e2a380cb02fa 0x73c113817d0d89 0x2a60548035012e 0x1a0c31181090385) (w 0x1acc35786ab006e 0x2a600a80a9039f 0x78a12fc1090c49 0x28ec05f8685001a)) (q (w 0x10d42a3802703fa 0x139c1f884eb078e 0xb7a013c1cb0686 0x3dc3ae41e38186) (w 0xd40f186ed0e96 0x107c00a8027012e 0x5ec08f40278152 0xa4c132807b0492)))) (q (q (q (w 0x1b2436280b50b16 0x9c365867f0dae 0x28a41f8859309d6 0x540e74027802a) (w 0x4cc0754027804e 0x111c1f884eb0cbe 0xbe425382428153 0x124c171829f082a)) (q (w 0xdc418882550146 0x173c1f8857906de 0x41430f411f8686 0x1f414841338c7e) (w 0x80412782f90266 0xe408f837508f6 0x20c05480e70172 0x17640e580890126))) (q (q (w 0xb940c540a99452 0x1edc0948189037e 0x54c15385011082 0x1f414f85730a72) (w 0x13c11485f50072 0xfa407b85370152 0x25c1ca841f0396 0xa02054c093011e)) (q (w 0x19fc365811f847a 0x24c0478a290b26 0x25c01a80a90dae 0xc8c0c740a9804e) (w 0x111a099c36f06e2 0x97427380410246 0x48e0e58343078e 0x49c0fd820f04bd))))) (q (q (q (q (w 0x11c2238605035e 0xf1c12e84e70082 0x2a409186d70686 0x72c082810a808f) (w 0x18a41f484ed0d8a 0x2a602380e50112 0xf843e081050011 0x1b140e580a9086a)) (q (w 0x233a023c0e5008e 0x18e41ba82010762 0x11c01380830652 0x812054c097006a) (w 0xdec13c410b8206 0x3e4085803502fa 0x5421a80b70172 0x89a085c02701ca))) (q (q (w 0x11ec05b83b10046 0x42c174843503fe 0x42e0548047004e 0x22841ba83cb0275) (w 0xd419482830046 0x10d405b87c10546 0x2a408586fb01ca 0x7f2023c027008e)) (q (w 0x72c50280bf026e 0x5402c86d48153 0x1b0435780f70c06 0x4243014059802a) (w 0xd401e877505fa 0x1abc35580e500b2 0x16602380150d82 0xf1c1eb86d50385)))) (q (q (q (w 0x1aac1f884eb00b2 0x8ba02cc015008e 0x9c0238059002e 0x26c01a4027802a) (w 0xc0138083012e 0x6041784047804e 0x166008827106ea 0x16401a837b0165)) (q (w 0xf1c21a80411476 0x4fa02cc047004e 0xf1c138804110ca 0xf1c353847a8137) (w 0x26e04d802681ef 0x9bc06dc0db01ed 0x11c01381770396 0x7942a5821681ef))) (q (q (w 0x1a4428081a3052e 0x72c50280bf02ca 0xd4113837b06fa 0x2dc06f801901b6) (w 0x10d427385370082 0x9c1a183e9078e 0x111c02380590136 0x254359404781ee)) (q (w 0xb5420f8003002a 0x5401382b90022 0x11543214047808e 0x1aac1ac86b280b3) (w 0xd40138003002a 0xa742828446812b 0x10418882950002 0x6b446c86b30d76)))))) (q (q (q (q (q (w 0x2541388017003e 0x11c013841f0106 0x1d9a000c0150d56 0x1b0401a84350546) (w 0x5c2a386b2812b 0x1aac0238001012a 0xc0134001802a 0x26e15186d6808f)) (q (w 0x25c013837b01b5 0x14ca085c00101ef 0x1c62091c127135a 0x25c02385470216) (w 0xd2023c001006a 0x11c36b800101ee 0x6b401687da808f 0x36c23d808305ea))) (q (q (w 0x11c00883750002 0x51c0994001804e 0x9c15d8028804f 0x1bbc041808f0126) (w 0x4e441e40278d02 0x1c6431684a3041e 0x414018402d8e96 0x1af450b80c6808f)) (q (w 0x4ba07bc7730d76 0x11bc08681310e36 0x59407b81cb0df2 0xfa429b834309ce) (w 0x3de00c80150002 0x180c08389c50055 0x640b286bd03d6 0x541f48537088e)))) (q (q (q (w 0x42e38d818a8057 0x7f410d82e103dd 0x1ddc09881b7036a 0x85a086c0e30216) (w 0x68c031854b06fa 0x1bc14b86b10546 0x59400a810d0d1a 0x139c51485e30032)) (q (w 0xfa427685370686 0x156c05f80b7012e 0xfc4275843f0096 0x6d40f74063888e) (w 0x18c015406f836e 0x111c07b8595006a 0x18e0008015080e 0x13dc342870d0315))) (q (q (w 0x103c21140f78186 0x16a4085806f0822 0x59428881110686 0x43616f87148217) (w 0xd404981f50216 0x3dc2ad843500fe 0x401583f109d6 0xae03184470032)) (q (w 0xa7424a814d1125 0xe44468821f043a 0x18e05b86b90ee6 0x1fb4073823f05cd) (w 0x18c2ca8035012a 0x1af433e86b50032 0xfc42758a290bc6 0xfbc2d583430b9e))))) (q (q (q (q (w 0x18e00a8001080e 0xac00c89bd0721 0x400a86bd0d72 0x153410a407f8082) (w 0xa1422582e7029e 0x22f436087ed08c6 0x3ac03f8595006a 0x1ae400c846700c6)) (q (w 0x178c2df86bd0d6a 0x101c1f884eb1452 0x188a031c001002a 0x180c1ae82eb020a) (w 0xb0c2c9800b020e 0x28a412b87270a8e 0x1af433e86b501ca 0x5403187670d66))) (q (q (w 0x39419e881c80c7 0xcdc18e407f8002 0xff404ac4950922 0x22403e858100fe) (w 0xd0c2e780970126 0x38c0e580bf0186 0x11ac0b1805a81ef 0x2a41fe84910042)) (q (w 0x28140fe800d0476 0x66407180f7078e 0x2fc1a185cf09ce 0x173c0e5832f0396) (w 0x7a2006c0010686 0xeac1d881ff0602 0x31c22b840f053a 0xfbc2d58a290bc6)))) (q (q (q (w 0x5fc2b1402188ce 0x8410f821d02c6 0xa8c05f834309ce 0x2dc04b86b106f2) (w 0x1fc112801901c6 0xd404b86b106fa 0x101c00a800d0b2a 0x4031802b0032)) (q (w 0xaf422b400d816e 0x55c0ff87e1043a 0x178c2c985730522 0x1c341f785ab1452) (w 0x10c0a5402188ce 0x8403e8093078e 0x13dc342846711be 0x64061800d0ed2))) (q (q (w 0xfc42758a290b7e 0x155a006c00100c6 0x15fc04a83fd067a 0x72c32f810f000a) (w 0x541ca8595058a 0x8601a83430b9e 0x142021c2df0e21 0x13ec14887e10c16)) (q (w 0x1c34028c1f9047a 0x164c23382df11be 0x13ac0758a290b7e 0x64071807f87e2) (w 0x10d4049808f0332 0x2240108043021a 0x10d401a808f0126 0x64203800d0ab6))))))) (q (q (q (q (q (q (w 0x18c1f884eb0056 0x96c3f0400d8002 0x72c2da82b30de6 0x1c6c05f80b70812) (w 0x28a42c987310d12 0xd0c2e783f10af2 0x2ac16e86f28043 0x28a42c987350552)) (q (w 0x8400080150d72 0x5435c8731016e 0x8600680010ed2 0xc6c1d884c70379) (w 0x72c0ae8221020a 0x2e407c83e909da 0x16d415980af1396 0x340008409016e))) (q (q (w 0x54082802c8057 0xae061802b0062 0x1343a3827d00a1 0xacc35782d30cf6) (w 0x1af43b385b5053a 0x15e401586b50cfa 0x102451483f10b26 0x340cc8001002a)) (q (w 0x3e2015c0bf016e 0xb607282050206 0xd404b80030495 0xe4a016c001005a) (w 0xb9c20183870702 0x16a4060807d0b4a 0x30c38686850686 0x28a42df8439098a)))) (q (q (q (w 0xf1c007880a8063 0xd0c2d48093026a 0xc416482e6801f 0x10e4262800f00fa) (w 0x13dc342870d1476 0x2e405b844f005a 0x28a42df80210186 0x8ba010c00d0056)) (q (w 0x843b380170006 0x5a2010c0150056 0x197c047810f030a 0x262015c00b058a) (w 0xe041088387048e 0x10e425d89e9098a 0x19f435a86c113ca 0x14ec09e402d802a))) (q (q (w 0x1cc119802d06aa 0x272c0ae83f90a42 0x17642df8409015e 0x1af435c800b1452) (w 0xfc427580eb0056 0x6640108001086a 0x2e00a800d089e 0x8041d8878f04e9)) (q (w 0xae194863906ea 0xac01a8003046d 0x5400584350106 0x2e00680210002) (w 0x30416f80550dd9 0x10d40058097006a 0xd2015c021001a 0xac359835905be))))) (q (q (q (q (w 0x2e0058021002a 0x8612e8a0d03f9 0x79c37d818d05b5 0x57c0a786010416) (w 0x4c40b785171252 0x16942c0809507fe 0x2fc073822900fa 0xfa429b85cf089e)) (q (w 0x8404b8093072a 0x72c0068409014a 0x2c223834309ce 0x212015c0150002) (w 0x22401585f50b8e 0x3400a80a50042 0x139c1f884eb088e 0x4204800b0686))) (q (q (w 0x4243a5402b8396 0x17b404f81fd0c1a 0x54061876909ee 0x41a184e7088e) (w 0xa94469402d8396 0xc639f8719058e 0x794018845f0291 0x6740fc89290ae2)) (q (w 0x24c087815f0342 0x3ac162865f011e 0xac01685f5086a 0x111c006844f0396) (w 0xfc42c784eb1452 0x2c1a185cf09ce 0x87c03787a08057 0x1bcc37786f7005b)))) (q (q (q (w 0x10402580df0042 0x2dc14d83c704ba 0xfa429b834309ce 0xabc0a386288043) (w 0xdd410083b10f1e 0x22401a86390652 0x17d421a855b0106 0x861f884eb0042)) (q (w 0x7dc16c820b1475 0x145c10f815f036e 0x139c073809302de 0x42f687690686) (w 0xc60618685002a 0xf1c0fe804b0059 0x13dc2f6870d0062 0x139c00a80c30ed2))) (q (q (w 0x41f485370686 0xc6089824c805b 0x283421184390df5 0xd0c2d486f30dee) (w 0x4c441a40438bea 0xc402182390356 0x23c0498041006a 0x10d4075855b0106)) (q (w 0xac010802d0b8e 0x111c006844f002a 0xd0c2d483f109d6 0x1f82010c0010016) (w 0x294357874f0322 0x111c07280b70ece 0xb61c382128057 0x9142b781a50479)))))) (q (q (q (q (q (w 0x47419886c1005a 0x1acc1618091006a 0x1040258621014a 0x10d407586af0c06) (w 0x163c01585f50b8e 0xfc42c984eb0af2 0x111c22784091452 0x1af433e86b50002)) (q (w 0x8dc12e402b802a 0x5c01a80030d5e 0xc35740438ece 0x1aca026c01500da) (w 0x10c026801505be 0x34005802b088e 0xd2028c0150042 0x134359805106b2))) (q (q (w 0x3400580210056 0xac0218435002a 0x111c00680150042 0x9540d5400b8016) (w 0xb8c13e82aa801b 0xba437387e1018a 0x164c36586c50092 0x1b4c1f885791452)) (q (w 0x23c049823d01ce 0x99a010c67f0d56 0x1b3c2c8895b04fe 0x59c1de402b8da2) (w 0x25407a8399022a 0xac0fa8491092a 0x15fc2b4802105aa 0x24c047800504a6)))) (q (q (q (w 0x1b3c33f86cb012e 0xd0c2e785a90d56 0x15a002c6d10ee2 0x12541de8453039a) (w 0xea41d58311053a 0x1243f086c90762 0x28a42c986ab0d8a 0xfbc2d583430b9e)) (q (w 0xf1c0dc87710da6 0x2c36786d1002a 0x9fc15540218002 0x3142c8895b0c16) (w 0x73409382cd047a 0x1b2c1ca8177035e 0x16a451485930cfe 0x6e402081990686))) (q (q (w 0xb5436786d1078e 0x1ec07082cc8057 0x8416a802b0d92 0x19fc00283c70372) (w 0x164c36886ab0d9e 0x1b4c00080151452 0x1605b81990016 0x22414d80470c49)) (q (w 0x2dc00580150d56 0x17c1674021800a 0x1f8415f83b10d92 0x19fc36586c50a8a) (w 0xfc42bc8a290b26 0xd2015c0b70da6 0x101c00a85950136 0x7a2021c0010016))))) (q (q (q (q (w 0x237c1668301001e 0x38431588f5076e 0x178c2df859308ce 0x10c364807b1452) (w 0x841e3802b05aa 0x1b3c33f86cb000a 0x1b4400080150d56 0x160cc800b0da6)) (q (w 0x86362826d038d 0x1421a80890c4a 0x10e00580150d56 0x10c4e4800d0b21) (w 0x156c01a84350106 0x1407580410d56 0x5400583f109d6 0x165403f400d8002))) (q (q (w 0x24c0478035001a 0x66400284350ab6 0x101c35586cf0cfe 0x541f884eb0da2) (w 0x1600586d30002 0x24c047817304cd 0x1a8c36b400d812e 0x4c41a185a90da2)) (q (w 0x436780150d56 0x1814044825e8087 0x1aac00086cf013e 0x1b4c0028447002a) (w 0x7840e840478016 0x1260fe81fb0096 0x10c0238435078e 0x1b3c00284470262)))) (q (q (q (w 0x541a184e70d56 0x1600586d30002 0xd0c2d480310845 0x14cc19d80288063) (w 0x131401881f313d2 0x23c36b802d0872 0x1b3c33f86cb0126 0x1b4c002844f0d56)) (q (w 0x2c51485d90b7e 0x122014c001002a 0xb410340318262 0x1ec01886d7001e) (w 0x10416a80df0d92 0x10d41e380b70056 0xd0c2c984e70052 0x19fc36586d31452))) (q (q (w 0x5435580010d9e 0x5aa007c0050016 0x5bc28b81830476 0xa6047809301ce) (w 0x16a4016800d1015 0x19fc16a86d70686 0x1aac36980010d9e 0x962015c00b002a)) (q (w 0xe415f8339047a 0xac36286e70fc2 0x1b3c33f86cb01ce 0x164c3698005089e) (w 0x41f885791452 0x2c355808f0126 0xac0104043802a 0x1aac04486250086)))))))) (q (q (q (q (q (q (q (w 0x2672010c00b002a 0x176400786d70946 0x840f980011452 0x8600a800b0d56) (w 0xb1c1ae82b70681 0x4d40cf82cd047a 0x4367867f0d96 0x164c00580150d56)) (q (w 0x4140ee402b8332 0x2dc06f83f109d6 0xf1c21a80050082 0x83c36b40438042) (w 0xac0fd80430c4a 0x139c51486d30d56 0x13ac0ee82d50686 0x37c364807b07e2))) (q (q (w 0x10421a80b7000a 0x8400a800b078e 0x111c08380f28057 0x39406f81dd0056) (w 0xfc4275800f000a 0x10d41e38041016e 0x600080150042 0x5dc0e6811f0dad)) (q (w 0x1b144f98293088e 0x39401083c70002 0x3c355867f0d96 0xfc42758a290b26) (w 0x3b2000c0150016 0x14542a480e90062 0x8043948194800b 0xc7a005c3f10f9a)))) (q (q (q (w 0x1b4a007c29901c2 0x86364860501c2 0x94424083fb0a25 0x4433884390726) (w 0xdd41c083c5006a 0x11ec0ff8775005a 0x19b433c87830cea 0x16a451485bf05aa)) (q (w 0x80c37e402b8686 0xa2c21582408063 0x211c24883ff0b46 0x19b433c80b5107e) (w 0x1f3413983430b9e 0x15240e9404387e2 0x16c408b40478b12 0x110c25a828b0896))) (q (q (w 0x151405a87e108ce 0x199c33a86790d52 0x1f34336865d0cc6 0x28a42f185bf07e2) (w 0xc1418a856e8093 0xec05e80810586 0x163c336863d1432 0x1e2c1ae403b87e2)) (q (w 0xec08281070bfa 0x113c16a83f10f9a 0x433586750cc6 0xcac29f403b8006) (w 0x274028c0f9009b 0x3ec07f80a50812 0x159c30640558076 0xc242b3871480af))))) (q (q (q (q (w 0x50c01081cb00ae 0xfa40ff87cd09da 0x1d42010c87507e2 0x8202bc3750022) (w 0xec07d810100aa 0x1561e489ba8077 0x138c118820901f9 0x5440dd8291088e)) (q (w 0x182c1ae82871366 0x41c2fe82510d1e 0x132c30e80550c7a 0x13b42df85e303ae) (w 0xfa451487cd0a92 0x1974331867507e2 0xee01d80010cda 0x191202ac46700a9))) (q (q (w 0x17e36986050336 0x3ec08080030041 0x132c3c540218076 0x19d42a283f10f9a) (w 0xee01080010cce 0x294452983a501f1 0x4042ef80fb03fe 0x86010803b00c7)) (q (w 0x1874338820f010d 0xee41786790f16 0x194c32d8421096d 0xea036c5fb0c36) (w 0x19d41f887cd0996 0x50201dc0010042 0xc2430c85f90872 0x1b603685530f02)))) (q (q (q (w 0x195c037c7550a7d 0x3fc08080fb00da 0x177a01dc03b00db 0x3e4026855301de) (w 0x101407f810101f6 0x4010803b105e 0x94402a89d88043 0x19c451484390bc6)) (q (w 0x6433186750cf2 0xee03680210002 0x262431e81070055 0x19e4024800b00aa) (w 0x6400086630cea 0x152005ca290bc6 0x11ea015ca290bc6 0x1ba024c8510286))) (q (q (w 0x3ec02f80490056 0x6400580ff0202 0xdda005c03b0042 0x8630e86790f16) (w 0xae01f81250961 0x111a01dc0570655 0x66443f403f82f2 0x13641584468093)) (q (w 0x2c00a80010595 0x2e12a81228003 0x15620a840f0921 0x15e09384370c9d) (w 0xdfa02fc1970e61 0x1524107808d0016 0x2e1f8858707d2 0x170a036c32900ed)))))) (q (q (q (q (q (w 0x18ac359406780ce 0x1de10c800080df 0x2026c04d0001 0x35c000407d81a2) (w 0x206069800080ff 0x2042c0c90001 0x8ac0004087845a 0xfe01f8000811b)) (q (w 0x2048c98d0001 0x27d400040959222 0x26e03b80c48133 0x204ec9250001) (w 0x6cc000409f8c62 0x60128000814b 0x12012c0770051 0x1dcc24a400580ee))) (q (q (w 0xa6047807300ea 0x233a02cc0590d81 0x16f419484b30a12 0xe4435c407383da) (w 0x1de13d86ee80eb 0x352037c9c300dd 0xbec2a287e107b6 0xfc42bc8a290b26)) (q (w 0x16fc03b83f30b6e 0x39c11f40779452 0x19ca054c28f0592 0x1c4a055c6710722) (w 0x2be38a87110722 0x1d635d80750d79 0x21a055c0ab0ce9 0xc5c0c940b582ba)))) (q (q (q (w 0xd420d80cb0fda 0x1c5205cc3f10b0e 0x1dd410088f507b2 0x88c35740bd86f6) (w 0xfe01f804c817f 0x1361ba80bb0391 0x11ec42883b910a5 0x76c04640bb83fe)) (q (w 0x3e00785ec8183 0x3aa061c1a103f9 0x13ac11483c7004a 0x3161f987dd07e2) (w 0x31e0e2820b03ed 0x8ec0968411022d 0x24c0b083fd1232 0x8a40b780c50052))) (q (q (w 0xfcc3c487dd078e 0x139c09880c70b9e 0x2b418e40298686 0x11142d685af0afa) (w 0x12f42fb8333050e 0x4a40f981f507a2 0x24c2518a290bb2 0x8340a884bc815b)) (q (w 0x31c0d381a903aa 0x11b403540ad815a 0x7540b7805b0372 0xcd4160824080b7) (w 0x120c26985a30882 0x6d423883ff090a 0x128c42381870922 0x1542738a290b7e))))) (q (q (q (q (w 0x6202ac3430b9e 0x1a8c31d406b8722 0x1ae05a806a818f 0x4b40e6804b00b5) (w 0x17c39b832f0052 0x1ac34687230e7e 0x173c1f9878903be 0x36405740298686)) (q (w 0x16dc22b829d0756 0x24f41d8846707e6 0x28a42f187310e5e 0xa60148735016a) (w 0x19ca02dc27f0019 0xa433886750606 0x1d2014c3f30f12 0xfc04f8029016a))) (q (q (w 0x1c0c30840298182 0x1ae07485c70112 0x2be405827d0019 0x2d6014840910c1) (w 0xfc1f884eb00d5 0x10ec006406b816e 0x184c2ff8919051a 0x16c211400d8262)) (q (w 0x1e24346805f10b2 0x18d202dc13107e6 0x16c0068109018e 0x171c2fa83f30f12) (w 0xfc427584350112 0x2d40358131016e 0x56a006c03f0052 0x1f3428b847f0516)))) (q (q (q (w 0x4c4146827f07e2 0x19b40558161022e 0xd0c2e788110952 0x246433a843d0cba) (w 0x2d41f987890ce6 0x16e01f800d0ce2 0x1040ce815505d9 0x2ac468829d00b6)) (q (w 0x20441f985b70cea 0x2d4339828d04aa 0xfc00686710262 0x19d40ec805a80bf) (w 0xfcc2db805f0cce 0x2d4339828d1022 0xfc00686710262 0xa7400e8426801b))) (q (q (w 0x23440d0819d090a 0x16fc35e807508ce 0x16ac1a185a91452 0x1aec35c877307de) (w 0x17d407586af0082 0xfa428a800d0cc2 0xfc01480b5016e 0x10d42ad8118801b)) (q (w 0x15200ec3e90a2a 0xa61e8820b03e2 0x3ac02dc0b7013d 0x23202fc3e90a2a) (w 0x704052406b8382 0xc410180430036 0x107c02f80318cce 0x152021c00d089e))))))) (q (q (q (q (q (q (w 0x2340e083e10416 0x1a0422780e9016e 0x1bb202ac3f109d6 0xa416f8381004e) (w 0x20f4314805501ce 0x1a04227841f005a 0x9e0278a290bb2 0x9c01a809700a9)) (q (w 0xd34006841f0eb2 0x10c01f804f0df6 0x113c20f8030804f 0x26a013c027001a) (w 0x8a4014c3a500ee 0x24c04783e90a6e 0xfc427580eb078e 0x1744056402d807e))) (q (q (w 0xb439187370e7e 0x107c51485d90a92 0x23c1f485370452 0x3ac21f83c70126) (w 0xb601f83f109d6 0x134c26680dd019d 0x244c1a686fb0c52 0xf1c0758089005a)) (q (w 0x28a42f183f109d6 0x1a7c06e84a4805b 0x2240344031807e 0x133434f8031086a) (w 0x134c51485e3069a 0xb402786fb1226 0xb601f8027001a 0x6a018c34b0cf5)))) (q (q (q (w 0xc4101867b12ba 0x199c33a83f10af2 0x19d441f832d0762 0x9e01680270ce6) (w 0x1a7c10181070035 0x6e01f802d004e 0xc441fd806b0929 0xd405b88d902b2)) (q (w 0xf1c21f80eb0106 0xd0c2e783f109d6 0x226422d8086804f 0xb600e80b702b2) (w 0x1ec13480a302e5 0x2e4065827d06ae 0xd41a185cf0166 0x39c06f802d0063))) (q (q (w 0xb5420f801d016e 0x6c013804b0082 0x115a016c00d007e 0x23414e81c10186) (w 0x1524020803f0362 0xc41f785ab07d2 0x12c16a841f08ce 0x740738019016e)) (q (w 0xb420581590082 0xfc006801b004e 0xc411280da8063 0x102c0ac801d01ce) (w 0x6c0138041005a 0x132c010401b801a 0x6c33a8a290b26 0xec44ab86428037))))) (q (q (q (q (w 0x19ec3f083c9053a 0x17d200ec59f0af6 0x8601f86af00b6 0xa42bc80130711) (w 0x14c075807107e2 0x19f44e1801d0a2a 0x4e35e803f0d5e 0x270c00ec1450be1)) (q (w 0x4c35980bf006a 0x8435782b90d7a 0x6c330803f0e9e 0xa8c08287088027) (w 0x1f3433086c100b2 0xae4008803507e2 0x46c18080a88043 0x1acc31588f5076e))) (q (q (w 0x19f4330841f0042 0xfc427582d50d6a 0xae400880350d7a 0x5400d800d0026) (w 0x4e2ef8170801b 0x185200dc0630019 0x7fc032839d070a 0x57400781a90a22)) (q (w 0x21c43a80a70066 0x14dc1f887cd01f6 0xfc1a185a907d2 0x6c0068101002a) (w 0xfc20580490006 0x3e00d809f002a 0x3e00780810019 0x3c00a82d111ed)))) (q (q (q (w 0x14c200dc00d0036 0x164c326862d06fa 0x21d407f8a29051e 0x6c05b807f010a) (w 0x36006800f006a 0x8a007c0a1003d 0x130200dc3b100fa 0x15242ec81fb00ae)) (q (w 0x95438585890b06 0x7e1be840502da 0x242010c3290131 0x9416f40238c2e) (w 0x1d2c044861f0c66 0x9e2f581d2804b 0xa637d85a70e7d 0xb631485a70c6d))) (q (q (w 0x7e006820f003d 0xb400f87330d5d 0xd401e832b0052 0x3401f882f001e) (w 0x14379400f802a 0xfc00683e904ba 0x18cc02780c4803f 0x5c03740298c52)) (q (w 0xc6044801e805b 0x3c01f844f0052 0x19c41ee86788053 0x3c014861d0cce) (w 0x34016800d0002 0x2c435c4029802a 0xb63a786af0c46 0x19c433c80470e15)))))) (q (q (q (q (q (w 0xfc030861d01e2 0xcc01686608067 0xa401a803d0656 0x3e0078015007e) (w 0x5142f8806d0c59 0x341aa806706ea 0xbec01f804f0c3e 0xdd400e86b28053)) (q (w 0x4ac01a8067002e 0x19f4006803f05f6 0xb601e825c803b 0x415684670051) (w 0xfc00c800d083e 0x3c00a803f005a 0xfc41c580068053 0x1a0431486fb0012))) (q (q (w 0x72003c0290dde 0x188c35d86bd08ce 0x54003874f0d5e 0x1e20f803f001e) (w 0x28a42c9878b0bc1 0x1e00386670cea 0x18ec3a580390241 0x22411480730c5e)) (q (w 0x7c2c987dd142a 0x101c0068a2907e6 0x2601f804f002a 0x285400b80370d65) (w 0x34004862304ba 0x54003803f001e 0x18a401886ae8013 0x2600a80070012)))) (q (q (q (w 0x19e43af80730bb9 0x101c00486670ce2 0x54006800f000e 0xec04480da800f) (w 0x2852004c007083e 0xeec06d862d0512 0x5451485930012 0x34003841f0076)) (q (w 0x19a400d863c8013 0x1774005853f0402 0xec004861d0cf2 0x260068007083e) (w 0x1f401a803d0d61 0x14fc3598643002e 0x107c01d800911ea 0x260038015001a))) (q (q (w 0x1c42005c003000d 0x12007c03b11ea 0xc1f4800f004a 0x24003800d007e) (w 0x3a00dc44f002a 0x3401f83e9000a 0x5401e8009000e 0x1e2005c01b0016)) (q (w 0x1cc01a803d0656 0x240058407001a 0x2bc000400b802a 0x1d2c30f863b11ea) (w 0x4c40028a150112 0xfa42d4800b001e 0xb54006803f0686 0x1600a8009000e))))) (q (q (q (q (w 0x16a4334802f0001 0xd0c013820f09ce 0x1430e86710cf2 0x16004800d007e) (w 0x1acc04a80170115 0x14fc47a83b10c86 0xd0c2c2838b0402 0x1433086230d82)) (q (w 0x4a002c015001a 0xbd418640078202 0x1401080fb0176 0x3ec0108007001a) (w 0xaa003c005001a 0x1401a80fb0202 0x3ec00380508013 0x12841964007800a))) (q (q (w 0x6447b80450932 0x407d8875080e 0x5d2005c081001a 0x1407d802310ea) (w 0x3e0068a290b26 0x9c402e81011041 0x46002800f0022 0x101c00780730015)) (q (w 0x1c002800d0022 0x27415a8008800f 0xcac10083b110ea 0x1600280fb000e) (w 0x18342fd804d0401 0x42400240078bfa 0xca406688ce8013 0x2e00680090bbe)))) (q (q (w 0x2c01a85df0469 0x4140b8400b8012 0x2c00485df000a 0xe001800501fe) (w 0xfc400387cd0c15 0x21d4004800d0002 0x1f3413540018006 0x401a83f1017a)) (q (w 0x414004800310ea 0x280ff000a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  intro h31 h48 h55 h59 h61 h62 h69 h80 h95 h96 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u94 := (R u128 (R u96 (R u80 Z1648 80) 96) 128)
  have u92 := (R u128 (R u96 (R u80 Z1651 80) 96) 128)
  have u88 := (R u128 (R u96 (R u80 Z1652 80) 96) 128)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2512,Z3900⟩,⟨(R (R Z510 u66 66) u73 73),(R u34 Z1810 34),(R (R Z2880 u55 55) u64 64),Z3993⟩,⟨(R u96 (R u80 Z811 80) 96),(R u48 Z2025 48),Z3424,Z4117⟩,⟨Z1076,(R u48 Z2235 48),Z3706,Z1076⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1469 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3922⟩,⟨(R (R Z559 u67 67) u73 73),Z1866,Z2965,Z4028⟩,⟨(R u82 Z912 82),Z2089,Z3500,Z4144⟩,⟨Z1141,(R Z2302 u61 61),Z3765,Z1141⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1669 1) 34),Z2664,Z3943⟩,⟨Z631,(R u34 Z1916 34),(R (R Z3096 u59 59) u64 64),(R Z4048 u124 124)⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z2137 34),Z3572,(R Z4165 u124 124)⟩,⟨Z1235,(R u62 (R u48 Z2341 48) 62),Z3827,Z1235⟩⟩,⟨⟨Z346,Z1764,(R (R Z2750 u119 119) u125 125),Z3964⟩,⟨(R Z695 u16 16),(R Z1982 u55 55),Z3327,Z4091⟩,⟨Z1027,(R Z2195 u59 59),Z3633,Z1027⟩,⟨(R u18 Z1290 18),(R u63 Z2396 63),Z3868,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1397,(R (R Z2538 u81 81) u97 97),Z3906⟩,⟨Z518,(R u34 Z1814 34),(R Z2885 u64 64),Z4005⟩,⟨(R u96 (R u80 Z820 80) 96),(R u48 Z2031 48),Z3456,Z4121⟩,⟨(R u18 Z1087 18),(R u48 Z2241 48),Z3724,(R u18 Z1087 18)⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2623,Z3928⟩,⟨Z565,Z1880,(R u62 Z2972 62),(R Z4032 u124 124)⟩,⟨Z922,Z2102,Z3524,Z4148⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2325 u111 111) u125 125),Z3787,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z310,(R u98 Z1735 98),(R (R Z2694 u120 120) u124 124),Z3949⟩,⟨Z647,(R u98 Z1932 98),(R u62 Z3197 62),Z4055⟩,⟨(R u18 Z971 18),(R u98 Z2152 98),Z3579,(R u18 Z971 18)⟩,⟨Z1247,(R u62 (R u48 Z2345 48) 62),Z3832,Z1247⟩⟩,⟨⟨(R Z378 u16 16),Z1769,Z2756,Z3970⟩,⟨(R (R Z747 u16 16) u31 31),Z1991,Z3335,(R Z4099 u124 124)⟩,⟨(R Z1046 u5 5),Z2205,Z3644,(R Z1046 u5 5)⟩,⟨(R u18 Z1306 18),(R u63 Z2402 63),Z3878,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1410,(R u34 (R u18 Z2557 18) 34),Z3912⟩,⟨Z525,(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),(R Z4013 u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2064,Z3464,Z4127⟩,⟨Z1100,Z2258,Z3756,Z1100⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u62 Z1507 62),(R (R Z2642 u119 119) u123 123),Z3933⟩,⟨(R Z590 u16 16),(R u69 Z1887 69),Z3001,Z4039⟩,⟨Z935,Z2117,Z3538,(R Z4154 u120 120)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2329,Z3801,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z323 u5 5),(R u98 Z1742 98),Z2706,Z3954⟩,⟨Z654,(R u98 Z1943 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4060⟩,⟨(R u18 Z983 18),(R u98 Z2160 98),Z3591,(R u18 Z983 18)⟩,⟨Z1260,(R (R Z2378 u112 112) u126 126),Z3839,Z1260⟩⟩,⟨⟨(R u1 Z417 1),Z1789,(R u62 Z2768 62),Z3975⟩,⟨(R u80 Z752 80),(R (R Z2009 u111 111) u119 119),Z3351,Z4107⟩,⟨Z1053,(R (R Z2221 u111 111) u123 123),Z3665,Z1053⟩,⟨Z1344,(R u48 (R Z2457 u16 16) 48),Z3883,Z1344⟩⟩⟩,⟨⟨⟨Z159,Z1447,(R u98 (R u82 Z2583 82) 98),(R Z3916 u124 124)⟩,⟨Z536,(R u98 Z1839 98),(R (R Z2959 u123 123) u125 125),Z4023⟩,⟨(R u82 Z906 82),Z2077,Z3489,(R Z4131 u124 124)⟩,⟨Z1129,Z2294,Z3761,Z1129⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),(R Z1521 u32 32),Z2652,Z3937⟩,⟨Z621,(R u69 Z1898 69),Z3091,Z4044⟩,⟨Z941,(R u34 Z2128 34),Z3545,Z4159⟩,⟨Z1192,(R u48 Z2333 48),Z3809,Z1192⟩⟩,⟨⟨Z336,Z1752,(R (R Z2726 u55 55) u61 61),Z3958⟩,⟨(R u69 Z664 69),Z1965,Z3319,Z4079⟩,⟨(R u82 Z1000 82),Z2174,Z3603,(R u82 Z1000 82)⟩,⟨(R (R Z1282 u73 73) u81 81),(R u63 (R u48 Z2388 48) 63),Z3858,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z424 1),Z1799,(R (R Z2805 u120 120) u126 126),(R Z3979 u124 124)⟩,⟨(R u80 Z805 80),(R u48 Z2016 48),Z3380,Z4111⟩,⟨(R u69 Z1063 69),(R u48 Z2228 48),Z3686,(R u69 Z1063 69)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3895,(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2513,Z3901⟩,⟨Z512,(R u34 Z1811 34),(R (R Z2881 u55 55) u64 64),Z3995⟩,⟨(R u80 Z814 80),Z2027,Z3437,Z4118⟩,⟨(R u18 Z1077 18),(R u48 Z2236 48),Z3716,(R u18 Z1077 18)⟩⟩,⟨⟨(R u69 (R u65 Z225 65) 69),(R (R Z1470 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3923⟩,⟨(R (R Z560 u67 67) u73 73),(R Z1874 u5 5),(R u62 Z2966 62),Z4029⟩,⟨(R u82 Z914 82),Z2091,Z3505,(R Z4145 u120 120)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2311,Z3773,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z305,(R u34 Z1714 34),Z2665,Z3944⟩,⟨Z634,(R u34 Z1917 34),(R u62 Z3194 62),Z4051⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z2145 98),Z3574,(R (R Z966 u67 67) u81 81)⟩,⟨Z1236,(R u48 Z2342 48),Z3829,Z1236⟩⟩,⟨⟨Z353,Z1765,(R (R Z2752 u119 119) u125 125),Z3965⟩,⟨(R Z722 u94 94),(R Z1983 u55 55),Z3328,Z4093⟩,⟨Z1032,(R Z2196 u59 59),Z3639,Z1032⟩,⟨(R u18 Z1293 18),(R u63 Z2398 63),Z3873,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1398,(R (R Z2539 u81 81) u97 97),Z3907⟩,⟨Z519,Z1824,Z2912,Z4007⟩,⟨(R (R u80 Z825 80) u112 112),Z2041,Z3460,(R Z4122 u124 124)⟩,⟨(R u18 Z1089 18),(R u48 Z2242 48),Z3733,(R u18 Z1089 18)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2630,Z3929⟩,⟨Z574,Z1881,(R u62 Z2977 62),Z4034⟩,⟨Z924,(R (R Z2112 u73 73) u97 97),Z3525,(R Z4149 u124 124)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z2326 u111 111) u125 125),Z3789,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z317,(R u98 Z1736 98),(R Z2697 u124 124),Z3950⟩,⟨Z648,(R u98 Z1936 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4057⟩,⟨(R u18 Z972 18),(R u98 Z2154 98),Z3586,(R u18 Z972 18)⟩,⟨Z1248,Z2362,Z3833,Z1248⟩⟩,⟨⟨(R Z402 u88 88),Z1770,Z2757,Z3971⟩,⟨(R (R Z748 u16 16) u31 31),(R (R Z2005 u111 111) u119 119),Z3337,Z4103⟩,⟨(R Z1048 u5 5),Z2211,Z3651,(R Z1048 u5 5)⟩,⟨(R u82 Z1322 82),(R u48 Z2436 48),Z3880,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1414,(R u34 (R u18 Z2560 18) 34),Z3913⟩,⟨Z529,(R u98 Z1829 98),(R (R Z2935 u59 59) u61 61),Z4017⟩,⟨(R u18 (R u1 Z840 1) 18),Z2065,Z3465,Z4128⟩,⟨(R u82 Z1109 82),(R (R Z2275 u112 112) u124 124),Z3758,(R u82 Z1109 82)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u62 Z1509 62),(R (R Z2645 u119 119) u123 123),Z3934⟩,⟨(R u80 Z604 80),Z1892,(R (R Z3017 u124 124) u126 126),Z4040⟩,⟨Z936,(R u34 Z2119 34),Z3540,Z4155⟩,⟨Z1185,(R u48 Z2330 48),Z3803,Z1185⟩⟩,⟨⟨(R u69 Z328 69),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2721 u55 55) u61 61),Z3955⟩,⟨(R u69 Z658 69),(R u98 Z1948 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4061 u120 120)⟩,⟨(R u18 Z985 18),(R u98 Z2163 98),Z3594,(R u18 Z985 18)⟩,⟨Z1262,(R (R Z2379 u112 112) u126 126),Z3841,Z1262⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1794 u67 67) u97 97),Z2776,Z3976⟩,⟨(R u80 Z755 80),(R (R Z2010 u111 111) u119 119),Z3352,Z4108⟩,⟨(R u69 Z1057 69),(R (R Z2222 u111 111) u123 123),Z3670,(R u69 Z1057 69)⟩,⟨Z1349,(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3884,Z1349⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z1453,(R u98 (R u82 Z2586 82) 98),Z3918⟩,⟨Z545,(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),Z4024⟩,⟨(R u82 Z907 82),Z2083,Z3491,Z4141⟩,⟨Z1130,(R Z2297 u61 61),Z3762,Z1130⟩⟩,⟨⟨(R u69 Z275 69),(R u34 (R u1 Z1663 1) 34),Z2653,(R Z3938 u124 124)⟩,⟨Z622,Z1905,(R (R Z3092 u59 59) u64 64),Z4045⟩,⟨Z948,(R u34 Z2131 34),Z3547,(R Z4160 u124 124)⟩,⟨Z1198,(R u62 Z2335 62),Z3816,Z1198⟩⟩,⟨⟨(R u69 Z340 69),Z1753,Z2745,(R Z3959 u124 124)⟩,⟨Z680,Z1971,Z3321,Z4081⟩,⟨(R (R Z1021 u88 88) u92 92),Z2179,Z3613,(R (R Z1021 u88 88) u92 92)⟩,⟨(R (R Z1285 u73 73) u81 81),(R u63 (R u48 Z2390 48) 63),Z3860,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1800 34),Z2871,Z3981⟩,⟨(R u96 (R u80 Z806 80) 96),(R u48 Z2019 48),Z3385,(R Z4112 u124 124)⟩,⟨Z1064,(R u48 Z2229 48),Z3688,Z1064⟩,⟨(R (R Z1366 u31 31) u59 59),Z2488,Z3896,(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2525,Z3902⟩,⟨Z513,(R u34 Z1812 34),(R (R Z2883 u55 55) u64 64),Z3997⟩,⟨(R u96 (R u80 Z815 80) 96),(R u48 Z2028 48),Z3439,Z4119⟩,⟨(R u18 Z1081 18),Z2239,Z3719,(R u18 Z1081 18)⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),(R (R Z1471 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3924⟩,⟨(R (R Z562 u67 67) u73 73),(R Z1875 u5 5),Z2969,(R Z4030 u120 120)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2093,Z3506,(R Z4146 u120 120)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2323 u111 111) u125 125),Z3774,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z308,(R u34 Z1715 34),Z2670,Z3945⟩,⟨(R Z643 u5 5),(R u34 Z1918 34),(R u62 Z3195 62),Z4053⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z2148 98),Z3575,(R (R Z967 u67 67) u81 81)⟩,⟨Z1239,(R u62 (R u48 Z2343 48) 62),Z3830,Z1239⟩⟩,⟨⟨Z363,Z1766,Z2753,Z3967⟩,⟨Z724,(R Z1984 u55 55),Z3331,(R Z4095 u120 120)⟩,⟨Z1038,Z2198,Z3641,Z1038⟩,⟨(R u18 Z1299 18),(R u63 Z2399 63),Z3874,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1403,Z2541,Z3908⟩,⟨Z522,(R u98 Z1826 98),Z2922,(R Z4009 u120 120)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2044,Z3462,Z4125⟩,⟨(R u18 Z1094 18),Z2243,Z3735,(R u18 Z1094 18)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2636,Z3930⟩,⟨(R Z587 u16 16),(R u69 Z1882 69),(R u62 Z2978 62),Z4036⟩,⟨Z926,(R (R Z2114 u73 73) u97 97),Z3531,(R Z4150 u124 124)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z2327 u125 125),Z3793,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z318,(R u98 Z1739 98),(R (R Z2699 u120 120) u124 124),Z3951⟩,⟨(R u69 Z652 69),(R u98 Z1937 98),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4058⟩,⟨(R u18 Z973 18),(R u98 Z2157 98),Z3587,(R u18 Z973 18)⟩,⟨Z1251,Z2364,Z3835,Z1251⟩⟩,⟨⟨(R u1 Z408 1),Z1777,(R u62 Z2762 62),Z3973⟩,⟨(R (R Z749 u16 16) u31 31),(R Z2006 u111 111),Z3339,Z4104⟩,⟨Z1051,(R (R Z2217 u111 111) u123 123),Z3654,Z1051⟩,⟨(R u82 Z1323 82),(R u48 Z2446 48),Z3881,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1415 u32 32),(R u34 (R u18 Z2561 18) 34),(R Z3914 u120 120)⟩,⟨Z530,(R u98 Z1836 98),(R (R Z2938 u59 59) u61 61),Z4020⟩,⟨(R u18 Z894 18),Z2070,Z3467,(R Z4129 u120 120)⟩,⟨(R u82 Z1121 82),Z2276,Z3759,(R u82 Z1121 82)⟩⟩,⟨⟨(R u69 Z244 69),(R u62 Z1510 62),(R (R Z2646 u119 119) u123 123),Z3935⟩,⟨(R Z615 u92 92),(R u69 Z1893 69),Z3085,Z4042⟩,⟨Z937,(R u34 Z2122 34),Z3542,(R Z4156 u124 124)⟩,⟨Z1186,(R u48 Z2331 48),Z3805,Z1186⟩⟩,⟨⟨(R u69 Z329 69),Z1746,(R (R Z2722 u55 55) u61 61),Z3956⟩,⟨(R u69 Z659 69),Z1958,Z3317,Z4062⟩,⟨(R u18 Z986 18),Z2170,Z3595,(R u18 Z986 18)⟩,⟨Z1265,(R (R Z2381 u112 112) u126 126),Z3848,Z1265⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1795 u67 67) u97 97),Z2789,(R Z3977 u120 120)⟩,⟨(R (R Z776 u95 95) u111 111),Z2011,Z3353,Z4109⟩,⟨Z1058,Z2223,Z3680,Z1058⟩,⟨Z1355,(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3885,Z1355⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1455,(R u98 (R u82 Z2587 82) 98),Z3919⟩,⟨Z548,Z1852,(R (R Z2961 u123 123) u125 125),Z4026⟩,⟨(R u82 Z909 82),Z2086,Z3495,Z4142⟩,⟨Z1132,(R Z2299 u61 61),Z3763,Z1132⟩⟩,⟨⟨(R u69 Z276 69),(R u34 (R u1 Z1666 1) 34),Z2654,Z3940⟩,⟨Z628,(R u34 Z1906 34),(R (R Z3093 u59 59) u64 64),(R Z4046 u120 120)⟩,⟨Z952,(R u34 Z2134 34),Z3553,(R Z4162 u120 120)⟩,⟨(R Z1203 u32 32),(R u62 Z2337 62),Z3823,(R Z1203 u32 32)⟩⟩,⟨⟨(R u69 Z341 69),Z1756,(R (R Z2747 u119 119) u125 125),Z3961⟩,⟨Z681,(R Z1979 u55 55),Z3323,Z4083⟩,⟨Z1023,(R Z2191 u59 59),Z3620,Z1023⟩,⟨(R (R Z1286 u73 73) u81 81),(R u63 (R u48 Z2392 48) 63),Z3861,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z460,(R u34 Z1801 34),Z2872,Z3983⟩,⟨(R u80 Z808 80),(R u48 Z2020 48),Z3397,Z4114⟩,⟨(R u69 Z1065 69),(R u48 Z2230 48),Z3697,(R u69 Z1065 69)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2499,Z3897,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z1393 u95 95) u123 123),(R (R Z2537 u81 81) u97 97),Z3904⟩,⟨Z517,(R u34 Z1813 34),(R (R Z2884 u55 55) u64 64),Z4002⟩,⟨(R u96 (R u80 Z817 80) 96),Z2030,Z3445,(R Z4120 u120 120)⟩,⟨(R u18 Z1083 18),(R u48 Z2240 48),Z3722,(R u18 Z1083 18)⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z1473 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3926⟩,⟨(R (R Z564 u67 67) u73 73),(R Z1877 u5 5),(R u62 Z2971 62),Z4031⟩,⟨Z917,Z2096,Z3517,Z4147⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2324 u111 111),Z3784,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z309,(R u34 (R Z1729 u2 2) 34),Z2671,Z3947⟩,⟨(R u69 Z646 69),(R u34 Z1922 34),(R u62 Z3196 62),Z4054⟩,⟨(R (R Z969 u67 67) u81 81),(R u98 Z2151 98),Z3577,(R (R Z969 u67 67) u81 81)⟩,⟨Z1242,(R u48 Z2344 48),Z3831,Z1242⟩⟩,⟨⟨(R Z377 u16 16),Z1768,(R u62 Z2755 62),Z3969⟩,⟨Z735,Z1985,Z3333,Z4097⟩,⟨(R Z1044 u5 5),Z2200,Z3642,(R Z1044 u5 5)⟩,⟨(R u18 Z1303 18),(R u63 Z2401 63),Z3875,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1404,(R u34 (R u18 Z2551 18) 34),Z3910⟩,⟨Z524,(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61),Z4011⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2063 u112 112) u120 120),Z3463,Z4126⟩,⟨(R u18 Z1095 18),Z2253,Z3739,(R u18 Z1095 18)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1499 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3932⟩,⟨(R Z588 u16 16),Z1886,Z2989,Z4038⟩,⟨Z934,(R (R Z2115 u73 73) u97 97),Z3536,Z4153⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R Z2328 u111 111) u125 125),Z3799,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z320,(R u98 Z1740 98),Z2700,Z3953⟩,⟨(R u69 Z653 69),(R u98 Z1942 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4059⟩,⟨(R u18 Z981 18),(R u98 Z2158 98),Z3589,(R u18 Z981 18)⟩,⟨Z1259,(R (R Z2376 u112 112) u126 126),Z3837,Z1259⟩⟩,⟨⟨(R u1 Z411 1),Z1780,(R u62 Z2767 62),Z3974⟩,⟨(R u80 Z751 80),(R (R Z2008 u111 111) u119 119),Z3341,Z4106⟩,⟨(R u69 Z1052 69),(R (R Z2219 u111 111) u123 123),Z3661,(R u69 Z1052 69)⟩,⟨Z1341,(R (R u48 Z2456 48) u64 64),Z3882,Z1341⟩⟩⟩,⟨⟨⟨Z158,(R Z1420 u32 32),(R u98 (R u82 Z2577 82) 98),Z3915⟩,⟨Z531,(R u98 Z1837 98),Z2958,Z4022⟩,⟨(R u18 (R Z900 u2 2) 18),Z2076,Z3488,Z4130⟩,⟨(R (R Z1126 u88 88) u94 94),Z2285,Z3760,(R (R Z1126 u88 88) u94 94)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),(R u62 Z1519 62),Z2647,(R Z3936 u120 120)⟩,⟨Z618,(R u69 Z1894 69),Z3086,Z4043⟩,⟨Z940,(R u34 Z2125 34),Z3543,(R Z4158 u120 120)⟩,⟨Z1189,(R u62 (R u48 Z2332 48) 62),Z3806,Z1189⟩⟩,⟨⟨(R u69 Z330 69),Z1751,(R (R Z2724 u55 55) u61 61),(R Z3957 u120 120)⟩,⟨Z660,Z1962,Z3318,(R Z4063 u124 124)⟩,⟨(R u82 Z999 82),Z2172,Z3596,(R u82 Z999 82)⟩,⟨Z1274,(R u63 (R u48 Z2385 48) 63),Z3854,Z1274⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1796 u67 67) u97 97),(R (R Z2800 u120 120) u126 126),Z3978⟩,⟨(R u80 Z804 80),(R u48 Z2013 48),Z3375,(R Z4110 u120 120)⟩,⟨(R u69 Z1059 69),(R u48 Z2224 48),Z3684,(R u69 Z1059 69)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3886,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1464,Z2594,Z3920⟩,⟨Z557,Z1860,(R (R Z2964 u123 123) u125 125),Z4027⟩,⟨(R u82 Z910 82),Z2088,Z3496,Z4143⟩,⟨Z1135,(R Z2300 u61 61),Z3764,Z1135⟩⟩,⟨⟨(R u69 Z281 69),(R u34 (R u1 Z1668 1) 34),Z2656,Z3941⟩,⟨Z630,(R u34 Z1910 34),(R (R Z3094 u59 59) u64 64),Z4047⟩,⟨Z961,(R u34 Z2135 34),Z3560,(R (R Z4163 u120 120) u124 124)⟩,⟨(R Z1208 u32 32),(R u62 Z2339 62),Z3826,(R Z1208 u32 32)⟩⟩,⟨⟨(R u69 Z342 69),Z1763,(R (R Z2748 u119 119) u125 125),Z3963⟩,⟨(R Z694 u16 16),Z1980,Z3325,Z4088⟩,⟨Z1025,(R Z2193 u59 59),Z3632,Z1025⟩,⟨Z1288,(R u63 Z2394 63),Z3866,Z1288⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u34 Z1802 34),Z2878,Z3985⟩,⟨(R u96 (R u80 Z809 80) 96),Z2021,Z3399,Z4116⟩,⟨(R u69 Z1069 69),Z2233,Z3703,(R u69 Z1069 69)⟩,⟨Z1381,Z2511,Z3898,Z1381⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
