import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10940022812) (lf 155655) (lf 155655)) (lf 127005875314855) (lf 50033081278475) (lf 843855)) (node (node (lf 1140973579) (lf 113261912113206) (lf 1140973579) (lf 1140973579)) (lf 63225878470707) (lf 1089990970819895442) (lf 2072819)) (node (node (lf 5838659591) (lf 14362165334) (lf 5838659591) (lf 5838659591)) (lf 66524816023605) (lf 9150593986187843240136) (lf 3277107)) (node (lf 121508719730829) (lf 139101174472877) (lf 133056209641634) (lf 3285391))) (node (node (node (lf 4765048839) (lf 138548935098396) (lf 4765048839) (lf 4765048839)) (lf 11342766217) (lf 7315496973) (lf 64329148424243)) (node (node (lf 44533509398543) (lf 119859250413626) (lf 44533509398543) (lf 44533509398543)) (lf 8929061901273685835922) (lf 14564368533) (lf 139104664527037)) (node (node (lf 84628054252200188107210760) (lf 15033253984) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136902151184565) (lf 53332555817037) (lf 3408193)) (node (lf 2214797329) (lf 12953551008) (lf 128108608643271) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 14631067738) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 113813011087502) (lf 66528306159669)) (node (node (lf 10134659219) (lf 15369502784) (lf 10134659219) (lf 10134659219)) (lf 12416622741) (lf 118211594469526) (lf 3178773)) (node (node (lf 7969822190145161576596) (lf 16913309820) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1414162721943142426) (lf 123709890977997) (lf 3244369)) (node (lf 106113677861009) (lf 56630687899719) (lf 136904835915945) (lf 9664225296))) (node (node (node (lf 13624254603) (lf 1425475) (lf 13624254603) (lf 13624254603)) (lf 96218744414351) (lf 63228026216531) (lf 9298262528114529304756)) (node (node (lf 99516071190675) (lf 16912449603) (lf 99516071190675) (lf 99516071190675)) (lf 101717107859607) (lf 123709622509781) (lf 3178789)) (node (lf 120407060603027) (lf 68723570860077) (lf 9298154428528259072156) (lf 3318163)) (node (lf 434221) (lf 5973286983) (lf 68727060930667) (lf 100065759117336)))) (node (node (node (node (lf 1335431) (lf 105563585773596) (lf 1335431) (lf 1335431)) (lf 127005875298439) (lf 113813212455051) (lf 7584194641)) (node (node (lf 9961593089371192508422) (lf 12214640694) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 92487031319405306755432466) (lf 7852433491) (lf 1990843)) (node (node (lf 100615582834823) (lf 138552827412566) (lf 100615582834823) (lf 100615582834823)) (lf 66524279021593) (lf 51133398212635) (lf 3424567)) (node (lf 8117414157133615939724) (lf 9298023808194401697964) (lf 958565) (lf 3424627))) (node (node (node (lf 11208351879) (lf 12215148598) (lf 11208351879) (lf 11208351879)) (lf 15637749897) (lf 15906611405) (lf 1666395641519685682)) (node (node (lf 87970662170764) (lf 126456320278586) (lf 87970662170764) (lf 87970662170764)) (lf 3557187605) (lf 1761367) (lf 3227907)) (node (node (lf 101715631349911) (lf 138553498501216) (lf 101715631349911) (lf 101715631349911)) (lf 136902151184537) (lf 51133398294557) (lf 3547567)) (node (lf 6509830161) (lf 680003) (lf 127558852821158) (lf 3416479))) (node (node (node (lf 900812294652502150) (lf 868387) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234859) (lf 53331750412365) (lf 112434528969722038816768052)) (node (node (lf 10403111059) (lf 133053792796736) (lf 10403111059) (lf 10403111059)) (lf 16443154581) (lf 53332287348809) (lf 3490073)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (lf 12685107355) (lf 121510733389981) (lf 3359063)) (node (lf 864779649611399312) (lf 127007486189767) (lf 8855486620552901755048) (lf 123154966773776))) (node (node (node (lf 11476885643) (lf 15033811040) (lf 11476885643) (lf 11476885643)) (lf 11745443982) (lf 102158438002440724053245970) (lf 1693419988130267224)) (node (node (lf 99516339658901) (lf 13825253454) (lf 99516339658901) (lf 99516339658901)) (lf 101167352135830) (lf 136904298930391) (lf 3309861)) (node (lf 120409073868939) (lf 68723839311917) (lf 1585320401323098144) (lf 3490145)) (node (lf 1482915) (lf 7047028745) (lf 110016382146554406048989228) (lf 113259898847256)))) (node (node (node (node (lf 89070240874630) (lf 119857237147676) (lf 89070240874630) (lf 89070240874630)) (lf 3288670247) (lf 119860459298954) (lf 7583965233)) (node (node (lf 113809185431687) (lf 131953610063926) (lf 113809185431687) (lf 113809185431687)) (lf 102816485367955) (lf 6241820693) (lf 68727329235005)) (node (node (lf 118209782145159) (lf 126458467762266) (lf 118209782145159) (lf 118209782145159)) (lf 136901614297269) (lf 1558295504352788506) (lf 3359035)) (node (lf 157232310468622) (lf 1441187618913452080) (lf 2007269) (lf 3342709))) (node (node (node (lf 13356032135) (lf 12886237248) (lf 13356032135) (lf 13356032135)) (lf 58827831861259) (lf 5436465227) (lf 16443662515)) (node (node (lf 1543675923) (lf 136351925076026) (lf 1543675923) (lf 1543675923)) (lf 7852204085) (lf 1540278906820018198) (lf 3326211)) (node (node (lf 119309428007063) (lf 1876074) (lf 119309428007063) (lf 119309428007063)) (lf 9150418326558640242840) (lf 68725987057749) (lf 3260741)) (node (lf 53328528777233) (lf 11953940565911115726914) (lf 1908841) (lf 3383707))) (node (node (node (lf 1812062219) (lf 16241279011) (lf 1812062219) (lf 1812062219)) (lf 7315365933) (lf 53331750395921) (lf 136905641320661)) (node (node (lf 14161240211) (lf 14362001475) (lf 14161240211) (lf 14161240211)) (lf 31339772698647) (lf 48934106505241) (lf 3391773)) (node (node (lf 3959644179) (lf 16643981418) (lf 3959644179) (lf 3959644179)) (lf 1548349) (lf 139103322218701) (lf 3539287)) (node (lf 319523) (lf 118211393151111) (lf 7315742795) (lf 131951059927056))) (node (node (node (lf 42333143965709) (lf 1425514) (lf 42333143965709) (lf 42333143965709)) (lf 62126769446957) (lf 118211795902611) (lf 136905641238745)) (node (node (lf 1237015) (lf 133054732320846) (lf 1237015) (lf 1237015)) (lf 35737953558581) (lf 136903762043033) (lf 3309863)) (node (lf 1286173) (lf 106115557187757) (lf 15101296856) (lf 3342691)) (node (lf 1876141) (lf 15638143177) (lf 139104127393965) (lf 10201374744)))) (node (node (node (node (lf 1543626759) (lf 10469851164) (lf 1543626759) (lf 1543626759)) (lf 3288670217) (lf 7315497035) (lf 1974508)) (node (node (lf 783705509597364358) (lf 105565599039546) (lf 783705509597364358) (lf 783705509597364358)) (lf 6863008549520194945170) (lf 16443416787) (lf 1711436585126035516)) (node (node (lf 963870386017198214) (lf 136354072559706) (lf 963870386017198214) (lf 963870386017198214)) (lf 101717107875993) (lf 14698504347) (lf 3522875)) (node (lf 2214830105) (lf 106115557171361) (lf 7047274535) (lf 3424633))) (node (node (node (lf 9740205152083120300038) (lf 13825761358) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 102816082649227) (lf 5302214671) (lf 1099011914909499570)) (node (node (lf 5570224147) (lf 117660629778496) (lf 5570224147) (lf 5570224147)) (lf 12685058227) (lf 118761685926086) (lf 3547567)) (node (node (lf 119309428072601) (lf 16242221170) (lf 119309428072601) (lf 119309428072601)) (lf 33539064487963) (lf 68725987057693) (lf 3211591)) (node (lf 123705863938201) (lf 1745101) (lf 136905372803303) (lf 11678122000))) (node (node (node (lf 5033385995) (lf 16912769148) (lf 5033385995) (lf 5033385995)) (lf 15906218155) (lf 1728595) (lf 139104664330421)) (node (node (lf 15944596496403) (lf 868419) (lf 15944596496403) (lf 15944596496403)) (lf 1396146674501730326) (lf 66526963769417) (lf 3408159)) (node (node (lf 6107389979) (lf 138554572243056) (lf 6107389979) (lf 6107389979)) (lf 68723839311931) (lf 139103053652125) (lf 3440987)) (node (lf 1368227) (lf 1035941177416278150) (lf 7181459531) (lf 85772107743256))) (node (node (node (lf 112710479126669) (lf 16912859260) (lf 112710479126669) (lf 112710479126669)) (lf 11216124826914660876304) (lf 133605092909203) (lf 136905574121688)) (node (node (lf 47832447000599) (lf 123159664394326) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023607) (lf 136904298930377) (lf 3326251)) (node (lf 85837127663781805736280076) (lf 103916399599773) (lf 123709823844512) (lf 3244397)) (node (lf 10847144904496058220550) (lf 1663051) (lf 925799) (lf 131951596797976))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11678220316) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100617059360903) (lf 58829979607051) (lf 1648379043383132238)) (node (node (lf 1140973575) (lf 117659958689846) (lf 1140973575) (lf 1140973575)) (lf 63225610002451) (lf 1089990970954113170) (lf 2072795)) (node (node (lf 5838921751) (lf 131955757547606) (lf 5838921751) (lf 5838921751)) (lf 35737953443865) (lf 9150562459341049888920) (lf 3309875)) (node (lf 6936696433977169445004) (lf 139101174472861) (lf 827491) (lf 3309935))) (node (node (node (lf 9597689991) (lf 1425443) (lf 9597689991) (lf 9597689991)) (lf 15637749927) (lf 14832738507) (lf 63228563054643)) (node (node (lf 79724190736521) (lf 123157785346106) (lf 79724190736521) (lf 79724190736521)) (lf 1482805) (lf 16443482325) (lf 1139544861982818492)) (node (node (lf 84628054252200188107194376) (lf 131956428636256) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614280857) (lf 68725987057755) (lf 3440961)) (node (lf 4362346521) (lf 12953518240) (lf 128108608643239) (lf 3219847))) (node (node (node (lf 110511187435657) (lf 15033720928) (lf 110511187435657) (lf 110511187435657)) (lf 3288703019) (lf 13893189774) (lf 68727329415253)) (node (node (lf 10403094675) (lf 126456722931776) (lf 10403094675) (lf 10403094675)) (lf 16443187381) (lf 1777753) (lf 3277077)) (node (node (lf 7969822186296669536392) (lf 15435907174) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399648939) (lf 139103322218715) (lf 3162451)) (node (lf 123705863905425) (lf 56630687948871) (lf 136905372803273) (lf 113259361976336))) (node (node (node (lf 10403045515) (lf 13825851470) (lf 10403045515) (lf 10403045515)) (lf 96218677297294) (lf 63227757748243) (lf 9298276040562678857908)) (node (node (lf 117108257235091) (lf 117661569302606) (lf 117108257235091) (lf 117108257235091)) (lf 100617327796375) (lf 136903762043093) (lf 3195173)) (node (lf 102814874558603) (lf 68723570860061) (lf 1843297) (lf 3375457)) (node (lf 10773348927599370633250) (lf 5973352521) (lf 68726792478765) (lf 102264782405656)))) (node (node (node (node (lf 1204363) (lf 10469531676) (lf 1204363) (lf 1204363)) (lf 6715398561535624495238) (lf 120410282221707) (lf 7584194609)) (node (node (lf 96216999387275) (lf 15369420854) (lf 96216999387275) (lf 96216999387275)) (lf 102816619602099) (lf 5704933397) (lf 1794235)) (node (node (lf 118207768879239) (lf 123159932829786) (lf 118207768879239) (lf 118207768879239)) (lf 94300641436780481642561560) (lf 1558296054712647754) (lf 3506487)) (node (lf 8117414155484147122316) (lf 9298010295745849426076) (lf 1876195) (lf 3506547))) (node (node (node (lf 13355835527) (lf 12482723875) (lf 13355835527) (lf 13355835527)) (lf 1044936279962468488) (lf 14832738445) (lf 1666395090623021106)) (node (node (lf 87970662170760) (lf 12483117114) (lf 87970662170760) (lf 87970662170760)) (lf 7852171315) (lf 1540279456911474758) (lf 3260675)) (node (node (lf 119307817394327) (lf 15435874405) (lf 119307817394327) (lf 119307817394327)) (lf 136901614182553) (lf 68725718605901) (lf 3178821)) (node (lf 6510092321) (lf 811075) (lf 1044962122311188646) (lf 3441021))) (node (node (node (lf 1138699) (lf 1335402) (lf 1138699) (lf 1138699)) (lf 4094042157) (lf 53331750412361) (lf 112434676543674628493180980)) (node (node (lf 12013723795) (lf 136352327729216) (lf 12013723795) (lf 12013723795)) (lf 9002857885867424759956) (lf 66526963769431) (lf 3522841)) (node (node (lf 3959660571) (lf 138553901154406) (lf 3959660571) (lf 3959660571)) (lf 12550824107) (lf 139103053766813) (lf 3408215)) (node (lf 1008894837687255184) (lf 127008023060679) (lf 9150634525732254580904) (lf 15369109520))) (node (node (node (lf 13624369291) (lf 1425509) (lf 13624369291) (lf 13624369291)) (lf 11745411214) (lf 102158438020455122562727954) (lf 1693419988130267192)) (node (node (lf 117108525703317) (lf 126457662455886) (lf 117108525703317) (lf 117108525703317)) (lf 101167352037526) (lf 123709622509721) (lf 3326245)) (node (lf 981886983818403986) (lf 68723839311901) (lf 1585320401323032608) (lf 3514795)) (node (lf 1417385) (lf 14564270279) (lf 139104396091597) (lf 117657945423896)))) (node (node (node (node (lf 1006706695) (lf 123155772080156) (lf 1006706695) (lf 1006706695)) (lf 3825541159) (lf 1679437) (lf 62129722695729)) (node (node (lf 113811198713999) (lf 133053121708086) (lf 113811198713999) (lf 113811198713999)) (lf 102816619585683) (lf 7852433429) (lf 1711436585663037532)) (node (node (lf 819738705199775878) (lf 14630600794) (lf 819738705199775878) (lf 819738705199775878)) (lf 106115288719529) (lf 14832853203) (lf 3391803)) (node (lf 157232310435854) (lf 1441187618913452064) (lf 1892455) (lf 3252619))) (node (node (node (lf 13745036271623) (lf 548899) (lf 13745036271623) (lf 13745036271623)) (lf 10994736873683535806474) (lf 5436465223) (lf 16309313747)) (node (node (lf 1812111379) (lf 138550948364346) (lf 1812111379) (lf 1812111379)) (lf 4094074901) (lf 119311441748119) (lf 3350935)) (node (node (lf 101715094446217) (lf 16107044965) (lf 101715094446217) (lf 101715094446217)) (lf 9150449853405299277976) (lf 53332555767837) (lf 3293509)) (node (lf 53330676293657) (lf 1679561) (lf 66527500755017) (lf 83572547584016))) (node (node (node (lf 2885804043) (lf 16241680498) (lf 2885804043) (lf 2885804043)) (lf 7315234829) (lf 53331750363153) (lf 136905641320629)) (node (node (lf 14161436819) (lf 14630469699) (lf 14161436819) (lf 14161436819)) (lf 11437233557518980268054) (lf 66526426882073) (lf 3490077)) (node (node (lf 6107127827) (lf 16912449642) (lf 6107127827) (lf 6107127827)) (lf 35738222026805) (lf 123709890863261) (lf 3293529)) (node (lf 352291) (lf 127007486173319) (lf 7315742763) (lf 133050571571216))) (node (node (node (lf 86321394720907) (lf 16107552880) (lf 86321394720907) (lf 86321394720907)) (lf 35737416572945) (lf 120410819158163) (lf 136905641238713)) (node (node (lf 1677910035) (lf 136353267253326) (lf 1677910035) (lf 1677910035)) (lf 66524279136309) (lf 136904298930389) (lf 3326247)) (node (lf 33537319477275) (lf 106115557187741) (lf 123709823844512) (lf 3359079)) (node (lf 1876149) (lf 14564270217) (lf 1135039063399366828) (lf 15369175064)))) (node (node (node (node (lf 2617368583) (lf 131951865233436) (lf 2617368583) (lf 2617368583)) (lf 7046832169) (lf 6241787981) (lf 1974504)) (node (node (lf 927820697673220230) (lf 12482797626) (lf 927820697673220230) (lf 927820697673220230)) (lf 8929061901273753084066) (lf 14295916693) (lf 16980549869)) (node (node (lf 963870385950048390) (lf 138553095848026) (lf 963870385950048390) (lf 963870385950048390)) (lf 136901614297257) (lf 990912328639266970) (lf 3277117)) (node (lf 2214830097) (lf 106115490054304) (lf 6913024071) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 14362001443) (lf 84122371432583) (lf 84122371432583)) (lf 837765199746654370) (lf 5302181903) (lf 2007157)) (node (node (lf 3422773267) (lf 119859653066816) (lf 3422773267) (lf 3422773267)) (lf 12148170901) (lf 972895731106496662) (lf 3383707)) (node (node (lf 119309428007049) (lf 16643981413) (lf 119309428007049) (lf 119309428007049)) (lf 1414163272303001642) (lf 68725718491165) (lf 3342663)) (node (lf 106113677893777) (lf 1876173) (lf 132506789404873) (lf 100065222246416))) (node (node (node (lf 5033517067) (lf 12215238710) (lf 5033517067) (lf 5033517067)) (lf 12684992653) (lf 50033618231379) (lf 9298276040563618513108)) (node (node (lf 46731190542357) (lf 16107044931) (lf 46731190542357) (lf 46731190542357)) (lf 1396146124410372118) (lf 53332287234073) (lf 3440927)) (node (node (lf 50031738707979) (lf 136355683172466) (lf 50031738707979) (lf 50031738707979)) (lf 33539064504349) (lf 9298167940976811344076) (lf 3490139)) (node (lf 1400995) (lf 1035945575462789254) (lf 7181459499) (lf 10200834072))) (node (node (node (lf 112711552966797) (lf 102266795671606) (lf 112711552966797) (lf 112711552966797)) (lf 1466419) (lf 1089990970954121427) (lf 136905574121656)) (node (node (lf 3691175955) (lf 14362124374) (lf 3691175955) (lf 3691175955)) (lf 66524279136297) (lf 123709622395033) (lf 3211569)) (node (lf 103914654638229) (lf 106115557138589) (lf 1859683) (lf 3309933)) (node (lf 100617059377319) (lf 50033081294923) (lf 925775) (lf 133051108442136))))) (node (node (node (node (node (lf 1138823) (lf 100066027552796) (lf 1138823) (lf 1138823)) (lf 127005875364007) (lf 99740291179273090748661770) (lf 1974385)) (node (node (lf 5301739535) (lf 119858981978166) (lf 5301739535) (lf 5301739535)) (lf 92484965266054652776169490) (lf 5973385299) (lf 2072763)) (node (node (lf 100615582834835) (lf 133055269191766) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023593) (lf 9150593986187708924056) (lf 3359031)) (node (lf 8117288054694580748428) (lf 139100905971869) (lf 860261) (lf 3359091))) (node (node (node (lf 11208302727) (lf 1425571) (lf 11208302727) (lf 11208302727)) (lf 12416524425) (lf 15906480331) (lf 1666395641519816786)) (node (node (lf 88520417992841) (lf 12483076154) (lf 88520417992841) (lf 88520417992841)) (lf 3825639475) (lf 16443416725) (lf 3162371)) (node (node (lf 101715094462613) (lf 133055940280416) (lf 101715094462613) (lf 101715094462613)) (lf 106115288604825) (lf 53332555816989) (lf 3506497)) (node (lf 6509830169) (lf 581699) (lf 128108608413863) (lf 3375485))) (node (node (node (lf 756688309946753158) (lf 15435874339) (lf 756688309946753158) (lf 756688309946753158)) (lf 4094009387) (lf 13893157006) (lf 68727597867093)) (node (node (lf 12013707411) (lf 12885770304) (lf 12013707411) (lf 12013707411)) (lf 12685058197) (lf 53332287348821) (lf 3375385)) (node (node (lf 7969822190145161576584) (lf 131956831289446) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685107379) (lf 123709890977949) (lf 3277139)) (node (lf 123708011454617) (lf 98531217785703672605851654) (lf 136905372803241) (lf 117657408552976))) (node (node (node (lf 11476787339) (lf 14362722390) (lf 11476787339) (lf 11476787339)) (lf 11745444006) (lf 63228026183699) (lf 2039929)) (node (node (lf 99516339626131) (lf 119860592590926) (lf 99516339626131) (lf 99516339626131)) (lf 828762948696850582) (lf 119311441764505) (lf 3227941)) (node (lf 120407060603019) (lf 68723839311925) (lf 53332555800657) (lf 3408225)) (node (lf 1384611) (lf 7047094345) (lf 68727060930637) (lf 105563317338136)))) (node (node (node (node (lf 1335435) (lf 113260167282716) (lf 1335435) (lf 1335435)) (lf 8486322021408760414342) (lf 120410416439435) (lf 7584161873)) (node (node (lf 113809185431691) (lf 126456051843126) (lf 113809185431691) (lf 113809185431691)) (lf 100617462112403) (lf 7852466261) (lf 138554707230906)) (node (node (lf 118209782161559) (lf 14630559834) (lf 118209782161559) (lf 118209782161559)) (lf 106115288719541) (lf 1558296054712647706) (lf 3522871)) (node (lf 8117414157133615890572) (lf 1581121) (lf 1908965) (lf 3539315))) (node (node (node (lf 11208417415) (lf 12483584058) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 15906480269) (lf 16443662563)) (node (node (lf 87970662154376) (lf 131953878499386) (lf 87970662154376) (lf 87970662154376)) (lf 4094107701) (lf 1540279456911474710) (lf 3285391)) (node (node (lf 101715094462601) (lf 15436914790) (lf 101715094462601) (lf 101715094462601)) (lf 7084382990303170461848) (lf 51133398229021) (lf 3195205)) (node (lf 18143888220177) (lf 598083) (lf 127558852591782) (lf 3506557))) (node (node (node (lf 1006739467) (lf 16107044899) (lf 1006739467) (lf 1006739467)) (lf 3288702989) (lf 53331750412305) (lf 112434676557187076642734132)) (node (node (lf 14161207443) (lf 138551351017536) (lf 14161207443) (lf 14161207443)) (lf 1499191) (lf 53332287348761) (lf 3244315)) (node (node (lf 6107144219) (lf 16107044970) (lf 6107144219) (lf 6107144219)) (lf 12550758555) (lf 139103322218709) (lf 3424599)) (node (lf 1008911880453062800) (lf 118210990497927) (lf 9150666052578913616040) (lf 126453501706256))) (node (node (node (lf 13624500363) (lf 1876142) (lf 13624500363) (lf 13624500363)) (lf 96218677297294) (lf 120410953392339) (lf 1693419988130136120)) (node (node (lf 117110136348821) (lf 13825294414) (lf 117110136348821) (lf 117110136348821)) (lf 100617260679318) (lf 136903762043081) (lf 3162407)) (node (lf 981886983818403978) (lf 95509714816837451367415836) (lf 1585320401054597152) (lf 3539297)) (node (lf 1482921) (lf 15638012103) (lf 139104396091565) (lf 119856968712216)))) (node (node (node (node (lf 2617319431) (lf 15369207836) (lf 2617319431) (lf 2617319431)) (lf 7046766631) (lf 5436448843) (lf 16175169768)) (node (node (lf 113811198697611) (lf 136351656640566) (lf 113811198697611) (lf 113811198697611)) (lf 133603213631667) (lf 14564368595) (lf 1711436585663037500)) (node (node (lf 963853893275631750) (lf 131956025983066) (lf 963853893275631750) (lf 963853893275631750)) (lf 106115288719513) (lf 14832853195) (lf 3440955)) (node (lf 157231907782670) (lf 1441187618913386528) (lf 7047274595) (lf 3375481))) (node (node (node (lf 22541666230281) (lf 1335363) (lf 22541666230281) (lf 22541666230281)) (lf 102816082665643) (lf 5436465167) (lf 16309313715)) (node (node (lf 3422724115) (lf 12885450816) (lf 3422724115) (lf 3422724115)) (lf 7852236853) (lf 119311441649815) (lf 3449251)) (node (node (lf 119309428007061) (lf 16108003440) (lf 119309428007061) (lf 119309428007061)) (lf 1531963) (lf 68725987057741) (lf 3342661)) (node (lf 88521223381137) (lf 1745097) (lf 66527500754985) (lf 85771570872336))) (node (node (node (lf 5033287691) (lf 16643981347) (lf 5033287691) (lf 5033287691)) (lf 12684992683) (lf 62128917192721) (lf 139104933028021)) (node (node (lf 7748434236364146507923) (lf 15033172035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501828646) (lf 66526963769429) (lf 3522845)) (node (node (lf 3959644171) (lf 133057014022256) (lf 3959644171) (lf 3959644171)) (lf 35738222026797) (lf 139103322218653) (lf 3359067)) (node (lf 417827) (lf 127008023044231) (lf 59930565173323) (lf 136349106503696))) (node (node (node (lf 95118293049483) (lf 16241770610) (lf 95118293049483) (lf 95118293049483)) (lf 62126769446953) (lf 133604958691475) (lf 136905641107641)) (node (node (lf 3691192343) (lf 138552290541646) (lf 3691192343) (lf 3691192343)) (lf 35737953558569) (lf 123709622493337) (lf 3244331)) (node (lf 51129237069845) (lf 139101174472891) (lf 15101296800) (lf 3211625)) (node (lf 1026919682631073954) (lf 15638012041) (lf 1135037413527748780) (lf 126454038577176)))) (node (node (node (node (lf 4764852231) (lf 133051376877596) (lf 4764852231) (lf 4764852231)) (lf 7046897705) (lf 7315529805) (lf 16175169768)) (node (node (lf 1187857) (lf 113262180548666) (lf 1187857) (lf 1187857)) (lf 8929043885775664726162) (lf 14832836821) (lf 16980484317)) (node (node (lf 1253401) (lf 15369764960) (lf 1253401) (lf 1253401)) (lf 136901614297241) (lf 1810525) (lf 3350935)) (node (lf 4362346525) (lf 12953551032) (lf 6912794663) (lf 3506553))) (node (node (node (lf 92919001325703) (lf 14362632278) (lf 92919001325703) (lf 92919001325703)) (lf 783720904639398026) (lf 113813078204559) (lf 68727597867123)) (node (node (lf 5570256915) (lf 123158187999296) (lf 5570256915) (lf 5570256915)) (lf 16443154611) (lf 118761685926038) (lf 3211529)) (node (node (lf 6789122479188201341064) (lf 16644874360) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1414163272303001626) (lf 105181121531399715324264476) (lf 3342667)) (node (lf 123705863938193) (lf 125358554317000) (lf 132506789404841) (lf 102264245534736))) (node (node (node (lf 10403029131) (lf 12483674170) (lf 10403029131) (lf 10403029131)) (lf 15906349229) (lf 63227757764691) (lf 9298276040563618513076)) (node (node (lf 10182981059645553156114) (lf 16241279043) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 101717107957927) (lf 66526963769369) (lf 3490079)) (node (node (lf 85232590957988797898440714) (lf 138554706460786) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 68723570860085) (lf 9298167940976811344028) (lf 3539291)) (node (lf 1466531) (lf 1646665) (lf 7181262891) (lf 10939990040))) (node (node (node (lf 918828891648401546) (lf 105565330604086) (lf 918828891648401546) (lf 918828891648401546)) (lf 32439284441139) (lf 981902380739747986) (lf 136905573990584)) (node (node (lf 5838659603) (lf 15369683030) (lf 5838659603) (lf 5838659603)) (lf 66524279136281) (lf 136904298930329) (lf 3244337)) (node (lf 121506572181645) (lf 139101174472885) (lf 106993846205060452603936802) (lf 3342701)) (node (lf 127005338443943) (lf 58829979623499) (lf 876647) (lf 136349643374616))))) (node (node (node (node (node (lf 1204359) (lf 102265050841116) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 120410416455883) (lf 7584194665)) (node (node (lf 5301723147) (lf 123157516910646) (lf 5301723147) (lf 5301723147)) (lf 92487031301390908245950482) (lf 6241820755) (lf 1990875)) (node (node (lf 118207768879251) (lf 136353804124246) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023577) (lf 1794139) (lf 3408183)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 893029) (lf 3391859))) (node (node (node (lf 10134610055) (lf 12214255651) (lf 10134610055) (lf 10134610055)) (lf 15637881001) (lf 13758980237) (lf 1666395641519816754)) (node (node (lf 720655664502898824) (lf 15369453626) (lf 720655664502898824) (lf 720655664502898824)) (lf 4094074931) (lf 9003002018649834406036) (lf 3187075)) (node (node (lf 88520954929289) (lf 136354475212896) (lf 88520954929289) (lf 88520954929289)) (lf 136902151184553) (lf 68725718605909) (lf 3522881)) (node (lf 4362346513) (lf 614467) (lf 127558852821190) (lf 3391869))) (node (node (node (lf 900812294115631238) (lf 15436374118) (lf 900812294115631238) (lf 900812294115631238)) (lf 3020251149) (lf 113813011087502) (lf 68727597867061)) (node (node (lf 14161191059) (lf 131954281152576) (lf 14161191059) (lf 14161191059)) (lf 16443220149) (lf 48934106603545) (lf 3424537)) (node (node (lf 7969822190145161560200) (lf 133056342933606) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12685107371) (lf 121510733455517) (lf 3342675)) (node (lf 123708011454609) (lf 118211393167559) (lf 132506789159081) (lf 119856431841296))) (node (node (node (lf 13624270987) (lf 14631157850) (lf 13624270987) (lf 13624270987)) (lf 96218677297294) (lf 102157552558725185994768402) (lf 66528305946681)) (node (node (lf 117108525670547) (lf 123159127523406) (lf 117108525670547) (lf 117108525670547)) (lf 101167352135846) (lf 123709622509769) (lf 3260709)) (node (lf 120409073868947) (lf 35738221912093) (lf 1585320401323098192) (lf 3440993)) (node (lf 1417379) (lf 5436416009) (lf 68727060930605) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 113263389532298) (lf 7584161841)) (node (node (lf 96216999387271) (lf 12214681654) (lf 96216999387271) (lf 96216999387271)) (lf 133602945179827) (lf 5973385237) (lf 2072701)) (node (node (lf 118209782145171) (lf 15369715802) (lf 118209782145171) (lf 118209782145171)) (lf 101717107974297) (lf 1558296054712582170) (lf 3211577)) (node (lf 157232310468630) (lf 35738222010417) (lf 1941733) (lf 3309941))) (node (node (node (lf 13355901063) (lf 12885426211) (lf 13355901063) (lf 13355901063)) (lf 58827831877675) (lf 1695823) (lf 16443662547)) (node (node (lf 1204243) (lf 133053390143546) (lf 1204243) (lf 1204243)) (lf 3825639445) (lf 1540279456911376406) (lf 3293443)) (node (node (lf 119307280507017) (lf 868453) (lf 119307280507017) (lf 119307280507017)) (lf 9150449853405433594024) (lf 68725718605853) (lf 3227973)) (node (lf 35736342732817) (lf 630857) (lf 127008761233574) (lf 3539325))) (node (node (node (lf 2885787659) (lf 16107462768) (lf 2885787659) (lf 2885787659)) (lf 7315267629) (lf 62128917192781) (lf 139104933028083)) (node (node (lf 12013756563) (lf 13825065027) (lf 12013756563) (lf 12013756563)) (lf 31339772796951) (lf 66526426882121) (lf 3375389)) (node (node (lf 50031738724379) (lf 16241279082) (lf 50031738724379) (lf 50031738724379)) (lf 846779546229620890) (lf 123709890928797) (lf 3490135)) (node (lf 1008911880453030032) (lf 127008023109831) (lf 7315742819) (lf 9664544784))) (node (node (node (lf 7453250302387237781643) (lf 15436464230) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737416605713) (lf 133605092925651) (lf 1693419987324829752)) (node (node (lf 954862087519248530) (lf 131955220676686) (lf 954862087519248530) (lf 954862087519248530)) (lf 1515577) (lf 119311441666201) (lf 3260711)) (node (lf 981886983751221386) (lf 106115557187765) (lf 123709890961569) (lf 3162467)) (node (lf 1482925) (lf 13490512009) (lf 132507057627309) (lf 123155503644696)))) (node (node (node (node (lf 4764803079) (lf 126454307012636) (lf 4764803079) (lf 4764803079)) (lf 3825606697) (lf 6241755211) (lf 16175169768)) (node (node (lf 113811198697607) (lf 138550679928886) (lf 113811198697607) (lf 113811198697607)) (lf 133602945163411) (lf 14832804051) (lf 1711436585662906428)) (node (node (lf 963870386017198226) (lf 133055537627226) (lf 963870386017198226) (lf 963870386017198226)) (lf 136902151184567) (lf 14698569931) (lf 3506491)) (node (lf 1318945) (lf 1441187618644951072) (lf 7047274567) (lf 3408249))) (node (node (node (lf 40133852274697) (lf 13825064995) (lf 40133852274697) (lf 40133852274697)) (lf 96218878664843) (lf 5302214727) (lf 16309182643)) (node (node (lf 1812127763) (lf 113262583201856) (lf 1812127763) (lf 1812127763)) (lf 12416622771) (lf 118211661586583) (lf 3514795)) (node (node (lf 101715631349897) (lf 16241279077) (lf 101715631349897) (lf 101715631349897)) (lf 33539064487979) (lf 53332555702301) (lf 3162439)) (node (lf 106113677893785) (lf 1876169) (lf 108807456308923179341512744) (lf 10939924496))) (node (node (node (lf 2885902347) (lf 16644333688) (lf 2885902347) (lf 2885902347)) (lf 11611234445) (lf 101553901283135817486237712) (lf 136905641074869)) (node (node (lf 1220629) (lf 15435874371) (lf 1220629) (lf 1220629)) (lf 1396146674501828630) (lf 53332287332377) (lf 3359007)) (node (node (lf 6107127819) (lf 136355548954736) (lf 6107127819) (lf 6107127819)) (lf 35738222026781) (lf 139103053717661) (lf 3391835)) (node (lf 811043) (lf 963883583378350214) (lf 59930564976683) (lf 138548129792016))) (node (node (node (lf 95118293082253) (lf 16644423800) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446929) (lf 120410953375891) (lf 136904835801273)) (node (node (lf 5838675991) (lf 119861129461846) (lf 5838675991) (lf 5838675991)) (lf 35737953558553) (lf 136903762026649) (lf 3309867)) (node (lf 85837127663781805736280084) (lf 103916399665309) (lf 15101264032) (lf 3309929)) (node (lf 1368103) (lf 1044953874296258696) (lf 925803) (lf 10201415704)))) (node (node (node (node (lf 4764917767) (lf 136349911810076) (lf 4764917767) (lf 4764917767)) (lf 12416524455) (lf 5436448781) (lf 1990771)) (node (node (lf 26939175854093) (lf 117660227125306) (lf 26939175854093) (lf 26939175854093)) (lf 8929061900174174208146) (lf 16443449557) (lf 16980484285)) (node (node (lf 84628054252200188107210772) (lf 126458870415456) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288703129) (lf 53332555817045) (lf 3375425)) (node (lf 6509830173) (lf 106115490054304) (lf 13208337187768711561254) (lf 3539321))) (node (node (node (lf 110511187370119) (lf 14630469667) (lf 110511187370119) (lf 110511187370119)) (lf 837764100167843978) (lf 13893189830) (lf 66528306159701)) (node (node (lf 5570453523) (lf 12885729344) (lf 5570453523) (lf 5570453523)) (lf 12685090997) (lf 118761685827734) (lf 3244303)) (node (node (lf 7969714099905612644488) (lf 16912449637) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1414163272302936090) (lf 123709890978005) (lf 3211601)) (node (lf 123708011454621) (lf 1630279) (lf 136904835915977) (lf 105562780467216))) (node (node (node (lf 11476770955) (lf 12886327360) (lf 11476770955) (lf 11476770955)) (lf 15906218125) (lf 63228026200147) (lf 9150688575524852891828)) (node (node (lf 86321931657363) (lf 16643981379) (lf 86321931657363) (lf 86321931657363)) (lf 101717107957911) (lf 103972048106303450790821912) (lf 3522847)) (node (node (lf 102814874558611) (lf 138555109113976) (lf 102814874558611) (lf 102814874558611)) (lf 33539064438813) (lf 9298167940976811278492) (lf 3244381)) (node (lf 1859747) (lf 5436416071) (lf 1941613) (lf 11678187544))) (node (node (node (lf 1171471) (lf 12214362166) (lf 1171471) (lf 1171471)) (lf 63225878454323) (lf 1089988771796639890) (lf 136904768684216)) (node (node (lf 3691175943) (lf 126458199326806) (lf 3691175943) (lf 3691175943)) (lf 35737953542169) (lf 136903761928345) (lf 3162419)) (node (lf 121508719730837) (lf 106115557073053) (lf 126459139874978) (lf 3162479)) (node (lf 100616656707719) (lf 58829979639883) (lf 876623) (lf 138548666662936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25863dc827710bd 0x258e2fc85fb11d5 0x259643785f910e5 0x1b5a3b9c7b10ee5) (w 0x25a638f89678f62 0x13743fa496b831e 0x25be3d8871e92db 0x255c49184dd0ff1)) (q (w 0x25ce0ac818e92e3 0x1c9a4bac0930885 0x25b448f47278d72 0x1adc392496d9292) (w 0x1e624bbc6dd072e 0x25ee39189798f36 0x564451497d8cd6 0x260627783bc92ff))) (q (q (w 0x1e644c1c79b0ecd 0x2616336856d0f33 0x261e48881591151 0x1e524c4c9670ec5) (w 0x1ec4388498b8f62 0x1ccc3b086e88e23 0x263e1d8898d83c6 0xba24c5c98b0e09)) (q (w 0x88c2e6499185de 0x265601384449327 0x1b7a4cbc6b70f39 0x40c4b946df8d72) (w 0x206a4cdc1ab1333 0x3c4174499d86ae 0x17dc2fe8944933f 0x268e0ac81909343)))) (q (q (q (w 0x69c3e449a58356 0xf3c48849a78356 0x1e8437f49a991ee 0x78c14386e10dff) (w 0x26ae17c82d4850f 0x26b61f685a50b95 0xe424d7c409087d 0xb0c33149b186b2)) (q (w 0x69407a81929367 0x26de388871e936b 0xd641c989b98676 0x150c46649bb8356) (w 0x185a4dec8bb117a 0x1e4c39749bf8b72 0x16a23afc3b10ebe 0x230c2dc89c1840a))) (q (q (w 0x232c463885f10fa 0xe544b481929387 0x271e18f81f4938b 0x27263d387a90ec9) (w 0x1e924e5c83d0021 0x1dac3b449cd8d76 0x1c224e8c725139f 0x273436b46b58d6a)) (q (w 0x1c264c4856a8daf 0x274e3d387a90e41 0x1ec43aa49d5872a 0x1c5a4ecc76313af) (w 0x1ea438949db8d6e 0x1d6a4eec6d90e27 0x210400849db93b6 0x277e4eb87a49083))))) (q (q (q (q (w 0x424f0c8590021 0x210c00848319062 0x20b641680109087 0x15d24f1c3cf087d) (w 0x13d41de89e58aa2 0xef24f3c57709f6 0x271a4f4c5510a9a 0x13944c049c7864a)) (q (w 0x27ae10282649303 0x5ae0b6800b02d5 0xb620b6c7b10e09 0x265c33647059316) (w 0x27b64bd866c932f 0xb644f7c16d0e3d 0x27ce35b870a93e3 0x1d324fac6dd05b2))) (q (q (w 0x27e636d89f78f36 0x1ec43a449fb895e 0x1b6a4ffc79513fb 0x27cc16d4a018d6a) (w 0x20a40084a038dba 0x265e4cb874e9053 0x241a502c3810741 0x281e45c888305f2)) (q (w 0x2252504c20505d9 0x282e44388830996 0x1e9a506c9fd0ec5 0x1adc36e47a78f52) (w 0x1b76278867c8d6f 0x249a3a4c96f0e91 0x25be44388bd05f2 0x78c38787a30dc5)))) (q (q (q (w 0xa2435687008e1f 0x20f40fa46ad8dce 0x1cac1d8483d91fa 0x250442c81f4941f) (w 0x78c35986ea90b3 0xec4157898c8d67 0x1bae04a826c855f 0xe524a0c64f0cf9)) (q (w 0x11dc25e498d93a2 0x7640ee82ec9423 0x285638987069427 0x1d2c50bc7a90ead) (w 0x193e32786789433 0x286e48185b911fd 0x16b250ec5eb0c31 0xe8a50fc1fd0b7a))) (q (q (w 0x19c04c4a21838a 0xef2511c445087e 0x28962ba843f0846 0x2194513c9fb0325) (w 0x15040b5806e9453 0x17fc4384a2b8846 0x16b2517c863145b 0x8141364a31840a)) (q (w 0x110c1ed806d1467 0x208251ac095088a 0x232251bc35906ae 0x1a2c34488bb08c2) (w 0x200c1b588789473 0x20641b589529477 0x186412c8264947b 0x29064bb8192947f)))))) (q (q (q (q (q (w 0x42521c8250021 0x180447f4a139426 0x20e40084a4591c6 0x3be15d80ee9073) (w 0xaee409814d1215 0x254523c23904d1 0x292e23884bc9493 0x17e44a64a4d89ca)) (q (w 0x7ec1354a4f8bfa 0x22a40a5881694a3 0x16342c8867a94a7 0x41414982e894ab) (w 0x29661f8861a94af 0x296e43985f710e1 0x297643284cb10ed 0x204c494852f1215))) (q (q (w 0x29862dd83f694bf 0x298e0f581ef0661 0x1c543c4c79b0f11 0x1ec63d8878494cb) (w 0xe4a533c2270c35 0x1c1a534c69713a6 0x1e12535c7870f52 0x89c1fb4785939a)) (q (w 0x29b615f838a939b 0x1e5a537c58f0be9 0x19ac3498a718f4e 0x29d64db833c94e7) (w 0x1e843524a778726 0x78c00186e114f3 0x29f631f866c94f7 0x1e1a53fc4dd0cd9)))) (q (q (q (w 0x1ec43ca47878f52 0x2a0e1f980469503 0x2a164a882f91189 0x1a9635386a50005) (w 0x19ba353c63d0c51 0x9b2543c2d91316 0x1ff2544c1d903b6 0xcfa545c2f705f2)) (q (w 0xe2c1ce4a8d936e 0x217a547c1eb03da 0x1c62548c85b05f2 0x18f434b46b98d72) (w 0x2a4e1b188108e33 0x1e9253fc2fd14fd 0x1e643374a958e22 0x2a66116826c952f))) (q (q (w 0x197a54dca1505a9 0x9541344a9d893e 0x445448824953f 0x2a86140833c9513) (w 0x1852551c3130739 0x1e843a14aa58bbe 0x23d2553c72b0e87 0x16c43374aa98c7a)) (q (w 0x2ab61f980ac9557 0x8ae1f783ed0455 0xba2557c5e10d31 0xbf44654ab184f6) (w 0xf1c27083bc9567 0x12fa55ac4c1097a 0x111a55bc4e7078e 0x15041de4ab9879e))))) (q (q (q (q (w 0x2af61b188089577 0xef2382c7050cd5 0xf1c21f4abf893a 0x138427383bc9583) (w 0x2b1627c83bc9587 0xcca563c5df0c31 0xb0c3304ac983d6 0x2aea565c6790cfe)) (q (w 0x134c3364acd8a7e 0x1f763ee8010959f 0xe8c568c2bf0741 0x1aec3d2869895a7) (w 0xc53c872a8d77 0xdc019872b8762 0x47c09080db01b2 0xdfc0c14033835a))) (q (q (w 0x79400840d980ea 0x6b654a833a81b7 0xecc1dc85030aed 0x8ae11583da83cb) (w 0xf5a2bfc58b0afd 0x26342b44a7987d6 0x15741dc855e931b 0x157e22a856c8abb)) (q (w 0x2b5626083eb0979 0x2b5e01783cf0235 0x12b2356c6ad03c5 0x94c4c74ad993f2) (w 0xc0418284930842 0x5dc0bc86970d32 0x1c7c36787a50726 0x1b3e4c485688843)))) (q (q (q (w 0x3dc0c74adb831e 0x2b7e14682e895bb 0x642570c7a90db1 0x69c19e8ae393ba) (w 0x71c2ba4ae586b2 0xd4184812095cf 0xfec200872a95d3 0xdac0a684208803)) (q (w 0x277419f4421833a 0x12f2575c14b15ba 0x28040c94aed89d2 0xdac1c94aef85ae) (w 0x27b64f6839295e3 0x1d522fac4290be9 0x186a35dc50b0d76 0x28342b647558b72))) (q (q (w 0x6dc1cf4af3895e 0x1d5e570875695eb 0x2b860ac850f12e6 0x2bde27d84f50779) (w 0x19bc57cc5b10c35 0x2b1257ec30715f7 0x5342874ac589e6 0x8dc0fa4aff87fe)) (q (w 0x2c0610381fd0022 0x644581c9890ad9 0x63a582c085089a 0x13344fd4b078296) (w 0x1f62584cadd01ee 0x122585c7b30336 0x2c3605680a90046 0x143a587c3cf0981))))))) (q (q (q (q (q (q (w 0xa45114b118a46 0x18c2214b13888a 0x27642b44b1580d6 0x1dac3c549d98a1a) (w 0x1cf258bc75b0c4a 0xc20286b10e3a 0x27ce4f9874e9633 0x63c58dca0105ad)) (q (w 0x1d344c18568963b 0x12b44fc81928e9b 0x2c0e581818e9307 0x40c58fc9fb031d) (w 0x112e225856c9643 0xec2591c37315e9 0xe0c57a47358e6a 0x274e4e98698964b))) (q (q (w 0x279a593c07f0325 0x1dac3a74b29838a 0x2cae0e185768e9f 0x1c324e3c9c70745) (w 0xbc25e470d8e52 0xac21f4b2d8972 0xc7433e4b2f8886 0x2cce1b1833c9663)) (q (w 0x217a59ac2270745 0x7141cf4b378356 0x1dac3d686989673 0x1c3416d47698ed2) (w 0x2cb41ec84b89677 0x10fc59783da967b 0x15ac4c48190967f 0x2d0e27485709683)))) (q (q (q (w 0x200a5a2c4c30ae1 0xd440a48173030e 0x40c0c74173832e 0x2d262148570968f) (w 0x65c0d583a110bd 0x1ccc3b0878e9697 0x1f7a5a6c3b10c96 0x6ac0d2885f138e)) (q (w 0x20964368825032e 0xba24e3c9f70959 0x87c33f4b4f819a 0x16a25a8c5c10b52) (w 0x1cbc1d84b538402 0x2d561e985ae8e5f 0x264e2d389930b5d 0x15da5abc5b90cf1))) (q (q (w 0x88c2e44b59832e 0x143a5adc67f0b93 0x4342824b5d82b2 0xec25afc4b90982) (w 0x1e6433447338e66 0x2d8e2748b3c96c3 0x1d6a553caa70761 0x40c16b475b8ed6)) (q (w 0x2c440b9869696cb 0x1d9c3ac87ab0ad2 0x25ec1c941738a46 0xe725b4c66f16cf) (w 0x12742bb4b6b86a2 0xf3c25c4b6d8aea 0x2dc654a869696df 0x19f25b9c0850321))))) (q (q (q (q (w 0x3140774b75862e 0x15fe0ef857e81df 0x82a14fc1dd053d 0x164432d420b83b2) (w 0x197e2c8865e8cb7 0x1602330c5910cc1 0x77414e458183be 0x8ee0ed823a853b)) (q (w 0x8f211fc1db047d 0x764106423d83b6 0xa860ee82a0841b 0x19724d6c58d1359) (w 0x77414d465d8b22 0xa660ee82988537 0x198a4d9c5911365 0x16342e646638b22))) (q (q (w 0x17ce2c785f28b9b 0x2a722e5c58d0b95 0x74c1194a9d8b22 0x16de2c285b68467) (w 0x1012325c5890c95 0x16243264405874e 0x19262c486488c9b 0xa12144c1d50511)) (q (w 0x161c2f4428583aa 0x11ae1d4846a8bd3 0x11a2233c3a908cd 0x7440fc44698752) (w 0xf161d283c483f3 0x29322bec1d70af9 0xf245304a4d820e 0xa1e0ea828694c3)))) (q (q (q (w 0x2c62580c1db1601 0x154c5154b19874e 0x10061d384009457 0xa512c3b31449) (w 0x1ac400146af8d5e 0x1aa635480028d63 0x78a001c6ab0005 0x1b8c0f146ab8dc2)) (q (w 0x1b8e37281e28dc3 0x78a372c6e703c5 0x1cb41d841e38dd2 0xec639883b08dcf) (w 0x180a374c7830c05 0x1ea436846038efe 0x1b1e3cd86c68da3 0x1b4a364c76b0d91))) (q (q (w 0x1ca436546d38ed6 0x1b5639486d48d97 0x1cda394c7a10edd 0x1e84376472d8f42) (w 0x180e3d086028ddb 0x1b9a370c7a30dc1 0x1e4c35446e78f46 0x1b8e3c986e28d53)) (q (w 0x1bba397c7930e5d 0x1e0400146ef8f02 0x1b963c086e48007 0x1d4a1d8c7810761) (w 0x1d8435747318ec2 0x1cce3b087328d5f 0x1be2379c71d0de5 0x1c7435846f98e3a)))))) (q (q (q (q (q (w 0x7660ec80108d63 0x420f4c1e90021 0x76c00841df83be 0x7760ee801083b7) (w 0x420f3c1e70021 0x211c008471d906a 0x1d4e42980108e6f 0x423b0c84f0021)) (q (w 0x215c008476b9002 0x1dfe42580108edf 0x7d2008c7b70021 0x340fa40098012) (w 0x3e00781f4801b 0x7d62c183ab0af9 0x26b22bec58b0b01 0x10ac51545818446))) (q (q (w 0x1e0e0028a348f03 0x2c123c9c19915d5 0x694584479b8352 0xeee1dd8a248f43) (w 0xcf23d1c3bf087d 0x172c30d47a98e26 0x18643dbca6f03d6 0x20d60a78b329003)) (q (w 0x21c4423c5fd10dd 0x3400481dc9097 0x1f7c0ac8adc909f 0xe4a429c1970372) (w 0x10a430c485786ae 0x1c0e3578702935b 0x289633689ff0959 0x1b62515c407167d)))) (q (q (q (w 0x5345a347a98f52 0x2bae0338410946b 0x1aca582c445087e 0x277c2874b0986d2) (w 0xd8c297814f0d32 0x14bc07b8ae09667 0x6fc0e288030fbe 0x19445ab4b77832e)) (q (w 0x2dee1bf83a096f3 0x1c443d285d10d31 0x168431c827b067a 0xfe452d843f0c36) (w 0x125c251851d10e2 0x200c0a7887906c6 0x18644394b7d8a9e 0x2dfe59985df0bc2))) (q (q (w 0x21c42a7880316fa 0x1b5c34c4b7d90f2 0xd8c297814f15ba 0x6fc0e288030fbe) (w 0x2df42b84b81832e 0xd64183839296fb 0x2ddc2e88b809707 0xd641838b6896ef)) (q (w 0x65c2d88b7710be 0x21dc52d85750c36 0x13d456288650fbe 0x2df426184e1093a) (w 0xef44258871145e 0x2174340887910da 0x2da634388670d12 0x11f25bbc4d315f9))))) (q (q (q (q (w 0x6f42ba4b7d819a 0x1b5c0c84b818aa6 0x278c43146d78d32 0xcfa5c2c3f907fe) (w 0x21740ac835915c6 0x110c03f85dd0d12 0x2b8e1fc83ff10c6 0x25ee1cb897b0cdd)) (q (w 0x3400780091485 0x2e260a48510970f 0x1f7c401814d15b9 0x2e2e0cb81c5037e) (w 0x1d7435c85d3067d 0xcfa5c6cb330a1e 0x17442ee8699152a 0xd8c0a7851d171f))) (q (q (w 0x14745c685531006 0x154c4018363029e 0x1a0443c887116d2 0x217a5c6c68910ba) (w 0x2e1428181c515c6 0x2da41dc884b10e2 0x65c2b8868110f2 0x296a571cb8d0aea)) (q (w 0x6e44018b33158e 0x200a5c8c8790a06 0x6425bfc1bf16fe 0x1d143dc80030106) (w 0x2fc40184691702 0x144411885270a5e 0x218419f833d0a1e 0x275c0ac81971046)))) (q (q (q (w 0xe4c38f89670e22 0x2dfc42f8359060e 0x2e4425484eb0fbe 0x15c42ba819715c6) (w 0x21c430f8877171a 0x1a0443c8b690772 0x296a571c68910ba 0x2b8e4258ae30eaa)) (q (w 0x271e36d84d3138d 0x219a5b4c2ef16d5 0x290a571cae30d0e 0x110a5b5c10f0222) (w 0x277c2864b7f880e 0x11840a6850c971b 0x289607c8a249723 0x21b41908327170d))) (q (q (w 0x2e563ab850c9727 0x7143ef814d15ba 0x2b1c34c4b97832e 0x53c5c686969733) (w 0x275c5c84b8d86c6 0x21c42f086930f4a 0x2e4643988770c7a 0x21945b785fb10c5)) (q (w 0x21d428e89651722 0x125c24e887315c6 0x14fc433854f1006 0x21b41de854d10f2) (w 0x18942ea86929723 0x1ec42eac7a70a16 0x18f43ca879713ae 0x5344eb850c9737)))))))) (q (q (q (q (q (q (q (w 0x1f7c0e2885f0842 0x2e6c33484d3099e 0x21c42bb861b0b62 0x2184435886508c2) (w 0x200c24e851d1046 0x18f429f88670a9e 0x21e4571887510ee 0x2e4443683bd0a9a)) (q (w 0x10845b78a2e8843 0xef424b849d1096 0xf6c222442190da 0x104403380050a9b) (w 0x212a517cb3f1047 0x128c2108a5b16ae 0x108643683bd093a 0xe5a5c8c6210d2d))) (q (q (w 0xc1c07b84ad0e92 0x258442f87df09a6 0x65c0de81bf0372 0x25861408b1c8e93) (w 0x14bc1b589d50d2d 0x3dc4e349d58c7a 0x1f7c2308b8b138f 0xa40ec4b8b838a)) (q (w 0x267e13d899e9737 0x12b2512c2fd1449 0x1e544fe8b9d81ee 0x3dc0d08982973f) (w 0x2e7c3364ba189a6 0x1ccc3bd4b9f8c7a 0x2e961288ba38bd2 0x2e9e37087750b6d)))) (q (q (q (w 0x2b725d4c0671485 0x25e457e4bab8342 0x2b6456e4bad8db6 0x10842b84ad981ee) (w 0x2e362978b8c975f 0x17962f385e5131d 0x2e7a210c4210ae9 0x2b622f3c30708c2)) (q (w 0x21cc3a48803029a 0x14423a4c461032e 0x1c444eb833f0bba 0xd5c0a783930e3e) (w 0x1d245d688531006 0x21e4342887110ba 0x2e2c42f83070bce 0x1a522f3c19708c2))) (q (q (w 0x174c36c87498f4e 0x3dc0a58793031e 0x65c0df880306c6 0xc1c1ac89ec90a7) (w 0x21e431e885310be 0x1a2c341887110ba 0x10840cb85e710ce 0x138427a88650fbe)) (q (w 0x21b41de8baf0986 0x1086571887510ee 0x2dca27ac3710741 0x18ec33e45e782b2) (w 0x2eba429c69705de 0x108443683bd09e6 0x13ce18b867e8843 0x2b660a6852f0a19))))) (q (q (q (q (w 0x2e1a58bcb170a15 0x2a9c2344b8790da 0x16c40fb85a8954f 0x87610e85b69717) (w 0x155e2ab85590779 0x12fc25c80cd0901 0x1de63bc85e88ab3 0x2e7e1e585bb0b4d)) (q (w 0x19a434985b11549 0x2ec61c1885e975f 0x192a5d9c3ed0c29 0x192e334866f0562) (w 0x2ed657a80f70fbd 0x21d2207c425081d 0x8743364bb78d0e 0x6ec1d0421d8cd2))) (q (q (w 0x1b9c3ba821c9773 0x1dd61bd800c843b 0x1a5c5ddc9c90ad1 0xe4c4e88568977b) (w 0x2f0637881f8977f 0x2f0e2d783ed0b51 0x12fa331c2c70cc5 0xae414e4bc587aa)) (q (w 0x2f26384818e978f 0x2f2e08581071485 0xe421e1c3c30955 0x19142f2830504ea) (w 0x179634c86970c8e 0x19161da83cb0ab1 0x21725e6c5bb0c35 0x25e45d74bcf8d16)))) (q (q (q (w 0x285c56c4baf8f4e 0xef25e9c6d917a3 0x8ca5eac5490a8e 0x15aa5ebc6e30dea) (w 0xc410547698ed2 0xa7a5ecc5a90b4e 0x2f6e17682eb056e 0xef25eec5c30779)) (q (w 0x169a271c4ed09c6 0x13dc1de4bdf8b7e 0xca41d144f789fe 0x2d5c2518aca97c3) (w 0x170c5654be38b72 0xca433f4be5876a 0x2fa61ac839297cf 0x16941754beb90be))) (q (q (w 0x2fbe1ac839497db 0x2bce0d280f715e5 0x19f25f8c29305d9 0xb1c3304bf38622) (w 0xed41dc842097eb 0x2fe6081885a97ef 0xe161c28387170d 0x26325f6cbed0981)) (q (w 0x11841e14bfb86b2 0x2fce3298bf28787 0xba25eccb5117b1 0x3d40c74bfd8966) (w 0x30061b8839c97ff 0x142c3d1c3f90f45 0x300e4fe89d70956 0x17f452d85b910dd)))))) (q (q (q (q (q (w 0xf3c2d34c0590e2 0x301430d8a5a980f 0x10fc1f58b3e9813 0x303603f81909817) (w 0x2c6439d83af0789 0x7c02c80b70d62 0x12b4255850b0a1a 0x2de03f89a280b3)) (q (w 0x8444c743af8886 0x263e0ac850c8e77 0x1b8613c86e10df5 0x1bee1e88995097d) (w 0x246048808d1485 0x186a607c0f112e5 0xc745ec4c11980a 0x2ea42224bd98cfe))) (q (q (w 0x2ea61e789e30df6 0xf3c5d480cd097d 0x181c3494ba996de 0x162303c63d0cd2) (w 0x2ebc3b3405988c2 0xf1c2ac4baf8eca 0x1942214559876a 0x1e9c4bc86069827)) (q (w 0x181e2b387650ece 0x183e337860f072d 0x19ba558cab10c4d 0x142c3ac89791322) (w 0x2dac5af845901a6 0x1044521820b0772 0x130c1f880670052 0x2ea44f18445170a)))) (q (q (q (w 0x16c44388c0910ee 0x301c1e785af0446 0x219c51688630afa 0x2dae0878b0e9323) (w 0xef4521820b08da 0xfc4203840d0052 0x21b45d489e3088a 0x26445c2c223079e)) (q (w 0x15f41e78c070b5e 0x200a4c8ca2d10c6 0x21741d0814f0706 0x189431e88790d0a) (w 0x1e1c285850d0bb2 0x12ac42f874b142e 0x118421f83bf0356 0x104c3734c15832e))) (q (q (w 0x1ce433484110c7e 0x11141e285b100ce 0xefc1ef801f0b4e 0x1d644fb84ab095a) (w 0x1e542c983f90a16 0x159c60a84611806 0x21ac60187630ad2 0x28b4431887110c2)) (q (w 0x19a22b3c86708c2 0x1eac4bc863f95f2 0xe841a886970e73 0x15a40cb81ab10be) (w 0x1a0c43c863d175e 0x15f4432856714b6 0x38c06a456790ea 0x264452e8566982b))))) (q (q (q (q (w 0x159e604887710d2 0x212a3ccc7990ad1 0x9d435945678ace 0x29c4334427184e2) (w 0x181c304860d0d26 0x40c0c942758c7a 0x264615282868c0f 0x82a60bc3f90885)) (q (w 0x1e3c3244c198052 0x108c55f4c1b8e66 0xad42468c1a957f 0x11e408784bc891b) (w 0x1a6424686929837 0x278c2128614891b 0x102620483ae983b 0xef460fc5c30c35))) (q (q (w 0x302660488769843 0x18cc52180290b5d 0x26bc5e58b0f08f2 0x141442383cf088a) (w 0x28b443183b30772 0x159c4388c090cca 0x278c57584448c67 0x18cc42589af879e)) (q (w 0x28b443185670d0e 0xecc1dc85008c67 0x12bc1758bf895d7 0x25e433782ef181e) (w 0x1d8c3b386df13fa 0x6125e5c5690eda 0x290c5c38b1500ea 0x2fe403ac297051e)))) (q (q (q (w 0x27f441a84af1006 0x2b5a5fcc27b0e22 0x1ae441a880300ea 0x3c406584af0ea2) (w 0x1d613d83d3077e 0x1d417583a31521 0x2fe43ca866f05de 0x160431c8bcb032e)) (q (w 0x2c141df83d30b42 0x218c30d85b10b7a 0x217443c8665145a 0x1d634388670d12) (w 0x2a46177831517d5 0x1d256bc99910b5 0x127c24e84950942 0x21a44258bcd0a02))) (q (q (w 0x21942618a5b0ace 0x3024332863315d6 0x18ce552869880eb 0xd6434c85d30675) (w 0x2f2e1e38b04954b 0x28b44318ba91095 0x1ede21287b697d7 0x28b443180b70889)) (q (w 0x217414b8ad697f3 0x2b5e34388670d12 0x2b5c31c85a10c35 0x10245fc83d31486) (w 0x1a2442e8a2d10c6 0x2ed2204c68710ce 0x200c42f829906f6 0x3c441a8aa505d6))))))) (q (q (q (q (q (q (w 0x12bc177827b15ae 0x16041df866f0c72 0x186c58285b10b42 0x1e9c4bc863b0812) (w 0x2ebc36f86b913fa 0x1db43b187650ece 0x199451688630ad2 0x1a2442e887910e2)) (q (w 0xa62204c68710ce 0x109430c42998572 0x186256bc43f154b 0x2ed64128baf8bde) (w 0x1e9c0b985d10d25 0x1294334879712f2 0xe820b9c63b0946 0x2e1c252c61904ba))) (q (q (w 0x2cdc5fcc3a3056e 0x16f42d081730c72 0xef430d8b050b62 0x21b42048197176a) (w 0x29744328a2d10c6 0x219c43c88710cca 0x2b5c58241738d0e 0x1d2c50b898e8813)) (q (w 0x116420483bf0956 0x1a1c42e886702e6 0x219451688630d12 0x18620b9c66514ba) (w 0x5cc59f85a18f6e 0x5ce3328a2d10c6 0x185a3dbc3f9088d 0xfb430d4b378b7a)))) (q (q (q (w 0x2ed61d98687160a 0x21a403a8beb02e6 0x28b44318a5b0ace 0x1d62b386811812) (w 0x1d8c4fe89d700b1 0x1c0414240598ad2 0xa1613d862a82e7 0x2c9a2b3c7330f1d)) (q (w 0x16e46034beb8dbe 0x303e21e851a9813 0x2e142d74c238982 0x17f443783cf180e) (w 0x148c433857d10e2 0x218c434807510f2 0x11125c2c865145a 0x12bc03f8c25877e))) (q (q (w 0x309e36f89fd0326 0x218c31f879f0f2a 0x1dc1c4463f945a 0x6140c38bf9051a) (w 0x2440da80df01aa 0x10fc58985170a32 0x2c4e34585af088a 0x2c4c2c08a9105d5)) (q (w 0x16f4334879f0e4e 0x147451688630b62 0x1a2c42e85391006 0x1d443c852310ce) (w 0x1f7c30d887710d2 0x3c408180f710b6 0x18f42fe886f0c7e 0x296c4388c1110ee))))) (q (q (q (q (w 0x21d45c288790afa 0x30145ec886e8c7f 0x297426687df0bfa 0x2e14254863f0986) (w 0x18fe43488710afa 0x15b433483e50439 0x2d5210ec7630f2a 0x1a1c31f42098412)) (q (w 0x21a443c852310ce 0x1254240463f80ea 0x290c0138b0f1523 0x278c5d4844500ce) (w 0x3345b74a43879e 0x2d7a589c3cf097e 0xee40c5820b018e 0x26bc52184270052))) (q (q (w 0x16bc11189e3088a 0xe141e7857d0b4e 0x169c6048b9f0446 0x147452d857d0b5e) (w 0x219c29288030c7e 0x218c1e7886900ea 0x2c3a5afc865145a 0x290c5c2c0d10192)) (q (w 0x28b4431886516be 0xfc44c94a439096 0x2d842b64b5f8b4e 0x2ea63a7878a96c3) (w 0xb244eb8b890315 0x1a8c31d865f043a 0x17ac1fc8427070a 0x2c1421f85bd0772)))) (q (q (q (w 0x219c430886b0b4e 0x21dc30285930afa 0x14441fc83ae843b 0x1d2c36f8a1702b2) (w 0x8741df84ab0ea2 0x200c28e868510ba 0x147c52d87550a4a 0x219c23080750a42)) (q (w 0x21a431f8a4310ea 0x21c44238a2d10c6 0x1704195867e843b 0x2f642dc8a5a870b) (w 0x13343ef884b0afa 0x12a410e84c314ba 0x18fc34188691486 0xebe1e48bde843b))) (q (q (w 0x87631f86810439 0x19aa213c42513c5 0x209215ac393056a 0x6ac42f83a106fe) (w 0x87429c8803032e 0x18fe43c886900ea 0x2d2a412c4610959 0x149440181ab1762)) (q (w 0x87431f807510ce 0x1184255407590d2 0x18fc3418074843b 0x1184344887480eb) (w 0x1b6450b850b0c7f 0x3dc570819310ba 0xfac582486b90ca 0x15d421085451487)))))) (q (q (q (q (q (w 0x28b443185771702 0x27b252ec075037a 0x18644b249ed8c7a 0x10942818b4b879e) (w 0x110c22283eb0842 0x28b4431807517ee 0x296c60286149713 0xfac21084251712)) (q (w 0x218c03a8443088a 0x11844c14b89945a 0x109c4374bb181ee 0x21c452d85fd0c32) (w 0x1d45d888651586 0x130c4368a2d10c6 0x21be1d98a42884f 0x1fc213887515c6))) (q (q (w 0x218c03a88671712 0x28a2213c7df145a 0x219421f80f7077e 0x21b456284e9080e) (w 0xd645e74a298986 0x28a443b830713da 0x217c0cb85710986 0x15d40dc87df037e)) (q (w 0x109c5c4807f176e 0x15c42ba81970372 0x21e4516886300ea 0x219c28e886a9713) (w 0x15145618af70fbe 0x10fc1fc844500fe 0x154c210857707d6 0x28b443180751712)))) (q (q (q (w 0x2bdc3ef81a110da 0x29743dc886d0aee 0x1ee603a8b890aa6 0x2ede2858a190961) (w 0x3dc570885d0c7e 0xfe41df83c710ca 0x28b44318443088a 0x18fe3ef80750842)) (q (w 0x1c01384810975 0x12c2240c3c71446 0x285c4fb850b0f46 0x11840c986d90db6) (w 0x187c240886501ee 0x28b4431807517ee 0x288a240c07f10ce 0x217225dc3c70df6))) (q (q (w 0x10fc1fc8ae10d12 0x3dc43a8a2d10c6 0x2ed44b247a38fbe 0x12ec43287a30792) (w 0x1f7c31f848110ea 0x1ee40cb856f0372 0x154c2a2842110ce 0x218c03a8b890a3a)) (q (w 0x264a240ca5d145a 0x218a25dc3b30afa 0x1d2a2b7ca2d1696 0x2194230821d17a2) (w 0xeec21483bf0ade 0x15dc2ba84c30ac2 0x28b4431807517ee 0x1204401887910ce))))) (q (q (q (q (w 0x25941e784ba8adf 0x12ee4368a2d10c6 0x12ec56b83cf1095 0x218c03a84e91586) (w 0x12ee30f886d145a 0x18f443b84fd084d 0x217c3d28a3b0d2e 0x21942308b971806)) (q (w 0x218c03a84c30976 0x21e4433852f145a 0x15bc0cb84811006 0x12ee4ed833e884f) (w 0x15845a4861914b5 0x1d45fb84270ae2 0x278c42544278902 0x218c03a8ac3080e))) (q (q (w 0x10822b7c86d145a 0x28a43ef463f94b2 0x15042ba819709fa 0x1e8e203844300fe) (w 0x2c58a847f0a35 0x1e8c28181c30132 0x101c2ba8b2f0886 0x296c31f83b30a82)) (q (w 0x218c03a8bf70ade 0x15be213861f145a 0x296c4388bcd108d 0x15bc2b885410842) (w 0x21aa213c075084e 0x111421f807f07f2 0x13ec1f581970fbe 0x14bc2b8857509ce)))) (q (q (q (w 0x218c5fb88670ac2 0x12044018879145a 0x109c43a8ae30766 0x109c43a868700ea) (w 0x109c50e8420884f 0x218c52d886f00ea 0xf244234421945a 0x27a42a88871160a)) (q (w 0x28b443184210ae2 0x1a0c03a842710da 0x195433e4075884e 0x109e07a8ae08843) (w 0x1852240c0f515dd 0x2b2a2b7c3bd0852 0xc9c33f463f8d0e 0xe7c2518bf48f47))) (q (q (w 0x127c33047b98cfa 0x19ea401c67b0fbf 0x14e45de4847858e 0x14e40d88bbc9097) (w 0x21760a7850c8363 0x762431c34505cd 0x12fa433c02d019a 0x17fc440486b87a2)) (q (w 0x2fea438c88f10db 0x123c15748778a46 0x5dc10b824d083e 0xc1c44a42af82f2) (w 0x21e61b58896891f 0x9a24b2c3630d31 0xf442224a23845a 0x13741838bbe9453))))))))) (q (q (q (q (q (q (q (q (w 0x5440aa86b0945b 0xc041b283929477 0xe4c158869694bb 0x2a345f742b186ca) (w 0x153c1de4a8d86b2 0x2b5e2b88acb8aa6 0x2b8e1a982ff0725 0x222c007800d1051)) (q (w 0x21e643c88049697 0x22425c4c63d0c49 0x2e5e44785f714b2 0x22425dac5fd111d) (w 0x2ef644785f70c36 0x62c40283630361 0x21ec31e825f04ba 0x1a2c28c889714de))) (q (q (w 0x2c1424e84a10d06 0x222c30c8425077a 0x1eec21f8b970986 0x220442d84450126) (w 0x2ef42dc88950bfe 0x17f444685f71122 0x6c64438893111e 0x29bc06a81ef0535)) (q (w 0x1a0c34585190232 0x2bdc56184a1092a 0x186421283bd160a 0x22445cb888b0362) (w 0x216c04b88290bee 0x2204222843f00ce 0x2c120d8c88f0bfe 0xef228cc3b90d0e)))) (q (q (q (w 0x10fc0d88519154a 0x17dc4488b971116 0x6c644785ff1102 0x2d2a220c4250881) (w 0x23c13545198012 0x1e6e0ac879a9697 0xd025dec63d0cd1 0x2542234bbf8bba)) (q (w 0x2f4604a8442979f 0x2f6644885f7111d 0x22325efc49508f9 0x1b41344bf5976a) (w 0x2fe604a8bd117ef 0x2e0c43e4bfb90b6 0x1f825c1c8950fc2 0x52c07b88050372))) (q (q (w 0x300e0cb81910326 0xcfc602c5d30d29 0x201444a83630c7a 0x1f840a4816109fa) (w 0x12bc22c80f70a36 0x1c4c3d389f70956 0x15d460186d90db6 0xf3c44183bf0986)) (q (w 0x17f444683d31052 0x1a1c4498bfb0362 0x1a2c43d8683112e 0x300e447844300fe) (w 0x9aa55dc49d1575 0x10f4608c61b0b4a 0x2e5c4458abb1806 0x17dc448885b0362))))) (q (q (q (q (w 0x2aee44785fd111a 0x17dc4488c1110b5 0x10f444785fd111a 0x1d542804c038362) (w 0x17dc4488b971823 0x17f44468abb079e 0x1c62614c1b1111e 0x13dc3b288950f4e)) (q (w 0x14e41b187e10ad2 0x58440287a1033e 0xee424a851b0292 0x224c44b887b1852) (w 0x300c34386830d16 0x220c1df84c31116 0x22341e98829079e 0x2fec0d8888f0bfa))) (q (q (w 0x3042414cabb110e 0x2e5c55d8829093a 0x22341e785f71122 0x20a60d8888f0bfa) (w 0x222c24e89ad0779 0x223c2fb8891172e 0xdac29786d69577 0x17ac221889700fe)) (q (w 0x53430c85df084a 0x7140dc887d100a 0x2bac2818575032e 0x17dc4488b970772) (w 0x223c2fe888d079e 0x2aec41488850362 0x20a63ca8b768daf 0x8fa55dc23f04c9)))) (q (q (q (w 0x9645378b778d0a 0x186c30c85a504ca 0x17dc44885fd111a 0x6c45fd888f10b6) (w 0x3dc51341b18dae 0x22343aa81b08daf 0x223c2fb85fd1122 0x7f42d441b190e2)) (q (w 0x289e24a8b7c90b7 0x28662888a190955 0x14622b3c5670c95 0xc941d145199116) (w 0x2df618f839e8c97 0x57c0c34b9786f6 0x300e049826a97f7 0x30a61bf837b0a31))) (q (q (w 0x6325fdc0e517f5 0x832061c1890186 0x7f41324c2b8446 0x61c12d807c985b) (w 0xc9428c4c2f830a 0x5340c84c31863e 0x30d61e483bc9867 0x30de25c8867097d)) (q (w 0x2a1a61cc57d0b5d 0x169c2d785b103ee 0x32c01381dc9877 0x27c64f88396987b) (w 0x77261fca91097d 0x8141754c418196 0x76c0ec826c9887 0x27c617b89f0988b)))))) (q (q (q (q (q (w 0x169c2d782230415 0x311e2da8a7a8417 0x6be1ab81af0729 0x16ba54dca9b0679) (w 0xf3c1054c49879e 0x30fe61f84c08417 0x24f2625c2810c51 0xa0416a4c4d94aa)) (q (w 0x1634603892c989f 0xf3c2224c518b16 0xfc41f684be98a7 0xa401585ae98ab) (w 0x316631e866a98af 0xecc5e54c5b92f2 0x29c6538869498bb 0x317e30d83ed0889))) (q (q (w 0x15d2630c5b90b51 0xf244f44c63957e 0x319e1f683da98cb 0x12b2634c3eb07b5) (w 0xdac4094c6b8206 0x22f40d487be98db 0x22740a5880c98df 0x22b40a5881a98e3)) (q (w 0x31d629c856898e7 0x1d4a63bc10315dd 0x31e649c800d0012 0x31ee1328255047d) (w 0x3400481db04c9 0x31f6006800903b2 0x229c00680091059 0x9940318b9a98ff)))) (q (q (q (w 0x3c63f4b9b84d2 0xd3c344829c98ff 0x320e11c81da9903 0x19aa63ec00f18f9) (w 0x3c4184a7194e2 0x8d411c8009190b 0x346424c879182 0x2e32642c8c10012)) (q (w 0x1e643364b8d8c7a 0xadc16e832e9913 0x2f0c1eb4c8b843e 0x323610f826487af) (w 0x11f2647c3bf0b5d 0xfc09f4c91892e 0x324e2f68618807f 0x325629185251041))) (q (q (w 0x2cca64bc20304d9 0x13743f64c9987fe 0x31542e54c9b9232 0x89c5688330993b) (w 0x327e31e8c8895a3 0x301a650c20305d9 0xef2651cb130cee 0x14e448d4ca588e2)) (q (w 0x23c264acc951022 0x1a2461f4aa99552 0xd3c0658c80987f 0x1d363a68824994f) (w 0x3232654c36f073d 0x10ac03e4cab868e 0xecc1da8560995b 0x297e64a8a5e995f))))) (q (q (q (q (w 0x44a658c3270745 0x9aa596c4bd165a 0x32d662b8cb3840e 0x32de344857d0b51) (w 0x32e6013802d04d5 0xfc42e44cbb9882 0x2d6a65ec67b0cfa 0x32f4330849f076a)) (q (w 0x9ac032823e96b7 0x32fe10f81eb191a 0xe72660c043027d 0x171430d437586ea) (w 0x1a8c15f867a9987 0xffc2874cc58caa 0x25404b8c40998f 0x332613582e705d6))) (q (q (w 0x19dc11383f10b99 0x33362e085a89997 0x3002512c4d31449 0x108c5824ccf862e) (w 0x1a8a668cb3f07b6 0xb9a1c3c557070e 0x11845db4cd3862e 0x225426987e099ab)) (q (w 0x140188c3699af 0x132c26987ee99b3 0x1ff4266892699b7 0x13743f54cdb99b6) (w 0x337666d890711f2 0x2cf23c2c7850d29 0x1fda66fc4b907da 0x2492670c921099a)))) (q (q (q (w 0xe72671c7fb099a 0x1941324ce58702 0xb9c065829e99cf 0x97430c4ce985d6) (w 0x339e673826a99d7 0x15da676c42d00f9 0x33c61d98cef95ee 0x18aa431c86319d1)) (q (w 0x2ea623088251752 0x110a679c22304d5 0x2ffa67ac3b30822 0xca459c4cf78332) (w 0x12e41f6867e99f3 0x33f637c873c99f7 0x33fe1948373073d 0x51a680cac30aed))) (q (q (w 0x340e27b832301d2 0x17d2513c4b3144d 0x16342e445f58b1e 0x24604980908b93) (w 0x31ba618c3151861 0x6dc5cb49a7934e 0x31be0e0864a972f 0x2fea67fc1b719fd)) (q (w 0x3c4274bfb86ee 0x32860888ca0909f 0x33ea5f2c3b717c9 0xee41dd4cfb89da) (w 0x2a9e1d48aa68777 0x32f2579c4cd15e5 0x7c41c34cbd94aa 0x340e0f98d02870f))))))) (q (q (q (q (q (q (w 0x462515c3b31455 0x156208bc117000e 0x1a2c61f411989da 0x18fe341863e987f) (w 0x2220d9c1b31459 0x2082044c6a90d7e 0x31fa35fc929033e 0x80c5ed48a7914e)) (q (w 0x87431e8996945b 0xc42d28c2a932f 0x2e1e63e8b8698ff 0x3416186837d0739) (w 0x11343eb4d0798fa 0x96411f4d0991ea 0xe72685c26519ce 0x343e63e8d0d861a))) (q (q (w 0x3446189830d18f9 0x185a689c3b314dd 0x18e268ac58d0b1e 0xbaa68bc63b08b2) (w 0x344c2e54d19804e 0x346e67a83da9a27 0x173268ec0691735 0x28c22e6c5a91786)) (q (w 0xb9a518c5b1077e 0x24c2224c3d987a 0x348614682e69a3f 0x1dba691c3630e31) (w 0x24f4004800d001e 0xf5e1eb85ae9a4b 0x2494485882511f1 0x34a62be85cc9a4f)))) (q (q (q (w 0x2414695c63d1211 0x1e663cc866e9a5b 0x44a697c4990979 0x7ec1734d318192) (w 0x2b644ef86969a67 0x1261fa80489a6b 0x34de13585810889 0x34e61b8836f18f9)) (q (w 0x2b0a69dc10d05d1 0x162c6884d3d8aa6 0x3400781de9a23 0x17322c5c58b0012) (w 0xa2c4274d3f840a 0x350e00781d89a83 0x12643304d45801a 0x256431e89549a8f))) (q (q (w 0x207c29789189a93 0x207429789169a97 0x1c6e372871a9a9b 0xe726a7c63d1129) (w 0xa2c1a74d51864e 0x57c1a74d5386ee 0xba26abc3731aab 0xb601681ff1a82)) (q (w 0x20920ffc34b05d9 0xa468c4d5989a6 0xd3c06482e89a33 0x344c30d4d5b8526) (w 0x357608782e89a27 0x35026afc20505cd 0x350617482eb0402 0x27262b489c90e31))))) (q (q (q (q (w 0x35862e2880309e5 0x2e6a6b1c63b16e9 0x1f7c33f4d6582ce 0xc9451047df8cf6) (w 0x134c07c8a869acf 0xa0416b4a8785fa 0x1e163c286269ad3 0x1fcc006800f0fb9)) (q (w 0x1dfa6b5c7f30012 0x24c4007800d0012 0x3c00481da9adb 0x35c60a588109adf) (w 0x2e1a6b9c1911346 0xdf41c08665189a 0x1e2436d4d75873a 0x1a8635086169aef))) (q (q (w 0x35e647383ff1215 0x35d42e286a10739 0x1a866ba85c50cf6 0x2e4a6b8c1591ae1) (w 0x240ec81db04ca 0x163c2f6800d001e 0x1a8635083270642 0x31f25c9c3ff15c1)) (q (w 0x8346734d759a2a 0x7dc11682649af7 0x35fe2fe89009afb 0x220a350c6a10c31) (w 0x1faa6c0c7eb0902 0x210a6c1c10301ea 0x3616006800f0012 0x9a25ffc15917fd)))) (q (q (q (w 0x361e0028029047e 0x201a6c4c5ff11c9 0x3dc44f4d8b829a 0x3dc4414d8d8fc6) (w 0x1d26c7cd830fc2 0x6943e44d919a16 0x340084d938342 0x247648e8d849b2b)) (q (w 0x3400780090e6d 0x3c63c4d85925a 0x365e08182d898f3 0x26ca6ccc14b19ed) (w 0x68c1c94d9b893e 0x17dc4914d9d85ee 0x196a6d0c9211b3f 0x1e42ad465b893e))) (q (q (w 0x312a6d1c1870306 0x1a0c47b4c4b88c2 0x16442c686789b4b 0x254c4d888c48b23) (w 0x26c64e989b09b4f 0x34d24e9c1a30fe9 0x2b2269ac36b0a5e 0x12ec2874ac983de)) (q (w 0x48e06e81228977 0x36a64418d8f12c1 0x36ae48085f71205 0x1dec2f44dad8bda) (w 0xd961b28b089b5f 0x2c2629a85310e69 0x33a2225c4d90895 0x81c5aa4db18c3e)))))) (q (q (q (q (q (w 0x16a467985cc96ab 0xbec17986b29b67 0x36de0af89ca9b6b 0x63a6dcc3f916b9) (w 0x22c5234dbb81e2 0x36f6291856a948f 0x9aa6dfc09504d1 0x10344334dc1812e)) (q (w 0x23420684429b87 0x371e0aa86a49b8b 0x19f26e4c5b90cf5 0x7f46664dcb89fa) (w 0x1de63718778999b 0x240c6e6ca1b0c35 0x25d26e8c5931b9f 0x1f145e6857718c6))) (q (q (w 0x65c0d581a711f2 0x2e046774c6391fa 0x37563e2880f1ba7 0x119a6ebc5fd11fd) (w 0x189c31587470c86 0x3fc2ed81591476 0x35a419d833d01f6 0x1c7c0b687110f62)) (q (w 0x190e14083590726 0x3766261851d0ae1 0x14443a3852708d1 0x14c2ee86b10a1e) (w 0x268c19f80fb01fe 0x259c38889d712e6 0x3734503452782b2 0x318c293871f0726)))) (q (q (q (w 0x17fc48188ff11c6 0x20ec46885f70bfa 0x187c45c83591106 0x375447c4c639202) (w 0x65c0d581a7033a 0x318c47b4dcd91fa 0x37343f54c638d0e 0x190c4804dcd8346)) (q (w 0x220c482883b11a2 0x373a321c8b91b9a 0x281c48085f70bfa 0x190e44f8c630c86) (w 0x143a631c1f705b5 0x2a9a2ebc6990bae 0x15ac20a848507c6 0x1d8c588850d0ad2))) (q (q (w 0x1b644b380af142e 0x25404b89a31396 0x148c0ac88fb00fe 0x37561bf883c9b9f) (w 0xcfc511c07f1445 0xc9441e4ddb8322 0x2e5c1d083a306fe 0x1fc1354ddd836e)) (q (w 0x37860fb82649bbf 0x373c6e88d370c35 0x17f447f85ff11c6 0x34de48085f71206) (w 0x241c34c8dd90cdd 0x18642d885b90bbe 0x1e9469b88f90c36 0x20ec46885270f2a))))) (q (q (q (q (w 0x17dc48185fd11fe 0x34dc47c45279202 0xd8c1d0880f037e 0xbf44834dcf86a2) (w 0x71430d87eb0b72 0xbbc69b83a311f2 0x240c47f8dcf0a4e 0x240444185f70bfa)) (q (w 0x2b4c6588dd48a4f 0x23da69bc1bf0742 0x227c30f86870a4e 0x2a7c53645278c86) (w 0x373e1d08ddd0746 0x98e03f81f704c5 0x6b26eac5f71201 0x34b43c286950bb6))) (q (q (w 0x1d5430c89070bbe 0x17dc2fe890311fe 0x2414140868f1202 0x2ba20d6c89f1106) (w 0x3744355890719ba 0x20c0a886c90d4a 0x36a43e2870b00a2 0x6fc0dd8d691b02)) (q (w 0x23fc1ce83a105de 0x363c48085f70bfa 0xd744078ddd0fd6 0x6b41a8836306c2) (w 0xa0441d88fb11a2 0x149c44f8883120a 0x37743f541ad8c86 0x149e0cf81a5101e)))) (q (q (q (w 0x24c47185ff1201 0x373c407819b0f8a 0x186a3c2c1971bba 0x1d541d1878515a2) (w 0x17dc2fe890311fe 0x6b434781971202 0xc8433e41ad8c86 0x11546de46438ca6)) (q (w 0x286e2fe8a1a8f0b 0x1caa568c0ff0d49 0x124c058801907c6 0x15ac34b841f009a) (w 0x5dc0c8818f0ad2 0x1adc4e787a502f2 0xcf438b87110da6 0x2c61b1814b0a72))) (q (q (w 0x5de0ac85231791 0xae420fc2b70739 0x259c3888dda95d3 0x17f40fe88fe9b03) (w 0x24226dec9011a16 0x15ca6e7c1ad0d02 0xa46154dd195ee 0x35fe6bf88fe9bb3)) (q (w 0x10c0554ddb83fa 0x3796292885c9bc7 0x19326f3c1591b49 0x379c6c0464d8912) (w 0x17dc50d4d819212 0x375a50dc67b1202 0x240c34d8901137e 0xbbc5038a1b1baa)))))))) (q (q (q (q (q (q (q (w 0x360438f8a1b8726 0x22e40d68909113e 0xbbc07482ca9b03 0x7dc6ed8c4f107a) (w 0x227c3518dad1a16 0x268c51183409baf 0x23dc35b871302b2 0x375c341870b0e0e)) (q (w 0x23fa511c89f0502 0x19642fe83bd179a 0x36f42f5883d1202 0x24246d68dab11fa) (w 0x18644814659835a 0x19644808dab8bee 0x24140d689091446 0x373c6c083511106))) (q (q (w 0x6b450d89088cb3 0xa0419e87110e3e 0xd5c0a58883120a 0x196444f88b9101e) (w 0x6d467646599b9e 0xaf40c3818b0d46 0x2c06780c503de 0x203c34082a10536)) (q (w 0x19646c0835106ae 0x22e40d68909113e 0xa046e789048543 0x36a232cc883113e) (w 0x369250dc9051bce 0x35a438586b712e6 0x363c17b8dcf120a 0x220c44f82a10fd6)))) (q (q (q (w 0xa8645c81ad1212 0x288e24284150e55 0x15ac07d80ff00aa 0x268c5ae850d0ad2) (w 0x1adc3ad89cf12e6 0x23e40ac833d0e2e 0x155c2aa88f707ba 0x23f447d88d10a96)) (q (w 0x29d2676c51d1076 0x1343524a758296 0x2c1c0c880fb01fe 0x5e412686ab0296) (w 0xcf438b86d30d6e 0xe541c982f505e2 0x220c41d88fb11a2 0x29d40a5851d1172))) (q (q (w 0x1364418ced101e 0x3ec07f80531445 0x2d7428685690ad6 0x273c0c781910682) (w 0x1c944b3871113ae 0x2d72126c1590e3e 0x14c02a834113b6 0x64407d80ff0d4a)) (q (w 0x137a029c159031e 0x1d8c286856908be 0x14c36c8967142e 0x78c3988941120a) (w 0xbe417a84ff0d56 0x23ec46882ef140e 0xf7408e88831076 0x378a26fc8b902b2))))) (q (q (q (q (w 0x1aac13987c5036a 0x23440c8805300fe 0x14e0ac883b11f6 0x8cc13983ff08ad) (w 0x1bdc0f182710e7e 0x105439987350dce 0x15a42b5805b090a 0x1d8c1a08b5d0a1a)) (q (w 0x1b644b38713142e 0x93426f839700a6 0x23dc1ee88f902b2 0x203c2a585570aaa) (w 0x1341aa835706a6 0x20ec47e88fb11a2 0x13628e88b91106 0x15a41aa84850e75))) (q (q (w 0xe5c20a850d05a6 0x1ad43b18d9d15c6 0x259c1268bc9142e 0x25cc57086d90db6) (w 0x23dc1ee88f902b2 0x23442a585570aaa 0x147441d88fd11f6 0x1ea46cc405385ee)) (q (w 0x14c40783570296 0xa8402687eb1b1e 0x2424441889f0cb2 0x22e46e688b9035a) (w 0x1c7c3888aa0809b 0xe7c0e287ea80a7 0x2ce2126c2ef05fa 0x1a0448242a1863e)))) (q (q (q (w 0x286a26fcda905a7 0x37741ce82ef0d02 0x6b4484889f0706 0x13fe02688f90a4e) (w 0xe74177831f09bd 0x36f430c454b86fa 0x20f448085f71206 0x203c0a5854b0702)) (q (w 0x13447c852709fe 0x196644f81ad1212 0x20f42fb8c931205 0x19641ce8901197e) (w 0x13fc407814b0a96 0x6b4484889f0a4e 0x241227fc8f9009a 0xbf426f45279b52))) (q (q (w 0x359c0a587eb0332 0xe041c1883d101e 0x2424441889f06fa 0x13fc483804d035a) (w 0x6b426f89088a97 0x65c4418907049a 0x6fc407814b038a 0x13fc026854b0742)) (q (w 0x2a84169424d913e 0x24241a88883113e 0x1adc6cc42d3835a 0x52c44182d30e2e) (w 0x359c3f58d37101e 0xdf41c0883d09fe 0x227c0d68909049a 0xbbc29342d3809a)))))) (q (q (q (q (q (w 0xe743408cf9032e 0x203c0a582d30742 0x242412684ff1a6e 0x136026889f035a) (w 0x186452c84290779 0x9360a88dc6835b 0x15da169c0fb15a1 0x15d4214c553158a)) (q (w 0x13fe39481f489bf 0x18aa026c04d10c9 0x1e440fa86270c9a 0x1aac359872903eb) (w 0x7d63b881f48a4f 0x9aa0d6c49d0359 0x175c19f454b840a 0x186c2f78bdc8baf))) (q (q (w 0x2ec4c8464d8c32 0x2a232cc33f0676 0x339c65d46d380ee 0x1bde1028c4305ce) (w 0x1ca665e82bd16b5 0xcf2398cbeb04d5 0x259c3888973133e 0x1cee0ac83950e3e)) (q (w 0x7ec39fcce71575 0x1e4608289ca8ee3 0x50a3d4c22716a5 0xafc173499181e2) (w 0x1e0c55d499f8572 0x240c4718bcd147e 0x13410285f70bfe 0x24042fe88ff1202)))) (q (q (q (w 0x7ec67448e390ca 0x286e0e1857493b7 0x288e4d08a4f1285 0x29d64a785ff11e1) (w 0xa2255dc2f91009 0x148c48c47038e06 0x1a443364ad192be 0x18a25a9c7950726)) (q (w 0x1b340ae462988c2 0x17f44a8415d8d52 0xe941d484b08d53 0x2d6e13580748d9b) (w 0x1c0a5eec07f03ee 0x32ca05dc1d50176 0x114c5844703812e 0x10743494beb8ada))) (q (q (w 0x32ee13983969967 0x2c6c5a34cbd85ea 0x1c6c1b64b1b8206 0x1c6e228873286db) (w 0x1a5a676c05f0315 0xdac4064cf98a46 0x360612e89be9a6f 0x318a6d2c09704d9)) (q (w 0x2452631c6db0d6a 0x1fc3034da98bee 0x17fc2fb88ee9b5b 0xfd61fa80469b7b) (w 0x16b256dc14d15b5 0x11344724dc78b82 0x373e2b4856d0a46 0x9a26ebc5230e99))))) (q (q (q (q (w 0x123c3f04ddb846a 0x2acc3f2448f9516 0x17fc3fb4a8b9516 0x35ba6eec7e91567) (w 0xc8c33e4d6f801a 0x14943674de38caa 0xefc10e4de7946a 0x2b6e2928ada9bd3)) (q (w 0x1eea63cc93918f1 0x103a6f5c7d505f2 0x764173440f80da 0x37be35489489bdb) (w 0x37c63eb85230f8d 0x37ce40d836b12b1 0x37d640d814d1229 0x14ce29b85330e69))) (q (q (w 0x203229bc6df1865 0x33a26fbc8e5029e 0x16143344df98402 0x16e433f4dfb8b12) (w 0x23dc08188849bfb 0x1a5c20e8ba49bff 0x2cec3a84ba58d26 0x36de0b18db69677)) (q (w 0x3652700c3651611 0x5ba6cac009001e 0x21ea701c005000e 0x1e40c24e0582b2) (w 0x151c07581849c0f 0x33a61118ce88a8f 0x210a6f6c1dd1bd9 0x29a704c16302be)))) (q (q (q (w 0xffc40c4e0b80e6 0x194c33e4e0d901a 0x132c3374e0f8646 0x17844774e1185f2) (w 0xddc41e4e1391da 0x2aee55d881e9c2b 0x385e44082f911e5 0x34004800f0ed5)) (q (w 0x2400787608ed7 0x11843154e19801a 0x148c4894e1b8502 0x96c0c24e1d92a6) (w 0x1c3c1854e1f8712 0x1c3e22e872a8617 0x26fa710c19f1011 0x97430b4e238bd6))) (q (q (w 0x55c20185109c4b 0x389e0b188308807 0x250a714c19f100d 0x25421e1c8ed0786) (w 0x38ae4a9894d0d42 0x38b60cf81a90f69 0x22ca717c1c10741 0xdf45be4e319346)) (q (w 0x38ce0cf8b0696fb 0x379a71ac19b1025 0x6943f24de7833e 0x244204e378356) (w 0x1f6271cc00f001a 0x386271dc1a5033e 0x13744794e19926a 0x5644584e3d8fd2))))))) (q (q (q (q (q (q (w 0x243c71c4e3f9232 0x1f5426e87b2921f 0x15a42b58e3d089a 0x10861888420889b) (w 0x257a71cc7cb1b29 0x2b72720c7ff09ba 0x3422721c7e918e2 0x34262b685690a46)) (q (w 0x342422685231c81 0x6a40d287b29a13 0x391618983a29c83 0x25ca723c4cd0fe9) (w 0xe6a724c5230d9e 0xdec4874e4b8376 0x39244724e4d86fe 0x27e44b94e49913a))) (q (q (w 0x326c6e74e4f904a 0x11346848df11236 0x373e718891a9937 0x37c647a8e3d1c91) (w 0x2dd2718c37f1c95 0x2ff6317863717fa 0x392633d85a30c71 0x392e25c86710b4d)) (q (w 0x392c25a85a509e5 0xba46698e490c5a 0x12d42d7462d97fa 0x2dd433d8bed05c6) (w 0x2ff431686350c62 0x244c0bb89528c5b 0x2d7c25f4bed9156 0x39260dd8b7a97fb)))) (q (q (q (w 0x392e087811103bd 0x186a3bac37f0ee9 0x31445fe4e518b4a 0x370c4f14bfd879e) (w 0x2d7c4c98b6f0c8a 0x17342c983cf18a2 0x2dbe2c98bfc9327 0x169a5fec1ed1bf1)) (q (w 0x8044314c518b1a 0x806189839d03da 0x358618981ed1ac1 0x350a6e1c3cf097d) (w 0x14126a1c00d0012 0x141625e84c107d6 0x197e54e8d2f0cbd 0x2c1254ec5bd0c35))) (q (q (w 0x278c30c8d2f884a 0x12d453c4df9879e 0x2e5c6ca4e53805e 0x36560d48e2d0f96) (w 0x3956403814d1141 0x12f256fc10515bd 0x395e0868d3b0c6e 0x12f40a0849b01dd)) (q (w 0x2042077c10d1a76 0x1daa72ccb0712e6 0x10346f6476b902a 0x1fe426689029cb7) (w 0x397e55789149cbb 0xe82670cce11201 0x8a40244e259c4a 0x16462c8863e8093))))) (q (q (q (q (w 0x2e8a31fc6a11ac1 0x161c3bc4ba38b0e 0x35860da8dd28ef3 0x2c2316c3170c59) (w 0x7c432640b1833e 0x193652a872883e3 0x33c22b3cdfb0acd 0xd644d843b7876e)) (q (w 0x6b668a81ac8e53 0x23424d8c19f15b5 0x2b6e1d288dd043a 0x255c4818d49159d) (w 0x9646b74cf18ff2 0x7b41898ce89ba7 0x18044734ce9993a 0x285c3c385d49cc3))) (q (q (w 0x398e07b8b068bab 0x140a732c3630f25 0x20825b6c57716da 0xa4c6ab4e67829e) (w 0x1f1c0d087ec9aaf 0x39ae0d087b49cd3 0x206a736c1991041 0xdbc6924e6f8332)) (q (w 0xdbc63c4e7186e2 0x15046774e7386e2 0x6647354e759436 0x290c5b64b0b9616) (w 0x23420f2c1e50aee 0x2ab45864a438d9a 0x134c3fb4aad8aee 0x150c2ba4b0d9202)))) (q (q (q (w 0x39de0fd88629cd7 0xc4c1ce81ed00ea 0x3986730891e9cf3 0x25420eec29303b9) (w 0x39f64ab8e7b8bee 0x39e42be8d3f1445 0x132c4514e7980ea 0x1804477489f913e)) (q (w 0x5ca4b1c963128a 0x134c3fa40038006 0x267c431417391fe 0x398c40d4863840a) (w 0x1bdc03a4e638ff2 0x297c3cc8e609cff 0x24c30d868b0b62 0xc3468a8c7d1bb6))) (q (q (w 0x1d40e5839d05de 0x337473c8aa3032e 0x3a062fe89488f33 0xe723ccc7991bdd) (w 0x2e6c1a74e83862a 0x9943cc82dd1aae 0x186468a8c7d04b2 0x2a8c03a839d061a)) (q (w 0x252a3ccce791d06 0x294a742c9530bfa 0x1b7c0c88e430c02 0x19bc5228e438f3e) (w 0x186c2d88def19ba 0x1fc0cb81cb0126 0x1f9c51d8bea9d0f 0x1fbc3d987f10fb6)))))) (q (q (q (q (q (w 0x1a4c6c680f70202 0x1e9c4e781930322 0x1e7c3cb879d0dbe 0x17f44a347db8cda) (w 0x18f43ed47f1929e 0x37bc3f88e851afe 0x9a403f8e870376 0x345463e85df04b2)) (q (w 0xe74177830d0c32 0x2a8c0cb879900ea 0x1e6673c8e8319ba 0x31f43edc2590c31) (w 0x81418682651a2a 0x2a8c3cc8075073a 0x39dc69c47999cf2 0xe6473c80751a2a))) (q (q (w 0x18625f5c79906de 0x186412e8d139a26 0xe645f58d8d951e 0x31f25f5ce790f32) (w 0x2fac1bd837f1cee 0xe6403a88631a2a 0x186a3ccce790f32 0x104421f8beb8b02)) (q (w 0x17bc1a780630136 0x186410182dd0d16 0x31f411a826504d2 0x71c551839d1a1a) (w 0x168421f4e879a2a 0xb9465c822b0136 0x99467385c70686 0x218c0fd8a510c36)))) (q (q (q (w 0x71c74383991a72 0x14542b8422b9a2a 0x20042c08a59087e 0x390c33643438c36) (w 0x14563f88a450c7a 0x145458685fd02e5 0x1fc1a18e851bde 0x9642f782690d1a)) (q (w 0x31f451f8619040a 0x2a8c1ce8d0d05de 0x34540e281bf032e 0x39e43cc80750456) (w 0xe644318d8c82e7 0x6fc03a822b02e6 0x17320b9ce790f32 0x8142be8cb7166a))) (q (q (w 0xd0e2fe8d6c8457 0x1d40b9822b1445 0x38b471a87c88457 0x9544f58a228a2b) (w 0x171e56983a10716 0x34fc2fc892d18f9 0xdfc1898d111c32 0x171c56983a10746)) (q (w 0x8ae0b980750456 0x391403a8ad31ae9 0x5cc11584a50b8f 0x240c73188ac82e7) (w 0x24a426589088457 0x218e22a87ce8f33 0x23b44908bed0126 0x15a2522c5fb0bee))))) (q (q (q (q (w 0x248c48a8a598a46 0x291666e8a4512b2 0x22ac3fb8e651031 0x2cd66ea85f712a6) (w 0x22b43fc8e651035 0x6fc59a89591206 0x64c4b38763148a 0xbb4078807f032e)) (q (w 0xc541898d3f0c6a 0x9ac13286f7045a 0x1d451182050d0e 0x1fe2522c1730d12) (w 0x339c63d4b359cde 0x288c10283a117db 0x5cc3448075148a 0x31ee6c6839c948b))) (q (q (w 0x344c65bc2230e7d 0x17f44544d118c36 0x17f440c4d759156 0x1b7c6b94d8d902e) (w 0x244a71ac9650f5e 0x38d2488c9110bfa 0x3a1403f8d8d0a5e 0x249a71ac911032e)) (q (w 0x25e43b18afb14b2 0x33744d186db12ce 0x35d44888e35037e 0xe841ce819705de) (w 0x9a403f825d1d0a 0x344430c85df04b2 0x291434480750d0e 0x1b7c0c94e3582e6)))) (q (q (q (w 0x342c30c4e438f3e 0x1d4731c2051c8b 0x291471a86891ccb 0xdfc6884e3582e6) (w 0x1a2403a839d18f6 0x38d418a8e7f1cdf 0x204a0b9c173148a 0xb845094a458332)) (q (w 0x38d6524809704ca 0xe724edc1ed13b5 0x148c13a4e8986fe 0x2dbc111899284eb) (w 0xcf24c9cc071892 0x3a2e1b18b6f8296 0x3a363fd81991039 0x3a3e4ac85fb11e9))) (q (q (w 0x392a748c3130ded 0x39e431a82ed19ce 0x1d41028e911a7e 0x172a31aca2302e6) (w 0x344c34585ef1796 0x171a2f7c6190c36 0x14bc69145c789ea 0x15045e683bc9a47)) (q (w 0xd14174453f8a7e 0xc5608683151d06 0x15062f7809314a1 0x17be2fe85ff11d5) (w 0x17bc47686011285 0xc540e585410bdf 0xc5631a817300ea 0xe6469c83451a65)))))))))) (q (q (q (q (w 0x26c0b1834e8a83 0x355c10182dd1c6a 0x374c0dd826504d2 0x3a1c6868619062a) (w 0x34542a08aa3073a 0x18d42e3863500ea 0xb84674861a85bb 0x186463d83159a16)) (q (w 0x18d40b9807505ba 0x186418a8e888a83 0xc4c4ed43159a22 0xb7418a85408b8f) (w 0xb7631a807502e6 0xb8418acc9d0c35 0x39bc18986191a16 0x1d40b982dd0d12))) (q (q (w 0x11e45b541738c6a 0xc346e9861885bb 0x8141328e910dee 0x18d403a8d1502e6) (w 0x2a8c6498d0e82e7 0x3494265891c861b 0x132c4914541907a 0x22c231ac9571206)) (q (w 0x1a0c4854a51913e 0xc341898e769547 0x3454682868118fa 0x5cc51180751926) (w 0x15f42e38d3e861b 0xc3403a86810d0a 0x324c63e45c782e6 0x8042c680751a0a)))) (q (q (w 0xc342e386810c36 0xa4c6ae417382e6 0xc360d4855e8403 0x157e3c289891345) (w 0x35722c6c1fb19cd 0x43c50845c7852e 0x230c2fc88c68f0b 0x2dae0868a129423)) (w 0x2eee2918bbb19f1 0x31ee17680d317b5 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(22,68915671629080378624761991),(25,3122240455364105195389349438561857214248787978),(31,65289410570967669760229511),(36,128103306305670),(38,117660227911766),(41,11843327642267988451354),(44,1282437145588709876344517400990511179273355296),(58,174),(68,193138594659002634868287946758),(72,113809252556943),(88,309515236545801054768156917789),(91,1288108114616737824),(93,282270278373146871828672757766),(97,8117414157133615882380),(108,58337054090517623562469515),(109,92918531571846),(119,65289927187904618030137497),(139,117659959230615),(140,9187568539678377894089),(145,381162111102365694651421762979758390525960),(174,1825580289944514897476308764278790),(181,119859250954395),(182,3383607),(185,16644579511),(187,37782510941179011878092822),(214,16175046873),(215,11806208973588706598929),(216,14564114486),(217,4464548965583463874585),(236,91819019944070),(237,94018043199622),(238,842273747645841542),(239,124804368777350),(241,14905419600110310195234),(242,74961702832842558533795992),(243,95117554827398),(244,99515601338502),(248,136905372631213),(250,8276139231400080858977336694308914),(252,1324114368224616454),(255,842273747109200022),(256,968376736571383955),(260,1040455772629557383),(261,69823804979453883109982342),(262,1035927981128999046),(270,12618090910408166268998),(277,708174245916458613843268861984),(281,1342130966025822218),(285,102266259734699),(286,95669055742090),(287,102266125508746),(294,14351864159359312551942),(305,96218676256783),(312,123616834470152191827386402),(314,37783396492999085485940824),(322,1666430276136091730),(323,282280554095039643588122443794),(324,11289920815357093109778),(332,851282596369686674),(333,1089973376620331187),(334,1089971177462849682),(335,1089973376486105234),(336,1013416031648391321),(343,212523165492200682788326650029407069528578917757329434),(344,114859759342597481028821024),(346,931027628072755612994962366496),(349,1008926173768187931),(361,14351864157160289263626),(366,8966158069548157690003),(389,2434136759790973803798492227059736),(390,1585329197751664657),(394,9150670554528400867478),(417,98967590600807),(434,123617277192009961460531234),(438,2515266397298923014271456770277404),(442,139101174456504),(450,1121523315305160857),(451,9335151509361906786461),(471,1121523315976560841),(472,14794739153262386675778),(475,123708548317337),(477,1013423729370775712),(481,846820507706404479814253346903),(482,12027736546106405347334),(491,8523413693231168536710),(506,1049431081818857606),(512,2028466290842674116885172300431366),(513,1558304301049856011),(514,12175328513094859710474),(516,132505782575302),(519,130305953980587),(527,106115490029747),(528,1139547609419407541),(531,27808651491856697866321945),(532,9187505493132287672477),(544,1067466924899221646),(549,12987052816778052313120),(550,871584748658467005220858331168),(563,12470404365078758055954),(564,12470512451469814947858),(565,12470512453668838203410),(576,2066283061724913541134),(582,517249969341432039186687935647780430217282),(583,1116992773347090489),(594,132504104575136),(605,27808651491857247890653210),(623,1121521666641625245),(625,1121521666105204940),(633,1121523865061171383),(634,106115422855328),(635,1121521666105114777),(639,213862125977699),(642,74961665925842512922214550),(650,123155772473377),(652,819754099772031030),(659,4125806661722910743014263376384913609589063714),(665,123314123386407213708361757),(667,1950108668578209806),(671,8892371100401353335003),(672,74961665921321318558793817),(675,66196547657538609962229900),(677,127005875363982),(678,8486466158039527440518),(683,1139536064882999453),(684,8929206035155875651785),(686,1135030266232520860),(687,309519165554827392302450876430),(691,62476231120297846563851675032787419202),(695,8892375604000712196296),(702,1982691),(703,1884387),(704,136355079839911),(709,124806650757288),(710,100617059377291),(712,1121523865262686420),(720,9298276038363789746376),(731,13282160193960348811304),(739,1094492919300546707),(740,1080992019110232231),(741,1117020816129196200),(742,9150666051479267508390),(746,1032479775976032704315389599826),(747,63145348290970494991996903881989120026),(754,4237577169922119083631047376055497164277121058),(755,10551947481162623221777),(756,13429734148749316948012),(759,1884366),(761,138554573168812),(762,138554371711148),(769,1751961834812653646),(771,1288077325875019790),(775,931027628072796158036596424736),(788,13651113095329869389874),(790,9187573050424830730423),(793,14020610991081193701436),(794,9150666047630171045977),(799,9187568552321285021865),(801,1121529912375124149),(802,8929264583050610270409),(804,13724918087124272185396),(805,106114214789273),(806,623997044361407791257462661287),(807,1139547611231748312),(812,52174511276858908223245567086349860904),(813,1135043461982863577),(814,1135043461982863540),(815,9150688575523980214422),(816,1135041812513849524),(817,1135043461982617789),(848,139104932995265),(850,14351864145614343323654),(851,13651153631026661179442),(852,16643981415),(853,14315123789751604543522),(854,2312442300355490579888528234397714),(855,14942159955973048975366),(856,15089733908562725388294),(857,15089887040847405711394),(858,3449143),(859,3514655),(860,3547451),(861,37782916774058281973399612),(863,1135030261869674529),(867,3449113),(868,3514649),(869,3547417),(870,188022327369750),(871,1292586425544015904),(872,3416349),(873,779210707002597518),(874,3547421),(875,3247018808625516978190),(878,1121530462063755417),(879,3547423),(880,277328793864097631546246447120),(881,14647165183078376472610),(882,14794739135668052885538),(883,14499591248083033849922),(884,1819515829223211086),(885,932341341542989963),(886,3186983),(887,3285287),(889,3350823),(891,127005942538415),(892,3350827),(893,118761685901447),(895,3186995),(897,127007485976711),(898,36574286156372784414244886),(900,1292586425543950368),(902,3547447),(903,156546505898354161178027518096747805097990),(904,3383611),(905,3416379),(908,14020088512500852293692),(909,1002761658545695085601063714833),(910,80273610948675),(915,3547457),(916,37782916774043986778587184),(917,2028448957264014187361744988487686),(918,3187015),(919,14647165200672710262850),(920,1950154857059188758),(921,14942313105852063088706),(922,15052993570294320398402),(923,1035908187906162790),(924,1716003957300428888),(925,455617246170867498827846647840),(927,102266326843558),(929,3187027),(932,1878069771875745852),(934,284755528881373903497283764246),(935,3514711),(937,1089951383434608754),(938,16712081639),(939,2842911),(941,3514715),(943,12876277769596593307714),(944,1080944184179867760),(948,37782916796576829731733536),(949,810742502202245148),(951,1116972981198831736),(952,837770147750314153),(953,3383655),(954,8412584596254762442891),(956,277331515939561726010775109666),(959,80273610948714),(960,68010231737543660301041803),(961,7896138818633998917771),(962,986407080079843475),(963,3416435),(964,3449203),(968,64684283546847403920375894),(969,3210003717241516040217),(972,9298167937122211668057),(973,3579078226249557434385),(976,436896997308579865),(977,1121523865061171369),(979,3416445),(980,1040455771153162409),(984,3383667),(987,113812742193227),(988,623997044361322215168565248160),(1005,16174653611),(1006,684627416971264024),(1007,9298280542513306992820),(1016,16242229362),(1024,9298276038363789754568),(1025,76171514204269013099806900),(1041,69521278372141448312742088),(1042,12618090910408166268950),(1044,15201202550773159305241),(1046,837749804301860922),(1048,864771402066083904),(1050,11585118278274758623261),(1052,927821796849270862),(1054,963869287847886934),(1056,981864992377716826),(1057,1008886590141939808),(1059,1121523863249158325),(1061,37783211944479808718897181),(1063,1026919683100868776),(1065,114857140314784724117061689),(1067,11806208973589243494429),(1068,1135006073687965820),(1069,1044962122311000233),(1070,12765561280206010277917),(1073,648580475862655057),(1075,116009685147786),(1077,972895730904776839),(1078,113261912350774),(1079,119861331747017),(1080,13825916982),(1083,309514329630174497402702397472),(1084,9297978754048064987190),(1103,8265105217604838694970),(1107,837768498281513018),(1137,14362820694),(1159,981883686357368922),(1160,15436824666),(1166,1008905284121591904),(1184,1139547611231617208),(1200,34758794281953104350101526),(1201,16108011726),(1202,14020088505352482938909),(1203,3383583),(1204,2629919),(1205,176473763954710),(1206,9150621011629736509529),(1207,9150593972441799458873),(1208,9150666047626010296409),(1209,1288079525166710806),(1210,113813010899089),(1211,1292568830941724704),(1212,3449209),(1213,36573843362462369216593952),(1214,1445722008624889912),(1215,1008908577555570715),(1216,1026940026482163865),(1217,3247018815222586720270),(1218,36574286124865180886564896),(1219,1035947773545725979),(1220,2892063),(1221,3088695),(1222,29319845722916825407553568),(1223,1558296054712647739),(1224,7969822186296535220247),(1225,74962330121229603585056975),(1226,113812742267015),(1227,309521584070549424160954171448),(1228,10551947485560669921312),(1229,86441775180671684853588023),(1230,8855139778499468304443),(1231,103916131229862),(1232,16108011627),(1233,1288079525166710798),(1234,10551974509357860085774),(1235,123158188392481),(1236,8043712770668483002454),(1237,11437526296992653131814),(1238,16175046861),(1239,1040451375120113868),(1240,436899197539819542),(1241,1135043461982617785),(1242,1288082823433101326),(1243,2629947),(1244,1445688469694595114),(1245,37782510824073876493189162),(1246,8154325639884241059904),(1247,136905372827879),(1248,1044962122311065775),(1249,68311392898444387619962934),(1250,2398346971950310670350),(1251,1292599619347955737),(1252,309521584070576447957808676896),(1253,963850593868234838),(1254,7969898772231695442056),(1255,3514721),(1256,2892097),(1257,1035911484024561697),(1258,309521584070549411513952895005),(1259,3383643),(1260,29319845736440270149648410),(1261,8929061902373466005673),(1262,2580767),(1263,3121499),(1264,1134987379708313724),(1265,127008023109834),(1266,139103322087584),(1267,1139536065151107225),(1268,1139536065151606984),(1269,127005875364010),(1270,309521584070535900715876286496),(1271,2629943),(1272,19647073926779507122053142),(1273,2810167),(1274,1292563883072208918),(1275,3449175),(1276,2810143),(1277,1292581477405999126),(1278,3383639),(1279,3088727),(1280,2547999),(1281,1292563332980850710),(1282,139101174341792),(1283,9150548936445525671993),(1284,1040432131183337622),(1285,9150593984536427307062),(1286,2892119),(1287,14315123807345938333762),(1288,131956831944768),(1289,824241204979908742),(1290,2580791),(1291,3416411),(1292,27506309415048039130251290),(1293,123709823328401),(1294,16980517069),(1295,1085494517078286505),(1296,123708011643033),(1297,1966310),(1298,4464634531228745654297),(1299,119861331779735),(1300,118211392684167),(1301,1035948325181448397),(1302,73146875099735434166681735),(1303,8486484176286797889736),(1304,1040432130981437511),(1305,1040432130981970062),(1306,10551947485560401297437),(1307,1134992872366907451),(1308,864793938631483456),(1309,15089733922307694616582),(1310,1134992875118403645),(1311,132502896615590),(1312,2398328957551801188366),(1313,188030850195478),(1314,1008892084880678937),(1315,102816082436235),(1316,113812004266123),(1317,972895731307430035),(1318,118211795427475),(1319,1966183),(1320,9150593984536695742522),(1321,1035930179346415643),(1322,16711983288),(1323,842274297670213779),(1324,12987070831177367224352),(1325,1966254),(1326,11806479223652350337056),(1327,1135030266030686301),(1328,8892371093803075444872),(1329,1116994424628682904),(1330,3039547),(1331,16174751913),(1332,37783211921949166198521888),(1333,3039543),(1334,9298010295746184970396),(1335,138554371571884),(1336,37783396497499936803749944),(1337,37783396497499936804012088),(1338,16242032754),(1339,19647258443769736931311642),(1340,977398780709625990),(1341,2028404384168011861222355525255174),(1342,13872496542212319518776),(1343,13872496542762679066649),(1344,3088755),(1345,977373487780929670),(1346,1116998267818156087),(1347,4464580488031405129753),(1348,80273879416966),(1349,1116998270905163831),(1350,37781330205425513064038426),(1351,9298028310144627318940),(1352,1089990971155439762),(1353,8043483046404751335483),(1354,3121467),(1355,1589837195895308344),(1356,96218408665131),(1357,18136064262251954405949466),(1358,16175128745),(1359,103915594293390),(1360,11585073225236054728730),(1361,139103254085722),(1362,16174915787),(1363,282280555275775397087943393298),(1364,9298248997517256466510),(1365,1693481561116835896),(1366,8301791525877828427916),(1367,14020088508102268911676),(1368,111832427540413526741770338),(1369,10201194520),(1370,68917073721256414755258518),(1371,1013428127551529110),(1372,1040449725315760270),(1373,9150404801458388541468),(1374,7084252354570109820987),(1375,1026942225639629000),(1376,118211393175753),(1377,1026944424662982860),(1378,1121521666642092236),(1379,1974381),(1380,1116998273120706712),(1381,1026944424931295389),(1382,1026944424931451080),(1383,13872496542762007986201),(1384,9298276025712023183453),(1385,12953493664),(1386,118211594494102),(1387,1026944424595751069),(1388,1558314196654506013),(1389,12618662935181008764995),(1390,1288077324331466777),(1391,828762948898070675),(1392,3394610777814538125334),(1393,11806208973589042167833),(1394,37781330205426611501801486),(1395,123709823656081),(1396,12953493683),(1397,1117015867454570701),(1398,1121520016703504534),(1399,2066283061724913516558),(1400,11806479192865420607517),(1401,436896997980028953),(1402,869298094524833945),(1403,1026944424662892697),(1404,1974377),(1405,1693485959163347000),(1406,13873036977466138697753),(1407,12765628834750780792861),(1408,69823878608786598065922194),(1409,3579064711049474424854),(1410,119860660633798),(1411,1288061931168702486),(1412,123315045737123898500644930),(1413,85772108693537),(1414,963853891262038105),(1415,1040449725517127830),(1416,12765709902292852490266),(1417,1040450275608486035),(1418,13892804747),(1419,35063091961364546388115530),(1420,262466865186225991416331452422),(1421,3209985700644520198170),(1422,2066283061724913549334),(1423,3247018808625516986390),(1424,3247018808627060539418),(1425,869297544769020057),(1426,1139516820946133145),(1427,157239759601686),(1428,1139536065151377561),(1429,123709554892945),(1430,7969961829223346929810),(1431,13893189767),(1432,1121530462130856089),(1433,4612172457219889520669),(1434,1080949682677350433),(1435,132506990731433),(1436,1013416031648415897),(1437,1544764912113598486),(1438,8486475169637500305608),(1439,1035945575932575944),(1440,3579082725447983906830),(1441,136904298954967),(1442,15101296729),(1443,1288077325875019802),(1444,130307229155533),(1445,96218408689799),(1446,2515308503280075497729613917339700),(1447,950360688727310483),(1448,1121523315976634537),(1449,8357145076113027251948350610014240),(1450,1040455772629491847),(1451,1121530463808970968),(1452,15101263905),(1453,1360014),(1454,1558296054712582203),(1455,74962256293719262833090758),(1456,36574286156395326617550880),(1457,75264118786712700272099528),(1458,1396163716999209010),(1459,1697892797673570336),(1460,12952510521),(1461,7932924194549354545286),(1462,9150598488137263218840),(1463,1414163272303001629),(1464,1418702609883824188),(1465,1288072926284955665),(1466,1121530462130938039),(1467,139099765039242),(1468,9187573055923462799573),(1469,106114483224733),(1470,1139516820744831129),(1471,120410416455822),(1472,123708816728209),(1473,6490985149463174725240367836741664),(1474,1040449725315375251),(1475,125356406571176),(1476,13651153631026661310546),(1477,127008760471591),(1478,37783396492986989851140125),(1479,37782879880561336984756250),(1480,114852565067372739238002739),(1481,32342160285471893740584982),(1482,1292583676697788442),(1483,106115020071065),(1484,1711500357941297212),(1485,96218677207186),(1486,1540279456911474713),(1487,1085494518957662409),(1488,4464503924086947323918),(1489,277331515939597768003812868140),(1490,517249969260297448407461202620828797698114),(1491,2271889873848535090615370251567138),(1492,34760233285634986286137366),(1493,1288077323928805393),(1494,10589516532345838510105),(1495,16174915757),(1496,34759975017706602023297038),(1497,132506990485703),(1498,12214657078),(1499,27808651550416138681237526),(1500,106115489833105),(1501,37783211944481459865616416),(1502,13872514559911175979096),(1503,11585037204685372932122),(1504,1819510327235371014),(1505,127008761258150),(1506,1040450275608019079),(1507,1089975025887764626),(1508,3579082725447983906838),(1509,981902930159960265),(1510,16175128777),(1511,932356186829086859),(1512,113813010899083),(1513,1292601818639646749),(1514,1026942225773822109),(1515,262473513392650549699564290058),(1516,16107618358),(1517,8929061901822569136274),(1518,319503),(1519,981904030141407378),(1520,136902150979737),(1521,623997044361412295409798979800),(1522,9298280542513911234761),(1523,1121523865061171353),(1524,11806479192865622130720),(1525,136355616710823),(1526,103916332507302),(1527,11806479192865622065184),(1528,842273746773524627),(1529,1121529912375042229),(1530,15436529718),(1531,111612175433867),(1532,13892968587),(1533,8117409665079062012051),(1534,8929264565456276480169),(1535,10551947470167238508569),(1536,106115422945453),(1537,113811198886033),(1538,14020088509751536091179),(1539,1044962122311327951),(1540,9187564043226314367183),(1541,1035947225669820618),(1542,157239759601690),(1543,66499000698578623949652111),(1544,72846304036469089494532296),(1545,113813010866315),(1546,64383048328715367900954771),(1547,13892698187),(1548,819750800968704143),(1549,1094493471136735379),(1550,8892375605649576943821),(1551,16712081609),(1552,1121528813668958412),(1553,544759813907237043329574289551),(1554,13892698183),(1555,130881457916181999467626518),(1556,7121294492848293650486),(1557,1049465169229701254),(1558,127005338452137),(1559,544755278406032920444406988938),(1560,869296444452053046),(1561,1288079523354746894),(1562,8523422699330979070151),(1563,972895730300936330),(1564,133056410730662),(1565,571996609764109550677930729494),(1566,6789226069126523510922),(1567,968382784086392978),(1568,98416425255046),(1569,1040432681274695830),(1570,788210208669253766),(1571,164714113796514690470278985388312387207174),(1572,1040455773166624934),(1573,111829918476942290041921591),(1574,15369437304),(1575,11437499272096421175334),(1576,127008962789574),(1577,127008023109774),(1578,128107534688406),(1579,127008760782983),(1580,13872514559911175979064),(1581,15532721526545035624504),(1582,119861197529289),(1583,132505044328590),(1584,1121528813870399654),(1585,1292624905967648790),(1586,76473081513331774044364999),(1587,1049465171377447046),(1588,1035947225669755014),(1589,1540279456911474743),(1590,8264843975289668640829),(1591,106114214731921),(1592,927843788289327131),(1593,1080966175620202523),(1594,12987070831177165439005),(1595,3209985700644520198158),(1596,1089970077414260850),(1597,8929174493463661822102),(1598,1026919682832433320),(1599,128106460790951),(1600,56826413423925238221193362),(1601,842269349062525062),(1602,864790096045736000),(1603,58035339234529919429312576),(1604,36574286124867380446691360),(1605,1116998273120755879),(1606,101716571013289),(1607,127008760971335),(1608,995415378779332754),(1609,16980517037),(1610,1135026963334570077),(1611,824254950485901447),(1612,37782916841612276182507549),(1613,7140032177226632345236223594078240),(1615,309521584070576447957808644128),(1616,968374537145409671),(1617,75264155684704447117074579),(1618,8412683687543608770707),(1619,56826413423925238221193367),(1620,869297544769216672),(1621,851283146326794409),(1622,995390085313699978),(1623,1135028616763613340),(1624,136902151053472),(1625,14020088509750529630285),(1626,127008761045127),(1627,1049440979504169129),(1628,11745288327),(1629,11806208971938969419793),(1630,11806208971389213605905),(1631,102266997956777),(1632,65289410570967669760229521),(1633,16712081577),(1634,9335174027362191507637),(1635,12765628834750780792858),(1636,932346290217803942),(1637,131957033476281),(1638,1121523315976298665),(1639,1121502422638190765),(1640,69521389070624137571532934),(1641,1121502422369714342),(1642,34760011924705551143452694),(1643,9150404799260976144438),(1644,118761685573767),(1645,1117015863091470423),(1646,1117015867252736089),(1647,8597218685024632193230),(1648,1008923974476578905),(1649,8929233021562488823895),(1650,139101174431917),(1651,11745411211),(1653,16174784685),(1654,66497856824778177679360139),(1655,1026944423790117017),(1656,7626810007715158032282968411471928),(1657,128104850071694),(1658,981898531710288010),(1659,1288059731944095769),(1660,14020088509750865256508),(1661,1121514518809747640),(1662,2711851),(1663,1121502422637977753),(1664,1026944424528674976),(1665,75263159357832243644145800),(1667,76472970675218251997610152),(1668,7140032177226189380179673486155808),(1669,130304611573926),(1670,106115490046133),(1673,9298276038363789492392),(1674,1974501),(1675,1094498966211305555),(1676,101167351849095),(1677,569518312424582741825109966982),(1678,96217670500491),(1679,113812742463633),(1680,828762948898177171),(1681,114852565094406981922807837),(1682,1116991675178483832),(1683,846824135148410040490903928854),(1684,9150675063626660118694),(1685,9298122849998177460310),(1686,9298249001915302977622),(1687,1067472972347433158),(1688,819740354534367366),(1690,4612208486017445404701),(1691,7600761188634916823101),(1692,8412584596256037658792),(1693,968375087236792473),(1694,8412728729038313152669),(1695,74962256293718160435437736),(1696,69823878640316744065187990),(1697,1026919682631073959),(1698,8412526040113757872262),(1699,1135041812513841332),(1700,9298249016208954138736),(1701,9150566931049000927325),(1702,8929206002164486258781),(1703,9150404784419448447030),(1704,136902151209129),(1705,6899906541816393212058),(1706,6936818042713054355603),(1708,103367622207080622914215958),(1709,6936818046012461760659),(1710,968375087236792467),(1711,1040432681274720431),(1712,1026944420635943057),(1713,1121515067424563317),(1714,986391134476779675),(1715,123708011520153),(1716,11437499272096421175318),(1717,810742502202212376),(1718,98967590600810),(1719,1026919682631098536),(1720,119857236893723),(1721,10552519480646496944142),(1722,15436562490),(1723,3039519),(1724,8265123242997524987979),(1725,8486322025257118032006),(1726,11744403495),(1727,15436791894),(1728,1121528813870096557),(1729,117657945169943),(1730,1035926881885814886),(1731,837765749502435463),(1732,119860592730202),(1733,837755298705260571),(1734,15436316700),(1735,117659959230487),(1736,15906324646),(1737,123154966257689),(1738,58337017233056073467568161),(1739,1396163716999208998),(1740,1288061932712206361),(1741,1135043461982658745),(1742,1441187618913443865),(1743,131956428595296),(1744,16107962464),(1745,41875225666782005104206695762565955729),(1746,932341341542989959),(1747,96723363592932890121797680),(1748,131956025942106),(1749,129756734251094),(1750,1288108114348269600),(1751,14905473674646081077292),(1752,6863017558368784269427),(1753,74962256293718159898493070),(1754,123617129618052973334986786),(1755,7896048723000072126550),(1756,1558357077675171899),(1757,157240296472602),(1758,16107815019),(1759,113811198918795),(1760,113811198886023),(1761,1040450275608486038),(1762,120410415964299),(1763,1121523314097201318),(1764,1121530463808970936),(1765,1121530462734844057),(1766,117653516066849),(1767,86447494243346117275418638),(1768,8412728728487684472985),(1769,1067478468093370536),(1770,14362222678),(1771,309519770017737215563647942678),(1772,1049465169229701263),(1773,102816082665614),(1774,13825671192),(1775,11745411087),(1776,11745443879),(1777,1139547609419391129),(1778,12765583798204147130397),(1779,3579078226250094272541),(1780,12618469225971206258775),(1781,9150404794861318774800),(1782,828762946549137542),(1783,16644882552),(1784,41875712444610679281744410470527533078),(1785,9298239962829606625341),(1786,1080983767806246939),(1787,8043708243427744768027),(1788,1085494518420791503),(1789,206716307021912),(1790,1121528813870317752),(1791,981902378725490711),(1792,20771215915288153484462613428554760226),(1793,119859250946183),(1794,837769592356388891),(1795,66498483964537087903039633),(1796,8264983604474263158880),(1797,5903665248452677296264),(1798,927827291252809756),(1799,1121529912375025817),(1800,113643491624268673533354039),(1801,1080977168656080974),(1802,64684505060910222651138134),(1803,9150512902143969075257),(1804,1080962878159519856),(1805,111829881506892948957519927),(1806,1135026959979126877),(1807,41875144472763757057525538908229812372),(1808,864776896872185889),(1809,1139547611097522381),(1810,1085495066498539680),(1811,58035339130936131205513280),(1812,837755299107913761),(1813,869262905857409130),(1814,85771571437601),(1815,106115489800337),(1816,869295894763380881),(1817,1288082823701569558),(1819,105563317608481),(1820,810742502202146832),(1821,85772108308513),(1822,9150512885652569923662),(1823,1117012566838542363),(1824,83572548182049),(1825,207260089499662),(1826,132503634829478),(1827,8486186877131357364311),(1828,106114483200145),(1830,8043649714780571410522),(1831,34759975017706603835293718),(1832,132506654924967),(1833,119310837670039),(1834,981886983817609243),(1835,8966090515552203628697),(1836,10552519480646496944150),(1837,66196326490279354777616518),(1838,8855401009271242760281),(1839,940906973449409311594649436220),(1840,126458871267424),(1841,1085494516273045679),(1842,132506654818487),(1843,9297861642867312123931),(1844,981868291314892833),(1845,139103322202272),(1846,1134992876326101017),(1848,9150454359204419666040),(1849,8929093430319905046642),(1850,8412728727934975811729),(1853,16643981425),(1854,16644964472),(1855,15503655095),(1856,136354877866091),(1858,16913318012),(1860,106115221528733),(1861,1414199006430904349),(1862,1089956881932107809),(1863,138554572914812)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32764a285fd1299 0x389a674c5250e99 0x34160cf880902be 0x238a3c8c10d0f21) (w 0x343e26184cb097a 0x1e4606487910fb9 0x28625b5cb6b0fb9 0x286622183f9184a)) (q (w 0x1d9c39389790c1d 0x18344bd460f8eda 0x183e307856d0c22 0x36c0f4811d0665) (w 0x388208ecb6b1bda 0x6ac45b497b8356 0x34ce0d588c29a23 0x4f26abc1ab1061))) (q (q (w 0x3412541c1411506 0x10c0534d058356 0x6402a8c469c43 0x26944b9850f0cde) (w 0xd4c36f89d712f2 0x1db43b1876706aa 0xc1c0ac85690366 0x1444311859e988f)) (q (w 0x8b41fc83bf0682 0x2f741348443088a 0x1e5435c89d70ee6 0x167e03f866f0f3e) (w 0x1db432086cb0245 0xe422b856d130a 0x1af436186b10102 0x1b9c1d887350e82)))) (q (q (q (w 0x167c2da85b30e5e 0x5644d289730032 0x311c28f8521060e 0xef460d85588073) (w 0xcca091ca4d1302 0x3540fd82c1026a 0x11e42e38c1b05da 0x366a22bc10f052e)) (q (w 0x23122acc6390d02 0x18aa2cfc8c30bfa 0x1cd435881d503ae 0x87408080fd0782) (w 0x23aa0ebc461104a 0x23b21e0c8ed0bfa 0x16ce2fe86011492 0x250c2ff8dbf11d5))) (q (q (w 0x16ce03a82390b66 0x9a22dac06d1825 0x166c4a146238116 0x1ec42ea821d0c4a) (w 0x15a43b1876513fa 0x1fc4291863d08c2 0x35fa2eacd7f1d0a 0x1dfa2eac5d50996)) (q (w 0x175235ec7370bfa 0x148c64f46e78d0a 0xc52397ce850fe2 0x4740878bf103f6) (w 0x288c0b980750dce 0x16ce48886890b66 0x1fda373c3051975 0x119425e8c471302))))) (q (q (q (q (w 0x21240ac89d908b2 0x119646c8931125e 0x17f43008bf911d9 0x17fc5fc88ea8e6f) (w 0x1cde03a87371286 0x2f5a3a0ca1d0779 0x93c32c81d30ba6 0x1a6452e8dfb060a)) (q (w 0x1ae43d389790726 0x1d9c43b83590e4e 0x15a42cf876d0eca 0xb342658e850a46) (w 0x25b42fe87f68cb3 0xf0c20181d68ee7 0xd645dd41d788c2 0x75a43bce850c7a))) (q (q (w 0x100c35241d79bf6 0x10241e181d7108a 0xefc00f83df141e 0x37ec2308825043a) (w 0x27dc3b1856d015e 0x259c50b878712f2 0x1fc4d186d90db6 0x276450c851f0a42)) (q (w 0x2364476801f82b2 0x132c51185fd0c02 0x118439b86bd1aea 0x23aa0ebc5b311c6) (w 0x235c4a185ff003e 0x1fc435e846103ae 0x132c51187371aea 0x2ac200fc5b311c6)))) (q (q (q (w 0x19a4336859505de 0x1d8c3b387b112f2 0x22cc291863d0ad2 0x167a0ebc8a9115e) (w 0x43c0b981d710ee 0xee43a041d78fe2 0x1fdc5d680388787 0xf0c23281230a4a)) (q (w 0x24c446c88ed18ba 0x17f43008849125e 0x167c08780af0c0a 0x32fc4ed403982e6) (w 0x128406a828d1b0a 0xf0c1de8471097a 0x250c2ff88eb18ba 0x35d43f88039125a))) (q (q (w 0x288c2d981d71926 0x1d439b811d021e 0x29a201cc01f02e6 0x167c291863d06b2) (w 0x48e17781731d0a 0xe4c39087a70c65 0x23244ae852306b2 0xbbc51181730246)) (q (w 0xc3c1a18d848247 0x35d40918c930ee6 0x31ec6ae81fb0b02 0x137468784bf01a6) (w 0x47408780390986 0x16cc2b18173003e 0x7e51180750e6e 0x268c5ae807f182d)))))) (q (q (q (q (q (w 0x1db43b186df13ae 0x180429188b70ad2 0x276201cc8c3119a 0xd640ad8bbb1a2e) (w 0x15fc74286591c3a 0x238c2fe81238c3e 0x35d435e82970072 0x7c34085b30e6e)) (q (w 0x8c419f41d782e6 0x196409186b902b6 0x148c1ac85690eda 0xa5c01c81d71296) (w 0x187c0b988e30d7a 0x1cdc00f8d750d02 0x115c08e40398b66 0x238c26580388247))) (q (q (w 0x1cdc03a801f0246 0x1a8a00fc5b302e6 0xe614f82bd0572 0x2442091c1fb04c9) (w 0x2724742401f803e 0x1a2c00f415b8fe2 0xa7e0698b4e83af 0x17f43008bd111d9)) (q (w 0x17fc5e888ea857b 0xa7c6f682bd1286 0x9740c5429f8a36 0x35b415ec61904be) (w 0x23b472d80df15be 0xd0e2fe86010fee 0x37c56f82bd001d 0x1fd42ff88eb1cb6)))) (q (q (q (w 0xa7c1a1892d1286 0xbbc1838d8d13b6 0x56c4f6851d0a72 0x167c6ba87f106b2) (w 0x288c00f81d700ea 0x2fda14fce8502e6 0x43418a42bd80ce 0x1e1408e858d0ee6)) (q (w 0x130c26584dd11c6 0x158c0b98075053e 0x1a0c0eb801f1446 0x7e00f8687003e) (w 0x3a142cf836b1b19 0x5cc0b18c9502b6 0x1754488415b803e 0xbbc397891083af))) (q (q (w 0x56c0eb811d0402 0x2c68e411d82e6 0x80603a801f02b7 0x8040eb87910979) (w 0x137426584c3003e 0x56c5b541d7823a 0x13740eb80d10906 0x1a3403a801f023a)) (q (w 0x59c0b486bc823b 0x75e5cd807482d3 0xa7e005820180d2 0x363431e8a371095) (w 0x1fc47428d750b3e 0x5a414f86bd02c2 0x73417780ee862b 0xd6429c862314d2))))) (q (q (q (q (w 0x36343b980750c7a 0x1fc47428d750b3e 0x13742b1806902ca 0x130c0b984cb11c6) (w 0x132c47187850d7a 0x4740b483150986 0x30ca077c01f02e6 0x90c143411d80fe)) (q (w 0xc5634280ee82d3 0xc5400f820102dd 0xc5613480748403 0xd0e4618601116d) (w 0x102422bcc670c35 0xbb2232ca230bde 0x34423284c117d6 0x288c10080cf0192))) (q (q (w 0x3be0778683003e 0x80635e8b150bdd 0x26cc1da83b91001 0x324068863905d2) (w 0x288c3408201019e 0x7e2bf80ef003e 0x146a077c5591ab9 0x5cc2cf4201880e)) (q (w 0xf6a00fc01f0356 0x24c13444658086 0x118e231870e8943 0x2b122acc01f1bdd) (w 0x80c6e04595880e 0x17560d187e88b67 0x13cc6698caf0b91 0x19c22244f3837e)))) (q (q (q (w 0x2adc6528ab48b93 0x138427387408c67 0x139e2fa861889c3 0x312232ccc5116bd) (w 0xf3c5898c3703be 0x1cbe3d48bfc8e1f 0x2b0a39bca651541 0x4a40894741880e)) (q (w 0x1e1600284108ee7 0x1e460ec80db0b99 0x20061b5863d14d1 0x29a2425c36b155d) (w 0x19fc33c82ef0c76 0x22b442588b290ef 0x15ca425c8071156 0x7dc62748a989d6))) (q (q (w 0x2de42378b6291d7 0x128c31c446f89d2 0x298c53644a3892e 0xef24a5c3a30742) (w 0xd8c40f496d926a 0x29762ff88aa930b 0x2a2c43e4a65913a 0x23d4663891a9517)) (q (w 0x2d2430c4ab192a6 0x12e42c08ce6956b 0x186c55a8561092e 0x399c48d4ab58d02) (w 0x2d262ff88b6956f 0x17ec4a64b4f918a 0xe4a5b1cdbd16bf 0x2dae19f87110e3e))))))) (q (q (q (q (q (q (w 0x2de62868e5f1225 0x2eee3d38a171562 0x1d25e8cc7f186d 0x2f443448beb9c8a) (w 0x2d8c44e4bf78c36 0x1d1410b86e497fb 0x2fbc15882430b12 0xe4c34b848908d2)) (q (w 0x2fc0ea8ab108d3 0x2eec38f833d067e 0x259c3898a170f4e 0x28dc6b88d730db2) (w 0x1a043448bfd0c3e 0xac01384be8dcb 0x254c2ff88f48057 0x23342f08c988e8b))) (q (q (w 0x202445d88c5116e 0x331c40c4c13918e 0xcfc1b1880d1022 0x396436c8713142e) (w 0x3c41168c379ae2 0x76423c84bd04d2 0x1d40cb826b19b2 0x11a2623c6811d1e)) (q (w 0x2eec19e81d3017e 0x1e9c3898a37067e 0x11a636c89670e3e 0x373a628cd711ae6) (w 0x314455b8ab10eae 0xac04d81c71826 0x187c2548c4700fe 0x2ff434481970d02)))) (q (q (q (w 0x2ac6344851d17ee 0x1c4c19f822d0629 0x2ad403a4ab78db2 0x8b43c08560956b) (w 0x12fc3b9867c97ef 0x1d5459e83d90c5e 0x1a046578ab50ee7 0x2ad6558800b000a)) (q (w 0xe4c70b80851bd5 0x12f422c8bbb0e42 0x35c455b8e5901e2 0x2eec3904c47946e) (w 0x123c596839308b2 0x28dc3728c470386 0x35c40cb86810952 0x2eec2868a92988f))) (q (q (w 0x1e945bc4a93942e 0xcfc38b87110eb6 0x203404287b496f3 0x1b646b98b7906c6) (w 0x15843c0822d1526 0x71c5968459092e 0x14746238b4f038a 0x2c0cb86890d02)) (q (w 0x116459647819ae2 0x2d3c36c81c51526 0x1e0403f86e51ae6 0x1a0428e84a91ae2) (w 0x1a043a2800b032e 0x31fc54c8b788dcb 0x3c425e84bf08b2 0x35c455b8e5900ea))))) (q (q (q (q (w 0x2fdc5bc4781946e 0x21da549c459092e 0x1a0428e8a370f02 0x1d23c0c6e5032e) (w 0x12fc33c8c7f19ce 0x71459681130c5e 0x1e0254cc00b000a 0x2a646098c5100fe)) (q (w 0x1a0430f851d0952 0x1a0474786e5032e 0x1a245588ab517fa 0x18dc2c082ec8dcb) (w 0x21023c0c4bd097e 0x4443bf88391726 0x33641764a9981e2 0x12f450986371563))) (q (q (w 0x172a509cc1b1532 0x8b403a858d13d6 0x284c3c080f1186e 0x7c400649eb832e) (w 0x186c2378bf30b8a 0x2e4c48d446f9a2a 0x27ac078895311ea 0x32bc30d846f0f02)) (q (w 0x65c3728a130d02 0x2a4c25e49eb8a3a 0x1fc2348e5901e2 0x14742548a3718a2) (w 0x35c434486810c3e 0x2dd431884f288d3 0x11a460981730c5a 0x14740cb8a130d02)))) (q (q (q (w 0x18dc50483d888d3 0x3c425e84bf00ea 0x23d448d83ff15c2 0x144f5846912a6) (w 0x1a04657851d1426 0x1e021ecc6e5032e 0x44455844699b76 0x11bc59e882d0c6e)) (q (w 0x65c30d84690eaa 0x5ca234c6891836 0x178444c86931ac6 0x1e9423488ad1096) (w 0x2bfc3ae89d70dbe 0x22ac4598807029a 0x1b941ec88a1113a 0x1a0465786890a3a))) (q (q (w 0x69c0ce87b487b3 0x2d8c6de88ec88d3 0x13ce2ff881888df 0xf642bb45e1901a) (w 0x33640138b5a87b3 0x315425c84790226 0x345430d8acb07da 0x18b62bb83d90372)) (q (w 0x1fa413b82f70e51 0x384c47787c3116e 0x6f428e8b631102 0x18b41ec81bf0372) (w 0x18b634087450aee 0x2992318c5ff1139 0x263a316c6890c5a 0x17ba31bc9730eae)))))) (q (q (q (q (q (w 0x345430d8acb0b76 0x1ed62fb89308dcb 0x1ca2425cad712da 0x22dc3f48277060e) (w 0x384c47787c311e6 0x25341ac85e49263 0x212449788c512a2 0xea41ff87a70e3e)) (q (w 0x18dc57086d912ce 0xd6455745e592e6 0x2dcc3e787d10f7e 0x1d744eb86df0f4a) (w 0x3c425e8459131e 0x244a2f2c1590bca 0x24c42f2896d9b52 0x1ca4177873a8bcb))) (q (q (w 0x1f0c45b835904ee 0x1ca670988ef11ca 0x25343e782771b4d 0x259c1ff871f118a) (w 0x3c4177897315c2 0x315239dc4bd19f6 0x18bc31b867901e2 0x25b4340873b08b2)) (q (w 0x212c1ee85e50e52 0x65c0df81b9037a 0x18b42a9854f0a3a 0x1d142bb83d90dca) (w 0xf663448a650d02 0xf7624b89ad0ab5 0x21dc2a7c75519be 0x1fa41ac81b311e6)))) (q (q (q (w 0x1a0428e88e7116e 0xd640d945e587b2 0x248446289510fee 0xd6456386ba8c5b) (w 0xd643d28b988d77 0x139e5bd84e68dcb 0x2d7235dc3ff0d75 0x1b945b589d70bba)) (q (w 0x23940ac88ed1c2e 0x1d542f7472986b2 0x1ca628e87290e77 0x43472b831d0f01) (w 0x1ca639488b68f03 0x5645b989670dc9 0x1b962ff88c50f9e 0x1b94425c5ff1225))) (q (q (w 0x186c3c086e58e52 0xf640e781970a3a 0x1d5422c8cde90ef 0x239428e8df10c6e) (w 0x18bc5ba81729263 0x3c407a84bd1102 0x1a2447387e91262 0x24c6340861b07b2)) (q (w 0x24843f78d79084d 0x179c3e74427910e 0x11343b686df0bfe 0x153a213c84b084e) (w 0x153e340861b07b2 0x24c42a78173084d 0x14740cb8877036e 0x109e34083d90aba))))) (q (q (q (q (w 0x153e4d3851d0dc9 0x1e042f3c5ff0c59 0x3424b81f08c5b 0x1d542e28bf319be) (w 0x1e042f2c5e50c5a 0x14744d3854f1426 0x153e1ec8d150c36 0x18b67208d930fdd)) (q (w 0x153a372cd951239 0xf642ae842709ce 0x109e34087450d02 0x14015823f0629) (w 0x11e424b877303e2 0x179c3aa85c319be 0x1574344851d036a 0x186c1ec8729084e))) (q (q (w 0x124053454f8d02 0x368c701816f00c6 0x10ac19682c1057e 0x125c317855b0cfa) (w 0x1d542e28cdf08f2 0x1574344851d0bce 0x186c1ec8729084e 0x992024c54f0d02)) (q (w 0x8b403a862317a2 0x25441ac82f916d6 0x5642ff888f118a 0x1aec487454f9096) (w 0x19f41918c851ada 0x116424b862f03e2 0x153c3aa85c519be 0x147430d87290092)))) (q (q (q (w 0x34444734049884e 0x156e0d588c48a9f 0x6ac45d45e79242 0x18be2ff85e68c47) (w 0xf6402486bb8a9e 0x14742f28a128093 0x12468a861b0f02 0x68c3f745e587b2)) (q (w 0x1dce71b8729917a 0xf6430d87810bca 0x6ec27340498092 0xf7425e44e78d02) (w 0xffc0d58ae101e2 0x254c47a891b119a 0x109c27380491252 0x1a041ec855d0a3a))) (q (q (w 0x1263448a6508de 0x1f921ecc19d1021 0x1f621eec8090332 0xd8c25d44278346) (w 0x11ba25dc3ff029e 0x26d2024c049035a 0xbf461d44e7810a 0x367407a896a8bcb)) (q (w 0x212e2ff88c48f03 0x242a43bcd891225 0xc7469d46238c46 0x24c60df84de921f) (w 0x39246378b9710b1 0x109e0ce842690b3 0x1f0e45b81a70f85 0x25ec45e819d1025)))))))) (q (q (q (q (q (q (q (w 0x239c2ff892092d7 0x27d64fa818e93d7 0x284e06f8107027d 0x15da549c08b1aad) (w 0x65c1d04a99838e 0x26764ce88c6955f 0xf72558c48f072d 0x34dc47a43dd884e)) (q (w 0x2ade56c880c956b 0x2adc1ff8ad91031 0x81c5a543ff8a16 0x57c0ed8b9a956f) (w 0x13ac2bb4aff82c6 0x2d2e0fe8dc6967b 0xf561ea82070b5d 0x221a5b1c1ab124d))) (q (q (w 0x289c1744b6b8356 0x2aa655488f2944f 0x23cc5bcc5ff12a1 0x348c54a88349727) (w 0x2b2c69e8644906b 0xcf454a87189733 0x10e42188b40952b 0x64421a856a8863)) (q (w 0x1d744eb86df0ec6 0xb62218c4310a1e 0x1b7c386819304c6 0x328408781da84c7) (w 0x9ec53b4b4185da 0x81462182ed05de 0x2eee0138c9694ef 0x186459f84251045)))) (q (q (q (w 0x2f460fb8d0a9047 0xc9c40185c50f45 0x1e8e35081ed0b8a 0x13a46058d150b29) (w 0x200e51386388b2b 0x1d24fcc9f90961 0xa4106426784ce 0x2b342b84a2784d2)) (q (w 0x307c3aa8bf78b2a 0xc9c1908c7c97fb 0x9946ec82689827 0x63c4b98d8a986f) (w 0x31460428192988f 0x351a62ac40713c5 0x31765ab8dfd0586 0x2e62633c0730309))) (q (q (w 0xb0c1964b998a8a 0x268c4b48be88587 0x321638f8bee865b 0x32561c982ef1cfd) (w 0xf5a64bcccb0ae1 0x64264ccab70afa 0x327e0a581af12d2 0x328648b868b115d)) (q (w 0x3572652c1ad0aed 0x43c5254caf851a 0x21ae088886a9497 0x355265dc14b0321) (w 0x2f43954cc78526 0x2cc39540bd890e 0x11dc58744878922 0x1cae12e81888923))))) (q (q (q (q (w 0x3cc08f80b3031d 0xc9418f8c788167 0x20745bd83a319bf 0x6ac4648197033e) (w 0x34440d287fa9a23 0x345e0d685749a23 0xfcc05681810741 0x2b145618b6d0aea)) (q (w 0x24945c081971532 0x1f4a0c0c9391a22 0x3a343fd81810342 0xfce4d68af68303) (w 0x1f4a54cc1970745 0xdfc40e819b015a 0x65c09d83a104b6 0x2d640c08a9919be))) (q (q (w 0x23220c0cd11124a 0x2db63e98181034e 0x207268ec08d1c15 0x249449c819d1ac2) (w 0x2db40c088c91a22 0x344617c889296db 0x23245b681a30ff5 0x1ad46cb41818302)) (q (w 0x8441b24b6d8db6 0x348e41288ba86cb 0x1f9269bc08b1bb5 0x9842224d3b8342) (w 0x331e1bc8cc69a8f 0x356431e89ff159d 0x356610285ae9aab 0x2b3a018c0310889)))) (q (q (q (w 0x27e40ca4acf8c7a 0xa040a58b1a9abb 0x35ce1408b1a9ac7 0x8726bcc9f3095d) (w 0x11842884d898e9e 0x1cde39b8c4a9b17 0x2dda6c9c7570a21 0x31945824b778b6a)) (q (w 0xcac1918d6e98cb 0x369e61b80749b37 0x28ba513ca2704c9 0x1d5430d85eb0b86) (w 0x1d7c29e4a2f8c32 0x28cc03a453d89a2 0x36a610280748ebf 0x2c542da809500dd))) (q (q (w 0x25403a406f881a 0x36ee34288ac962b 0x138c63487851815 0x92419f4785960a) (w 0x123c545424984a2 0x2a2e4e0807484a3 0x1714327857d16a1 0x5646c989a28c9f)) (q (w 0x185434d86789817 0x34542f68b868c2b 0x17b630c86150b8a 0x2faa5c3c4610a19) (w 0xc442e2820d0d0a 0x18542f686550cfa 0x1d543418a2f0df6 0x247c2fe89208bdb)))))) (q (q (q (q (q (w 0x396462388a08c2b 0x1fbc15d8780945f 0x17ba5f5c8bd110e 0x1e02634c7550bda) (w 0x27bc6cb47818346 0x371e70b88b69b83 0x2aaa5cec4d31739 0x33f41194aab85fa)) (q (w 0x16c20b8cfd880a 0xcf44c78511048a 0x1e2c35c875b0682 0x373e0ac862b0f1a) (w 0x20326ecc1a315b9 0x53467b4df1833a 0x382e62180749c07 0x2aa709c3731771))) (q (q (w 0x34e2713c08f0076 0x6643f54e358c96 0x22e2720c80f064a 0x65c5694dcd9b9a) (w 0xe8c1b98e409c97 0x13d4725883d0742 0x2192720c19711c6 0x39046e64e57811e)) (q (w 0xedc56585749b9b 0x2c8e1928b229c83 0x238c6db8e2700e9 0x38561bc8e149cb3) (w 0x396272dc8fd1ac1 0x32cc39a4e5f836a 0xa2426c84d50c7a 0x147437f85690ad6)))) (q (q (q (w 0x61c1b686ab0d66 0xe4c1a882a70496 0x2bc3d3871f0ec6 0x290408d86d912ce) (w 0x9c483819315de 0x4fc177832b01e2 0x234441d88fb028e 0x5c419a88831b9a)) (q (w 0x13459188b9041e 0x22c432420f80fe 0x83c06f80db0657 0x396c47c80411cbe) (w 0x1402107ce57036a 0x89c1f8813d01d6 0x140603c80ac86db 0xdb433780f11c85))) (q (q (w 0x241c503861b0b62 0x373447e850109ee 0x2c8c0208e5b036a 0x83c261807f009a) (w 0x281c6e6860e86db 0x23f403c84f7120e 0x2c8c45c8e5b11f2 0x240c10784c3009a)) (q (w 0x1040da80ad06da 0x83e02081b50156 0x3a40c385f51b55 0x1a146ed8901107a) (w 0x3964026820f1c2a 0x9e21b6c865036a 0x1b8c39986fd089e 0xb64125821103c6))))) (q (q (q (q (w 0x136426a83970726 0x241c50385690ad6 0xe841518d031172 0x10ac03b80a3107a) (w 0x1d8c0c381830a3a 0x259c06f86b50e3e 0x64c6db811b0db6 0x20ec47d80f1004e)) (q (w 0x220c04e8dcd11a2 0x385472d88f9036a 0xdb403f804d041e 0x1bf43078278889f) (w 0x19bc125821b0dc6 0x1c9c4bc83970726 0x22e42b4876d0ece 0xc7c26182ef120e))) (q (q (w 0x4fc09e82a31a06 0x10ac03b80a3107a 0x23ec0c381830a3a 0x6d404e8dcd1076) (w 0x83c70a8e5b11f2 0x28e227836d009a 0x37c72b832b1395 0x28e1b68e5f0146)) (q (w 0x20f2107c2bf108d 0x19fa195c36f06e2 0xb62161c6790586 0x101c61a436d97ba) (w 0xa72227c443088a 0x13ec595450181a6 0x211e50d89e90cf3 0x3692591c6850099)))) (q (q (q (w 0x5240c84b2b840e 0x2f344f44bdd9b9a 0x2e9e10d8ba6986b 0x37544818755120d) (w 0x9ec6db834e9967 0xe4c16a880f06a2 0x1e7c393870d15e2 0x13445c8a070cd6)) (q (w 0x340e33288831b9a 0xb5413d8bdd069d 0x9940fb826900fe 0x19ac3cf86df0e1a) (w 0x340c195839d05de 0x9a401489091106 0x2be4026826503ee 0xcae6ea8903185a))) (q (q (w 0x22e4503897d15e1 0x380a4bec6651b9a 0x1fac3cf8bdd8dbe 0xe74177831f0cd6) (w 0x32223f5c88312fa 0xbbc47c8cdd0a46 0x2b4c5cb839d037e 0x1c6a4bec6651b9a)) (q (w 0x32242b584d909aa 0x6e4720471b8a46 0x78c38d88f91a07 0x23ec05187c5197a) (w 0x220c6e688d11076 0xdb40c940a391fa 0xe4c1b480a31b1e 0x1c9c36f870d139e))))))) (q (q (q (q (q (q (w 0x281c335879f0f3a 0x1fac407897d1172 0x3734345834711ee 0x16c448486651106) (w 0x2a7441e82a30c36 0x13411a8dd51206 0x2c8c6598d2d0656 0x143a051c8651afe)) (q (w 0x31d20f1c6990ba2 0x1a24051432b952e 0xc7c1ce404d809a 0xde41bb8c7c8147) (w 0x35a43338c4a86db 0x1d74386810318d6 0x11843ac878913ee 0x131426487348e37))) (q (q (w 0x1fae3ca8afc8eb3 0x4c12582b314f5 0xe5c059811f0432 0x283a10cc1930242) (w 0x2afa125c45108a6 0xace221844507d6 0x29401181370089 0xfdc2d68445043e)) (q (w 0x16fc1e485770cfe 0x67442b402389f2 0x2960ce881a808b 0x1d82228c2051445) (w 0x11ba41dc15f02c6 0x114411c826d012a 0x9ac04b846e907b 0x20f4149876108a2)))) (q (q (q (w 0xc3c18c8e18907b 0x114441e82ec90cb 0x86610c839285db 0xefc48184d30dad) (w 0x32342d6807f1682 0x68c6738a2304d6 0x38641898227118e 0x1fe417682df05c2)) (q (w 0x288a189c95710ca 0xbb417086891a52 0x3862189c31303da 0xc4e18983110636) (w 0x8d417682e104c9 0x28cc51143138626 0x2542ff88ee8b5b 0xc4c6ad87610b5a))) (q (q (w 0x16b64a682ed1776 0xd1441ec45105cd 0x30f22d6c3130b5a 0xbb411c831304c2) (w 0xbb622885ad04d6 0x44608781110ec1 0xc4e47785ff1299 0x22ea228c461138d)) (q (w 0xacc2bb43d987b2 0x21962ba80930b5b 0x220e4a9852f1031 0x23de40c819d1189) (w 0x23e610e8dff095d 0x23ee45882f91131 0x181a432c86500e9 0x22b247ec8930302))))) (q (q (q (q (w 0x22f24bec91502b2 0x301419d49c79c6e 0x380a503c7130f4e 0x27747454afd97a6) (w 0x2eee1408d991647 0x12bc5e9c9f31ad1 0x2fa261ec0f9180b 0x1042646cd6913de)) (q (w 0x12142354cb38d06 0x12ba235c4af0962 0x314c482443b8876 0xcdc1c944858206) (w 0x846108821705aa 0x330219bc5f7129d 0x28342564cc1836a 0xbdc07a8a40941b))) (q (q (w 0xbdc0d184809a53 0x36ae0af81829a5b 0x36de08189f90c0d 0x375611c82e304c9) (w 0xb8c03a834b04d9 0x21ca16fc2df1a32 0xb7c0ee42e385da 0x21ce69188b885bf)) (q (w 0xb7a68cce5d1245 0x22f216fc0751baa 0x12d41ed4c6d98da 0xc6c2e287de896b) (w 0xbac6a0864c8b8b 0xa54427831b0b8a 0x18a2145c2df0516 0x32ec41042958c7a)))) (q (q (q (w 0x282403a45c59166 0xc443298dc88c53 0x194c4018bf28c9b 0x200a147c311051e) (w 0x71c1d146538ce2 0x2fce07c84ae9007 0x1dc463e4d23899a 0xc5c37b8a228ee3)) (q (w 0x2c8c5834d4182e6 0x35066a080749647 0x39ac2ba886f13d1 0x33e2437cd150aee) (w 0x1e9c19e898f0c42 0x56436c8713142e 0xf0267cc5231346 0x1d40b983170dee))) (q (q (w 0x375618b81728783 0x72a683cce51a0d 0x2dd409584b51a3e 0xdec10182e90b86) (w 0x267c574820f058e 0x375437b83a3073a 0x33ac63e420382e6 0x37541ce8d150406)) (q (w 0x7b40f587708407 0x1dc2101cd150406 0x1a32107cd1503da 0x344c5fe8b750ca6) (w 0x31f457482c70afe 0x186412e820f1a0e 0xe7437b82030c36 0x1d468a83c11baa)))))) (q (q (q (q (q (w 0x83e34282039a82 0x1d4600828b1079 0x83c0b9831714aa 0xb7c175420f8406) (w 0xb7e18b8cd30517 0x3432174c6890405 0xba431f8d4506de 0x295416f8ccf005a)) (q (w 0x5cc1078203062e 0x80e11c8074805b 0xb9a107c4cb0ad1 0x25c03a428b8516) (w 0xba62c78dd285bf 0x1efa1e0c3250735 0x12d623488090336 0x2b7a1e0c1c10781))) (q (q (w 0x14bc25d45c3861e 0x18fe0e188648977 0x8aa329c1a31a51 0x74c5eb422b966a) (w 0x267e0ce8c9e90cb 0x2f252ac585174d 0x12a447c40bd8752 0x118e1d4846291f3)) (q (w 0x13200fc665003d 0xc7c0044adf968e 0x132c6444b75864a 0x7ee0fd8074974f) (w 0x17ba5ebc5fb1245 0x1d437b802d085e 0x1fba016c173062e 0x29620b9ce3b148a)))) (q (q (q (w 0x1d5c0c84317952e 0x1dc0c547578a1a 0x5ac02e818c948b 0x387c0c3405d82de) (w 0x5040e0804682d7 0x6dc5bd4a978286 0x23940ac889c97fb 0x65c6588e36993f)) (q (w 0x333c6588728999f 0x18c0b74729832e 0x1c005809a82df 0x2d8e5b188ca999f) (w 0x255a47dc8fb10f5 0x334e44888c705f2 0x284a683c2f917d1 0x148c47a4d0d9302))) (q (q (w 0x1db436f84e69a53 0x6944798c9b0faa 0x41c06a44e78ffa 0x201c1b588b29937) (w 0x1740c34a37946e 0x34a669488e480bb 0xefc221807f1ab9 0x27cc2584d41887e)) (q (w 0x9ec5044d4585b6 0x35366a6895c9ba7 0x99a446c1031119 0x12742b74dd583ee) (w 0x65c32589a6893b 0x15c12188648adf 0xaba02bc33d0676 0x172456042af87c6))))) (q (q (q (q (w 0x15bc31645c9878e 0x286c33c8abe8adf 0x36aa560c9750aee 0x2e046804dab81be) (w 0x243e48781c89c2b 0x18e22ebc3630bad 0x306c14b85c70cea 0x11e416e857f01de)) (q (w 0x2f8a077cc1b052e 0x20d22e3c5b9093a 0x177c53946758502 0x20d630d86190b62) (w 0x2eca539c31d1b95 0x288c68a89e90d3a 0x154458285ee9767 0x22aa5d9cbb30a86))) (q (q (w 0x22aa5f1c8ad0bee 0xb0409f4c1b8d0a 0x6741cb4dcb828a 0x39066b88e549c3f) (w 0x390e3e7819b1031 0x22da5cacb95031d 0x37f272ac80d06ae 0x2da45504e5789fa)) (q (w 0x1ad436c87131ad2 0x69c3dd4e598db6 0x69c3e34e5b90fa 0x38144424e5d9176) (w 0x48e09180749c0b 0x397e61986071009 0x3741e2872d0d81 0x48424582a9006e)))) (q (q (q (w 0x1b6c05f86c7023e 0xde26981931742 0x1b6c00b86c70241 0x3d42408193006e) (w 0x296200bc2fd09a6 0x19c38740378986 0xaa637d89e3088a 0x15a21e2c5d5116d)) (q (w 0xe541c9856b055e 0x259c368871f0ec6 0x2f92157c3570db2 0xc84654448b8c3e) (w 0x65c2ba89a68bab 0xafc12e891c8df7 0x2e8658d88868e5b 0x20c25f2c3e7090d))) (q (q (w 0xcfa654c1070216 0x19e45664b7196e2 0x8a611483f48cf3 0xfd646381a70fa1) (w 0x23043df8d031a75 0x1ecc3e58d029a77 0x1f2e69d81a3034e 0x263e230871b131d)) (q (w 0xb469dc5f71189 0x34ee69d88c69ccf 0x1184735c1590a21 0x16ce2d980749cdf) (w 0x1fd273bc02d1062 0x12aa73cc7f70bfa 0xa543eb4e838996 0x1ff214ac7c70faa))))))))) (q (q (q (q (q (q (q (q (w 0x1a242be4e878346 0x3a3e2118b2e9d1b 0x3a464be8dd90ff1 0x3a4e5f4896912e5) (w 0x1d2516c0071459 0x30ac6734bcf979e 0x95411f861b000a 0x3a561ce8cc3144e)) (q (w 0x2306460819d1029 0xf7474bc4eb16b1 0x24c03a4e9992d6 0x25ac31f84b49d37) (w 0x1d274ec8c107ba 0x203440a81971582 0xe344b5842708d2 0x11a65248074884f))) (q (q (w 0x36ca40ac5ff1019 0x17326d9cc57040e 0x83274fc5a9044e 0x960128221003e) (w 0x2d4a110c0931019 0x2d4e3a889fd0e4e 0x1a52750c5f71031 0x1da21c8c3910c26)) (q (w 0x2312305c60b0c22 0x3182308c7cf04ee 0x28a22c5cd430b16 0x82e624820b1832) (w 0x3a309c4e90aed 0x2f6a3b4c37b06fe 0xf5c003802f03fe 0x247a0ffc57d1872)))) (q (q (q (w 0x360461b4bdb9c8e 0x18c6404e4784aa 0x9a4014809b199e 0x7bc11a837104ca) (w 0x28c63e4063805a 0xe72751cd151a72 0x2a741138c37068e 0x186c0168ea59d46)) (q (w 0x38d41d0406380c6 0xca46008ea29c6b 0xcac44a4ea79986 0x365c44388051416) (w 0x13472f86db0d6a 0x4e40fb807f1b86 0x9a461b82ef0252 0xb411a8c0104ca))) (q (q (w 0x6dc0cb861b0b62 0x3a947538d151c6a 0x18e30d802d00c6 0x3a960af834d1735) (w 0x225218bc4dd062d 0x139e3b7870309ce 0x1f742ff87030fd1 0x1a3c27383170fee)) (q (w 0x7dc62444e78a0e 0x17fc026870511ce 0x249407a8d550c7a 0x248444387ef124e) (w 0x316453a4ea78afa 0x34243b389791726 0x130c5894c598d1e 0x18f45d38c89009a))))) (q (q (q (q (w 0x342629183170ff6 0x351e62483cf1a8d 0x351c0268cdd0e99 0x1ff444a895b01ea) (w 0x148c2738c591a12 0xd3c11c857d1d4e 0x344c57486891d4a 0xbbc1138a630662)) (q (w 0xb40e58373073a 0x65c031861b0b62 0x8d460940638d1e 0x16e469c8a27073a) (w 0x345401680631986 0x89c63e40638c36 0x34541d18ad309ea 0x1b6c62d89248397))) (q (q (w 0x249c15d8cf70d12 0xaee40988870fde 0xcac68485ff1c79 0xc5c3fb87d90fba) (w 0x130c5898b9289cf 0x3d423089b1009a 0x207c3b7895b15fa 0xaec27387fd112a)) (q (w 0x304c6898ab70d12 0x65c2d88d15005a 0x18c0e08a471c26 0x186c11381cb05de) (w 0x30da15dc68f0a0e 0xaec11a8a630b72 0x72c03181c1005a 0x24c2f742bb8c36)))) (q (q (q (w 0xe7469c8a9d19e6 0x186c0e580630576 0x88c67340639a2a 0x30dc12a823f1a26) (w 0x139e675839c8577 0x1f8c26180f1152d 0x201c7018a59188e 0x1f76016887b1146)) (q (w 0xcfc11680b704d1 0x1ae44e787dd02b2 0x1a643d787ad0dbe 0x391430c8d870bbe) (w 0x16ec1d1819706a2 0x31f41bd8a5f058a 0xaec54e8d1509ce 0xe7401680630c36))) (q (q (w 0xcaa05bc5070d1e 0x146bd42bb85fa 0x16e47238a27047e 0xe7430d80b71986) (w 0x17ba05bc063005a 0x1f6c61b42c58b72 0x345401685b91826 0x8144a440b7816e)) (q (w 0x932273c5fd04ca 0x1eb60c9818f0106 0x1f523edc1bd1c29 0x1f765b18e871ac2) (w 0x25524d8c5550ae9 0x132c63a4a478bee 0xedc5668574952f 0x2ade68b8576876f)))))) (q (q (q (q (q (w 0x2bf653a8a4910e9 0x83c17c82630ed9 0x41c08289051126 0x1d544ad81b30ff6) (w 0x257448b88c90a46 0x1a1434583511ce6 0x310461680c9069e 0x17dc59589550ea6)) (q (w 0x3c443a8a750fe2 0x309c3b141b3929e 0x98e265820f0eda 0x98c589c75512b5) (w 0x245c6a38523120a 0x2554342895d0d16 0x3c453a87f10bee 0x6040d9894f0afa))) (q (q (w 0x21d20d9cafd10ea 0x39442224c279972 0x1a62136c26d18b3 0x18641b685df1a9a) (w 0x1fc0c986d90f4e 0x17dc616895504da 0xd444ae8a750fe2 0x24e41a786850d16)) (q (w 0x253c078818110ea 0x2bf43a980c91882 0x316e095850284db 0x29bc2b885750772) (w 0x98463086190bea 0x316c2b84c75979a 0xee421185b90aea 0x31d422184110c36)))) (q (q (q (w 0x17dc6a38955179a 0x6cc4928a750fe2 0x8d457e894f0afa 0x1a2c342887504da) (w 0xbf416c41b3984e 0x2bf6078819284db 0x31e42fb8a9d12a9 0x309e43a8235129e)) (q (w 0x316e74589dd1975 0x70c49285390ad5 0x23c421a80850fa6 0x32ec6cc84850ff6) (w 0x1c5c35b89cf160e 0x8b4102833f1126 0x65c43a826904d6 0x20743f8814b06c6))) (q (q (w 0x25520e1c8af12ba 0x1be43be4c75866e 0x1c42e982330bd2 0x5e434c8247009e) (w 0xbf407a80328df3 0x8c44ad87fb0986 0x1fc43aa81c50ae2 0x14ec29c8925129e)) (q (w 0xcdc4aa86f90a3a 0x237442880930fa6 0x1b1c3d386d1126e 0x1b64389833f0db6) (w 0x21d465d83630296 0x207403f802d1126 0xce53a819712ba 0x8cc04e804b0135))))) (q (q (q (q (w 0x23c42fd85ff04f2 0x16e44ad409d8486 0xa1c30d87f105f2 0x1d4c13b80af12aa) (w 0x27404980950fa6 0x85c37186f50dfa 0xe541c98243054a 0x99401480331192)) (q (w 0x1c4c38f833f045a 0x32ec62d86d912ce 0x21440a581c300fe 0xd8c0cb8875126e) (w 0xa64ae88af103a 0x91c027807119f9 0x285c0bc833f0a1e 0x2fca019c6d10e26))) (q (q (w 0xc8c165404f89a6 0x34e4672802880e3 0xe6443a893918f2 0x13743488568813b) (w 0x1fec0df892514fe 0x304c66f83a112b6 0x2074016839d1126 0xd441ac83631192)) (q (w 0x1c4c4bc8763067e 0x24e436c86db12ce 0x7142ba41c390ea 0x90e0df80288467) (w 0x24e42ba8c0d0b59 0x1a3c19a8243048f 0x29d419f87170d6e 0x9e41a883a084f3)))) (q (q (q (w 0x90e34783350486 0x6404080f314f5 0x6440c78ae304de 0x6e40de87fb0fa6) (w 0x24dc46e88510052 0xbe458940f3866a 0x25544a386f71126 0x91c47885fb0c02)) (q (w 0xe4c177821701e6 0x1c5c38886b70e3e 0x23245468359067e 0x3ce34788750486) (w 0x90e6068485031d 0x3d44df8bd113e9 0x2ff417787fb0662 0x70c0f781eb1d12))) (q (q (w 0x224c43a8335181a 0x91e19b8955005a 0x2ff412c89bf0661 0x9e601681ef1d12) (w 0x7f413c81c30485 0x29d4123826b04d2 0x2554016889310ea 0x1adc60641c3866e)) (q (w 0xcfc1c58717153e 0xa41b183a115a6 0x1a3c19a81c3103a 0x256a0e1c7f110ea) (w 0x1fc44df82051a22 0x1ba123c87504b2 0x1be43a823f00be 0x105412785d10ef1))))))) (q (q (q (q (q (q (w 0x148c158856b0d32 0x9e61c982171622 0x91c13c806f122d 0x9ac1348c750c0a) (w 0x1c7c3d28c0d0726 0x1c4435b875b139e 0x2a341ac833f0e2e 0x249453a81c31192)) (q (w 0xcd443a885101e6 0x3ce62c826a80df 0x1fc42f585a51609 0x186c722868314ea) (w 0x257419a88750c32 0x32da037c06f0387 0x309c3f8424783d6 0x256c1918dfc84f3))) (q (q (w 0x158c2618ce30996 0x121615b8a08854b 0x9a429dc07f11f9 0x6dc32546e390ea) (w 0x1bf61028bf08deb 0x1de61358c7f0889 0x10fc38784251301 0x1d4a3becc7f1856)) (q (w 0x237643a87030922 0x31e2478c7790c35 0x2ae408d494795a6 0x339c04a806d040a) (w 0x298253dc7030016 0x60c5ea812b024e 0x37c12a82570316 0x245c53d8753047e)))) (q (q (q (w 0x1bc0a58159103a 0x60449c81b3115e 0x21d453a87f10e06 0x8b44a785f712aa) (w 0x2f542dd861c824f 0x95c0ac818b122e 0x8fc037825504b2 0x8b40c08939115e)) (q (w 0x2414081826284af 0x245c6a3895b0a46 0x1a2c4ae87551126 0x9e414886851412) (w 0x25540c080df04ae 0x49c2be894f0bee 0x29d43f887030ea6 0x40c5ca425790ea))) (q (q (w 0x245c6a3814d120a 0x29d42be818110ea 0x283454b42638fe2 0x23744828103054a) (w 0x116429c895b04c6 0x3544ae87551126 0xa4407086851412 0x17dc4aa818104f2)) (q (w 0x1c0c3a98127129e 0x207443a8a750fe2 0x52c037412784ae 0x95c40e8127115e) (w 0x253c2fb89550302 0x49e53a85b5045a 0x255453a80f310e9 0x95e3f8894f0bee))))) (q (q (q (q (w 0x35642d58aab1125 0x1b5c36d83bf12f2 0x95c03f82610326 0x338c07b875512b6) (w 0x25542be85630302 0x1fc43fd894f0bee 0x351c482425790ea 0x1fc42be812704ae)) (q (w 0x2c4a093c87514ea 0x1b6c35a82d905fa 0xa212bc0f5136a 0x186469c869f0ed2) (w 0x2324177839d0746 0x21d449c8e111b2e 0x1862131c6b512f2 0x1b6c13189050efa))) (q (q (w 0x1c0c3a981f71272 0x16c443a82051126 0x241446e8df884c7 0x60413188fd15fa) (w 0x1fec3aa895b153a 0x1fc0fb889304ae 0x9941028dbf04d2 0x17dc4aa87f110ea)) (q (w 0x27ea12bca75129e 0xefc37184cb0206 0x95c60385a7120a 0x256c13282051126) (w 0x17dc4aa88750eaa 0x15f453a87f1129e 0x2962093c12704af 0x9e448b895d054a)))) (q (q (q (w 0x1bc45781670d0a 0x2e144828257045a 0x224c12189670ec6 0x1d4c06480cf1412) (w 0x60443a815b0e06 0x25543f881270292 0x49e53a894f0bee 0x27dc0adcc25095d)) (q (w 0x92c2b642438db6 0x1c944c689cf0a62 0xcb212bcbef06b2 0x30d42b84263810a) (w 0x31d449c8127124a 0x249449c8c7509c2 0x29d2152c905024e 0x2b0c30c842513c6))) (q (q (w 0x241409389251272 0x187609389250ae2 0x125c25e81b30d19 0x26b40d68645077a) (w 0x249449c861d0a7e 0x31d41528905024e 0xdf40148ad2854b 0x186c29d87788c3b)) (q (w 0x17dc53a896712aa 0xa9443a8d9d0e3e 0x2072371c893129e 0x24e44b38b071a06) (w 0x1df609389250302 0xbe44ad8e57148d 0x1df438f8be905de 0x224c08186e30ff6)))))) (q (q (q (q (q (w 0xa9409389250302 0x291a371c359129e 0x994673823f147e 0x253c43a86e3040a) (w 0xcdc4aa81c3066a 0x1c7c15a86ac8387 0x259c139826f12f2 0x2bbc52087d30db6)) (q (w 0xbe403f80930a76 0x1bf444987790206 0x29242d88753015e 0x24dc428861b0e06) (w 0x70c45781b30302 0x21d4152875512b6 0x6ce4a78a4714ea 0x34e40df861d0139))) (q (q (w 0x21d449c83a3073a 0x328204ec127124a 0x251a0e1c14b029a 0x70c40e81bf16f6) (w 0x7f404e82ef13ea 0x249443a818103ee 0x224c1528103024e 0x70e0d988c9005a)) (q (w 0xe8411f8a9d1ce5 0x253c0df8b7b148e 0x49c49281b31192 0x21d40e18ce704ca) (w 0x1c0437781f8856b 0x1f4c1448021006a 0x71c05f84af0242 0xa8c5698b9d09a6)))) (q (q (q (w 0x31e419a895b0ff6 0x24e411f8c1319be 0x49c49285930302 0x27dc3638ce704ca) (w 0x224c08182d71b2e 0x1fc47e86db0d6a 0xa9401681c304d6 0x21d40d988c9013a)) (q (w 0x16a44f48c96806b 0xa40a5806f1786 0x95411a83a1115e 0x60449c809d006a) (w 0x24940d988c90afa 0x70c132822d024e 0xa615a881d10ea 0x7b40f58279047d))) (q (q (w 0x21d40e18ce704ca 0x2741778028806b 0xa60d988c9006a 0x1fc201ac1c519dd) (w 0x265c45d40298052 0x81430c8e9e80df 0xb442f857d0dee 0x19942fb89c2813b)) (q (w 0x164c166809d017f 0x342c016857d118a 0x276016885f040a 0x23142c982cd017d) (w 0x314205fc02d0afa 0xd2c04e41278342 0x134c03788cc813b 0x232c3f286850d16))))) (q (q (q (q (w 0x2d04188830f1172 0xbbc0168239190e 0x79c0828ac880df 0x339c0c0c02d047e) (w 0x357c01787a900de 0x35641df809d1412 0x217c10280290afa 0x231a037c0bf005a)) (q (w 0x1bc132409d8bee 0x1be016885f040a 0x134c3378a31095d 0x399c46387551196) (w 0x64c36d897913ee 0x41417787e50342 0x28246af88b901e2 0x254418829701de))) (q (q (w 0x1bc016885f012e 0x9ac01687bf169e 0x377c016885f040a 0x2fe016885f040a) (w 0x8141358093169d 0x2fe016885f017e 0x101c2fb8df90ff1 0x2b0c3fb8e7913c6)) (q (w 0x2acc0d9c7f30fd2 0x8e634380288387 0x9e61a8863b0d45 0x1f62152cac71665) (w 0x1a2401442b5837e 0x128e2bf84a2866f 0x377429dc3cf0551 0x357a0e1c1c31cf2)))) (q (q (q (w 0x17dc3fb461d84f6 0x1b1e2aa85728d0f 0x2fa2343c6870ff1 0xcea371c35910a6) (w 0x1c3435c8c4f1afa 0x148450746ef8502 0x6a449346fd8a3e 0x150c63247018faa)) (q (w 0x1fb426989188a87 0x1d4e25784b108c2 0x1df63f780f91a4d 0x1a8a3d4c1bf1031) (w 0x3d40e147d38bd6 0x15dc27e8aac8fe3 0x1fee07a87e28fe7 0x102240ece59031d))) (q (q (w 0xa21f6c5cb07da 0x9fc19e46818d02 0x35dc0ca427f86b6 0xd6e08181591c36) (w 0x186a3f8c7f11b05 0x2b043ea41cb8396 0x67c0cd87fd124e 0x207c49e81970332)) (q (w 0x362c1fc8d4090a3 0x285c19b846110a7 0x22540818b470db2 0x25245c28a09120e) (w 0x59c48c88510d52 0x52406480cf02be 0x352c5c88ad890bf 0x1a14345895f1232)))))))) (q (q (q (q (q (q (w 0x99440f81f705b6 0x1ad4344802906da 0x1b6436d8a170f4e 0x24f444a8269164e) (w 0x139c4a8487586a2 0x22be5198dee9127 0xd3a43ac89310e9 0x25c3b7885f0526)) (q (w 0x224e43a88af012a 0x1b6c35a8de105b5 0x224c44a8269164e 0x21d643a834f04f6) (w 0xc604b80311b49 0x21d643a885f1735 0x7f4111861b1445 0x40c43a489384ca))) (q (q (w 0xf3c1bb890710a2 0x224c54f84451a4a 0x40c6fc8906915f 0x17dc0d3895710ea) (w 0x225445780930faa 0x39c41a288cb1abe 0x25244a8868b1126 0x1f7442848af8d52)) (q (w 0x40c4658875034e 0x2c3c69289071802 0x225462080d30522 0x25244578d5b069e) (w 0x1c449893d0d52 0x241a354c85f0016 0x65c03f8b0f18ee 0xcc471a8269144e)))) (q (q (q (w 0x34c1488895065e 0x24f413d82931882 0x1f76177800b000e 0x39c415f84e7065d) (w 0x224c35487dd069e 0x1dba197c95110be 0xc61978dbf0062 0x7d607d86b103e9)) (q (w 0xb9418c830f1add 0x3dc44a87fd0526 0xa4e078893d0206 0xa4c4838c491d01) (w 0x8d404a80970ede 0x2544344857d04c2 0x255a149cb930062 0x17f42fb8949153a))) (q (q (w 0x118464784b085cb 0x1a2c62489071232 0x25442fe89490052 0xc413086890afa) (w 0xa4c59386db13ee 0x32945fd42939726 0xa4c0cb88510e02 0xb946b785f712ae)) (q (w 0x24c04a80970ede 0x2e4c018823512a2 0x32b45fd4293927a 0x57c1bb80e50306) (w 0x38d458542e583de 0x7cc0cb82e5096a 0xc3e2a8854283e7 0xb2e09c865b0595))))) (q (q (q (q (w 0x12d446081971ce9 0x18fc5a7431987ba 0x25ac1ee84b51182 0x139e6f888b6865f) (w 0x196e0ce8ea10149 0xfcc5ac432f865e 0xcbc1ee88c11436 0x181a197c4b512d6)) (q (w 0x1d8c36f89fd0876 0x78a1f9c1030eda 0x5ca0f1ca170f4e 0x10ee0cb89c716f6) (w 0x1a263e681a71185 0x1eca354ce91118d 0x34d2380c1a70346 0xd6419e47b388c2))) (q (q (w 0xbc402b433d82b2 0xd0202bc2170502 0x18e40144217942a 0x198630f86608c73) (w 0xa722bec61f0af9 0x11d4014429d8c3e 0x11ee30f847a88eb 0x120a23fc61f08fd)) (q (w 0x11e401444838c3e 0x1a3630f868c88f3 0xa6a32ec61f0cb9 0x1944014429b8c3e) (w 0xa5e14b80288ca3 0x462322c61f0c89 0x187c3dc41198c3e 0x1f7630f8d488f73)))) (q (q (q (w 0x33c23fec9410051 0x187c4c948518c3e 0x197e30f865e90bf 0x276a43ac61f15b5) (w 0x187c63d48938c3e 0xe630f8038915f 0xa2397c61f0e5d 0x187c5e340498092)) (q (w 0x230630f8aa89173 0x31723d1c61f0f45 0x190c01448c38c3e 0x232630f8c988c87) (w 0x1f7a326c64d0051 0x187c54847df8c3e 0xa3e147802891bb 0xa216ec2dd0051))) (q (q (w 0x187c2e340ef81de 0x23f630f8a2c8b8f 0x7fa280c61f0a01 0x187c5cc41ff8c3e) (w 0x1be30f806e920b 0x30e2251c4a30051 0x187c3be49078c3e 0xb2e30f82ca8efb)) (q (w 0x1efa014ce0f0051 0x19e450d461f9bd6 0x245e4ce88ac8cf3 0x11ba400c2f91001) (w 0x17dc3fc42c5858a 0x27c455887f71b92 0x53c29785d6924b 0xd5c2798e548baf)))))) (q (q (q (q (q (w 0xef2279c2811536 0x155c07682c90fa6 0x1f4e0348cec81db 0x9aa436cab910d9) (w 0x140f6886d041a 0x6c425341ed911e 0x7b600581ed0906 0x24620ffc20503fd)) (q (w 0x186a106c90b0996 0x140168ce71856 0x146c1dc847e90db 0x96434185f514de) (w 0x7d249bc0690016 0xb6c4d582a301fe 0x1e2413581f71602 0xa041a087150d6a))) (q (q (w 0x17bc2c9822d0b1e 0x12c005884911b2 0x96411d868f00ca 0x152a0fac6851156) (w 0xa8e12c823b00ca 0x56415181f5111d 0x7d634288ab0bde 0x1ad467382ef11d5)) (q (w 0x5641a08715073a 0x2fc462888f0502 0x1a7c11d88ab03ea 0x17bc12c822d0d0a) (w 0x80c34641f59226 0x2d040ff41f583ea 0x2b9c03141ff840a 0x24e6072818a91d7)))) (q (q (q (w 0x231417c8a71147a 0x18f40ed809b11d6 0x25441748cb504d6 0x16a463085b10b7a) (w 0xd34489857d0bbe 0x254c2f985f5068e 0x223c3428a6f085a 0x8f411f834b03fe)) (q (w 0x23ae2f781f504b2 0xbbc17c839d1189 0x1a4c3d589790cd6 0x16c431e89391106) (w 0x1d5430d82e912a2 0x23ac0fe820703b2 0x254c21681ff111e 0xd2c2fa8a6f0be6))) (q (q (w 0x8f4342834d068e 0x177c48981f5047e 0xcea0fac5ef04b2 0x1c3435c8c4f16d2) (w 0x25443d5c6a70f1a 0x8b4673875503ee 0x230a475c28112a6 0x36745c987f709e2)) (q (w 0x1c443c4871f0d4e 0x23141ac833b0e2a 0x1164447828111d6 0x1a449b851b0546) (w 0x22ac2fa85f312a6 0x1a2c341823f0476 0x103c12c822d03ea 0xd6453241f58bde))))) (q (q (q (q (w 0x17fc6e346a794e2 0x2e4c31e86a7071a 0xa043d546a78e8a 0x17fc5c98b4f1102) (w 0x7dc353874514ca 0x1d5430d85b119ce 0x17cc28d82a308b2 0x8b42ef868d0bea)) (q (w 0x1a40fa85ef081e 0x37da151c2590476 0x1c1c38983410bfe 0x1f4c0f68281189e) (w 0x16ec17782c1077a 0x8b42c7861b073a 0x1940fa85ef081e 0x1a7c34182590476))) (q (q (w 0xa8c2f5869b0d3a 0x7dc58086311692 0x2fc00581f50b1e 0x7b612c823b0bde) (w 0x220470b8df709e5 0x238a207c38d0bfe 0x3b43f48b9f150e 0x2204479818b01d2)) (q (w 0x7b431885ff081e 0x1a0c02f806903ea 0x7dc151869d0d3e 0x15f46858b01040a) (w 0x17bc12c823b0b1e 0x11bc2f787550016 0x16c430d846e80bf 0x15d202fc20300be)))) (q (q (q (w 0x29c2034c5710596 0x2d3c31e8dc7156a 0x177c3a285ff1726 0xd2c0ff875503ea) (w 0x32d40ed89390b62 0x8f430d85bd05d2 0x10b42f985ef0afa 0xd1c34285f514de)) (q (w 0x96402f823f069a 0x2034297883481db 0x17fc43b8b930c7a 0x3b41ce82ef0e8a) (w 0x24e43aa868b03ea 0x16f41748cb503b6 0x17bc2be823d0c36 0x17d4537842d0be6))) (q (q (w 0x8fc1a683470d0a 0x202202fc25900be 0x3b646288b70976 0x7b629788151105) (w 0x1ebc393832f0725 0x3b451b81ed0d32 0x17d416087d314ca 0x1a0465f82e9057e)) (w 0xcdc12c823f0476 0x3b62ef822d00be 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,164713615011443249617939263881648332218382),(15,1035928528602734689),(17,1121523315909451977),(18,1035919732711039073),(20,1121515066619011186),(21,118761685377159),(22,1581239),(24,9150517408498885935224),(25,567608602161276519391595796357003050434577),(26,1026944423790387353),(27,12987485177736650776608),(28,76473265944722270825103475),(31,65289410570967669760229511),(34,1441187618846343197),(36,995415378846400626),(38,14362787926),(39,12618117929805699014681),(41,11843327642267988451354),(43,52174531574135881825911143057186021425),(44,1282437145588709876344517400990511179273355296),(46,544759510679549847462585991314),(47,130305953718387),(49,72846045642423973819949147),(52,41875712461946071146026010740513734771),(55,127005874872384),(56,75264635128894884081246356),(58,174),(68,193138594659002634868287946758),(72,113809252556943),(78,131954281111616),(81,106115490029721),(82,1080949679992610849),(88,309515236545801054768156917789),(89,86448526675474819022266387),(91,616566985941942809087339110491),(93,282270278373146871828672757766),(94,2028471242300489109506482273075206),(95,15503646784),(97,8117414157133615882380),(108,58337054090517623562469515),(109,92918531571846),(118,586845845385363387956847140920),(119,968387731620257906),(121,1085494517682266254),(136,8855405529915917942896),(139,117659959230615),(140,9187460451637516640371),(142,1288108114616516637),(145,12282314921),(147,1288072925815160849),(173,12618505269611430862870),(174,1825580289944514897476308764278790),(180,2312442299146564760276648040136722),(181,5111711971772808855189187672096916),(182,3383607),(183,981886983751221391),(185,123155772538913),(187,37782510941179011878092822),(192,614074481362280256629311094918),(214,16175046873),(215,11806208973588706598929),(216,14564114486),(217,8302012232496138797080),(225,123709487775768),(229,1085473625619161248),(235,11409776786),(236,91819019944070),(237,94018043199622),(238,842273747645841542),(239,124804368777350),(241,126035128862779262621941786),(242,74961702832842558533795992),(243,95117554827398),(244,99515601338502),(246,9298086840443148673115),(248,136905372631213),(249,56523960576549355334484001),(252,1324114368224616454),(253,12282306727),(256,8117553796213210980506),(257,12550758539),(260,1040455772629557383),(261,69823804979453883109982376),(262,9150593986729276547159),(263,12987052816778924843040),(264,6491138615640113003696900110884896),(267,1400651923061030938),(268,29233222134314316329596799643072931738253458063370),(270,12618090910408166268998),(272,6457063067064403083292),(276,128102769434758),(277,86447051503473951885164656),(281,123709823656089),(284,1794162),(285,102266259734699),(286,95669055742090),(287,102266125508746),(289,10589363421503380185110),(291,128105588318377),(292,1414190210337841178),(293,117269494288329120636485649),(294,14351864159359312551942),(296,1116998272919207993),(299,528139004677211781937263213393462801203217),(305,309512515798619631599745237009),(307,11409866894),(310,11437526291493953937430),(312,123616834470152191827386402),(314,37783396492999085485940824),(316,1139540462861721661),(319,11585073224685896048666),(322,1666430276136091730),(323,282280554095039643588122443794),(324,11289920815357093109778),(325,102816686727334),(327,9187496482082192269426),(329,1116995523670302840),(330,7505115550092362133623752429551632),(331,100617327632498),(332,851282596369686674),(333,837769598330101875),(334,819754100241612915),(335,1269899),(336,1013416031648391321),(338,8891893643514170794013),(340,1040450275608486086),(343,390660774542806199975480254115423709274138),(344,114859759342597481028821024),(345,1026942225639661710),(346,8301904116418267545624),(349,2535600813381616239697596120277017),(350,13624533131),(353,75264192533143952200892568),(354,16712016078),(361,14351864157160289263626),(366,8523364149785433104498),(367,13892706439),(369,131953946189936),(370,56523960509000858683441290),(372,130304208887976),(374,1080966727188471920),(389,2434136759790973803798492227059736),(390,1585329197751664657),(391,9335092958170382573775),(393,16107815024),(394,1392782),(395,309521583664748077784295014425),(396,1013430325567782945),(405,309521583664748076135027572765),(406,37782289463144991978422286),(407,12886179873),(411,1532018),(414,11585118278275161350194),(417,126457663193152),(429,34760233285634434651316238),(434,1012672734756945604285275889698),(438,8412566580757211185309),(442,139101174456504),(450,1121523315305160857),(451,9335151509361906786461),(456,7708107968795989421022639869624376),(471,1121523315976560841),(472,14794739153262386675778),(475,1026944424796749977),(477,1013423729370775712),(480,869298093518168209),(481,1139543212178383048),(482,927847086555775009),(490,1040455773166362759),(491,8523413693231168536710),(492,981890282352754721),(494,105563586494497),(502,74962293196215708481609896),(505,13023797680640209903648),(506,1080969473349779489),(511,104579684157854059468644434),(512,2028466290842674116885172300431366),(513,1558304301049856011),(514,12175328513094859710474),(516,132505782575302),(527,106115490029747),(528,1139547609419407541),(531,702604427185627164),(532,9187505493132287672477),(536,3579082731498452025370),(541,1008901434487865377),(544,1067466924899221646),(549,12987052816778052313120),(550,871584748658467005220858331168),(551,8523422703179605336206),(552,10588976097092220674073),(555,1085493968396411014),(561,2332724718724998253256490438705158),(562,69521130730605173451858054),(563,12470404365078758055954),(564,13893066891),(565,846853145309220564801958363154),(567,1966286),(570,117112149532786),(572,118211661160562),(573,981902380739747955),(575,963886882650996851),(576,2066283061724913541134),(577,981902380672106611),(578,8523229028602338467990),(579,16617236399593237087901235419493253126),(581,9298280541962477576307),(582,517249969341432039186687935647780430217282),(583,1116992773347090489),(584,8523382168583599734931),(590,8892375604000712237256),(592,113811198918801),(593,1035949424625729650),(594,132504104575136),(602,105563586428961),(623,1121521666641625245),(624,9335137994166656245975),(625,1121521666105204940),(627,927847086824210465),(634,106115422855328),(635,1121521666105114777),(639,213862125977699),(640,950359589014364275),(642,74961665925842512922214550),(650,123155772473377),(652,819754099772031030),(659,4125806661722910743014263376384913609589063714),(665,123314123386407213708361757),(667,1950108668578209806),(669,127008090284239),(670,168796671290074395025922142542957067337753),(671,8892371100401353335003),(672,74961665921321318558793817),(673,76473081513331774044365004),(675,66196547657538609962229900),(677,127005875363982),(678,8486466158039527440518),(679,1008919579114192929),(683,1139536064882999453),(684,1117019163707097185),(685,105560230600737),(686,1135030266232520860),(687,309519165554827392302450876430),(691,62476231120297846563851675032787419202),(695,123156644888609),(702,1859699),(703,1884387),(704,136355079839911),(709,75264524642111064458494120),(710,100617059377291),(712,1121523865262686420),(714,75264524637605818181296335),(719,15436611648),(720,9298276038363789746376),(726,8412728729037641613454),(729,13893034119),(730,13892935819),(731,13282160193960348811304),(737,100617461899411),(738,86447494099214436525146126),(739,623997044324473769616368795763),(740,118211393167499),(741,1117020816129196200),(742,9150666051479267508390),(746,1121502422638174368),(747,940939013525403961419945697309),(752,13825703964),(754,571996609764109550677863374870),(755,123158188081185),(756,13429734148749316948012),(758,1139547611097399503),(759,1884366),(761,138554573168812),(762,138554371711148),(769,1751961834812653646),(771,1288077325875019790),(773,37783101264017565484982304),(775,36574175444400737622622240),(776,864770300876505137),(777,136904298913952),(778,15436873824),(782,1040432681274695731),(783,9150449851753615007760),(785,1008926176184057889),(788,127005875388566),(790,123155504037921),(791,123158187860001),(793,68917073721254765286047891),(794,9150666047630171045977),(795,3394610782212584636438),(796,1099002567986659442),(799,1026944423991386257),(801,1121515067424546930),(802,8523377665534265466995),(804,13724918087124272185396),(805,106114214789273),(806,9187564043223428407410),(807,9335174030110903435433),(808,136905641074802),(809,292764215570276366),(812,9150666051479267909830),(813,131951864848417),(814,1135043461982355571),(815,9150688560678224183411),(816,1135041810500321395),(817,1135043461982617789),(826,37783396492986988307603485),(828,1026944424796692625),(832,2072690),(835,16107372568),(836,1035933477075992609),(838,138553096355955),(848,139104932995265),(850,14351864145614343323654),(852,708174246064059604523383914583),(853,14315123789751604543522),(854,2312442300355490579888528234397714),(855,14942159955973048975366),(856,15089733908562725388294),(857,15089887040847405711394),(858,3449143),(859,3514655),(860,3547451),(861,123159128309793),(862,126453636219014),(863,1135030261869674529),(867,1139534415279685789),(868,3514649),(869,3547417),(870,188022327369750),(871,1292586425544015904),(872,3416349),(873,779210707002597518),(874,3547421),(875,3247018808625516978190),(878,1121530462063755417),(879,3547423),(880,277328793864097631546246447120),(881,7708108006276379231926934898696224),(882,554655474912249347053079101473),(883,11806461178465904492561),(884,1819515829223211086),(885,932341341542989963),(886,3186983),(887,130872676851656352961331255),(889,3350823),(890,106114214764697),(891,127005942538415),(892,517276387849255355810583870719605722005521),(893,120959165136929),(894,117269494288334069109948482),(895,3186995),(896,83572547919905),(897,127007485976711),(898,36574286156372784414244886),(900,1292586425543950368),(902,3547447),(903,8523368657784717525126),(904,3383611),(905,3416379),(908,14020088512500852293692),(909,104878779481598909382877239),(910,80273610948675),(915,3547457),(916,1121519463860207649),(917,71636972158769917806723212),(918,8744765601171123798112),(919,8523413677836462268531),(920,1950154857059188758),(921,14942313105852063088706),(922,15052993570294320398402),(923,287236849089221411937397956634),(924,1716003957300428888),(925,16712081614),(927,102266326843558),(928,68917073739274662092333259),(929,3187027),(930,16913121404),(932,1878069771875745852),(934,284755528881373903497283764246),(935,3514711),(937,846825948315481241548315213846),(938,16712081639),(939,3394610782210772647950),(940,123314123386405015691821122),(941,3514715),(943,127005875323022),(944,1080944184179867760),(948,8412584596254762442899),(949,810742502202245148),(951,1116972981198831736),(952,8412553067759641419948),(953,123158188458017),(954,8412584596254762442891),(956,1049452524846047374),(958,56829040619362911808916063675453464631),(959,80273610948714),(960,292766964819116057),(961,7896138818633998917771),(962,75264118800225148891422924),(963,3416435),(968,74962256293718157952106630),(969,3210003717241516040217),(972,9298167937122211668057),(973,3579078226249557434385),(976,436896997308579865),(977,1121528811319795827),(979,3416445),(980,1013416029835837468),(982,963203791195364248659031146513),(984,3383667),(985,37783212025546253091217437),(986,1876081),(987,113812742193227),(988,623997043586536433429639331955),(993,927847086018904097),(997,1013415479811899425),(1001,8117414163180929843339),(1005,1026944424528289937),(1006,9298239943588489093232),(1007,9298280537012527595635),(1013,15201202550773226414105),(1016,123705259122711),(1017,9187491950993230405772),(1021,837753097467387927),(1022,1139547609419415666),(1024,309521584070553915114050027549),(1025,123708011643025),(1038,58334913813285427608764438),(1041,8892366591303429513416),(1042,12618090910408166268950),(1044,15201202550773159305241),(1046,837749804301860922),(1048,864771402066083904),(1052,927821796849270862),(1053,8855279414832968810608),(1054,1080965077921054895),(1056,981864992377716826),(1057,1008886590141939808),(1059,1139536065151049873),(1061,12885549120),(1063,1026919683100868776),(1064,7626810007715084128178995918143544),(1065,856717073339809219643531542550),(1067,11806208973589243494429),(1068,9298028294199628144764),(1069,1044962122311000233),(1070,12765561280206010277917),(1071,74962256293718162583183475),(1073,648580475862655057),(1074,32040223802813787805122570),(1075,116009685147786),(1077,972895730905047175),(1078,1085493966986928267),(1079,1139543211977072800),(1080,13825916982),(1081,846816881224440323224990384150),(1082,12618536779965616816195),(1083,14631419994),(1084,9297978754048064987190),(1094,1035927976699158551),(1097,6863017558368448749683),(1103,8265105217604838694970),(1107,837768498281513018),(1108,1013430876867133593),(1111,7785363769252576936051),(1116,851280397144834163),(1120,9298276019114752237646),(1124,69823362217046124174385267),(1134,981904029939548275),(1137,14362820694),(1144,1085481321865011342),(1147,105563586117665),(1148,103371201177185291808202822),(1149,9150449853955188408377),(1150,6863013050369096867955),(1154,69823878811473873017741427),(1155,127006881923187),(1159,616559126411297644121521619088),(1160,15436824666),(1163,8855301948774091194429),(1166,1008905284121591904),(1170,3568451385740205330898688794044256331059429398),(1176,1121521666641895581),(1180,66497856869814173953056908),(1189,623996740321928747606865051800),(1200,34758794281953104350101526),(1201,16108011726),(1202,14020088505352482938909),(1203,3383583),(1204,2629919),(1205,123158188490785),(1206,16107913306),(1207,9150593972441799458873),(1208,9150666047626010296409),(1209,1288079525166710806),(1210,113813010899089),(1211,1292568830941724704),(1212,3449209),(1213,105563586043937),(1214,1080983769819512859),(1215,1008908577555570715),(1216,1026940026482163865),(1217,3247018815222586720270),(1218,9150287690829337698363),(1219,1035947773545725979),(1220,2892063),(1221,3088695),(1223,36574249208860685067837495),(1224,7969822186296535220247),(1226,113812742267015),(1228,10551947485560669921312),(1229,86441775180671684853588023),(1231,2398342468350481932302),(1232,16108011627),(1233,1288079525166710798),(1234,10551974509357860085774),(1235,123158188392481),(1236,8043712770668483002454),(1237,11437526296992653131814),(1239,1040451375120113868),(1240,139103321718941),(1241,1135043461982617785),(1242,1288082823433101326),(1243,2629947),(1244,1445688469694595114),(1245,37782510824073876493189162),(1246,8154325639884241059904),(1247,136905372827879),(1248,1044962122311065775),(1250,2398346971950310670350),(1252,309521584070576447957808676896),(1253,963850593868234838),(1254,7969898772231695442056),(1255,3514721),(1256,2892097),(1257,1035911484024561697),(1258,309521584070549411513952895005),(1259,3383643),(1260,29319845736440270149648410),(1262,2580767),(1263,3121499),(1264,1134987379708313724),(1265,127008023109834),(1266,139103322087584),(1267,1139536065151107225),(1268,1139536065151606984),(1269,15034073184),(1270,309521584070535900715876286496),(1271,2629943),(1273,2810167),(1274,2066283055127843782678),(1275,3449175),(1276,1292580927314640918),(1278,3383639),(1279,3088727),(1280,2547999),(1281,1292563332980850710),(1282,139101174341792),(1283,126035128903319903525101618),(1284,1040432131183337622),(1285,9150593984536427307062),(1287,14315123807345938333762),(1288,131956831944768),(1289,65289927079803932852248712),(1291,3416411),(1292,62567150450249943745183770),(1293,123709823328401),(1294,16980517069),(1295,1085494517078286505),(1296,123708011643033),(1297,1966310),(1298,4464634531228745654297),(1299,1035927981598785704),(1300,118211392684167),(1301,1035948325181448397),(1303,10552519497145680920598),(1305,1040432130981970062),(1306,10551947485560401297437),(1307,1135009371148263485),(1308,864793938631483456),(1309,15089733922307694616582),(1310,1134992875118403645),(1313,188030850195478),(1314,66497856833785376934101137),(1317,972895731307700371),(1318,118211795427475),(1319,1966183),(1320,9150593984536695742522),(1321,1035930179346415643),(1322,277330306866150144393750085666),(1323,842274297670213779),(1324,12987070831177367224352),(1325,1966254),(1326,12482895930),(1327,1135030266030686301),(1328,8892371093803075444872),(1329,1116994424628682904),(1330,13825949754),(1331,16174751913),(1332,37783211921949166198521888),(1333,3039543),(1334,9298010295746184970396),(1335,138554371571884),(1336,37783396497499936803749944),(1337,1121530462734835865),(1339,4685689757393953241241532473016346),(1340,977398780709625990),(1341,8523328103395422822539),(1342,13872496542212319518776),(1343,13872496542762679066649),(1344,3088755),(1345,455612715245090992391564951686),(1346,1116998267818156087),(1347,4464580488031405129753),(1348,80273879416966),(1349,127558852821175),(1351,9298028310144627318940),(1353,475421870977296535680889659425),(1354,309521584070553912365539541018),(1356,12953518113),(1358,16175128745),(1359,103915594293390),(1360,11585073225236054728730),(1361,139103254085722),(1362,16174915787),(1363,282280555275775397087943393298),(1367,12953550881),(1369,10201194520),(1370,9298086840439994327101),(1371,16175079584),(1372,1040449725315760270),(1373,9150404801458388541468),(1374,7084252354570109820987),(1375,1026942225639629000),(1376,68917073685208373128274065),(1378,1121521666642092236),(1381,1026944424931295389),(1382,1026944424931451080),(1383,113643639274792352479641625),(1384,9298276025712023183453),(1385,12953493664),(1386,118211594494102),(1387,1026944424595751069),(1388,1558314196654506013),(1390,1288077324331466777),(1391,10552501480541370187802),(1392,3394610777814538125334),(1394,37781330205426611501801486),(1395,123709823656081),(1396,12953493683),(1397,1117015867454570701),(1398,1121520016703504534),(1399,2066283061724913516558),(1400,11806479192865420607517),(1401,436896997980028953),(1402,869298094524833945),(1403,1026944424662892697),(1404,1974377),(1405,1693485959163347000),(1407,842269348123074694),(1408,69823878608786598065922194),(1409,3579064711049474424854),(1410,119860660633798),(1411,1288061931168702486),(1412,123315045737123898500644930),(1413,85772108693537),(1414,963853891262038105),(1415,1040449725517127830),(1416,12765709902292852490266),(1418,13892706443),(1419,35063091961364546388115530),(1420,262466865186225991416331452422),(1421,3209985700644520198170),(1422,2066283061724913549334),(1423,3247018808625516986390),(1424,3247018808627060539418),(1425,4611951758295341178902),(1426,1139516820946133145),(1428,1139536065151377561),(1429,1040445325121503367),(1430,7969961829223346929810),(1431,13893189767),(1432,1121530462130856089),(1434,1080949682677350433),(1435,132506990731433),(1436,1013416031648415897),(1437,1544764912113598486),(1438,123709487841433),(1439,1035945575932575944),(1440,64986515114354248252702858),(1441,136904298954967),(1442,15101296729),(1443,1288077325875019802),(1445,1121523314097250473),(1446,2515308503280075497729613917339700),(1447,13825998912),(1448,1121523315976634537),(1449,849264650346164774728439889952),(1450,1040455772629491847),(1451,1121530463808970968),(1452,15101263905),(1453,1360014),(1454,1558296054712582203),(1455,16106995791),(1456,36574286156395326617550880),(1457,1117015865776078881),(1458,1396163716999209010),(1459,1697892797673570336),(1461,1008906376451637281),(1462,1292580925569687590),(1463,1414163272303001629),(1464,37783211921946417352228890),(1465,1288072926284955665),(1466,8412584594056007590023),(1467,139102113857707),(1468,16643981391),(1469,106114483224733),(1470,1139516820744831129),(1471,120410416455822),(1472,123708816728209),(1473,6490985149463174725240367836741664),(1474,1040449725315375251),(1475,12765664863547799822362),(1476,13651153631026661310546),(1477,127008760471591),(1478,37783396492986989851140125),(1479,37782879880561336984756250),(1481,16644685944),(1482,3394610782210772647958),(1483,106115020071065),(1488,554652147266809534891753209882),(1489,277331515939597768003812868140),(1490,517249969260297448407461202620828797698114),(1491,36574286124867380379582496),(1492,34760233285634986286137366),(1493,1288077323928805393),(1494,10589516532345838510105),(1495,16174915757),(1496,34759975017706602023297038),(1497,139103657795805),(1498,12214657078),(1499,27808651550416138681237526),(1500,106115489833105),(1501,4612203964823819755545),(1502,13872514559911175979096),(1503,11585037204685372932122),(1504,1819510327235371014),(1505,127008761258150),(1506,1040450275608019079),(1508,3579082725447983906838),(1509,981902930159960265),(1510,16175128777),(1511,113813011087499),(1513,12654984380961251581974),(1514,1026942225773822109),(1515,131956428505167),(1516,16107618358),(1517,8486511163792654278743),(1518,1950108670121713689),(1519,981904030141407378),(1520,136902150979737),(1521,16107651130),(1522,136128400686889749762659555718424179056646),(1523,1121523865061171353),(1524,11806479192865622130720),(1525,4543799551110257259754182165364768),(1526,103916332507302),(1527,11806479192865622065184),(1530,15436529718),(1531,616566985831280376638730789064),(1532,13892968587),(1534,106114483200153),(1535,10551947470167238508569),(1536,106115422945453),(1537,113811198886033),(1538,284752808613717738307371589654),(1539,1044962122311327951),(1540,9187564043226314367183),(1541,3357676757270472687630),(1543,66499000698578623949652111),(1544,72846304036469089494532296),(1546,64383048328715367900954771),(1547,13892698187),(1548,819750800968704143),(1549,16979411002),(1550,8892375605649576943821),(1551,16712081609),(1552,1121528813668958412),(1553,544759813907237043329574289551),(1556,7121294492848293650486),(1557,1049465169229701254),(1558,127005338452137),(1559,544755278406032920444406988938),(1560,869296444452053046),(1561,1288079523354746894),(1563,1049465169229766826),(1565,571996609764109550677930729494),(1566,284752808613717738307371589657),(1567,968382784086392978),(1568,98416425255046),(1569,1040432681274695830),(1570,788210208669253766),(1571,10552375365460568571926),(1572,1040455773166624934),(1573,111829918476942290041921591),(1574,15369437304),(1575,11437499272096421175334),(1577,127008023109774),(1578,1040451924875927757),(1579,127008760782983),(1580,1085494517682200718),(1581,4611951758295341178894),(1583,132505044328590),(1584,1121528813870399654),(1585,1292624905967648790),(1587,66496823744058005491163275),(1588,139104932995288),(1589,1540279456911474743),(1590,8265006121920630620221),(1591,106114214731921),(1592,927843788289327131),(1593,1080966175620202523),(1595,3209985700644520198158),(1598,1026919682832433320),(1599,128106460790951),(1600,56826413423925238221193362),(1601,842269349062525062),(1602,15200680102428179562528),(1604,36574286124867380446691360),(1605,1116998273120755879),(1606,309519768837001462063827255318),(1608,995415378779332754),(1609,16980517037),(1610,11806956639297712128032),(1613,64987511238522682488291475),(1614,16108011632),(1615,981897980947316763),(1617,75264155684704447117074579),(1619,56826413423925238221193367),(1620,7932964726946336424000),(1621,851283146326794409),(1623,968375087236817043),(1624,136902151053472),(1625,139101912785034),(1628,11745288327),(1629,1288061931168702478),(1630,11806208971389213605905),(1631,102266997956777),(1632,65289410557456870878118033),(1633,16712081577),(1634,9335174027362191507637),(1635,6899906537418346700947),(1636,932346290217803942),(1637,131957033476281),(1638,1121523315976298665),(1639,113259563843727),(1640,69521389070624137571532934),(1641,9150666030035837517881),(1642,34760011924705551143452694),(1643,9150404799260976144438),(1644,118761685573767),(1645,1117015863091470423),(1646,1117015867252736089),(1648,1008923974476578905),(1651,11745411211),(1652,284755528844466903997535723542),(1653,16174784685),(1657,128104850071694),(1658,981898531710288010),(1660,309519770017737200168606105614),(1661,1121514518809747640),(1663,1121502422637977753),(1664,1026944424528674976),(1665,125359426347161),(1666,7084391982655930638369),(1667,96718677800160054364004384),(1669,130304611573926),(1670,564565645203929936007949082760),(1671,7748470262960195641433),(1673,9298276038363789492392),(1674,1974501),(1676,8855446079355061403737),(1677,569518312424582741825109966982),(1678,7637672708777528352904),(1679,113812742463633),(1680,828762948898177171),(1681,12618009843414642122777),(1684,9298140911124588765262),(1685,9298122849998177460310),(1686,292764215704494094),(1687,1067472972347433158),(1688,819740354534367366),(1689,1035933474257379361),(1690,4612208486017445404701),(1691,842269349196734603),(1692,8412584596256037658792),(1693,16107700288),(1694,8412728729038313152669),(1695,74962256293718160435437736),(1697,1026919682631073959),(1698,26297162157928486757777430),(1699,8523413693780991533227),(1701,9150566931049000927325),(1703,9150404784419448447030),(1704,136902151209129),(1705,6899906541816393212058),(1706,309521584070549423609117614102),(1707,7084207325725359611937),(1708,1040455772025577647),(1710,3210102802479558344718),(1711,1040432681274720431),(1712,1026944420635943057),(1713,34759827313132582266470429),(1714,986391134476779675),(1715,123708011520153),(1716,11437499272096421175318),(1717,810742502202212376),(1718,98967590600810),(1719,1026919682631098536),(1720,119857236893723),(1721,34759827313132582266470426),(1722,15436562490),(1724,1400667868462891030),(1726,11744403495),(1727,15436791894),(1728,1121528813870096557),(1730,1035926881885814886),(1732,15827824379233628250182),(1733,12765664862997775466522),(1734,15436316700),(1735,117659959230487),(1736,15906324646),(1737,1292583126337929242),(1738,58337017233056073467568161),(1739,1396163716999208998),(1740,1288061932712206361),(1741,9187505471138766872729),(1742,1441187618913443865),(1743,131956428595296),(1744,16107962464),(1745,41875225666782005104206695762565955729),(1747,128108541165738),(1748,15503646887),(1749,56826413324833400894414988),(1750,1288108114348269600),(1751,14905473674646081077292),(1752,6863017558368784269427),(1753,9150666051479267565703),(1754,123617129618052973334986786),(1755,3210102802481504583694),(1756,1558357077675171899),(1757,139104327958586),(1758,16107815019),(1759,113811198918795),(1760,1445703312900284454),(1761,1040450275608486038),(1762,120410415964299),(1763,9150512907648506642489),(1764,1121530463808970936),(1765,7969808679346279465096),(1766,14362001441),(1767,284758249185828961998302830642),(1768,8412728728487684472985),(1769,1040432130981806131),(1770,11409670183),(1771,309519770017737215563647942678),(1772,1288077326546059289),(1773,102816082665614),(1777,1139547609419391129),(1778,12765583798204147130397),(1779,3579078226250094272541),(1780,12618469225971206258775),(1782,828762946549137542),(1783,16644882552),(1785,9298239962829606625341),(1786,1080983767806246939),(1788,1085494518420791503),(1789,206716307021912),(1790,1121528813870317752),(1791,981902378725490711),(1792,20771215915288153484462613428554760226),(1793,1288079524898250777),(1794,981886985562406939),(1795,66498483964537087903039633),(1796,8264983604474263158880),(1797,127005942538390),(1798,927827291252809756),(1800,113643491624268673533354039),(1804,1080962878159519856),(1805,111829881506892948957519927),(1806,1135026959979126877),(1807,1441187618644951069),(1808,7416311777693990502540),(1809,1139547611097522381),(1810,1085495066498539680),(1811,788217905988903047),(1812,837755299107913761),(1813,869262905857409130),(1814,85771571437601),(1815,106115489800337),(1816,869295894763380881),(1817,1288082823701569558),(1818,8412584595155720601753),(1819,105563317608481),(1820,810742502202146832),(1821,85772108308513),(1822,9150512885652569923662),(1823,1117012566838542363),(1824,119859250954267),(1825,85771571511329),(1826,132503634829478),(1828,106114483200145),(1829,12953493537),(1830,8043649714780571410522),(1831,34759975017706603835293718),(1832,132506654924967),(1833,119310837670039),(1835,9187564043226247004313),(1837,864791193677381665),(1838,981890281547448353),(1839,86444911419900391755874318),(1840,126458871267424),(1841,1085494516273045679),(1842,132506654818487),(1844,981868291314892833),(1845,1558295504352788539),(1846,1134992876326101017),(1847,12765664862997775466555),(1851,932345737978658880),(1852,15436283928),(1853,16643981425),(1854,16644964472),(1855,15503655095),(1857,12618117935304398225478),(1858,16913318012),(1859,1116976278525190177),(1860,106115221528733),(1861,1414199006430904349),(1862,1859771),(1863,121509928083591),(1865,37782289463144991978422294),(1866,616566985831122729208947065007),(1867,123709487783969),(1868,118210386165793),(1869,13892722831),(1870,113812339654689),(1871,9150666051479267647654),(1872,10469908508),(1873,72844901917263208792785049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7d642e8e0d0a15 0x275c3d289650bc1 0x168c31c845903ea 0x21b430d81ed19ce) (w 0x17cc2ef8a6501da 0xadc53783b91366 0x1a042fa82c10fa6 0x32fc17482bf047e)) (q (w 0x17c19b82590476 0x21dc02f86810e8a 0x344a076c05f0472 0x8ec11f858d0dee) (w 0x96434085f3066e 0x17c11c887683ff 0xd641ce8b4e8547 0x27ac291869906a2))) (q (q (w 0x1d1433784c30ae2 0x17d42ef85b114ca 0x3b412c8681066e 0x1e943ca82a300be) (w 0x96434085f30c36 0x28c5a742cb80be 0xcfc3f4835106b2 0x2c0416c8c9f01ea)) (q (w 0x2994005822d03ee 0x8fc2c785ff1a16 0xcdc11c82590476 0x103e02f86810e8a) (w 0xd441ac80a31189 0x56407a833f0fee 0x339c0fb8b0105b2 0x21c45328745081e)))) (q (q (q (w 0x163c165816d0e22 0x8fc005823b045a 0x7fc19b868104b2 0x17bc151805f01da) (w 0xa8e4258dc681db 0x116434c89df03e9 0x1d141bd863903da 0x339c17485a314ca)) (q (w 0x2a7430d82990cc6 0xa8c1ce835110da 0x8ec2ef887105f2 0xee411f800b0be6) (w 0xcdc340825914de 0x17c07682ef03fe 0x2e4c02f823910ee 0x19342bf828e81db))) (q (q (w 0x17cc3aa80ec83eb 0x17bc02f868104b2 0xdac3d3869880bf 0x18c619859f0db2) (w 0x7cc52f8e851b1a 0x330c5a182e91272 0x1fc21685f50bbe 0xd1c1a681db0126)) (q (w 0xecc59783db1222 0x8fc345823d0886 0x29bc212843f0b6a 0x223a076c05f04b2) (w 0x20041b586d903c6 0x167c297814d1866 0x64a0ffce851b1a 0x167c0d880f5175a))))) (q (q (q (q (w 0x12f428281b30986 0x62c06380c101be 0x89c1ce86fb03fe 0x244407683ed0526) (w 0x17d421783db1682 0xee421f842d0766 0x76c130809300fe 0xcdc345834d165e)) (q (w 0x186c11f834b068e 0x16d411e84250886 0x30612c805f14de 0x203c0788a091cbd) (w 0x221a076cc330326 0x130c2658a090ae2 0x12c410e8db701e2 0x14bc34941ff88c2))) (q (q (w 0x7fc40789091a56 0x1b6436d87a713ee 0x37fa076c33701da 0x1a20ffc0f11412) (w 0x1a4c3a98a5f01c2 0x1b6436d87a713ee 0x26a431e81ff0326 0x24e40f980ed1236)) (q (w 0x1d5454e829305d2 0x15f406085931a8e 0x1a2c19b83470696 0x1fc04981db069a) (w 0x2cbc11f823d077e 0x10b42da843f0886 0x177c2fa8a6f084a 0x9645bb805f04b2)))) (q (q (q (w 0x2ddc2f9406980be 0x17e12c805f00d2 0xbbc18e8c4f0a31 0x2d4433e8de3114e) (w 0x2642034c6810d0a 0x313c02382db05de 0x306450589750502 0x17340f485c301c2)) (q (w 0x30626183b30a82 0x3864d18aaf0df5 0x130c34080690181 0x33741888c4280d3) (w 0x15c40348d8f1ad6 0x1ad44fb821d0986 0x357436d80f101ee 0x25b4230815901c2))) (q (q (w 0x296c5f18975185a 0x17c51189e311c6 0x1a7434f86830d0a 0x17c4340857d0d36) (w 0xefc221807f165e 0x296a034c425087e 0x17c03481f704ca 0x306341896c80d3)) (q (w 0x238a070ca030329 0xa04070810313c6 0x7dc03f815917b2 0x2f8c1328269040a) (w 0x32cc0608a5b1446 0x1a04342805f00d2 0x3860e287f080d3 0x992076c6850e7d)))))) (q (q (q (q (q (w 0x1a141708ce70302 0x332452d41819972 0x15f42d782eb1ca6 0x35c4286423b8d02) (w 0x2a8211ec51d0aae 0x2f8c34080c102b2 0x1bac034428f8d0a 0xa3c1a886a300be)) (q (w 0x2f8c23781b1047a 0x304341868514b6 0x1d2c35c8a170476 0x19c41df821d0ea2) (w 0x15f42d485af1786 0x1a1447184610986 0x199462686810182 0x16a451140699446))) (q (q (w 0x1a042be80691996 0x8762fd889c80d3 0x1a45118c4908dd 0x2062034c6810afa) (w 0x114456e423b833e 0xa3e2a88aea847b 0x221a14cc1c51b1d 0x392461842a38352)) (q (w 0xbae0cf88868597 0x1f844438a1b0f75 0x20140cc819f0336 0xbae17588048697) (w 0x1eea207c1970aee 0xbac402819b1006 0x109409d80ac884b 0x1eec2078af70856)))) (q (q (q (w 0xbac0cc819b0fc2 0x20140cb888b0696 0x4ec0ce887c8277 0x2dac43e413b900a) (w 0xe6c6378c2885d7 0x4ec6b08b6b10fa 0x2daa1a5c88b032e 0x2b2207c87d1ac2)) (q (w 0x30c42074425832e 0xd2c09d888b00ee 0x30a4175434b884a 0x222c6b0813a85d7) (w 0x104175813a881f 0xe6a175c40f0696 0x103c5b5887d025a 0x10961a582eb032e))) (q (q (w 0x21f40d882cb0281 0x4ec212840f16d6 0x4cc1cd42cb832e 0x2dac43e82cb032e) (w 0x4ce1a5840f05d6 0xb2e1cf864b1851 0x221a175c13b032e 0x63403d81a91ba2)) (q (w 0x222c1758c3106fe 0x4cc3dd813b032e 0x396a03dc1331cb6 0x2ff4618418d8266) (w 0xa8c2a9803485d7 0x4ec445807b031a 0xe7a01ac1330f76 0x65c2b9817f05d6))))) (q (q (q (q (w 0x1eec0d488871cb6 0x1ee09d80350266 0x396c03d81350595 0x4ec01a8133032e) (w 0xa627e8028806b 0x221a03dc1b116b1 0xd43f0807b034a 0x15d203dcb83006b)) (q (w 0x154c6804133837e 0xcda09ac1bf0266 0x2f2c0268d8f1aaa 0x110a09dc8850fc2) (w 0x1c7c03f89d71b72 0x4ec43d807b065a 0x154c2a28897110a 0x222c28e85551596))) (q (q (w 0x94443e8895006a 0x3c46e18d8e80f7 0x5fe0d885708277 0x5fc03d81bf0aed) (w 0x6e4011807b8362 0x6c4445857715ae 0x1c820bfc87117ea 0x340c03d418d8e92)) (q (w 0x1104537407b9116 0x9ac30d861918fe 0x14942f042a38126 0x227c6f342cb90ee) (w 0x13440388a11146 0xd5c02942eb859a 0x2314455814f10ae 0x36fa1a5c9131032)))) (q (q (q (w 0x8d45134237846e 0x2d9c335440f83d6 0x34cc48f442585f2 0x24b434187848857) (w 0x288c63485ef143a 0xc7c192800c885b 0x210c0d480108883 0x11ee24a847a88a3)) (q (w 0x289225dc2b90535 0xcec53244f38c7a 0x141616d87070e26 0x2cea01ec03d0279) (w 0x130c0d888250502 0x273c2b4877c8a1b 0x193c16145198e9e 0x163e56889268b1b))) (q (q (w 0x24822dac2f90725 0x16f62fb89530c16 0x2ad20f6c1ed0e89 0x23322f0ca3d0bfe) (w 0x2e1a2f8ca37157a 0x274410745f38a5e 0x130c33445f58b6a 0x19363da89348c63)) (q (w 0x193e17c84cb0c1d 0x211c326cd150c99 0x19c66ab88428cc7 0x1a6e19b868b0905) (w 0x1a7625689ff0cdd 0x1a7e06685b30229 0x1a9e0668091088d 0x219c0ed82650131))))))) (q (q (q (q (q (q (w 0x21ac0668bcf0133 0x1a9e22386a70966 0x1bae4b981591b25 0x2622acc5590c29) (w 0x21ac066844500ce 0x2a2204cc6a70966 0x24406684b310d6 0x1dca048c099019a)) (q (w 0xb8413346fb8aee 0x1b40488099011a 0x1112048c6a70122 0x2446f68099011a) (w 0x1a7c06684b310d6 0x23408486bc811b 0x16cc0ef408d819a 0x219c066808d0b5e))) (q (q (w 0x2f3c03a82bd011b 0x29ec519408d811a 0x3c40c9807f00ea 0x65c2b989a68123) (w 0x34fa048c02d0122 0x371404840998e5e 0x12c41ed87510dbe 0x11fc1da8495092e)) (q (w 0x3c434d88e30472 0x33401783bf08b2 0x319a048c08d096e 0x1e0c03a4109836a) (w 0x1d404a854a857b 0x24423e83b507b6 0x23425b80cd005e 0xcbc1218a2e8123)))) (q (q (q (w 0x357402e854100fe 0x37b41c481290ae2 0x20b434081591662 0x210424d8499066e) (w 0x2f7c648847d0906 0xefc016845901e2 0x12dc4e580db022a 0xbc04881e903ce)) (q (w 0x1d7a02ec0cd011a 0x150400f898300fe 0x272c06d81db0ede 0x210c0d581e903ce) (w 0xc746f640db9cee 0x15d206dc45901b6 0xf2456685710256 0x17406d86bd0c9a))) (q (q (w 0x12dc01781150122 0x17606680f1011a 0x9c0178517088d 0x23602e80cd0236) (w 0x2262048c79912bd 0x111a06dc5f1146e 0x9c01780050822 0x11f41dc805d0236)) (q (w 0x3232013c0cd011a 0x6943f1402f85ee 0x12dc25982a880bb 0x2214375887a811b) (w 0x1d404a8444822b 0x288a08dc027096e 0x265435e41db8a76 0x46c04684b7019a))))) (q (q (q (q (w 0x15fc31c4027804e 0x46e0db83a2811b 0xb400281130262 0x44c096811a8263) (w 0x1dd2096c02d000a 0x36422042a98c9a 0x44c0db812d028e 0x1934098802d000a)) (q (w 0x3640928af481b3 0x36601680050226 0xb400286f50225 0x36614f80d90552) (w 0x31f2092c64d0fb5 0x242096c64d17fa 0x4c6335866f0c7a 0x23644248e1d00b1))) (q (q (w 0x19341de41479226 0xaa632689e6853f 0x2602170c64d13d1 0x193456243bd8c9a) (w 0x11063268af687b7 0x32007c64d001d 0x1934004400d8c9a 0x11f63268c208013)) (q (w 0x2f5223fc64d09c5 0x193427b44838c9a 0x125e3268ad6892b 0x213a24cc64d0aad) (w 0x1934594449b8c9a 0x12de3268abe8967 0x34e2271c64d18f9 0x193421444f78c9a)))) (q (q (q (w 0x145e3268d608853 0x14fa2a0c64d1add 0x1934270453f8c9a 0xf0e32683c289c3) (w 0x1d022abc64d0c65 0x193456645738c9a 0x17c63268d3c8aff 0x366a319c64d1595)) (q (w 0x19343c246398c9a 0xdb6326836c8d37 0xaca34fc64d1a05 0x193468042b38c9a) (w 0x18fe326863e8d4f 0x350a3a0c64d0ee1 0x19345ba47498c9a 0x1dc63268bf68ebf))) (q (q (w 0x137a24ec64d0939 0x193422744df8c9a 0x1dd63268ac0889f 0x171a2d6c64d0b59) (w 0x193471a45c78c9a 0x162e326858a8efb 0xeda3b4c64d0ed1 0x193433c43b78c9a)) (q (w 0x1e0e32689048cf3 0x150a187c64d061d 0x193409a45438c9a 0x1e163268930826b) (w 0x9b2326c64d1a19 0x32fc271426d81f2 0x242a3c4cad30746 0x1cb430c47998bae)))))) (q (q (q (q (q (w 0xe841d181cb197e 0x17f448f472d9b42 0x1e623d5c9210eaa 0x1c4c50b87a70472) (w 0x316c65d82810db2 0x228c409879980fe 0x30047448a9f1252 0xb444389211926)) (q (w 0x1ed61ce872d032e 0x2b7a3ccc79904d1 0x27ac38b8ab90d6e 0x8fc19f806500da) (w 0x204c0a58799045a 0x13dc48e88a306f6 0x221c4908929153a 0xd44016872d032e))) (q (q (w 0x1963da8615073a 0x247459b81fd1a15 0x1ed4032837d06ea 0x2a8a032c39d0c2a) (w 0x1cfc0fb89f502b2 0x247405187ef01ea 0xbbc0cb88a3197e 0x324c39680650732)) (q (w 0x1a140fec02d110e 0x18c345890a86eb 0x242a3ccc3751252 0x1c140ac863d0472) (w 0x7dc3f780f513ea 0x247439f85b10146 0xb40cb88870c36 0xe6417787ab124e)))) (q (q (q (w 0xdd453389290e5a 0xe663cc88a300ca 0x8e2382cdc313d5 0x221c382804d1ac6) (w 0x13436c89988e0b 0x297c4f58dc303c6 0xd8c0a587051216 0x2ff409481391026)) (q (w 0x1e64451839914c6 0x221c49083751252 0xb43d5872d032e 0x344a094c06505de) (w 0x7f430c8a2704b2 0x1943d5802d197e 0x299c68941fd8252 0x4a40fe840f0d0a))) (q (q (w 0x367c01687ab00ca 0x25a458340659242 0x1160ce8103008a 0x106c08f8be50241) (w 0x35c41b180328253 0x2e220fec52f0bae 0x19aa12cc3a90756 0xe743ca82ef15f2)) (q (w 0x96443087b109ee 0x1a144708a9d0c7a 0x17fc4674375866e 0xdd43aa88de8733) (w 0x181c03f88f086eb 0x2dec3c4440f859a 0x1c140cb840e8e0b 0x1d4436f8e331016))))) (q (q (q (q (w 0x103e44d81030d9a 0x2adc47881971b59 0x1d4436f840f00ca 0x103e16681030d9a) (w 0x15f423f85e511bd 0x234c28d8239080e 0x4ac37587e71a62 0xea41d380f1004e)) (q (w 0x14ec26183cf059a 0x1c7424888d28f13 0x314c03f80951816 0x1c761d483a70f12) (w 0x238446f85b10655 0x202c1c08d811c4a 0x2b4c38282ef09c6 0x2adc39683a10746))) (q (q (w 0x130c1e78a1f0e3a 0x103c468853b035a 0x202a195c7031136 0x2adc3968705033e) (w 0x1d41cc832b032e 0x11fc29d432b86ea 0x1a446ce87e686eb 0x202c46a86250d3e)) (q (w 0x14bc29187270f0e 0x1b345db87510e96 0xeac1d383a50206 0xcdc19588b50752) (w 0x1a2c469868511c2 0x964540866e8703 0x130c2d888df05f2 0x234429d8c071812)))) (q (q (q (w 0x22d434288e10702 0xcdc2be83990656 0x376419c8b648703 0xe4a207c2f71b3a) (w 0x23540d58b470672 0x1145b2880b0d3e 0xce645a840f0fce 0x37f424f8bcd1821)) (q (w 0xbe446f8e571b92 0x103c3f3833905de 0x1d4439386df0e1a 0x22d425481030d9a) (w 0xce61c0889b0656 0x315403f8c0b11a5 0xef446a84450356 0xf3c1d483a709d6))) (q (q (w 0x19bc46f440f8a76 0x1b6c3aa8a5512f2 0x26d43e0827d04de 0x1fc0498d2d0ca6) (w 0x164c30283ad1066 0xbdc29d84c300ea 0xce4468840f0fce 0x22d41cc83811136)) (q (w 0xf3c46a84450656 0x9f61cc833911a2 0x234c13e8573087d 0x1f9c0d180f50dd6) (w 0x22d41d483a7081e 0xf3c1c0889b0656 0xe6419c88d10a76 0x1bd45cb812c84fb)))))))) (q (q (q (q (q (q (q (w 0x120c0b081868657 0x9f613e88d88673 0xe061d483a71cd5 0x2bea1ccc4c310e9) (w 0x12ac4fe83ad8f2a 0x103e1d483a50996 0x127e46b85fd11b1 0x13a429d427d84fa)) (q (w 0xea41d28e828ae7 0x1a4604b8a288ca7 0x23621c0c75b0701 0x9f4366c8db0bee) (w 0xc3e187857084fb 0x21fc19b8e6310c1 0x1b8a38ec49f04fa 0x1c743664037806e))) (q (q (w 0xc7462188608d9b 0x3c426688df0fce 0x234452184ab0ca6 0x9f443f83a9074a) (w 0x12ae1ab8b6e874b 0xbbc3c382851abd 0x23441d2840f0e96 0x233c2dc8c4911be)) (q (w 0x27042fb85ff11b6 0x1b341d483ab0afa 0x127c430820511aa 0xa1646c827d10fe) (w 0x15c21d2c57f0ae1 0x14743a783cf0732 0x17fc58b878b119e 0x23846ac863d04b2)))) (q (q (q (w 0x1a1446c857d11a6 0xea41d583a70d16 0x21fc36688df050a 0xe6624f886104fa) (w 0x15c21c0c3810f15 0x15f44e085b10c62 0x1e543d286970a3a 0x18f412c83590f62)) (q (w 0x1b34142802d116a 0x96613e887f10c2 0xa16341838111a5 0x9ec50481811abd) (w 0x96447082850c56 0x237c24f83991136 0x218436683a90756 0x236a0c0c27d10fe))) (q (q (w 0x23642be8c610bee 0x9f443f82050d9a 0x3c46e9425990c2 0x127c12c818084fb) (w 0x9664c48a588303 0xa160c789690725 0x22b21c0c9770321 0x190452a439985da)) (q (w 0x30521d3c66f0cda 0x280430343a988e2 0x1f940d087be8757 0x1e9c349440f8e02) (w 0x148428f8b4c88e3 0xfc4603449f8302 0x43c24843f18a76 0x24a409287d68c63))))) (q (q (q (q (w 0x190673681a50342 0xf8c26286491749 0x1e9c3b1856b14b2 0x60429186d912ce) (w 0x1926340895887c7 0x3872329c8af0a35 0x2f6c47f46cd8d02 0x1c76265856c8e03)) (q (w 0x2722266c4cd0ad9 0x2f82396c53906c6 0x34846d847898382 0x19661e786588f17) (w 0xfd40d585171245 0x13c442f4799918e 0x8940a047ab8a76 0x37c27581b91426))) (q (q (w 0x94c3578dae8283 0x2e400c841900aa 0x2b6428781790d32 0x275c36887a7031e) (w 0x14bc38f872112ce 0x124451140198302 0x245c3c040b988de 0x1a0c4ac4225918e)) (q (w 0x22b440d8bbb04a7 0x23bc24889028833 0x1f440cd8b73168e 0x248c38b86b70cf2) (w 0x1a0c4ac80b11d16 0x206c0648933109a 0x10643fc88ad0502 0x6040a4816702c2)))) (q (q (q (w 0x19e43e841679122 0x2cd40cf819b1246 0x28240b347b59036 0x1d451180cf0192) (w 0x262410740cf8472 0x2d944c5866c82cf 0x206c3da8b228f7f 0x2c62080b88f83)) (q (w 0x29dc44847d3800e 0x1ed43e081031446 0x1c0058c4118e6 0x22b4463835900ea) (w 0x120c60747c184f6 0x34fc2df87db84d6 0x1cbc4e082051ab2 0x68c3fc472f8afa))) (q (q (w 0x1cbe3978a228fcf 0x256403a87c10472 0x1f4c48185070182 0x1f0606980cf0626) (w 0xfd43038c630e7d 0x7bc081807f0126 0xa6c0f7823f04d2 0x8e403a87c11122)) (q (w 0x240c189800b04f6 0xefc48343138fa6 0x12ec20f829a8f83 0xa6e11c8313005a) (w 0x3564102843d04d5 0x7dc2d589448627 0xb6c114857b0b36 0x1e1c35a81430c56)))))) (q (q (q (q (q (w 0x1b6436d83bf0986 0x40c3038db71306 0x6a411989228977 0x1c25d85ab87ea) (w 0x240c06384590472 0x31e3e880cd08ee 0x260c26185711a31 0x12ee48187f90342)) (q (w 0x31c17785ab18ed 0x40c22c87d10976 0x288a063c4771206 0x31a227c093089e) (w 0x31e239844f0a26 0xefc13581f71a89 0xf2422244bb888e 0x288c25d8407053e))) (q (q (w 0x11cc22c80c700fe 0x31e23b89030206 0x3272239ca091445 0x33606680d31412) (w 0x8e44568281018d 0x1d434580cd1122 0xebc3ed85ae818f 0x35a451181f719a6)) (q (w 0x31c2be870705b6 0xa041668075019e 0x3360788239115a 0x146c20384950cf9) (w 0x281c1d7863b0906 0x25341778cd31446 0x25644638359059a 0x323225dc8ad0d06)))) (q (q (q (w 0xa042be84bb0f32 0x22b43418959118e 0x1fe40d1802e8977 0x8e407880cd0976) (w 0x31c3418959118e 0x3232017c8ad019e 0x33617b80f50346 0xbc06a80df0ff2)) (q (w 0xa6c4568239118e 0x33c063868312b2 0x1e1468c811e805f 0x1e543e888510342) (w 0x5b405c844f0d92 0x22b411c8d690e16 0x35c017868300ea 0x37c3fc80f501ce))) (q (q (w 0x33c063829b01aa 0x35440bd8cb08173 0xbf44ab8e891c32 0x37c3fc80b905de) (w 0x31c06780d501ca 0x9a205cc02f0536 0x101c23f84b9087a 0x3a24241823f0a36)) (q (w 0x45c17e895719f6 0x33c063800b0ff2 0x2e403a802f059a 0x192c3b440d785de) (w 0x35c0bdc1b715ea 0x8ca06bc02f05de 0x1f74336429b8a8a 0x5ea227c9570c6a))))) (q (q (q (q (w 0xa6c227817b8652 0x113e3418239020e 0x217c241820108fd 0x113c08b83f10e1e) (w 0x35a40b68a230f2a 0xbc05c80f101ae 0x31c2be800b000e 0xb344568239019e)) (q (w 0x40c5918252805f 0x15f451187ab1206 0x1fe440d88ad0502 0x8e401787b50832) (w 0xb9c1778284805f 0x29dc10280f10196 0x1d43da8c731446 0x141c060895906b2))) (q (q (w 0xbc448802d118e 0xbc448872f115a 0x8e406780c700ea 0x2e63cc87e6805f) (w 0x258a017c68b005d 0xc7c70c40c78c52 0x11cc03a40cb864a 0x35e017846e819f)) (q (w 0x2532100c4fb0c65 0x94e34089590bae 0x41c23c84eb0979 0x25a430342e79206) (w 0x16b42ba43f18b6a 0x8042ba441988de 0x9b42ce80168403 0x17c44ab8903009e)))) (q (q (q (w 0x68421781710852 0x1b6c35a89f70aea 0x1fe43f881a10326 0x24c3e885770402) (w 0x11bc52d841900fe 0xc1c07b8284802f 0x25644ab890306b2 0x15d42aa84290be2)) (q (w 0x22b401688c70346 0x5c448833712fa 0x5e3fc857701ae 0x5e00b82010aed) (w 0x23bc07b80ef1205 0x24541ac8263050a 0x22b44be864901ae 0x1fe40cb80d7066e))) (q (q (w 0x1f440df88c70372 0x3be1778017037a 0x22b44be83590f01 0x1a044ac83370403) (w 0x35c07782639122 0x6fc46381b90ff2 0xd6432440ef802e 0x3bc41e80748833)) (q (w 0x1fe44638263052e 0x35c00b81b9037e 0x1a3c06b868d002f 0x2bb419940ef85c6) (w 0x2824069828d197e 0x2c088802d00ea 0x288c00581111c16 0x98e07789590d0a))))))) (q (q (q (q (q (q (w 0x105c25684c70a79 0x1b6c31b86eb13ee 0x24cc23086a901ee 0x6043fc88ad122a) (w 0xa341318902851b 0x5c0b8856301ae 0x3bc4ac8685005a 0x98c0dc82a884c7)) (q (w 0xfd2077c0ef12b2 0x3bc0d187f90a2e 0x312a077c02d118e 0x176458c42638f0e) (w 0x362c04180850102 0x22b44be8e1b032a 0x2160818915109a 0x1f741b98cd30cd9))) (q (q (w 0x2140af8685030e 0x1b7c50b87870f2a 0x31ac3a8874b13fa 0x255c209855308c2) (w 0x13ac27e84411206 0x35c48a80af0986 0x37c00b80ef1122 0x15dc28b87d10372)) (q (w 0xecc35340858372 0x5065098141008e 0x6e62bb85f10ae9 0x2564279842912ad) (w 0x1fe407788910aaa 0x6e44818461010a 0x6e606b8915002e 0x15d2073c0e7185d)))) (q (q (q (w 0x76c47741b98372 0x2582146c94d0bfe 0x11ba199c8ad12fa 0x3a342748a2310be) (w 0x231c17b8333051a 0x6e40cb87f9037e 0x3bc44880850fe2 0x862146c0d7002e)) (q (w 0x20439386df0d96 0x6044128bb10ea2 0x14ac1fe8cd4882f 0x111435283bf141e) (w 0x23bc4a6807f0106 0x2eac093860702ae 0x2454499884d015e 0x1f02093c18101ae))) (q (q (w 0x365c2588a2303ee 0x49c36d86b513ee 0x105c26884c708c2 0x231c0de87d105ee) (w 0x1fc40dc8197037e 0x245400b80ef1122 0x1fe4426893301ae 0x49e1468903010a)) (q (w 0xccc093868512b1 0x65c0df88c705ee 0x2143fc87f10372 0x35c00b80ef1122) (w 0x17642cd86e8802f 0xd6c6dd4085886e 0x23bc223807f010a 0xefc1f084370e66))))) (q (q (q (q (w 0x2564294852d07f2 0x2e1c6c588250962 0x245449984610be6 0x27dc36c8a171036) (w 0x5c6fa818f0db6 0x11ba042c18101ae 0x16c43240ef8e1e 0xbec1a0835f0bba)) (q (w 0xccc140827f1542 0x1c4c40d8933115a 0x1a146fa818f0db2 0x144428e8b4312ae) (w 0x1b6450b8915172a 0x35c00b8df5031e 0x1fe202dc0851206 0xbf466983511672))) (q (q (w 0x22b41998aa105de 0x1c4c16686650d0a 0x5c6fa818f0db2 0xf2c170412781ae) (w 0x13a45a184b91766 0x16c22c812712ae 0x3ba02dc0851206 0x3be005800709d2)) (q (w 0x288a093c5d11299 0x1a4c3ee895701de 0x2564297850f024e 0x285c40d891500b6) (w 0x37d40c786d90f4e 0x21448180d7002e 0x255c33a88ac80b7 0x256403a87890efa)))) (q (q (q (w 0x66c46387d10cc6 0x16c0cb80a5166a 0x35c00b881b122a 0x11bc3878a2280b7) (w 0x240c00587f109d6 0x1e003805b0206 0x224417180d70d19 0x27c0bc405b800e)) (q (w 0xbb41cc8917035e 0x1fe433187d100ea 0x1d7407b87270daa 0x206c5c38b950eae) (w 0x118401688c7014a 0x1d453b8a22810b 0x231c05288ad122e 0x37d40038891005a))) (q (q (w 0xb8c07880d7002e 0x209204fc0071122 0x63c36d89f7168a 0x2454042851d013e) (w 0x231c05280d71bea 0x5c0038891005a 0x2794353408580b6 0x11bc32c8a22813f)) (q (w 0x240c274857d01df 0x155c0634127810a 0x44425e80d30aa2 0x224404289030016) (w 0x49c2b8805b000e 0x1c7c65e86ac80b7 0xa144b382a706ce 0x40c51a8045163a)))))) (q (q (q (q (q (w 0x24cc426889119a6 0x33a042c8c70336 0x214063c297020a 0x240c50d87d10466) (w 0x2bc2b884eb09fa 0x5c6fa881b122a 0x1b62042c05b01ae 0x2534619811183c6)) (q (w 0x37cc23782b300fe 0x13f4220828f12b2 0x14746fa881b122a 0x1bdc66941278952) (w 0x78c3908af105de 0x256440d894d1446 0x37d448a88c71be6 0x150c5d94179865e))) (q (q (w 0x11bc52d81790aa2 0x5c04280d70a3a 0x6be081828482f3 0x29cc33e889105de) (w 0x1b7c08e84428373 0x1a5c2b087af0846 0x11bc0dc863b0ca2 0x206c48a89591be6)) (q (w 0x1a04093851d1bea 0xb9c463832f02f2 0x35c00b805b010a 0x1e9c12988ac810b) (w 0x1b6419b8713142e 0x49e0e28576823b 0xefc1dd4179810a 0x296a0dccb2108de)))) (q (q (q (w 0x66c3e8846f0eea 0x5e426184410372 0x21401681c51122 0x5c6fa881b05ce) (w 0x380a042c05b01ae 0x24540168891023a 0xcdc112411d8ff2 0x12aa0bccdf51122)) (q (w 0x1c4c18182ff050e 0x1e4c36c8285045e 0x245c481822b01ee 0xb3419b82dd115a) (w 0x11bc511894d02f2 0x1fe459a811d118e 0x206c49980af010a 0x16c06b80171bea))) (q (q (w 0x224466981ae802f 0x43c067405b918e 0x29643244085852e 0x3764067c9670ec6) (w 0x1fe404289031a32 0xb446381ab018e 0x5c49180d7122a 0x31e2918648810b)) (q (w 0x7841f1410f922a 0x17443bd878f0bd2 0x2c4420a848d0e66 0x1324262868112b2) (w 0x1d8c08785691792 0x1b644b38a170f4e 0x248c48a8933168e 0x60433289030206))))) (q (q (q (q (w 0x1fe40bd881a821f 0x6ac0d2819f118e 0x5c49180d7021e 0x206a087c0851122) (w 0x43c31a8de70236 0x35c48a80171246 0x47648180851122 0x127a0bcc37f0735)) (q (w 0x19b42b48a590556 0x259c1ef89790ec6 0x2c845818b1b0db6 0x1f420bdc103168e) (w 0x1da40bd81a91c5e 0x24cc08e82ef064a 0x18d46f3881b12ae 0x245400b8923021e))) (q (q (w 0x240c042889101ae 0x334c0d5817a823b 0x255c4488933118e 0x69417e817a835f) (w 0x18d40d7811d0ff2 0x24cc481810f12ae 0x5c49180d7122a 0x127a087c0851122)) (q (w 0x15a452c82ab07ca 0x25e43b1866d0cde 0x2c0c58e86db12ce 0x31c491411d831e) (w 0x31e06b8915002e 0x268439e84130809 0x2c3c3fc86b1077a 0x3d407f8055097a)))) (q (q (q (w 0x63c0c8850f01e2 0x10c436f89d711de 0x2bc2b4876d0ec6 0x5c4918915109a) (w 0x2244063818101ae 0x31e042810f08f2 0x12dc0dcc97500e9 0x35c56a80c30092)) (q (w 0xef40d487d100f2 0x43c23c8107097a 0x67c40d81a50ff2 0x31c0cb80171246) (w 0xdfc065811a8187 0x231c3fc881b0186 0x31c0d581a5033e 0x12f2061c0171246))) (q (q (w 0x130c4b880c7820e 0x43c23c80170186 0x285c20a850e8187 0x2e545e486d9154e) (w 0x135c26d8523031e 0x1a043fc8959034a 0x130c25e80f1020e 0x248c48a8933015e)) (q (w 0x43c23c84a9002e 0x33c0c740cb81ae 0x31a067c1a501ea 0x32c06787f909e2) (w 0x224408784790186 0x248c06b8915010a 0x6043574085802e 0x31e0c086b08187))))))))) (q (q (q (q (q (q (q (q (w 0x1cca065c1810761 0x60450740cf8302 0x46e0c08734821f 0x1620f0c1810d49) (w 0x60451d40598302 0x8ae0c08566844b 0x2c22129c1811745 0x604058427f8302)) (q (w 0xa1e0c082d28163 0x14ca126c1810499 0x6040ae428d8302 0x2ee0c080ba82bb) (w 0x862147c181090d 0x6043ac42198302 0x92e0c0824a854f 0xaba044c1810111))) (q (q (w 0x60400142af8302 0xace0c087ac8007 0x380212bc18104ad 0x60437e42d38302) (w 0x4a60c0812885bb 0x231a0c0cc8300e9 0x1d82171c9230356 0x314c5878479162a)) (q (w 0xbb604a876085cf 0x36217fc33511c5 0x2c17240d98016 0xa66016829885cb) (w 0x2faa096c6f50259 0x2c0f9417382e6 0xc0e016894a83e7 0x3a521adc4a90a31)))) (q (q (q (w 0xb344924367805a 0x14ec46e8b0e8733 0x103458a84428763 0x269c3e584b48777) (w 0x40c4fc8b4687c3 0xff60818bd887c7 0x10166738c7f0c35 0x23144558d0712a1)) (q (w 0x2a3a206c953111e 0x11646db441794ce 0x113e17e8128888f 0xa0c087c1e1021d) (w 0x1d2141c2d714fa 0x2cf43ff4473811e 0x233223cc1970c82 0x6943ff81ab10b2))) (q (q (w 0x1afc49481a90fae 0x2a7c03a447988f2 0x19b431082d6890f 0x1bcc0fc448d85f2) (w 0x814601449f8236 0x2fba25ac0750953 0x2e405244b79372 0x14c1ca40a5918e)) (q (w 0xbdc07a833280a7 0x1bac3898bbe8173 0x2d1c23083338db2 0x15f43d5804d0206) (w 0x12ee14082cd129a 0x11ba262cc5311c5 0x1fe42be8a230f56 0x25f458d88e30172))))) (q (q (q (q (w 0xa1a05cc8ad0502 0x92434c44c78102 0x4c0ae424986c2 0x2ce02881210166) (w 0xf9c0098521051d 0x48408f85690ada 0x14438586c9139e 0x69424082d7163a)) (q (w 0x55c094415d81ea 0x26d42b4856d0026 0x1adc4e78121031e 0x4e07a81a50d92) (w 0x55c290862113b1 0x1bfc0f080cb0512 0x124c06e86c10d86 0x47c1f48015016a))) (q (q (w 0x2d615581a50242 0x14841f282830175 0x15a42b681570036 0x259c3b6818f136a) (w 0xaac05a86c50d96 0x1c2c53f866f05b2 0x3d40ae80130f3a 0x1fa205ac4dd034a)) (q (w 0x138a05dc8f305fa 0x78435540cb95a6 0x5765698d6a81bb 0x36520f0c32b00e9) (w 0x18b40cb8b7b0c96 0xdec71c42838ac6 0xa0c716428986fe 0xa3e2b189a70507)))) (q (q (q (w 0x2a4a155c47b01a9 0x6ac44c408f811e 0xfa60d588cc87cf 0x2a471380731aad) (w 0x23c4bd8e37032e 0x268a047c563134e 0x19ba240c5230e12 0x1c343ca826d1716)) (q (w 0xefc257875113fa 0xbf407c857d0bca 0x35a43458a6484db 0x19b431e87448927) (w 0xf3c249816d0f2a 0x13434182fd0bca 0x3d42be802d04da 0x23942fd89148927))) (q (q (w 0x135e07a8b1c89a3 0x135a26dc967031d 0x121462144d785fa 0x135e14084d6890b) (w 0x13ee55089b70b69 0x1c5c4d58d7d0681 0x85c627450f8e16 0x9ac13481f7045a)) (q (w 0x143c35b819100fe 0xa044798dc7116e 0x136408742179102 0x15ac20a805508be) (w 0x6445ae8de50ad2 0x149435b875b139e 0xbbc0fb82d4821f 0xd44116839d04ca)))))) (q (q (q (q (q (w 0x1c2c38b8aa10682 0x3a8c0e642d58502 0x22ec0ac8898839b 0x42c01d8dca882b) (w 0x144e291871888bf 0x6940cb872902b9 0x158c1c6843b0ac6 0xb45318e3082bb)) (q (w 0x1d460187e88a33 0xdec6b5821f1566 0x14640d28a99155e 0x158c3168e3b02ba) (w 0x70e0e187ee82bb 0xc0c0f5825b0fe5 0x200c1d082bf0716 0x32ac3b5425b824a))) (q (q (w 0x70c12d84f50332 0x65c1d082bf02ba 0x65c04f81251006 0xdcc5bd873e813f) (w 0xe8414483a3043e 0x5740e181970342 0x574032809f1616 0x3a8440d409f80ea)) (q (w 0x1f442fb8e4282bb 0x96e0ae819b043f 0x1d2144ce97013d 0x192c04f43038116) (w 0x4b403a438b832e 0x13d6717809e825b 0x27c27a837b0259 0x1466271807489eb)))) (q (q (q (w 0x14a63b5819f1239 0x1d2295c5f71241 0xe2c294453380ca 0x2abc675828909ea) (w 0x13d40cf815c8a53 0xa242948da10a52 0x2e5c04f44f59c96 0x14a614484f50a2a)) (q (w 0x42c3af803d0011 0x65c2b78a82807b 0x41c06c84508a7b 0xa2427a8515013e) (w 0xdfc19286e481b3 0x14f404f45438a2a 0x14f606c828909ea 0xfe277810b007d))) (q (q (w 0xfbe27783ef097d 0xfbc02383250a79 0x11e06c84f5013e 0x11c09e85430741) (w 0xa2427a852901b2 0xf2023c197013e 0x1454294804716f6 0xa2427a809f032e)) (q (w 0x240068450807b 0x3661e5829e808f 0x14a40cb8179008d 0x27c28a803d01be) (w 0x4f61c5828909ea 0x4f41928bfd008d 0x145404f803d01be 0xf614484f50a52))))) (q (q (q (q (w 0x29a023c26500e9 0x273204fc07908e6 0x1dc14f8009079a 0xac053400980f2) (w 0x269a053c1970076 0xf40cb80a70aee 0x29e01e81970df6 0x4f601e81970df5)) (q (w 0x15e4319817d007d 0x4fc0758008807f 0x269c01d845f028a 0x29c09e810b007e) (w 0x25aa004c03d032e 0xf40cb80090aee 0xfe1f388a28013 0x25ac4d3803b013d))) (q (q (w 0xf40cb84eb077a 0x49420740098012 0x27e3b983dd0077 0xf72004c03d0012) (w 0x292053c773024a 0x179a085c54f0bf6 0x58428d413d8bee 0x17dc052413f88ee)) (q (w 0x3a41c4825d0c32 0x5942f381090312 0x65c09f867100e6 0x269c4b587730012) (w 0xfda084c68f007a 0x398449185bb0796 0x269c3b980430bf6 0x1d20a2c03d0a9e)))) (q (q (q (w 0xef401e8145011e 0xeec3b984830a92 0x25ac00486710212 0xef4660408f807a) (w 0x23c08380df0906 0x25ac3b981090a92 0x11e2047c03d134e 0xfa449441098d06)) (q (w 0xf40478683028b 0x151c710829e811f 0x65c03980670816 0xf44d3896b0ee6) (w 0x120c021864c80cf 0xae40b541798a92 0x11dc64d8179030e 0x65c033867101be))) (q (q (w 0x269c4b587730012 0x19c2033c68f007a 0x424033816502c2 0x2401e896b011e) (w 0x15140cb88a880cf 0x19c01e803b00ce 0xec01e83188077 0x130c29d403b80ce)) (q (w 0x1e003876080cf 0x1aea047c1a70f9d 0x84c1854109807a 0x236328808c82cb) (w 0x65c2078b3d134d 0x128403a416b807a 0x186c67985ca82f3 0x17e405280750126))))))) (q (q (q (q (q (q (w 0xf45ac842b02d6 0x3474326867082fb 0x25ac0be83b30086 0x2401e819716b2) (w 0x24c054404382d6 0xa7c03c819700ea 0x25ac0b584ef09ca 0x29c01e804309d6)) (q (w 0x232a021c03d02d6 0xf404f40a79d0e 0x1804215416b9d2e 0x10c01e816b0a9e) (w 0xa7c0688e068087 0x41c06f8a4d097a 0x10ac2fe85e682fb 0xf40cb86130313))) (q (q (w 0x278c08440438086 0x2934319829f0846 0x13bc66041098086 0x153c01e862e84bb) (w 0x13ac5c286ba8513 0x42403c817d030a 0xf40cb825d053e 0x37c0218a4d020e)) (q (w 0x269c27581408213 0x2401e81970212 0x42601e8e99020e 0x28ca0a0c5c717ad) (w 0x8b403a80350116 0x18f454a8b710502 0x6ac0ac814116c6 0x4243388623134e)))) (q (q (q (w 0xd6428e854f0012 0x191424c8145007e 0x10c01d853b0092 0x2d3c01e8b5912d6) (w 0x22e021853b007a 0x14ec01e8b590215 0x17ec2a7410b8086 0x18640b7872a8283)) (q (w 0x5bc054417d8da6 0x2a7400640a9830a 0x42c0be80a901d2 0x4243388073032e) (w 0x2d644d3896b0012 0x10c01d808b007a 0x22e02080ac8077 0x2408483030ce1))) (q (q (w 0xf401d84eb134e 0x2a462982888153 0x10c01e803b09d6 0x60a01dc03d013e) (w 0x1d2021c0e906ee 0xde46d586711a6e 0xec004819700ee 0xf44d3896b0ee6)) (q (w 0x27e09e82e280ef 0x269c03b808b0019 0x1dcc4b581630086 0x2a601e81970076) (w 0x57c021808b001d 0x240cb80a90ce2 0x269c4b587730076 0xea2021c077007a))))) (q (q (q (q (w 0x10414f800f0522 0x57c08380df1982 0x1e433883bd0c9a 0x269c03b804300e6) (w 0xf40cb877312d6 0x19aa004c03b0012 0x5ac004403b8722 0xf60d3861e8013)) (q (w 0xdfc1bd8c6f1ad9 0x17ec47640418ab6 0x1040cb839a8087 0x39246b640738ab6) (w 0x1041e08073063e 0x6943fb40418ab6 0x6a43e740418082 0xb12020c23b0082))) (q (q (w 0x1ce2788be70a76 0x288c19b836700e9 0x732039c32900e6 0xcac1b383a31802) (w 0x288c03a87a30f12 0x2f9c19482c50a76 0x1ce2b1807309e2 0x1a2c4a980631225)) (q (w 0x43c48940778d0a 0x254c07f80fb0d06 0x2c403cc2d5103a 0x1dc45582810296) (w 0x22e03a832b1032 0x158c49788491446 0x2544016888f0082 0x22c23740a980e6)))) (q (q (q (w 0x24bc42480a90a76 0xb444780410ac6 0x1e2045c07312a2 0xcac40c814b0e5a) (w 0x223c020892f1092 0x130c0398951005a 0x10a039c0750116 0x10e2be894d0f56)) (q (w 0x1cc455807700e9 0x10e05485630086 0x289c039c05f0c31 0xcdc195841700f3) (w 0x1a04021802d00ea 0x22e4a18a4f0086 0x24c4a988630901 0x11bc629868100fe))) (q (q (w 0x10c020894d14b6 0x37e404540a98116 0x1d419582ca8117 0x2a404588ed0862) (w 0x10411c891302b2 0x10c19b88ab0086 0x1d8c36685688087 0xcdc455899912ce)) (q (w 0x223c02189010082 0x11c2045c913005a 0x26640bb86d90c12 0xcdc45540a98206) (w 0x25344a980a9015b 0x1b346fe87fd0c76 0x132c4a883290cfa 0x223c020808b0986)))))) (q (q (q (q (q (w 0x244c0218901005a 0x254419483668117 0xcac40c8de70996 0x22c19b8a2300ea) (w 0xb444780431202 0x33fc40c408b9226 0x2e54265814d12a2 0x1043428e1d0e9a)) (q (w 0x1184016888f0206 0x10c48089130116 0xbbc59288188153 0x18dc58d8e1d0a4a) (w 0x2a4455828102b2 0x104489808b08c2 0x223c02189010206 0x22e3418043805a))) (q (q (w 0xb6c107835d02c9 0x1ad43b18aa10492 0x1b6c4b387130f4e 0x40c5a38b1b0db2) (w 0xefc60240a98502 0x2f2074c565088a 0x31ac2b683df003a 0x31dc0288103180a)) (q (w 0x1c2c4e7874f1636 0x206205ec28116ca 0x24bc42480b103c2 0xb444788ab0502) (w 0x15b2045c08b12a6 0x9fc15384af07be 0x6c16d41098a6a 0x40c4b3816d0c0e)))) (q (q (q (w 0x10c345808a8217 0x9aa021c0430472 0xb12015ccd90056 0x11b42c8877f0776) (w 0x1cec237408b965a 0x4fc21e88f0821f 0xf1c29d84831446 0x22c23b84b9021e)) (q (w 0x24bc42480b11032 0x22ac140868312a6 0xac016888f0472 0x1fdc26e89510d16) (w 0x130c2b1804319c2 0x25343aa89428057 0x22e47685fb0c02 0x124c61540b18776))) (q (q (w 0xb411c8ce70c36 0x1fdc4478b5f000a 0xeec476802b0086 0x16058802d12a2) (w 0xb451187a300f1 0x7dc50189b48163 0x3e4134826500fe 0x223c02187f71202)) (q (w 0x9843bc413f805a 0x30141df89070b4e 0x8fc12a839d05de 0x3e4002802b027e) (w 0x15f402187f71202 0x223c34588ab0502 0x8e404580b1005a 0x288c62a8374800b))))) (q (q (q (q (w 0x144a685fb11da 0xb460480788117 0x43c11c87a30afa 0x2532002c0050116) (w 0x1e64a185f90c36 0x23c4045c07f1369 0x16c4337879f0dbe 0x17e44a685ef00f2)) (q (w 0x1fdc4a882fd1286 0x14016888f0086 0xac11c84930056 0x10c3fb800512a2) (w 0x1b5a002c02d111e 0xfcc2668433086a 0x1e65dc87ce8057 0xaa058c5b1062d))) (q (q (w 0x10c3fb89010082 0x2ffa015c02d111e 0x18c3b688ab0dbe 0x158c3028e2b14b2) (w 0x1fdc00289130082 0x18e016888f0086 0x1db436f8bff0159 0x1043478a59028e)) (q (w 0x10c3fb802d111e 0x18c52780051226 0x115403c40ad9202 0x56440c8b030706) (w 0x1448980411bce 0x223c02187f701f2 0x254c34288ab005a 0x2404031894d015a)))) (q (q (q (w 0x35a40ac817a80c7 0x379c00980b50e16 0x24bc424806305fa 0x3e400289130082) (w 0x223c02187f71202 0xfb2009c02b005a 0x186c1ce8593044e 0x92c4a686030d42)) (q (w 0xe0c5dc87cf08aa 0x244c4978e1d0a3e 0x223a015c8ed000a 0x10c3fb802d0116) (w 0x10445528a2280c7 0x18c2228443079e 0xac2b4876d0dbe 0x4c002804117f2))) (q (q (w 0xb4478402b91da 0x1e46298a2280f3 0x15b43b686df00c6 0x23b400980410056) (w 0x15a45ee876c8027 0x10400988190a4a 0x10c3fb802d111e 0xaea009c0051226)) (q (w 0x254c30d89510b62 0x273c16a86810eaa 0x2064165814f0ad2 0x10c3fb802d111e) (w 0x17bc03b88ab1226 0x4c2fd894d085e 0xae2b180050082 0x1c140dd879b0f9d)))))))) (q (q (q (q (q (q (w 0x253403b88ab0056 0x244c2b180130bf6 0xba45134013800a 0x2dc3aa86430c2e) (w 0x330c03b8e2b0d1a 0x244c01686050d42 0x1374237802b92a2 0x4c26180430fee)) (q (w 0xac0ed8563000a 0x4c2618ce109ba 0x1402187f70ac6 0x11dc1e8877e800b) (w 0x4e1dd84bd097e 0xeb2002c00500e9 0x25346b4802b82da 0x1446280410c1e))) (q (q (w 0x8542cc85b68087 0x1ddc34288ab189e 0xf9420d8953019e 0x19bc53e856d0c7a) (w 0x5b44bc89cf0cda 0x24bc38f87230e4a 0x1446280410c1e 0x7dc076807480c7)) (q (w 0x183c4a6802b189e 0x7bc00288c50082 0x1a2c206402b9836 0x18c01580779c3a) (w 0x140208665059a 0x35b464980768057 0x183c4a6866500c6 0xb3400288c50082)))) (q (q (q (w 0x10403b402b8056 0x88c03a80ed000a 0x7ac33282cd0c36 0x18c307894d0056) (w 0xae00288c50082 0x18e2c98bb30ae1 0x1d203bc28105b5 0x10dc1f14079846a)) (q (w 0x23cc23081590dd6 0x2d2c03a408b9232 0x2de4128918815b 0x8f2087c35913d9) (w 0x2d209fc8bb082a 0x5642c281151056 0x33a411e869d0a12 0x2f208ac4610e9a))) (q (q (w 0x273c1ad84cd0836 0x22144508d690e16 0x2f608a883f121a 0x181a08acbd31049) (w 0x1d20a3cb470166 0x5c405a414f9b66 0x21ec41588a505d6 0x18342cb85b6816b)) (q (w 0x1484067822b0eee 0x12b42b48a5908b6 0x25e44fb876307be 0x1b6c4b387a11606) (w 0x221443d897302b2 0x33e17e83091112 0x1b6c08e89791bf5 0x113a0b2c97302b2))))) (q (q (q (q (w 0x48416c8569002a 0x554365870d0ec6 0x2c84579875113fa 0x5d42b440159a46) (w 0x1b2c3b1811f0166 0x543a889fd0dbe 0xbf46918b210dae 0x21ec6b8823c802b)) (q (w 0x4fc016817f110a 0x2094567891a8167 0x12b208fc7510f3e 0x25e435a89f7091a) (w 0x4fe6af80748243 0xbdc56e81570431 0x229439386df0d96 0x1d4443d88991056))) (q (q (w 0x55e07b88251c9e 0x1b2435b871f0431 0x2c74385816d02aa 0x228417b82811ad2) (w 0x20fc48688bb110a 0x24820abc0f702ae 0x289c03a416b800a 0x7e406186f082df)) (q (w 0x5d64bf890a82e3 0x35a402bc38f00ad 0x1c7c085822482ef 0xa041388bef00a6) (w 0x5345ca417d86b2 0x27dc09080b68307 0x39ea05bc9f710e6 0x2e520c2c6350996)))) (q (q (q (w 0x11840ac893b05ba 0x83426584c90206 0x2fba0d4c2ff1416 0x1c9c38686b902ee) (w 0x19bc4c58c4e82ef 0x40c03b41bb8b62 0x7360818e4e80ef 0x76e44681031769)) (q (w 0x223c462899b1155 0x266445941eb9226 0x15e20f7c91b112e 0x22c45842158c66) (w 0x5fc402408b8206 0x8661ac8b8d09f6 0x1cda113c63d0e6d 0xbe4022422b86b2))) (q (q (w 0x8d644288111232 0x29dc38f80f109b5 0x8ee4098357192a 0x8fe43d82eb1161) (w 0x47608182f90239 0x148c0b3c1671331 0x25642fb89528497 0x9761df8c3a84ab)) (q (w 0x24ea132cb6d0c0d 0xd6455042719bf6 0xa26465889512be 0x19aa15cc0f114ed) (w 0x1a7c3f6427984f2 0xaee45d83d90346 0xb1608688af1a1d 0x3a4c19e82ef0c39)))))) (q (q (q (w 0xb2e4b986d90e26 0xb564f58e1d0861 0xa1c22c80871815 0x136420082dd097a) (w 0x3ec07f88e30986 0x2c7458d802b01e2 0x10c414082f90a3e 0x27ac424892f10e2)) (q (w 0x2d3c0ac85ff085e 0x399452e842f16f2 0x21e1ac84fa8057 0x357216ec2051191) (w 0x1c6c2888439086e 0x56416e80350206 0xf8401f8b6308c2 0x10bc01580091b9a))) (q (q (w 0x9e4142402b80ea 0x36c4690803884f3 0x9e201cc2051abe 0x1a8a13cc7310f3e) (w 0x12141eb83510cbe 0x9e407888fd14ee 0x16c4170803905de 0x2e4c4e08bc31a16)) (q (w 0xb2a01cc2050afa 0x9e60ac83590572 0x22ac0ac80390d19 0x1d42ff842f00de) (w 0x398056 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,143617366974359995321851920390),(2,12952879201),(3,72543850833281343355224119),(4,1761313),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,8080646800015688384618),(10,1349331213576586159108473548230447996395003926),(11,131956496031856),(12,436943330585811472800078864689718356033551),(15,1035928528602734689),(17,1121523315909451977),(18,1035919732711039073),(19,14161666199),(20,1121520014421336178),(21,5030634338628280907314667169996879),(22,1581239),(23,1080984320984899696),(24,9150517408498885935224),(25,567608602161276519391595796357003050434577),(26,12214255649),(27,517287690242628605853346771535619414253600),(28,337600155664720394682305486011256250425376),(29,63145956778113885530151118148204986424),(30,74960485185565614680776737),(31,1008911882129981473),(32,7114334241),(33,2454456320291001043248023547076630),(34,3210026235240592629789),(35,1392806),(36,995415378846400626),(38,14362787926),(39,12618117929805699014681),(41,284745856294081232413839851546),(43,6368961373795884011951493940174897),(44,156547503123621811077211596800599508926496),(45,5030631850959625708466891609341978),(46,837753100084658209),(47,1941675),(49,139103322177639),(50,123158255755360),(51,127008023109721),(52,1139547611030298790),(55,127005874872384),(56,75264635128894884081246356),(57,1974443),(58,174),(59,11437499287489785290790),(60,12550774955),(61,9150598484287764537398),(66,1080944732324888602),(67,309521584070432314625576140826),(68,23575307942155871548686342),(69,5030577385829285130382779829641248),(70,9187514493733734596722),(71,79171951271969),(72,9298276029016866521177),(76,614090803558139171936910303347),(78,131954281111616),(79,131956429291553),(81,106115490029721),(82,131954281152545),(83,1116998270905679905),(84,11419263970625660083318307997484852527579189690392),(86,136904701427881),(88,576917841703399130297805307929),(89,37388959407294623852919784174948450329),(90,304929226564942226107381250618891893669913),(91,69955653855569445169670854628402978838),(92,4868318102952823195203302299459616),(93,9150512885651294593079),(94,167636614816232281719457502895606133460501026836783126),(95,15503646784),(96,16980508762),(97,1823976541990764550),(99,1841990940500246534),(101,869290946894037152),(102,4612203968122623287321),(103,2431034426963218458592736658320667791662981142),(107,131956093378672),(108,1040449725651321031),(109,1135012671697158205),(110,247603725516224686323537100806),(112,1013416029835419671),(115,4462657536921223530864991035064458),(116,281777395940179522902717084389051325669398),(118,139099966374054),(119,1117024664151597271),(121,1085494517682266254),(132,67797768039999964398932169738355474454),(133,15237402448291596337159),(135,309521584070535900715809177632),(136,86745039725303814443991066),(138,284753715345052498620337020950),(139,117659959230615),(140,9187460451637516640371),(141,1837523629186318408),(142,164715609117155299606560010454332373991450),(143,71783423479384008735369059903935291414),(144,1042382087327481035551121268758),(145,12282314921),(146,123709487816849),(147,123709555220633),(148,25577393817150391245278141298661327990851740188678),(150,106114952962201),(152,7626810007714493832351594782195768),(153,123709823656093),(154,123709488111773),(157,8523368653384993406999),(158,123158188138529),(159,127005942538418),(160,1008919579114479649),(162,1135030264285593633),(163,26127463994133959314335415796021730888257324130326),(167,1117024664487215239),(171,4422040718792915483331490442641433),(173,12618505269611430862870),(174,16107405340),(178,20106885871129542798751118058454253590),(179,299610809352798466244438581280),(180,2312442299146564760276648040136722),(181,15033966698),(182,3383607),(183,126456052400296),(184,30829084315358019092299782),(185,554663031141388825653586690108),(186,1008926175781453851),(187,71947000857817277339220382600986361878),(188,13892927633),(189,164715609117155299606560010449384571666458),(190,4560672553392917500983468777805583707694972960),(191,123707273224246),(192,102815814008966),(193,3394610782210772672534),(194,74962256262186360202010711),(196,126458871152673),(198,1445724207648178236),(212,528159444072965385446566491709793819385888),(214,16175046873),(215,337599988720117791765793691190697963216922),(216,14564114486),(217,8302012232496138797080),(220,13893189777),(221,576916632556178036795283791910),(225,118207701319704),(229,1085473625619161248),(230,34759975017706603835482144),(235,11409776786),(236,91819019944070),(237,126456051720215),(238,842273747645841542),(239,124804368777350),(240,12953297049),(241,126035128862779262621941786),(242,74961702832842558533795992),(243,95117554827398),(244,99515601338502),(245,708167596012794008430151737431),(246,1135020366264770651),(247,708177872841491424612241301536),(248,136905372631213),(249,6899897531317059977249),(250,9187564036076602826866),(252,1324114368224616454),(253,12282306727),(254,38094624035527350563445387791072573259206917070865),(255,69823509827029160740732951),(256,594277112176903336191989309465),(257,12550758539),(260,1040455772629557383),(261,69823804979453883109982376),(262,9150593986729276547159),(263,12987052816778924843040),(264,6491138615640113003696900110884896),(266,1013428676837245085),(267,41210246521134731971382225831572275226),(268,306284372701349540659086563992056210128922),(270,113262180835386),(271,1080949682139832336),(272,6457063067064403083292),(274,1842004685469474822),(275,2535600816705940878208092799950874),(276,128102769434758),(277,2535588437305548024408092587778074),(281,123709823656089),(282,614084152658035067495995940923),(283,113811198943371),(284,1794162),(285,38386002091179614443146245989051138074),(286,36574249204354882725953561),(287,614085967375191324308167426106),(289,10589363421503380185110),(291,128105588318377),(292,114859537981668596111482906),(293,309521583406466636955775328288),(294,1751932692922064902),(296,1116998272919207993),(297,33853944816845430664527916),(298,16913399932),(299,64470093344386203849759068954793607185),(300,10588994101595125514272),(301,131951865495585),(302,571996606923162335193107718166),(305,126034796857414182844719159),(306,3209985700643714891790),(307,11409866894),(310,69819930712773014048923673),(312,206724829847640),(314,37783396492999085485940824),(316,571983612963016482072044199968),(318,1040432130980995095),(319,15053106169082507141192),(321,106112536551457),(322,2398346976348357214230),(323,1751930493898776586),(324,6369300612286909530330409959120922),(325,102816686727334),(326,15052993577442286829597),(327,9664471073),(329,1116995523670302840),(330,7505115550092362133623752429551632),(331,100617327632498),(332,1013427576855863319),(333,1013430325634900121),(334,819754100241612915),(335,14228750536),(336,1013416031648391321),(337,76171218898710356179648657),(338,8891893643514170794013),(339,15052993577442018517068),(340,139103321718937),(341,4422102624257213091369524367876211),(343,47688082829932397421023843468236267546),(344,114859759342597481028821024),(345,117578587760863920963895313),(346,8301904116418267545624),(349,1013429775811428385),(350,963884133134033035),(353,75264192533143952200892568),(354,4361178633794204558129948974129241),(361,2535548817784198423395765091368994),(362,5111721883151878502185114070679578),(367,13892706439),(368,139103322218696),(370,6899897523071393882256),(371,594281042256097556076757401712),(374,72543186917134474973069424),(390,1585329197751664657),(391,1139537714419007695),(393,8523413689382676652207),(394,1392782),(405,106114617417881),(406,37782289463144991978422286),(407,12886179873),(409,5821316502922524411052459575951382),(411,1532018),(412,66196068168295132548989075),(414,11585118278275161350194),(417,126457663193152),(421,4422040718791956252649551070421024),(434,1012672734756945604285275889698),(438,851283145655648413),(448,2398328957551801221134),(450,1121523315305160857),(451,9335151509361906786461),(460,435601975798364899486815421310841001345046),(466,123709756735688),(467,511804786755282129721090455014657052999714),(469,1400667316559282190),(471,1121523315976560841),(472,69823509831548701609443443),(475,123709756276889),(477,14698537099),(478,119311441690777),(481,139104395829448),(482,927847086555775009),(490,1040455773166362759),(492,981890282352754721),(493,136904298930380),(494,105563586494497),(496,12886081569),(497,3210102802481504583706),(502,74962293196215708481609896),(504,36573216069578322816008206),(506,1080969473349779489),(510,131953609859095),(511,104579684157854059468644434),(513,1558304301049856011),(514,1085476923818500235),(516,132505782575302),(518,792357796619728951528634794016),(519,105563317993505),(522,981890284365807643),(524,8854950627315118743611),(527,106115490029747),(528,1139547609419407541),(530,36574286156377732552253472),(531,702604427185627164),(532,1121520017105748125),(534,139104932905062),(541,1008901434487865377),(544,123709622419609),(547,7784917850759610236942),(549,12987052816778052313120),(550,871584748658467005220858331168),(555,1085493968396411014),(561,2332724718724998253256490438705158),(562,69521130730605173451858054),(563,12470404365078758055954),(564,13893066891),(565,846853145309220564801958363154),(567,1966286),(570,117112149532786),(573,981904030141407347),(574,136905372631244),(575,136903762043084),(577,121510733349021),(579,12684992654),(581,9298280541962477576307),(583,1116992773347090489),(584,8523382168583599734931),(585,571994493959457799185333936153),(586,136903761952921),(587,123709555277981),(588,139103053611165),(589,98968060395688),(590,1085495068377948360),(591,252569994259103259348777099270),(593,1035949424625729650),(594,132504104575136),(596,1040445325658415249),(597,1414166021082071069),(601,139103321989273),(602,127007486042257),(603,309504657079788835163043348512),(605,326709457901316846739336619137668313514010),(610,1040445325859471446),(611,14351814606018777849871),(616,131956026753114),(619,36574249060222102464053273),(623,136904298463389),(624,1139543211977154775),(625,98967791960232),(627,927847086824210465),(633,37783396492984790827851801),(635,869298644482121896),(637,299616248522722925113529073690),(639,213862125977699),(640,950359589014364275),(642,510087513450045767830324166678),(646,537320987417808517285672173590),(647,1059729568597298487592818720794),(649,114852565094406982325723196),(650,123155772473377),(651,123705595469969),(652,12081004712),(659,4125806661722910743014263376384913609589063714),(661,15033311328),(665,15033966688),(667,1950108668578209806),(669,127008090284239),(671,1085494518890602715),(672,98967590625448),(677,127005875363982),(678,8486466158039527440518),(679,1008919579114192929),(684,1117019166458962054),(685,105560230600737),(686,1135030266232520860),(687,309519165554827392302450876430),(697,1121523315909517519),(702,1859699),(703,123709890977992),(704,136355079839911),(709,9187564043223227007144),(710,5132066196709777698117437411999896),(711,9298276029017134923869),(714,75264524637605818181296335),(719,15436611648),(720,9298276038363789746376),(726,1013431426086076558),(729,13893034119),(730,11806461178467179749408),(734,76170591286023999340290080),(737,100617461899411),(738,86447494099214436525146126),(740,118211393167499),(742,9150666051479267508390),(746,1121502422638174368),(747,940939013525403961419945697309),(752,1135020366264541245),(754,571996609764109550677863374870),(755,123158188081185),(758,1139547611097399503),(759,1884366),(761,104576695600647841765367834),(762,299610809352780439751368302624),(771,1288077325875019790),(773,37783101264017565484982304),(775,36574175444400737622622240),(776,864770300876505137),(777,136904298913952),(778,15436873824),(783,9150449851753615007760),(785,1008926176184057889),(788,127005875388566),(792,8523382168583600005267),(794,9150666047630171045977),(796,1121498023584948377),(799,123708950913169),(805,106114214789273),(807,36574175444400187866800160),(809,4462672391598191393412995985096819),(812,74962256293718162717466831),(813,131951864848417),(814,1135043461982355571),(816,1135041810500321395),(817,139103321661585),(824,8265006116423945207841),(828,123709756219537),(832,2072690),(835,16107372568),(836,1035933477075992609),(838,138553096355955),(840,118211392954503),(845,9187514496482983665868),(846,36573843362474465589395478),(847,15100780697),(853,14315123789751604543522),(854,2312442300355490579888528234397714),(857,15089887040847405711394),(858,3449143),(859,3514655),(860,3547451),(861,123159128309793),(862,126453636219014),(867,1139534415279685789),(868,3514649),(869,3547417),(871,1292586425544015904),(872,3416349),(873,779210707002597518),(878,1121530462063755417),(879,3547423),(880,277328793864097631546246447120),(881,7708108006276379231926934898696224),(883,11806461178465904492561),(885,3357676757270472687638),(886,3186983),(887,130872676851656352961331255),(892,517276387849255355810583870719605722005521),(896,8486511197880870289497),(897,127007485976711),(898,869296994409250973),(902,3547447),(904,3383611),(905,3416379),(908,14020088512500852293692),(909,104878779481598909382877239),(910,12987052816778589241376),(915,3547457),(918,309521584070576445756839034909),(920,1950154857059188758),(924,1716003957300428888),(927,102266326843558),(928,837770148085883052),(929,3187027),(930,16913121404),(932,98967590600871),(934,284755528881373903497283764246),(935,3514711),(937,846825948315481241548315213846),(938,16712081639),(939,3394610782210772647950),(944,1080944184179867760),(951,1116972981198831736),(952,75264524637605818181214408),(953,123158188458017),(959,80273610948714),(960,292766964819116057),(961,8523409193480435769459),(962,136904298733725),(963,3416435),(965,6863017558367844589683),(968,74962256293718157952106630),(979,3416445),(980,1013416029835837468),(981,72544072590571531473723507),(984,3383667),(985,37783212025546253091217437),(987,113812742193227),(988,623997043586536433429639331955),(991,36574286084332232873795634),(993,927847086018904097),(1007,9298280537012527595635),(1013,15201202550773226414105),(1016,123705259122711),(1021,837753097467387927),(1038,58334913813285427608764438),(1041,8892366591303429513416),(1042,12618090910408166268950),(1044,15201202550773159305241),(1046,837749804301860922),(1048,864771402066083904),(1052,927821796849270862),(1053,8855279414832968810608),(1056,981864992377716826),(1057,1008886590141939808),(1065,856717073339809219643531542550),(1069,1044962122311000233),(1071,74962256293718162583183475),(1074,32040223802813787805122570),(1079,1139543211977072800),(1080,13825916982),(1083,14631419994),(1084,9297978754048064987190),(1097,6863017558368448749683),(1116,851280397144834163),(1120,9298276019114752237646),(1137,14362820694),(1144,1085481321865011342),(1147,105563586117665),(1148,103371201177185291808202822),(1149,9150449853955188408377),(1155,127006881923187),(1159,616559126411297644121521619088),(1160,15436824666),(1166,1008905284121591904),(1202,14020088505352482938909),(1203,3383583),(1205,123158188490785),(1206,16107913306),(1207,9150593972441799458873),(1209,1288079525166710806),(1210,113813010899089),(1212,3449209),(1214,1080983769819512859),(1217,3247018815222586720270),(1218,9150287690829337698363),(1219,1035947773545725979),(1223,36574249208860685067837495),(1228,10551947485560669921312),(1229,86441775180671684853588023),(1231,2398342468350481932302),(1233,1288079525166710798),(1234,10551974509357860085774),(1235,123158188392481),(1239,1040451375120113868),(1240,139103321718941),(1245,37782510824073876493189162),(1246,8154325639884241059904),(1247,136905372827879),(1248,1044962122311065775),(1250,2398346971950310670350),(1252,309521584070576447957808676896),(1255,3514721),(1257,1035911484024561697),(1258,309521584070549411513952895005),(1259,3383643),(1262,2580767),(1264,1134987379708313724),(1269,15034073184),(1270,309521584070535900715876286496),(1271,2629943),(1273,2810167),(1275,3449175),(1278,3383639),(1280,2547999),(1282,139101174341792),(1283,126035128903319903525101618),(1285,9150593984536427307062),(1288,131956831944768),(1291,3416411),(1292,62567150450249943745183770),(1294,16980517069),(1296,123708011643033),(1297,1966310),(1301,1035948325181448397),(1303,10552519497145680920598),(1306,10551947485560401297437),(1308,864793938631483456),(1314,66497856833785376934101137),(1317,972895731307700371),(1320,9150593984536695742522),(1321,1035930179346415643),(1323,842274297670213779),(1324,12987070831177367224352),(1325,1966254),(1326,12482895930),(1327,1135030266030686301),(1328,8892371093803075444872),(1329,1116994424628682904),(1330,13825949754),(1332,37783211921949166198521888),(1333,3039543),(1334,9298010295746184970396),(1336,37783396497499936803749944),(1339,4685689757393953241241532473016346),(1340,977398780709625990),(1346,1116998267818156087),(1347,4464580488031405129753),(1348,80273879416966),(1349,127558852821175),(1356,12953518113),(1358,16175128745),(1359,103915594293390),(1360,11585073225236054728730),(1367,12953550881),(1371,16175079584),(1373,9150404801458388541468),(1385,12953493664),(1390,1288077324331466777),(1392,3394610777814538125334),(1394,37781330205426611501801486),(1395,123709823656081),(1396,12953493683),(1399,2066283061724913516558),(1404,1974377),(1407,842269348123074694),(1409,3579064711049474424854),(1410,119860660633798),(1411,1288061931168702486),(1413,85772108693537),(1414,963853891262038105),(1415,1040449725517127830),(1416,12765709902292852490266),(1418,13892706443),(1420,262466865186225991416331452422),(1421,3209985700644520198170),(1422,2066283061724913549334),(1423,3247018808625516986390),(1424,3247018808627060539418),(1425,4611951758295341178902),(1429,1040445325121503367),(1432,1121530462130856089),(1439,1035945575932575944),(1440,64986515114354248252702858),(1441,136904298954967),(1442,15101296729),(1443,1288077325875019802),(1447,13825998912),(1449,849264650346164774728439889952),(1450,1040455772629491847),(1451,1121530463808970968),(1452,15101263905),(1453,1360014),(1454,1558296054712582203),(1456,36574286156395326617550880),(1457,1117015865776078881),(1458,1396163716999209010),(1469,106114483224733),(1470,1139516820744831129),(1471,120410416455822),(1472,123708816728209),(1474,1040449725315375251),(1475,12765664863547799822362),(1478,37783396492986989851140125),(1479,37782879880561336984756250),(1481,16644685944),(1483,106115020071065),(1488,554652147266809534891753209882),(1491,36574286124867380379582496),(1492,34760233285634986286137366),(1494,10589516532345838510105),(1495,16174915757),(1497,139103657795805),(1500,106115489833105),(1502,13872514559911175979096),(1504,1819510327235371014),(1506,1040450275608019079),(1510,16175128777),(1516,16107618358),(1521,16107651130),(1524,11806479192865622130720),(1526,103916332507302),(1527,11806479192865622065184),(1530,15436529718),(1536,106115422945453),(1538,284752808613717738307371589654),(1539,1044962122311327951),(1541,3357676757270472687630),(1547,13892698187),(1550,8892375605649576943821),(1551,16712081609),(1553,544759813907237043329574289551),(1558,127005338452137),(1563,1049465169229766826),(1565,571996609764109550677930729494),(1566,284752808613717738307371589657),(1567,968382784086392978),(1569,1040432681274695830),(1570,788210208669253766),(1571,10552375365460568571926),(1572,1040455773166624934),(1575,11437499272096421175334),(1577,127008023109774),(1578,1040451924875927757),(1579,127008760782983),(1580,1085494517682200718),(1581,4611951758295341178894),(1583,132505044328590),(1584,1121528813870399654),(1588,139104932995288),(1589,1540279456911474743),(1590,8265006121920630620221),(1592,927843788289327131),(1595,3209985700644520198158),(1600,56826413423925238221193362),(1602,15200680102428179562528),(1604,36574286124867380446691360),(1605,1116998273120755879),(1606,309519768837001462063827255318),(1609,16980517037),(1615,981897980947316763),(1617,75264155684704447117074579),(1619,56826413423925238221193367),(1620,7932964726946336424000),(1623,968375087236817043),(1624,136902151053472),(1629,1288061931168702478),(1633,16712081577),(1634,9335174027362191507637),(1635,6899906537418346700947),(1638,1121523315976298665),(1639,113259563843727),(1640,69521389070624137571532934),(1641,9150666030035837517881),(1643,9150404799260976144438),(1645,1117015863091470423),(1646,1117015867252736089),(1658,981898531710288010),(1660,309519770017737200168606105614),(1666,7084391982655930638369),(1667,96718677800160054364004384),(1669,130304611573926),(1676,8855446079355061403737),(1677,569518312424582741825109966982),(1679,113812742463633),(1681,12618009843414642122777),(1684,9298140911124588765262),(1686,292764215704494094),(1687,1067472972347433158),(1690,4612208486017445404701),(1693,16107700288),(1701,9150566931049000927325),(1703,9150404784419448447030),(1705,6899906541816393212058),(1706,309521584070549423609117614102),(1708,1040455772025577647),(1711,1040432681274720431),(1713,34759827313132582266470429),(1714,986391134476779675),(1715,123708011520153),(1716,11437499272096421175318),(1717,810742502202212376),(1718,98967590600810),(1721,34759827313132582266470426),(1722,15436562490),(1724,1400667868462891030),(1727,15436791894),(1728,1121528813870096557),(1730,1035926881885814886),(1732,15827824379233628250182),(1733,12765664862997775466522),(1734,15436316700),(1735,117659959230487),(1736,15906324646),(1739,1396163716999208998),(1740,1288061932712206361),(1743,131956428595296),(1744,16107962464),(1745,41875225666782005104206695762565955729),(1747,128108541165738),(1748,15503646887),(1752,6863017558368784269427),(1754,123617129618052973334986786),(1755,3210102802481504583694),(1758,16107815019),(1760,1445703312900284454),(1764,1121530463808970936),(1766,14362001441),(1767,284758249185828961998302830642),(1770,11409670183),(1771,309519770017737215563647942678),(1773,102816082665614),(1780,12618469225971206258775),(1782,828762946549137542),(1783,16644882552),(1788,1085494518420791503),(1790,1121528813870317752),(1791,981902378725490711),(1794,981886985562406939),(1796,8264983604474263158880),(1800,113643491624268673533354039),(1804,1080962878159519856),(1806,1135026959979126877),(1807,1441187618644951069),(1809,1139547611097522381),(1810,1085495066498539680),(1811,788217905988903047),(1812,837755299107913761),(1815,106115489800337),(1817,1288082823701569558),(1822,9150512885652569923662),(1823,1117012566838542363),(1824,119859250954267),(1825,85771571511329),(1826,132503634829478),(1830,8043649714780571410522),(1831,34759975017706603835293718),(1832,132506654924967),(1838,981890281547448353),(1840,126458871267424),(1842,132506654818487),(1844,981868291314892833),(1847,12765664862997775466555),(1852,15436283928),(1853,16643981425),(1854,16644964472),(1855,15503655095),(1858,16913318012),(1862,1859771),(1863,121509928083591),(1865,37782289463144991978422294),(1869,13892722831),(1870,113812339654689),(1871,9150666051479267647654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2c15cc69f0fed 0x2e4c4388a8509ae 0x29740ac85ff085e 0x2ada01cc02b0072) (w 0xac01c82cb832e 0x299413c87448057 0xe603a80bf0d02 0xb5216ec02b0d01)) (q (w 0x56416e85ff085e 0x1a7c40c42d594ba 0x3a4c19687f10032 0x1a043a2840d06b2) (w 0x21244388a8502b2 0xe416a8b4f14ca 0xac2ff842f0c0a 0x156c55b89208033))) (q (q (w 0x662ff8019032e 0x21da015c2bb0c45 0x1d200cc42f0032 0x19c471403984f2) (w 0x220468388f480cf 0x9e645b889d11e6 0xaee47982c51c79 0x10fa162c07f0a95)) (q (w 0x1b6c1fc89f71bd2 0xb5623089a31816 0xd04118821101b9 0x259c38986b50e3e) (w 0x268c1c086d90db6 0x37658e80ff01f6 0x227464f821700e9 0x1a7c62342118032)))) (q (q (q (w 0x294457c869c842f 0x8c647181031162 0x55c36d82170fc5 0x8c418784c30242) (w 0x37e447184610206 0x2264458887b11f6 0xcca0abce650422 0x25444cd82810206)) (q (w 0x56449388cb112a 0xbe45d0421788c2 0x8c650584cb0502 0xb7616a807f1431) (w 0xb8e23081590462 0x22f4174c4cb0399 0x85e10b82e310fa 0xc3c26181cd0361))) (q (q (w 0x55c6fc88e3042e 0x55e3468e650422 0x1312108c54b00e9 0x268c4cc821780fe) (w 0x225414487170d6e 0x764624428982b2 0x24842658b2085c7 0x1a02175c951111e)) (q (w 0xe447a42ff82ae 0x1a7c4734303916e 0x175c0f1880d1a52 0x1c444eb87a711da) (w 0x1e0438f87210fd2 0xd64181888104f2 0x22dc44e8c9f11ea 0x296213cc2ff0032))))) (q (q (q (q (w 0x9e2181c8a314a2 0x86c35643099bf2 0xda41cb8b651c22 0x191c393870d12f2) (w 0x1db43b385f502a6 0xc0c291817b174e 0x229447188a314a2 0xa120a9c8b11056)) (q (w 0x13a0bdce4101b6 0x1a7c3f1882913fa 0x54c20483bf02f6 0x22cc43d88fb0206) (w 0xbfc0ab88991162 0x54e73288e304f2 0x244494811d112d 0x2c444b7411d927e))) (q (q (w 0x2d742c7811d065a 0xfe44d186d9142e 0x564222843f00fe 0x47608e895e8437) (w 0x22542c781111331 0x78c3b2430382b2 0x282c443852314b2 0x40c749430b82b2)) (q (w 0xd64181830b05f2 0x86c1df82eb023a 0x92c45e411d82b2 0x47443e88cd1196) (w 0x5ec34f87fe823b 0x259c17c81031052 0x5ee4af81ef112e 0x20142978b8f0549)))) (q (q (q (w 0x7be1ac888f02fe 0x123c0f1869f1a95 0x1b647498a8505f2 0xd640f789990206) (w 0x2c120bdc15902f6 0x140c02783b9077e 0x202434f84970fca 0x285c3d389f70bae)) (q (w 0x266436c86db0e26 0x21f446688cb118a 0xbfc08e8bcd02f6 0xc240a98e6511c6) (w 0x1a52027c15704f2 0xd6430c85df0e72 0x7dc0dd411d8c7a 0x14ec6248c070986))) (q (q (w 0x1c741f283a682a7 0x20fc485820d1c22 0x1fb20abc91905f2 0xd540ab869f1052) (w 0x1c7c3ca85b5072e 0x2d94385816d139e 0x15f40a988e3046a 0x6447286050b26)) (q (w 0xa0445d891905f2 0x13c4508e65110a 0x26ba0bdc68102af 0x130c33785b1183a) (w 0xefc23541bb8a76 0x6c11284090e8e 0xfc45a38d9702a2 0x25e40dd88e31bfe)))))) (q (q (q (q (q (w 0x1c8c4b3816d13fa 0x246c1ac8d070e3e 0x221417c815702f6 0x228445d89191cca) (w 0x64027883f11ca 0x153c34f84e6809f 0x12d41f04157878a 0x5ee00c804f02ae)) (q (w 0x21a40ddc3f912e9 0x2d8c0ba871b1b16 0xac0cb886f007e 0xd400c815707c2) (w 0x6ac0048dcd02f6 0xd6411341ef809e 0xfc5b1814502ea 0xfe0d580091b9a))) (q (q (w 0x29c3f1851d131d 0x7bc01f863f0aea 0x246e681970346 0x640ab83e10056) (w 0xfe027817b006a 0x2264465871b10a5 0xac230803f082a 0xd4081801902ae)) (q (w 0x13c0048dcd02f6 0x24c36982a28057 0x1a040cb803f80ea 0x55c015817b065e) (w 0x6602783e10032 0x6403a857d0131 0x224466980b88057 0x6f44d8404f8032)))) (q (q (q (w 0x2e600c846e814f 0x516261853b14a1 0xe020bdc01917c5 0x13a0f7c159058a) (w 0x183c451404f8056 0x86e0a288b111f6 0x1b7c4d184c712e5 0xa0435585270f1a)) (q (w 0x2c6c10b8380844b 0xd541a9822505ea 0x5642c9827700a6 0x13fc0d442178502) (w 0x238c23081cd1b9e 0x6a644a8281124e 0x362a112ce7b009d 0x3f429089d71632))) (q (q (w 0x1643b180830102 0x282c38e82d51c9e 0x6c422a853b11c6 0xbe44b7861f104e) (w 0x86c0ac842f0b26 0x19e033860e80b3 0x89e3dd87c90c9e 0x8c4081830d110d)) (q (w 0x273c4b98c5311c6 0x1c7c392807f12ce 0x89c13b83970702 0x16610d815900b2) (w 0x238c50584611431 0x89e0ac82f918a6 0x8c40e6860f110d 0x24c1138c5311c6))))) (q (q (q (q (w 0x86c0ac822500b2 0x2e402785f700ea 0xbe403340598056 0x245448588850c9e) (w 0x2e400c80591232 0x17dc10b40598056 0x225445888551276 0x86e3f88b1c80cf)) (q (w 0x19c3ea866304a2 0xa240ac82810d1e 0x2f62033c8b1112a 0x89e033822585f2) (w 0x6c427582810435 0x14b458c421b8a76 0x3f44eb80331b16 0x20c040871f0e42))) (q (q (w 0xd5c4cf8e1f050a 0x5fc3dd880504ee 0x238c6b98159104e 0x10bc2fb82270436) (w 0x198c44b403382b2 0x28641f1821919ae 0x111447183bf08c2 0xcc03a809318a6)) (q (w 0x13c033817b02b2 0x16401580b90032 0x292019c01912da 0xca027c0330032) (w 0xea02cc04f0282 0x1c9c3ca87a505de 0x9ec3c687b11abe 0x23d46e7862506b2)))) (q (q (q (w 0x264331857b1182 0x1d447983c50f86 0x118410e85fb1b7a 0xcc0048dcd0032) (w 0x1fb2033c059009e 0x19c1ec8e5d0a2e 0x19e02c80330346 0x198c460822b11e9)) (q (w 0x5642fd83c50f86 0x13440048dcd043a 0x13c02c8067006a 0x248a027c0330032) (w 0x6402cc1ab027a 0x18fc3fc40678066 0x18fc3f1408387ea 0x29ac14a413d8f7a))) (q (q (w 0x103c01e82a91ad2 0xa040048dcd032e 0xf2410a403d806a 0x24c50c84450986) (w 0x4f40ac8075007a 0xac01a8103084e 0x69c6e6819708c2 0xcc00481a3033a)) (q (w 0xae033804f085e 0xac72e863f0fd9 0xcc0d1804f00ce 0x1b6433382628057) (w 0xce0e689991636 0xac69d403d91c6 0x196429d402b8032 0xe43408254809f))))))) (q (q (q (q (q (q (w 0x25b4015801902f6 0x24c62940678032 0x50635982a6827b 0x69e4438a0b0c1d) (w 0x1114078809705cd 0x14ec1e784c302ca 0x1d4448892312ae 0x238c31a81ae82cb)) (q (w 0x644918cd302ca 0x56403380b90056 0x183c295416582f6 0x6be29d84c3044a) (w 0x69c10ac64f0a55 0x39ec0d788e3044a 0x19c05c801902ca 0x69e04b82ec82cb))) (q (q (w 0x314c471841900b5 0x640428075034e 0x56403380b90056 0x4f4308402b82f6) (w 0x1fc1c080750bee 0x16e0ac8c53044a 0x1c7c0538611072d 0x3a4c4b3815d12a6)) (q (w 0x40c4cc80450bee 0x16c471822517b2 0x5ec0b2802b1cf6 0x25b403380b90032) (w 0xae00c8d3b0032 0x1fda022c4b5134d 0x2942fb808f0c7e 0x640d180b900b2)))) (q (q (q (w 0x6600c8d3b0056 0xae22485350ad5 0x1c440c9827d0675 0x1661c9871f12ce) (w 0x1adc02dc2870565 0x15c17887170d56 0x9fa033c27304de 0x3fc26c8585018e)) (q (w 0x29a40aa815103a6 0x26ec64689ed084a 0xd6431e8087810e 0x132c15d88e2811f) (w 0x26403a40a591e6 0x29e0818c8c8133 0x40c09040b99252 0x2aec05388208243))) (q (q (w 0x2c8c40440a7900a 0x158c2838545137a 0x5960cb8574827b 0x2c1a0bdc6830031) (w 0x14e453b82af01e2 0x94a0d7c3590296 0xac2258531049e 0x273c5f787190d2a)) (q (w 0x1e5c3ce87270f4e 0xae31e83590f3e 0x310c3fb810d11c5 0x19a417783070996) (w 0x16c42ff802b0cd6 0xae31e857d1382 0x1e5c6af827b140d 0x294087866905de))))) (q (q (q (q (w 0xd6431e802b11da 0x81434185b10e8a 0x29945c9857d1382 0xae03a846f0c0a) (w 0xbe4341808f0e89 0x299401588710502 0x1aec00c8b9313d6 0x18c40ec402b969e)) (q (w 0x23e10483bb1892 0x14ec0d882f902a5 0x1c9c37382d2814b 0x27b45d3879f08a6) (w 0x18f4177866916c2 0x1ef42d888b30f16 0x12a44e082050d06 0x228c0a2882d00ea))) (q (q (w 0xeec452882b1162 0x194a086c57d0412 0x584241851b004e 0xf244af81af103e) (w 0x356410286830626 0x2154493876f00ea 0x43410483bb1276 0x9e2be808f11c6)) (q (w 0x6be102878b1bd9 0xeec17781d380ea 0x194a10cc57d0412 0x171407881610906) (w 0x1e7c03f86df0e62 0x16c44f0813104d6 0x81434183130792 0x8241dd8d591382)))) (q (q (q (w 0x43c03a857d011e 0x238c265810d0432 0x866013857d011e 0x1fc53885d300b1) (w 0x9ac17783590c7a 0x1a0c0d785b11252 0x248443489c1040a 0x238c08680270432)) (q (w 0x15f410483bb011e 0x944646895e804f 0x124407881070d06 0xeec62483d503b2) (w 0x2f0403b4059912a 0x5540b6810b0186 0xa041ca80530e3e 0x10742f18140811f))) (q (q (w 0x1ebc3b6856b0d32 0x9bc15187d48187 0x30c2b441078482 0x1b7c4fb87630212) (w 0x1b8415986db12ce 0x181408386b30d56 0x40c4a888551276 0xbc417a895f06b2)) (q (w 0x5440474107912a 0x215417a810700a6 0x32344af8359112a 0x238c081868312be) (w 0x249c44a807500b2 0x9c2be85931162 0x30ea02cc0190056 0x14ec1e783bd0ff6)))))) (q (q (q (q (q (w 0xd94084410798aa 0x41c47181031b2e 0x1c9c38689cf072e 0x32243cf879d16a6) (w 0x22cc31e89ed0cda 0x51443d88fb0d06 0x15f4452882b1146 0x16400c802b004e)) (q (w 0x132c0818042821b 0x1c72021c921111e 0x1d9c03f820f01d2 0xa04081812118ee) (w 0x225c265811c81d3 0x294471896f05f2 0x16400c8027021a 0x5060bd857d0056))) (q (q (w 0x132c08780e9112d 0x3a405c888681d3 0x294471817b0282 0x9c2be8059021a) (w 0x1d8202cc0190056 0x10c052c5f7005e 0x238c3818e7d05f2 0x2f6442f8be314b6)) (q (w 0xeec2be802700b2 0x23c2013c0190056 0x114021c0750126 0x367c01389a70056) (w 0x9e01385e70356 0x54c2488ca904a1 0x16643e88cb0776 0x83c1af8db50519)))) (q (q (q (w 0xf7c38987631542 0x2c8458186d912ce 0x132c0a58d631c66 0x42c12640b98206) (w 0xa042b480a90ec6 0x1f412f86188153 0x14740c58187036a 0xd441b086ab0152)) (q (w 0xbec0b084cb0776 0x202406f82fd05e6 0x1f641788bf0172 0x55400e83e508c5) (w 0x181c38e8c6b095e 0x1d2c29a8669168e 0x27243cb86d90eca 0x40c2658281140e))) (q (q (w 0x1fc22340a98c7a 0x10fc221851b077e 0x94206fc4070a92 0x20240b080df00fa) (w 0x20bc45f88cb0172 0x18f405487bf10fa 0x238c2658683119a 0x1d4381883100b2)) (q (w 0x15f4037887d0502 0x20bc00c802b0776 0x23144658899117e 0xfa03ec027117a) (w 0x25ac4d3806f0d06 0x64015807d032e 0x9c462809d004e 0x9c11c8018804f))))) (q (q (q (q (w 0xae29f8164804f 0x8e42be8e650131 0x281c40c406f8032 0x13ec31e87210296) (w 0x21c43a282810b6a 0x5ec06d8b9314ca 0x32343a2407d80de 0x9443f8868314ca)) (q (w 0x6403e817f0d3e 0x6411c806f004e 0x1b2c0a3407d969e 0x1a7c3cf86db0fc6) (w 0xdac33681210206 0x27b431e88e301b6 0x22c447d88b3020e 0x130c2be85071056))) (q (q (w 0x2f342bf85710362 0x9c03e801902f6 0x27bc1c9409980de 0x27612887f105ae) (w 0x29c1df814b1641 0x13ac20388e3087e 0x130c06d809d0882 0x15c40d880990502)) (q (w 0x640bd8bcd0afe 0x276037802700fa 0x5b44af87eb0ffd 0x9443f882d7191a) (w 0x264140809d0d3e 0x15fc2b884c30362 0x5ec0138019179a 0x1bc5ec409980de)))) (q (q (q (w 0x2645f1409d8132 0x334c17c8e7a814f 0x2a464682548153 0x238c04e8103014e) (w 0x1bc2be809910be 0x6411c817b00fa 0x27612e8c048133 0x15c434f84c304a2)) (q (w 0x2c8c40481030afa 0x1644718103027a 0x233403a87031062 0x9c2be828102f6) (w 0x226400c807d0776 0x1bc04c887d1196 0xea02cc0190472 0xd643d3871f0f2a))) (q (q (w 0x954383816d0c7a 0x20c73d8be31ad2 0x40c0d180a908de 0x1bc01a80091b9a) (w 0x9c02c86830056 0x640158d3b0032 0x6411c8059004e 0x7a013c5ef0033)) (q (w 0x646ba401f8b66 0xee00c8dee8057 0x2fd40138019003e 0x143a02cc0190c2a) (w 0x56403f89a30d6e 0x1f6140844300df 0x18403580eb0315 0xf0c24c8411053e)))))))) (q (q (q (q (q (q (q (w 0x1842e48cf480c3 0x1fdc03e806f00c3 0x13ec1a884d70502 0x1fc221406b82b2) (w 0x211406e807f00c2 0x1ac2fe87f51256 0xa0417c84d700ea 0x36341aa835306a2)) (q (w 0x24440ac84fb06ae 0xec48882e911c6 0xac02c80270032 0x288c34180190c2a) (w 0x16600c8e850032 0x21a00fc01f0bdd 0x7c5fa828105f2 0x1641ac803b0c7a))) (q (q (w 0x6430a80191aea 0x205c34f87f4803f 0x186341891080b3 0x130c5d68add02b2) (w 0x238c73c8bb30ae2 0x15c450e84e10882 0x7c00c8d751766 0x288c00c8e850076)) (q (w 0x6341c9406b8032 0x2d1408e406f8bbe 0x1fc65d8d8c80fb 0x16041f684450a8a) (w 0x1ebc36f8e45048e 0x1f428e861b0e32 0x35d41ac85ef00ea 0x1ac00f80190076)))) (q (q (q (w 0x642cf80191446 0xee3488074803f 0x642035c01f0d01 0x1684221407d8d6e) (w 0x161c34a408398be 0x1ac74240878b12 0xabc0c8406b8032 0x21c0b48bee8133)) (q (w 0x1e9c38f833d067e 0xbe418080af0e26 0x1af436c8967060a 0x25404b89a3065a) (w 0x2444041815900fe 0x1a3c00f80271bde 0xac035807506b2 0x8e400c8a230032))) (q (q (w 0x305c570401f803e 0x7c2cf40278a46 0x119468f401f8032 0x1d404980ab1c4e) (w 0x643b989a71cc2 0x7c0d58009032e 0x55c30080588057 0x274a02cc1a3033a)) (q (w 0x1ae02c86890c7e 0x21e0cb8ab70ff1 0x17e4043863f07c1 0x64015805900d6) (w 0x22f2015c01f0346 0x9ac55b80ab004a 0xd0c1f080750126 0x65c01588cb1422))))) (q (q (q (q (w 0x270200fc019003e 0x19cc1c340258afa 0x81411d8db11a16 0x170448e88a30b7e) (w 0x9403a402b80ea 0x1661888cae804b 0x211440b8a530131 0x14e440b406b9256)) (q (w 0x13b4245406b80d6 0x25e18d8892810f 0xbbc31d806f137d 0x225c6fe8b5706b2) (w 0x18ec36e406f8362 0x29e2fb88488133 0x5c2054c0e10aed 0x203205cc21303a2))) (q (q (w 0x138a06dc8ed0bae 0x7043258a0516fa 0x12fc23680d881bb 0x2e416d40d9897a) (w 0x2e61408d6902a2 0xb8a028c0510036 0xcac40240df83be 0xb40c98cbb1b1e)) (q (w 0x1a0c6a7889681c3 0x25e430d85b10cd2 0x2f6403a80e10db6 0x158c0168a0b112a) (w 0x3a6478807481c3 0x38403f802d17b2 0x8420d849e81c3 0x15b42b4845d07be)))) (q (q (q (w 0x3ae4c18271095e 0x7dc03a8bed0739 0x1b6c17786b500ee 0xa04471860718ee) (w 0x23c401740e181c2 0x1d42fb8703188a 0x1fc1dd802d000a 0x2f341d240e181c2)) (q (w 0xb444381b117b2 0x12bc2bf8b44820f 0x7dc48383bf0792 0x1b6c35a89f700ee) (w 0x238c08381030c0e 0x56a085c0e10a66 0x7dc03b870b0e9e 0x41c081807504d6))) (q (q (w 0x42c07088e300fe 0x207c26987d8821b 0x1dc38586b7160e 0x1d40df826b03ee) (w 0x43426181270aee 0x40c299810b00fe 0x38647180e1020e 0x248426181271619)) (q (w 0x38411c4107800a 0xb6c310866881c3 0x391430d81f70b62 0x260c36d89790d6a) (w 0x42e26581030c0e 0x21ec085807f01e5 0x3ce03a8be3005a 0x16c40fb8a870fc5)))))) (q (q (q (q (q (w 0x2adc30d8e45038a 0x2f8c03a80f31146 0x8e4471802d10f6 0x37a070c0e11162) (w 0x316206fc3bb0922 0x3ce35b819300fe 0xa044588bbd1165 0x3cc3ce870b05b6)) (q (w 0xf5434180df01e2 0x7dc2d882230416 0x15f40778c49180e 0x38429d81b10986) (w 0x15b206fc239005a 0x1b244e7844d0252 0xd44385801d1772 0x2ec28282db002a))) (q (q (w 0xcac11681f70fd2 0x20dc638826904d6 0x42c2ff807f11d2 0xa045c980050996) (w 0x1d4081881d02aa 0x2994237802d10e2 0xe8c51082b481c3 0xad2077c2ef05fa)) (q (w 0x134c1a883a1038a 0x1c4c116809d0676 0x35a403f870704d2 0x38429980ef18ee) (w 0x40c03a881d0296 0x29942be88710502 0x37c283802d1726 0x1dc10980ea813b)))) (q (q (q (w 0x25e435a89f70ec6 0x181c57786db12ce 0xc32070c2810206 0x2e4044870b139e) (w 0xb6a044c15102aa 0x7600d801d1af2 0x238a05cc1c5076d 0xef406c409d813a)) (q (w 0x1cb40f0880c81b3 0x3d43f4868311ea 0x3ae016888111e6 0x20743f4832b18e1) (w 0x8e407580750926 0x37c479802d1102 0x20e402580c681d7 0x12f420984770236))) (q (q (w 0x3ec07f80d9178a 0x12e41b88e901e2 0x1d41958c711039 0x38f426c84d50096) (w 0x220447980eb0986 0x37c11c809d005a 0x31e2ff80048097 0x37c063804b1139)) (q (w 0x31c43c181328097 0x239c05c81c309ae 0x12c016888111e6 0x27606f8239013a) (w 0x1fc42ba8b230f51 0x1d1414080b90a7e 0x1d4341887100ca 0x11bc016809d0bfe))))) (q (q (q (q (w 0x299406f82390096 0xb45ec404b81be 0x24541748956813b 0x90c0448b468173) (w 0x73403f801d107e 0xa04081842f01c2 0x83426581a8803b 0x27405c85f7003a)) (q (w 0x10bc2b1802d11c6 0x742be885e803b 0x22ca00ec04b0b26 0x745f1408984ea) (w 0x61412c8998803b 0x2e62b1896d04aa 0x158c5178a5f0d9d 0x541df85e4818f))) (q (q (w 0x56441f890d0fda 0x2e200ac1031c7e 0x12c471809d0d02 0x2140d3409d803a) (w 0x5642fb84450173 0xf3c52d896d000a 0x2f8c00e804b013a 0x381423082dc803b)) (q (w 0xb443d8a0b110a 0x2f204ec8e30ac6 0x132c19587ed05fa 0x207471f8e4102b2) (w 0x1d40818563005a 0x2f6471804b013a 0x11844c1807f01d1 0x40c05e88a1028a)))) (q (q (q (w 0x12c01688e3013a 0x37e204ec01d0ac6 0x27604e801d0096 0x1b7c0db813b031d) (w 0xd8c3b683a1100a 0x225c1858a5906a2 0x22147028681000a 0x12c01681b11416)) (q (w 0x102205ec09d0ac6 0x1cfa06ccb21077e 0x39342d1839d14c6 0x186c06c8159002a) (w 0x12c01680c70656 0x1d43408a9d0206 0x261200ac01d013a 0x336c04883030656))) (q (q (w 0x1400a820d0996 0xb405e80750d02 0x238c04e85630096 0x1f8c06780b4802b) (w 0x8fc08180750656 0x22c4450887b028a 0x12c01688e3002a 0x746fc809d0ac6)) (q (w 0xb443840158096 0x24600a846e803b 0x1d243f4837d0145 0x186c07684d70446) (w 0x1a340ac85ff1926 0x7443b8b93000a 0x1d4048804b002a 0x2c2048c01514ca))))))) (q (q (q (q (q (q (w 0x27630d87e90176 0x130c1358e51097d 0x63c2b4807f01e2 0x78c36c87650322) (w 0x274195880d06c6 0x17fc291816711c6 0x2994002874502b2 0x1a0423788771726)) (q (w 0x540488075003a 0x12cc44b40058096 0x201423087e1171a 0x14ec03d88e30166) (w 0x21ec44a8887110a 0x56016838d0362 0x56442f82810079 0x25b42be8be31cfa))) (q (q (w 0x35a4386811e807b 0x1a7c3f684d305fa 0xa0448d8b231022 0xf400a407b8206) (w 0x1ea01ec04b000a 0x5d40ac81bf10de 0x40c40e8e3f1c82 0x2466fc88e280f7)) (q (w 0x12c002801500f6 0x8f40484015807a 0x7140df87e31c82 0x22c445088a3156e) (w 0x14025803d002a 0xf60028532802b 0x1d403dc1bf0e09 0x2b840dd87ce8123)))) (q (q (q (w 0x5740fe852f0bae 0x285c389896d085e 0x28e36c809d8f4e 0x25b412a89990122) (w 0x1a04471803d0206 0xb40258bd900ea 0x28c6cc4091802a 0x13ac0ae87f10366)) (q (w 0x14ec0328255026a 0x1d4340842f0122 0xb4025800517b2 0x10fa00acbe3002a) (w 0x391430c85a51a5e 0x12c03a80150c36 0xa04019808a802b 0x13ac3f8403382b2))) (q (q (w 0x5400e408b8152 0x12c0198876803b 0x32a019c01d002a 0x7146b3868d140a) (w 0x2e4c26b80750386 0x238c43b8159000a 0x5401e801d0066 0x7600a8a650096)) (q (w 0x1e9c50b871301b5 0x259426782528067 0xfec21b8819163e 0x92422d80330bfe) (w 0x285c3d383ff15c2 0x40c4cc86d90e26 0x1be43e7403d82b2 0x15d41b181c7067e))))) (q (q (q (q (w 0x1e9c01985ff1032 0x25cc36c86d10e26 0xf447180490116 0x1a043a2807b03da) (w 0x2994438815900ea 0x18142998b9310ee 0x1400a801d08de 0x292002c02d0096)) (q (w 0xeec03a816b0e06 0x8cc3f88b22802b 0xa043c2857f02ba 0x1a0c5f18bd904aa) (w 0x1401680150046 0x3d440e401588de 0x5642fb84bb0ff2 0x25b40b58be317b2))) (q (q (w 0x207200ec02d002a 0x25b45ec81590206 0x15cc4718015005a 0x11bc5f18005003a) (w 0x9a00ac0050eaa 0x5ac03285f70172 0x1e1404e401d82b2 0xff44cc86d9003a)) (q (w 0x2f645f1823912da 0x1d43408255005a 0x1d8200ec015000a 0x1a4404a85f7010a) (w 0x238c2b98c5302d6 0x25b45f18159003a 0x54002823900ea 0x16002875508de)))) (q (q (q (w 0x311200ac57f0ae9 0x10404985f7005e 0xeec03287030506 0x5200ec075000a) (w 0x9b43fb4015875e 0x19e43fb40278536 0x9c0ae8e430332 0x1c0c00385f7020e)) (q (w 0xd40048dcd1cfa 0x741dd8075005a 0x742be8015000a 0x2ea200ac005032e) (w 0x61438d85110bb2 0x39f40ac84610082 0x3734081896d00ca 0xb401a82810012))) (q (q (w 0x2e5c32584e2803b 0x222013c19716f6 0x228c02e828301ba 0x22c44508145115a) (w 0x5403a8005003a 0xc8421d84e2803b 0x7454c8329064e 0x7603a8005071a)) (q (w 0xbe04985ad15cd 0x1f1c34f819b02b9 0x176c43240339cd2 0x15410982ad048a) (w 0x35a455083411cde 0x1c3435c8a17032a 0x1d443a585830dbe 0x130c28688251752)))))) (q (q (q (q (q (w 0xa040048dcd0206 0xb45ac8159006a 0x1f8c34f8806807b 0x1263de81a10336) (w 0x12400a803d0065 0x740cb8075005e 0x207a00ac46f000a 0x36041bf85b10262)) (q (w 0x30b42718c931c4a 0x2a8419d814b045a 0x1bbc383879f0e26 0x2b4c17783511ad2) (w 0xa0403a8a990742 0xb401a8103032e 0x5400280091b9a 0x1740138074803b))) (q (q (w 0x1400e88a31c52 0x541658004803b 0x1044904015803a 0x17fc1108a9e803b) (w 0x745368515033e 0x1a041d0870500ca 0x140cb80751532 0x1ec12d4027802a)) (q (w 0x1d40028197005e 0x29b2013c46f004e 0x1c141d183a1094a 0x140cb80750d02) (w 0x119a002c027002a 0x5631586270912 0x35aa013c0051445 0xca419383210876)))) (q (q (q (w 0x30da019ca99071a 0xb430c861b00be 0x1603a8027000a 0x1d82013c02f00e9) (w 0x1fc6ea402f8e06 0x10660f8770807b 0x1d2024c1df0f21 0x98403a404b840e)) (q (w 0x17627b807480ab 0x1d2032cd6500e9 0x2bfc03a407b9bb6 0x2266668074810b) (w 0x1d2045c3d500e9 0xdb403a40919682 0x25661680748127 0x1d2051cb2b00e9))) (q (q (w 0x1d0403a40a590b6 0x2c614980748153 0x1d2059c1f300e9 0x7fc03a40318062) (w 0x2e65aa8074816b 0x1d205dc23700e9 0x101403a40bd8396 0x32e0d38074818f)) (q (w 0x1d204bc09700e9 0x27403a402f805e 0x1d60f78074813b 0x33e0cb86c7065d) (w 0xf7206cc22d1ba9 0x13f41ed840f1702 0x6f426f40cf819e 0x65c214816481b7))))) (q (q (q (q (w 0xefc3db40dd865e 0x64c258850b00fe 0x1d8c36f89fd13ae 0x277419e40df8eda) (w 0x1e9401b40e19332 0x1c5c38889cf0e3e 0xe4c4f78b64806f 0x3ae0818b2281d3)) (q (w 0x36da076c9f305b1 0xc8c2c540ef88c2 0x3ce24a8dfd070a 0x23da07dc4770d79) (w 0x2d1a083c19709be 0x1dc081860700a2 0x42e0028d3a80a3 0x62086c3f90371))) (q (q (w 0x1a1a00cca23000a 0x1eac629807f1a5a 0x1f3a087c57d08de 0x118410b86eb021a) (w 0x11bc347868312da 0x43c02683fd0cca 0x42c5f182810032 0x212449782cd1446)) (q (w 0x12ec68c410d8bee 0x1a0c4b6897d039a 0x43c026846f021a 0x288c0858be30502) (w 0x3e408a411b859a 0x2d140e6411585ee 0x1c17083bb12da 0x11bc05c83af021a)))) (q (q (q (w 0x64087804d0afa 0x288c0858be30502 0x3682003c11b059a 0x1400f81ab019e) (w 0x16f2003c10b000e 0x1d443b6808f0212 0x1dfc0bb817d015e 0x29c2fb892f1242)) (q (w 0xd6407482f505e2 0x35c017408f8502 0xae4047402f8776 0x25b41dd802f0bee) (w 0xff407580e102ba 0x2e408780cd009a 0x288c2c9857d059a 0xa04003825508de))) (q (q (w 0x1e0028d3b17c6 0x1404f80dd003d 0x7a003c007011f 0x1c34040a7800a) (w 0x336278853a815f 0x25b206bc0af04a9 0x8e417b80f51d26 0x3a623780cd0fee)) (q (w 0x38744b3860b1909 0xd64166800503d6 0x13405782390bee 0x288c06b85f701d2) (w 0x1c5f180a70216 0xbc23740e9859a 0x2664291811081d7 0x134075896d12fa))))))))) (q (q (q (q (q (q (q (q (w 0x288c05382cd019a 0x42c5f180d706b2 0x3ae074894d08de 0x3ac3fc802f0401) (w 0x11bc06b8a230216 0x1404f8da101d2 0x1b641d2809c81af 0x13f434f815d160e)) (q (w 0x288c237802304aa 0x3a4c11c896c813b 0x9542fb87f705ee 0x1fe411c820081d3) (w 0xff404e825501d2 0x288c2378573009a 0x42c0578019059a 0x23c0038be301ae))) (q (q (w 0x313c1778dc8800f 0x16a42c581f70caa 0x16e4649857d0112 0x13427887f6813b) (w 0xb346b48b6501ea 0x269403040af8502 0x1c7c2b683970142 0x1c2c0b686b7139e)) (q (w 0x35d4002859f015e 0x130c2f780430f9e 0x10b42fe868118d2 0x1861668007014e) (w 0x13434181cd1225 0x18417b87f709e2 0x17f463484c30d02 0x167c21686151aea)))) (q (q (q (w 0x29c00382cd000a 0x3e40768d2280c3 0x1fb2050c8a30fc6 0x27461e870b1b12) (w 0x17ac23f804d0142 0xc8c341849d198a 0x372426183eb05de 0xefc2c5865516ae)) (q (w 0x16a42d380a503ee 0x16e464982cd0afa 0x1a0404ec007014e 0x4543fb406180c2) (w 0x13a427e8911009a 0x17f403184c30b2a 0x167c2168d750bde 0x29c00382cd000a))) (q (q (w 0x1632031c68100c2 0x16e471183db01e6 0xb34002806100c6 0x18605380071926) (w 0x29c00e85fd0859 0x14067406380c2 0x18e053806100c6 0x21bc2bb804b14f1)) (q (w 0x15f404e85a90b4e 0x16e40308009032e 0x1a0400380a700c6 0x18e661816e80c3) (w 0x3ec2418c2304cd 0xec0fb81490776 0x3634488822d010e 0x26ec0268c4f1542))))) (q (q (q (q (w 0x5b438884ab067a 0x323438f80f103b6 0x17bc00382cd17d2 0x167c0308e8506b2) (w 0x29c6ba8281000a 0x3c426180128077 0x1dc16d8257009a 0x259c0b6805b1222)) (q (w 0x14c38f815502b2 0xd642f782cd17de 0x4e424892f0502 0x1c5c0aa808100f9) (w 0x362029c05700ce 0x1c440c9833b00fe 0x4c38f82d112ce 0x21243e7805317de))) (q (q (w 0x4e1408359125e 0x14434a80990099 0x1c4435b86b50f4a 0x176c19d87170e2a) (w 0x17f414082cd0b9e 0x42406184ae80a3 0x27dc3b18cf9002a 0x400d80210f0e)) (q (w 0x1b6436d89670dbe 0x1bb43a182b303f2 0x12da000c6ab0d66 0x561ac822f04de) (w 0x614082d10001 0xa1c126808115c9 0x2804159401b81fe 0x1aac000801b05b6)))) (q (q (q (w 0x1fd43e68051002a 0x4c2fe88451256 0xbc4177828106b2 0x10c01d82f505ee) (w 0x167c6ba85ef014e 0xb340028e850c2a 0x140c48061000e 0x2d0c28e86e28003)) (q (w 0x13438f87a509d2 0xb3419e80e10e22 0x29c02089110027 0x142cf80611d0a) (w 0x42f78d750502 0x17bc02183e1000e 0x600382cd000a 0x28ac23e40158472))) (q (q (w 0xcfc11680628037 0x244470e803702b2 0x1847428359002a 0x29c002859f1aea) (w 0x25ca010c007059a 0x1b6419e8be9059e 0x148c0f180370e42 0x17f400a8911130e)) (q (w 0x18474283590042 0x29c002859f1aea 0x15c425181f0802b 0xa427e8d6d0043) (w 0x361201bccc30fee 0x1fd401484fd0042 0x1e0413d80370bfa 0x330c48881590026)))))) (q (q (q (q (q (w 0x17bc00a86150082 0x35d40308e8506b2 0x29c00380050b3e 0x37430a40018002) (w 0x29c0218001051e 0x1c16680050bde 0x4e3aa80a68003 0x2a2000c001000e)) (q (w 0x157c00840078176 0x32c42089e11086 0x4658a8e9b00fe 0x57200ac00117b1) (w 0x149428c8d91070e 0x2fc0ac87570056 0x36a46d88673012e 0x84403f8be3004a))) (q (q (w 0x1a447184610842 0x15f41d78c490182 0x288c00a8da90032 0x1fdc07b89c48043) (w 0x9542fb83590c22 0x74c18e868d005e 0x1fc74d8b1517c6 0x15f462488e30422)) (q (w 0x16cc6d480bf0042 0x645118005002a 0x288c10880148043 0x1c7c5f48254804b) (w 0xbbc078819312ce 0x4414b813f0c52 0x16cc5f1802500fe 0x843408239017e)))) (q (q (q (w 0xd2008ca23002a 0x860028001008a 0x1112008c0111446 0x7242bb40259a36) (w 0x74c18e8677092e 0x8445458e9b162a 0x542d980050afa 0x288c00880190046)) (q (w 0x1d4177813e8047 0x1f5c4f08277052e 0xa605f89591236 0xa5c13b80b51389) (w 0xd6448a88410f8e 0x2c5405f80290072 0x2f8c108807f1d36 0x15cc01182390d02))) (q (q (w 0x16cc51180110032 0x2fd2008c08f002a 0x31a403740158002 0x21f4008801f0362) (w 0x54000887b000a 0x11fc525829e802b 0x38c0a14019810e 0x4143ef86610452)) (q (w 0xc7424a8b310b86 0x940368314803f 0xa62d980238886 0x442f686830d35) (w 0xae0088a1d014e 0x2a2462f80190a99 0x29c015868d0776 0x2dfc00a85b30022))))) (q (q (q (q (w 0x1af2017c02b0d1a 0xac34683bb0b66 0x120c0734037802a 0xaba01cc3b502c2) (w 0x316c2fe81d5125e 0x1ac0a585391976 0x3a142cf86151b1a 0x73c01c8d75000a)) (q (w 0xeec002847d003e 0x7c402c800e803f 0xdc00f83b90036 0x16cc017807f1d36) (w 0x29c015868d012e 0x1a3402080150022 0x6e00880a70056 0x3a00fc4750119))) (q (q (w 0xa5c00f81f11986 0x1af400fc23903ea 0x16cc11c81f5000e 0x54008801b014e) (w 0x6e2be8c60802b 0x4e00880130029 0x29c00280dd0311 0x36a400d40158026)) (q (w 0xd400880a7002a 0x19c200ac0010026 0x1c06e8021003e 0x29c2d9823903ea) (w 0x440098035002a 0x122a000c001000a 0x162ca877118d2 0x17ba003c00108dd)))) (q (q (q (w 0x1d5400340018002 0xcd4000c001014e 0x463428000800f 0x2009c1a50065) (w 0xa4400040158d16 0x7e1b780008037 0x2010c3770001 0x58c000402b8692)) (q (w 0xce1a68000805f 0x201ac3730001 0xd3c000403782be 0xee19b80008073) (w 0x2020c3470001 0x80c000404380f2 0x1461b88000808b 0x2029c3450001))) (q (q (w 0x295c000405786f2 0x186234800080b7 0x2031ca390001 0x329c0004067987e) (w 0x1ae600800080d3 0x2036cd530001 0x3a34000405d80ba 0x196032800080df)) (q (w 0x203ac07b0001 0x341400040779c12 0x1ee042800080f3 0x203eccc70001) (w 0x20ec00040818126 0x21e1458000810b 0x2001c0070005 0x1754000400785ca))))))) (q (q (q (q (q (q (w 0x23e0588000811b 0x2049c0b30001 0x60400040318062 0x26605e8000812f) (w 0x204ec1dd0001 0x4c29940019902 0xc6c0fd80868027 0x4e00989a68143)) (q (w 0x29618f83250a81 0x288c0398da70c35 0x29c2d98558814f 0x3a6c01140a98bde) (w 0x3a6c03a40238b66 0x2401189a680eb 0x17c18a4023805a 0x7c202fce9b0c32))) (q (q (w 0x646b680af8772 0x2c600880a100b2 0x25c059cb150629 0x16cc05880b58d7a) (w 0x5401480a68163 0x150418880868053 0x21e050804300aa 0x21c03e806d1ad9)) (q (w 0x1dfc0a4814d1b1a 0xa403f8b150eae 0x3874058890108c2 0x442d980a11226) (w 0x29c05480231446 0x16cc05a4029802a 0x640578d8480db 0x2842fe806d00b2)))) (q (q (q (w 0x18aa00cca230022 0x100c28580030bb2 0x1e9c07e81010562 0x37c39389d70f62) (w 0x11843b687630eca 0xaf402d8dec8007 0x130c380848b063a 0x148c422800314b2)) (q (w 0x3a142cf85fd1afe 0xb3401480191222 0x288c00885b3005a 0x5405380a90046) (w 0x6601d85ef0c2a 0x8e0268d8f0ea5 0xa645c841f0539 0x201444b836b0729))) (q (q (w 0x79202dc87d02fe 0x2600481970d3e 0x10c0468cb10a81 0x2cfc747841080db) (w 0x1f6245857119a2 0x24400880550105 0x29c2d98045013a 0x102405385b308ae)) (q (w 0x48c1f6861a8107 0x20e05380150106 0x21c2a080590049 0x16cc0218045012e) (w 0x243a012c0a70142 0x2cc3098497013a 0x16cc01684e90232 0x64002802500be))))) (q (q (q (q (w 0x208a012c0a70076 0x14008807d09f2 0xaf2002c03b0032 0x940028b1518be) (w 0x160538a230106 0x17ba00cc2950f89 0x6146eb4005800a 0x14cc1fe896d04aa)) (q (w 0x15f442f804d0022 0x148c0088254804b 0x85449186350e9a 0x39f41fe896d1a76) (w 0x217c026802517b2 0xd455740258afa 0x27c299819f02ba 0x960028015004a))) (q (q (w 0x192c1cf801f0a81 0x13cc3fb81c5014a 0x25b42fb825508c2 0x4400a8bd91cfa) (w 0x1442f804d0086 0xb601280170afa 0x34ec51a85b51231 0x28d445d403597b2)) (q (w 0x28d448d404590fa 0xd4022836b112e 0xae40ae403582ba 0x95431e8d351aaa) (w 0x17dc17c84610022 0x39f41fe896d1a76 0x134016801517b2 0x5c2be800510be)))) (q (q (q (w 0x6742134025804a 0x540048e9c805b 0xf4c16f84448013 0xec0028025012e) (w 0x1443a4402588de 0x37040264045803e 0xc402785b505f2 0x11bc04a85cd03ee)) (q (w 0x15c0108748809f 0x34ec027865b00a3 0x2545ec85cd008a 0x9401c806f06a2) (w 0x3bc5ec4045800a 0x375c4b6404f92da 0x16626583fd04aa 0x1d4438682db17b1))) (q (q (w 0x111414c83bf0046 0xe7c02c85330542 0x12414e8b15056e 0x114029801504f6) (w 0xc42e681f7029e 0x2542be885f009a 0x8e01280050022 0x1641d081c50a65)) (q (w 0x6c007806b14c6 0xc442f804d0046 0x1400880950afa 0x1140128053002a) (w 0x1140298aaf08de 0x1eec13b89d48047 0x17e43e8897110a 0x1f600280610091)))))) (q (q (q (q (q (w 0x22f44918215110d 0x1a7c13b83988107 0x1c7c01a80191a76 0x1c1c0b686b70f0e) (w 0x20c08182db0e16 0x15f442f804d00b2 0x5fc02f88048033 0x16404180170032)) (q (w 0x6c32e800f00ea 0x17340fb8c8b00fa 0x1340088015012a 0x14051803110be) (w 0x8c012804504f6 0x27a00bc46f0afa 0x11bc00b80230012 0x6603980178076))) (q (q (w 0x1112011cdc10725 0x961e78c4900aa 0xd65ad85a50889 0x21dc3a281ed0e31) (w 0x2d3c2da87210f4e 0x21dc2898744808b 0x16d439087a713d6 0x11202cc871169e)) (q (w 0x17fc0ab405f8bc2 0x1f66fc800480eb 0x494006809b04cd 0x3602b80510042) (w 0x164006804510e1 0x15f4002808b06a2 0x25402e807d1726 0x14bc0c1400d800a)))) (q (q (q (w 0x233440488bb00c6 0xf40114045802a 0x40c02282f907e2 0x20146a787b28047) (w 0x8c43e8897110a 0xc45c94023802a 0x3402680810046 0xe400a835100ba)) (q (w 0x1400b80950022 0x2ebc14f400d8032 0x157466784a714c2 0x7140968e2f0272) (w 0x126c32e8331026e 0xe7400a80d3018a 0xa402e8ae9062a 0x5c04a80110132))) (q (q (w 0x2912014c019000a 0xc5425e809b035a 0x126c034800b018a 0x1404a829d0a02) (w 0x19c0788aee8017 0xbe418a80c700fe 0x7a45c98b4f10e2 0x14c13d800b0036)) (q (w 0xa400a807d0116 0x15f400680050032 0x17c5c9400b802e 0x1f40058b4f10e2) (w 0x3401480150022 0x132c4c1400b802e 0x21f445e80630206 0x14617c8264807b))))) (q (q (q (q (w 0x221c52c85230005 0x225c44280039416 0xf40288827111e 0x944132403d809a) (w 0x7dc01e869f02fe 0x13418a804700fe 0xc026403d8062 0x1840f44003904e)) (q (w 0x21f4081804480a7 0x2bbc03f8314808b 0x21e402cc10305f2 0xc401e8023008a) (w 0x21c201ec04d04f6 0xf45c98b4f00b2 0xa400a800b009a 0x64008800d04f6))) (q (q (w 0x269c01f80748017 0x264165801d12d6 0x5c008800b032e 0x285c2f9400b8076) (w 0x1b6412a896d001b 0xcc0054017968e 0x285c5c3820c8033 0x40c36c86db016e)) (q (w 0xc43e401d968e 0x744478897110a 0x1302001c04d14be 0x1d8200ec0c901a2) (w 0xbc051877f0bee 0x5c5ec4029806e 0xa4008803d82ba 0x524002885f009a)))) (q (q (q (w 0x542be80190016 0xdc01780488053 0xa4237403f800a 0x221400688048053) (w 0x64413286d9112e 0x1261ce82ef001b 0xe3c17c871f00b5 0xc011804512ce)) (q (w 0x1340188191001a 0x2e14026802b0092 0x75c03d81f700fe 0x28c0a48047062a) (w 0x640088065000a 0x394400e40038016 0x3600281d7008e 0x16946c78cdd1875))) (q (q (w 0x186c0e081c705de 0x25404c805d073a 0x7618a808f008e 0x13400e8051169d) (w 0x23c6678871001a 0xc540eb81f700fe 0x640058005008e 0xe001857d0052)) (q (w 0x14cc0cd8027043d 0x65c01f815d033e 0xc00c80050146 0x2403b400d8016) (w 0x28c0068e9d00f2 0xc00c800b000a 0xdc0eb400988de 0x2404c82cb12d6)))))))) (q (q (q (q (q (w 0x640058003032e 0x3a7c73f40038076 0x14001806f1b52 0xc6d4804700e6) (w 0xc841ce4003800a 0x1c51a815c8013 0x4ac36f80ab12da 0x3543a88117025e)) (q (w 0x130c0d8847b11f2 0x6c33d867f0592 0xaac1614007809a 0x1c31c82c1022e) (w 0x6c01a8445077e 0x2242a080410012 0xc00a80250086 0x13a003c57d000a))) (q (q (w 0x1fc02a85af077e 0x54012804d000e 0x25c23780050afa 0x5740a68016800f) (w 0x11ba004cbd912da 0x2e2be80050172 0xce46d1865700e1 0x1dcc4d380e50042)) (q (w 0x4406e83af12d6 0x65c00d80050006 0x41c2ff802c801b 0x2d3c0d589eb01b6) (w 0x65c036800d0126 0x15040058097000e 0x14001857d0112 0x44a003c0330086)))) (q (q (q (w 0x79a005c3b10f56 0x35b2006c487162a 0x40068e190bee 0x14c0028007012a) (w 0x1a42808b0e8003 0x2b400780570072 0xeac16d400d879e 0x7dc03f8bd907fa)) (q (w 0xe413d8047062a 0x3402680950102 0x400380050006 0x57429b876c801b) (w 0x5ca00bc56912da 0x1ac00b892918da 0x328c52f84c300fe 0x15cc29d8c53019a))) (q (q (w 0x15f400280030022 0x26004804c8033 0x1c04a800f0032 0x5400680050022) (w 0x5c0b9400d8002 0x314c0668a5f00fe 0x1400180110ae6 0xb1c33e84c30012)) (q (w 0xd44010801f057e 0x4006801b0072 0x5400380030022 0x17dc3bf400188de) (w 0x401b802f010a 0x2e5c2800a8013 0x24005803d0099 0x14008857d002a))))) (q (q (w 0x623780010292 0x12c133806f18ad 0x8cc27e87b88013 0x3743c28b0b0652) (w 0xc00881790026 0x24000846f032e 0x601d8005000e 0xc00087550009)) (w 0x2d6c04380468003 0x1400180011b52 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h23 h55 h59 h61 h79 h88 h95 h97 h104 h117 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3942,(R u1 Z9 1),(R u1 Z9 1)⟩,Z952,Z1867,(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R u15 Z302 15),Z4038,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1248,(R Z2115 u97 97),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R u15 Z530 15),(R Z4119 u117 117),(R u15 Z530 15),(R u15 Z530 15)⟩,Z1407,Z2270,Z3559⟩,⟨Z717,Z1541,(R (R Z2539 u97 97) u117 117),Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3960,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z999 82),(R u34 Z1924 34),Z2922⟩,⟨⟨Z363,Z4055,Z363,Z363⟩,Z1287,(R u98 Z2158 98),Z3221⟩,⟨⟨Z590,(R Z4136 u117 117),Z590,Z590⟩,Z1433,Z2331,Z3615⟩,⟨(R u15 Z782 15),(R (R (R Z1656 u88 88) u95 95) u128 128),Z2623,Z3866⟩⟩,⟨⟨⟨Z184,Z3998,Z184,Z184⟩,Z1076,(R (R Z2007 u104 104) u119 119),Z2969⟩,⟨⟨(R u65 Z434 65),Z4072,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1328 82),(R (R Z2222 u111 111) u123 123),Z3412⟩,⟨⟨Z614,Z4152,Z614,Z614⟩,(R (R Z1473 u31 31) u61 61),Z2357,Z3691⟩,⟨Z820,Z1754,Z2682,Z3904⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4020 u23 23),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1167,Z2076,Z3016⟩,⟨⟨Z488,Z4101,Z488,Z488⟩,Z1375,Z2250,Z3488⟩,⟨Z651,Z1509,Z2380,Z3756⟩,⟨(R u18 Z894 18),(R u34 Z1801 34),Z2755,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3946,(R u65 Z26 65),(R u65 Z26 65)⟩,Z963,Z1882,(R u55 Z2862 55)⟩,⟨⟨(R Z323 u23 23),Z4042,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1260,(R u34 Z2125 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z546,Z4123,Z546,Z546⟩,Z1414,Z2285,Z3575⟩,⟨Z721,Z1548,(R u34 (R u18 Z2561 18) 34),Z3837⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3984,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1012 82),(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4059,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,(R u18 Z1296 18),Z2170,Z3321⟩,⟨⟨Z597,Z4140,Z597,Z597⟩,Z1439,Z2336,Z3620⟩,⟨(R u15 Z786 15),(R u34 (R u1 Z1668 1) 34),(R (R Z2642 u119 119) u123 123),Z3875⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4007 u117 117),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1083 18),Z2013,Z2989⟩,⟨⟨(R u65 Z443 65),Z4076,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1334 82),Z2228,Z3437⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,(R u125 Z1483 125),Z2364,Z3716⟩,⟨(R Z824 u79 79),Z1778,Z2696,Z3909⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4025 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2088,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z497,Z4106,Z497,Z497⟩,(R (R Z1390 u95 95) u123 123),Z2255,Z3495⟩,⟨Z664,Z1515,(R (R Z2458 u47 47) u64 64),Z3762⟩,⟨(R u82 Z903 82),(R u34 Z1815 34),Z2776,Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3951,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z971 18),(R (R Z1903 u97 97) u117 117),(R u55 Z2869 55)⟩,⟨⟨Z333,Z4046,Z333,Z333⟩,Z1267,(R u34 Z2135 34),Z3196⟩,⟨⟨Z558,Z4127,Z558,Z558⟩,Z1424,(R (R Z2302 u47 47) u61 61),Z3589⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3849⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3988,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1043,(R u55 Z1961 55),(R u125 Z2945 125)⟩,⟨⟨(R u1 Z408 1),Z4063,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1303 18),(R (R Z2196 u47 47) u59 59),Z3327⟩,⟨⟨Z601,(R Z4144 u117 117),Z601,Z601⟩,Z1444,Z2341,Z3637⟩,⟨Z792,(R u34 (R Z1729 u2 2) 34),Z2647,Z3881⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4011,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1094 18),Z2026,Z2994⟩,⟨⟨(R u65 Z450 65),Z4081,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1349,Z2232,Z3452⟩,⟨⟨(R u15 Z630 15),(R Z4160 u117 117),(R u15 Z630 15),(R u15 Z630 15)⟩,Z1500,Z2369,Z3724⟩,⟨(R u18 (R u1 Z833 1) 18),Z1790,(R u55 Z2703 55),Z3914⟩⟩,⟨⟨⟨Z262,(R (R Z4029 u23 23) u117 117),Z262,Z262⟩,Z1197,Z2094,Z3111⟩,⟨⟨Z512,Z4111,Z512,Z512⟩,Z1395,Z2259,Z3505⟩,⟨Z671,Z1528,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3774⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),Z2799,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3956 u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z982 18),(R u34 Z1911 34),(R (R (R (R Z2909 u88 88) u104 104) u119 119) u128 128)⟩,⟨⟨(R Z347 u79 79),Z4050,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1282,(R u98 Z2151 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z563 u79 79),Z4131,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1428,(R u125 Z2322 125),Z3596⟩,⟨(R u15 Z778 15),Z1644,(R u55 Z2601 55),Z3860⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3994,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1063,(R u55 Z1974 55),(R Z2962 u123 123)⟩,⟨⟨(R u1 Z421 1),Z4068,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1319 82),(R (R Z2217 u111 111) u123 123),Z3339⟩,⟨⟨Z610,Z4148,Z610,Z610⟩,Z1453,Z2345,Z3644⟩,⟨Z816,(R u98 Z1739 98),Z2678,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4016,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1109 82),Z2064,Z3010⟩,⟨⟨Z460,(R Z4093 u117 117),Z460,Z460⟩,(R (R Z1366 u31 31) u59 59),Z2240,Z3462⟩,⟨⟨(R u15 Z634 15),Z4164,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1504,Z2375,Z3737⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1795 u97 97),(R u55 Z2712 55),Z3918⟩⟩,⟨⟨⟨Z288,(R Z4033 u23 23),Z288,Z288⟩,(R Z1205 u23 23),Z2106,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z522,Z4115,Z522,Z522⟩,Z1401,Z2266,Z3525⟩,⟨Z695,Z1534,(R (R Z2487 u104 104) u128 128),Z3813⟩,⟨(R Z940 u23 23),Z1852,(R u63 (R u55 Z2811 55) 63),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3943 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z960,Z1872,(R u55 (R Z2829 u23 23) 55)⟩,⟨⟨(R u15 Z305 15),Z4039,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1251,(R Z2116 u97 97),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u15 Z531 15),Z4120,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1411,Z2273,Z3560⟩,⟨Z718,Z1542,(R u34 (R u18 Z2551 18) 34),Z3824⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3981 u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1000 82),(R u98 Z1936 98),Z2932⟩,⟨⟨Z380,Z4056,Z380,Z380⟩,Z1288,(R u98 Z2160 98),(R Z3229 u128 128)⟩,⟨⟨Z591,Z4137,Z591,Z591⟩,Z1436,Z2332,Z3616⟩,⟨(R u15 Z783 15),(R (R (R Z1657 u88 88) u95 95) u128 128),Z2624,Z3868⟩⟩,⟨⟨⟨Z185,Z4000,Z185,Z185⟩,(R u18 Z1077 18),(R (R (R Z2008 u104 104) u111 111) u119 119),Z2971⟩,⟨⟨(R u65 Z437 65),Z4073,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1329 82),Z2223,Z3417⟩,⟨⟨Z615,(R Z4153 u117 117),Z615,Z615⟩,Z1478,Z2358,Z3697⟩,⟨Z821,Z1763,Z2690,Z3906⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4022 u23 23),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1176 u88 88) u95 95),Z2080,Z3017⟩,⟨⟨Z489,Z4103,Z489,Z489⟩,Z1381,Z2252,Z3489⟩,⟨Z652,Z1510,Z2435,Z3758⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1810 34),Z2762,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3947,(R u65 Z28 65),(R u65 Z28 65)⟩,Z964,Z1887,(R u55 Z2863 55)⟩,⟨⟨Z329,Z4043,Z329,Z329⟩,Z1262,(R u34 Z2126 34),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z547,Z4124,Z547,Z547⟩,Z1420,(R (R Z2297 u47 47) u61 61),Z3578⟩,⟨Z722,Z1551,(R u98 (R u82 Z2577 82) 98),Z3840⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3985,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1021 u88 88),(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4060 u117 117),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,(R u18 Z1297 18),(R (R Z2191 u47 47) u59 59),Z3323⟩,⟨⟨Z598,Z4141,Z598,Z598⟩,Z1440,Z2337,Z3632⟩,⟨(R u15 Z787 15),(R u34 (R u1 Z1669 1) 34),(R Z2643 u119 119),Z3876⟩⟩,⟨⟨⟨Z194,(R Z4008 u117 117),Z194,Z194⟩,(R u18 Z1087 18),Z2016,Z2990⟩,⟨⟨(R u65 Z446 65),Z4077,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1337,Z2229,Z3439⟩,⟨⟨(R u15 Z621 15),Z4157,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u125 Z1491 125),Z2365,Z3718⟩,⟨(R Z825 u79 79),Z1780,Z2697,Z3911⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4026 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2089,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z498,Z4108,Z498,Z498⟩,(R (R Z1392 u95 95) u123 123),Z2256,Z3496⟩,⟨(R Z667 u79 79),Z1516,(R (R Z2459 u47 47) u64 64),Z3763⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),Z2793,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3952,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z972 18),Z1905,Z2872⟩,⟨⟨Z336,Z4047,Z336,Z336⟩,Z1273,(R u34 Z2137 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z559 u79 79),(R Z4128 u117 117),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1425,(R u125 Z2308 125),Z3591⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R Z1629 u31 31) u64 64),Z2594,Z3854⟩⟩,⟨⟨⟨Z146,Z3989,Z146,Z146⟩,(R Z1046 u23 23),(R u55 Z1964 55),(R u125 Z2955 125)⟩,⟨⟨(R u1 Z411 1),Z4064,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1305 18),Z2200,Z3328⟩,⟨⟨Z605,Z4145,Z605,Z605⟩,Z1446,Z2342,Z3639⟩,⟨Z796,(R u98 Z1735 98),Z2655,Z3895⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4012,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1095 18),Z2029,Z2995⟩,⟨⟨(R u65 Z452 65),Z4083,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1362 u31 31),Z2233,Z3456⟩,⟨⟨(R u15 Z631 15),(R Z4161 u117 117),(R u15 Z631 15),(R u15 Z631 15)⟩,Z1501,Z2370,Z3730⟩,⟨(R u18 (R u1 Z836 1) 18),Z1791,(R u55 Z2704 55),Z3915⟩⟩,⟨⟨⟨Z275,(R Z4030 u23 23),Z275,Z275⟩,Z1199,Z2097,Z3112⟩,⟨⟨(R u15 Z513 15),Z4112,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1398,Z2261,Z3506⟩,⟨Z674,Z1529,(R (R Z2484 u111 111) u128 128),Z3784⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),(R Z2801 u117 117),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3957,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z983 18),(R u34 Z1916 34),(R (R (R (R Z2910 u88 88) u104 104) u119 119) u128 128)⟩,⟨⟨(R Z348 u79 79),Z4051,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1283,(R u98 Z2152 98),(R u125 Z3208 125)⟩,⟨⟨(R Z564 u79 79),Z4132,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1429,(R Z2324 u111 111),Z3602⟩,⟨(R u15 Z779 15),(R (R Z1653 u88 88) u95 95),(R u55 Z2606 55),Z3861⟩⟩,⟨⟨⟨Z172,Z3995,Z172,Z172⟩,(R Z1071 u117 117),(R u55 Z1977 55),Z2965⟩,⟨⟨(R u1 Z423 1),Z4069,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1322 82),(R Z2218 u111 111),Z3341⟩,⟨⟨Z611,Z4149,Z611,Z611⟩,(R (R Z1469 u31 31) u61 61),Z2349,Z3651⟩,⟨Z817,(R u98 Z1740 98),Z2679,Z3901⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4017 u23 23),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1119 82),Z2065,Z3012⟩,⟨⟨Z472,Z4095,Z472,Z472⟩,(R (R Z1367 u31 31) u59 59),Z2241,Z3463⟩,⟨⟨Z638,Z4165,Z638,Z638⟩,Z1506,Z2376,Z3739⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1796 u97 97),(R u55 Z2713 55),Z3920⟩⟩,⟨⟨⟨Z293,Z4034,Z293,Z293⟩,Z1235,(R Z2111 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u15 Z524 15),Z4116,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1403,Z2267,Z3546⟩,⟨Z709,Z1538,Z2488,Z3816⟩,⟨Z948,Z1854,(R u63 (R u55 Z2814 55) 63),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3944,(R u65 Z24 65),(R u65 Z24 65)⟩,Z961,Z1875,Z2859⟩,⟨⟨(R u15 Z309 15),Z4040,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1256,(R u34 Z2119 34),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z541,Z4121,Z541,Z541⟩,Z1412,Z2275,Z3572⟩,⟨Z719,Z1545,(R u34 (R u18 Z2557 18) 34),Z3833⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3982 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1010 82),(R u98 Z1937 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z384,Z4057,Z384,Z384⟩,(R u18 Z1290 18),(R u98 Z2163 98),Z3317⟩,⟨⟨Z594,Z4138,Z594,Z594⟩,Z1437,Z2333,Z3618⟩,⟨(R u15 Z784 15),(R u34 (R u1 Z1663 1) 34),Z2630,Z3873⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4005,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1081 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2977⟩,⟨⟨(R u65 Z440 65),(R Z4074 u117 117),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1331 82),Z2224,Z3432⟩,⟨⟨Z616,Z4154,Z616,Z616⟩,(R u125 Z1480 125),Z2359,Z3703⟩,⟨Z822,Z1769,Z2691,Z3907⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4023 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2083,Z3071⟩,⟨⟨Z491,Z4104,Z491,Z491⟩,(R Z1388 u95 95),Z2253,Z3491⟩,⟨Z653,Z1513,Z2446,Z3759⟩,⟨(R u82 Z901 82),(R u34 Z1811 34),Z2767,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3949,(R u65 Z29 65),(R u65 Z29 65)⟩,Z967,Z1893,(R u55 Z2865 55)⟩,⟨⟨Z330,Z4044,Z330,Z330⟩,Z1264,(R u34 Z2131 34),(R u125 (R Z3175 u117 117) 125)⟩,⟨⟨Z548,Z4125,Z548,Z548⟩,Z1421,(R (R Z2299 u47 47) u61 61),Z3579⟩,⟨Z723,Z1606,(R u98 (R u82 Z2583 82) 98),Z3841⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3986,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,(R u98 Z1950 98),(R u125 Z2943 125)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4061,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,(R u18 Z1299 18),(R (R Z2193 u47 47) u59 59),Z3324⟩,⟨⟨Z599,Z4142,Z599,Z599⟩,Z1441,Z2338,Z3633⟩,⟨Z788,(R u34 Z1714 34),(R (R Z2645 u119 119) u123 123),Z3878⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4009,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1088 18),Z2020,Z2991⟩,⟨⟨(R u65 Z447 65),Z4078,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1341,Z2230,Z3445⟩,⟨⟨(R u15 Z622 15),(R Z4158 u117 117),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u125 Z1493 125),Z2367,Z3719⟩,⟨(R Z827 u79 79),Z1781,Z2699,Z3912⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4027 u23 23),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1181 u95 95) u119 119),Z2091,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z504,(R Z4109 u117 117),Z504,Z504⟩,(R (R Z1393 u95 95) u123 123),Z2257,Z3498⟩,⟨(R Z668 u79 79),Z1525,(R (R Z2460 u47 47) u64 64),Z3764⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),Z2794,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3954,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z974 18),(R u34 Z1906 34),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z342,Z4048,Z342,Z342⟩,Z1274,(R u98 Z2145 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z560 u79 79),Z4129,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1426,(R u125 Z2310 125),Z3593⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R u55 Z2595 55),Z3858⟩⟩,⟨⟨⟨Z158,Z3991,Z158,Z158⟩,Z1051,(R u55 Z1968 55),(R u125 Z2956 125)⟩,⟨⟨(R u1 Z414 1),Z4065,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1306 18),Z2205,Z3333⟩,⟨⟨Z607,Z4146,Z607,Z607⟩,Z1447,Z2343,Z3641⟩,⟨Z814,(R u98 Z1736 98),Z2656,Z3896⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4013,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1107 82),Z2031,Z3004⟩,⟨⟨Z455,Z4085,Z455,Z455⟩,(R (R Z1363 u31 31) u59 59),Z2235,Z3458⟩,⟨⟨(R u15 Z632 15),Z4162,(R u15 Z632 15),(R u15 Z632 15)⟩,Z1502,Z2371,Z3733⟩,⟨(R u18 (R u1 Z838 1) 18),Z1792,Z2706,Z3916⟩⟩,⟨⟨⟨Z281,(R Z4031 u23 23),Z281,Z281⟩,Z1200,Z2100,Z3113⟩,⟨⟨(R u15 Z518 15),Z4113,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1399,Z2262,Z3521⟩,⟨Z678,Z1530,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3794⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),(R Z2804 u117 117),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3958,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z985 18),(R u34 Z1917 34),(R (R (R Z2911 u88 88) u104 104) u128 128)⟩,⟨⟨Z353,Z4053,Z353,Z353⟩,Z1285,(R u98 Z2154 98),(R u125 Z3211 125)⟩,⟨⟨Z565,Z4134,Z565,Z565⟩,Z1430,Z2329,Z3613⟩,⟨(R u15 Z780 15),(R (R (R Z1654 u88 88) u95 95) u128 128),(R u55 Z2613 55),Z3863⟩⟩,⟨⟨⟨Z175,Z3996,Z175,Z175⟩,(R Z1072 u117 117),Z1997,Z2966⟩,⟨⟨(R u1 Z424 1),Z4070,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1323 82),(R (R Z2219 u111 111) u123 123),Z3352⟩,⟨⟨Z612,Z4150,Z612,Z612⟩,(R (R Z1470 u31 31) u61 61),Z2355,Z3670⟩,⟨Z818,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2680,Z3902⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4018 u23 23),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1120 82),Z2067,Z3013⟩,⟨⟨(R Z484 u2 2),Z4097,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1369,Z2242,Z3465⟩,⟨⟨Z643,Z4166,Z643,Z643⟩,Z1507,Z2378,Z3741⟩,⟨(R u82 (R u65 Z864 65) 82),Z1799,(R u55 Z2716 55),Z3921⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4035,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1236,(R Z2112 u97 97),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u15 Z525 15),Z4117,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1404,Z2268,Z3547⟩,⟨Z715,Z1539,Z2511,Z3817⟩,⟨Z950,Z1860,(R u63 (R u55 Z2817 55) 63),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,Z962,Z1880,(R u55 Z2860 55)⟩,⟨⟨(R u15 Z315 15),Z4041,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1259,(R u34 Z2122 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z542,Z4122,Z542,Z542⟩,Z1413,Z2276,Z3574⟩,⟨Z720,Z1546,(R u34 (R u18 Z2560 18) 34),Z3835⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3983,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1011 82),(R u98 Z1938 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z401 u104 104),Z4058,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u18 Z1293 18),Z2166,Z3318⟩,⟨⟨Z596,Z4139,Z596,Z596⟩,Z1438,Z2335,Z3619⟩,⟨(R u15 Z785 15),(R u34 (R u1 Z1666 1) 34),(R (R Z2641 u119 119) u123 123),Z3874⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4006,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1082 18),(R (R Z2010 u111 111) u119 119),Z2978⟩,⟨⟨(R u65 Z441 65),Z4075,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1332 82),Z2227,Z3434⟩,⟨⟨Z617,Z4155,Z617,Z617⟩,(R u125 Z1482 125),Z2362,Z3706⟩,⟨Z823,Z1777,Z2692,Z3908⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4024 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1178 u88 88) u119 119),Z2086,Z3087⟩,⟨⟨Z492,Z4105,Z492,Z492⟩,(R (R Z1389 u95 95) u123 123),Z2254,Z3493⟩,⟨Z663,Z1514,(R (R Z2456 u47 47) u64 64),Z3760⟩,⟨(R u82 Z902 82),(R u34 Z1812 34),Z2768,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3950,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,(R (R Z1901 u97 97) u117 117),(R u55 Z2866 55)⟩,⟨⟨Z332,(R Z4045 u117 117),Z332,Z332⟩,Z1265,(R u34 Z2132 34),Z3177⟩,⟨⟨Z554,Z4126,Z554,Z554⟩,Z1423,(R (R Z2300 u47 47) u61 61),Z3582⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1617,(R u98 (R u82 Z2586 82) 98),Z3848⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3987,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1032,Z1958,(R u125 Z2944 125)⟩,⟨⟨Z406,Z4062,Z406,Z406⟩,(R u18 Z1302 18),(R (R Z2195 u47 47) u59 59),Z3325⟩,⟨⟨Z600,(R Z4143 u117 117),Z600,Z600⟩,Z1442,Z2339,Z3635⟩,⟨Z791,(R u34 Z1719 34),(R (R Z2646 u119 119) u123 123),Z3879⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4010,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1089 18),Z2025,Z2992⟩,⟨⟨(R u65 Z449 65),Z4079,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1344,Z2231,Z3451⟩,⟨⟨Z628,(R Z4159 u117 117),Z628,Z628⟩,(R Z1494 u95 95),Z2368,Z3722⟩,⟨(R Z828 u79 79),Z1789,(R u55 Z2701 55),(R Z3913 u117 117)⟩⟩,⟨⟨⟨Z244,(R Z4028 u23 23),Z244,Z244⟩,Z1196,Z2093,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z510 u66 66),Z4110,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1394,Z2258,Z3503⟩,⟨(R Z670 u79 79),Z1527,Z2474,Z3765⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),Z2795,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3955,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z981 18),(R u34 Z1910 34),(R (R (R Z2907 u88 88) u119 119) u128 128)⟩,⟨⟨Z345,Z4049,Z345,Z345⟩,Z1277,(R u98 Z2148 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z561 u79 79),Z4130,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1427,(R u125 Z2319 125),Z3595⟩,⟨Z777,(R (R Z1631 u31 31) u64 64),(R u55 Z2600 55),Z3859⟩⟩,⟨⟨⟨Z159,Z3993,Z159,Z159⟩,Z1052,(R u55 Z1970 55),(R u125 Z2957 125)⟩,⟨⟨(R u1 Z417 1),Z4067,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1316 82),Z2211,Z3337⟩,⟨⟨Z608,Z4147,Z608,Z608⟩,Z1452,Z2344,Z3642⟩,⟨Z815,(R u98 Z1737 98),Z2670,Z3899⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4014,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1108 82),Z2034,Z3007⟩,⟨⟨Z459,Z4091,Z459,Z459⟩,(R (R Z1364 u31 31) u59 59),Z2236,Z3460⟩,⟨⟨(R u15 Z633 15),Z4163,(R u15 Z633 15),(R u15 Z633 15)⟩,Z1503,Z2374,Z3735⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1794 u97 97),Z2710,Z3917⟩⟩,⟨⟨⟨Z287,(R Z4032 u23 23),Z287,Z287⟩,Z1202,Z2103,Z3117⟩,⟨⟨(R u15 Z519 15),Z4114,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1400,Z2265,Z3524⟩,⟨Z694,Z1532,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3799⟩,⟨Z917,(R Z1850 u104 104),(R u63 (R u55 Z2808 55) 63),(R Z3935 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3959,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z998 82),(R u34 Z1918 34),Z2912⟩,⟨⟨Z356,Z4054,Z356,Z356⟩,Z1286,(R u98 Z2157 98),(R u125 Z3212 125)⟩,⟨⟨Z588,Z4135,Z588,Z588⟩,Z1432,Z2330,Z3614⟩,⟨(R u15 Z781 15),(R (R Z1655 u95 95) u128 128),(R Z2618 u59 59),Z3864⟩⟩,⟨⟨⟨Z176,Z3997,Z176,Z176⟩,(R Z1074 u117 117),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2968⟩,⟨⟨(R u1 Z426 1),Z4071,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1325 82),(R (R Z2221 u111 111) u123 123),Z3385⟩,⟨⟨Z613,Z4151,Z613,Z613⟩,(R (R Z1471 u31 31) u61 61),Z2356,Z3690⟩,⟨Z819,Z1746,Z2681,Z3903⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4019 u23 23),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1121 82),Z2070,Z3015⟩,⟨⟨Z486,Z4099,Z486,Z486⟩,Z1370,Z2247,Z3467⟩,⟨⟨Z650,Z4167,Z650,Z650⟩,Z1508,Z2379,Z3745⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1800 34),Z2753,(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z300,Z4036,Z300,Z300⟩,Z1242,(R Z2114 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u15 Z529 15),Z4118,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1406,Z2269,Z3553⟩,⟨Z716,Z1540,(R (R Z2537 u97 97) u117 117),Z3818⟩,⟨Z951,Z1866,(R u63 (R u55 Z2820 55) 63),Z3939⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
