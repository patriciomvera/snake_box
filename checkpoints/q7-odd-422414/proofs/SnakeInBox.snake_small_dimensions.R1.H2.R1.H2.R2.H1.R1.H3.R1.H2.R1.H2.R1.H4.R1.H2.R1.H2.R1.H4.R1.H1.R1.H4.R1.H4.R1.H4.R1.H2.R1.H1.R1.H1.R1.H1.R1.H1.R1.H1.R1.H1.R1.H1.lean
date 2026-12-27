import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2088121 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 123155772080156) (lf 141838208024582) (lf 141838208024582)) (lf 10994736874783114616842) (lf 7584096335) (lf 64329148424243)) (node (node (lf 43433863536647) (lf 128657222615126) (lf 43433863536647) (lf 43433863536647)) (lf 102816619602099) (lf 66526426882133) (lf 139104597410012)) (node (lf 118209782145159) (lf 103366643761306) (lf 105181121531399715324264476) (lf 3391803)) (node (lf 53328528744465) (lf 56630687883271) (lf 62129454243881) (lf 3457393))) (node (node (node (lf 11208351879) (lf 1982578) (lf 11208351879) (lf 11208351879)) (lf 3288703019) (lf 12470512453668838203410) (lf 2007157)) (node (node (lf 88520417992841) (lf 136354475212896) (lf 88520417992841) (lf 88520417992841)) (lf 3825639445) (lf 119311441764505) (lf 3187075)) (node (lf 972865490711134356) (lf 68723570745373) (lf 9298167940976811344076) (lf 3293509)) (node (lf 1008911880453062800) (lf 5973286983) (lf 1117020816129196200) (lf 3219847))) (node (node (node (lf 1812062219) (lf 138550679928886) (lf 1812062219) (lf 1812062219)) (lf 25841409253391) (lf 7852499029) (lf 139104933028021)) (node (lf 14161191059) (lf 1396146674501730326) (lf 9150562459341049888920) (lf 3375389)) (node (lf 120409073885339) (lf 139100905906333) (lf 12987084341976316444704) (lf 3391835)) (node (lf 100617059377319) (lf 129207314784459) (lf 1941613) (lf 105562780467216))) (node (node (node (lf 7453250302387237781643) (lf 131954281152576) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62125695688721) (lf 1540279456911474758) (lf 136905574121688)) (node (lf 810733705035423890) (lf 35737953443865) (lf 990912328639266970) (lf 3440943)) (node (lf 121508719763613) (lf 12953551008) (lf 57731273252903) (lf 3309923)) (node (lf 7046766631) (lf 13758980237) (lf 1135039063399416012) (lf 113259898847256)))) (node (node (node (node (lf 9799024774) (lf 138548935098396) (lf 9799024774) (lf 9799024774)) (lf 129204361732267) (lf 6510190609) (lf 1666395641519685682)) (node (node (lf 96216999387271) (lf 138552827412566) (lf 96216999387271) (lf 96216999387271)) (lf 133603213615283) (lf 53332287348761) (lf 3129472)) (node (lf 1253401) (lf 35738222026797) (lf 139103053766869) (lf 3522875)) (node (lf 88521223381137) (lf 127008023060679) (lf 13282196226605859799080) (lf 3424627))) (node (node (node (lf 13356032135) (lf 128654538260526) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 133604958691475) (lf 68727597867093)) (node (node (lf 87970662170764) (lf 136354877866086) (lf 87970662170764) (lf 87970662170764)) (lf 12148170901) (lf 136903762043081) (lf 3293443)) (node (lf 1269787) (lf 139101174472891) (lf 9298154428528259072156) (lf 3293511)) (node (lf 1482921) (lf 13490512009) (lf 59930564976683) (lf 3359103))) (node (node (node (lf 5033385995) (lf 119859250413626) (lf 5033385995) (lf 5033385995)) (lf 1360112928808026126) (lf 14295916693) (lf 1117027414004367540)) (node (lf 12013756563) (lf 12282380438) (lf 1558296054712647754) (lf 3326241)) (node (lf 981886983818403986) (lf 9298023808194401632412) (lf 123709823844512) (lf 3539291)) (node (lf 127005875314855) (lf 981897982156300426) (lf 13429734148749316948012) (lf 123154966773776))) (node (node (node (lf 95117487743115) (lf 117661569302606) (lf 95117487743115) (lf 95117487743115)) (lf 62126769446953) (lf 14564384979) (lf 2072701)) (node (lf 30238247673875) (lf 1531963) (lf 68725987057755) (lf 3244337)) (node (lf 8117288054694580748428) (lf 1581216) (lf 1612345848116068390) (lf 3457383)) (node (lf 15637749927) (lf 1695823) (lf 1974385) (lf 128653061865496)))) (node (node (node (node (lf 4764852231) (lf 1572928) (lf 4764852231) (lf 4764852231)) (lf 102816082649227) (lf 1728595) (lf 134706483585203)) (node (node (lf 113811198697607) (lf 131956025983066) (lf 113811198697607) (lf 113811198697607)) (lf 133602945163411) (lf 66526963769429) (lf 8658067521)) (node (lf 48932092911641) (lf 68723570860077) (lf 139103053766813) (lf 3440961)) (node (lf 123705863938193) (lf 127007486173319) (lf 136904835915977) (lf 3309941))) (node (node (node (lf 110511187370119) (lf 113261912113206) (lf 110511187370119) (lf 110511187370119)) (lf 15906218155) (lf 1089988771796639890) (lf 13724936103172250435636)) (node (node (lf 1812127763) (lf 136355146301546) (lf 1812127763) (lf 1812127763)) (lf 16443154581) (lf 123709622493337) (lf 3482023)) (node (lf 50031738707987) (lf 139100906021037) (lf 1794263) (lf 3162451)) (node (lf 30239724216359) (lf 1044953874296258696) (lf 1630361895557480490) (lf 3473791))) (node (node (node (lf 11476770955) (lf 136351925076026) (lf 11476770955) (lf 11476770955)) (lf 11745411214) (lf 16443482325) (lf 66528306077753)) (node (lf 15944596496403) (lf 66524279136309) (lf 14832853203) (lf 3260709)) (node (lf 33537319477275) (lf 35738222010417) (lf 194621209362531) (lf 3375457)) (node (lf 127005338427527) (lf 1679437) (lf 132507057873069) (lf 133050571571216))) (node (node (node (lf 112710479126669) (lf 128656685744206) (lf 112710479126669) (lf 112710479126669)) (lf 32439284441139) (lf 14564384919) (lf 14020102025498824900700)) (node (lf 47832446984211) (lf 1414163272303001626) (lf 51133398229021) (lf 3326259)) (node (lf 8117414157133615890572) (lf 1745101) (lf 128108608413863) (lf 3391851)) (node (lf 32438747504683) (lf 113813078204559) (lf 16175169768) (lf 138548666662936)))) (node (node (node (node (lf 10134560903) (lf 1835104) (lf 10134560903) (lf 10134560903)) (lf 837765199746654346) (lf 50033618214931) (lf 134156727763122)) (node (node (lf 927837190347636870) (lf 126458870415456) (lf 927837190347636870) (lf 927837190347636870)) (lf 1089973376486105234) (lf 53332287234073) (lf 8657969249)) (node (lf 119307817394325) (lf 35738221912093) (lf 123709890863261) (lf 3547567)) (node (lf 123708011454617) (lf 1035945575462789254) (lf 136905372803241) (lf 3424633))) (node (node (node (lf 110512261243017) (lf 126456051843126) (lf 110512261243017) (lf 110512261243017)) (lf 1062952877763674252) (lf 5973385299) (lf 139104664576213)) (node (node (lf 5570453523) (lf 138554572243056) (lf 5570453523) (lf 5570453523)) (lf 31339772796951) (lf 136904298930329) (lf 3211535)) (node (lf 102814874558611) (lf 106115557073053) (lf 1843297) (lf 3424599)) (node (lf 56628540203047) (lf 58829979639883) (lf 129758144512170) (lf 1179664))) (node (node (node (lf 13624270987) (lf 119859653066816) (lf 13624270987) (lf 13624270987)) (lf 35737416622121) (lf 1761367) (lf 13872528070710125199416)) (node (lf 99516071190675) (lf 66524279136297) (lf 121510733373595) (lf 3162411)) (node (lf 88521223397525) (lf 11806492703664571351088) (lf 16242229475) (lf 3514795)) (node (lf 1035927981128999046) (lf 630797) (lf 139104396091597) (lf 1245208))) (node (node (node (lf 918828892453707914) (lf 138552290541646) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225610002451) (lf 14430036119) (lf 139104664527069)) (node (lf 100615582834823) (lf 103916399648923) (lf 68725987057741) (lf 3473719)) (node (lf 35736342732817) (lf 56630687899719) (lf 127558852591782) (lf 3285391)) (node (lf 58827831894059) (lf 6510207053) (lf 16175169768) (lf 105563585773596))))) (node (node (node (node (node (lf 1138823) (lf 131951865233436) (lf 1138823) (lf 1138823)) (lf 10994736881380184383498) (lf 6510206993) (lf 63228563054643)) (node (node (lf 9961593089371192508422) (lf 131955757547606) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 100617462112403) (lf 48934106603545) (lf 139104597409980)) (node (lf 819738705199775878) (lf 102816283967642) (lf 123709890978005) (lf 3440955)) (node (lf 53330676293657) (lf 12027736546106405347334) (lf 66528037642313) (lf 3482023))) (node (node (node (lf 13355835527) (lf 2031736) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 133605092925651) (lf 68727597867123)) (node (node (lf 720655664502898824) (lf 138553498501216) (lf 720655664502898824) (lf 720655664502898824)) (lf 7852204085) (lf 123709622509769) (lf 3195139)) (node (lf 972861642219094152) (lf 106115557187765) (lf 8265136760400524181660) (lf 3342661)) (node (lf 1008911880453030032) (lf 729161) (lf 1117024664621220008) (lf 3375485))) (node (node (node (lf 2885804043) (lf 105565599039546) (lf 2885804043) (lf 2885804043)) (lf 1360113478899417126) (lf 14564368595) (lf 136905641074869)) (node (lf 10403111059) (lf 1396146124410372118) (lf 1794139) (lf 3490077)) (node (lf 120409073868947) (lf 7084401006900703232156) (lf 15101305049) (lf 3440987)) (node (lf 96218610196615) (lf 129206375243915) (lf 68727060930667) (lf 113259361976336))) (node (node (node (lf 15944059559947) (lf 133053792796736) (lf 15944059559947) (lf 15944059559947)) (lf 35737416605713) (lf 1540279456911474710) (lf 16712106216)) (node (lf 954862087250813074) (lf 66524816023593) (lf 1810525) (lf 3457327)) (node (lf 121506572181645) (lf 1581244) (lf 56631493189671) (lf 3342691)) (node (lf 3825606697) (lf 15906611405) (lf 1080994218401956012) (lf 117657945423896)))) (node (node (node (node (lf 1105927) (lf 1425454) (lf 1105927) (lf 1105927)) (lf 102815948431499) (lf 7584096329) (lf 1666395090623021106)) (node (node (lf 113809185431687) (lf 123159932829786) (lf 113809185431687) (lf 113809185431687)) (lf 133602810945683) (lf 66526426882121) (lf 8658067577)) (node (lf 31338296188951) (lf 35738222026781) (lf 121510733455517) (lf 3350935)) (node (lf 106113677893785) (lf 118210990497927) (lf 136905372803303) (lf 3506547))) (node (node (node (lf 84122371432583) (lf 131953073193006) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 133605092909203) (lf 68727597867061)) (node (node (lf 87970662170760) (lf 138553901154406) (lf 87970662170760) (lf 87970662170760)) (lf 16443154611) (lf 119311441666201) (lf 3326211)) (node (lf 50029725442067) (lf 103916399665309) (lf 1843419) (lf 3162443)) (node (lf 1482925) (lf 15638143177) (lf 1630362445917470794) (lf 3383707))) (node (node (node (lf 5033517067) (lf 123157785346106) (lf 5033517067) (lf 5033517067)) (lf 96218744414351) (lf 14832836821) (lf 1135041812513849524)) (node (lf 14161240211) (lf 12282282134) (lf 1558296054712647706) (lf 3178789)) (node (lf 981886983818403978) (lf 9298010295745849426076) (lf 1859683) (lf 3178845)) (node (lf 127004935774343) (lf 1053955576194228362) (lf 13429788191944845393964) (lf 126453501706256))) (node (node (node (lf 95118293049483) (lf 119860592590926) (lf 95118293049483) (lf 95118293049483)) (lf 62126769446929) (lf 119311441748167) (lf 68727329366109)) (node (lf 47830433718291) (lf 33539064487963) (lf 53332555816989) (lf 3162419)) (node (lf 8117414157133615939732) (lf 178126521466952) (lf 1612345298024710182) (lf 3309929)) (node (lf 15637749897) (lf 5302214727) (lf 7584194609) (lf 131951596797976)))) (node (node (node (node (lf 2617434119) (lf 1687630) (lf 2617434119) (lf 2617434119)) (lf 129205167055019) (lf 50033618231379) (lf 133605898215603)) (node (node (lf 927820697673220230) (lf 133055537627226) (lf 927820697673220230) (lf 927820697673220230)) (lf 133603213598867) (lf 53332287332377) (lf 8658034801)) (node (lf 119307280507029) (lf 68723570860061) (lf 139103322218709) (lf 3473729)) (node (lf 123708011454621) (lf 127008023044231) (lf 136904835915945) (lf 3342709))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 1089990970819895442) (lf 139104933028083)) (node (node (lf 5570224147) (lf 138554169589866) (lf 5570224147) (lf 5570224147)) (lf 1098981675319574676) (lf 136903762026649) (lf 3514795)) (node (lf 50031738707979) (lf 139100906021021) (lf 1794255) (lf 3342675)) (node (lf 56628003282983) (lf 1663051) (lf 130307900334251) (lf 3506559))) (node (node (node (lf 13624254603) (lf 138550948364346) (lf 13624254603) (lf 13624254603)) (lf 96218677297294) (lf 14832803989) (lf 66528305946681)) (node (lf 29139004497941) (lf 35737953558569) (lf 14832853147) (lf 3309861)) (node (lf 51129505521691) (lf 35738222010401) (lf 194621209395299) (lf 3408225)) (node (lf 127005875298439) (lf 630859) (lf 139104127639757) (lf 136349106503696))) (node (node (node (lf 112711552868493) (lf 131955220676686) (lf 112711552868493) (lf 112711552868493)) (lf 63225610018867) (lf 119311441649815) (lf 14020102025498824900668)) (node (lf 47832446984199) (lf 1414163272302936090) (lf 68725718605853) (lf 3359031)) (node (lf 1318945) (lf 14228750536) (lf 127008828350631) (lf 3457387)) (node (lf 58827026571307) (lf 13893197967) (lf 16175169768) (lf 1277980)))) (node (node (node (node (lf 11208302727) (lf 1884262) (lf 11208302727) (lf 11208302727)) (lf 1053937981860438154) (lf 63227757748243) (lf 1099011914909499570)) (node (node (lf 1187857) (lf 128657893703776) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 66526963769369) (lf 8657969217)) (node (lf 119307280490633) (lf 68723839311917) (lf 139103322218653) (lf 3178821)) (node (lf 123708011454609) (lf 1035945575865442438) (lf 132506789159081) (lf 3449251))) (node (node (node (lf 900812294115631238) (lf 128655075131446) (lf 900812294115631238) (lf 900812294115631238)) (lf 1433647) (lf 7852433491) (lf 139104664576181)) (node (node (lf 10134659219) (lf 138554706460786) (lf 10134659219) (lf 10134659219)) (lf 30239992635415) (lf 136903761928345) (lf 3244303)) (node (lf 120407060603027) (lf 139101174472877) (lf 53332555800609) (lf 3490135)) (node (lf 56628003266567) (lf 50033081278475) (lf 129758144315562) (lf 95667175669776))) (node (node (node (lf 11476885643) (lf 123158187999296) (lf 11476885643) (lf 11476885643)) (lf 62125695688745) (lf 48934106587207) (lf 13872528070710125068344)) (node (lf 117108257235091) (lf 66524279136281) (lf 14698569931) (lf 3244331)) (node (lf 121506840682651) (lf 11806492703664571351072) (lf 16242262243) (lf 3539297)) (node (lf 1384489) (lf 7315628109) (lf 139104396091565) (lf 100065759117336))) (node (node (node (lf 1171471) (lf 119861129461846) (lf 1171471) (lf 1171471)) (lf 63225878437907) (lf 972895731106496662) (lf 139104664527037)) (node (lf 118207768879239) (lf 102816351084699) (lf 53332555702301) (lf 3506487)) (node (lf 53328528777233) (lf 56630687948871) (lf 127008761233574) (lf 3375473)) (node (lf 58827026554891) (lf 7583948877) (lf 1990771) (lf 113260167282716))))) (node (node (node (node (node (lf 1204359) (lf 133051376877596) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 7583948817) (lf 1666395641519816786)) (node (node (lf 96216999387275) (lf 133055269191766) (lf 96216999387275) (lf 96216999387275)) (lf 133602945179827) (lf 53332287348809) (lf 139104597278908)) (node (lf 963853893275631750) (lf 1548349) (lf 123709890977997) (lf 3473723)) (node (lf 53330676293649) (lf 127007486189767) (lf 66528037642281) (lf 3539313))) (node (node (node (lf 11208417415) (lf 2064508) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 118211795902611) (lf 68727329415253)) (node (node (lf 720655664502898824) (lf 131956831289446) (lf 720655664502898824) (lf 720655664502898824)) (lf 7852236853) (lf 136904298930391) (lf 3227907)) (node (lf 972865490711134344) (lf 106115557187757) (lf 9298167940976811344028) (lf 3162439)) (node (lf 160532187676712) (lf 14564270279) (lf 1925227) (lf 3391869))) (node (node (node (lf 5033287691) (lf 113262180548666) (lf 5033287691) (lf 5033287691)) (lf 1360113478899417102) (lf 14832804051) (lf 139104664330421)) (node (lf 12013723795) (lf 100617327796375) (lf 51133398278171) (lf 3522845)) (node (lf 120409073868939) (lf 9298023808194401697964) (lf 15101304993) (lf 3473755)) (node (lf 127005338443943) (lf 129206509461643) (lf 68727060930637) (lf 117657408552976))) (node (node (node (lf 42333143965709) (lf 136352327729216) (lf 42333143965709) (lf 42333143965709)) (lf 62126769446957) (lf 1540279456911376406) (lf 16712106200)) (node (lf 954862087519248530) (lf 66524816023577) (lf 53332555817045) (lf 3522863)) (node (lf 121508719730829) (lf 12953551008) (lf 1612345848116297798) (lf 3359079)) (node (lf 7046832169) (lf 15906480269) (lf 1135037413930401964) (lf 119856968712216)))) (node (node (node (node (lf 1543626759) (lf 1490998) (lf 1543626759) (lf 1543626759)) (lf 129205167038635) (lf 6510157841) (lf 134706483716307)) (node (node (lf 113811198713999) (lf 126458467762266) (lf 113811198713999) (lf 113811198713999)) (lf 102816619585683) (lf 48934106505241) (lf 8658067569)) (node (lf 48930482233367) (lf 68723839311931) (lf 139103053766861) (lf 3375425)) (node (lf 123705863938201) (lf 127007083520135) (lf 132506789404873) (lf 3539315))) (node (node (node (lf 92918464454791) (lf 136351119769646) (lf 92918464454791) (lf 92918464454791)) (lf 12684992683) (lf 133605361344659) (lf 13724918087124272185396)) (node (node (lf 87970662154376) (lf 131957099724906) (lf 87970662154376) (lf 87970662154376)) (lf 12685058197) (lf 136903762043033) (lf 3350935)) (node (lf 50029725442059) (lf 139100906021045) (lf 1843415) (lf 3457359)) (node (lf 12081004712) (lf 14564270217) (lf 1630362445917470762) (lf 3408255))) (node (node (node (lf 9597722763) (lf 126456320278586) (lf 9597722763) (lf 9597722763)) (lf 11745444006) (lf 16443449557) (lf 1135043461982617780)) (node (lf 14161436819) (lf 100617260679318) (lf 1558296054712582170) (lf 3195173)) (node (lf 981886983751221386) (lf 9298023808193998979228) (lf 63229100089443) (lf 3244381)) (node (lf 100617059360903) (lf 1053962173263995018) (lf 139104396091627) (lf 128652524994576))) (node (node (node (lf 112710479093899) (lf 123159127523406) (lf 112710479093899) (lf 112710479093899)) (lf 91882494582086001678942224) (lf 119311441748119) (lf 68727329366077)) (node (lf 47830433718279) (lf 33539064422427) (lf 68725718605909) (lf 3277107)) (node (lf 8117414157133615939724) (lf 1679561) (lf 128108608643271) (lf 3342697)) (node (lf 127554691580040) (lf 5302214671) (lf 7584161841) (lf 133051108442136)))) (node (node (node (node (lf 4764917767) (lf 1753174) (lf 4764917767) (lf 4764917767)) (lf 129204361715851) (lf 63228026200147) (lf 134156727894226)) (node (node (lf 927837190414786698) (lf 136354072559706) (lf 927837190414786698) (lf 927837190414786698)) (lf 837769598330101906) (lf 66526426865689) (lf 8658034785)) (node (lf 88520954929289) (lf 35738221977629) (lf 123709890928797) (lf 3506497)) (node (lf 106113677861009) (lf 963883583378350214) (lf 128108608430249) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 119858981978166) (lf 110511187435657) (lf 110511187435657)) (lf 15906349229) (lf 1089990970954113170) (lf 136905641320661)) (node (node (lf 3422773267) (lf 133057014022256) (lf 3422773267) (lf 3422773267)) (lf 1499191) (lf 136904298930377) (lf 3547567)) (node (lf 10404224881745549475850) (lf 106115557138589) (lf 1761487) (lf 3359063)) (node (lf 56628540153895) (lf 50033081294923) (lf 130307900137643) (lf 3539327))) (node (node (node (lf 10403045515) (lf 113262583201856) (lf 10403045515) (lf 10403045515)) (lf 35737416622125) (lf 16443416725) (lf 66527500640313)) (node (lf 46731190542357) (lf 35737953558553) (lf 121510733439179) (lf 3326245)) (node (lf 85837127663781805736280084) (lf 35738221944865) (lf 133606435250403) (lf 3440993)) (node (lf 819750800968704134) (lf 761933) (lf 139104127639725) (lf 138548129792016))) (node (node (node (lf 112711552966797) (lf 133054732320846) (lf 112711552966797) (lf 112711552966797)) (lf 32439284424723) (lf 14430134471) (lf 14020102025498824769596)) (node (lf 100615582834835) (lf 1414162721943142426) (lf 68725987057749) (lf 3408183)) (node (lf 35736342732825) (lf 1630279) (lf 127558852821190) (lf 3244397)) (node (lf 58827831877675) (lf 13893165199) (lf 1974508) (lf 100066027552796)))) (node (node (node (node (lf 13355786375) (lf 1917034) (lf 13355786375) (lf 13355786375)) (lf 1053944578930204810) (lf 63228026183699) (lf 1099011914909499570)) (node (node (lf 2214731791) (lf 131956428636256) (lf 2214731791) (lf 2214731791)) (lf 3825639475) (lf 66526426767385) (lf 8657838145)) (node (lf 720660063086346376) (lf 68723839311901) (lf 139103053717661) (lf 3227973)) (node (lf 1008894837687255184) (lf 1646665) (lf 136904835670185) (lf 3539321))) (node (node (node (lf 900812294652502150) (lf 131953610063926) (lf 900812294652502150) (lf 900812294652502150)) (lf 26941189349415) (lf 7852466261) (lf 134706483601589)) (node (node (lf 10403094675) (lf 138555109113976) (lf 10403094675) (lf 10403094675)) (lf 1396146674501828646) (lf 9150593986187843240136) (lf 3162395)) (node (lf 102814874558603) (lf 139101174472861) (lf 6510321697) (lf 3539287)) (node (lf 56628540137479) (lf 12175328513094859710474) (lf 1062978719843958954) (lf 100065222246416))) (node (node (node (lf 13624369291) (lf 126456722931776) (lf 13624369291) (lf 13624369291)) (lf 35737416622097) (lf 48934106587159) (lf 13872528070709319761976)) (node (lf 99516339658901) (lf 35737953542169) (lf 14698569883) (lf 3309867)) (node (lf 86322065875085) (lf 11806492703664571285536) (lf 1892455) (lf 3162467)) (node (lf 3288670247) (lf 14832738507) (lf 132507057627309) (lf 102264782405656))) (node (node (node (lf 43433863553039) (lf 123159664394326) (lf 43433863553039) (lf 43433863553039)) (lf 11289920813158069854226) (lf 1777753) (lf 139104664395965)) (node (lf 118209782161559) (lf 103366643826858) (lf 68725987057693) (lf 3522871)) (node (lf 53330676293661) (lf 47834057990151) (lf 1908841) (lf 3408241)) (node (lf 58827831861259) (lf 6510207049) (lf 64329148555347) (lf 117658213859356))))) (node (node (node (node (node (lf 1204363) (lf 136349911810076) (lf 1204363) (lf 1204363)) (lf 96218878664843) (lf 7584096333) (lf 1666395641519816754)) (node (node (lf 113809185431691) (lf 136353804124246) (lf 113809185431691) (lf 113809185431691)) (lf 102816485367955) (lf 66526963769431) (lf 139104060407996)) (node (lf 963870385950048390) (lf 35738222026805) (lf 139103322218715) (lf 3506491)) (node (lf 10625756950164750401552) (lf 113812943986823) (lf 13282196222757367775272) (lf 3391859))) (node (node (node (lf 13355901063) (lf 105564793733166) (lf 13355901063) (lf 13355901063)) (lf 3288702989) (lf 133605361361107) (lf 68727329415221)) (node (node (lf 79724123619464) (lf 133056342933606) (lf 79724123619464) (lf 79724123619464)) (lf 12685058227) (lf 123709622509721) (lf 3285391)) (node (lf 972865490711117960) (lf 106115557187741) (lf 9298167940976811278492) (lf 3211591)) (node (lf 1417385) (lf 15638012103) (lf 59930565173323) (lf 3416479))) (node (node (node (lf 2885902347) (lf 117660227125306) (lf 2885902347) (lf 2885902347)) (lf 1360113478899384334) (lf 16443416787) (lf 1135043461982863540)) (node (lf 14161207443) (lf 12282380454) (lf 51133398212635) (lf 3293473)) (node (lf 981870491076804746) (lf 9298023808194401697948) (lf 15101272225) (lf 3490139)) (node (lf 100616656707719) (lf 129207314768011) (lf 68727060930605) (lf 119856431841296))) (node (node (node (lf 86321394720907) (lf 138551351017536) (lf 86321394720907) (lf 86321394720907)) (lf 35737416572945) (lf 1540278906820018198) (lf 16712007896)) (node (lf 1237015) (lf 66524279021593) (lf 53332555817037) (lf 3211569)) (node (lf 6936696433977169445004) (lf 12953551008) (lf 1612345848116297766) (lf 3424615)) (node (lf 11342766217) (lf 1062970472097464460) (lf 1135039063399170220) (lf 123155503644696)))) (node (node (node (node (lf 2617368583) (lf 1523770) (lf 2617368583) (lf 2617368583)) (lf 129204227498123) (lf 7584096273) (lf 134706483716275)) (node (node (lf 113811198697611) (lf 128657491050586) (lf 113811198697611) (lf 113811198697611)) (lf 133603213631667) (lf 66526426882073) (lf 8658067553)) (node (lf 48932092846103) (lf 68723570860085) (lf 121510733389981) (lf 3408193)) (node (lf 106113677893777) (lf 127008023109831) (lf 132506789404841) (lf 3277173))) (node (node (node (lf 92919001325703) (lf 105565330604086) (lf 92919001325703) (lf 92919001325703)) (lf 11611234445) (lf 981902380739747986) (lf 13724936101522781667380)) (node (node (lf 1204243) (lf 133056611369066) (lf 1204243) (lf 1204243)) (lf 16443220149) (lf 136904298930389) (lf 3449251)) (node (lf 50031738724379) (lf 103916399599773) (lf 1843407) (lf 3490127)) (node (lf 1368103) (lf 15638012041) (lf 1630362445917274154) (lf 3441023))) (node (node (node (lf 10403029131) (lf 131953878499386) (lf 10403029131) (lf 10403029131)) (lf 11745443982) (lf 14564368533) (lf 2039929)) (node (lf 1220629) (lf 35737953558581) (lf 1558295504352788506) (lf 3227941)) (node (lf 1286173) (lf 1581121) (lf 194620672491619) (lf 3318163)) (node (lf 127005875364007) (lf 1053962173398212746) (lf 132507057873101) (lf 131951059927056))) (node (node (node (lf 95118293082253) (lf 126457662455886) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 14564384967) (lf 68727329235005)) (node (lf 47832447000599) (lf 1414163272303001642) (lf 68725718605901) (lf 3309875)) (node (lf 8117414155484147122316) (lf 1745097) (lf 128108608643239) (lf 3359083)) (node (lf 1400875) (lf 1504245711217672206) (lf 13577380161132188991536) (lf 136349643374616)))) (node (node (node (node (lf 9597689991) (lf 1785946) (lf 9597689991) (lf 9597689991)) (lf 129205167022219) (lf 63228026216531) (lf 134156727894194)) (node (node (lf 927837190414786694) (lf 138553095848026) (lf 927837190414786694) (lf 927837190414786694)) (lf 1089971177462849682) (lf 66526963769417) (lf 8658034753)) (node (lf 119307817394327) (lf 68723839311925) (lf 139103322218701) (lf 3522881)) (node (lf 123705863905425) (lf 1035941177416278150) (lf 136905372803273) (lf 3375481))) (node (node (node (lf 110512261177481) (lf 123157516910646) (lf 110512261177481) (lf 110512261177481)) (lf 15906218125) (lf 1744981) (lf 136905641320629)) (node (node (lf 5570256915) (lf 136355548954736) (lf 5570256915) (lf 5570256915)) (lf 31339772796967) (lf 123709622395033) (lf 3383707)) (node (lf 10404368996933625331722) (lf 139101174472885) (lf 123159933796558) (lf 3408215)) (node (lf 30239724199943) (lf 58829979623499) (lf 129758144512202) (lf 85771570872336))) (node (node (node (lf 11476787339) (lf 117660629778496) (lf 11476787339) (lf 11476787339)) (lf 62125695688749) (lf 9003002018649834406036) (lf 13872528070710125199448)) (node (lf 86321931657363) (lf 66524816023607) (lf 121510733439131) (lf 3211559)) (node (lf 85837127663781805736280076) (lf 35737953509409) (lf 15705358563) (lf 3490145)) (node (lf 1035923583082487942) (lf 893005) (lf 130307900154029) (lf 85772107743256))) (node (node (node (lf 918828891648401546) (lf 136353267253326) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878470707) (lf 14430134423) (lf 14020102025498287898684)) (node (lf 118207768879251) (lf 103916399648939) (lf 53332555767837) (lf 3424567)) (node (lf 53328528777241) (lf 47834058006599) (lf 127558852821158) (lf 3309933)) (node (lf 32438747488267) (lf 113813011087502) (lf 1974504) (lf 102265050841116)))) (node (node (node (node (lf 10134610055) (lf 1966192) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 12470512451469814947858) (lf 133605831098546)) (node (node (lf 3288473615) (lf 133055940280416) (lf 3288473615) (lf 3288473615)) (lf 7852171315) (lf 136903762043093) (lf 3162371)) (node (lf 7969714099905612644488) (lf 68723570810909) (lf 139103053652125) (lf 3260741)) (node (lf 1008911880453062808) (lf 598087) (lf 1080992019110232232) (lf 3187075))) (node (node (node (lf 1138699) (lf 136351656640566) (lf 1138699) (lf 1138699)) (lf 26941189316623) (lf 5973385237) (lf 139104933028053)) (node (lf 12013707411) (lf 1396146674501828630) (lf 8265118743802991411352) (lf 3244315)) (node (lf 120407060603019) (lf 139100905971869) (lf 6510288929) (lf 3359067)) (node (lf 10847144907794660253702) (lf 129206509478091) (lf 129207784521898) (lf 102264245534736))) (node (node (node (lf 13624500363) (lf 128655746220096) (lf 13624500363) (lf 13624500363)) (lf 62126769446959) (lf 47834326425623) (lf 136905641238745)) (node (lf 117108525703317) (lf 66524816023605) (lf 14698504347) (lf 3359023)) (node (lf 103914654638221) (lf 11806492703664302850080) (lf 57731273482279) (lf 3260771)) (node (lf 3825541159) (lf 15906480331) (lf 139104127393965) (lf 105563317338136))) (node (node (node (lf 43433863536651) (lf 126458199326806) (lf 43433863536651) (lf 43433863536651)) (lf 11289920815357093109778) (lf 53332287348821) (lf 139104127525053)) (node (lf 118209782145171) (lf 103366643826842) (lf 105180088500219139439820828) (lf 3359035)) (node (lf 35736342700049) (lf 56630151012359) (lf 66528037642343) (lf 3441009)) (node (lf 10994520702001000833034) (lf 7583948873) (lf 64329148555315) (lf 119857237147676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x209e130826b104d 0x209c3dd825f0f81 0x228420088768f77 0x1d963d58764904f) (w 0x22fe44c857f1141 0x1faa460c7ab0e19 0x230e45b889d0936 0x1e6238bc6b50e2d)) (q (w 0x231e38888c58f36 0x1dfe3cc879b0efd 0xdca464c5550ae9 0x1eac36f48cb8956) (w 0x1e643cd8754919b 0x233e2bf86568f33 0x1ade35b87a90d11 0x1ea2468c7ab0f2d))) (q (q (w 0x1a243a888d38f56 0x1bfe3d586fe91ab 0x207c46bc40f0f71 0x1c843a786d291b3) (w 0x23761b588db834a 0x15ac3b4c6b10ed1 0x2386148800891bf 0x1a24469c8d30f2d)) (q (w 0x1962472c8cf11c7 0x230436f48e78f2e 0x234646886f28dbf 0x1dea474c1e90b45) (w 0xdca475c7a90f56 0x84c12948ed87ce 0x23c60e682ca91df 0x23343bd48f381f2)))) (q (q (q (w 0x23d614782fc919b 0x200a47bc25f06bd 0x1a2247cc89109d6 0xc2c40148fb8f66) (w 0x202c109880e91fb 0x240607382c891ff 0x202c40781f90489 0x241614980089207)) (q (w 0x9f4365879f0dd5 0xb5c15e46eb834a 0xe9c2b885a0920f 0x242e18683589213) (w 0x243612d85850bdd 0x243e014838903ad 0x244611682310d05 0x1c72489c5cd0be1))) (q (q (w 0x13fc1b5874d0f2a 0x1d36256866689ff 0x214a48ac6330c31 0x210a48bc867064e) (w 0x245e48b833d0666 0x24663d287a70ea5 0x1d5a48dc18d1031 0x247638a87578eb2)) (q (w 0x2042396c7830e59 0x1cba48fc8190d3a 0x1abc37b472f8eb2 0x1e943d3870e8d5f) (w 0x4ec09f80088def 0x4e409e80088e1f 0x1cfe3d5873e9243 0x1e9c38049238ea2))))) (q (q (q (q (w 0x249634888a28e03 0x1a22493c73f0f45 0x144c1b947af8f5e 0xcec1b349298a2e) (w 0x232e25088ca9257 0x1b8a496c1cf0499 0x24be38982470d62 0x5260a580070291)) (q (w 0x1bea0a5c7ab0de5 0x1e6c39c46b38d66 0x1bee3d587348de7 0x30c08347358f2e) (w 0x1b8c3c187b08e73 0x24c612386e38d12 0x93a372c6b50dc9 0x73c1664933840e))) (q (q (w 0x24de2868372926b 0x206449cc4871045 0x24f63d387a49277 0x6b249fc4ad0cc9) (w 0xb5c450494183d2 0x1bb24a1c83710b6 0x1a9e368827f0d4e 0x1b52368c71b06d5)) (q (w 0x236a356c1a50d5a 0x94a150c36b0542 0x18cc33246d580aa 0x236e0a283008ddb) (w 0x25024a2c32506c5 0x251e33286670c6e 0x252617f805b05f9 0x9324a5c91d06b9)))) (q (q (q (w 0x84c2dd494d8426 0x25462aa85b8929f 0x1d02497c92f06b9 0x255639b89538f4e) (w 0x1a2c43249578996 0x1a5c41149598d22 0x22ac2c588b892b7 0x257631986609157)) (q (w 0x206c34c858b103d 0x162c43f495f9032 0x1a2c450487f9106 0x1a5441149618d1e) (w 0x1a6445049639032 0x17642fa49658d26 0x25a620b881692cf 0x25ae42d869510c9))) (q (q (w 0x25ac34e86971141 0x7142c7857892d7 0x24ae49581ac92db 0xb1a4b7c19906d1) (w 0x73c2bc4971854e 0x25d60e7825292e7 0x229e45384171119 0x25de186830b1011)) (q (w 0x1a241ae88c10f51 0x2082460c31d0f53 0x15fc2b44979882e 0x84436a830092f7) (w 0x25f62a6881c8dab 0x153444d497f9042 0x260e15480e49303 0x93a4c2c50f02d1)))))) (q (q (q (q (q (w 0x7a42fb49878422 0x262e0e082509313 0x22da3d9c7590f65 0x25964b2889d0d2a) (w 0x263607a828d0591 0x1e024c7c3ab0bed 0x16ec2ad49918d62 0x13cc445499380ba)) (q (w 0x16ea4cac8011146 0x1dba4cbc22d046a 0x15f42fb476f8f56 0x1e5c4ccc65d0f57) (w 0xc4c0fc82f29337 0x267e12e835e933b 0x1e22466c8cd0bdd 0x15c05147898f36))) (q (q (w 0x17042fa49a180a2 0x26962fa881e9347 0xbf237ac7a70de9 0x19724d3c1ef04de) (w 0x1bfc3cb49a98f2e 0x26b6386835a9357 0x1b2c4d7c79f0d3d 0x7ec4d8c1a50002)) (q (w 0x126c32d41f383e6 0x26d631188229367 0x3923c3c7a70f0d 0xeb401d49b7889e) (w 0x26ee386835c9373 0x24dac9b51049 0x1df234fc6a10d3e 0x188433946a1927a)))) (q (q (q (w 0x26f631186088efb 0x234616088d10cb9 0x26fe16a82d70fdd 0x20b642881f91059) (w 0x1c224e0c2db0fb1 0x170433b46b58d6a 0x270e31186748e13 0x15aa4d9c2db1365)) (q (w 0x1bfc3d149c58372 0x16c02e85be938f 0x272e2e086729393 0x273602b80590b7d) (w 0x21ca4e7c2d706bd 0x15fc4d449d1881e 0x274e2bf865c9353 0xd7c3c086b10e25))) (q (q (w 0x188418286848d63 0x27562e686808f03 0x20424ebc40f103d 0x142449b49d985ae) (w 0x276e4668244926f 0x1a124eec44d0c91 0x278627189df8c42 0x1c143b9c7830ee5)) (q (w 0x1a1c15786808e0b 0x278e116824e8f07 0x1a1c34082af0c91 0x279e19b868493cb) (w 0x16ba4f4c27705e1 0x1c1417949eb83f2 0x1e9c3b847058b5e 0x27b622384308ee3))))) (q (q (q (q (w 0x17c24f7c6b505dd 0x6e415e49f18b1a 0x27d6228868693e7 0x1cc638d879f0e61) (w 0x15924fbc6210cb5 0x1e7c39549f98afa 0x27ee31188788e57 0x207a4fec3290d09)) (q (w 0x123c4e949ff8bee 0x20ac12e87ce93a7 0x280611d825f1057 0x19da415c7bb1055) (w 0xb6c4324a038b86 0x1d9e3cd8766940b 0xdca3cdc8cd048d 0xc4c3fc45058a0a))) (q (q (w 0x281e2258372919b 0x282643084050f81 0x1d02505c4b506e5 0x11141b946f58dea) (w 0x140e28185048e83 0x188c282c48f0cb5 0x283e3108660941b 0x1c6a508c7730b5d)) (q (w 0x26be1b58001135e 0x284e13882751361 0x285633e82af0c99 0x224250bc54b0c2d) (w 0xb3250cc7c7080a 0xa3c1814a1b851e 0x287e1928300943b 0xdca510c44d0d01)))) (q (q (q (w 0x1a744334a23806e 0xe941ca4a258d1e 0x252e4a58540944f 0x149629283710a4d) (w 0x692293c4510c29 0x40400446a78d4e 0xa3c30f4a2981fe 0x28b614182c89457)) (q (w 0x1a5c44e84a5116d 0x234c32d4a2f8d3a 0x28c631188d38d12 0x1eb2519c8d50a81) (w 0x1a242648a3592a6 0x28e634784e9146f 0x9dc26586f5057d 0xeec4d746f5882e))) (q (q (w 0x155430a4a3b876a 0x28fe11a81ac947b 0x2906348831d06b5 0x290e15586110c91) (w 0x16aa522c3e30bc9 0x162c2fb4a478b86 0x292e0c583649493 0x293625b84b106e5)) (q (w 0x282a527c2e51331 0x81c0d64a0b895e 0x17741b94a518012 0xbf2529c98f0be6) (w 0xf252ac2ab055e 0x295e05680a9002e 0x150252cc4e90999 0x185a491c4cb1246))))))) (q (q (q (q (q (q (w 0x17543264a5b851e 0x1acc39d4a5d835a 0x297e2e881ac8d67 0xe6629a839907ed) (w 0x2872530c4eb1465 0x163c2bb4a63842e 0xdaa533c1c914cb 0x28ca534c72307fa)) (q (w 0x1eb43444a6b89c6 0x29be3d287a714db 0x1ece34487b30e75 0x28ca538c37b08ca) (w 0x8c410c4a7389fa 0x29de1cb847a94eb 0xb2a53cca6f0ce1 0x13a45194a7b838e))) (q (q (w 0x29fe1938a4a94fb 0x1e963d287a70f59 0x292a391c72306d5 0x72c53247a7867a) (w 0x19da3d6c1ad0bce 0xc340c1835b0dee 0x1cee3ac873a9497 0x1e9634487a50ced)) (q (w 0x1ed2532c2171209 0x1a2417a8a818d6a 0x1d6c38b8a409507 0x1bf638c86fc950b) (w 0x2a1e34482bf0f6a 0xbc2544c1831465 0x6641b24a8b8626 0x2a3e5328218951b)))) (q (q (q (w 0xb24548c02503ad 0x1ec43444a93858e 0xb240d48a908f63 0xa8c3174a91858e) (w 0x2a5e471865c952b 0x1c6a475c8eb0d11 0x1c6e1b5875d0f3e 0x118254cc57f0ac9)) (q (w 0x6642a44a9b8f66 0x2a7e06382c8953b 0x199a550c3b30b7d 0x7242bb4aa38b26) (w 0xa1430b4aa58b26 0x1c741b54aa78c6e 0x15dc01483948e3b 0x15ea555c5751553))) (q (q (w 0x23a42bd4aad8722 0xabc17f48e98aea 0x2ac617b8294955f 0x1a02559c58b0cc1) (w 0xdd423d4ab58c66 0x2ae60f4859e956f 0x186255dc6210ce9 0xdaa55ec637050a)) (q (w 0x152c30a47218e42 0x187c155864c957f 0x7842c44ac18c2a 0xdaa2c4c5650ad6) (w 0x15f42f847318e62 0x1d643a34ac38aca 0x2a0654086888e8f 0xf22542ca850a81))))) (q (q (q (q (w 0x2b162dc85b700be 0x1a02540ca8105e1 0x11ea563c6390a26 0x132a564c37501ce) (w 0x28d42654acb8252 0x24a43404a358d12 0xbdc1168218959b 0x2b462be8656959f)) (q (w 0xb1a569c58b0be1 0x260a56ac2c9004a 0xd3c4154983817e 0x28562288a149057) (w 0x233a517c69b145d 0x257c4b148cf8d26 0x26ce34a89b292bf 0x243253dc0f914f5))) (q (q (w 0x1a744a5490d8d26 0x230634888c09297 0x2354c6a90001 0x1a8c00046ab8d56) (w 0x635280008d47 0x692352c6cb0349 0x1b3c0d246cb8d9a 0x69636981a48d9b)) (q (w 0x1a221b5c71f06d5 0x1d6436146898f6a 0x1b1638c86c48d87 0x1c92367c79f0eb9) (w 0x1e7c35e46d38f3e 0x1b663cf86d88d7b 0x1b2a351c7a10d45 0x1e5400046cb8f42)))) (q (q (q (w 0x1b363ca86cc8003 0x1d7a38cc7950e39 0x1de41b5471d8ef2 0x1b1e3a786c686d7) (w 0x1aa238fc74f0e51 0x1d3c39046a98e9e 0x1b2638586c88e43 0x1aaa378c70b0de1)) (q (w 0x7a448446ab8e16 0x1c962238a428e17 0x264a394c6911215 0x1a3c53e474f80b6) (w 0x122c24087208eb3 0x1d7e0e982948ebb 0x3340048393085d 0x69c2d085f68ef3))) (q (q (w 0x2a2a3cac5f50bca 0x6c0eb479f825e 0x1ed601183968f43 0x28da484c95314d9) (w 0xf8c2fa490b8772 0x28de2ec8acc9327 0x290e21780cd0c2d 0x51a53ec05b0435)) (q (w 0x8b410d4a8b80b6 0x32c56bc30305fe 0x1adc3864ad9800e 0x1bbe35486ee95b7) (w 0x1cd632d873508c5 0x187a293c4450a4d 0x178a56ec617088e 0x1ab256fc685046a)))))) (q (q (q (q (q (w 0x249c2664ae18636 0xc4c279812f0cee 0x2b9631a8ab295c7 0x2b9e1be8377135d) (w 0x2372574c33906cd 0x104455f4aeb8b06 0x2bb6063842e957f 0xd7a350c6a10ce5)) (q (w 0x231c32e4aef95b6 0x104430c4af186be 0x285a57ac26f15e7 0x24242664a1784de) (w 0x198c2b782c695ef 0x2bee194868695f3 0x19d2572c4af15c9 0x107451d4afd927a))) (q (q (w 0x2bfe5378674883b 0x1cd237bc6f70ce9 0x2b6c520473581de 0x2c0656d835a9483) (w 0x19d43cf86010995 0x2c162e885f49607 0x1a12583c5c10b6d 0x8c42f34b098666)) (q (w 0x22586c5bf1617 0xb6c39a4b0f8042 0x2c461bb8a3a8e6b 0x1dda589c6210c09) (w 0x223bbc5c90e42 0x171446e4b1581f6 0xc941b345c78b8e 0x2b7e56f8680962f)))) (q (q (q (w 0x2c0a58cc6210cc9 0x2a7a581c4f3025e 0xabc3434a9f819a 0x2c763c487429637) (w 0x2c7e56283dd0b6d 0xdca590c731083d 0x2882591c51d0a3e 0x2c964f28a218896)) (q (w 0x1722593c58f0bed 0x16342ba45c98eea 0xcf41b34b298712 0x2cb61c485749657) (w 0xfba597c5551581 0x361be8465001a 0x1972598c5550b6d 0x108c30a4a95952a))) (q (q (w 0x2a5432b4b338c72 0x2cd631d8616952b 0x118423280b30841 0x2cde1ef83ca8843) (w 0x16da59cc18f06cd 0x6b259dc5cf0782 0x63c1b44b3d866a 0x1db6356876c967f)) (q (w 0x2d0633a89190a81 0x2d0e1ad891d0a81 0x13825a2c03303d9 0x48a5a3c145078e) (w 0xe9c2bb4b499306 0x2a443264b4b8af6 0x2cc41ee8ac49523 0x183c3414b4d8aaa))))) (q (q (q (q (w 0xc041538296969f 0xeac4894b518606 0x2d5609e830096a7 0x3dc0044b57842e) (w 0xb8c3944b5981f6 0xc343d44b5b84d2 0xf24003842e96bb 0x2d861bd846096bf)) (q (w 0x2b62329c6530ce9 0x9a41ac4ad9819a 0x18ac31485c705c6 0x179a5b1c6770cea) (w 0x2d962df85b7041a 0x17da5b3c20d0601 0x17644f24b698b1a 0x2db631088d296d7))) (q (q (w 0x244c562858d0ab1 0xa3c1634b6f8b9a 0x3925b9c1af16e3 0x2dd609281270176) (w 0xd6a5bbc3310359 0xdca3c0c8d30f02 0x2c2a287c50f0a16 0x2c2e2db85bf07c6)) (q (w 0x80636686db0401 0x1a0236dc02903a9 0x1b6c2ba4b798bb2 0x11f433246db8aee) (w 0x17c25beca3316f7 0x173c2db4b7f8b9e 0x2e0e2cb83729703 0x2e16254849f06e5)))) (q (q (q (w 0x2cb25c3c5910ae9 0xe945554b2d8b22 0x12cc1b94b898aea 0x11f45194b8b8976) (w 0x2e3e2c58666971b 0x1a1a5c8c5970ccd 0xdca5c9c5d5132e 0xc341ad4b958ba6)) (q (w 0x2e66186835c972f 0x2e6e2ea83310d0d 0x2e76320832d0d09 0x2e7e18080c9052d) (w 0x1e243024ba185fa 0xecc5834ba38f5e 0x2e9614682cc960f 0xb2c223857108f5))) (q (q (w 0x2e9e07e86670cca 0x2ea6195828105fd 0x6b25d5c2af0c95 0xd043434bad9546) (w 0x16643334baf8baa 0x2ece01981249763 0x2ed62cf81a90c95 0x6b25dbc54b0b71)) (q (w 0xd040d64bb98b3a 0x105620a841c9777 0x15d220ec027144d 0x105c5b04bbd88de) (w 0x1e243d747b38f66 0x2f0631b8664977f 0x187a5e1caa30db5 0x24dc55a4bc5885a)))))))) (q (q (q (q (q (q (q (w 0x2f2611a8684978f 0x18625e5c28f05fd 0xaf25e6c6370512 0x1bc0514bcf84de) (w 0x2f4e2ed868297a3 0x2c0a521ca430c29 0x18843314b038626 0x2f5e1df837297ab)) (q (w 0x19925ecc31b1361 0x1b2c3734bdb8c86 0x18fc33246cb84da 0x2f7604380088dcf) (w 0x1cac1de408b8116 0x162c0eb43bd8da2 0x18fc1b9472b8b32 0x2f862448a3297bf))) (q (q (w 0x2aba024c0490779 0x541c143bd8556 0x279200ac46308c2 0x12f21c1c3730ba6) (w 0x2abe2e68b531442 0x15025c0c3bf1701 0xcdc0d647998f32 0xdbc2914be38676)) (q (w 0x99413486ac97cb 0x9a65f1868484cb 0xdca5f3c29d0dd5 0xf745034be98852) (w 0x2fb631a861497d7 0x28841b94bef8846 0x12f25a9c5cd16a6 0x17ca5f8c36d06e2)))) (q (q (q (w 0xa4c1814bf38b1e 0x2fde145861897eb 0x1d025fcc5cd0be9 0x1c843c8474187ba) (w 0x15d41d588e897f7 0x2ffe39d878a97fb 0x2e1a5b5c37116d5 0xb7c3564c01870a)) (q (w 0x30161b885e29807 0x1c3432e85ed06bd 0x17b63d786b7118a 0x118a603c2a50cb1) (w 0x105c2304c09882e 0x303648282fe9817 0xe0a4d4c6b71351 0x9bc16343839252))) (q (q (w 0x304633c8a42981f 0x1a12609c6410cc9 0x174c3404c158c82 0x306631d8684982f) (w 0xbca60dc63b0d05 0xf8c2f84c1d8d6a 0x3bc37a4c1f86e6 0x17c432f86808deb)) (q (w 0x9ec34f4c218bb2 0xd942288baa84f7 0x11343254c238cca 0x198a613c663184b) (w 0x5ec5a04c29855e 0xf8403b4c2b89fa 0x30be2038722985b 0x19d2618c12f0995))))) (q (q (q (q (w 0x15544744c339632 0x940638008986b 0x9440e88556986f 0x8542dd4c398426) (w 0x30f620088309877 0x89c1ec843f0541 0x89e0ab815503c6 0x1ef2150c1ef0489)) (q (w 0x20da1ecc831080a 0x2a1221fc83d0802 0x13f44a54a8589fa 0xb9441f4c3f863a) (w 0x310e10983029883 0x16fa622c49b0eb1 0x2b6c3944c478aaa 0x312e18986769893))) (q (q (w 0x20fa626c1ef049d 0x30f441e4c4f8936 0x126c1728b42987b 0xb7c18b835a9687) (w 0xd6c151867498a3 0x9643524c53862e 0x14541b94c5584aa 0xb741ad4c578a32)) (q (w 0x9640d24c59860e 0xa9c1814c5b84aa 0x5041804c5d8602 0x1134221861498bf) (w 0x318e044825098c3 0x3182632c21500c1 0x110c2174c678aaa 0x31ae153868498d3)))) (q (q (q (w 0x255e605841712ad 0x15da5bfcb7f1415 0x110c5764c6d838a 0x16e41ef83c895db) (w 0x2fec54a4c6f8b7e 0x2fee19a8364952b 0x5aa638c29305fd 0x2cf2639c3330272)) (q (w 0x15fc5784b3d8672 0x2f40b84af184be 0xebc52b4c7582da 0x76263bc0ad03d6) (w 0x15545864c7983d2 0xeac1b94b0d9662 0xa2431b861698f7 0x31fe55f8a4698fb))) (q (q (w 0x6b2640c1c50499 0xbf2641c3250646 0x28ca642c3010192 0x8cc03b4c878d1e) (w 0x94a644c16902d6 0x5ec3f94c8b835e 0x323618987f282f7 0xc4c4ce89c71405)) (q (w 0x271e30f8820933b 0x2ed63338bb50cc9 0x323e3dc89d71031 0x15ec2be81af11a1) (w 0x31400448d18aea 0x185415582949923 0x10143e44c938c3e 0x325e0e782ca992b)))))) (q (q (q (q (q (w 0x15d42bd81e903a9 0xc2c0bc835c9933 0x32761c48c989937 0x29d62df8a750b6d) (w 0x26c264fc3ab0af1 0x148a0d9c1bb0366 0x6ee342868307c6 0x1efa4d8c61705f2)) (q (w 0x9dc30447bf84c2 0x188435085ee9943 0x1a8633386650afa 0x90a36cc6d90d49) (w 0x9dc15e4ca38dca 0x329e1558682994b 0xaf236fc6df0485 0x2eaa654c70d0296))) (q (q (w 0x8d42f34bab8cfa 0x84011857a9957 0x32be12e8b98995b 0xbbc607c1af181d) (w 0x32c637286b50486 0x327a659c7ab0cad 0x177c3434c9f870a 0x32de4fc8660996b)) (q (w 0x34609580d102a9 0x17c2095c54d0c0d 0x31ec3314cb98b2e 0xa9c55885bc98f7) (w 0x174c340868307ba 0x185c30a80cd18f6 0x18cc3328c610c66 0x16e41ef85be8b7b)))) (q (q (q (w 0xf042348a429563 0x276a65dcc610c2a 0x21524edc69b04be 0x276e4ed885b0802) (w 0x32f6053807b103e 0x21cc44e84030f9d 0x204c03e87b8997f 0x32f465f89db1983)) (q (w 0x202c521852b0a66 0x16dc23485c107ca 0x185463083730afa 0x276e1d5859f03d6) (w 0x206265ec40110b5 0x97c4084cc38802 0x331e64a886c998b 0x276a664c6e30491))) (q (q (w 0x84c17b83631976 0xa54630837303de 0x3341d5859f0352 0x24c24edc6170c2a) (w 0x100443049318372 0x332e3ac88589977 0x32fc666c4011025 0xc744004cbf9032)) (q (w 0x334603880ac999f 0xeac1b989db1561 0x20c24edc66318c2 0x289c64c4cd3887e) (w 0x207a66ac2190006 0x33664098cd79986 0x32b466dc1d104a1 0x85466fc00919bb))))) (q (q (q (q (w 0x164c0d6828919aa 0x2c342df8b890bae 0x290c26d85331662 0x185406685bd08d2) (w 0x276e4ed8c610c2e 0x11a45218b3b18f5 0x276e30a8c6113b6 0x207a63dc5d10b71)) (q (w 0xe5464c4cd58bde 0x22e2670c3c90006 0x276c3324ce38d36 0x3396666881e93b7) (w 0x2044673c17d0fe5 0x33ae200881e99d3 0x2ac42dc8cab0601 0x27be4f786889957))) (q (q (w 0x1aa436e4ced861a 0x321400441ff83fe 0x93c126802100aa 0x93402a8b0e8dbb) (w 0x1b741804b0f849e 0x6b4677c2050dbb 0x33ce202881299e3 0x33d634184510c91)) (q (w 0x10143dc4cf78d0e 0x33ee10281ac99f3 0x33f60e680f90599 0x196a67fc2310be9) (w 0x100c3e047998f32 0xc0c11682fe8f83 0x17042a885aa9a03 0x34165a583949a07)))) (q (q (q (w 0x2152683c5550af5 0x33d45cd4d098f82 0x15ea67ac3310baa 0xcc45d04d0b86ea) (w 0x343e222842e9a1b 0x1a024fac9f50c91 0x176c2fa4bc99792 0x344e2ea85b89a23)) (q (w 0x27d43234d158412 0x274620189d08c8f 0x27d6401840f0f6d 0x202627484eb1011) (w 0x1f5a68bc4011121 0x1f923ebc8070936 0x1fda403c8950936 0x154268cc84b09d6))) (q (q (w 0x1f3a3b1c6ad0ec6 0x73416647cf8802 0x347620187cc9a37 0x347e43584030f8d) (w 0x20243ff84fd112d 0x27ee4fd88748fff 0x348645a840f0fa1 0x1a0a691c7890c11)) (q (w 0x26dc08e4d258c66 0xc8c1b249b7824a 0x34a61f185e29a4f 0x234695c0330155) (w 0x34be1098c6e9a5b 0x2bca698c2130b7d 0x325444e4af38c42 0x100c3e24c9590da))))))) (q (q (q (q (q (q (w 0x1f3c3e14d3390d2 0xdbc29447cf93a2 0x1ffc4ca452986da 0x31c40658618932b) (w 0x34d62e1881c93a3 0x34a63418d290d09 0x343a69bc32906cd 0x14b42174d3989ae)) (q (w 0x13f43f94d3b8a56 0x34fe0e18c629a7b 0x8141088009035a 0x350e04280089a83) (w 0x35041278d458112 0x351e29588169a83 0x32a41ac4d4989e6 0x7c01282509953))) (q (q (w 0x1a1c3208bba9a97 0x13a427588250fe6 0x353611881ac9777 0xb1c6a7cd4b1921) (w 0x8d46774d518596 0x35561048c7a9aa7 0x198c33283ab1571 0xdbc55c86669aaf)) (q (w 0x2ae66ab864b089a 0xabc52a805b05fd 0x8c41264d598556 0x94402b821c9ab7) (w 0x357e2bf85ee9abb 0xccc62f4d6184be 0x358e194836298bf 0x2c6e2e68b1b13a9)))) (q (q (q (w 0x3596320832d0d05 0x148c6b3c44b0cc9 0x35a60a785390986 0x1fcc6b489291031) (w 0x165c49b8b23102e 0x2e741f186410bee 0x1a745444d699aca 0x35ae20187b89513)) (q (w 0x16642fb4d6d9026 0x35c62cc86629adf 0x181a6b9c98f06e5 0x35ca6bac97f177e) (w 0x35c431f85f90bb2 0x30845054d718b32 0x16646b886669843 0x20826b4cd69035a))) (q (q (w 0x17343414d719aea 0x35de60981ac9aeb 0x28dc5054d799762 0x1a740be8a32946f) (w 0xb841bc88dc9af7 0x16b41ad856503ea 0xf543b8870d0ed2 0x29b435b87b11466)) (q (w 0x1fcc40881750d3a 0xc1419f833712fe 0x1f6421b868518c2 0x2e145c58373102a) (w 0x11f434085c10bb2 0x28dc40c829b0afa 0x275440e85570b2e 0x35f62c5881b0cbe))))) (q (q (q (q (w 0x1a0c19b8d7b1021 0x112c3f983730bb2 0x20646be84e31646 0x165c32f81ad146e) (w 0x11f46b4880f0b32 0x51a51bc5f71af2 0xbf417f805b13a2 0x35e61dc88169ad3)) (q (w 0x206a30ec61d1041 0xee42664d7b92fe 0x35fe19f86849afb 0x16b26c0cb8518d1) (w 0xe944644d8383f2 0x129c40c4d858756 0x234c16d84010fb2 0xf0c0048291101a))) (q (q (w 0x2b0434985d31662 0x1884633847d1046 0x129e2aa861f0c2a 0x71414a800714e9) (w 0x29940d68d878392 0x155430a861f0c6e 0x3342998c689b13 0x36242088a9a9b17)) (q (w 0x20542aa8ab108fa 0x174c412868d0bae 0x319c1b983bf1662 0x362c30b4a9b903e) (w 0x2a6c2bb4d8b8c2a 0xdcc5c08d8b0cbe 0xe3c1ba855518ce 0x2eb254dc3850722)))) (q (q (q (w 0x14cc5214d8b8c6e 0x6b26c6c55506e2 0x2c342de8285154a 0x33400483c51b1a) (w 0x2a6c6c586171566 0x2a6e1c8838f0aaa 0x2cc400483bf17d1 0xe4454d8231041e)) (q (w 0x10a40044a9b870a 0x16fc55883c506e6 0xe141c885551536 0x2fa62c985769537) (w 0x2cc42eb8d89035a 0x18dc1b98ab1077e 0x155454d86150c6a 0x12254dc3850722))) (q (q (w 0x132426584810916 0x1e8c37d873f08c2 0x5bc3f984f30ce2 0x205421680cb102e) (w 0x14cc21740498822 0x193415780489b17 0x10b40608a430c42 0x174c4128ac11b16)) (q (w 0x1a4c2e083e307ca 0x2e041df881f1662 0x15542d2837107a2 0x5a2024c82307d2) (w 0x1e7c2a087f302e6 0x1cf437d86b50ea2 0x2064274848708c2 0x1cf6412868b0a5e)))))) (q (q (q (q (q (w 0x362e3f9830502dd 0x2a0c380812f05de 0x173440f869314da 0x16c028880f0e7a) (w 0x2cc42df81ef14ca 0x10a440b8009078a 0x205420884270892 0x155456e826f0a4e)) (q (w 0x163c6c385768e7b 0x2c341188a65035a 0x361e2aa8b310b7e 0x15f43cf89ab0cad) (w 0x8bc0b786db0fe6 0x9bc10c8acf034e 0x6b24d5c80f0d16 0x26ac6aa8acf97e6))) (q (q (w 0x2c9c0d649ab8b6a 0x121c4d58c7b1b1b 0x26ae1e2852f1032 0x8dc11a816f0fe5) (w 0x20942e085e715c6 0x8242d186da9b1f 0x7141284d91834e 0x36440d682191b27)) (q (w 0x203c4d58d8f12a2 0x2448282910192 0x361c1d983f1078a 0x18e440b88250d16) (w 0x14cc310863d08aa 0x149c56e873d0c2a 0x2a6c411804906e6 0xe3c1c88385102a)))) (q (q (q (w 0x1962024c3750aaa 0x129c3cb81231382 0x204c26183c90d6e 0x155430a86210092) (w 0x205a1c7c8230d26 0xe5440f838f0a62 0x2d2c2be858f03d6 0x6b410c81c50aee)) (q (w 0xe3e02f80490aaa 0xf2434383711581 0xe9c1ca8531169a 0x69c11682090db6) (w 0x2fc062880d071e 0x14066828b0522 0x17c2da80490aaa 0xfc61658294871f))) (q (q (w 0x1de45608a430c76 0x9c01483c906e2 0x17c1c780090726 0x3232253c5550092) (w 0x18f41f8473d82de 0xf041b984270c2a 0xe340148027094e 0x17c2aa838f0012)) (q (w 0x129e2958cc2871f 0x2b024d5c0491026 0xf241b887790d0e 0x163c40f89ab169a) (w 0xe4c1c681ad1556 0xa2417b8905041a 0x16d40248555071e 0x14217438f80be))))) (q (q (q (q (w 0x10ac0044779872a 0xf043bc49ab8726 0x10b400449c186e6 0x27041b6838d158a) (w 0xe3c30f8add1356 0x1242aa85b500be 0x2a6e1e38008871f 0x2d7e5af8c8d885a)) (q (w 0x1c02e83010529 0x364425383c89b23 0x19ec40f81ad0392 0x2b0415585cd0baa) (w 0x2d2c5af86150c3e 0x204c1b78389071a 0xe3c55885b90092 0x14c41ca44a78aaa))) (q (q (w 0x31ec2d14d91800a 0xe4c3d68aab034e 0x18f431c8d910012 0x1241e384270c2a) (w 0x2ac425383730b72 0x362a6c8c555071e 0x1e8c338867309e6 0x188422a868b0d6e)) (q (w 0x108c5998615104a 0xc029805d072a 0x149c6c888170792 0x2ac42e084a706e6) (w 0x1242aa838f0b72 0x18f46c3438f9046 0x2b742118b330c2a 0x2b02253c55506e2)))) (q (q (q (w 0x129c1b985d308ea 0x2cc40248003072a 0x2b026c3c555071e 0xe4c4d584a7172a) (w 0x129e1c78b310aaa 0xdcc3bc85d31581 0x94410c4d8b8aaa 0x2cc411887ad0512)) (q (w 0x2b741b88cad0b7e 0xfec54a4d918aaa 0x118437d879707fe 0x112409187d9091e) (w 0x207c30a86930822 0x364433485cd0c72 0x9c6c5843718ce 0xe542be8571003a))) (q (q (w 0x361c25388151556 0x204c1ba85550bf6 0xe3c59888230092 0x18f431c87ac894f) (w 0x1bee1b884270c2a 0x207c6c3c0a719f1 0x1bec1b98b3b07ca 0x204c1ca8cad003a)) (q (w 0x16fc59882310092 0x14c42538555071e 0x29c66044a7894e 0x10144ff46fb8492) (w 0x1446c5c0a70f72 0xe3c2df8813139a 0x129c02483a9074e 0x19e42704d918aaa))))))))) (q (q (q (q (q (q (q (q (w 0x185430f8ac10192 0x123c39a4d95885a 0x30409187d91b2f 0xa4c30f8411186e) (w 0x7240e2880d14ea 0x18ec40f81ad0d26 0x16fc59882310b9a 0x20326ccc6210aaa)) (q (w 0x1f6424787350592 0x33461b80c10246 0x2094560868b0822 0x365452186211b32) (w 0x2d2c40a8d910012 0xe941c4838d0752 0xe3c59884a706de 0x2eb21c7c5551046))) (q (q (w 0x2d7c59885bf0462 0x15541b683a5071a 0xe3c31b86350092 0x2cc42c98d4c894f) (w 0xdcc4e08aab1562 0x1242aa89ab094e 0x129e1c786370c6a 0x164c2bb80291b11)) (q (w 0x15545988231035a 0x7145474735871e 0x6b42c985770052 0x2382547c38f0aaa) (w 0x36262bb86db0052 0x204c1ca852d1985 0xfc601383f09987 0x36242b88cc3000a)))) (q (q (q (w 0x2a3c0d3820d0412 0x1cd41ef8ad3103e 0x18d402483731562 0x155430f838f0c6e) (w 0x19cc271873c8e6b 0x8dc11a87a30ce2 0x16e434686b70b82 0x36246aa8209103e)) (q (w 0x203c5d68555034e 0x2448280c9017e 0x1cd41d28591071a 0x188431b84a70c3e) (w 0x129e412838f0aaa 0x1cd630b828513b5 0x270426d83710791 0x155430a825114ea))) (q (q (w 0x1cf414789da8e7b 0x241c68cad0052 0x185430b89ab019a 0xe3c0248555094e) (w 0x17544888950871b 0x185c1428aa5035a 0x129e2aa86330b7a 0x198423a85910729)) (q (w 0x1c00186151b02 0x83c2df83c71562 0x15541c784a7071a 0x1644333473d8092) (w 0x18d41b983a51357 0x6b41078ab10e7a 0x129c1c68285154a 0x6b239ec555071e))))) (q (q (q (q (w 0x16445518bc31aa6 0x16e45588373074a 0x18d431b829514ca 0xe3400380030aaa) (w 0x276c39e838f094e 0x1cf61c785550e7a 0x1440d681e71b15 0x2d7a4e0c8130462)) (q (w 0x16fc55883730712 0x129c1c680030092 0x1cf456e861f071e 0x1244e04a8f8aaa) (w 0x15dc02f8b31139a 0x2a3c10781ad0b26 0x185c31b84a7071a 0x1262aa838f0e7a))) (q (q (w 0xe362e7858d06e5 0xe342d1836d1619 0x2b7431b838f8c76 0x32640d682850c2e) (w 0x17c10a820f1662 0x15542bd81e90006 0x22107c0491192 0x185c10c80cd03a2)) (q (w 0x1cf631b8c7d0c2a 0xa2400481d10431 0x270630a8617019a 0x1cf44e0863d071d) (w 0x7a411885b5035a 0x12446485550af6 0x3a4353438f841e 0xb0415e825704b6)))) (q (q (q (w 0x1e7437286fd0486 0x86416d82e90cb2 0x74c0e8880d1016 0x3a641181ef035e) (w 0x2e041f086e30df5 0x1f6212dc58d06e6 0x207c5fe80e90246 0x3264656801b04b6)) (q (w 0x23242be85fb1016 0xe3c59881ef035e 0x1a2c15886210536 0x30dc1648823104a) (w 0xaac31d863d1582 0x83c0d5873d1382 0x3a62aa80490af6 0x13a43f9891b02d5))) (q (q (w 0x133c264812f09c6 0x20640cc881084b7 0x11f424382d70242 0x1d0c46286570cb2) (w 0x20546cb87d904b6 0x323421580cb102e 0x8ec0e888ff0012 0x1a2c164880d01d2)) (q (w 0x2b044128411186e 0xaac15782b10c76 0x270441186210c7a 0x15542bd81ab0e7a) (w 0x83c02488c90afa 0x3a61c78b310766 0x10bc00282c91931 0x6b410484470c22)))))) (q (q (q (q (q (w 0x30dc46481e901d2 0x83c2aa80490af6 0x1a9e3af800884b7 0x1b943a446e3819a) (w 0x32b400d84c90df6 0x10ac40c80091776 0xf0440b825b0a5a 0x16441b98741077e)) (q (w 0x1b8c30b8add0c9a 0x83c0f781af0822 0x8bc1c78b310766 0x19a410682091016) (w 0x15ec0f480e9035a 0x96e02488c90aaa 0x1a9c00282911931 0x138c34346a78af6))) (q (q (w 0x1a4c47d87470992 0xe3c59883b3103e 0x18cc4118411045a 0x205c30b825b104a) (w 0x824353861f085a 0x3a40d6820d041e 0x23242aa857b03d2 0x14bc40c46e38092)) (q (w 0x1ee4202840f1026 0xebc0048cad014e 0x17d440f85a30dc6 0x187c12d88250c66) (w 0x82410686a70c2e 0xe3c07481ad045e 0x15542bd81e9041e 0x18ba074c0491192)))) (q (q (q (w 0x95c35684950f26 0x17bc486865d0cb2 0x1be40a589910f2e 0x48c3ec82db057a) (w 0x6bc11d8c99004a 0x83e40686930af6 0xf140298d871025 0x202c0e88009139a)) (q (w 0x9bc14282a9041e 0xebc14d863b0c2e 0x207c2d18bfd035a 0x129c2e685d51046) (w 0x7a42be85fb0cd2 0x16fc02488c90af6 0x155407485b90b82 0x73c6a98294841f))) (q (q (w 0x9843cd42578356 0xf1405387b91982 0x23242be86a7139a 0x16fc024857b035e) (w 0x155407485b90b82 0xb6436c425b9016 0xaf4021820305a2 0x1b9437e8243048e)) (q (w 0x1ee413085ef0f0a 0x203464c8cad014e 0x202c12d82e9051e 0x193430b826f04ae) (w 0x208c2d1836f075e 0x7a40d7857d0b4a 0x170402488c90af6 0x6ac412881f0d1a))))) (q (q (q (q (w 0x2ac42f38237043e 0x155407485b9041e 0xdcc31a89da8407 0x2ac402488c90b22) (w 0x363a12dc55501d2 0xa3c40786a700ba 0x109c224881704b6 0x149c56e861504ae)) (q (w 0x80c2c883730c6a 0x207c2f3868d0356 0x16e4024857b1192 0x3a42df83b31562) (w 0x80e10788250aaa 0x121c16d80ef11a1 0x14bc09188190fb2 0x326467080250036))) (q (q (w 0x95e40a880d0af6 0x24029805d02dd 0x2b8c3f9825703a2 0x203c2118427102e) (w 0xa2415382a90c2a 0x2b7431e868b050a 0x208c0d6852718ce 0x162c2c68c7b071a)) (q (w 0x7a410788250406 0x2ac402488c90af6 0x16e42e085bf0766 0x2b72101c55501d2) (w 0x31ec1c681ad0516 0x124464857b03d2 0x80c2aa80e90b72 0xdbc31a8c34841f)))) (q (q (q (w 0x2b042c8837284af 0x18540d685d504ae 0x15ec0f480cd0516 0x2ac42dc80491192) (w 0x83c101855501d2 0x6ac31d85e68407 0x2b741b9859114ba 0x2ac410782030c2e)) (q (w 0x15ec0f480e90b72 0x1262aa80491192 0x17ba074c05d0299 0x199c411420391d6) (w 0xd22107c47d090e 0x17d212bc3470356 0x1a5445e425b846a 0x216a1a3c9611146))) (q (q (w 0x1ec21a4ca25124a 0x2bda1c7c54d11be 0x123c41144a7825e 0x123c3f346a78fb2) (w 0x122445046d9890e 0x1f8a36cc6d90fde 0x1f62371c87d0936 0x33414c46fb8936)) (q (w 0x187a39ec2ab0c22 0x1b8c44347418822 0xaac16346d98db2 0x1d7e1d780a68dc7) (w 0x223cdccf3103d 0x122444f479d81fe 0x10043f547e38fda 0x234619d83628fdf))))))) (q (q (q (q (q (q (w 0xa6246fc0570499 0x23ae16582c7018a 0x246e20887471861 0x235a492c4031025) (w 0x237c12848d7832a 0x13c1f2807691bf 0x25860b581710d0e 0x206c4e0c0491041)) (q (w 0x30245ff860a944b 0x7a41284a5d882e 0x2b8e0e281ac951f 0xc9c1b24af78aae) (w 0x1ee40c2881896bf 0x234c1a98afc9777 0x2bf6274875914da 0xdca5e1c5d30d0d))) (q (q (w 0x37409346438c86 0x1916322837297ff 0x49a61bcb8b17fd 0x32362d083ab075e) (w 0x330e1b68371097d 0x2eaa236c46d15d9 0x14c6164aed88a2 0x30b65dd88109757)) (q (w 0xda25fdc18b17f5 0x1a445cc4ce1832a 0x270e34589c29733 0x346a501c68d1405) (w 0x1a2c6284cf38202 0x33d60d58cf498a3 0x292a68dc6931ac1 0x1a344ce4a4b8d1e)))) (q (q (q (w 0x30fe0be8c3e933b 0x28c2472c69311c9 0x127c5d34a318d16 0x2d0e34a8b42893f) (w 0x30aa5d3c69118a5 0x1a343504c2b8d1e 0x293e34b8a4e8d43 0x25604a8003012d)) (q (w 0x32ba04bc29313a1 0xdb45b749d18d22 0x2d0e0c18b4296df 0x33b25aec69116b9) (w 0x1a6c5784c538d22 0x32be18587a895e3 0xf32676c2310bc5 0x185a6b0c05d09b2))) (q (q (w 0x2aa26c3cadd0c9a 0x159a554c8c90aaa 0x28fc2fa4d898a9a 0x362e19b8362947f) (w 0x21e46c7c4030fa9 0x237c118821c9b23 0xdb42f24d95849a 0x36661bd85688bcb)) (q (w 0xb2a6cdcd950be9 0x17942d04d9d803e 0x367e0e78d568bcb 0x2946142829114a1) (w 0x368640c819b19f1 0x2c3a6d1cd9f0595 0x2d2c2d14da580b6 0x1e6c3dc4da78aee))))) (q (q (q (q (w 0x36a620287d28f37 0x2a26d0c4011b41 0x149c5214dab845e 0x36be29988169b5b) (w 0x16e42db805f0431 0x161e3b685868433 0x223b6c45501c5 0xaac1644db1839a)) (q (w 0x198c4114db38cc6 0x16e455885e69b6b 0x3416682857a9b6f 0x227c4458c0910f9) (w 0x36ee1dc85b09b73 0x1e26dec0c3028d 0x2340534dbf87ca 0x370e06182fe9b83))) (q (q (w 0x206253eca7d05fd 0xb226e2c7b9124a 0x176c3434dc781fa 0x361c0e485569b93) (w 0x17da6e5c28f16e2 0x191c5e94dcd8b36 0x8c417e46478bb6 0x1f4420288749b9f)) (q (w 0x6b26e9c8b51ba3 0x111c3254dd58502 0x37664da88209baf 0x3214180805d028d) (w 0x37762a68a989bb7 0x1b726efc57f0cb1 0x32c30f4de18426 0x379601981ac9bc7)))) (q (q (q (w 0x20446f3c17306d1 0x23cc0044de982fa 0xc041978dd49bd7 0x30c1814ded8606) (w 0xb226f8c2c91bdf 0x37ce1478b71004a 0x71c6facdd50591 0x9943914df7804a)) (q (w 0x226fdc3ff1bf3 0x100c40c4dfd9a96 0x38060a087f29bff 0x3022701c3fb0e45) (w 0x33cc3ce4e05891e 0x135e26b842e8f3b 0x1922703c51b028d 0x30166948cf7180a))) (q (q (w 0x38262ab83930af1 0x359a26cc4d91bb5 0x35ec3034e0b8c7e 0x383607c81229af7) (w 0xfda6cec0211b39 0x12e40824387870e 0x192a708c4a51c1f 0x278a709c28f0502)) (q (w 0x385617e830300aa 0xb226f8c28d1be1 0x27344774e178186 0x386e07e87d89c33) (w 0x17da70ec2610f71 0x3fc16445e58bca 0x38860e782c69c3f 0xb2416581c91ba9)))))) (q (q (q (q (q (w 0x38960e48d049c47 0x13f42798d471031 0x1a2c53789c29c4f 0x132c57986749c53) (w 0x1adc3a387a31c57 0x24644e14e2d91f6 0x1e8c4e54e2f8a82 0x272e6b886b70b72)) (q (w 0x1664613cc270ccd 0xc9c6f487f29ae3 0x38c60a18b0e9bd3 0x28ca719c37b1025) (w 0x38de40a8e35890e 0x38e62fa85c10f49 0x209427e868f060a 0x206419387f30652))) (q (q (w 0x19943108afe9c77 0x1a3c643847d1c7b 0x208c29a8e36990f 0x37a42008813190e) (w 0x206427e868f060a 0xc9c3f98329104a 0x2072643ce3b103e 0x38de4108de98092)) (q (w 0xafa71dc593184d 0xcb417f4e3f84ee 0x23ec39783ee9c83 0x39160e082ca9c87) (w 0x21aa723c2051909 0xb1a724c5310a6a 0x15f45ea4e4b8506 0x39365f1836297ab)))) (q (q (q (w 0x1664331867b0bf1 0x198a2fcce4d06c6 0x7e43824e4d8c66 0x393e2a6888c8e0b) (w 0xc010821d049d 0x394e09787f29ca3 0x1a2272ac26f1525 0x395e0dc8ca39946)) (q (w 0x22a641f81b91151 0x1ec24d7c3d5135d 0x1ac468d4e598d1a 0x188450b46b184be) (w 0x1d9c32c89070ace 0x241a50bc8c50d5e 0xa2459a4e5b84de 0x344e1068d12966b))) (q (q (w 0xb2a72ec25f06b9 0x9d41614e5f9bee 0xf942f34e618162 0x77c15181a49cc7) (w 0x35646e1800883bf 0xb1c1648025055e 0x105c6504e658556 0x18b437887929943)) (q (w 0x2dea13ec29f04fa 0x19d42a0829f8c42 0x1adc27e87570f46 0x2182378c87d11f6) (w 0x31223ddca010f76 0x1c14a4a018d22 0x399e16b8aee9893 0x1862734c19b06cd))))) (q (q (q (q (w 0x70c1284e6b851e 0x39be27a87209cdb 0xd62570c31715c1 0x16ba463c65d118e) (w 0x9943c94e7183de 0x39ce54f842e8f27 0x1c8a73ac53d1405 0x18b273bc4f909ea)) (q (w 0x16fa316c2a30f26 0x13e47374793878e 0x74c07c82ca9cdf 0x39ee2fd88ea9cf3) (w 0x1d8a73ec7610aa1 0x2ab23b1c6230c56 0x160c3914aad83a2 0x3a0614382fe9cff))) (q (q (w 0x172a0dfc013037d 0x172e2f784070446 0xb4616c82d10d59 0x385216cc1c10359) (w 0xc6c2c34e158422 0x3a0e09c80088b0f 0x19ca590c0b71641 0xdca742c5ef0ca2)) (q (w 0x6e42b34427884e 0xcc419681ac9d0f 0x236e10b88da9d13 0x3192745c215049d) (w 0x4fc1e3808500ce 0x30be1328c2e827f 0x93a4c3c085130d 0x32b46824c65811e)))) (q (q (q (w 0xb4616887229d1b 0xb22747c4fd0ff9 0x2441284e919b86 0x1e8c3298a329d27) (w 0x1ab473b86538d6e 0x39de628835b07fa 0x194e35b86531359 0x39de35b870d1ced)) (q (w 0x17d274ac58b0cc5 0x12e43324e978b9e 0x2fa60e28be89d33 0x1b342e44e9b8aaa) (w 0x3a761c685f48b93 0x16ea60ecc1d0d11 0x12e42a44e9f877e 0x3a8e63c85f69d43))) (q (q (w 0x3a962e783c10b75 0xdca753c4011105 0x2b742174ea9806a 0x100c43e4eab8c3e) (w 0x3abe0d782c29d5b 0x16a633b85a90999 0x3ac634784e91c59 0x38ae49e89531c55)) (q (w 0xda2759c3390359 0x35746404eb58316 0x3ae636c8a329d6f 0xd8a756cead0f89) (w 0xebc2fb4ebb854e 0x3afe52685489d7b 0xdca63cc02118f1 0x13ac6184ec19b9a)))))))) (q (q (q (q (q (q (q (w 0x3b165c586669d87 0x3b262ec8ec78b32 0x1522765c1970a91 0x18cc3424ecd831a) (w 0x3b4613b8a809d9f 0x21fe441887f0bed 0x1df2769c25f16b9 0x1df64a889db0b82)) (q (w 0x1bf413a8e611501 0xadc1214e618d12 0x1a4434486e51402 0xf8c1b94ed598a6) (w 0x1df24c7c5f5131e 0x9bc758477d8aaa 0x19d2758c68f1502 0x7e44f74ed789d2))) (q (q (w 0x3b662aa85bc93df 0x124438e878f0c5d 0x159c32c865d0aa6 0x164c331471d8d2a) (w 0x3b7606682949db7 0x1da43cb8c070e39 0x1be615e86f90296 0x341238ec44b131d)) (q (w 0x8242dd498f8aaa 0x17dc2ee8b82980f 0x2d45f34b838bea 0x2df205ac2f305de) (w 0x2a255dc69d1576 0x237c6a74be780de 0x353e0e78c97058e 0x2aea72ace5513dd)))) (q (q (q (w 0x1a7455dc6b70f46 0x355c1558ab89dbf 0x354646f8d509dc3 0x3652771c54d0c15) (w 0x3d40044ee5835e 0x3b3c1d58b229dcf 0x15a2774c6ed1c9a 0x97c3d44eeb835e)) (q (w 0x164425d86669ddb 0x3bc62cd83729ddf 0x24a24f5c3b913d5 0x7044754b6f96de) (w 0xfb61f685ae9de7 0x26f2665cccb10cd 0x1bbc13f49bd882e 0x1bbe274882484ff))) (q (q (w 0x13a444a4ef5902e 0x6c0914ef7917a 0x3bee3ac88249df3 0x15f44ff4efd902e) (w 0xd7c32e826b1dff 0x14cc4924f0185ae 0xb4c13181a4924b 0x3c0e1ad835d059e)) (q (w 0x18224e7c25d139d 0x1d6440b4f05882e 0x3542784c9251e0f 0x3c244124f0b839a) (w 0x2d561088b549e13 0x1ee40b989391e11 0x3c3e30c88209e1b 0xcbc6f6822f02dd))))) (q (q (q (q (w 0x3c4e24387589e23 0x3c560288057014d 0x121c1a48a730fe5 0x3c6611883009e2f) (w 0x3c762fa8f1b846a 0x208c78bcf171049 0x3c3478fc1730312 0x250c5204f0d9032)) (q (w 0x166441e4a4190b6 0x9444054f21835a 0x3c8e03d81af047e 0xfda66dc09119b5) (w 0x99c1af4f2586ea 0x2b847814f2785a6 0x102479387230e42 0x1d64386848508fe))) (q (q (w 0x249440b44098d6e 0x1ee41a481730812 0x20944068189124b 0x7a47888dd49e07) (w 0x198c08b81190596 0x3c440d64f278cca 0x1440b74f1194f6 0x105c51a4f298602)) (q (w 0x13a4796c8211e57 0x50400488171be6 0x3cbe4c68129027a 0x164c40d85591395) (w 0xc1419782f7035a 0x199c78880091e52 0x18847098c2501be 0x9bc14782811e4e)))) (q (q (q (w 0x7a433349cb931a 0xcac1978117035a 0x272c17f82c9058e 0x3c3478183491e5e) (w 0x18d44c149cb904a 0x16ea781c6650246 0xd405345d78bae 0x3c9e18e8aba9e23)) (q (w 0x2712798c4011159 0x100445549c586f6 0x389c1a48aba9157 0x5cc41287f3063a) (w 0x2aea4e5c9cb1e1a 0x276a786c31d09fa 0x30aa309c6110c26 0x198c333862108fa))) (q (q (w 0x21cc2c5886e9857 0x3c9e79387f29e67 0x199279ac34902e6 0x16743334f379716) (w 0x2b4a79dc3731e73 0xf045c54f3d846a 0x5cc69e8f269e7f 0xac7064f418692)) (q (w 0x199470984550012 0x34f455d4e0d931a 0x272e4e588109e87 0x1822129c09104a5) (w 0x1cec3c48463053e 0x105c7a2c8fb0f5e 0x272e4e588189e8f 0xd8a7a4cc8306c5)))))) (q (q (q (q (q (w 0xebc01d4f4b990e 0x3d3e2a98e869e9b 0x6b26accd590359 0x298e0048a631b96) (w 0xaca4e5cf4b1395 0x15e208cc6650232 0x249441242b38b26 0x62479a49259022)) (q (w 0x20944e584e3124a 0x1ee2492c80d1022 0x1c5c46281891e02 0x2a143ad87550fe6) (w 0x208c24382d70a82 0x2094408880d124a 0xd244e584e302e6 0x5840ad82fe924b))) (q (q (w 0x2a162288e1282c3 0xd24271817316f9 0x3c064e58925150a 0x6240b98f090f71) (w 0x24f44e1831d0fe6 0x208c24385410ea6 0x5cc14788211e02 0x2094492834909c6)) (q (w 0x3c7a492c9cb1022 0x24940b081a11e82 0x3d2c4e588251022 0x1adc386899e924b) (w 0x3c06346889c9397 0x12fa492c9251031 0x1994331844b0756 0x2bfe2748afe9e13)))) (q (q (q (w 0x21e278fc205049d 0x3d0645c8f358802 0x93a3f7c7ef0fc1 0x31043ed4f51810a) (w 0x28143ef4c41937e 0x3bc3ec49bf937e 0x2efe5df8608940b 0x348a7a9c20d18f5)) (q (w 0x384a691c7af08ba 0x162c74a8667089a 0x2e7476782969eab 0x3d5e199813902b6) (w 0x3c163c38f050fa1 0x304c06486ed052d 0x174c03b4f59924a 0x1c06b821b02de))) (q (q (w 0x3b3c34382970462 0x18cc7a388209eb7 0x16741074f479222 0x6b468889d69ebb) (w 0x3d6c3dc8b231eba 0x304c19981890602 0x3140914f5d88fa 0x1bb431f82971306)) (q (w 0x3d7e60980330cca 0x205c7a38d231041 0x6b448886210c66 0x348e13785330602) (w 0x348a7a3cf571eb9 0x3d7c0d683311eb2 0x24946098f470342 0x15b44d84d2388fa))))) (q (q (q (q (w 0x255c41086331c9a 0xdd43f9881709d6 0xc043839907ee 0x6846ed84bb0966) (w 0x3247ab8f59028e 0x14cc09482fb05f2 0x18cc5214087924a 0x26c65918f5a92af)) (q (w 0x29ae1188a6b0d0d 0x3d1e6098f5f0359 0x199c2ce8a6b0359 0xc046098f5b1646) (w 0x2e744d84a6b8666 0xc0453584bb1646 0x26c60b983330312 0x29ae40b8a610fe5))) (q (q (w 0x14cc0b980871362 0x21e40c8d23124a 0x6b42e98b8b1e75 0x1a14118863f0436) (w 0xbf44a48b9d0d0e 0x48a4d8c33302c2 0x2f5c2db4d238066 0x24443198f2c9e77)) (q (w 0x30c05e8d23035a 0xbf44a48129028e 0x3d5e40b8c1305fe 0xcc451b8eed103d) (w 0x1fcc2758f57060a 0x11f44058533102e 0x20627abc8191022 0x6847ab853314d6)))) (q (q (q (w 0x24940b980871362 0x26c620b8bbe810f 0x3c12535c8171042 0x29aa782ca6d081e) (w 0x207a7abc6650c42 0x1a142ec86211e0a 0x12ec5c58b230d0e 0xa3c40c88171eae)) (q (w 0xccc043853304de 0x22782c189124a 0x3c147accad51292 0x21c4c689250666) (w 0x3d766ed85ba9e0b 0x1fcc2758b8d1ead 0x9bc1478819102e 0x3c14043853302e6))) (q (q (w 0x2dde5bb89489e0b 0x304c33381e90012 0xb241638ad5022e 0x2494043898d1e0a) (w 0xdcc2ec8686810f 0x199c31f85971646 0x2b540044f058cca 0x205448f80869ebf)) (q (w 0x27842a040878a6a 0x1c5446287570cb6 0xb5c4e78f618e22 0x203441187b9090e) (w 0x5cc0c483331022 0x202c043896b124a 0x23dc77f865c939f 0x1d6c3aa8717118a))))))) (q (q (q (q (q (q (w 0x121c16b84eb0a82 0x204440688230fe6 0x14cc0b98817139e 0x1d56043896b1016) (w 0x273e27189df0c11 0x105c3d78a330f12 0x208c40b8821090e 0x16ea4efc1730666)) (q (w 0xdd46054f63878a 0x1fcc2438a609ecb 0x277c41188171ecf 0x5cc1378755051e) (w 0x2494043896b0a66 0x373e1988dce93bf 0x30227b1c2171ec5 0x348447d873b1202))) (q (q (w 0x16cc7558823090e 0x4e4118821b0b9a 0xbfc17e89490d0e 0x5860c481610666) (w 0x34861968e650d05 0x1a1c31084e30f31 0x3d9c4114f698d06 0x1d546d7816102e6)) (q (w 0x25ac299853513be 0x21e40c8925010e 0x20520b0c31d0ca5 0xbfa043c535010e) (w 0xccc0a08b9d1eb6 0x194e0d08c5f0a22 0x24dc1ae83051d9d 0x12ec2f787850e2e)))) (q (q (q (w 0x170433186ed0afa 0x134c18047558c66 0x1e1619882311792 0x2e7a3aac25f0ea9) (w 0x32124efc1ab0462 0x190414b80070436 0x13825cfc9df1a52 0x178c14b83df019a)) (q (w 0xcc419682f90cfe 0xdec1c74b9f973e 0x14345c58f469eb7 0x3d9e6928ab50662) (w 0xc0449b822f1e21 0xbf27b5c3310d0e 0x134c17f4a7d94fa 0x16642f94f6d8d0e))) (q (q (w 0x3dc60d688731edf 0x32ea5b3c33116cd 0x3dce19881ad1ede 0x1e1451b8755103d) (w 0x277a7bac1730c66 0x174c5cf4f778662 0x3ddc7a38a371716 0x33aa5cfc1891eea)) (q (w 0x2647b58f75946e 0xa5c00280070286 0x6245cf8d651ece 0x3dd25cfc8131016) (w 0x15f41074f679b9e 0x3db41988f74841f 0x20444098b9f1ece 0x21c29b86531032))))) (q (q (q (q (w 0x3c62329c92508b2 0x174c5c54b9f8662 0x164c52185571e33 0x6b43328e4d0966) (w 0x1f3a7b5c6330512 0x18fc5c14f778bea 0x14da7bcc33117a6 0x37227bdc459010e)) (q (w 0x3b247b74f7d8662 0x304c25d89369eff 0x3de40d68f81973a 0x1a644308f839efe) (w 0x3e0c44e4f858d3a 0x3dec7c2885b0d36 0x399a329c9250ca6 0xb5c3de4f8784ba))) (q (q (w 0x16d410d47bd8fa6 0x1c945cf84e100be 0x50434282ff0d0e 0x1f4e62f85110666) (w 0x28ca7c4c401116d 0x3e364698f8b93c2 0x6b414b86391d81 0x50c17d868514aa)) (q (w 0x1c942704f8f89a6 0x3c4449b47258d0a 0x17c02880570e4a 0x29f47c783010436) (w 0x1c4446289988e4b 0x3c4624382d706b6 0x163c2ab84270c29 0x3c4440644278b36)))) (q (q (q (w 0x17644118725060a 0x204c67585db0b9a 0x3da41828f108b37 0x208c406848705ae) (w 0x20440b9859b19ca 0x3dec3e981a11032 0x2494043865312d6 0x17c2da8b368b37)) (q (w 0x3b3c34389ed09c2 0x144419981410d0a 0x15f4101465398be 0x1382101c5c10cce) (w 0x6b40e38009028a 0x10c42ef83df0502 0x2e2c16482cb126e 0x80c08b84bb0966))) (q (q (w 0x11640b9825f0eaa 0x375453e4203931a 0xf7e7bf8f790b9a 0x80e405820310e6) (w 0x80e10183df19d5 0x198c08b89410595 0xcc4196867b0cca 0x82c64842038406)) (q (w 0x16740918dd501f2 0x2e2c1b98667006a 0x1434228830101ca 0x1a1c3418f6d09a6) (w 0x359422c898d0ca6 0x10c61e385ba87bf 0x14366b28eed1ee1 0x100440f8f6f0359)))))) (q (q (q (q (q (w 0xf7c18283310a1a 0x202c0b982031aca 0x14362ed8cba8407 0x32ea392c0f91cbd) (w 0xa043aac1ad1efe 0x143439280091292 0xcb43aa450d931a 0xf7a286c50d0662)) (q (w 0x21542868d651ee6 0x194c0d088190406 0x116429b859b131a 0x462101c087124a) (w 0x3a240d68dd50c82 0x1a6c44e8f7f1ef2 0x14dc1018f8510b6 0x166c4928459010e))) (q (q (w 0x80e10b80088233 0x2e7c67b43df980a 0x143617f81ad051e 0x240158d9d014d) (w 0x1d56343898d046e 0x25061658df70011 0x1d544a080f90011 0x1d564c684d3028a)) (q (w 0xf7c2e68f150435 0x14345cf803314f6 0xbfc147828119ee 0x86e4c687550602) (w 0xf7e0a282f91ebd 0xc0c08a8f150011 0x26341478df30592 0x206c7ad881c8a1b)))) (q (q (q (w 0x2a6c2df47559042 0x29ec0e485590eaa 0x263416581af035a 0x250617b832d0662) (w 0x208c40d848714e1 0x2a6e22c855b1c4a 0x10c459bc5cd19d5 0x3e40d68a9b0012)) (q (w 0xbdc409894101ce 0x2634492832d0662 0x85c0e487549283 0x6bc4098009035a) (w 0x25041638ad50606 0xcc419683df0a1a 0x21c4c689250436 0x4643e981a112d6))) (q (q (w 0x20642cd8f7b124a 0x86e5c1859e8233 0x111c325860d0af6 0xec00d801d08f6) (w 0x69c0d58123075e 0x14dc25686650e9a 0x4e40ac8537162a 0x5660d08141027a)) (q (w 0x3c0c31a80350435 0x6ac17e8c85052e 0x86e3328189034e 0x26423d875f072d) (w 0x8bc0a3800515b2 0x12b40c4821b00b6 0x97c350421b8e9a 0x21543fd8873063a))))) (q (q (q (q (w 0x162c67243df90f2 0x86e3a6821b0a1b 0xd409180bd01c9 0x170c1ef459b86de) (w 0x33ac43c887110e6 0x202c10d82350bea 0x29a10dc189095a 0x4540a3806900aa)) (q (w 0x1a60c4821b01ee 0x21543fd831d15fd 0x16fa08ace4910f2 0x32146ed82970c1e) (w 0x15b423d421b85fa 0x6ac2cd85f50b3e 0x32c07b8189034e 0x8d402e85b9028e))) (q (q (w 0x624106821b132e 0x1a440c421b8356 0x12b43a686650436 0x1a604381590a6e) (w 0x46403485311029 0x103c4988f3280d3 0x13a43e3415984ba 0x162c44e421b8faa)) (q (w 0x9744988899198e 0x3ddc42d88370f92 0x33041a485370e9a 0x100443f43df9016) (w 0x20cc3e2825d1262 0x14c443e885710d2 0x3304180823107be 0x202c08c8087065e)))) (q (q (q (w 0xf7e0d080690692 0x33aa2b6c4551305 0x188408a859b8bea 0x20640c484ad0cca) (w 0x220a306c3490a6e 0x21f443484010bea 0xf7c78d860d0a62 0x1a608c808700d2)) (q (w 0x22e21efc5311a65 0x51a306c803063a 0x3c9c412464b80aa 0x21540ac87c28eab) (w 0x202c6b58cc11062 0xd2404385370e9a 0x2064043811907be 0x1994310811482b3))) (q (q (w 0x32c53b4115895a 0xf7e0a3800501ee 0x35641ef83bd0359 0x33ac2cc85970b16) (w 0x454256874d0cca 0x1bc208ac3490a6e 0x215c3fe8889063a 0x20641a481150a62)) (q (w 0x5cc03481590312 0x1ee2034c119010e 0x1f0440688231f0e 0xd240b988191026) (w 0x208c0b087f2822b 0x26544088159904a 0x5861a488150a62 0x5844518a411001)))))))))) (q (q (q (q (q (w 0xd2403481150312 0x202c08c808702e6 0x4560438d6c80d3 0x20620b0c0390245) (w 0x3e0c7534115822a 0x1bc6434853707bf 0x6b407b80bd1a45 0x3d1c4a482ff028e)) (q (w 0x1d7e2568c130a62 0x1d7e3af8d1119d5 0x6b43a6859919d5 0x304c409875f0662) (w 0x20640c486f1095a 0x13ec27b87228de3 0x1c8c18a86ac89ef 0x124424b83f906b6))) (q (q (w 0x3e3412a82590e2e 0x1fcc16b8e670d12 0x2044405880d1046 0xb5c580431592d6) (w 0x204427dc80d1046 0xc564b58315060a 0x62437888131032 0x21c0b98069022a)) (q (w 0x3be40eb40698232 0x7a4256849f01be 0x1bc63a680fd0596 0x1bc47098f050f9d) (w 0xb2c0f48dd5065e 0x3f43a681a10cca 0x21a44368dc7095a 0x1d7e0348119010e)))) (q (q (q (w 0x68433286f11c25 0x4647568dc7095a 0x167a3e0c75f00d2 0x11ec48785711e0a) (w 0x7a437883330866 0x1d340d0828f0596 0x14c46e384ad01fa 0x4643af87c11d5a)) (q (w 0x215a3afc069131a 0x22223e0c87d0d3a 0x1ff442b81731e1a 0x1f0429b83df0312) (w 0x464043887d10d2 0x10cc23d43df8ebe 0xac0eb849f0ae2 0xb2c0f4856d0246))) (q (q (w 0x3f43a6828f0cca 0xf7c2988dc7095a 0x1a44c6875f0312 0x46608c881487bf) (w 0x25ac4ca81591031 0x262416541598a62 0x1d7e14782c8893f 0xcc432347c181fa)) (q (w 0x207c24f8df50356 0x204c40c87c10802 0xf7c043817302b2 0x624034811901fa) (w 0x2082034c811022a 0x3d0c41240878c66 0x344451b411592ee 0x97c0acc81f0233))))) (q (q (w 0x20623e0c7a907bf 0x121c78347c38d3a 0x1f262998823104a 0x203a3eac6ad09ed) (w 0x9bc54047fd80d2 0x2aea43fca931067 0x14cc4128ef5061a 0x1a1c65c8b22921f)) (q (w 0x207c51b83410bb6 0x25060d087b9081e 0x29060c48caf0fe5 0x5cc48783df1282) (w 0x1283 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(6,103375480398456633684475911),(10,846849518089030855946956030024),(36,16309379303),(52,8265006138966349717657),(67,139104933027954),(69,113809252556943),(74,113261375783055),(75,1099011912359174291),(90,6368958884011645846577117779017768),(104,703177750965524787600633831443),(116,981896331680506002),(138,623997041188063334295644102688),(140,16980582641),(149,13651113095330943262770),(159,8670956099179688108171),(164,119859250954395),(165,3383607),(172,16980582512),(176,7969898756286629200020),(189,85768416796689),(210,222104838832168),(217,31131758528153741401669642),(221,76473561110659443088392348),(223,10847144907794660253719),(239,1819518574713471015),(249,32340684347767820887670790),(255,17531121683048928624328710),(256,32038452888361113923944458),(257,1058448728246075526),(263,57730870747223),(268,8707921672960638042284),(269,9298140877039728304144),(275,47189460052423139313180927008348282906),(297,932341341542989959),(299,1135012671898730652),(301,16174784685),(306,1842034374364004401),(308,1139544860908855464),(317,14352084835742194417670),(318,36272091640008663909163026),(319,34456525915544701164929030),(335,16711065689),(336,1360181098931675150),(345,1121523314097201318),(360,36573105438660073663946796),(364,824257699600760999),(394,42041865958934842849438457488734806048),(419,138555109933185),(420,138553499058305),(437,220457719136328),(449,76473708765686172778922184),(451,932356187030143111),(454,8892398125847945208020),(455,4722884455657577693222),(460,8486434630093356777606),(478,134702725243034),(492,927841588461051958),(495,1139547599284871215),(502,13355929156954645413903),(504,60150922525369571753476231),(516,2596457943597043984259050971070481),(522,34759974995184208725999622),(526,977398780709626007),(528,846853145309220565352855535686),(531,604188190307191776821747744937),(536,1062978719373934731),(543,1080987068085690422),(566,119861331779735),(591,132503433453718),(595,4722780864068108902429),(619,8154424767462272884882),(620,66800641758581733673107611),(635,1837521980522823709),(637,9150404786065225777184),(639,29017651170518961222123548),(641,123709890977992),(642,113643749955257344492765209),(646,1121524415823724641),(647,121510733349021),(658,1135030266232520860),(659,133605831188693),(660,1135028616763613340),(694,134702188167317),(707,2535598337803953519229346177777704),(708,891425031574052344718489616454),(717,15838486607),(724,63145347830456800377835441619514777626),(734,9335174031210683580598),(739,37783101318056363772248104),(740,33853944816841031007174696),(741,61151870920151990288516444850930188331),(747,1058458625931321514),(754,623996742093045890855977975976),(758,38690090848689112069111840),(764,139104932995265),(774,9298239962829606625341),(777,9187573052623585460403),(782,1099002567986659442),(790,297140974715081595626671513649),(801,1121531011081502901),(802,1139545409590984885),(803,76473708765689468830515373),(805,981870491076804751),(809,626472923591311217632371515538),(836,3539072),(847,213856219643910),(848,75263601827462591728287792),(849,216055242899462),(850,213308745809960),(851,136349643120727),(852,222652312666118),(853,224851335921670),(854,224853617901608),(855,3449143),(856,2596448044913060241031468706816032),(857,2810167),(858,3547451),(859,3383424),(862,3186971),(865,3514653),(866,3547421),(867,3318049),(868,3350817),(869,33851841631294956146851856),(870,218256548134952),(871,3187043),(872,213310893555784),(873,3187015),(874,846779546028261515),(876,1117015867252736089),(877,8560329705972183711912),(878,103366643802282),(879,1445681871819456550),(881,134702456807590),(882,3547439),(883,139104932790485),(885,34456378341592113233592338),(886,139104933011672),(887,138544975421531),(888,75263565330329698854740121),(889,3449175),(890,2332704912893443004169322554933273),(891,11843386224801097678908),(892,11693395909565141483131345892392579816201482813478),(893,83571004678233),(894,3547447),(895,3383611),(896,3416379),(898,32644945066126123295170586),(900,14020592919508079575100),(901,136355079839911),(903,120407060603014),(907,3547457),(908,218258695880776),(909,195168951697480),(910,16175046873),(911,3318087),(912,222656742391880),(913,224306009833544),(914,842273747176202375),(916,11806479192865622130736),(917,9187564044322335940742),(918,3481935),(919,3514703),(920,186372858675272),(922,9187577560622870315189),(924,963870386218524806),(925,3514711),(926,134704335896755),(927,3383643),(928,133605830836307),(931,3514715),(934,136904768675993),(935,1090000867430719627),(938,623997041188063334297456091168),(939,3514721),(940,563003285842886688),(942,1824024375511933004),(943,133603213631638),(945,37783396502000237560561704),(946,3383655),(947,3449191),(948,3481959),(950,1103480874954039442),(951,3383659),(952,3416427),(953,3481963),(955,33853944816845430664527916),(956,65894353330339971014918343),(958,63143380721484705236679081946948542524),(959,3088753),(960,6490997537324055928353631408422944),(961,139104060407989),(962,9335151509912937783469),(963,3416435),(964,3449203),(969,1058470171944239243),(970,76171477306278366437540040),(972,316949224343182217754622492704),(973,16107815056),(974,7932924208295196156042),(975,11585118278274758623261),(976,1035923583082487945),(978,576529479028670524),(979,139101174210713),(980,576496490458251296),(981,1974377),(982,623993417178057513059625566343),(983,3440768),(984,3473536),(985,38689869442725882091987023),(986,1035941177416278159),(989,8855301942176215605295),(990,9150404794861318774800),(991,6862837375892594237487),(992,76473745145670493115113504),(993,15033442369),(996,9298276019663165644832),(999,131955220938849),(1001,9335169514413695025309),(1002,29319882544340230889340957),(1003,9150287705671201398812),(1009,8929233021562488823895),(1015,1080977170467921944),(1022,8265006131818651656250),(1023,1135026963334570077),(1027,9150566928848098377817),(1028,1134992874514653275),(1043,1117015866715603057),(1045,1080959577744744497),(1046,9150422825756194070571),(1049,806214706070511642),(1087,569507732847745908499433349146),(1107,8929260079443331440723),(1108,9150620988537844391975),(1109,76171514163677235107340367),(1119,9150621011627119288416),(1120,562985690770702365),(1121,9150666047626010296409),(1122,3449209),(1123,316949223900419812743660896304),(1124,1094503917638443206),(1125,119311441690777),(1126,7084252354570109820987),(1127,13872496542763753201752),(1128,16980123821),(1129,576527280542253112),(1130,2891904),(1131,869283249037123681),(1132,16107307105),(1133,1058466321573306507),(1134,3099395317540793450536),(1135,11745411211),(1136,1094475326778589318),(1137,3088512),(1138,544999334170386520),(1139,15200693644017212915768),(1140,9150666051479267770566),(1141,1089973376687440038),(1142,8707854111270720045196),(1143,1058448728514674830),(1144,100617059221639),(1145,100617059246215),(1146,1094478076094898346),(1147,96718788444595699400957984),(1148,8855419025868775497821),(1149,3506304),(1150,8855139778499468304443),(1151,129204092354606),(1152,12282380311),(1153,11142671185715952746510),(1154,1094477525801844870),(1155,11437526296992653131814),(1156,2842752),(1157,4722848418613416312911),(1158,13577348635934796931113),(1159,623997043069631229814018367520),(1160,139104596893867),(1161,139104396075240),(1162,1139547611231568050),(1163,851266649557827642),(1164,3121505),(1165,15828256725347812728861),(1166,2892097),(1167,15033958529),(1168,102814874558598),(1169,316941969902793790644325449754),(1170,9298167922281287983191),(1171,3121499),(1172,139103322218696),(1173,1139516820677787808),(1174,127005875364010),(1175,316932297315451575566598406158),(1176,4722830383871055749134),(1177,96218878427275),(1178,1040432131183337622),(1179,139103053766856),(1180,136345952133207),(1181,136354474958935),(1182,3416445),(1183,136905573982361),(1184,338958460036070892849853299071833652813871),(1185,9150593972441799458873),(1186,12953542829),(1187,1121529912374952103),(1188,103366643826827),(1189,29319845722916825407553568),(1190,129205167055014),(1191,1062978718233223343),(1192,1094504467595583658),(1193,3416411),(1194,2842967),(1195,76473745663672971553325268),(1196,136352327803005),(1197,16644055105),(1198,1139547611231748312),(1199,128108138078310),(1200,626464157735231702525732356240),(1201,16644833409),(1202,136355549806721),(1203,16980517069),(1204,119854485659731),(1205,136354475802753),(1206,1085494517078286505),(1207,15101075609),(1208,103916131229862),(1209,1044962120432017583),(1210,1040432130981970062),(1211,1134992872366907451),(1212,133047014580307),(1213,13208413754460270542886),(1214,128650578813027),(1215,133056611278947),(1216,8634085096041432768608),(1217,116560246309013),(1218,66196252509633430609363084),(1219,102816082436235),(1220,16174620839),(1221,100617059377294),(1222,102816619372691),(1223,73450914551752541345202310),(1224,3481969),(1225,16175046861),(1226,1135030266030686301),(1227,129206173802669),(1228,13873036981316644175928),(1229,15201202554623731892280),(1230,309519165923766777377276010522),(1231,96718788228417968880746513),(1232,770203506942501000),(1233,1974381),(1234,1933424),(1235,103366642786347),(1236,4722911480553876947000),(1237,136904701575369),(1238,15200693613227128848416),(1239,3431472739662302363654),(1240,4722888963654446407730),(1241,13872496542762679066649),(1242,138555109056627),(1243,54407565543407564495143048),(1244,977373487780929670),(1245,15200693613227128782880),(1246,111830250545370408986271794),(1247,1116998270905163831),(1248,15772475506),(1249,14020088512500852293692),(1250,108202661326189092844003375),(1251,124258908258418),(1252,129207784136843),(1253,4722659247634904252433),(1254,129207784038539),(1255,111834973213594453799485490),(1256,96718677547955175890878481),(1257,930969599633454664084024131609),(1258,1139544862318485724),(1259,16106922001),(1260,105561236906039),(1261,9187577560622870315190),(1262,1117027414004408500),(1263,73148756690155549895319725),(1264,139100838338653),(1265,103915594293390),(1266,9335169527061367455956),(1267,1139544860908855477),(1268,11585073225236054728730),(1269,109411771653779054783848495),(1270,1103514963975757970),(1271,4722848401019082522671),(1272,132506990731465),(1273,11437445227251558137903),(1274,1080949682140356636),(1275,13873054995715153657912),(1276,1612416766616289350),(1277,9298248997517256466510),(1278,1139544860908855483),(1279,1900656),(1280,562985691509096496),(1281,14020088508102268911676),(1282,83568722632727),(1283,121510599164104),(1284,1080969473349509184),(1285,136904298930380),(1286,930969599781064652067789275161),(1287,136904768684149),(1288,1914089222441615402),(1289,17833685210871661313736710),(1290,136355885326525),(1291,69955552220664109067963232467118645286),(1292,1080983767000760399),(1293,1094477526070509718),(1294,1094477526070542490),(1295,869297544030929050),(1296,139104060383445),(1297,954875282531164297),(1298,15771517030),(1299,977398780709625990),(1300,118209782145162),(1301,1094498968359362743),(1302,100617461874835),(1303,1080983222009995329),(1304,563016481593032760),(1305,576514084792107040),(1306,576511335945879578),(1307,139104932995244),(1308,563003285842837578),(1309,27506161805062804009533446),(1310,1099011915513651410),(1311,132503836197032),(1312,398662939412624985949611622432),(1313,9003105606939157643476),(1314,1135037413930541228),(1315,13356005721448725102666),(1316,16712081639),(1317,309517654397557380915957006361),(1318,123709622419609),(1319,13873036977466138697753),(1320,73448995856160252103032966),(1321,1085495068109471917),(1322,134702725243050),(1323,7379454322192350847116),(1324,12765709902292852490266),(1325,1099011914909311159),(1326,34760233285634986286137366),(1327,1085497818096238760),(1328,4722803382067185057821),(1329,41875712506501938737815932311000203398),(1330,8966176068551625236614),(1331,1085494518957400233),(1332,1837521979918901324),(1333,8929205986770719268914),(1334,3408000),(1335,3121280),(1336,4722830402015615115286),(1337,4722929486155286315037),(1338,8670987639222433071242),(1339,569517707998579937309006938246),(1340,576529479565672540),(1341,100616656593031),(1342,8633923006042299809964),(1343,106115422724249),(1344,576493741612089370),(1345,576493191252230170),(1346,9298262516566905512115),(1347,576491542320398358),(1348,436899747295928345),(1349,981878737481195666),(1350,123708011675801),(1351,128104850071694),(1352,623996742240588306150480822446),(1353,1035928531555958952),(1354,62476312257366017395436919340032163912),(1355,576527279736946744),(1356,13208413754460270772294),(1358,1013430876934512793),(1359,14161469587),(1360,129207784259659),(1361,136904701575337),(1362,1121523315976364201),(1363,1121529913046130869),(1364,73450914556265487358607560),(1365,8560329705974331457736),(1366,1040455772629491847),(1367,76473708761182573084483798),(1368,129207784546474),(1369,1121530463808970968),(1370,1139547611231781084),(1371,972895731106103367),(1372,76171514204273412018700455),(1373,616532829802469963206494748704),(1374,1121529911972389045),(1375,134156726853715),(1376,9298276039463033012434),(1377,13208954254035520340038),(1378,8707921672962785788108),(1379,1139544312227045589),(1380,972895731105456151),(1381,1558330689396105298),(1382,1139544861982859464),(1383,1085497268071989420),(1384,13873000952519625441368),(1385,136905372827879),(1386,12282380423),(1387,8633918497494601515146),(1389,2629760),(1390,133605831123122),(1391,9335151511563212128460),(1392,1842040971433844776),(1393,1040430481714544807),(1394,9187573055923462873301),(1395,26297235985448724523532298),(1396,106114483224733),(1397,299615645535660739432410349608),(1398,134706416558269),(1399,576496490189815840),(1400,299615645461891771489036132384),(1401,133602609111123),(1402,134156726722611),(1403,8634098642579275219111),(1404,9187577554025263325362),(1405,1139540462862344379),(1406,316950433453554844262793412673),(1407,4722929496601251242044),(1408,576496490458316832),(1409,7708172398800220013494626989596701),(1410,16175161517),(1411,129207783759947),(1412,1139544860908806301),(1413,9298240006267967611082),(1414,76171292834334579537576138),(1415,96218677207186),(1416,225331384385924658206408327174),(1417,1666466560019808338),(1419,106115422855328),(1420,16711876725),(1421,1139543212648267957),(1422,3039579),(1423,8707921672962987213006),(1424,34457559077345613054541851),(1425,139103053611165),(1426,9335169527061367455961),(1427,16175128745),(1428,1085494518957662409),(1429,139101174235293),(1430,1121523315976626377),(1431,76171477315286115515269330),(1432,1094504467595583690),(1433,1139544311555875029),(1434,1139544311555645621),(1435,1139541013624004687),(1436,106115489833105),(1437,1085496717980950733),(1438,106115557032093),(1439,12953297041),(1440,316950433269001832383797231648),(1441,4464548965583463874585),(1442,1044928033423827089),(1443,8670960626972128403595),(1444,65289816484907333759189128),(1445,127008761258150),(1446,73450951463264434129682638),(1447,9335147005764091478195),(1448,8929066404872709161106),(1449,1139543212648243404),(1450,846779546028187787),(1451,1058449279075721355),(1452,118207768879242),(1453,96718677800186443045756969),(1454,562985691509030944),(1455,106115422748829),(1456,12618036865563303231567),(1457,63144820487807105951007829197584867388),(1458,76171182131347189529133243),(1459,1139539910891774106),(1460,16175128777),(1461,9335169527061703000269),(1462,1103452285570842680),(1463,626470808782878217314353496270),(1464,133603213631654),(1465,133603213631527),(1466,65289816489413132611166344),(1467,9334894773395344654475),(1468,1139544862318362829),(1469,16712106073),(1470,9187577497391689596960),(1471,9187564045425740357849),(1472,1085496717980852429),(1473,136905372631213),(1474,136903762043084),(1475,1121523315976511686),(1476,8560329705974532849870),(1477,136903761952921),(1478,977351494393888800),(1479,136905372786904),(1480,136905372664009),(1481,1139539913106604205),(1482,1139541013624946888),(1483,96718788498638895130804256),(1484,11806479192865622065184),(1485,1139539913106481325),(1486,1139547609687875765),(1488,8929070911221921120426),(1489,576524531696156754),(1490,842273746773524627),(1491,114859759342597481028821024),(1492,842273747780214938),(1493,111611974123661),(1494,1121523315305250988),(1495,1139539913106366621),(1496,136905372663977),(1497,7969754636150751019153),(1498,623997044361407791259610415304),(1499,129758144053347),(1500,1121524413810245804),(1501,123154966519841),(1502,1044962122311344343),(1503,576524531696025650),(1504,136905506881717),(1505,1139539913106628796),(1506,1094498968963268755),(1507,9335174031210750632136),(1508,139104597278893),(1509,1094478076094898330),(1510,1121529911972421813),(1511,1396214294534086694),(1512,6383294111765278867592),(1513,1139544862318100653),(1514,16711065705),(1515,1058462474557808840),(1516,309504657116650792613499191302),(1517,136903694917813),(1518,932325396946477190),(1519,1139547611365736648),(1520,4722803382616873762841),(1521,139101174472872),(1522,8265136760399987286172),(1523,779210707002597518),(1524,1121523315976298665),(1525,121510599155912),(1526,1121529913046376658),(1527,1121529913046393045),(1528,1117015867454570701),(1529,132506990731433),(1530,1094477525197996179),(1531,1099011913835520147),(1532,16980517099),(1533,106115020071065),(1534,9150666051479267909830),(1535,7969808679346547925128),(1536,1121523315976560841),(1537,15089981623587278520360),(1538,626472622208523650349258932396),(1539,1062978718233125037),(1540,12618090910408166268950),(1541,12618090910408166268998),(1542,8965964399367460831366),(1543,12281339943),(1544,626471110866718633786099810516),(1545,139104932790453),(1546,1139547609687883957),(1547,1139544861915709645),(1548,1139544311153000629),(1549,1139544312226742453),(1550,576493741612023834),(1551,1085495068377907400),(1552,9335174030110500815065),(1553,76171514204262965718818976),(1554,1135041812513890484),(1555,1135044011537268916),(1556,136904768463029),(1557,75264192123264151119437841),(1558,123158188392481),(1559,34155733450805529318686769),(1560,12765561280206010277917),(1561,114857140314786375599358012),(1562,74962367014719950362837190),(1563,75263159357832243644145800),(1564,8375664078813198925959),(1565,1062978718233125003),(1566,1080977172481187894),(1567,4612122915974116933661),(1568,1116992773347090489),(1569,1058448728716075162),(1570,4612231007314720849945),(1571,1094503917571096746),(1572,837769598330101899),(1573,114852675792881974466011165),(1574,11745214507),(1575,9150404769024406110233),(1576,11806479223652350337056),(1577,562985691509047338),(1578,1747432393037717551),(1579,123709890822301),(1580,96718788228419618550841369),(1581,1819489987075645487),(1582,102816485294234),(1584,133605831155925),(1585,96218408689799),(1586,113811198918795),(1587,1094503917571219669),(1588,981904030141407378),(1589,1139544860908757171),(1590,1044962122311000233),(1591,8670987648019868237962),(1592,1094478076094660755),(1593,76472675500278829288685715),(1594,8117414157133615882380),(1595,1049426684309282956),(1596,1049465169229701263),(1597,1085496717980573866),(1598,1121529913046163637),(1599,896342341883292443312474710090),(1600,127005338452137),(1601,106115557187752),(1603,123158255870139),(1604,544755278406032920444406988938),(1605,96218677100583),(1606,74961998034765641493454996),(1607,16107962512),(1608,98416425255046),(1609,8966135548799832473746),(1610,1080987069696835680),(1611,127005875363990),(1612,8523413684433464967302),(1613,96718788228419618215272465),(1614,69823804979450584575099014),(1615,1040450824827379878),(1616,111829918476942290041921591),(1617,576487143736950822),(1618,11437499272096421175334),(1619,1139540460714762419),(1620,316932297315487608762469318694),(1621,76171182131347188388020378),(1622,127008760782983),(1623,4722659249284238802973),(1624,130872971751863002314694698),(1625,13873036981316644405336),(1626,1139531665762648237),(1627,108208048433055081740124230),(1628,136905372827849),(1629,1080969470195392576),(1630,1008911877231206464),(1631,131956429406352),(1632,113259361722383),(1633,1008925627905581208),(1634,105560699969583),(1636,576486593645559822),(1637,76170370280882236046180384),(1638,13825351777),(1639,8264843975289668640829),(1640,923325895078453384),(1641,1080987069697146934),(1642,13577884572536791695408),(1643,16107962447),(1644,16107962574),(1645,127007485976711),(1646,127008761045127),(1647,1040455770481770634),(1648,12953264273),(1649,1135039056150757441),(1650,16107815009),(1651,85768417058849),(1652,105563586043937),(1653,16106922063),(1654,1080994218401956011),(1655,103366643802285),(1656,846779546363879592),(1657,968374537145409671),(1658,9335169527061300076717),(1659,9335169527061367193780),(1660,9664602191),(1661,842272098110234792),(1662,824256600088977543),(1663,16174653611),(1664,102816283992218),(1665,109420848037343917704527946),(1666,8523413693231168536710),(1667,1094503917571063974),(1668,927847086019059776),(1669,127008760971335),(1670,76473487157030168680571050),(1671,995415378779332754),(1672,16980517037),(1673,1139539913509134509),(1674,1139539913509036205),(1675,1080983763846643791),(1676,8264979100320718872634),(1677,111225640025577860217970735),(1678,1053921484756230223),(1679,981897978128900186),(1680,1139540460647669941),(1682,1139547611231781052),(1683,106115422920864),(1684,9335151511563211866284),(1685,761196308224680078),(1686,7637740269370015424657),(1687,71032730812578761746538634),(1688,1058470170803527855),(1690,128651249983597),(1691,139101174456480),(1692,995413179554291858),(1693,123709286932626),(1694,85770296369245),(1695,96218610016391),(1696,842272098110029969),(1697,788210208870621318),(1698,96217066512527),(1699,1843290),(1700,123703447494685),(1701,11745288327),(1702,130304208887976),(1703,15503646895),(1704,12282355878),(1705,130304678682797),(1706,1085496717980590253),(1707,1121530463741853863),(1708,1103484724587069579),(1709,130303873360038),(1710,8633913992245572624550),(1711,111225898316026438285582384),(1712,1053963822531436699),(1713,16980123835),(1714,1139547610761617589),(1715,136905574031573),(1716,73753441096000287909757084),(1717,9664471119),(1718,13825605729),(1719,16712081577),(1720,9298280542513910939817),(1721,132505715507404),(1722,1139544862318485692),(1723,1139547609419317416),(1724,119853948723275),(1725,111834567592453638510764082),(1726,12765628834750780792858),(1727,1139544860908757149),(1728,9187460452737296728210),(1729,13355929156955920621615),(1730,1094503917571219657),(1731,9298276039463032750258),(1732,13208386729564038815782),(1733,16980123829),(1734,132506654769324),(1735,1134986279256858703),(1736,1135020365459718241),(1737,127005338443918),(1738,1067481767030939814),(1739,38690090862199362336251929),(1740,13208337187767973437478),(1741,1085496165540421798),(1742,12282093703),(1743,9187577558970112794791),(1744,106113677533263),(1745,9187577558970112794774),(1746,96217670500491),(1747,9150666051479267508390),(1748,1116971880479072335),(1749,779216754517876878),(1750,9003105606939359002838),(1751,1695834),(1752,824254950284607626),(1753,1121523862846480534),(1754,16376463480),(1755,9298240006267967209642),(1756,846824135148410040490903928854),(1757,13355924648408021327914),(1758,981870491076845706),(1759,1067447680156934282),(1760,932341339865055368),(1761,846779546229465235),(1762,15034073232),(1763,118209782366361),(1764,1139543211641372845),(1765,623996742166819330510256767145),(1766,16174882985),(1767,1139541010403442861),(1768,1089984369185931377),(1769,1090003065044598898),(1770,842273747646120104),(1771,1135041812513841332),(1772,138555110080629),(1773,8043694750228364476572),(1774,108203325485551235583762502),(1775,113643749955257346237980728),(1776,129205234262191),(1777,1094498966211616915),(1778,810742501195522185),(1779,1581089),(1780,16309346410),(1781,824254949345083530),(1782,6899906535768945041562),(1783,842270998262898835),(1784,102816619511955),(1785,133603213631623),(1786,842273747176325270),(1787,842273747176317063),(1788,34155253799430815851380785),(1789,34155253812943813756747825),(1790,96217402065034),(1791,15033032721),(1792,120409073868828),(1793,1837530776011923528),(1794,103367622207080622914215958),(1795,76472860120873839417770122),(1796,8634121186418619629703),(1797,139104932831445),(1798,5111783779548679231942298262708362),(1799,75263934283242612441890950),(1800,9187491977930661314694),(1801,9298262511619103187123),(1802,842270998598623371),(1803,100617260589203),(1804,8670987630975357599883),(1805,118209782145048),(1806,79172420902959),(1807,118209782366355),(1808,127005875388591),(1809,1040434330542112918),(1810,69823804974949733793865862),(1811,8389369885),(1812,563016481593065532),(1813,8458366497383761163934009743867930),(1814,601692661014597148005957599258),(1815,2596457950851484390713205973286944),(1816,986391134476779675),(1817,113256610586695),(1818,4722911471757045719072),(1819,15503081578),(1820,1085437887329828924),(1821,9298280542513239851177),(1822,9187451396604002271292),(1823,11437499272096421175318),(1824,1139513522210095258),(1825,576504187979350030),(1826,100617059377302),(1827,846779546028318867),(1828,14429143118),(1829,100617462005907),(1830,139104933011688),(1831,8486484121854260568154),(1832,8633913992245572591751),(1833,85768014356507),(1834,4665407347488734482453196586836015),(1835,4722830383871055749162),(1836,28455182449),(1837,11437787536558037327910),(1838,96718788444595699669393440),(1840,4722636731286571761683),(1841,1135039063398908045),(1842,134702725259445),(1843,4722911454162376327200),(1844,123708011675793),(1845,1099011913835569335),(1846,96218609991815),(1847,1824026575072108616),(1848,1630397080600928330),(1849,981902380739748023),(1850,114852565058373787259994145),(1851,21270183533369919298329918264161140768),(1852,127005875183751),(1853,837770148085809267),(1854,222109000056931),(1855,15053088161831360036940),(1856,846779546430816403),(1857,842259452384067718),(1858,63145794043468081231188187460934246448),(1859,13208337187768711438383),(1860,139100906021032),(1861,129204361478283),(1862,8523413693231168536719),(1863,7895909093815544946774),(1864,846779546565230739),(1865,113811198886023),(1866,136905574195431),(1867,16175161549),(1868,136905574064281),(1869,9187573052624927580329),(1870,1085496718450811092),(1871,1062978718568915114),(1872,1121520017038639257),(1873,1085493966248665222),(1874,1085496717511073962),(1876,954875281457422473),(1877,8966135553199758000274),(1879,1396207697397170198),(1880,73446855664506345412321306),(1881,869298644012302493),(1882,12953297049),(1883,70730683680983610035609766),(1884,614085967227338116650052059168),(1885,12953493683),(1886,16174882953),(1887,1013430876128936089),(1888,132505379897513),(1889,12765583798204147130397),(1890,136904768585881),(1891,1121528812057993369),(1892,9335174030111305703577),(1893,1013430876934185105),(1894,1013430876934217881),(1895,1139547611231649980),(1896,4722884429816101527578),(1897,4612194960923368480800),(1898,37781330205429361757511722),(1899,114852675792886372848328764),(1900,9335174031210683621558),(1901,136905574113449),(1902,950361788171845811),(1903,75260244393928839265746976),(1904,76171514204273412018692263),(1905,13651108587333000773682),(1906,1067481767030939687),(1907,824242854582894726),(1908,1139547611231387805),(1909,1612380482799722566),(1910,4722875425365692899360),(1911,136904701452441),(1912,1085495617529675945),(1913,8929061901823508865193),(1914,138553095626845),(1915,9298276025712023183453),(1917,1134960438518939680),(1918,1135026959375073312),(1919,917609),(1920,1080987064529297504),(1923,981853444753784864),(1924,9187577550176570228888),(1925,12282355847),(1927,134154512908402),(1929,4612231007314721300512),(1931,623989486729982430156243525664),(1932,9335174027912148623513),(1933,130304678666394),(1934,132503701921946),(1935,102816082665614),(1936,75264229273503114548084790),(1937,3288653839),(1938,113813010628679),(1940,66497856896835771717288075),(1941,4722884447410435317786),(1942,8928800643011368902682),(1943,3793263729393298418116914259435607),(1944,1080992560543703119),(1946,1135020364117450849),(1947,136905573892249),(1948,136903694819497),(1949,8707921672962383143112),(1950,1121528813870096557),(1951,9187537015030876299417),(1952,1135039061318140001),(1954,75260355155455327177424918),(1956,12953542824),(1957,15033966779),(1958,1049431081818857606),(1959,886472062269703259057530789935),(1960,96218677125259),(1961,1085496717980688557),(1962,76171514199764861703348403),(1963,75264561477045816161656882),(1964,846779546565230738),(1966,71335294308865850207453340),(1968,6511279937256301041865494607888416),(1969,1062978718568767627),(1970,12618469225971206258775),(1971,76473745636629930627047503),(1973,42041886288399769737769730800484712601),(1975,136905372827817),(1978,1139547606465912911),(1979,129756197683297),(1980,1139547611097161901),(1982,1139543211641364653),(1984,9335174018013322453145),(1988,1117024657037074511),(1989,76471494642922090335502368),(1990,626454484114835778426945077280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088121,get4 s2088121 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088121 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a6e0b98b5d1049 0x2a6e54d825d0f71 0x5cc54d81890229 0x2a6e1a08dc8822b) (w 0x204c0acc40102b1 0x202c3fe8941022a 0xc240d241159032 0x1ea439082df05c6)) (q (w 0x1ee412e840d133e 0x13ac27287f30312 0x1adc519870d07aa 0x205c411880f090e) (w 0x205440581730a66 0x35b4206c11500d2 0x1a440781731482 0x13dc601835a8ffb))) (q (q (w 0x1adc51983fd0e1a 0x1fcc411830b090e 0x97412c87b90312 0x204c40787fd04aa) (w 0x20544058173081a 0x1f0c40c811500d2 0x6bc16541159022 0x371227bc247081b)) (q (w 0x1d523e1c1150a6a 0x1fcc275869d02b2 0x14d44098531102e 0x13ec4198dc682b3) (w 0x1fcc729830b02b2 0x205c34e87c30312 0x1a40b98819101e 0x1a640881150a62)))) (q (q (q (w 0x1a1a08ac1c916e1 0xa8418041598b9a 0x1d566e781ac8543 0x1d563aa89df0359) (w 0x3b640d6820d1741 0x1a1c76787548f87 0x2a8c60987c28eab 0x2401580a28f87)) (q (w 0x1bc1808c710416 0xf4c26647fd865e 0xf4e2738a6d12a6 0xc024a0cdf30011) (w 0x4f44a0499f8416 0x3d453149df8272 0xcbc0d682c914f6 0x29065d4828f05fe))) (q (q (w 0x298e0018005028d 0x49408e844f1305 0x6b46ea8e40889f 0x36745e881ac95b3) (w 0x2c565d4802b14f6 0x2e7e14789a10605 0xcbc180822f02cd 0x267e197899e9753)) (q (w 0x300e17f8b571209 0x1d5262fc0670159 0xaac0d64755973a 0xb2c00d844e990b) (w 0x2682227c0f915aa 0x331e10581ad0066 0x348e00180050299 0x1992699c7591081))))) (q (q (q (q (w 0x30dc5c580350c86 0x30dc28f8684986f 0x5a26e4c641067e 0x6439c4e5f80e2) (w 0x5745c58121024e 0x2e441b9415d80e2 0x2e2c0934ea79716 0x6b40b4803300e2)) (q (w 0x1541cc4ead81ae 0x14cc691814d01d2 0x37c228816a81d3 0x199c3328bb906e6) (w 0x3b6661b8b8b068a 0x142e28580df02d1 0x49277cc0dd0239 0x3bbc1d78a93058a))) (q (q (w 0x199c332863f06e6 0x147c65a4eef9716 0x2ee45ef4f038682 0x2e2c60986670cca) (w 0x1bb40f488ea9773 0xcfc4b04bdf8cce 0x2f7c0d64f0581ba 0xa640f48e4c97bf)) (q (w 0x5a408982c90596 0x6b453d800900da 0x472036c51f17be 0x3d40d682cb03ce) (w 0x23aa036c06d01ae 0xd047818eef1dd2 0x3be25efc1ab034e 0x29ec16581ad0036)))) (q (q (q (w 0x37247824ef981f2 0x2ee477c870f00da 0x23aa387c51117be 0x199c332872b0c6a) (w 0x37260d58b830966 0x3c1634e8f6106bd 0x922416c82d1161 0x371a786c2bd134e)) (q (w 0x97c7334f11850a 0xd541504f158d2e 0x72407442a1860a 0x3d475540e998ea) (w 0x303c17a4f278592 0x3cce34486b51946 0x105c30489e10995 0x3bb634d8eec93c3))) (q (q (w 0x303e1778c0f0491 0x3b6603780711db1 0x342a7a1c5551c49 0x384c3324f478a96) (w 0x19947098dc69eb7 0x127a378c4ad0de2 0xf242dd4f5f81fa 0x14d4781820d0baa)) (q (w 0x36bc4094f618a62 0xb3c07881f29ed3 0x2e245c741f385a6 0x5f44604f6d8b16) (w 0xdec3d585689ee3 0x3dee40d81b91ee7 0x207c52487b10ed2 0x20347b4869d0802)))))) (q (q (q (q (q (w 0x10047b44f7f902a 0x3e166d785369f07 0x18ac0788bd906b1 0x1a244698a870e2e) (w 0x6b40ed8bd985ae 0xbfc3fe826f0512 0x30fc41087f30282 0x208c16b84871462)) (q (w 0x203c40688251982 0x2047bf8f85102a 0x36bc34e807b00fe 0x3dfc40547fd9ed2) (w 0x399c0a08ce69eff 0x203c40688230602 0x1b9412281ef1f0a 0x1ff47bf869d0d12))) (q (q (w 0x1ee23fec0691016 0x102634e8c2d0812 0xb0c15e80f303e5 0x328c0f782fd04de) (w 0x161a0f9c6890dfa 0x280c20585ef062e 0x1adc3d1877b0b86 0x292440f45878d3a)) (q (w 0x6e40d8881b0b0e 0x193c34e881d03e6 0x20c35186b88b0f 0x9bc16180f301e2) (w 0x328c0f7804305fa 0x161a021c6890dfa 0x3c47a245878092 0xbfc35d826f0002)))) (q (q (q (w 0x132c02281290106 0x161c41084171472 0x10c00781b91036 0x23ec3a384090136) (w 0x3bd4412880b0d3a 0x3e1f4880d0986 0x1243b185ad1039 0xd6440d831b0cda)) (q (w 0x208412081b90362 0x28c402187170ee6 0x61434487b115fa 0x208c3e4848705ae) (w 0x209429b83e9001e 0x1a7440a880f101a 0x3e3fe84c31016 0x600086bf0269))) (q (q (w 0x1d1c52c8045816e 0x1a7447d8f711216 0xc02041c3b909d2 0x20840f784171596) (w 0x1d1c3728587048a 0x206c27488fb0d12 0x202c34e880d1262 0x7ec1378bd88137)) (q (w 0x6dc0d8881d05fa 0x914123804903de 0x1a2451886e51042 0x121c16b89311036) (w 0x2054406809b1046 0x3c3fe880b0d3a 0x7ec041400f904a 0x3e007880e8137))))) (q (q (q (q (w 0x3b3c34382971ecd 0x6b209ac4d30286 0x34943c28d291d92 0x34120d8cf810c66) (w 0x6c42ad8297000a 0x36bc7c0813505fe 0x206c0d788171ed2 0x339c73341b18372)) (q (w 0x7cc0d888230fa6 0x207440b88150d3a 0x1fcc0be8f048363 0x208c3e9848705ae) (w 0x4d45b38f748483 0x205c0d882411f02 0x4d64068f69102a 0x17542d98f6b05f9))) (q (q (w 0x304a0d8cd250b7a 0x202a120cd651e32 0x169c2644135826a 0xaec27185ef0c16) (w 0x162c2338755103e 0x15dc1ba857d0b26 0x20842ad84170af6 0x335214bc1af103a)) (q (w 0x2e2c3308ab30afa 0x349476785c107c6 0x6e440d82970c66 0x1cec3a3877b0f12) (w 0x23ec35b87af03e6 0x3d942bc4297903a 0x206c3e1859308fa 0x328c0d681af0372)))) (q (q (q (w 0x1cec5d081ef041a 0x6c4120882111f6 0x6c640a84c3052e 0xd464f83850761) (w 0x197440d8b230afa 0x1e5c0d781b90d0a 0x234c35b81f30c42 0x244c40f41f385ae)) (q (w 0x32a437c857d0afe 0xb5c334869d04de 0x2074024881b0bf6 0x23144fb8682852f) (w 0x90c75586e10b66 0xbf417f81ef0272 0x12440d81b9052e 0xb5c40a84870d3a))) (q (q (w 0x15e440d4297903a 0x161e0d781b90813 0x15f42c380431e19 0x1e5c605865d06ea) (w 0x1adc37286fd0e76 0xa5c410868911f6 0x6145dd87f303e6 0x121c16b8f0502fa)) (q (w 0x14dc1f481b11046 0x10e261869d102a 0x1a0c34285b31b59 0x6c66538cf6830b) (w 0x203409a80431015 0x16ac55f890a8087 0x349476785c109c6 0x3cda09ac3b90c66))))))) (q (q (q (q (q (q (w 0x18cc69281f38ba6 0x3c021880e852f 0x14cc0898f56801f 0x331c0288cc102ce) (w 0x6bc16580f90012 0xc040f78ca3048a 0x1a243f986e51e5e 0x9bc14782811ee2)) (q (w 0x1a7440a88251eb2 0x277c5204043931a 0x205c57e89b51042 0x208c24388250d3a) (w 0x341440d4587902a 0x33043038b1512fe 0x328c1228623035e 0xa3c0f788210ab6))) (q (q (w 0x50417f830104de 0x1b943c485870a66 0x1fcc34e86890f5e 0x10c4118487187e) (w 0x37522d3c825102a 0xa34106800914f6 0x161c0a082ff0602 0x30fc3f985a716ae)) (q (w 0x20544128823090e 0xf8c34240438086 0x2e2c30486210d06 0x9bc40b8f57082e) (w 0x26347ac828f1042 0x33ac7bc8a368b4f 0x1e242d384c31ed2 0x16f640a869d0f5e)))) (q (q (q (w 0x28cc0be89df0fe5 0x29f46e7868709c6 0x19b634e828f05fe 0x278435cc26f0591) (w 0x1afe0d78ca28d77 0x4a418081ef0596 0x1cec60480e70d76 0x1ebc3c488fb0e8e)) (q (w 0xb8c18c87d48d77 0x1ea451983fd05be 0x1f4c3f9817d1f1a 0x208435d8f69102e) (w 0x16f441184870cda 0x169a2dec8150d3a 0x222d3c7af0f12 0x14cc329844f11b6))) (q (q (w 0x113e40a898d0b4e 0xb242d3c0f91dcd 0xa3c336c2170ca7 0x348467b46e191ea) (w 0x207c35d8f828df3 0x1b8441086f90b9a 0x16f42278823090e 0x202c021869d102a)) (q (w 0x204123404380d2 0x1a2465186e50136 0x104122444f8d3a 0x3c021880e8b7b) (w 0x20c2de8a58801f 0x6dc3a386e50136 0x1a7422788fb0d12 0x14d440988250772))))) (q (q (q (q (w 0x10e4068531102e 0x206c5518dab0359 0x9140dc807b1982 0x304c5d081ef1946) (w 0x1b9440684ad026a 0x204c3d887730d12 0x14c440b881d0a6a 0x14ec5b686848107)) (q (w 0x204000409b89c6 0x4a405b82a100fe 0x5f404d890b099a 0x208c16b8e6706b2) (w 0x1d1c38b86e50106 0x203c34e88fb0d12 0x205c40e83b9101a 0x10c29a88130a62))) (q (q (w 0x7bc5db4043903a 0x1da40dc8ca30ace 0x162c67540838f62 0x29e42e080831036) (w 0x1d34332857d0c42 0x204c29888251dea 0x206a09ac4ad0a6a 0x20322dec2bd0372)) (q (w 0x269c6514135826a 0x1aee34486fd120e 0x124410853f1461 0x399c35d81b91036) (w 0x1a7409a882305ae 0x395a09ac825101a 0x1f0c5d0881b03de 0x203425682970482)))) (q (q (q (w 0x133420a84ca8483 0x2a1c0588000852f 0xbfc150826f00fe 0x20841fe82970252) (w 0x6e41ac881b0092 0x1b940be809b036e 0x399c35d87470e2e 0x203c34e88fb0d12)) (q (w 0x4d4120882305ae 0x203c34e880d0086 0x14d44098531102e 0x3f4206844e8087) (w 0x14c429a8813102e 0x15b46e3409b904a 0x12b437886650242 0x3c0c0d640b181fa))) (q (q (w 0xb2c2b681e71dde 0x19940908dc7024a 0x4d607e84ad1826 0x23d450d81ef0d7d) (w 0x206c53381ac836f 0xa0440f897f0c8e 0x170416484010b56 0x1dcc0db855b0df2)) (q (w 0x4d440e869d0f62 0x203c40e83b90136 0x14d44098531102e 0x4a414b409b81fa) (w 0x91c0f780810602 0x125c16581af1946 0x1a2457e87470dca 0x2c44da882311f6)))))) (q (q (q (q (q (w 0x204c34e8ef5104a 0x1b8441080fd0a6a 0x1be20dbc531102e 0x1b840db8135166e) (w 0x203c40980430136 0x1a4405800f0a6a 0x25fc5e78616801f 0x19dc2b3862106a2)) (q (w 0x155c2e081b914f2 0x29242fa857d1036 0x207c7b485f709d2 0x1e8c34486fd04be) (w 0x1a743d887690d6e 0x10c5248f7a8087 0x1ec43b4825f103e 0x26e406869d104a))) (q (q (w 0x208c16b84871331 0x1a7435b87970136 0x203440a825f103e 0x4d635b899a8137) (w 0x208c0dbc2d7090e 0x207c34e809b07be 0x906406881504be 0x173c1b98b8b17b5)) (q (w 0x2c142fa8597035a 0x4d214bc5f71ade 0x97c40f82a18d3a 0xb5c206c823090e) (w 0x205414b84159046 0x97c40f8241101a 0x3662120c00f1016 0x121c32e444f8372)))) (q (q (q (w 0x6da24bc69d05ae 0x2dec78341b78d3a 0x188433b83550f92 0x170435b8a790f46) (w 0x1a7429b8ef50bea 0x209412f881f102a 0x14fe4fc866686ab 0x206c259897f06f6)) (q (w 0xa3c6ea8f551706 0x26343d88f590ed2 0x39da35dc8151ade 0xd4634e835706a2) (w 0x121c35b87971332 0x130c7b486bb1046 0x96412a869d06aa 0x209412f881f102a))) (q (q (w 0x161c67387c88d77 0x207c40a8537052e 0x2d1c70646bf84be 0x19947ac8a8513da) (w 0x1032378cb8b131a 0x1bc4411840d86a2 0x3a5c35f84c31ed2 0x1ee441286bb0dc2)) (q (w 0x97c40a880f103e 0x1aee12c825d04aa 0x48235fc3511461 0x2e2c753866508aa) (w 0x202c35d800e8de3 0x5144b446bb8482 0x1e244bf83010c16 0x243d7881b1342))))) (q (q (q (q (w 0x156c53d803314ce 0xa3c1468dd51042 0x1be23aaca7d04de 0x34443aa86e10b9a) (w 0x203c40f87b907be 0x1aec12e825f102a 0x1a4405869d0482 0x268c2d74241801e)) (q (w 0x2964094830103de 0x23ec3d887470ee6 0x204c40e83b90d3a 0x14c441288170a6a) (w 0x170458c8a788d77 0x6e42b3854b158a 0x1da42be858b1036 0x3d3c40d46f98f62))) (q (q (w 0x208462a80490d9e 0xb5c32c89b50c56 0x1e5c3b486f91046 0x17dc35b87b10afa) (w 0x1aec2d28e971196 0x207c34e88251dea 0x203429a853104be 0xfbc7a3881a8d77)) (q (w 0x8f411f81b90b62 0x1bf43b982bd035e 0x23ec34487b10e5e 0x207453e83b904de) (w 0x344441182d717f2 0x1a7440686bb07be 0x14d4409825f103e 0x208211ec531102e)))) (q (q (q (w 0x18844da86bb9cd6 0x15f43cb84110cb2 0x17dc35b83511216 0x1be641188250d3a) (w 0x207432c86e11bb1 0xd4437c857d0f2e 0x2c441185f70d6e 0x37d468888251dea)) (q (w 0x205c11e80fd1ebe 0x14c4407881f1026 0x95412c82410a6a 0x202c34e800f04be) (w 0x1e8c73a400f80d2 0x8f634e86b71dda 0x164c2be80831035 0xcac2e081ad0cc6))) (q (q (w 0x1e8c3f98677065e 0x2bfc35b8f710c42 0x207434e88171dea 0x20e1828825047a) (w 0x20e04184c31f05 0x231c518857f1449 0x90634e82d7090e 0x207412080831045)) (q (w 0xc14405881f047a 0x35bc4114083904a 0xcbc19582d7035a 0x3dc438b87f306b2) (w 0x2094182869d0d12 0xd465d881ac8483 0x205440682410105 0x34f40be8aba8107)))))))) (q (q (q (q (q (q (q (w 0x2094120c69d0fe6 0xcbc19581ac8dc3 0x2e2c5d886e10df3 0x207c04d8e97060a) (w 0x1054041880b04be 0x2054407880d0106 0x21ca041c00f1016 0x1ea204dc8710b86)) (q (w 0xc1434e87f302fa 0x5f427d44158666 0x36fa3aac69d0fe6 0x17d405680ab009a) (w 0xccc3aa47858066 0x202c20a83df060a 0x1d561bd884c882b 0x20c0078415101d))) (q (q (w 0x2bfc310893e8107 0xc142988817104a 0x2d8c4d244158d3a 0x170420a882307fa) (w 0x1adc38b87a30cee 0x1a744128ef50d12 0x14d44098531060a 0x5f434e87c0882b)) (q (w 0x5f418a87c18fe6 0xc1420a83330fe6 0x203c40585351026 0x902041c00f0106) (w 0x9064128305065e 0x1c2218acceb1ed1 0x14dc35b8f630f46 0x8f426184e9103a)))) (q (q (q (w 0x1be46b7881f062a 0x2441283050d3a 0x202c00782410e4a 0x2dea11ec083131a) (w 0x1fcc1a68c3f1cca 0x20c1208825047a 0x1cac163423d801e 0x207c6b785f71baa)) (q (w 0x904392823d04be 0x8f6041800f1016 0x1ea45dd803318bd 0x1be453d898d0012) (w 0xc1434e8c3f0fe6 0x20544118487104a 0x1fcc0be8f168483 0x1afc41044159046))) (q (q (w 0x242618b9f1ed2 0x161c019898d1e5e 0x1ee420a86f914f6 0x90412a825d04b2) (w 0x20544128823090e 0x1a4405823d0d3a 0x207a11ec083001e 0x1004120c7b90f0a)) (q (w 0x252c2758f690806 0x90220ac7f302fa 0x121c20a825f04ba 0x20540d687c11046) (w 0xcc4199832d060a 0x3c034880b047a 0x1d7c410423d901e 0x3bd44118e290483))))) (q (q (q (q (w 0x3f418280b1104a 0x2e3409240b18a62 0x5f427582cb03ce 0xccc19887f31bea) (w 0x3f440788170162 0x1a434e823d0a62 0x1192007c083001e 0x3cc0088569041e)) (q (w 0xb4c16786a50d3e 0x24c46518a0103ee 0x1ec43b488fb0e76 0x1a7418681b91cc2) (w 0x2dc20b81368023 0x153c13b8ed10c16 0x1df436786bd1042 0xb3c40d881d0d4a))) (q (q (w 0x7bc0fb81f905a6 0x203476a8a010022 0x1e2435b87a3061a 0x10a008c69d0f5e) (w 0x20e29b829707d2 0xdbc06f81710a1e 0x2eec40f806f1706 0xc34500835b04be)) (q (w 0x2c634e86890e2e 0x1bc27180df02e1 0x207c3dc8abb1706 0x4412f825d06ae) (w 0x205434e821f0162 0x53c412830d101a 0x3b540f880108163 0x3a5c0214011901a)))) (q (q (q (w 0x206c0d6844f186e 0x17dc2be858b0b32 0x97c12e881f0f72 0x1da40a7880d0022) (w 0x10e412869d0f62 0x207a058c8150162 0x280409bc25f036e 0x2054058882305ae)) (q (w 0x13ea058c825101a 0x34f43f9817d1dbe 0x1a74412830d0162 0x6de26183148163) (w 0x18fc13b8a6b1d4e 0x3ba433288210c42 0x1a74781820f9716 0x32847b4423d901a))) (q (q (w 0x1ebc31087890802 0x83c410851f0d0a 0x28dc40f869d1dd2 0x32ba107c80d047a) (w 0x83c3f9823d82fa 0x52107c69d07be 0x1ab436987230826 0xa5e2bf85850d4a)) (q (w 0x102c2038309060e 0x1c5c3cb8359092e 0x23ec34486b70e76 0xb5c243869d1ed2) (w 0xb5c15043158802 0xc5440f8487101a 0x203440a8137101a 0x202c058820f1046)))))) (q (q (q (q (q (w 0x2c6007881500d2 0x1fea09bc1f91b75 0x105c305420f82fa 0x8f218ac2770543) (w 0x3a7c40e423d8d3a 0x2a220ac1ef03f2 0x1c420a8c0f00f6 0x19dc33285c11716)) (q (w 0x1b9435a87a30c42 0x1adc1868aff0fe6 0x3bd40be8bbb0d12 0x14cc4878daf104a) (w 0x3cfc2dd45858d3a 0x19dc31085c10cca 0x2e2c58c45878cea 0x1af62e085cf0ce6))) (q (q (w 0x16ec26f8ed902d9 0x207c2c384e30d7a 0x7bc0fc881d0802 0xba45ae8cb11776) (w 0x1e8c344830d0dc2 0x202c00788250d6e 0x39522c3c69d00d2 0x6b235fc81d1ade)) (q (w 0x1bc461b80f91b92 0x1afc35e8e971ede 0x97440f87b91492 0x1adc3d1858704be) (w 0x204c29b830d0dc2 0x2c42c2869d104a 0x1a4405800f05d2 0x1c8420585c88b0f)))) (q (q (q (w 0x2bfc33b862907ae 0x20942998daf1dea 0xf5e0d286b70f46 0x172633b83f90b91) (w 0xf5c40984010a7a 0xb8c65881f903e2 0x1a245008b5d05be 0x209418686b70f46)) (q (w 0x14cc1aa43d78d3a 0xd54206881286ab 0x208c1eb825504b2 0xd5c4cc4355904a) (w 0x1a7435b87971466 0x202c2c3835486af 0xf5e058800f102a 0x6b403680e911d5))) (q (q (w 0x1a14343864107ca 0x2ee429b836d0a3e 0x1b65ef870f1dd2 0xf7c036823d0fe5) (w 0xa5c32e406d85d2 0x28cc1a9840b080e 0x1e5c47d873b090e 0x2baa074c69d0d6e)) (q (w 0x18842e08657121a 0x139c27286850d0e 0x1dec24380e909c6 0x3a634e86b70f2e) (w 0x1a7451983530269 0x16bc2638f32826b 0x17042e6881d03f2 0x207c09a84e30d0e))))) (q (q (q (q (w 0x121c1f48daf01d2 0xc2434e87b10ee6 0xfb448140e9860e 0x17042e6881d03f2) (w 0x1004288881f0d0e 0xba407488130a6e 0x1a24372806d1046 0x1fcc34e87b10ee6)) (q (w 0x1244bc40e9847a 0x15fc2c1881b002a 0x4d640e84870b96 0x4d609a8bf9103d) (w 0x207433483e91b5e 0x14440ac881e852f 0xa5c40985370802 0x1a9436686d30eea))) (q (q (w 0x32c40fc81f1103a 0x3a41ac82df05c6 0x1b4411823d0fe6 0x1a2438b88fb0e76) (w 0x3a634e86b70ef6 0x138c34286211965 0x3a412f881f06ae 0x121c34e86b70f2e)) (q (w 0x1a4405806d1046 0xf5c058800f102a 0x2c60f387a080db 0x20e12f8083103d) (w 0x206c2be844f1ed1 0x20c79e85f30986 0x8d4008825f103e 0x1ec43b4814f0086)))) (q (q (q (w 0x1a74174881504ae 0x27fa008c80d104a 0x2804021c57d04be 0x4441182d7092e) (w 0x205435b8797101a 0x3a9a008c69d104a 0x137c1e08ed90a16 0x100440f86bd0b76)) (q (w 0x2eec0f781f9103a 0x1a2417487a91962 0x1a440586b70f46 0x20e34e800f104a) (w 0x30dc07c8dc90689 0x292435f8e970de2 0x97c12e881f0f72 0x161440985370106))) (q (q (w 0x202c34e801106aa 0x95c182881500d2 0x46036800f05d2 0x20e45984e9111d) (w 0x3a61a2823302d1 0x7e44f782b71945 0x5740b28eac82b3 0xcc05580ad0116)) (q (w 0xd0419f8813035a 0xd0451b881f0802 0x8f43d487f31776 0x1b41ef83050d3a) (w 0x1a44058011001e 0x14dc2e9841482bb 0xd04387881d1772 0x8f465887f303f2))))))) (q (q (q (q (q (q (w 0xc14174869d0d12 0x1b4008815d07be 0x576034880b001e 0x1e5c1ac8043092d) (w 0x1a7434486b70e2e 0x10e411880d05ae 0x207433481351ed1 0x10c47738bb2826b)) (q (w 0x100440f85cd155e 0x1dd409a83e90a6e 0x20740d286cd0e3e 0x7e40f88ef9035a) (w 0x32c41a0833f03de 0xb7c17187f31776 0x208c1ac823d0f52 0x23ec39d83050086))) (q (q (w 0x1adc3bd86890e2e 0x17fc05a41358d3a 0x19740fc89ef1b06 0x15f440e85c10cae) (w 0x95e2fb8bf90bea 0x207214bc0670011 0x95c40f42b797f2 0x4d412f825504b2)) (q (w 0x1ec435a87970ee6 0x121c34e86890d6e 0xc1402182b51046 0x2054034880b02ba) (w 0x46008806d001e 0x862021c67b03e5 0x185a034c5b9045a 0x3d0a036c6151dba)))) (q (q (q (w 0x268c4f5413594f6 0x14c440b87b10ee6 0x207c15b85351026 0x32c4406415d84be) (w 0x56634481f902b2 0x10c551855900d1 0x33aa021c4ad0dda 0x208c16b880d1ebe)) (q (w 0x6b40ac881d0086 0xd643f98341067e 0xba4182815d047a 0x14d440986890e2e) (w 0x27ac40e40438d3a 0x207c2fa85c10b9a 0x195a0acc81704be 0x349420f88230922))) (q (q (w 0x25fc2a6855f0e66 0x2d2c05b881b0d56 0x138c591890b099a 0x1a0c343854b0c42) (w 0x2042e085b1035e 0x27ac1dc8ca300fe 0xba440e81f91206 0x1a2437288fb0e8e)) (q (w 0x1ec43b986b70f2e 0x5745fc8cea82bb 0x10c0ac823d0fe6 0x205c3d8877308b2) (w 0x14d4409869d0a62 0x9bc2a5861c8087 0x27bc2d884110bfa 0x1dcc0fc83b91216))))) (q (q (q (q (w 0x26920acc6210f62 0x1e8c33b85c104be 0x3bd4412830d0d6e 0x32c20aec69d0a62) (w 0x2d8c2e4880d03e2 0x208c1fe82d705c6 0x57450082a3127e 0xc3457f862102b2)) (q (w 0x1e8c02188251dea 0x205c34486b70e2e 0x4429a85311026 0x3e007880b0d3a) (w 0xbf2008c1330d51 0x7bc2e08043969e 0x152c2ad85b10b56 0x3e007881882b3))) (q (q (w 0x3cea008c1310021 0x20420aec3730ba6 0x18dc331400f801e 0x95e20884e083e7) (w 0x30d2151ca651561 0x6bc68542b786da 0xd5665e88608613 0x35b21abc9270ce1)) (q (w 0xcec32343d7832a 0xfb6347882487bf 0x347443844079032 0x6ac19b8d28881b) (w 0x107e70e881e882b 0x10c615382af0c2d 0x131e23b84690241 0x3c1eb8369001d)))) (q (q (q (w 0x1a6434788b887af 0x213c0fc88ac89bf 0xf5e1eb88188a17 0x157e07e8b491b8d) (w 0x213a0bdc17b0f71 0x3b4445d45838f7e 0x16ec2e086771082 0x307426681ef0766)) (q (w 0x1e8c47d87471ca6 0x2c5c0d645858d6e 0xfb451945879a4e 0xabc0b9866508fa) (w 0x14d440a87c90696 0x3c0c5899502e6 0xda412d83d70a66 0x20640078be3001e))) (q (q (w 0x1fcc729899c8b93 0x20946d7881d101e 0x2f8c59e8995103e 0x3c40585c90a66) (w 0x172e007836307ae 0xd922fec363001d 0x17f230ec81f11ae 0x2f8c00745c98b92)) (q (w 0xd9a2fec00f06c6 0x2fec0c5865d9d66 0x161235fc00f0d7b 0x203c4128e531d62) (w 0x17242e584df1b5e 0x14cc2fe86bf132a 0x161640c830507ae 0x17242c2861d1031)))))) (q (q (q (q (q (w 0x18ec6944585801e 0x3d2c2c245c98356 0x338446c4585801e 0x17f600785f90b97) (w 0x18766d784eb0fe5 0x5ec41184871466 0x33844b18535102a 0x17f41eb800f0f4e)) (q (w 0x321c1a545fd9032 0xda41b1818b0d7f 0x3c2c281a70352 0x24941a545858bfa) (w 0x62e1b483630316 0x1b3617f8949028d 0x5cc0bd8b3d06c9 0x30ac2c5887e8dc3))) (q (q (w 0x1bc63f98e530626 0x20522c3c9250b0d 0x1bc4384c5350f92 0x1ee43708587101e) (w 0x36bc29a881519c2 0x161435e85fd104a 0x3c2e583d7001e 0x14d40c588148b0b)) (q (w 0x3c2c281a70352 0x17f41f683d70bfa 0x3c24342400f9032 0x1fac0c188608317) (w 0x60e0c187d887af 0xd8a2c2cbbd1545 0x5cc1b24587867a 0x164c72688ea8b97)))) (q (q (q (w 0x36f416445fd8392 0x2f8235ec2ff1292 0x3c40a87d90c3a 0x14e42c385350476) (w 0x1f640bb87f28c3b 0x3c2c3861d02ef 0x187640885390476 0x19ec0f4842711d5)) (q (w 0xca42fa85f717f2 0x2292213c967066e 0x126c43b46e186f6 0x230c20086f18fc2) (w 0x1c7e6d0881e8e1f 0x2f8c29b842719c9 0x205a213c53906c6 0x126c213853114c2))) (q (q (w 0x3c3f987d91046 0x33aa213c5390476 0x5dc40984270bf2 0x109e29c823b001e) (w 0x35aa392c49b10a1 0x109c19e8365031e 0x109e30e88111026 0x22f230ec0bf01c5)) (q (w 0x1f72395c7f10936 0x1ddc33b47258e4a 0x10041dc843d03e2 0x2bfc60e87a30746) (w 0xc4c35b84a707a6 0x14d437887251ca6 0x3c36c87d70e56 0x130c29c89950476))))) (q (q (q (q (w 0x1c967248868894f 0x14e436c8531100d 0x14c474788888db3 0x2092399c539132a) (w 0x1f623bac5411a7a 0xe1a3bbc8150912 0x1224444477d879a 0x311441147858fe2)) (q (w 0x138410c83ca8f43 0x110c00380c30bce 0x14dc0828f0906e2 0x3a542c88471097e) (w 0x2b5433286630ade 0xabc4b882c91526 0x339210cc1ab054e 0x138611a83cb8bea))) (q (q (w 0x3c10c81ad06c6 0x8661b185390476 0x8ec00786d90ee9 0x129c2a047758a72) (w 0x129e46a87751012 0x129a3bac363066a 0x8643ba81ad0672 0x26545be421986c6)) (q (w 0x265475c85330a72 0x8ec0078335055e 0x14cc29a83630a72 0x1ddc2a044a78432) (w 0x1dd629c823b001e 0x1e7c068843b04f9 0x1fcc33a8b031862 0x24f441287d9101e)))) (q (q (q (w 0x1d4c36286b50e7e 0x36bc3ba875b0ea2 0x193c0d68339132a 0x14e411d800f056a) (w 0x14cc29a8363060a 0x86438484a70432 0x5da10cc3631906 0x8ec0078219167a)) (q (w 0x35b210cc3630a72 0x35bc4eb427d967e 0x2cfc13e87090f72 0x69c0d486bf0432) (w 0x8661b185390432 0x9f629c870f0a81 0x6043ec443b91aa 0x5dc59f81818f72))) (q (q (w 0x8ec0078219094f 0x25c447542198a72 0x109c10c88108e1f 0x5b422980e28433) (w 0x167425f442782ce 0x1dd672686ed18c2 0xf5446284411529 0x1ebc2bf88e50816)) (q (w 0x6ac1ef47bf9466 0x1f0619c836287bf 0x2a23e1c18f15d1 0x6a46b847c980ce) (w 0x1f563198d568fa7 0x212214cc2ab0531 0xd3c10c47d79a32 0x9c2398a268ff7))))))))) (q (q (q (q (q (q (q (q (w 0x1ff607a8a2c88e7 0x220a426c5c314f1 0x211a428c7eb0912 0x35823eec7dd0912) (w 0x8dc6df484787ba 0x230e11b8e6290ff 0x267a3ddc23b0f75 0x164c2c248c7827a)) (q (w 0xf7e2fc83de8b0b 0x38ea46ac0c51b85 0x1a6c47b48d78352 0x23ae3498d5e91b7) (w 0x1f4a47bc8c71ec1 0x6ac32347d38bf2 0x1ac634d86b08c8f 0xc02481c68f15fd))) (q (q (w 0x6a46e544d989b2 0x5662d28158921b 0x3b5a487c69b16c5 0x6a42fe49258d1e) (w 0x24c634b8e668bfb 0x103c3e384eb0f6d 0x170c44d440f91f2 0x23e6719881a8f6f)) (q (w 0x7e428582610f99 0x142e097899c84c3 0x233a3e6c2351b6d 0x25323bfc8eb0efe) (w 0xa3400448eb8382 0x25360e78da69297 0x17d24bccd4f1015 0x3af401d45e58bca)))) (q (q (q (w 0x5ee0bd88189333 0x266e45184871111 0x1f2a4cec57f1035 0x267432c47cb880a) (w 0xbc457a8c30933b 0x3bca4cfc6ff0e7e 0x13cc28549a18352 0x203c40e87f3102e)) (q (w 0x66c3cd450b903e 0x275e6ae824c934f 0x188434385c10efd 0x277e35388148eff) (w 0x205a4f0c1af1b11 0xa3470f49ed9ca6 0x27de0428e8a93df 0x20424ffc06f0159))) (q (q (w 0x57c0534a018306 0x3314121415f8156 0x1f2604287c8944b 0x28b6180833115b1) (w 0x6b451cc1c116e1 0x84447a832d0662 0x28b41058ad89483 0x29864a582fe945b)) (q (w 0x1f6236fc6df06b9 0x472532caf105ca 0x1e4a535c0d70312 0x108c30c4793842a) (w 0x2abe0c48166952b 0x28ac06382d91749 0x2afe20b88589577 0x26e609089b90239))))) (q (q (q (q (w 0x37e2565ce8319d1 0x2a042058439053a 0x3b0c1ad8a3307a6 0xc2c275823d025e) (w 0x23ec3a386b70e1a 0x10e61488bc4847b 0x3b8a56cc1a1023d 0x242c40e4ae9882e)) (q (w 0x259c1b94aeb9026 0x2bf6172850495e3 0x9320efc72103bd 0x1c343c04aff8382) (w 0x19bc41247818d6e 0x2cde1558c6a962b 0xea61d283a90245 0x204a59ec0c91bc5))) (q (q (w 0x3bd45a4c81d1afa 0xc344814b4f902e 0x33a409e8aca96c7 0x2db629385209597) (w 0x1a123a0c26f0e81 0x734749477f8efe 0x2996532881e96f7 0x2b32285c50b1049)) (q (w 0xc0a566c36d0ba6 0x18e454a4b7d8422 0x24ce49981ac952b 0xa445c6c42b0c3d) (w 0x2e961d38396973f 0xbfa5d9c25f0bdd 0x2ede182831d1c02 0x20f25dcca051029)))) (q (q (q (w 0xc7450143d987b2 0x1114228861a977b 0x2f3e4df882e978b 0x1a2c09789091af9) (w 0x1fe442f885510ce 0x1fe6432884310b2 0x205a42fccf9103d 0x60440c486595d6)) (q (w 0x24267a088a28303 0x16bc6be82ed1405 0x1adc3b987470f46 0x170c3468e5911f6) (w 0x10041eb42ed8772 0x16be200884a87af 0x2aca419c8331c59 0x10444854ab38c6e))) (q (q (w 0x2f664c9852095d7 0x38e25edc1b91991 0x2244704bdf89c6 0x14b41a48bde91c3) (w 0x2db25efc811061a 0x2db65a6855507c6 0x17dc2fa859914bd 0x100c59f87b894bf)) (q (w 0x14b440c8bdf0a4a 0x11443324bdf9026 0x2f8e4c9852117c3 0x29da607c52d1031) (w 0x2092615c005018a 0x4bc4194bdf97be 0x3e2445048338626 0x30fe200888a986f)))))) (q (q (q (q (q (w 0x2f7e5ef852d19b1 0x1c5c49e83ff121d 0x35f2487c68914da 0x35f21abc5c306ae) (w 0x2182622ca03124e 0x207a62fc68d0d22 0x63c65f4c6b9a6a 0x327e20088a29907)) (q (w 0x22823dbc7b71139 0xee45234ca78802 0x2bae5758ac0948f 0x254c7298d7d1039) (w 0x32a6409881714da 0x20023f0ca890fc1 0x35f409788030802 0x2062401ca6d12a6))) (q (q (w 0xc2c4d64cb199d2 0x32ce4a98b48935b 0x138c7298cbd94da 0x2c8a662c52d12d6) (w 0x2f7c200881f16d2 0x14b440c8813198a 0x185433c85f4998b 0x1004432881f0822)) (q (w 0x204c40c8cc50aae 0x14b44b58bdf09c6 0x19c04280a2998b 0x47a051c0fb0012) (w 0x205a663c0d701ee 0x2ccc2914cc5998a 0x33265a6855507c6 0x33925f2c36d17c9)))) (q (q (q (w 0x303c673cbdf17f2 0x97c1ac4cc5998a 0x1a6434e886099ef 0x342e500881899f3) (w 0x34665ef86ed1989 0x259440988031039 0x207a68ec8171007 0x206a694c8230d26)) (q (w 0x1a4c6d44d359532 0x35766ca85f29a7b 0x14b427189631951 0x2062654cbdf17f2) (w 0x138c6548d1d19ce 0x2f7c68c85870a5a 0x346633c86188b0f 0xbc2641cc8306c9))) (q (q (w 0x86440c4d1d9ca6 0x1bb42c34d5f869e 0x128c494458797be 0x83e10788548947) (w 0x21823f0c7e110a9 0x128c40c48fd91fa 0x200a251cbdf0b0e 0x128c2718ca90a72)) (q (w 0x138c2e58a329007 0x161c4b1833d08fa 0x2f7c40184a30a72 0x339c2514803998a) (w 0x1862251c8171006 0xbc4137880388d2 0x4bc6be87490d6a 0x1294436889b1002))))) (q (q (q (q (w 0xf5c1074ca98c66 0x132a107ccf90a82 0x1ad47298d1d15ea 0xf5e3a8873f0eb6) (w 0xf5c2ab8ad3041d 0x12b423e84690c2a 0xc14654852307c6 0x1294319844b0376)) (q (w 0x138c5ef85870946 0x6b476d855695eb 0x105419d84690c2a 0x112c0dd8af50bf2) (w 0x128c2528bdf0c66 0x2f7c59188170b0e 0x10562c384a30952 0xbcc30c891b0e0d))) (q (q (w 0x265c0d681ef054e 0x18cc48985990b76 0xd72383c12f060a 0x1c1c44e8a2f1bf6) (w 0x1b040aa80d301aa 0x4bc0ba899f0e1a 0x21b43f3880110b6 0xc142568633094a)) (q (w 0x6b4153880281a7 0x18cc4898599132e 0x1c1c1eb820e8e0f 0x12b4319847d01a6) (w 0x17e466c40d3860a 0xf7440b84a501a6 0x6ec29183d107c6 0x2f7c20a86330896)))) (q (q (q (w 0x161c25184a509c6 0x161c25184a91646 0x1a5c43340d397be 0x1492107c959117a) (w 0x152c52343d78a5a 0x1f640ba87f2882b 0x282442a44a39022 0x1dc43108c7e8a4b)) (q (w 0xee4536884d1216 0x1c1e069880e8b0f 0x105620884150c29 0x2006412868b1045) (w 0x207440f85871025 0x21cc34686708b0f 0x1a3440f409b8136 0x246e1448cfa9007))) (q (q (w 0x1f824accb551819 0xbfa378c86d0de2 0x37123f0c3011236 0x1244590491b8a5a) (w 0x267e4118865169e 0x1862504c1d118c5 0x237c17b80090856 0x28540d681c51902)) (q (w 0x24844ac832f0656 0x25641978a4515a6 0x1c1c48d8a091242 0x241456b491b87ae) (w 0x29b44a9899e945f 0x267e1fc83fd1466 0x242c1f78411156d 0x267c4094ab78772))))))) (q (q (q (q (q (q (w 0xd2440c85fb08b2 0x286a1a4c4e30a5a 0x3a0a4cfc1d30202 0x2b5e47a8bcb00b6) (w 0x28021a4ca490691 0xd242968c0f001e 0x14b45ec43499236 0xd261a485570a4e)) (q (w 0xb2248dcb830359 0x2cfc6e24af588da 0xd261a483d70a5a 0x2114427852d0b5d) (w 0x2d5474189588b5f 0x72423b8a1a908b 0x242c79849599cd6 0x2d3e0e282b29643))) (q (q (w 0x2f661c981d10af5 0x209440e8a47103d 0x30363db88a297bf 0x30fa631c8c70359) (w 0x30fe43588910a5a 0x219a63fc3271905 0x22e262fcc5f19c6 0x317c2c38c83993e)) (q (w 0x138c1a4852d1026 0x34c2d7852d18fe 0x30fa2c3c34907ae 0x1b721a4c5870692) (w 0x16be1ad8587860a 0xf744a74c3f85ae 0x70c7514c5f87c6 0x31fe58281ad049a)))) (q (q (q (w 0x250c54c8ac9057d 0x1abc6668899106e 0x209c10787af0ece 0xc9c36e420f903e) (w 0x9bc1448c7f041e 0x112c73586190a96 0x148422284510a4e 0x84c2968b6d18be)) (q (w 0x83e383834907ae 0x16f2413c2d7142d 0x2a222dec7af0d5e 0x16f441b87db189e) (w 0x2f3c4f945bd9882 0x1abc2de885d105e 0x186413785bd8f5e 0x264c290844508a2))) (q (q (w 0x83c271880b001e 0xd242968b6d068e 0xc042d985f493e7 0x1484293836502b6) (w 0xf5c4f983271326 0x56e1a4852d0e0e 0x2c05c83bb04fd 0x4a449084cb099a)) (q (w 0x17ec182831705fe 0x280444e400b84de 0x2c1ac835b04be 0x1c3464183551882) (w 0x1adc37885bd12a6 0x202c007834714da 0x1c1c1eb80d309c6 0xd242968b6d041e))))) (q (q (q (q (w 0x3304122400b82b6 0x5cc13e88188173 0x138c47d875706ca 0x56c005800f064e) (w 0xd1c107870707ae 0x1144735400b8a5a 0x11dc3af415b888a 0x2db40ad8a911cd6)) (q (w 0x14b4005828f0692 0x228a005c707041e 0x2e12107c4df1e02 0x2c2968be31326) (w 0x80a005c52d19b2 0xf742dd8df313de 0x2c40b420387c6 0x4c02081fe8017))) (q (q (w 0x36ec6be8319047e 0x2cc1ad8907156e 0x1cb43b9895301ce 0x24c454387170dfa) (w 0x242c34487b114da 0x152c137881d05ae 0x148c2938a950896 0x208c3f984e31326)) (q (w 0x32c44b580d31022 0x4e409852d0016 0xe4c059c8df1209 0x39c403847b001e) (w 0x241c15f8541035e 0x1c3438a814b0eae 0x9bc44a82d71116 0xc145e98d8c81a7)))) (q (q (q (w 0x112c14480d306b6 0x148c2228451152a 0x225442c82d71326 0x2c2718cb10026) (w 0x4e296896b0e0e 0x152c61f81ef1b75 0x1ec430a87170ee6 0x34e48584110d12)) (q (w 0x2034296801319b1 0x2ccc5f28af08027 0x14b400580130aae 0x3322009c52d19b2) (w 0x1ee20ffc00b0a5a 0x209a11fc7f302f2 0x226445f87110372 0x9fe16b840111b6))) (q (q (w 0x2fe40054319994e 0x23bc3da847a8693 0x241c15f81af01ce 0xb5c2d7870d0296) (w 0x112c1378c370426 0x317c2918445152a 0x207a0a5cbe50016 0x25ac0a5880b0632)) (q (w 0x1c1c4098349087e 0x32c4296801303fe 0xd2465d414b8a5a 0x4c0a5885b10aa) (w 0x3c5444e40138a5a 0x9fc40f414b9142 0x10a0ffcc37087e 0x17240d682051ab6)))))) (q (q (q (q (q (w 0x2f64704858d0b2a 0x10e199884503a2 0x52e5b48ceb0295 0x2ca43a8876f02b1) (w 0xee424d883d0a82 0x20dc41d87db0802 0x1bc40a58835107e 0xccc021880b001e)) (q (w 0x37340d6414b92d6 0x155c59a8d1104ff 0x1adc31088e68633 0x250c44e88bf01a6) (w 0x25ac445889b1142 0x11ec2088b2081a7 0xe2c21d84ab01f6 0x25ac18c80d31a2e))) (q (q (w 0x2c8c0a58813108a 0x4c005851b0666 0x1f6a069c4e30e0e 0x11f424d847b01f6) (w 0x20ec4858a330822 0x34c41a883f106e 0x25ac422838b1026 0x4c28d83331646)) (q (w 0x34e271800b0e0e 0x25ac48587410b79 0x1bc42ab881d102e 0x52c069880b001e) (w 0x1c1c591851b09c6 0x6b2069c00b0026 0x155c78f8b351cda 0xccc42280430112)))) (q (q (q (w 0x52e0c188188087 0x34c6168043001e 0x4c3838b230a36 0xccc6f040438016) (w 0x2cd42ca81ac81a7 0xc661c485551192 0x52c4098bf903fd 0x34c405800f0632)) (q (w 0x146c4b5804311ee 0x2c00987071646 0x35e440e40139022 0x1c1c6b180128087) (w 0x112c5f040138016 0x155c2c98e4c81a7 0x199423486150297 0x6ec1968331035a))) (q (q (w 0x1c1c296863301a6 0x2452069c00b0026 0xbdc33281ff88d2 0x148c33f83dd0b76) (w 0x359c29686330376 0x4c319870701a6 0xccc77440d38016 0x2c383801301a6)) (q (w 0x2f2c54588f48027 0x34e5cf8a5b142a 0x73c5208a291435 0x2ddc33e89588377) (w 0x51a18cc28f1292 0xc64517875f01fe 0xf8c4cf81bb1a42 0x3fe0ad852d0a46))))) (q (q (q (q (w 0x2c07f855701a5 0x2b5a069c0130e0e 0x34c07fc3331be6 0x34e009800b0e0e) (w 0x4c0ad82030a45 0x34c38380ff0a5a 0x1bb2069c0130016 0x18cc1478e6b15ea)) (q (w 0x2c00980d30e0e 0x4e4fd88768017 0x37d2069c79d0599 0x93c40541bb9c8a) (w 0xc6603d807d0407 0x155a1a4c4b90ccd 0x282c2fa85cf1d2a 0xe2e5dc880c86ab))) (q (q (w 0x12941aa852b1485 0xd5432f85f686ab 0x2e4474b837286ab 0x290c31b81ac87af) (w 0x155c55981ac887f 0x14b42958b83087e 0xd561aa83d71762 0x19921ebc6371235)) (q (w 0xd561aa84af0c6a 0x115c30d80bf01c1 0xd561aa8820887f 0x1992291c02103b1) (w 0x186e15785bd8a8e 0x19fe1268c79049d 0x1c8c40d83810d55 0x119c23e83a1171e)))) (q (q (q (w 0x203416480e708c6 0x18c03280d504de 0x3440aa82f113d2 0x1b1435a86f302ae) (w 0xc4c61887490e86 0x203c20b8e5309e6 0x1ee43f988250fb2 0x64c0b985f9102e)) (q (w 0x14ac1aa819b0332 0x2052031c52d102a 0xc8c46a40658a5a 0xb1c6fb8105035a) (w 0x25143e98dd50592 0x17ec3e98f4881a3 0x17d2031c06306aa 0x200c41240d59a9a))) (q (q (w 0xe062b1846682af 0x158e1098ddb0b7d 0x1c8a362c4050fa1 0x25e2249c4930932) (w 0x1b8c33244999cba 0x3414104855a8de3 0x387a383ca09049a 0x1bc0cf42838506)) (q (w 0x14d46154715814e 0xc00381048e83 0x1c5638a80aa8edf 0x1e760e4858f1689) (w 0x2c2a27bc6e509ed 0x1c6d247b58766 0x5a408d80ac8fa3 0xeb401e411b80e2)))))))) (q (q (q (q (q (q (w 0x1f6e3ac88928fa7 0x3afa3c0c6970f01 0xc7472e4803832e 0x209e24d8540900f) (w 0x24a241fc3f504a1 0x16ea43bc5431e72 0x302442c44d989b2 0x236e11980ac917f)) (q (w 0x37ba473c0851e3d 0x86442d48f7851a 0x34bc5aa856292b3 0x300a2b1c52f0a56) (w 0xc24233496b9242 0xc2635786f30586 0x30824cfcb850ccd 0x15224f7cbb10a86))) (q (q (w 0x3bc448949f382e6 0x27ee20b84ce9227 0x304a50aca371045 0x285250bc1ad1416) (w 0x1a5e4088697046a 0x35da517c7830359 0x3dbc6888a2f0a86 0x1a5c48f881112b6)) (q (w 0x1a1c65c89288d2f 0x176c4f78a16945f 0x256c34b8a2f0bb2 0x1a6c40f8811123e) (w 0x204434888251022 0xf761ee83c88d2f 0x202a48fcd110359 0x3bc417495b8e0a)))) (q (q (q (w 0x88c1794a178fbe 0x31045e742238456 0x28be20b84ca8457 0x2e8a545c41708cd) (w 0x2bbc4084a91882e 0x2ade0e08d509567 0x3042564c19b06d1 0x14ac2978b4d0a26)) (q (w 0x2dd2578c5550a5a 0x1dfa57ac929006a 0x91a3bfc54908fa 0x20ca590c1af1982) (w 0x14bc409483389e6 0x278c2188ae2968b 0x31bc2b180591c32 0x14ac2978555188e))) (q (q (w 0x7bc63745638426 0x2d362798e2a95c7 0x15da5b6c209049d 0x119a5dcc1af0a96) (w 0x1bf43444bcf8e76 0x2f86537867297a7 0x23ea5f1c3311969 0x305c5054c038d2e)) (q (w 0x2502608c6650a86 0x28924a0c28f1c2e 0x286c4568829035e 0x81469b8dbd1b76) (w 0xbf42a2851b03de 0xcc45bb8dcf0d0e 0xa3c6808b450a56 0x1d143b987490dca))))) (q (q (q (q (w 0x1262414c54b104a 0x138c5a44adb95b6 0x20941988dcf0d0e 0x3404094852f1052) (w 0x97c5774829851e 0x20a459e8eaa982f 0x14ac1478d011a8e 0x1eec65148298a5a)) (q (w 0x30ae70b8d009843 0x254c53689450d2d 0x22ec1dc8417099e 0x2d1429688891166) (w 0x1a1a459cd010252 0xcc45bb8dcf1c0e 0x20a42958c2b1166 0x22ce29588171a02))) (q (q (w 0x22ee29789a71a6d 0x105c3c389cf10c9 0x1a5c40a882114da 0xcc44e7c26f134f) (w 0x22cc297852b0a5a 0x6ac3348d471052 0x269c6a34829834e 0x14ac459c3311176)) (q (w 0x18624d3c52f0a5a 0x24a615c2af054e 0x30de4c581c111be 0x1ea261fce911eb1) (w 0x10743334c4f8d2e 0xac055441d8596 0x28443d84c798112 0x150c72f8a4c9423)))) (q (q (q (w 0x320e28c8e5e98ff 0x47a64fc4e90a81 0x35c0b4401f803e 0x329e34b8a329947) (w 0x12fa654c45301c9 0x1dcc3d84cb5801e 0x170c3468be09977 0x32c26e842e8b87)) (q (w 0x10c417f861f15ba 0xe2c5434be18512 0x93c291824c998b 0x33265c586ec8a47) (w 0xaf260bc69b182d 0x16ba5e9c26f17a6 0x15bc3334ccd8426 0x18fc57a8ea099c7))) (q (q (w 0x2bd60cb8c130cca 0x2a32129c1d104a5 0x1c2c2fb4ce7860a 0x33e616d88d28e17) (w 0x33ee74a8c25171d 0xa243f08d390c31 0x284204bc0970352 0x2cf426b47e18772)) (q (w 0x155a26bc2ff0c3e 0x133a508c2fd0426 0x207441084170772 0x160a690c813102e) (w 0x986123824904c2 0x160e23f84850e45 0x380a527c797149d 0x302441a4d3787fe)))))) (q (q (q (q (q (w 0x5e41858c4e9a73 0xc343d24179869e 0x35863118a78989f 0x31ba6b2c3690d2d) (w 0xc843524d678aaa 0x123c469431f863e 0x1d9c23e853e8643 0xdec2a687af14e2)) (q (w 0x35de34b8a6c8a7f 0x205a2d8ccbb0b61 0x1a5c5594cbb9816 0x20dc4a182be9567) (w 0x250e1b189429af3 0x90a541c2771505 0x107c1224d8384be 0x1a3447d42458dca))) (q (q (w 0x11943598e3e883f 0x16fa359c48f01de 0x1e26c6c3c5042a 0x2ac056804d809a) (w 0x3696224816e9b33 0x93a6d4c1470601 0x29545d04dab8426 0x2bc3554dad8d0a)) (q (w 0x32042ac8d2e815f 0x36ac109808d010a 0x192e064864a9b7f 0x47409083ad140d) (w 0x48c0508120875b 0x281e09c81668143 0x12de25884b70705 0x2b26e1c5b507ed)))) (q (q (q (w 0x3a640824dc9832a 0x14b408244a5894a 0xdbc1d58f5a9b97 0xa041478c270b3e) (w 0x376e16288de9bb3 0x32d62388e0f1969 0x252a6f1c3b90b61 0x1a6440c4def9e16)) (q (w 0x202c6af8df5903e 0xeac0f64df98bf2 0x1c566b187149bf7 0x134c42383870a6d) (w 0x33041228688870f 0x2ea40f78be50a66 0x35ea1c3c3870602 0x374c423cd770f0e))) (q (q (w 0x3c6c0b881470a66 0xe1e1c38687046e 0x1a5c0d1880b1706 0x344c1988715128a) (w 0x15643108dfb035a 0xeac2bc8663184e 0x3674162828f04de 0x37bc01380190202)) (q (w 0x252c07c836f01c6 0x202a5f2c281051a 0x251434b81a3070e 0x156468983310e2a) (w 0x16742cb8591035a 0x199433386211c26 0x3674147826f17ca 0x38c6f780190202))))) (q (q (q (q (w 0xa344a580f906de 0x344c45943878502 0x165c2c881ad0ab2 0x19943338e130b3a) (w 0xe1c505852b0a5e 0xa3c137836d06de 0xe1e4a581010502 0x1c565cd8f7d134d)) (q (w 0x205440d853f1039 0x2a9429fc6971042 0xacc2ac48b38ab6 0x174c34382f70b72) (w 0x22cc608863f06e6 0x1c540d68b451ac6 0x39c140826f1252 0xa3c0138101058a))) (q (q (w 0x2e63dd80b88567 0x644709837100f1 0x2e405580a70b7a 0x31bc34481ef0dca) (w 0x69c2c985990ab2 0xa3c613852b0a5e 0x22ce40586970502 0x20544108a91102d)) (q (w 0x1a5c2de8621134f 0x6b41068c6f0a96 0x367408080191166 0xa041c382b30a56) (w 0x14bc6f7894b051e 0x33ec5a2885f0156 0x6b41068c6f0ab2 0xacc6ce80191166)))) (w 0x14ac1408def070e 0x22ce147894b0a5e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(5,1094496220117393614),(6,103375480398456633684475911),(7,15033811097),(8,1824007880823758854),(9,9298276038911934242894),(10,846849518089030855946956030024),(15,65287897906425678936473735),(33,128657490829387),(34,3062420740409147867142),(36,16309379303),(38,918828892453724301),(49,1121528813467476129),(50,1843286),(52,8707921672960839467182),(54,9003105606937009897652),(65,9298212975316300472413),(67,139104933027954),(69,113809252556943),(74,113261375783055),(75,604188189569231917139658973359),(77,940906974040069923420387377230),(80,7969682573058819367055),(81,4361151392161684775602951422091400),(87,224859992965126),(88,126455515504777),(89,8965959891371196465286),(90,6368958884011645846577117779017768),(92,91282754745906969293742122),(104,616567288468500581928517689496),(105,7932924208295196278922),(106,132503232143528),(116,41875144472763757057525538908229812372),(127,1139544308938367133),(138,1094501715594895529),(140,16980582641),(141,544759209075167147071636709521),(149,13651113095330943262770),(154,601709892007956818701038461081),(155,109411734719758510718410799),(159,8670956099179688108171),(164,119859250954395),(165,9335174031210616479913),(171,16913399937),(172,109417121750045719400374346),(173,1094496219781619895),(174,9335110971468507898056),(175,851266650967752840),(176,7969898756286629200020),(187,85772108308513),(188,292766414593564689),(189,123155772473377),(192,123155504037921),(193,83569393803297),(194,626471413319574997075018350763),(197,76473745668175471400419480),(210,222104838832168),(216,9335169527061367193779),(217,31131758528153741401669642),(219,16107921505),(221,842273747377684630),(223,10847144907794660253719),(239,35364179619045444489150503),(249,136905507012789),(255,9335174031209475530930),(256,32038452888361113923944458),(257,11409670190),(263,138554573062273),(268,824229107063062575),(269,9298140877039728304144),(273,1414190210337841178),(275,47189460052423139313180927008348282906),(277,1116998272919207993),(286,316946805790539677252192567325),(287,85771571175457),(288,102816619348082),(290,15975961310911032279054),(297,1040445325121503367),(299,990912328102002771),(301,16174784685),(304,747788327911460538984306098190),(306,1842034374364004401),(308,1139544860908855464),(317,14352084835742194417670),(318,7140022271288023457899419850735648),(319,132504641503404),(321,118209782390931),(331,707145415577936006),(332,1103514962096447634),(335,16711065689),(336,13651108582384393183282),(337,73450914529229594131062918),(345,5132066191872893629861676883042439),(347,74962367014719950362878150),(360,36573105438660073663946796),(364,824257699600760999),(374,37783101309053563839307835),(388,1042415336882693115867868577814),(394,111829881506892948957519927),(396,93463790100495),(399,1747465378990456861),(400,4722911482202070384665),(419,138555109933185),(420,136904768757913),(424,1121528812863389868),(426,136905372737650),(427,2596457949340253374254621141884954),(437,220457719136328),(448,103366958052234175973744662),(449,76473708765686172778922184),(451,75263048704402045011157130),(453,117659959230487),(454,8892398125847945208020),(455,4722884455657577693222),(460,8486434630093356777606),(468,905332936777318548),(470,8154379702874804502676),(478,134702725243034),(485,15839379553),(489,576514084724908058),(491,9187582064222900224168),(492,1080977172481572918),(494,995415378242396298),(495,1139543762806513837),(502,16912490593),(504,60150922525369571753476231),(515,16913268865),(516,127556637737062),(518,1053955572166901857),(519,8855419025870922981469),(522,7342836464707931695615793362001999),(526,75264192524144450668519590),(527,28723617905),(528,846853145309220565352855535686),(531,465519862336850895076083253388),(536,133605830926517),(540,1094498968963309715),(541,614090802635468669987398058016),(543,40546383056589018126502645403584004248),(551,108202698242195238399959087),(566,119861331779735),(569,119310837670039),(585,1837521980254421017),(587,113643491624268673533354039),(588,792351447360810974627047637024),(591,132503433453718),(593,105563586494497),(594,75264635295547859691257990),(595,106113073422369),(603,76473708765686172778963097),(611,968389929100058772),(619,601707171555927807610074914994),(620,71335294322376649089564828),(623,138554572284001),(624,113262382653537),(635,15975704609030874193934),(637,9150404786065225777184),(639,29017651170518961222123548),(641,123709890977992),(642,113643749955257344492765209),(645,76171182126839190646915119),(646,1121524415823724641),(647,121510733349021),(657,1035927981598785704),(658,1080977173152661568),(659,133605831188693),(660,1135028616763613340),(671,616567288210318234035828678678),(687,65289927314005407328051336),(689,8966176092743968186543),(694,134702188167317),(705,1837521980254511180),(706,1121523315976626345),(707,102816082640957),(708,891425031574052344718489616454),(717,15838486607),(723,100615582834826),(724,63145347830456800377835441619514777626),(727,792338148881836467957459779616),(728,576519582752784426),(734,136905574064289),(737,563013732679901244),(739,37783101318056363772248104),(740,9335147007963584495797),(741,12953550881),(747,1058458625931321514),(754,76171477306278366437277864),(758,38690090848689112069111840),(764,139104932995265),(766,9335174024610325127337),(774,9298239962829606625341),(777,9187573052623585460403),(781,1121520014958436513),(782,954862089062776981),(790,297140974715081595626671513649),(801,1121531011081502901),(802,1139545409590984885),(803,9335169527061702738093),(805,981883135527706767),(809,100617260572810),(814,869293695404605597),(822,8670811988391068262553),(831,1049465169229766826),(836,3539072),(843,1572993),(847,213856219643910),(848,75263601827462591728287792),(849,216055242899462),(850,213308745809960),(851,136349643120727),(852,222652312666118),(853,224851335921670),(854,224853617901608),(855,3449143),(856,299615645646426766220542205984),(857,299616249334424700353090347033),(858,3547451),(859,3383424),(860,12282150963),(861,1098993770350174322),(862,8043627195683929735324),(863,76170591646365303897948316),(865,3514653),(866,1089950282312196175),(867,3318049),(868,3350817),(869,33851841631294956146851856),(870,8043627195683594010770),(871,3187043),(872,213310893555784),(873,3187015),(874,846779546028261515),(876,1116976276981891161),(877,8560329705972183711912),(878,103366643802282),(879,316932297315451575566866890784),(880,8855473044873370263623),(881,134702456807590),(882,3547439),(883,139104932790485),(885,34456378341592113233592338),(886,139104933011672),(887,138544975421531),(888,1121515066753458342),(889,3449175),(890,2332704912893443004169322554933273),(891,11843386224801097678908),(892,103916399558813),(893,83571004678233),(894,3547447),(895,3383611),(896,3416379),(898,32644945066126123295170586),(899,599232802376341099175820443793),(900,1135043459431538720),(901,136355616710823),(903,1089975026156232870),(906,76473487328187845711339570),(907,3547457),(908,218258695880776),(909,195168951697480),(910,16175046873),(911,131954348662863),(912,222656742391880),(913,224306009833544),(914,113255738163278),(916,11806479192865622130736),(917,9298275989428407902297),(918,3481935),(919,3514703),(920,186372858675272),(921,1134992874514653270),(922,9187577560622870315189),(924,963870386218524806),(925,3514711),(926,134704335896755),(927,3383643),(928,69521204589670402100715667),(931,3514715),(934,136904768675993),(935,1090000867430719627),(938,8486339991271142645818),(939,3514721),(940,563003285842886688),(942,1824024375511933004),(943,133603213631638),(945,37783396502000237560561704),(946,3383655),(947,3449191),(948,3481959),(950,1103480874954039442),(951,117657945956491),(952,3416427),(953,3481963),(954,626472924476808986263375126680),(955,117657945514073),(956,65894353330339971014918343),(958,579421832480597857292998754439),(959,5132006769239407813601146998415408),(960,76472675203001665288863776),(961,139104060407989),(962,9298122867041077305433),(963,3416435),(964,3449203),(969,1058470171944280203),(970,76171477306278366437540040),(972,316949224343182217754622492704),(973,16107815056),(974,8892371075658583056529),(975,11585118278274758623261),(976,9150148063845780029465),(978,576529479028670524),(979,139101174210713),(980,576496490458251296),(981,1974377),(982,623993417178057513059625566343),(983,3440768),(984,3473536),(985,38689869442725882091987023),(986,9298240006267967610955),(987,8855491120847081283680),(989,1080969473349263407),(990,9150404794861318774800),(991,2596455474971368998528150712025120),(992,12953428125),(993,106114483200145),(996,788217906257338507),(997,1035907086716551247),(998,76171182140359338062487722),(999,131955220938849),(1000,11745321099),(1001,977373488317800582),(1002,9335174031211019157671),(1003,8265123232005697019962),(1005,73148055430113834528604192),(1006,7896044216647773003834),(1008,4722852930459380867114),(1009,8929233021562488823895),(1015,1080977170467921944),(1020,41875712484228388054385379021802930240),(1021,869295341987176495),(1022,100617461899411),(1023,1135026963334570077),(1024,16913465473),(1025,1013430876128878737),(1027,792320315381066004991593152541),(1028,1134992874514653275),(1043,106390195037559124419411993),(1044,626470204061668938827334869165),(1045,1080959577744744497),(1046,9150639005139001606187),(1049,8965694149300729634845),(1055,113812809572518),(1058,8965964399368870273158),(1059,73148646198845036336930866),(1062,4722929496602325114972),(1064,8855401009271242760281),(1071,16107307087),(1074,8634058124473125273682),(1083,1139547610023698601),(1087,130302598029450),(1107,8929260079443331440723),(1108,9150620988537844391975),(1109,76171514163677235107340367),(1113,5050901891136891809613011349594250),(1117,1139542662221144251),(1119,846816880412436791966988501014),(1120,562985690770702365),(1121,138554573168781),(1122,3449209),(1123,102815948316811),(1124,1094503917638443206),(1125,119311441690777),(1126,7084252354570109820987),(1127,13872496542763753201752),(1128,16980123821),(1129,576527280542253112),(1130,103366643605651),(1131,1135044011537260713),(1132,16107307105),(1133,851275448067432584),(1134,3099395317540793450536),(1135,11745411211),(1136,73448995856160250357997706),(1137,3088512),(1138,544999334170386520),(1139,842269349196734603),(1140,9150666051479267770566),(1141,1058448729051619497),(1142,8707854111270720045196),(1143,1058448728514674830),(1144,100617059221639),(1145,100617059246215),(1146,1094478076094898346),(1147,842273747041968275),(1148,126457662332999),(1149,3506304),(1150,8855301932278463569979),(1151,129204092354606),(1152,12282380311),(1153,563013731606028348),(1154,1094477525801844870),(1155,11437526296992653131814),(1156,1135039062526771324),(1157,4722848418613416312911),(1158,76171477315285562806427817),(1159,316950433453541330714326736956),(1160,139104596893867),(1161,9335137998014074421417),(1162,1139547611231568050),(1163,851266649557827642),(1164,3121505),(1165,1121528812594954408),(1166,2892097),(1167,139104395624616),(1168,102814874558598),(1169,316941969902793790644325449754),(1170,14020088509750865256508),(1171,3121499),(1172,139103322218696),(1173,1139516820677787808),(1174,127005875364010),(1175,316932297315451575566598406158),(1176,544971292731113504),(1177,810744151469572235),(1178,1040432131183337622),(1179,139103053766856),(1180,136345952133207),(1181,136354474958935),(1182,3416445),(1183,136905573982361),(1184,1094477526070419594),(1185,9150593970242776203321),(1186,12953542829),(1187,1121529912374952103),(1188,103366643826827),(1189,842273747645841542),(1190,74962256293718160435437736),(1191,1062978718233223343),(1192,1094504467595583658),(1193,3416411),(1194,2842967),(1195,76473745663672971553325268),(1196,8265006136764238659631),(1197,52592258131882136448753690),(1198,1139547611231748312),(1199,128108138078310),(1200,626464157735231702525732356240),(1201,16644833409),(1202,136355549806721),(1203,16980517069),(1204,119854485659731),(1205,8966176069101917806726),(1206,1085494517078286505),(1207,15101075609),(1208,103916131229862),(1209,1044962120432017583),(1210,1040432130981970062),(1211,1134992872366907451),(1212,15503646766),(1213,13208413754460270542886),(1214,128650578813027),(1215,133056611278947),(1216,8634085096041432768608),(1217,116560246309013),(1218,66196252509633430609363084),(1219,102816082436235),(1220,16174620839),(1221,100617059377294),(1222,102816619372691),(1223,73450914551752541345202310),(1224,3481969),(1225,16175046861),(1226,1135030266030686301),(1227,129206173802669),(1228,1085459878837821574),(1229,9298167937122211668057),(1230,113647513122576329358581816),(1231,136904768676044),(1232,1089973376687399081),(1233,1974381),(1234,1933424),(1235,8929206034050524807266),(1236,4722911480553876947000),(1237,136904701575369),(1238,124524082079556089770410013),(1239,3431472739662302363654),(1240,4722888963654446407730),(1241,13872496542762679066649),(1242,138555109056627),(1243,54407565543407564495143048),(1244,50780788071051228687237254),(1245,15200693613227128782880),(1246,111830250545370408986271794),(1247,1116998270905163831),(1248,15772475506),(1249,14020088512500852293692),(1250,108202661326189092844003375),(1251,124258908258418),(1252,129207784136843),(1253,4722659247634904252433),(1254,129207784038539),(1255,42041744289243880923686770095649349723),(1256,96718677547955175890878481),(1257,930969599633454664084024131609),(1258,1139544862318485724),(1259,1053944579131539622),(1260,105561236906039),(1261,9187577560622870315190),(1262,1117027414004408500),(1263,136353804386393),(1264,13208620921142909927527),(1265,103915594293390),(1266,9335169527061367455956),(1267,1139544860908855477),(1268,11585073225236054728730),(1269,109411771653779054783848495),(1270,119857236893723),(1271,1139547611097473193),(1272,132506990731465),(1273,123709823844385),(1274,1080949682140356636),(1275,129204361502859),(1276,1612416766616289350),(1277,12765664862997775466522),(1278,1139544860908855483),(1279,779210707002597512),(1280,105563317608481),(1281,14020088508102268911676),(1282,83568722632727),(1283,56826413324833400558870668),(1284,127005338247303),(1285,136904298930380),(1286,930969599781064652067789275161),(1287,136904768684149),(1288,8486524694388450672815),(1289,17833685210871661313736710),(1290,139104395559032),(1291,7084369463005371957271),(1292,1080983767000760399),(1293,1094477526070509718),(1294,1094477526070542490),(1295,869297544030929050),(1296,139104060383445),(1297,954875282531164297),(1298,11142698173774585741350),(1299,977398780709625990),(1300,118209782145162),(1301,1094498968359362743),(1302,9334894775043940892811),(1303,12765664863547799822362),(1304,563016481593032760),(1305,576514084792107040),(1306,576511335945879578),(1307,139104932995244),(1308,1094477526070583465),(1309,27506161805062804009533446),(1310,1099011915513651410),(1311,132503836197032),(1312,9335146978823103701131),(1313,9003105606939157643476),(1314,1135037413930541228),(1315,109412398870107956041179215),(1316,16712081639),(1317,309517654397557380915957006361),(1318,123709622419609),(1319,15201202550773226414105),(1320,73448995856160252103032966),(1321,1085495068109471917),(1322,134702725243050),(1323,7379454322192350847116),(1324,12765709902292852490266),(1325,1099011914909311159),(1326,34760233285634986286137366),(1327,136905372819636),(1328,6936818045460759527558),(1329,119857237680263),(1330,594257162502703872842423197728),(1331,1085494518957400233),(1332,1837521979918901324),(1333,5792966772361025167496),(1334,3408000),(1335,3121280),(1336,4722830402015615115286),(1337,4722929486155286315037),(1338,8670987639222433071242),(1339,569517707998579937309006938246),(1340,576529479565672540),(1341,100616656593031),(1342,8633923006042299809964),(1343,106115422724249),(1344,576493741612089370),(1345,4722884429266077171738),(1346,9298262516566905512115),(1347,576491542320398358),(1348,436899747295928345),(1349,12618090910408099020822),(1350,123708011675801),(1351,128104850071694),(1352,4722888963654916202583),(1353,1035928531555958952),(1354,1139544310817661106),(1355,576527279736946744),(1356,13208413754460270772294),(1357,1139543211641249949),(1358,1013430876934512793),(1359,14161469587),(1360,129207784259659),(1361,136904701575337),(1363,1121529913046130869),(1364,73450914556265487358607560),(1365,8560329705974331457736),(1366,1040455772629491847),(1367,56825306493165181198278796),(1368,129207784546474),(1369,105556874756128),(1370,1139547611231781084),(1371,12282355881),(1372,76171514204273412018700455),(1373,601707170301409581416318337171),(1374,1121529911972389045),(1375,8043645170493577388096),(1376,9298276039463033012434),(1377,13208954254035520340038),(1378,8707921672962785788108),(1379,1139544312227045589),(1380,15101075601),(1381,7084391982655930638369),(1382,1139544861915750605),(1383,1085497268071989420),(1384,13873000952519625441368),(1385,136905372827879),(1386,12282380423),(1387,8965964399369407144070),(1388,4543794599349140874029354768793736),(1389,69822218167598691608133664),(1390,133605831123122),(1391,9335151511563212128460),(1392,1842040971433844776),(1393,8670987648019867975723),(1394,9187573055923462873301),(1395,26297235985448724523532298),(1396,111829881547431942942285874),(1397,41875712506513726834234108301695213647),(1398,134706416558269),(1399,576496490189815840),(1400,9335147005214604402909),(1401,133602609111123),(1402,76473745582602676541268113),(1403,8634098642579275219111),(1404,9187577554025263325362),(1405,1139540462862344379),(1406,113643749955257344492838937),(1407,100617059385513),(1408,576496490458316832),(1409,7708172398800220013494626989596701),(1410,16175161517),(1411,129207783759947),(1412,1139544860908806301),(1413,9298240006267967611082),(1414,76171292834334579537576138),(1415,96218677207186),(1416,225331384385924658206408327174),(1417,1666466560019808338),(1418,138546317598781),(1419,106115422855328),(1420,16711876725),(1421,1139543212648267957),(1422,3039579),(1423,8707921672962987213006),(1424,11142761253862692487215),(1425,139103053611165),(1426,9335169527061367455961),(1427,16175128745),(1428,1085494518957662409),(1429,139101174235293),(1430,1121523315976626377),(1431,76171477315286115515269330),(1432,1094504467595583690),(1433,1139544311555875029),(1434,1139544311555645621),(1435,139102986346675),(1436,106115489833105),(1437,1085496717980950733),(1438,133605830647955),(1439,12953297041),(1440,316950433269001832383797231648),(1441,4464548965583463874585),(1442,1843278),(1443,8670960626972128403595),(1444,12766200854575686836250),(1445,127008761258150),(1446,8458366497383761163933457907425306),(1447,1121523314097250473),(1448,8929066404872709161106),(1449,1139543212648243404),(1450,846779546028187787),(1451,1058449279075721355),(1452,118207768879242),(1453,96718677800186443045756969),(1454,562985691509030944),(1455,106115422748829),(1456,12618036865563303231567),(1457,4612208489316584267835),(1458,76171182131347189529133243),(1459,1139539910891774106),(1460,16175128777),(1461,9335169527061703000269),(1462,129204361732238),(1463,626470808782878217314353496270),(1464,133603213631654),(1465,133603213631527),(1466,65289816489413132611166344),(1467,9334894773395344654475),(1468,1139544862318362829),(1469,113811735830663),(1470,842270998598467723),(1471,9187564045425740357849),(1472,1085496717980852429),(1473,136905372631213),(1474,136903762043084),(1475,1121523315976511686),(1476,8560329705974532849870),(1477,136903761952921),(1478,1094498968694833299),(1479,136905372786904),(1480,136905372664009),(1481,1139539913106604205),(1482,1139541013624946888),(1483,96718788498638895130804256),(1484,11806479192865622065184),(1485,1139539913106481325),(1486,1139547609687875765),(1487,1094498968694874259),(1488,8929070911221921120426),(1489,576524531696156754),(1490,1049465170840576134),(1491,114859759342597481028821024),(1492,6899861494274374975636),(1493,111611974123661),(1494,1121523315305250988),(1495,1139539913106366621),(1496,136905372663977),(1497,111225898279994892218802223),(1498,623997044361407791259610415304),(1499,8080516175280025903165),(1500,127558851780647),(1501,123154966519841),(1502,114852565058373786924490781),(1503,576524531696025650),(1504,136905506881717),(1505,1139539913106628796),(1506,1094498969097773234),(1507,9335174031210750632136),(1508,139104597278893),(1509,1094478076094898330),(1510,1121529911972421813),(1511,1932092074401251350),(1512,6383294111765278867592),(1513,806214705802043430),(1514,16711065705),(1515,1058462474557808840),(1516,1040455773166362759),(1517,4722830383870988599310),(1518,932325396946477190),(1519,109417084915129649931706447),(1520,1094498968627798197),(1521,1139531665762640045),(1523,779210707002597518),(1524,1121523315976298665),(1525,121510599155912),(1526,1121529913046376658),(1527,1121529913046393045),(1528,1117015867454570701),(1529,132506990731433),(1530,1094477525197996179),(1531,1099011913835520147),(1532,16980517099),(1533,106115020071065),(1534,9150666051479267909830),(1535,7969808679346547925128),(1536,1121523315976560841),(1537,3506368),(1538,626472622208523650349258932396),(1539,1062978718233125037),(1540,12618090910408166268950),(1541,12618090910408166268998),(1542,9298240005718076661856),(1543,1761376),(1544,1139547611298881761),(1545,139104932790453),(1546,1139547609687883957),(1547,508942495779250208),(1548,1139544311153000629),(1549,1139544312226742453),(1550,576493741612023834),(1551,1085495068377907400),(1552,72542633375190773190180902),(1553,76171514204262965718818976),(1554,1135041812513890484),(1555,1135044011537268916),(1556,136904768463029),(1557,133604757184693),(1558,123158188392481),(1559,34155733450805529318686769),(1560,12765561280206010277917),(1561,114857140314786375599358012),(1562,74962367014719950362837190),(1563,7600882813318754074758),(1564,8375664078813198925959),(1565,1062978718233125003),(1566,1080977172481187894),(1567,103366643867826),(1568,1116992773347090489),(1569,1058448728716075162),(1570,309519165923766794971609792538),(1571,1094503917571096746),(1572,837769598330101899),(1573,114852675792881974466011165),(1574,11745214507),(1575,4722929492202868973627),(1576,11806479223652350337056),(1577,562985691509047338),(1578,1747432393037717551),(1579,123709890822301),(1580,96718788228419618550841369),(1581,1819489987075645487),(1582,102816485294234),(1583,1058467422225785007),(1584,133605831155925),(1585,842272097640358027),(1586,113811198918795),(1587,1094503917571219669),(1588,981904030141407378),(1589,131957099831405),(1590,1044962122311000233),(1591,8670987648019868237962),(1592,1094478076094660755),(1593,76472675500278829288685715),(1594,8117414157133615882380),(1595,1049426684309282956),(1596,788217905988903047),(1597,1085496717980573866),(1598,1121529913046163637),(1599,557138607807800470738551603345),(1600,127005338452137),(1601,68009641239055374371422353),(1602,134702188298408),(1603,123158255870139),(1604,544755278406032920444406988938),(1605,96218677100583),(1606,74961998034765641493454996),(1607,16107962512),(1608,98416425255046),(1609,8966135548799832473746),(1610,1080987069696835680),(1611,127005875363990),(1612,8523413684433464967302),(1613,96718788228419618215272465),(1614,69823804979450584575099014),(1615,106390195055573522862243872),(1616,111829918476942290041921591),(1617,66496823744058005826723980),(1618,11437499272096421175334),(1619,864744460943818784),(1620,995394484165582994),(1621,76171182131347188388020378),(1622,127008760782983),(1623,4722659249284238802973),(1624,123158188490785),(1625,15385638513042443165722),(1626,616559731612153773378461909126),(1627,108208048433055081740124230),(1628,136905372827849),(1629,12618554794363924963398),(1630,8634004038394227417114),(1631,131956429406352),(1632,113259361722383),(1633,1008925627905581208),(1634,64684246648843006986608690),(1635,65289927079803932852248712),(1636,1139547611231518873),(1637,76170370280882236046180384),(1638,792352656434416219274722344992),(1639,8264843975289668640829),(1640,923325895078453384),(1641,1080987069697146934),(1642,13577884572536791695408),(1643,16107962447),(1644,16107962574),(1645,127007485976711),(1646,127008761045127),(1647,1040455770481770634),(1648,12953264273),(1649,1121523316043743399),(1650,16107815009),(1651,123708011388989),(1652,105563586043937),(1653,16106922063),(1654,1080994218401956011),(1655,103366643802285),(1656,846779546363879592),(1657,968374537145409671),(1658,9335169527061300076717),(1659,96718788444595699669467183),(1660,4722911482202137485337),(1661,9298280542513911357620),(1662,824256600088977543),(1663,16174653611),(1664,102816283992218),(1665,109420848037343917704527946),(1666,8523413693231168536710),(1667,1094503917571063974),(1668,927847086019059776),(1669,123158188458017),(1670,76473487157030168680571050),(1671,995415378779332754),(1672,16980517037),(1673,1139539913509134509),(1674,1139539913509036205),(1675,1080983763846643791),(1676,9335147006313444819122),(1677,111225640025577860217970735),(1678,11585257889863274291250),(1679,981897978128900186),(1680,104581012674759272432328730),(1681,119859250946183),(1682,1139547611231781052),(1683,106115422920864),(1684,16644964481),(1685,761196308224680078),(1686,7637740269370015424657),(1687,71032730812578761746538634),(1688,1058470170803527855),(1689,76169041687463665823301664),(1690,13208904651218371756102),(1691,224307956056143),(1692,846816880043501910492797386774),(1693,123709286932626),(1694,1116971881083052111),(1695,96218610016391),(1696,842272098110029969),(1697,788210208870621318),(1698,96217066512527),(1699,1843290),(1700,123703447494685),(1701,11745288327),(1702,130304208887976),(1703,15503646895),(1704,12282355878),(1705,130304678682797),(1706,1085496717980590253),(1707,1121530463741853863),(1708,1103484724587069579),(1709,130303873360038),(1710,8892384613396641079462),(1711,1008912431685042223),(1712,4722929499351238410332),(1713,16980123835),(1714,1310849),(1715,73450914551754740368490634),(1716,73753441096000287909757084),(1717,9664471119),(1718,13825605729),(1719,16712081577),(1720,9298280542513910939817),(1721,132505715507404),(1722,1139544862318485692),(1723,3408064),(1724,767597786022758013658624049174),(1726,12765628834750780792858),(1727,1139544860908757149),(1728,9187460452737296728210),(1729,11142342363015744405542),(1730,1094503917571219657),(1731,9298276039463032750258),(1732,13208386729564038815782),(1733,16980123829),(1734,1058470171138973835),(1735,1134986279256858703),(1736,1135020365459718241),(1737,127005338443918),(1738,1067481767030939814),(1739,38690090862199362336251929),(1740,7527046289180805177480),(1741,1085496165540421798),(1742,12282093703),(1743,9187577558970112794791),(1744,106113677533263),(1745,9187577558970112794774),(1746,66498779342142890883367052),(1747,9150666051479267508390),(1748,65893393987035604089716874),(1749,129205167054990),(1750,76473487305652255388516522),(1751,1695834),(1752,824254950284607626),(1753,1121523862846480534),(1754,16376463480),(1755,9298240006267967209642),(1756,846824135148410040490903928854),(1757,13355924648408021327914),(1758,981870491076845706),(1759,73148683038287243408384145),(1760,932341339865055368),(1761,8744815150663501963406),(1762,15034073232),(1763,118209782366361),(1764,869278850453962888),(1765,1013393489176707206),(1766,16174882985),(1767,1139541010403442861),(1768,1089984369185931377),(1770,842273747646120104),(1771,1135041812513841332),(1772,623997044287575755326783643816),(1773,824257149844775051),(1774,108203325485551235583762502),(1775,113643749955257346237980728),(1776,129205234262191),(1777,4722848421911951171626),(1778,810742501195522185),(1779,1581089),(1780,16309346410),(1781,824254949345083530),(1782,6899906535768945041562),(1783,842273747646144650),(1784,102816619511955),(1785,133603213631623),(1786,16107962497),(1787,842273747176317063),(1788,9335174020762504192174),(1790,96217402065034),(1791,15033032721),(1794,103367622207080622914215958),(1797,139104932831445),(1800,9187491977930661314694),(1801,9298262511619103187123),(1802,842270998598623371),(1805,118209782145048),(1808,127005875388591),(1809,1040434330542112918),(1810,69823804974949733793865862),(1811,8389369885),(1812,563016481593065532),(1813,8458366497383761163934009743867930),(1815,2596457950851484390713205973286944),(1816,986391134476779675),(1818,4722911471757045719072),(1819,15503081578),(1820,1085437887329828924),(1822,9187451396604002271292),(1824,1139513522210095258),(1825,576504187979350030),(1826,100617059377302),(1827,846779546028318867),(1829,100617462005907),(1830,139104933011688),(1831,8486484121854260568154),(1832,8633913992245572591751),(1833,85768014356507),(1837,11437787536558037327910),(1838,96718788444595699669393440),(1842,134702725259445),(1844,123708011675793),(1845,1099011913835569335),(1846,96218609991815),(1847,1824026575072108616),(1848,1630397080600928330),(1849,981902380739748023),(1852,127005875183751),(1853,837770148085809267),(1854,222109000056931),(1855,15053088161831360036940),(1856,846779546430816403),(1858,63145794043468081231188187460934246448),(1859,13208337187768711438383),(1860,139100906021032),(1862,8523413693231168536719),(1866,136905574195431),(1867,16175161549),(1868,136905574064281),(1869,9187573052624927580329),(1870,1085496718450811092),(1872,1121520017038639257),(1874,1085496717511073962),(1876,954875281457422473),(1877,8966135553199758000274),(1879,1396207697397170198),(1882,12953297049),(1883,70730683680983610035609766),(1885,12953493683),(1887,1013430876128936089),(1888,132505379897513),(1890,136904768585881),(1891,1121528812057993369),(1893,1013430876934185105),(1894,1013430876934217881),(1895,1139547611231649980),(1896,4722884429816101527578),(1897,4612194960923368480800),(1904,76171514204273412018692263),(1906,1067481767030939687),(1909,1612380482799722566),(1910,508942496047685664),(1914,138553095626845),(1915,9298276025712023183453),(1917,1134960438518939680),(1918,1135026959375073312),(1919,917609),(1921,139101979648157),(1923,981853444753784864),(1924,9187577550176570228888),(1925,12282355847),(1927,134154512908402),(1928,1094492919233421465),(1929,4612231007314721300512),(1933,130304678666394),(1934,132503701921946),(1935,102816082665614),(1936,75264229273503114548084790),(1937,3288653839),(1938,113813010628679),(1939,73450582451812417874051225),(1940,66497856896835771717288075),(1941,4722884447410435317786),(1942,8928800643011368902682),(1944,1080992560543703119),(1946,1135020364117450849),(1957,15033966779),(1958,1049431081818857606),(1960,96218677125259),(1961,1085496717980688557),(1964,846779546565230738),(1966,71335294308865850207453340),(1972,737358),(1974,9187564043226314358990),(1977,13208954180916923195430),(1978,1139547606465912911),(1979,129756197683297),(1982,1139543211641364653),(1989,76471494642922090335502368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088121 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf242c9855916c9 0x384c4a28371035a 0x22cc06883690b7a 0x14bc295810101f2) (w 0x252c1c382b3184e 0x217a159c281051e 0x3441b48b450336 0x21bc57488689167)) (q (w 0x14fc435887510e2 0x15ec4598d770f0e 0x14ac29782b30ab6 0xb14073828f04de) (w 0x252c013810101f2 0x21be1078d5e8567 0x22ce0b983691a15 0x1a5c34c80d1103d))) (q (q (w 0x1f6440c848914e2 0xa3c08080f901ce 0xacc080881b102a 0x130c7b446999296) (w 0x18844234aa58d32 0xf341b884bf0cca 0x9bc6dc87fb07ee 0xe1c0138d9d01ce)) (q (w 0x1bcc159853701f2 0xa3c4a581010f5e 0x35ee3fd884697cb 0x181c6bd89811131) (w 0x2f9423e86650c42 0xacc13787af0f12 0x83a44ccaa5051e 0x3e434b80d11bf2)))) (q (q (q (w 0xacc6f7894b0202 0x226441040d1851e 0x1f6a068c28f01a2 0x227c44287e30a66) (w 0xc1477647db90ea 0x27f4342889110b2 0x574705863f13aa 0x13ac4fa47e3912e)) (q (w 0x1d5c0548db90a82 0x23ec0cf887f0de6 0x11f434b83330f5e 0x27544fe86850d02) (w 0x574705863f0cca 0x1f8c41285370ab2 0x22cc1c38d9d01ce 0xa3c068855901f2))) (q (q (w 0x252c0808aa50a6e 0x3d4c0d6415d8566 0x171c5d947e38b32 0x1d645d388510746) (w 0x1a2438b84e90432 0x1adc3d187b11322 0x11f421b8bb48433 0x86633487590432)) (q (w 0x105c6c183810c15 0x86443e889d10b6 0xbdc1b1881b102e 0x1e243728db703de) (w 0x1a240d381db0de6 0x1f8c1078dd90f5e 0x19a4613857d0fb6 0x9bc0688aa502ba))))) (q (q (q (q (w 0x22cc1c380e70502 0x4042ac80f90566 0x202c34c828f1296 0x2c8c0a340d19bde) (w 0x5765cd8b67126e 0x9bc40a8a5d1041 0xc144814219851e 0x35da1c0c1290602)) (q (w 0xfdc1d98a5912a6 0xe063c287fb0702 0xe0444f8a9110f9 0x86423e86650c42) (w 0x39c1478537102e 0x202c01381011b3a 0x3362080c20f01f2 0x8340ae81010a66))) (q (q (w 0x152c2ad81ad0b16 0x3442bd85790b26 0xa3c6f783870566 0x9c1628281051a) (w 0x14fc40940d19296 0x57642388208203 0x207c4128c6b0bdd 0x218c45f88568433)) (q (w 0xe0628b8be28567 0x20521c3c25f103d 0x6cc332841b08e2 0x182c2b386210c4e) (w 0x208463d897f0c0e 0x1ec43c38769043e 0x93434b880b1aee 0x206c0d6820b128a)))) (q (q (q (w 0x20942be85990ab2 0xa041378c2719f6 0xa3c068803f058a 0x18842dd8846807f) (w 0x28b4569868300ba 0x69c2ed83310416 0x208401f85f9146e 0xfe068828f04de)) (q (w 0x4ae449812b111d 0x106e53888a708c5 0x214444e4567902a 0x182420b812a8c0f) (w 0x182601f8cd88257 0x189e4058ddb01a1 0x129226cc21709b1 0x25bc6e54683984a))) (q (q (w 0x34400186090d33 0x2d1c7ae47db851a 0x1a842e08c6b042e 0x1fcc412831d04be) (w 0xfc313881f1022 0x1a0c3328a851bae 0xa0406880030c12 0x1a863ed828f051a)) (q (w 0x1a8422a813d1e51 0x1a0c3328e13150a 0xc140828d051e 0x38a350c60901a2) (w 0x1440b7816d031a 0x335209ec13d0602 0x1a5c2be86b70ef6 0x2bd44b786670f76)))))) (q (q (q (q (q (w 0x170409e8dcb0972 0xa3434286870c7e 0x189c06880030502 0x4f63508609007e) (w 0x13640d688bb1051 0x199433386790b3a 0x4f428d8929096a 0x34414086090d42)) (q (w 0xeac65a413d807e 0x2bb433286630896 0xf0c2dd46a18006 0x2044776881e8787) (w 0x4f435089f28fb7 0x182434186270476 0xa3414080d10006 0x13cc37b46a1851e))) (q (q (w 0x1fcc41288171cba 0x1994310881f1022 0x1a0e34b80030d06 0x14b42ac8cab0a7d) (w 0x1a0c6f68593168a 0xc143508c2701ce 0xbdc30482810a56 0xa34068803f0c4e)) (q (w 0x1a6409e82f9051e 0x182414680d10006 0x189e25786e6807f 0x14fa252c4a50cc9) (w 0xdcc1e18b450a5a 0x38443338aa30b3a 0x28b431384a50cf6 0xbe4304803f0652)))) (q (q (q (w 0xa34147813d05ee 0xfe068800301ce 0x216a09ecef51031 0x14d408242f9999e) (w 0xc36a83c3801e 0x34401f852f058a 0x31941e144a5851a 0x14bc00184a505ee)) (q (w 0xfe14680d1007e 0x34610b89c91955 0x75a1e1c21118c9 0xa0414782cb19f6) (w 0xa046b88003007e 0x2c3c78e44a5851e 0xa3425282110376 0x73c55c428d807e))) (q (q (w 0x1296140828f11be 0x3b8229fc03f0595 0xa3c304c53f1c46 0x97c10c4627807e) (w 0x20444058697103e 0x1a5c2be86b70ef6 0x2514140828f184e 0x75c613856f01a2)) (q (w 0x69c0018281051e 0xb2c14684a50c4e 0x35c430440d1807e 0xfc140828f035a) (w 0xa366af880a8433 0xa04252caff0359 0x25141b182f7051a 0x16e2304cd63068e))))) (q (q (q (q (w 0x86430446278426 0x321c61f89451ac6 0x1a0e34a88188c13 0x14c434cc5350015) (w 0x1b5634a87988d43 0x149c30a84d11485 0x1bde55b81ac89a3 0x1e661b1833b066e)) (q (w 0x20123f1cebb1b8d 0x1e7e13782850f3e 0x1fcc41083131c55 0x1d4c20b86b50f3e) (w 0x121c2a089230eb6 0xb223a9ce53102a 0x1d4c412475b850a 0x208c1a38bfb0fc6))) (q (q (w 0x1bec51947538f32 0x1d4c3cc8823068e 0x1d4e4058de70dee 0x1d4c4ca833506c5) (w 0x202c3cc86f70986 0x3392304c609101e 0x28cc24388150a6a 0x17d411a83628ea7)) (q (w 0x1e6441183470ea6 0x379c30487990dde 0x379c71a46099016 0x1bbe3cc83471046) (w 0x100c36c8ce10f89 0x379c37787251466 0xd1c40b85310a66 0x3d3433346ef8f32)))) (q (q (q (w 0x260c162847d0246 0x188431a8f271682 0x265c6cf8ab90aae 0xfcc4ca819d0bea) (w 0x13842998535011a 0x9340e788250d1e 0x8b411a89e31bce 0x1f041b48f0b060a)) (q (w 0x69c0d5836311a2 0x1ffc29984e08e4b 0x182437787c106c6 0x206439287990476) (w 0x1bbe75d82c889c3 0x121c392ca711ed1 0x208c3048347102a 0x362c40d88190476))) (q (q (w 0x14da3a9c6ef01ce 0x1c9440a47999b82 0x1e43cc84c307da 0x12fc0ce876f06e2) (w 0x165c23e81170fa6 0x1d4c6148d570cca 0x6a440c84e11036 0x3c2c6c586ef01ce)) (q (w 0xd8c1578971066a 0x224c36c8e2e822f 0x208c3048347112e 0x3f43998c2b0cca) (w 0x1164298847708e2 0xc1419a82af022e 0x206411d8d8b06c6 0xda46a781730dde))))))) (q (q (q (q (q (q (w 0x45c27086f6822f 0x202c6b7886e822f 0x37e20cec117035a 0x14d466c4335822e) (w 0x67619a819c88b3 0x1fec34788d11049 0x67408b880b1032 0x20644b187fa833b)) (q (w 0x45c405819d066b 0x202c2fc8334833b 0x20641f687fa866b 0xcd608b880b066a) (w 0xcd40ce8d8b041d 0x2e0c31a8e94833b 0xfb60c880aa866b 0x199a270c0ef08c9))) (q (q (w 0x7044eb46099416 0x64c59546ef835a 0x1cce1b683cc8e4b 0x1d4e08b819d0519) (w 0x14fc1634799968a 0xdd420884608a7f 0x1f4e05387ba8f3f 0x34323f1cae91039)) (q (w 0x33b42f187fb8356 0x201624385408fff 0x1a5a11fc23f1021 0x18cc30a419d833a) (w 0x18e0318696908f 0x2e5a268c6a109a1 0x1a6c72e48518d22 0x21be3478c9e90c7)))) (q (q (q (w 0x2562442c1911905 0x1a6c4034899833a 0x227e3458a0c900f 0x2aea459cd530c4d) (w 0x12b42af48bb840a 0x1d0606687408abf 0x12da359c2db0d65 0x1ffc2f044b78972)) (q (w 0x1ffe346884c8bc3 0x1262426c68f14e5 0x62408d44998d36 0x135e5e284d68237) (w 0x1f222f6c69d0bd9 0x12e457a469b8312 0x13665ab84d88f93 0xd720bec17d0479))) (q (q (w 0x26a211ec34f0d2e 0x1a2c6b046938d26 0x1a463488c4e8d17 0x3a821abc68d06ad) (w 0x1a740be48bf832e 0x120c246872282fb 0x248e0488e6c8d3b 0x2df249bc5930aad)) (q (w 0x6840934145828a 0x1a141f18d2492b3 0x164c2c88e8906e6 0x276440649818c66) (w 0xd6c48e88049353 0x1a12402c8111032 0x45c14649d99d12 0x207a08bc8230d06))))) (q (q (q (q (w 0x14ac08b428d9a7a 0xd8c18287a48d07 0x20942fa85c109e6 0x1a0c40b8bf91002) (w 0x1e9608b81930fe6 0x19dc34f82e7063d 0x15f42e0812d152e 0x17d46be800d0832)) (q (w 0x1cb439d88650bee 0x23ec2798953127a 0x20044128a6d0f62 0x205424781930fe6) (w 0x6643ec88230a5a 0x1e9440e83b907d2 0x1e6408b8683102e 0x203c097870485cf))) (q (q (w 0x2adc6b183051016 0x17d40d685c106c6 0x1e641dc8d8b1a22 0x205c3d2881d05ce) (w 0x45c0c987f30d06 0x306208bc7990e3e 0x45c1b442e7866e 0x206c47c897a822f)) (q (w 0x1a0e40a8823103e 0x208a382ce291041 0x1fca3d2c817137a 0x2a824dec80f1066) (w 0x36843cc49f383de 0x31ba4fac81f06d2 0x3aec51f49fd841a 0xb22506c9f506c6)))) (q (q (q (w 0x24c0038a0d1b96 0x1e641f48ac9186e 0x93c6ce875312de 0x8623ccc363045a) (w 0x45c4fa85f9128a 0x86412d834a8433 0xd8c2fc82a70326 0x45c4fa875306d2)) (q (w 0x96e2fb89f48433 0x96c2cc861b0359 0xd8c3a9836913ea 0x1e64549425b822e) (w 0x864524825b034e 0x1ee208bc11713ea 0x23e4230421993a2 0x1e1c09588a684b7))) (q (q (w 0x12243ac412b977e 0x116629684588697 0x20644b188271045 0x2ad42ed8a368c37) (w 0x2064200861b103e 0x3b3c11a8f748ea7 0x258c35b4799956a 0x204c3a987510f32)) (q (w 0x205c40c87f309d6 0x108c31a843e8ea7 0x6b45828b830aae 0x100440f8a491762) (w 0x20943d088131782 0x14d40bb86a10ea6 0x14c440b852d1032 0x20943ac847d0fb2)))))) (q (q (q (q (q (w 0x205c40c81770ea6 0x14b429885350fb2 0x27346d5443f8d42 0x1e6659b81ac8ea7) (w 0x854413c9cd049d 0x10ac5ec88a78012 0x34ba4faca3d0aaa 0xe346db47538ea6)) (q (w 0x24464821512a2 0x18ec597842b08ea 0x15545ec81ab0c7a 0x6b42c78c6c871b) (w 0x31246c34a0d9aaa 0x8244598d151ace 0x155450681ad129a 0x25362f38ac49167))) (q (q (w 0x5bc506c00f087d 0x31bc4e689c9049e 0x179c46182350462 0x11542968b330d42) (w 0x14c456284230c2a 0x292a4e6c3710a6a 0x4f4411880f05ca 0x28b63ec8819104a)) (q (w 0x14c411d8899001e 0x202a51fc1170a5a 0x2ccc1478a3f156e 0x6b456e85c117de) (w 0xdc456289cd0ba2 0x128a4e6c5310a6a 0x209251fc17302d6 0x1f6440b88190f42)))) (q (q (q (w 0x296617d8a3f0f43 0x297663789c90601 0x3c52e836314b1 0x40c23d4a598ea6) (w 0xbdc6378003072e 0x324c3a9800f14b2 0x14d40248741139a 0xdbc350852d0a62)) (q (w 0x2fbc56e8b3318c2 0x2736211861508aa 0x22f43f889b31081 0x740914a599146) (w 0x1b72539c0fb08f6 0xb5c5434a858422 0x245e45e8841122e 0x35e448b8925102d))) (q (q (w 0x1adc3d182e9064e 0xc141a386890dfa 0x265433a8824922f 0x2a140738305122e) (w 0x29cc1cb800908f6 0x1d041378535001e 0xd1c29886b70f46 0x4f433a49178a5a)) (q (w 0x296652c8347060a 0x280213ec79504f9 0x206413e817306ca 0x1e8c48b8a59027a) (w 0x324c35b87510f2e 0x2fbc1a383710a6a 0x185422a86210a5a 0x2ccc29889cd0846))))) (q (q (q (q (w 0x31841b78add0e82 0x1e5617288d28e83 0x1b663f286d910b2 0x1fc4395879510cd) (w 0x9f477b86d909d2 0xd1c50086b70ea2 0x8c014825084fb 0x3c07e847b072e)) (q (w 0x1d0408b881904fa 0xdc41b7852d0a6a 0x18543108bef18c2 0x2ccc29889cd0846) (w 0x73c46f800884fb 0x14b40078bd9173e 0x28404946d984fa 0x17dc66c474184a2))) (q (q (w 0x31423d87410ae2 0x2f6436c8c93000e 0x2b746308535001e 0x108c30a84550a5a) (w 0x13c0b846d984fa 0x5aa0a4c14d0292 0x2fbc3d040e981d2 0x280459985310a5a)) (q (w 0x2cfc0c046d98db2 0x2c9c21d81770e83 0x1f0421f4795868e 0x14d409e8795035a) (w 0x9f4298852d17de 0x33623cac6d91666 0x296611a89178bea 0x1f3a539c19506ce)))) (q (q (q (w 0x93c2b88d4d0be6 0x3c539809304a2 0x8746404a73834e 0x1e540078a73035a) (w 0x1400380c508f6 0x14d436c81171926 0x108c56e8c610a5a 0x14b440c827d139a)) (q (w 0x8442c389028db3 0x318a108c825120a 0x19d44488995164e 0x1e8c54283050b86) (w 0x84444788970d6e 0x2fbc1a38bd9120a 0x108c30a86210a5a 0x1b6413e8531139a))) (q (q (w 0x8466078b3315ba 0x5cc5008b5f02ed 0x15ec012847a8b0f 0x2c9c0ea47958726) (w 0x2736631843e83ab 0x10ec0ea85770b1e 0x4f42c38795120a 0xa3c6078211001e)) (q (w 0x2fbc1a3827d0db2 0x108c6308b3315ba 0x75629685310a6a 0x15ec64c81c51399) (w 0x754560890508ea 0x7140594211851e 0x3df42ec8ace8167 0xdcc3a98c9c84fb)))))))) (q (q (q (q (q (q (q (w 0x75429885350546 0x2ff423d42a3851e 0x2b7c1b986110712 0x33e461e443b8d42) (w 0x211236cc8230936 0x1b643f747958666 0x23a423a86150c42 0x14d44b2843b06da)) (q (w 0xa4c14781030a5a 0x2ca413e83728207 0x75435082a30206 0x197c23d41038422) (w 0x273448242118c2a 0x2b62081c1030b0a 0xec4ac427d8076 0x251463188e70ada))) (q (q (w 0x185400481ad001e 0x16142568b2d0526 0x9f2151c52d0206 0x251463188e71306) (w 0x6b41518477120a 0x7542c28b2d095a 0x9f62968103001e 0x131c560833119dd)) (q (w 0x239c4a289830342 0x14b400781d518c6 0x9f40818905035a 0x14b4081800f0166) (w 0x5ba059c52d1032 0x4f2081c06f065e 0x42c41185411d9e 0xaf416182db021e)))) (q (q (q (w 0x23ec34487570dfa 0x10fc406895f065e 0x72c0d688190fb2 0x3c2ba857b035e) (w 0xa3c0598bd90726 0x1a84296853104de 0xf3c1f340b38aba 0x18342e0894900ea)) (q (w 0x24943388861060a 0x1e8c45584e90802 0x4a41dc84cf0e7e 0x72e7988d171a02) (w 0x13a426589270135 0x72e0e5886b10f2 0x9f61988dcf0d0d 0xdcc310855d0395))) (q (q (w 0x4a430b8945165a 0x14d429884111a02 0x11d42ba858b09be 0x72e350827d0c3e) (w 0xa8e4e4820d1acd 0xcbc3b98e7105f9 0xd5c26789950e8a 0x22743db889b0772)) (q (w 0x72c445886d1146 0x9f4326858b0546 0x7a40d68d010252 0x11d431085750af6) (w 0x2cc30f86170822 0x1a8429685310a6a 0x14342ba40b383aa 0x206429a861f08ea))))) (q (q (q (q (w 0x17d447441cb8a5a 0x139416842a38bbe 0x208c432865909ce 0x1ebc4628817101a) (w 0x15f41ce858d12ca 0xb44151837285a3 0x7a40d68819043e 0x104423a857b0aea)) (q (w 0xb2429a85310a5a 0x1a434342a388ee 0x361c15188b30baa 0x15ec0f481ad0396) (w 0x185c23a86210aea 0x1a8429885350c3e 0x28b20e5c0b303aa 0x202c44c800f0b82))) (q (q (w 0xa8e29881170a5a 0x8e2168c52d1419 0x1a84151816f00b6 0x1f62151c2d100d6) (w 0x206409e88231686 0x11a433282a3060a 0x240ea80e31132 0x202c0e481ad03a6)) (q (w 0x15ec0e7800f0e7a 0x11d42158295022e 0x14c429680b30396 0x15ec0e481ad1792) (w 0x10ac23a873d052a 0xa8e0e580b30d42 0x17546d382c50875 0xd5e0d385db0bbe)))) (q (q (q (w 0xd04116892d05a1 0x1a8431983570d0e 0x15ec23c82ca86af 0x11bc2b886668877) (w 0x846108857488df 0x11be21d82c508de 0xd5c0d681c90875 0x72c0ea846f0c9a)) (q (w 0x247a1abc2a30c2a 0x2ca41b985d917e6 0x754296853519b2 0x11be0b7843e8877) (w 0x17ca23ac2091acd 0x11e62b884590bba 0x944049807307cd 0x14d41e786a11ab6))) (q (q (w 0x14c428540738a62 0x5bc0af81a289bf 0x137c03a81690f82 0x3c4058099007a) (w 0x1a84296853500e6 0x11e42bb858b0092 0x2cb40d683730422 0x31421d8ac10b0a)) (q (w 0x140038b3d017e 0x72c15183571926 0x148a01ec1d50166 0x2ce0d680738412) (w 0x57e1f283e10b6d 0x31ba0b4c9c90299 0xa4c30f41cb904e 0x75476042118856)))))) (q (q (q (q (q (w 0x3a5c56285d1035a 0xa8e22c85310a6a 0x35bc5608477093d 0x28fa1abc1d508b2) (w 0x53221dc1730292 0x2e0c66c447980aa 0x68c0a68c88893f 0x1ae037806b00ea)) (q (w 0x1d62968535093d 0x11dc5608357035a 0x187a24fc2cb03aa 0x29da162c2c508ee) (w 0x12b43a683af0c22 0x14d4326855f1b8e 0x734162803d03aa 0x137e24f852d001e))) (q (q (w 0x4840d08a511ea1 0x185c30a800908d2 0x10fc00781cd09be 0x45c0ea852d01ca) (w 0x127c1628357173e 0x13a4485881289bf 0x214412881d1a3e 0x104440c8a51049e)) (q (w 0x14d430b86150012 0x2e7c0ce85310546 0x14b400781cd06ae 0x2e9423d419d893e) (w 0x371c256874d0c22 0x3c0e6819d0c9a 0xf40ea852d0a6a 0x278a0cec49f058a)))) (q (q (q (w 0x142e0b880e908f2 0x93c0b782070299 0x68c6a1806b13c6 0x45c03581cd0a16) (w 0x348c52c816e839b 0x45c03581cd03ae 0x137c0ce80e3035a 0x754350852d0a6a)) (q (w 0xd5c5cf8531007a 0x17cc66c406b893e 0xb143af806a833b 0x14d465f406b893e) (w 0x9341168362839b 0x1d432641d7801e 0x1d60ea806b00da 0xb1600280070125))) (q (q (w 0xd5e07180bf1719 0x40e0d18103033d 0x287c192822f08dd 0x1d4350852d0206) (w 0x10fa081c1d506ae 0xd5c03a81031752 0x2e0c1a3410383aa 0x4f465e419f841e)) (q (w 0x4a40cf81a3902e 0x75429685350206 0x148a081c5310546 0x40c007819f840a) (w 0xf429681a700ea 0x30343f0407580d6 0x83c445886d1136 0x14d412681ef0f9e))))) (q (q (q (q (w 0x14b400785310546 0x1f1c6b78aea8207 0x1a3c20181ad0436 0x86e409840d1b1e) (w 0x242c462866b0cb1 0xbdc20887af1286 0x2b041a388a10fc2 0x35bc2be81ef1b0e)) (q (w 0x228c44d85f7049a 0x86c445886d035a 0xa8c0ea85350206 0x3c03a806b0a62) (w 0x350400741038a5a 0x40e10881030a5a 0x2dc1f7837f0001 0xee40fd8865029e))) (q (q (w 0x207409e843f0346 0x14d45ed8813102e 0x1a3c47d872f0a5a 0x53c02240018a62) (w 0x68c040807f10ca 0x14d4409813d087e 0x1a3c000852d0a62 0x202c40688251036)) (q (w 0x40c10882e91a82 0x601e82a300d6 0x14d4000821b0f9d 0x1d429882a303aa) (w 0x6b2000c52d1032 0x46078ce51312 0x26a000c0750a6a 0x102c46e403d8802)))) (q (q (q (w 0x170c4248311061e 0x20c27484f509f2 0x3cd4536893d007a 0x14d40d6881f03b6) (w 0xf6296820f0a62 0xc14186836310b5 0x226c425889d0b86 0xf6296803d1146)) (q (w 0x193401e8d6f0359 0x1d4000806d0c42 0x60ea82a300d6 0x9fc1b9403d9a22) (w 0x75401e85f50bb2 0x3f472240018002 0x116201ec52d001e 0x26a441140018002))) (q (q (w 0x218416b88b6808b 0x377c411406b907a 0x394c60e40759036 0x1d6471807480ff) (w 0x207204dcb0f0605 0x40e40b80b78fc2 0x3c40c85870f41 0x6b4296853119de)) (q (w 0x1a84000860f13b2 0x12a4582859e8347 0xf220eac6650cc6 0x8dc02785bb07c2) (w 0x6b42aa81d483f7 0x756000860f0346 0x7542ab8e9508b1 0x68e000860f0346))))))) (q (q (q (q (q (q (w 0x8400488e7197d 0x10fc00789e3049a 0xcbc17b82930a6a 0x17d429681ad0346) (w 0x68e0d681a3046a 0x75623d84ad087d 0xdc430c83970c9a 0xf246de842b06da)) (q (w 0x265c531805d0012 0x8342aa82fd065e 0x1a8413e85310a6a 0x40d681a31a02) (w 0x9342b981d480bb 0x38540048dbd0856 0x1742ab82d1040a 0x68c680853114c6))) (q (q (w 0x23b20eac001035a 0x199c33285910c6a 0x2e12107c5570d42 0x8c4117820f07ce) (w 0x231c19783cf05fa 0x68c298853503aa 0x402e86a1035a 0x3c0448f1e83ab)) (q (w 0x2c5c5658a01185a 0x1932107cd0102e6 0x186423d821b889a 0x36f4126842b0ae6) (w 0x385417e832f028e 0x9f40008531040a 0x1e82117cd010d42 0x83c0ea822f001e)))) (q (q (q (w 0x68c13e85310a5a 0x1742ab86a1035a 0x17629688190002 0x14b42568ce303ad) (w 0x205c4de88248347 0x14c421f81a3068e 0x155c02e81ad0a5a 0x2ce46b641a38002)) (q (w 0x6b429a81a30672 0x2ce2aa80b28347 0x14b405981a31031 0x35aa0d1c1170002) (w 0x14b440c843f0f86 0x14d40d1800f1026 0x6720d1c1ad0a5a 0x68a0cec24d0ade))) (q (q (w 0x2ad20d1c1ad11a2 0x6720eacecf046a 0x6762ab822d046a 0x67434385db19b1) (w 0x6b4296800f0a6a 0x32520cec6a10002 0x220ebcf770bea 0x1bc63a816d0fa2)) (q (w 0xc7427d420f8312 0x1fcc4128811066a 0x75c504820f19b2 0x83a0ebc5570d2e) (w 0x83e6168cb11412 0x11ec2508a5319b1 0x15bc6a1842b01ee 0x75c6ad81d10ae6))))) (q (q (q (q (w 0x155c29a86a1041e 0x16aa117c52d001e 0x8bc6e242318772 0x83c0eb8d4d049e) (w 0x3c0ce85570d42 0x14b400081ad0346 0x4f433b41d78a6a 0x1a5c35b87a31212)) (q (w 0x83c6358908841f 0x8d4126856f0be6 0x6740eb8305045a 0x6b429885350aae) (w 0x14b400781a30002 0x4296800f0166 0x1f6416a8a4a833b 0x209409e880f1022))) (q (q (w 0xf2a0ebc819101a 0x20640eb820f8b82 0x67402e85310a6a 0x1e020ebc52d0346) (w 0x20443ec88230936 0x7541158d0b1032 0x1a84296819d03ae 0x37a20cec1a3035a)) (q (w 0x204c40b880f026e 0x35dc405877103af 0x152c2ea85571a9e 0x1a1c1a0843e845b) (w 0x1a842988535045a 0x8be1078690845b 0x155c40c8b0519c9 0x208a151c52d0a6a)))) (q (q (q (w 0x10045a1881f1492 0x203c40887d9061a 0x204c40c8825027a 0x14c429a822d0546) (w 0x2246e2422d8a5a 0x94414888df0012 0x3c29a81cf126a 0x371a151c0fd0a5a)) (q (w 0x68c0ce822d0522 0xb4600081ad00ba 0xc3e40f826b0f71 0x2c143e743119022) (w 0x67411682a30aae 0x40d6805d0346 0x36c412643358a6a 0xa4440c833513ee))) (q (q (w 0x3c15185570412 0x6b40d1822d0a5a 0xce602e8001033a 0x244fb83351031) (w 0x3c19c8cf305a2 0x8b415185570a5a 0x6b402e81a3033a 0x2384166405d8002)) (q (w 0x1740e0898b1452 0x68e07b8a6a833b 0x17d42fb85b30cfd 0xa8e4658cc6845b) (w 0x67440c822d19c9 0x1554296853513ee 0x67629681cd0002 0x1740ce8ab70459)))))) (q (q (q (q (q (w 0x1e820cec0010aaa 0x3c68585310b32 0x1745fc852d033a 0xb4668587a0839b) (w 0x17d42e781cd133e 0x674007853117f2 0x26da0cec4590a5a 0x378c6f441cd8342)) (q (w 0x7bc19ac813102e 0x155c59384588673 0x67602e819d0002 0x1741a3cb270aad) (w 0x379c3d043578002 0x14b42988bf906ff 0x67402e8d6f06ae 0x174116800e80bb))) (q (q (w 0x429683570aaa 0x3ada000c19d022e 0x1760d3855715ee 0x304a000c00108b1) (w 0x43508b3703fe 0x7fe13488bc833b 0x9a631b863b1179 0x9a40ff819d080d)) (q (w 0x1a84296868f0d2a 0x67660780010352 0x435089e71049 0xd5e0ca8d8e83ff) (w 0x1b546c8818f1329 0xd5c3f8872b05b6 0x210443c836502e6 0x18dc31d82af04d2)))) (q (q (q (w 0x14c429a81ff0c42 0x63e60780010a5a 0x7fe00082af06c5 0x3c1a134c66906fd) (w 0x30ac1b2817308fa 0x63c1348bc108d2 0x4298852d181e 0x100c67087c684d3)) (q (w 0x14c4607853510d6 0xa241918d6886af 0xc8c4de83568647 0x674298800117f6) (w 0x63e0ff8269031e 0x67623484770245 0x7fe08e8471024d 0x186423484770249))) (q (q (w 0x40ff82b10552 0x6c00b825083ff 0x5c4cc8cbe802f 0x40d4853503fe) (w 0x63c29681a1001e 0xdcc5bc8cd8802f 0x1864156819d006a 0x14d459b8685152a)) (q (w 0x5c29680010d42 0x21419c824e84d3 0x1a5c2ab8a090012 0x148c2d983ca8673) (w 0x40d4853513ea 0xd5e296800f181e 0xdfe000842b17ed 0x14c429a83570671))))) (q (q (q (q (w 0x5c296800f031e 0xcd40ec433986fe 0x93c128802b03de 0x11a423b80a1033a) (w 0xce430b86150552 0x1a5c00081a90a6a 0x14c400b800f031e 0x27dc43243358a5a)) (q (w 0x10440ce802b0012 0x152c30b86150552 0x1a5c0008535066a 0x265400b800f031e) (w 0xdfc296853104d2 0x2094117880e833b 0x942134c7f9045f 0x155c23d80a10ae6))) (q (q (w 0x1b34215821101ee 0xaac00b853504d2 0x329c23e82af0562 0x14c40078637132a) (w 0x32c4000819d0c76 0x9a6607818f0a5a 0xac0ecc1d904a1 0x27dc5ac81230142)) (q (w 0x329c23e8269071a 0x18dc158863b132a 0x14c40078017033a 0x32c460780010352) (w 0x214a00bc52d031e 0x6764bb87f7063a 0x35fa00bc017087d 0x5240b542698c76)))) (q (q (q (w 0x8be09e822e8293 0x14c429a82891022 0x9a40c78c0f0a5a 0xcd63508001002e) (w 0xce65e684111469 0x3c6bb82131965 0xbf409483390f42 0x4f4117832b05fe)) (q (w 0xcd434b88171022 0x63c00b86a104d2 0x14c42968001181e 0x3aa40ff422f8a6a) (w 0x18640b8863d00e2 0x30b40b983351856 0x63c1178d0b01ba 0x1a8400080170a5a))) (q (q (w 0x5cc68580dd098e 0x14b40c78017045e 0x11dc16440178002 0x63e0008017050a) (w 0x186455e863b05a1 0x45c1428f11031e 0x14c42968001002e 0x6045fd817a8003)) (q (w 0x16dc6a685be802f 0x63e58f85488303 0x1564305826f1269 0x37aa0ffc5fb0a96) (w 0x1b84439422f8ffa 0xcd601c8b7485a3 0x30b219cc44b183d 0x1cd21abc17306d2))))))))) (q (q (q (q (q (q (q (q (w 0x15f4775437f8c6e 0xe5e41587a8871b 0x1a5c42e8a7110a9 0x2e9c11486a4879f) (w 0xd741ad81e30cee 0x11c11082008453 0x208a110c2f105de 0x371c1f3c7d905ca)) (q (w 0x1fcc1858d1c881b 0x89e1d18226887f 0x119c2b484190365 0x1bcc538837b0caa) (w 0x75a0d9c7af0ece 0xe8e2fd881b0aa2 0x106619483330945 0x5ac17f84550c39))) (q (q (w 0x113409c8d40889b 0x342c251851b1612 0x11360b9841906ce 0x30c234c0bd0239) (w 0x31c44e7446f8066 0x11c640b8de105fe 0x11de06280bf0239 0x152c1f78d0511f1)) (q (w 0x92c47d85b10e5e 0x7bc40a881300f6 0xc0c40e83b90156 0x350423784771886) (w 0x205c409852d1a7e 0x25bc295852f0d2e 0x234432449f8066 0x205c0558815082e)))) (q (q (q (w 0x138c288851f1196 0x1e54639811f1042 0x378400280d711aa 0x31e400444a98666) (w 0x32c41998b550952 0x113424f80330d2e 0x2a5a226cd6302e6 0x13e429d82651cfe)) (q (w 0x24f43868a0306b2 0x35dc35b862b0c52 0x204434b881d0b86 0x11dc621449f903e) (w 0x36ac0448d411596 0x11de0b983690066 0x2c9c4118045093d 0x11f4538881b169e))) (q (q (w 0x39c2d38473102a 0x209453581a3024e 0x1c40c86970066 0x5cc1b48cb101ae) (w 0xcc055808d1026 0x3514055447382e6 0x1134182847708e6 0x11ce0b988190066)) (q (w 0x219223bc08d122d 0x11da24fc817082e 0x2406b816b148a 0x69c04480851596) (w 0x5cc1b48cb11032 0x113423980ab1bc2 0x47a239c1730066 0x4e406b88d518fe))))) (q (q (q (q (w 0x389c24f881488ef 0x2094410852d0a56 0x2354234449f8fe6 0x11dc046849f18e2) (w 0x1a5c0198de11a56 0x49a234cd4106d2 0xd3409c80d718fe 0xda401981a708d2)) (q (w 0x11340b984731a82 0xb542968cc4889b 0xbfc530826f101a 0x204434b80070fb2) (w 0x5cc1b384a30272 0xd9c6854469800a 0x342c193817688e7 0x2f4c62143279032))) (q (q (w 0x203449081af05aa 0x23fc4758089049a 0x11de174823b1b56 0x2484181824b0155) (w 0x9bc37c81e70386 0xb543d786af057a 0x1be40d781c1101a 0x1f6456486971022)) (q (w 0x207c52388168387 0x2fa46b7852b0a96 0x15e224fc81d104a 0x18842be86190f3e) (w 0x227c2828a971042 0x23ec39d8815091e 0x14b441186b70f2e 0x209424f882305ca)))) (q (q (q (w 0x13fa24fca6d0ee2 0x36ec24e849507b6 0x25fc51889c30b5a 0x29c21edc81d1042) (w 0x125640a838b091e 0xb941ed82111176 0x205a108c1ef0fb2 0x35bc2958c6b0fc2)) (q (w 0x206c2ab82111046 0x29b43b8893d093e 0x7bc17b808d1026 0x70c6a0824d04a2) (w 0xcac37c8477103a 0x1a5c40884a302ea 0x209419385391592 0x1f640b983050832))) (q (q (w 0x5cc00d80aa82eb 0x2404482510112 0x11cc0ba8b5508d2 0x128a00dc17502e6) (w 0x5cc0ba801b06ce 0x208473580b28037 0x208c40e8e290c4e 0x12c425c8c450c9a)) (q (w 0x2f440b80a109e6 0x4a40a180cb0186 0x207c4098d41104a 0x2ce0d68f1f011a) (w 0x38a405084b91045 0xc0c41080c5017e 0x8140598d4917ea 0x6b478f8d41104a)))))) (q (q (q (q (q (w 0xcc411a83050bea 0x29bc50140a1835a 0x32c405087f28167 0x2860b9801b06d2) (w 0x10440948c4310c9 0x38a44108619169a 0x3a6440b882314da 0x2094182852b1c4e)) (q (w 0xcb41b486970a5e 0x1fcc05082a7055e 0x5cc00d83691962 0x2cc71c881e8143) (w 0x2ce40e831d09e6 0x34820a1cde1102e 0x23ec2a5874717c2 0x7bc23885b10252))) (q (q (w 0x33c436e88150012 0x50c412852d130e 0x204434b88170772 0x378440e881306d2) (w 0x1fcc050852b18f2 0x6c1b48cb10a5e 0x6a422640a182e6 0x3a644da41438036)) (q (w 0x2860a180a082eb 0xeb20e1cc791241 0x5ac03882871bfa 0x3740e1816705fe) (w 0x1be45aa801b02e6 0x1be467881430142 0x1ffa00dc0a10286 0xac5e840a18c42)))) (q (q (q (w 0x12543ec41438112 0x200c28a8ec082cf 0x1ea20e1c03319a2 0xd544004211861e) (w 0x2ef449e8d7686ab 0x24a441284e3103e 0xf6e4088c570fe6 0xce62c583390ccd)) (q (w 0x1a5c25c84a315b5 0x1fcc08b8811063a 0xce440f882518ae 0x24f4619444d9252) (w 0x204418e86971aee 0x138c22687f3022e 0x1136494882518ae 0x45c408831d1c51))) (q (q (w 0x208c41287f308d3 0x24f44d1867688e3 0xc74239c6971aee 0xf6c41287f31022) (w 0x113423888211bd2 0x45c271892918ae 0xc7423983da889b 0x24a4412834f0fe6)) (q (w 0xf6e6f484e318ae 0x151458b8a450be9 0x1e8c4a985a888e3 0x394c35b8a6d00fe) (w 0xd54238880f0626 0x2094281881709c6 0x17ec62b87f31252 0xf6c40880491bd2))))) (q (q (q (q (w 0x204c20a886487b7 0x29b431087710a5e 0xf6c40f868d0ffe 0x205c2718de90092) (w 0xf6e49488250a06 0x2ef418283631021 0x207435b87a31406 0x1a3462b87f309c6)) (q (w 0x10564948825103e 0x152c302841700c9 0x170426c83dd1616 0x26d4714868b060a) (w 0x203c3c384e31046 0x208453689531606 0x140c40b86b70f46 0x1a3429786890d6a))) (q (q (w 0xf6c4948825103e 0x105620a8c570fe6 0x105c23383eb0991 0x14b454688150716) (w 0x138c182831d1022 0x23ec39d852f1026 0x205c4108a6d12a6 0x24a4412868d0a06)) (q (w 0x315c3f9844d07b6 0x18842a1866487d7 0x1e8c20a83eb0cea 0x209440f868d0d6e) (w 0x1c121f5c4e31252 0xf6c19c882309c6 0x1056494882507d6 0x11416d896f0fb1)))) (q (q (q (w 0x365a238c823101a 0x6643ec8065082e 0xc1418e881106ca 0x208c40089b5082a) (w 0xf6c41083eb0672 0x140c40b844d101a 0x315c3f98929104a 0x138c4d1868a80cb)) (q (w 0x20844948823104a 0xce403a881e8673 0x208c03287d905b6 0x208449489b51002) (w 0x2a344084075901a 0x20847148305063a 0x1fcc41284e300ea 0x11a4494882318ae))) (q (q (w 0x24a441284e31046 0x1d64108c570fe6 0x1d449485451845 0x2c1c26440758a86) (w 0x21943d189530cee 0x205420b86b714da 0x205c271852d0a5e 0x1942ac88210a06)) (q (w 0x1d4408831d0d2e 0x24a44128c570fe6 0xc741b3881080eb 0x17d42e08677060a) (w 0xd5435b87a30fe6 0x24a441280750bf6 0x134219cc4e318ae 0x151419c43558aae))))))) (q (q (q (q (q (q (w 0xd9e419880e8673 0x154c2c086cf063d 0x2c40a89c5089e 0x45c40685fb1026) (w 0x202c297831d1022 0x2074189880f18be 0x11443ff867506e6 0x1fcc28184e30c42)) (q (w 0x1e8c032881b18ae 0x1a343d887690d6e 0xce44948825103e 0x140c34c431f80ea) (w 0x152c4ed43db80ea 0xfae4bd856b1046 0x39ca20ac2b50372 0x20341b38e6b02b6))) (q (q (w 0x1fcc2818817082a 0x1da4032881b18ae 0x209440f868d0f62 0x1d418f83391252) (w 0x317c0ad837286cf 0x35120adc833101e 0x1ee469b83bb015e 0x1ec21b840507de)) (q (w 0x2be62f88ef06e6 0x88c266804b1425 0x394c03f8d1d1896 0x6f4057880f0626) (w 0x20341f581af036a 0x23e41b3880b02b6 0xf6c40a852f1026 0x1fcc281881709c6)))) (q (q (q (w 0x107c3a3872f18ae 0x1adc3d180651036 0x1ec43b486890d6a 0x24a4412881f0d1a) (w 0xd5418f80750672 0x12e18f807500ca 0x105c605810f08cd 0x20842ab895680cb)) (q (w 0x12bc5058c0b0ba6 0x1d640a881708fa 0x97c4078ccd1015 0x1adc5778e530e1a) (w 0x1a5c40b88211e56 0x59c411407f869e 0xcdc54640af9a52 0x293419a892882b7))) (q (q (w 0x145c289851b0352 0x88e42f8b44836b 0x2862189c37b1bb9 0xc7e297886b1d96) (w 0x199431f89ef1235 0x6b218fcc13063e 0x61417e4335866a 0x61619682890b92)) (q (w 0x49c4c180d90d99 0x34642dd433996ea 0x9bc1d9882103de 0x104420b8b4905e6) (w 0x4bc185843f099a 0x1fcc40788111862 0xbce39f86ff09c6 0x3cac0948b671b31))))) (q (q (q (q (w 0x1a5c410841710ca 0xd9e0d58b7486ab 0xa241edc8d50d99 0xd9c19a8125065a) (w 0x138c295852f06aa 0x151428b85130a36 0x14b440a8d470a86 0x186479643358096)) (q (w 0xac44c180d9085e 0x4bc40a812716ea 0x14b43f98335101e 0x144c28d84e30a56) (w 0x351c34b85430a8a 0xc0432582fc866b 0xbcc3868c9a86ab 0x20443f98697101e))) (q (q (w 0x2dd4156833886cf 0x33c0934339824e 0x4bc18586c102aa 0x204419c880f05e6) (w 0x14b429788150fe6 0x151428984e30a56 0xcd411f8d470a86 0xbcc4d640cf8a36)) (q (w 0x1a5c3f98811101e 0xd9c4cc830e82ab 0xe401a80310f72 0x33c6a3851b0a5e) (w 0x2044494852d102a 0x8fc01a804a85e7 0x41c1d643358a36 0xcb436689831baa)))) (q (q (q (w 0x33d441443398356 0x199c08388f50c8e 0x32a41d78543075a 0xce40d6820b0662) (w 0x145c2a28031000e 0xe4295852d0a26 0x33c179804b0a36 0x391c4e5880a8417)) (q (w 0x36446a83ac8673 0xcc419c4367865a 0x26340228367035a 0x82c00486970cce) (w 0x150c2a285170f72 0xebc01c833505e6 0x33c0258031006a 0x6d449540319022))) (q (q (w 0xc62a2803102b6 0xda2026c04d0155 0x2d9c40740cf8a8a 0x21947958129025e) (w 0x1fcc0d68821082e 0x14ac296852f102a 0x33c34b851b09c6 0x208a0adc52b102e)) (q (w 0x207c03f82e510ee 0x208420b88651226 0x351c40a87d91022 0x14ac296852f02b6) (w 0x1a5c28b851309c6 0x146c01880cf0946 0x202c532881a82b7 0x144c4898a3915e2)))))) (q (q (q (q (q (w 0xb940aa848f0a2e 0x1f6440888771046 0x14b440a80310946 0x14ac28d80cf102e) (w 0x2bcc46941b58a5e 0x55414781b510ca 0x21dc411848f05ca 0x146c251869709c6)) (q (w 0x14b440a852b102e 0x33c40880310fb2 0x19f40ac41b58a5e 0x1dc4137861f0c32) (w 0xee45368a870822 0x205c271881d10ca 0x16744ae420b9026 0x59e0b3881a85e7))) (q (q (w 0x20340aa820b15e2 0x208c0da89a90716 0x128c34b854305e6 0x205c28d8031019e) (w 0x204c29688150a56 0x8e20dac04b0a5e 0x17545b3820d03f6 0x7ee198852b0a5e)) (q (w 0x1dc431081591485 0x20741dc8a6d11a6 0xb940aa833103f6 0x128c34b8513091e) (w 0x205429588170a36 0xc43ec88130a5a 0x56629780cf1022 0x6b40ac86ed1045)))) (q (q (q (w 0x5660ad8543036a 0x2dba0adc63b0309 0x14ac2978d750c76 0xb5403f418582b2) (w 0x1f64408880d103e 0x33c25184e3102a 0x6140ad851b0062 0x14b42958159065a)) (q (w 0x202c0548c2080ff 0x84c03c8099035e 0x252453182cd03de 0xa0472083db05fa) (w 0x14ac297818500fe 0x1a5c2a285170a36 0x56419681ab019e 0x23ec3a38d2080ff))) (q (q (w 0x20c43f0883a82b7 0x6c415f85c1106a 0x304c13786970456 0x4a4720830103de) (w 0x1a5c34486fd02b6 0x61640a838b065a 0x3904094815b1029 0x14b429781850502)) (q (w 0x33c34b85430a56 0x61603f81590062 0x18ec144809714f9 0x14b4196807f030a) (w 0x205a03fc1590356 0x150c609415582aa 0xb940aa415982b2 0x128c3ec88111046))))) (q (q (q (q (w 0x33c03f881502b2 0x14b4297851b0062 0x12e45c740318a56 0x22541bd8a9880ff) (w 0x9740bc40cf911a 0x73c27d41558f72 0x7bc688824d146e 0xc2c6578c1d061e)) (q (w 0x1a5c40781551016 0x14ac40b8e53047e 0x5663f98811101e 0xfbc1dd83b90401) (w 0xd6c18c8a1505be 0x1cbc38b81ef1a22 0x3074187826304ce 0x23e40bc88fb0d12))) (q (q (w 0x8fc3dc815502b2 0x204c34b852d102a 0x14ac40b8e530a5e 0x20443f9880f0616) (w 0x5662478a4e82ab 0x285440187d90d6e 0x20540188d1112ce 0x55440886970a5a)) (q (w 0x6160fc8c1c82f3 0xe8c040827b1041 0x6bc36781b3048e 0xb2416386a501ce) (w 0x1f24411804505c6 0x7dc0f88359053a 0x1c5c372877304de 0x1ec45408c1d0946)))) (q (q (q (w 0x14b440a8eed0d12 0x394c29788130d2e 0x203c185852b102e 0x204412f81550fe6) (w 0xb02040c179103e 0x203402283ef08be 0x93c0d781cf00f6 0x133c2088915049a)) (q (w 0x1d1c3978de90772 0x1a5c34486fd11f6 0x1a0c0d7824c8363 0x1d460983428367) (w 0x6cc76781d5156a 0x204c40a81b111f2 0x23ec39d81790a5e 0x2a0413787af0ece))) (q (q (w 0x205c7298c1d03de 0x20443f9880f0616 0xc4040880b0d2e 0x169a0d8c52d0a56) (w 0x12644ba84a3010a 0xecc2df855903fe 0x105c76884cf101a 0x202c0d888211a42)) (q (w 0x1d1c38b878903de 0x1a243d78c1d0102 0x14bc0bc881f11f6 0x205c7298697102a) (w 0x20443f9880f0616 0x206296852b02aa 0x5562e68b1b159d 0x1ad41c58ce705e1)))))))) (q (q (q (q (q (w 0x156c3a487430612 0xf7c0aa81799a42 0x205c20b80310a5e 0x9dc29688150a56) (w 0x45c406880f1042 0x105c297817882ab 0x14b440a852b102e 0x2034407882104ee)) (q (w 0x27cc2674179822e 0xc24381874305ea 0x105c08b896f0716 0x6c613b852d102a) (w 0x174c3208a0b1759 0xecc34386851726 0xbc42678d29060a 0x1e1c35a874714da))) (q (q (w 0x152c18a878d0f16 0xc40aa81790362 0x20542958817082e 0x203c41082770a5a) (w 0x30420aac117101a 0x1cdc3c38ca10c42 0xe2c35984671046 0x14ac40b84170fb2)) (q (w 0x2034407852d102a 0x5e425b8a9c82f3 0x23e441081170062 0x205c4078e5302aa) (w 0x14b440a80810a56 0x2c7457441798a5e 0x208440b881d1a42 0x9dc0aa881b02f2)))) (q (q (q (w 0x14b440a852f1042 0x394c0408117101a 0x5562958817101e 0x208c566862111c9) (w 0x152423e84b9149a 0x12440d80310332 0xda20bccbf9103e 0x1bb405741998a8e)) (q (w 0x45c29681790332 0x12440d852f1026 0x1744ad40af97f2 0x1b42e081ad060a) (w 0x45c3408bc90d0a 0x5e640e82e7101e 0x284c278875d0019 0x7f40fa8b49034a))) (q (q (w 0x1cbc39d874704e2 0x34a447d8a81183a 0x19ec0d681db0bea 0x203c40a83050676) (w 0xee408b880d0a5a 0x204c2958817103a 0x18cc1b188230a5e 0x2bc40e83b902f2)) (q (w 0x203c729815505ce 0x14bc40b87f31026 0x20604080310a56 0x2e8a057ca0b0dd9) (w 0x120c3d981558a9e 0x1d2c3b085010882 0xed41dd869f0d52 0x3ac20b84cf0996))))) (w 0x1ae4305417981da 0x1a5c20b87b30a9e 0xccc69d022e 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1990871),(5,1094496220117393614),(6,103375480398456633684475911),(7,15033811097),(8,1824007880823758854),(9,9298276038911934242894),(10,846849518089030855946956030024),(11,1008912431550955553),(13,102816082436129),(15,65287897906425678936473735),(24,16980386013),(30,118209782292633),(31,1121499123834839191),(33,128657490829387),(34,136352328237113),(36,16309379303),(37,15101305032),(38,61661563200969156013957256),(46,8634098645878145671337),(49,1121528813467213953),(50,103367400738063147178860569),(52,8707921672960839467182),(53,9150666030035837517881),(54,9003105606937009897652),(57,8671005642625088069800),(58,56829628886000654344702257843809206342),(63,1121528813870391449),(64,139103321931932),(65,9298212975316300472413),(67,139104933027954),(69,113809252556943),(74,113261375783055),(75,604188189569231917139658973359),(77,842270998598598802),(80,1103450635766685788),(81,4361151392161684775602951422091400),(87,1139547611231690956),(88,126455515504777),(89,8633652755973957754909),(90,6368958884011645846577117779017768),(91,8633652746628109033514),(92,91282754745906969293742122),(103,7261716725888061477607420839256143),(104,9298280512273448853643),(105,7932924208295196278922),(106,132503232143528),(116,5111711971772808855189187672096916),(127,1139544308938367133),(128,616567288210318234036769128470),(129,8634058081590829506602),(138,1094501715594895529),(139,1581239),(140,16980582641),(141,66498926889056840163991697),(149,69290918202838283242896288751320490034),(154,601709892007956818701038461081),(155,109411734719758510718410799),(158,138553499271261),(159,8670956099179688108171),(161,52896887902251792209158279),(162,986391134678147211),(164,544759510679549847462585991314),(165,9335174031210616479913),(170,106994657924858337414660178),(171,16913399937),(172,15201202550773159305241),(173,73148646144809538194956314),(174,8929278100444950724658),(175,129207784546445),(176,7969898756286629200020),(179,69521130654043428889763919),(180,8670987648018525937810),(186,9298258015164019155059),(187,85772108308513),(188,31606400323772645361433758817858210760438411632663),(189,123155772473377),(190,4169401059854355226653),(192,1058470170803470504),(193,83569393803297),(194,4722848401019082498074),(197,76473745668175471400419480),(199,584378731273543600310540943520),(204,4549855697225340975655980267767931613647306777),(206,1135009371148263485),(207,8486344547104015622312),(209,7932807100959110078600),(210,222104838832168),(219,16107921505),(221,842273747377684630),(223,10847144907794660253719),(225,72846082427810885567455377),(229,8670987648019868278954),(230,4543735174600477716932271952494728),(234,1139547611231649965),(235,896342039209534567784089665583),(236,8486322025257118056582),(239,35364179619045444489150503),(249,136905507012789),(257,11409670190),(263,13825319009),(264,8855085744100032872480),(268,96719378794449253836382240),(269,1135043461982658740),(272,6368939076971017257972522568499240),(273,16107970704),(275,5760432135305116262818064030212122),(276,7870515857365493512154195773849632),(277,1116998272919207993),(278,8892389115899508342959),(279,824258249356419210),(280,13355929156955920883791),(286,1441187618913386528),(287,105563586428961),(288,102816619348082),(290,15975961310911032279054),(297,1040445325121503367),(299,990912328102002771),(301,12618608887587232473170),(304,747788327911460538984306098190),(306,1842034374364004401),(308,1139544311152943261),(318,1139531664554606765),(319,132504641503404),(321,118209782390931),(326,1117024658647949391),(331,707145415577936006),(332,1103514962096447634),(335,16711065689),(336,13651108582384393183282),(337,64987289796530653948436616),(345,846824134927031085112714854422),(347,74962367014719950362878150),(354,113259563843727),(360,8855473096552094556231),(364,824257699600760999),(371,1139544311153041589),(374,37783101309053563839307835),(380,8265006121920630620221),(391,131951059542065),(392,131954281414705),(393,886401642377635721902182555727),(394,111829881506892948957519927),(399,626472923812699174713666248794),(400,4722911482202070384665),(401,73753441096003036688851100),(403,1008910232930418721),(419,132506856480937),(420,136904768757913),(421,4612122917624860639257),(424,1121528812863389868),(426,8043627195683057139855),(427,15033565217),(437,220457719136328),(447,1121529913650462901),(448,1139534414541709485),(449,76473708765686172778922184),(451,131945757810735),(453,117659959230487),(454,1612416770911297606),(455,4722884455657577693222),(459,72541969292404120854429728),(460,8486434630093356777606),(468,905332936777318548),(470,8154379702874804502676),(478,134702725243034),(481,113812004266123),(485,15839379553),(487,69520835551139058686623766),(489,576514084724908058),(491,9187582064222900224168),(492,1080977172481572918),(494,995415378242396298),(499,136349642924089),(502,1013396237553090696),(504,60150922525369571753476231),(515,16913268865),(516,127556637737062),(518,9150553435097082110009),(519,8855419025870922981469),(524,1139514622124163105),(525,6937183316949163393809462680215574),(526,75264192524144450668519590),(528,846853145309220565352855535686),(531,465519862336850895076083253388),(536,133605830926517),(540,1094498968963309715),(541,4462669912695872074095269986320417),(551,108202698242195238399959087),(556,1966295),(566,119861331779735),(567,6235720158076627738769),(568,136354542829625),(569,1085473071701917756),(570,601709892007974833099011104906),(572,981886983751221391),(585,1837521980254421017),(587,113643491624268673533354039),(588,96722588789153246367678496),(593,105563586494497),(594,824257699600761002),(595,106113073422369),(616,134156727894237),(619,73450582465323217091780786),(624,12617969311017995788313),(635,15975704609030874193934),(637,9150404786065225777184),(642,113643749955257344492765209),(647,121510733349021),(657,1035927981598785704),(658,1080977173152661568),(659,133605831188693),(660,1135028616763613340),(671,136901748514982),(689,8966176092743968186543),(691,6937183316949163781141020933742614),(694,134702188167317),(705,1837521980254511180),(708,891425031574052344718489616454),(717,15838486607),(723,100615582834826),(727,792338148881836467957459779616),(734,136905574064289),(737,563013732679901244),(739,37783101318056363772248104),(740,9335147007963584495797),(741,12953550881),(747,1058458625931321514),(752,73148867591322213893497014),(754,76171477306278366437277864),(758,36574175444400737622622240),(764,139104932995265),(766,9335174024610325127337),(771,8855446079355061403737),(772,136904768757964),(777,9187573052623585460403),(781,12987624843750588809241),(790,297140974715081595626671513649),(801,1121531011081502901),(802,1139545409590984885),(809,100617260572810),(814,869293695404605597),(822,8670811988391068262553),(833,108208011521560239842902054),(836,3539072),(837,563016481593196636),(840,563009333223759931),(841,544997684231733304),(843,1572993),(845,788216256721461387),(847,213856219643910),(849,216055242899462),(850,213308745809960),(851,136349643120727),(852,222652312666118),(853,224851335921670),(854,224853617901608),(855,3449143),(856,299615645646426766220542205984),(858,3547451),(859,3383424),(860,12282150963),(861,1098993770350174322),(862,8043627195683929735324),(863,76170591646365303897948316),(865,3514653),(866,1089950282312196175),(867,3318049),(868,3350817),(869,33851841631294956146851856),(871,3187043),(872,213310893555784),(873,3187015),(877,8560329705972183711912),(879,316932297315451575566866890784),(881,134702456807590),(882,3547439),(883,139104932790485),(885,34456378341592113233592338),(886,139104933011672),(887,8633913996644156039340),(888,1121515066753458342),(889,3449175),(890,2332704912893443004169322554933273),(891,100617394970796),(892,103916399558813),(893,83571004678233),(894,3547447),(896,3416379),(899,599232802376341099175820443793),(900,1135043459431538720),(901,136355616710823),(903,1089975026156232870),(906,76473487328187845711339570),(907,3547457),(908,218258695880776),(909,195168951697480),(910,16175046873),(911,131954348662863),(912,222656742391880),(913,224306009833544),(914,139103321989277),(916,11806479192865622130736),(918,3481935),(919,3514703),(920,186372858675272),(921,1053962173196869770),(924,963870386218524806),(925,3514711),(928,1008912429940408353),(931,3514715),(935,1090000867430719627),(937,8670987648019868377263),(938,8486339991271142645818),(939,3514721),(940,563003285842886688),(941,133602945179798),(942,1824024375511933004),(943,133603213631638),(945,37783396502000237560561704),(946,3383655),(947,3449191),(948,3481959),(950,1103480874954039442),(951,117657945956491),(952,3416427),(953,3481963),(954,626472924476808986263375126680),(955,117657945514073),(956,65894353330339971014918343),(958,579421832480597857292998754439),(959,5132006769239407813601146998415408),(960,76472675203001665288863776),(961,139104060407989),(962,9298122867041077305433),(963,3416435),(964,3449203),(969,1058470171944280203),(970,9335146978822566682758),(972,1139531664017686696),(973,16107815056),(974,8892371075658583056529),(976,9298276029017135185952),(978,111834788881267204559659058),(979,139101174210713),(980,576496490458251296),(981,1974377),(982,623993417178057513059625566343),(983,3440768),(984,3473536),(985,38689869442725882091987023),(986,9298240006267967610955),(989,1080969473349263407),(990,9150404794861318774800),(991,2596455474971368998528150712025120),(997,1035907086716551247),(998,76171182140359338062487722),(1000,11745321099),(1001,72542633366190176977952815),(1002,9335174031211019157671),(1003,8265123232005697019962),(1005,1080969467712102432),(1006,7896044216647773003834),(1008,4722852930459380867114),(1009,111834271908550282834534450),(1021,9335142475223409205418),(1022,100617461899411),(1023,563013732679901276),(1024,16913465473),(1025,1013430876128878737),(1026,4543735158883150515102715354742816),(1027,96718677764131256539545629),(1028,1134992874514653275),(1045,1080959577744744497),(1046,9150639005139001606187),(1049,8965694149300729634845),(1055,113812809572518),(1058,8965964399368870273158),(1059,1139547611231699154),(1062,563003285641101341),(1064,11806479192865622130720),(1071,16107307087),(1073,11806425149670160719904),(1074,8634058124473125273682),(1079,12987070831177367224352),(1087,130302598029450),(1090,8301958157414907936913),(1100,1008911881928704047),(1107,1058470168991252614),(1108,9150620988537844391975),(1113,5030639291597622239972017665597608),(1119,1121520017038581905),(1120,562985690770702365),(1121,138554573168781),(1122,3449209),(1124,1094503917638443206),(1125,119311441690777),(1126,7084252354570109820987),(1127,13872496542763753201752),(1129,576527280542253112),(1131,1135044011537260713),(1132,16107307105),(1133,851275448067432584),(1135,11745411211),(1138,544999334170386520),(1140,9150666051479267770566),(1144,100617059221639),(1145,100617059246215),(1146,1094478076094898346),(1147,842273747041968275),(1148,126457662332999),(1149,3506304),(1150,8855301932278463569979),(1151,129204092354606),(1152,12282380311),(1153,563013731606028348),(1154,1094477525801844870),(1155,11437526296992653131814),(1157,4722848418613416312911),(1158,76171477315285562806427817),(1159,316950433453541330714326736956),(1160,139104596893867),(1161,9335137998014074421417),(1162,1139547611231568050),(1164,3121505),(1165,1121528812594954408),(1166,2892097),(1167,139104395624616),(1168,102814874558598),(1169,113811198910599),(1174,127005875364010),(1175,316932297315451575566598406158),(1176,544971292731113504),(1177,810744151469572235),(1179,1121524965713928361),(1180,136345952133207),(1181,136354474958935),(1182,3416445),(1183,136905573982361),(1184,1094477526070419594),(1186,12953542829),(1187,1121529912374952103),(1189,842273747645841542),(1190,623994324019996184319509495980),(1191,1062978718233223343),(1192,1094504467595583658),(1193,3416411),(1194,2842967),(1195,76473745663672971553325268),(1198,1139547611231748312),(1200,626464157735231702525732356240),(1201,16644833409),(1203,16980517069),(1204,119854485659731),(1205,8966176069101917806726),(1206,1085494517078286505),(1207,15101075609),(1208,103916131229862),(1209,1044962120432017583),(1210,1040432130981970062),(1212,15503646766),(1214,128650578813027),(1216,76473745663676820716421307),(1218,66196252509633430609363084),(1219,102816082436235),(1221,100617059377294),(1222,102816619372691),(1223,73450914551752541345202310),(1224,3481969),(1225,16175046861),(1226,1135030266030686301),(1227,129206173802669),(1229,9298167937122211668057),(1230,113647513122576329358581816),(1232,1089973376687399081),(1234,1933424),(1235,8929206034050524807266),(1236,105565331071033),(1237,136904701575369),(1239,3431472739662302363654),(1240,4722888963654446407730),(1241,13872496542762679066649),(1242,138555109056627),(1244,50780788071051228687237254),(1245,15200693613227128782880),(1247,1116998270905163831),(1248,15772475506),(1249,14020088512500852293692),(1250,108202661326189092844003375),(1251,124258908258418),(1252,129207784136843),(1256,96718677547955175890878481),(1257,930969599633454664084024131609),(1258,1139544862318485724),(1259,1053944579131539622),(1260,1139544860908806312),(1261,9187577560622870315190),(1262,1117027414004408500),(1263,136353804386393),(1264,13208620921142909927527),(1265,103915594293390),(1266,9335169527061367455956),(1268,11585073225236054728730),(1269,109411771653779054783848495),(1270,119857236893723),(1272,132506990731465),(1275,129204361502859),(1276,1612416766616289350),(1277,12765664862997775466522),(1278,71032730812578761746522250),(1279,779210707002597512),(1280,105563317608481),(1281,14020088508102268911676),(1282,83568722632727),(1283,56826413324833400558870668),(1284,127005338247303),(1285,136904298930380),(1287,136904768684149),(1288,8486524694388450672815),(1290,139104395559032),(1291,7084369463005371957271),(1293,1094477526070509718),(1294,1094477526070542490),(1296,139104060383445),(1297,954875282531164297),(1298,11142698173774585741350),(1299,977398780709625990),(1301,1094498968359362743),(1303,12765664863547799822362),(1304,563016481593032760),(1305,576514084792107040),(1306,576511335945879578),(1307,139104932995244),(1308,1094477526070583465),(1309,27506161805062804009533446),(1310,1099011915513651410),(1312,9335146978823103701131),(1313,9003105606939157643476),(1316,16712081639),(1318,123709622419609),(1321,1085495068109471917),(1322,134702725243050),(1323,7379454322192350847116),(1325,1099011914909311159),(1326,71032730812578761813745834),(1327,136905372819636),(1329,119857237680263),(1331,1085494518957400233),(1332,1837521979918901324),(1333,5792966772361025167496),(1334,3408000),(1336,4722830402015615115286),(1338,8670987639222433071242),(1340,576529479565672540),(1341,100616656593031),(1343,106115422724249),(1345,4722884429266077171738),(1347,576491542320398358),(1348,436899747295928345),(1349,12618090910408099020822),(1351,128104850071694),(1355,576527279736946744),(1357,1139543211641249949),(1359,14161469587),(1361,136904701575337),(1363,1121529913046130869),(1364,73450914556265487358607560),(1365,8560329705974331457736),(1366,1040455772629491847),(1367,56825306493165181198278796),(1368,129207784546474),(1369,105556874756128),(1370,1139547611231781084),(1371,12282355881),(1372,76171514204273412018700455),(1374,1121529911972389045),(1375,8043645170493577388096),(1377,13208954254035520340038),(1378,8707921672962785788108),(1379,1139544312227045589),(1380,15101075601),(1381,7084391982655930638369),(1382,1139544861915750605),(1384,13873000952519625441368),(1386,12282380423),(1387,8965964399369407144070),(1390,133605831123122),(1391,9335151511563212128460),(1392,1842040971433844776),(1393,8670987648019867975723),(1394,9187573055923462873301),(1395,26297235985448724523532298),(1396,111829881547431942942285874),(1399,576496490189815840),(1404,9187577554025263325362),(1405,1139540462862344379),(1406,113643749955257344492838937),(1408,576496490458316832),(1410,16175161517),(1414,76171292834334579537576138),(1415,96218677207186),(1416,225331384385924658206408327174),(1417,1666466560019808338),(1418,138546317598781),(1420,16711876725),(1424,11142761253862692487215),(1425,139103053611165),(1426,9335169527061367455961),(1427,16175128745),(1429,139101174235293),(1431,76171477315286115515269330),(1432,1094504467595583690),(1434,1139544311555645621),(1435,139102986346675),(1437,1085496717980950733),(1438,133605830647955),(1439,12953297041),(1442,1843278),(1444,12766200854575686836250),(1445,127008761258150),(1447,1121523314097250473),(1448,8929066404872709161106),(1449,1139543212648243404),(1450,846779546028187787),(1451,1058449279075721355),(1453,96718677800186443045756969),(1454,562985691509030944),(1456,12618036865563303231567),(1457,4612208489316584267835),(1458,76171182131347189529133243),(1460,16175128777),(1461,9335169527061703000269),(1462,129204361732238),(1464,133603213631654),(1465,133603213631527),(1467,9334894773395344654475),(1469,113811735830663),(1471,9187564045425740357849),(1472,1085496717980852429),(1473,136905372631213),(1474,136903762043084),(1475,1121523315976511686),(1476,8560329705974532849870),(1477,136903761952921),(1479,136905372786904),(1480,136905372664009),(1482,1139541013624946888),(1484,11806479192865622065184),(1485,1139539913106481325),(1486,1139547609687875765),(1488,8929070911221921120426),(1489,576524531696156754),(1490,1049465170840576134),(1493,111611974123661),(1495,1139539913106366621),(1496,136905372663977),(1499,8080516175280025903165),(1500,127558851780647),(1501,123154966519841),(1503,576524531696025650),(1504,136905506881717),(1505,1139539913106628796),(1507,9335174031210750632136),(1508,139104597278893),(1509,1094478076094898330),(1510,1121529911972421813),(1511,1932092074401251350),(1514,16711065705),(1515,1058462474557808840),(1518,932325396946477190),(1519,109417084915129649931706447),(1520,1094498968627798197),(1523,779210707002597518),(1524,1121523315976298665),(1525,121510599155912),(1526,1121529913046376658),(1528,1117015867454570701),(1530,1094477525197996179),(1532,16980517099),(1535,7969808679346547925128),(1536,1121523315976560841),(1537,3506368),(1538,626472622208523650349258932396),(1539,1062978718233125037),(1540,12618090910408166268950),(1541,12618090910408166268998),(1543,1761376),(1544,1139547611298881761),(1545,139104932790453),(1546,1139547609687883957),(1547,508942495779250208),(1549,1139544312226742453),(1550,576493741612023834),(1557,133604757184693),(1558,123158188392481),(1559,34155733450805529318686769),(1560,12765561280206010277917),(1561,114857140314786375599358012),(1562,74962367014719950362837190),(1564,8375664078813198925959),(1565,1062978718233125003),(1568,1116992773347090489),(1569,1058448728716075162),(1571,1094503917571096746),(1574,11745214507),(1576,11806479223652350337056),(1577,562985691509047338),(1578,1747432393037717551),(1579,123709890822301),(1580,96718788228419618550841369),(1581,1819489987075645487),(1582,102816485294234),(1584,133605831155925),(1585,842272097640358027),(1586,113811198918795),(1587,1094503917571219669),(1588,981904030141407378),(1589,131957099831405),(1591,8670987648019868237962),(1592,1094478076094660755),(1594,8117414157133615882380),(1595,1049426684309282956),(1596,788217905988903047),(1597,1085496717980573866),(1598,1121529913046163637),(1600,127005338452137),(1602,134702188298408),(1605,96218677100583),(1606,74961998034765641493454996),(1607,16107962512),(1608,98416425255046),(1609,8966135548799832473746),(1611,127005875363990),(1612,8523413684433464967302),(1616,111829918476942290041921591),(1617,66496823744058005826723980),(1618,11437499272096421175334),(1622,127008760782983),(1624,123158188490785),(1627,108208048433055081740124230),(1628,136905372827849),(1629,12618554794363924963398),(1631,131956429406352),(1632,113259361722383),(1633,1008925627905581208),(1636,1139547611231518873),(1637,76170370280882236046180384),(1638,792352656434416219274722344992),(1640,923325895078453384),(1641,1080987069697146934),(1643,16107962447),(1644,16107962574),(1645,127007485976711),(1646,127008761045127),(1647,1040455770481770634),(1648,12953264273),(1650,16107815009),(1652,105563586043937),(1653,16106922063),(1656,846779546363879592),(1659,96718788444595699669467183),(1660,4722911482202137485337),(1662,824256600088977543),(1663,16174653611),(1664,102816283992218),(1665,109420848037343917704527946),(1666,8523413693231168536710),(1667,1094503917571063974),(1668,927847086019059776),(1669,123158188458017),(1671,995415378779332754),(1672,16980517037),(1673,1139539913509134509),(1677,111225640025577860217970735),(1678,11585257889863274291250),(1680,104581012674759272432328730),(1681,119859250946183),(1683,106115422920864),(1685,761196308224680078),(1686,7637740269370015424657),(1688,1058470170803527855),(1689,76169041687463665823301664),(1690,13208904651218371756102),(1692,846816880043501910492797386774),(1693,123709286932626),(1695,96218610016391),(1698,96217066512527),(1699,1843290),(1701,11745288327),(1702,130304208887976),(1703,15503646895),(1704,12282355878),(1705,130304678682797),(1706,1085496717980590253),(1708,1103484724587069579),(1709,130303873360038),(1710,8892384613396641079462),(1713,16980123835),(1714,1310849),(1717,9664471119),(1719,16712081577),(1721,132505715507404),(1723,3408064),(1728,9187460452737296728210),(1729,11142342363015744405542),(1730,1094503917571219657),(1731,9298276039463032750258),(1732,13208386729564038815782),(1734,1058470171138973835),(1737,127005338443918),(1738,1067481767030939814),(1741,1085496165540421798),(1742,12282093703),(1745,9187577558970112794774),(1746,66498779342142890883367052),(1747,9150666051479267508390),(1748,65893393987035604089716874),(1749,129205167054990),(1750,76473487305652255388516522),(1751,1695834),(1753,1121523862846480534),(1754,16376463480),(1757,13355924648408021327914),(1758,981870491076845706),(1759,73148683038287243408384145),(1760,932341339865055368),(1761,8744815150663501963406),(1763,118209782366361),(1764,869278850453962888),(1766,16174882985),(1768,1089984369185931377),(1776,129205234262191),(1778,810742501195522185),(1779,1581089),(1780,16309346410),(1782,6899906535768945041562),(1784,102816619511955),(1785,133603213631623),(1786,16107962497),(1787,842273747176317063),(1791,15033032721),(1794,103367622207080622914215958),(1802,842270998598623371),(1805,118209782145048),(1808,127005875388591),(1809,1040434330542112918),(1810,69823804974949733793865862),(1811,8389369885),(1812,563016481593065532),(1816,986391134476779675),(1819,15503081578),(1822,9187451396604002271292),(1824,1139513522210095258),(1825,576504187979350030),(1826,100617059377302),(1827,846779546028318867),(1829,100617462005907),(1830,139104933011688),(1831,8486484121854260568154),(1832,8633913992245572591751),(1837,11437787536558037327910),(1842,134702725259445),(1844,123708011675793),(1845,1099011913835569335),(1847,1824026575072108616),(1852,127005875183751),(1853,837770148085809267),(1854,222109000056931),(1856,846779546430816403),(1858,63145794043468081231188187460934246448),(1859,13208337187768711438383),(1862,8523413693231168536719),(1866,136905574195431),(1867,16175161549),(1868,136905574064281),(1869,9187573052624927580329),(1870,1085496718450811092),(1872,1121520017038639257),(1874,1085496717511073962),(1877,8966135553199758000274),(1879,1396207697397170198),(1882,12953297049),(1887,1013430876128936089),(1888,132505379897513),(1890,136904768585881),(1891,1121528812057993369),(1894,1013430876934217881),(1895,1139547611231649980),(1896,4722884429816101527578),(1897,4612194960923368480800),(1906,1067481767030939687),(1910,508942496047685664),(1914,138553095626845),(1915,9298276025712023183453),(1917,1134960438518939680),(1918,1135026959375073312),(1919,917609),(1921,139101979648157),(1924,9187577550176570228888),(1925,12282355847),(1927,134154512908402),(1929,4612231007314721300512),(1933,130304678666394),(1935,102816082665614),(1936,75264229273503114548084790),(1937,3288653839),(1938,113813010628679),(1939,73450582451812417874051225),(1941,4722884447410435317786),(1957,15033966779),(1960,96218677125259),(1961,1085496717980688557),(1964,846779546565230738),(1972,737358),(1974,9187564043226314358990),(1977,13208954180916923195430),(1978,1139547606465912911),(1982,1139543211641364653),(1989,76471494642922090335502368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088121 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6641da83d50991 0x4cc00886ab0ec2 0x53c29c866902f2 0x105c29788130102) (w 0x39c34b852b102e 0x20543ec80ed01d6 0x35dc3c387470a5a 0x1ae45df4179822e)) (q (w 0x1d2c1ea85010882 0x242c69081330d3e 0x14e433481790b4a 0x14bc4098081029e) (w 0x20842958817082e 0x3ac07381170d2e 0x14b440a87d901da 0x156c5c341798e8e))) (q (q (w 0x3c0c5d7863f06e6 0x17f460981ad1792 0x208c23e837511f2 0x1cec7028c0908ce) (w 0x45c34b88fb02f2 0x20343ec8821082e 0xc4295852f102e 0x5e6040852d102a)) (q (w 0x66641182e50641 0x6c65e481d50c42 0x66631086330331 0x2bc41182e513a5) (w 0x2754566881b103e 0x202a0d9c0310092 0x6cc40e86ef13d6 0x6c40cc86810b82)))) (q (q (q (w 0x20443b887af118a 0x1f6408b8d770d2e 0x14bc40b8813101a 0x9a429688150a56) (w 0x5e6018808102f2 0x6663f485051161 0x27ac3f285051129 0x6bc6ad880b0332)) (q (w 0x1dc437e88c50582 0x35dc34487af0b82 0x18844df8b450d0e 0x2f240ea8baf0682) (w 0x5e450280310a56 0x1c9434b852d102a 0x141441141998102 0x26fc3d788c50fb2))) (q (q (w 0xf441b541b18d2e 0x18bc2c7878f15be 0xdd41d0843d0af2 0x155c208846708c6) (w 0x6c4310806d0c32 0xb041378271035e 0xad433489bf150e 0x1cec34486fd0bf6)) (q (w 0x6c6502869711f6 0x6c4319814b00d9 0x174c057414b856a 0x244a057c031156a) (w 0x59a0d8c5cd158e 0x2bc4118b450d2e 0x6640d682b50296 0x204392803104d2))))) (q (q (q (q (w 0x124296881502f2 0x1c940cc81ad0296 0x5e4040803104d2 0x2082057c52d102a) (w 0x52e34b8a8704ee 0x20540bc8a05137e 0x20439280af0a5a 0x66616a87ec82cf)) (q (w 0x6ce3f282d510b1 0x1e1c0d98ca11041 0x14ac5028d770296 0x2bc0bc852d102a) (w 0x6d631080810e4a 0x6cc1598c090331 0x11f447d814b0e76 0x1c9434b81b50cca))) (q (q (w 0x5e450280af02ce 0x20429688150a56 0x2043d380af901e 0x1dc6f2811e8297) (w 0x5c400380c3046e 0xdc406f814902d6 0x200a061c64913ba 0xc40b8896100e2)) (q (w 0x59e04080af031a 0x2bc0c68f031d7d 0x15e20bcc0310102 0x2e40d7882d15a2) (w 0x1ebc37288c5048e 0x11f469183950d12 0xdb41f2854902da 0x14ac29685e30f76)))) (q (q (q (w 0x8ec3108697031a 0x3afa0ccc52f1982 0x1a1c0a581990bb2 0xc4057818d0d0a) (w 0x7146ca41998102 0xc434381991016 0x155409a8c928333 0x34ec296852f0332)) (q (w 0x2bc0c6896101ae 0xc434286390102 0x39140898548826b 0xb2c0d782608333) (w 0x2bc52681130bb2 0x202c2a4852f1982 0x34ec2ab8c930332 0x1b9431c896101ae))) (q (q (w 0x52c34b81350d12 0x1a140618179035a 0x204057818d0d0e 0x16fa089c52b0062) (w 0x5b45d5807700a2 0x6bc341419982d2 0x5b20dac2c70367 0x41c0018d2300ee)) (q (w 0xdcc01c81b5024a 0x174c0cc860f149a 0x1ebc3b381130b9a 0x18e40a586970a5e) (w 0x6b409a896101ae 0x1a1c34280c302f2 0xc404080af031a 0x11e203bc52d0a56)))))) (q (q (q (q (q (w 0xf94052816d18ea 0x6b403b80331006 0xc4295868702f2 0x1de04080af031a) (w 0xcc040818d19a1 0xc440140c3815e 0xc406188028227 0x176452640c3815e)) (q (w 0x63401885490bea 0x30c1118081015e 0x20403b8341035a 0xcfc06e816680ef) (w 0x30e04080af0356 0xc40618ea100ed 0x1de04080af031a 0x2061bd87cb05a1))) (q (q (w 0x206a057c6c51169 0x2efc23382bb0ad2 0xf6404080af082e 0x1cec3b38815117e) (w 0x7a447d87af0a7e 0x2d1431086970afa 0x2ec43328d630cce 0x1dc296852f1546)) (q (w 0x2062958031063e 0x2be2a4819110bd 0x6b43338599168a 0x30e0188077173a) (w 0x40209acb9502b5 0x18fc33d83731786 0x23e4032835a8203 0x205c3ec88211022)))) (q (q (q (w 0x1c5c0808687060a 0x1a2440a838b0e76 0x16740f4853f11f6 0xc4296852f0b26) (w 0x128c34b852b00ee 0x208447c8a8a80cb 0x1943334101902e 0x1bb40d680810cca)) (q (w 0x30c0188077173a 0x30444c0855680cb 0x14b431989571c9a 0x106a040c0770a56) (w 0x23ec40a838b0e76 0x30e2c981e90a7e 0x1cec40a88f900e9 0x358c34b852f11f6))) (q (q (w 0x1d6296852b00ee 0x2aac50585d30ab5 0x30c25a852f00ea 0x11f425c84af0102) (w 0x14ac03b8d630d2e 0x152c4d340758a5a 0x12e406184b51556 0x16e40ae414b88fa)) (q (w 0xe2c164826f05ee 0x23ec39d856701ce 0x1d4343814b0ab2 0x14bc06186630c42) (w 0x358c34b80310a5a 0x20425c847d00ee 0x1945a2852b095e 0xc45ce81ad1ac6))))) (q (q (q (q (w 0x36fc42f406580ee 0x206431881080eb 0x15418083050832 0x16ec2e988031016) (w 0x2546ce809900b2 0x1dc5a280750062 0x1a5c35b870d0a5e 0xdc408940598a56)) (q (w 0x388c1c1876f0f36 0x19403b852f0b2a 0xc1404040958a5a 0x19242a4868502e6) (w 0x14bc1ca8a2706de 0x1a5c35b870d0062 0x37c400440c38a5a 0x1dc0e48579012a))) (q (q (w 0x7ac3e985ee812b 0xec2089c6970afa 0xde01b80a50a8e 0x1eec11f87a90a49) (w 0x151c22b414b8d2e 0x38640180a901c2 0x44c0a580370706 0xc0418283330cf6)) (q (w 0x1c4e48053086a 0x2ac463785bf0b82 0x30c04a85590b72 0x14bc5a280751016) (w 0x19434b86b70ef6 0x1dc0d680590a5a 0x1e204ac52b0062 0x44e05380ab0322)))) (q (q (q (w 0x37443e282a10f8d 0x9c164826f0226 0x14ac296852f003a 0x44c3dd414b8006) (w 0x15e42be81eb0bde 0x16ec2e084050296 0x1e1c34b8b450792 0x15642a581c71aee)) (q (w 0x14ac297800318de 0xdb41b883828297 0x202c02c80950296 0x1dc5a281ad00ea) (w 0x14ac34b86b70ef6 0x298c5a8405980ca 0x1eec5904095800a 0x14bc2ca80370af2))) (q (q (w 0x20611f80808297 0x19ec0a5838301c2 0x27243a785590ba6 0x2d440a3804f00aa) (w 0x1b9435b870d086a 0x30c18286970d12 0x1646d68333012a 0xc40d680751016)) (q (w 0x14ac03b852d168a 0x151c054404f80ca 0x1e42dd867b08ae 0x14ac29783710792) (w 0x38603b83330062 0xe0c43f8595006d 0x204070c0e113ca 0x202c01880bd0196))))))) (q (q (q (q (q (q (w 0x1adc3868b4500ea 0xccc18280650d2e 0x1c637855900ee 0x382040c52b0a5e) (w 0x1dc19980650062 0x14ac2978c6f0ab2 0x182c4318abe81c3 0x2fc0708821047e)) (q (w 0x204181826f019a 0x1c63780990a96 0xccc04a80c3009e 0x16440a8dad060a) (w 0x1d44058d770f0e 0x1dc5a28031035a 0x1a5c35b870d0a5e 0x207c29680650a56))) (q (q (w 0x45c1948dac809f 0x13e03b8031009e 0x3a34682801d0225 0x76296852f11d2) (w 0x204402ccd1b1035 0x16441140819152 0x28940d7801d1022 0x1b9405c86b70ef6)) (q (w 0x207c29786970d12 0x174c2d9864906de 0x85c34386850b82 0xc40d680751016) (w 0x13c0f78077168a 0x11200ec52b00ca 0x1a5c12f8359058e 0x207c51281af1022)))) (q (q (q (w 0x1b9400e830505ee 0x1adc344880b0e1a 0x2d140d680750d2e 0x7bc295807700ca) (w 0xa34344401d809e 0x202c0cd8cc1048a 0x7bc00e832906ca 0x14bc0d68075009e)) (q (w 0x2d14032852b00ee 0x13e6b18076803b 0x6bc6d382c70101 0x1dec372881f144a) (w 0x1a5c35b86891016 0x7bc10985b3009e 0x2cdc19685c105fa 0xc400e81a90f06))) (q (q (w 0x22b200ec06500ee 0x2da027c8910fc2 0x393c44740758d2e 0x1d443d8893019e) (w 0x7bc2d18aab009e 0x178c52a81a906da 0x1a1c3428c050b82 0x1a5c3d787670ab6)) (q (w 0x1d601980ac809f 0x8fc040c2111021 0xdc41f284c100ea 0x151c59285e306da) (w 0xc14199832d035a 0x1a5c0188077009e 0x14ac0328b45003a 0x20203ac52f0a5a))))) (q (q (q (q (w 0x402040c23f0d2e 0x204440f84fb0932 0x1cec35b870d102a 0x202a04ac69711f6) (w 0x39c1c581bb0fb6 0x14bc0b98197012a 0x2042a4852d0a56 0x13c182833300ea)) (q (w 0x14b429580770a5e 0xc4032801d168a 0x39a41468134809f 0xdc459b8e410252) (w 0x20542f08c0506da 0x13c08b8afb0652 0x14ac2978b45003a 0x14b403280770062))) (q (q (w 0x4a46908814803b 0x254c03b852f05fe 0x14b429583631aee 0x22044d888ae809f) (w 0x1d634b88170fc2 0x21a443589b110e9 0x2e84533815c8103 0x2cdc040807503de)) (q (w 0x14bc027826f0f32 0x1a1c2e0855b00ee 0x1a5c01886850c42 0x14b400e852b06c6) (w 0x225457e87e4809f 0x1d634b887b10b2 0x2062518803047d 0x206c1f78f23071d)))) (q (q (q (w 0x13ec3d48a6711f2 0x204440e80810772 0x1cbc182855b1042 0x14bc34b88fb1026) (w 0x6b440b852d102a 0x13c19683290666 0x745b5852b00ee 0x745fc80650062)) (q (w 0x18e452d84fa803b 0x20434b83051d82 0x19400e832d035a 0xc403b83290666) (w 0xd1c03b83291022 0xcb40d6801d0362 0x1a0a027c96700ee 0x218c40f40958eca))) (q (q (w 0x70440580950e1a 0xa3c08a82c7035e 0xc0a05bc52d0a5e 0x24482824b08de) (w 0x65c4c38d3f0156 0x9ac43187bd1016 0xd6c1ae806b0456 0x1a5c182801d00ca)) (q (w 0x6b40f3804f0652 0x1aa05cc077065a 0x1ae34b835b10c6 0x208c40f89a91339) (w 0x1a5c0358711118a 0x13c05b84fa817f 0xcb40d683290d2e 0x1dc032801d060a)))))) (q (q (q (q (q (w 0x234c08a8044816f 0x206a061c6971046 0x2314411881f119e 0x11f434b80c30f5e) (w 0x19405b81730a92 0xca419681ad003a 0x1a04310804f00ee 0x1dc19488110062)) (q (w 0x1dcc1188de8816f 0x152c2ab88170f62 0x17042e9867b1486 0x742968371016e) (w 0x1dc19486970a56 0x20ac4dd40b7968a 0x49c0b98197012a 0x4145b881af03ce))) (q (q (w 0x287469d8a630892 0x15542d9846d018e 0x296c51c82c91cd6 0x14ac296852f051e) (w 0x207c6f48058812b 0x1ac38989911046 0x208c47c8d3480b3 0x30e3b2806b903e)) (q (w 0x30c38680b90499 0x158c10987530a96 0x16942e080591016 0x178c04a88150a5e) (w 0x1a5c027867b016e 0x14ac19681ad0652 0x19400e83050666 0xccc040852d00ee)))) (q (q (q (w 0x2dc03b83290062 0x8ac526816080b3 0x25606380c1153e 0xe432980b903d9) (w 0x6b4344871706e6 0x2b1c0408697065a 0xccc05b801d00b2 0x2e601880770652)) (q (w 0x165405c81151881 0x2404a861f0aae 0x1c5c1ad8373120a 0x19419681ad0d12) (w 0x2b1c04083050d2e 0xccc05b801d00b2 0x25601880770652 0x2e6620876f0ebd))) (q (q (w 0xe5c0918a41020d 0x2e452688030072 0xdcc04a800701ca 0x6b4344871706b6) (w 0x13c2968065065a 0x2b1c04083050d2e 0xccc05b801d00b2 0xe601880770652)) (q (w 0x1a5c01c8df309f5 0xc419480b70102 0x7418280770666 0x37cc05f403980ca) (w 0x14ac5318c431016 0x1b7c01b882a812b 0x7bc5b881af03d2 0x1dbc47b80790132))))) (q (q (q (q (w 0x28e4164880b020a 0xde34b852d0a5e 0x8ac1ad80c30e19 0xe6c34b8037102a) (w 0xde297852d012a 0x84c6d582c50135 0x33045b9892e812b 0x254405882b017e)) (q (w 0x155430780371006 0xdcc01c8ac50a96 0x1a0456386210102 0x74032852f00b2) (w 0xcb40d68333060a 0xca434b852b0062 0xde05b804f00ee 0xdc03b83291021))) (q (q (w 0x2f2a01cc363006f 0x206c35880451282 0x13e4118de9103e 0x1dfa02cc28f0d79) (w 0x13c40d825f02e6 0x202c4118de9103e 0x16942e682170426 0x1a1c2e080391022)) (q (w 0x1dc032801d006e 0x183c52e404f8062 0x14bc027808185fa 0xdc34280770a56) (w 0x133a027c01d0062 0x234c543895308ba 0x26a440683b91aee 0x205434b88171046)))) (q (q (q (w 0x14ac5a28095903a 0x4a417e826f0a5a 0xdc34286210602 0x19401c804f0062) (w 0x14ac081406580ee 0x1a1c5a286970b82 0x7bc01c804f0062 0x16201cc03700ca)) (q (w 0x7401b803901fe 0x1c5200ec0770a56 0x7413e826f051e 0x25201bc03100ee) (w 0x14b42f08ecf06c6 0x2f2431083810a56 0x9bc5cd8f7d168a 0x1a1c78d812904fa))) (q (q (w 0x1dc00e80310662 0x2ba4452401d806e 0x220c45a8891115a 0x30244aa8c308063) (w 0x1a3c53c4037882e 0x13e291800e8073 0x3c2202cc9051885 0x18cc66486ed1416)) (q (w 0x1de3da84c880cb 0x2566338d8506e5 0x38c04dc2ad02d9 0x204205bc00700ce) (w 0x4ac53640b9822e 0x206c3f18816817f 0x207a066c8150187 0x228a067c2e50d26)))))))) (q (q (q (q (q (q (q (w 0x386425889d1da6 0x1d7a07fc73b08c5 0xa3c5158eab018e 0x4161e28c3a8207) (w 0x1a42089c2050499 0x1c8a08acb5d0bd6 0x1f342dc412389de 0x4d648e88508257)) (q (w 0x28ec3b0862502a9 0x52e1dd83b90d52 0x1d8a0aac2851d55 0x104c485415b83ea) (w 0x4ac6f0415d89da 0x14ac00741618426 0x28cc2728a6882cf 0x2bba0bcc3f90926))) (q (q (w 0x49a0cbc25905c2 0x121c232419982c6 0x1b0c113419b86f6 0x13f447d884d1602) (w 0x6d616d82c08363 0x79e1098a550cc5 0x29520f6c48f09c1 0x7a44eb41f18426)) (q (w 0x138c3c041f5834e 0x93c1f985be83ef 0xb94247878083f7 0x1a5c3288b0083fb) (w 0x5444e141ff869e 0x163c0d6415182a6 0x7d60fa85f682a7 0x14fa100c30d1865)))) (q (q (q (w 0x13145df420b839e 0x188c13b8e291da2 0x85e68388208423 0x89e27284e70da1) (w 0x20620c1c1830fcd 0x3bc41e42319466 0x17e44b1423f8fd6 0x200212cc697048b)) (q (w 0x9646fa406380c6 0x18c6b24259803a 0x98600e8063880e 0x98434b824500c5) (w 0x152c30189c680c7 0x9640ab42458822 0x104407f406380c6 0x96648a882082af))) (q (q (w 0x2082130cb851825 0x19ac5d142639b0e 0x1ec43b985ab1216 0x2082133c0630772) (w 0x4410426b97ea 0x20441878ab284e3 0x38f213ec04504f7 0x74412831d1c4e)) (q (w 0x128c25c87f31022 0x243a140c0631962 0x744128e27063a 0x204440f88131046) (w 0xa04658852f0fe6 0x171c742428180c6 0x18c1ac82df05c6 0x11ca132c72304ca))))) (q (q (q (q (w 0x74412831d1c4e 0x204465882810fe6 0x205c05988248503 0x7429588110fe6) (w 0x7fc6da40b380c6 0x18842a985650afa 0x1e8c11486750d9e 0x1ebc35b87670e1a)) (q (w 0xc74279881b11f2 0x205440b88250092 0x414085fb0fe6 0x74295852f1022) (w 0x12603180b30b4a 0x1554459828b114d 0x2ce000898f038a 0x25320ffc2090395))) (q (q (w 0x54a146c555056e 0x15540008be11ea6 0x5cc193836482a7 0x285a14ec539001e) (w 0x342a0c1c0ef0306 0xa7629c800f053a 0xda4150c01b1859 0xa7629c8173053a)) (q (w 0x342c29c800f094d 0x2802156c539001e 0x351462642b3894e 0x2044137829118a6) (w 0x136c03042b7822e 0x3c9c10380850fa2 0x1bc15b861f0ca6 0x353c2ab8aa70dde)))) (q (q (q (w 0xa746748825101e 0xacc0008117055a 0x629c8117185a 0x2094635853d0d21) (w 0xda4408829d101e 0xf5c30b406182e6 0x7bc629826f15ba 0x29246b785570a46)) (q (w 0x2044412880f00c2 0xab41b4829d0002 0x23429b400182e6 0x1ca44074061801e) (w 0x33da14ec811104a 0xc9402442ad80c6 0x83404082b3865e 0x522040c52b0a5e))) (q (q (w 0x1f62071c34501c6 0x2e8a0bfc7b902fe 0xade03184170c46 0x18c27785c514f1) (w 0x2cbc31e8a3c8577 0x9dc1678220858b 0x2544410422183c6 0xb7e2aa837e85a3)) (q (w 0x18c24d8f8b19f1 0xbd637d882285e7 0x2082142c2851041 0xa2c41042898512) (w 0xbde31b88208517 0x2082181c63b1041 0x155441043098c2a 0xc664828820861f)))))) (q (q (q (q (q (w 0x208218fc5fb0ab5 0x18c1af43218c1e 0xc9e0318358864b 0x196a194c5fb0865) (w 0x18c32b433380c6 0xce60318658866b 0x208219dc4231041 0x10b441043438852)) (q (w 0xd1e2158820868b 0x17ba1acc0630ce1 0x18c339435d80c6 0xd9e031867486bf) (w 0x2082147c28f1041 0xa4c410436b8c6a 0xa4614888208527 0x20821adc06306b5))) (q (q (w 0x17ec2ac4381928e 0xe5e0318a328707 0x20821d0c063150d 0x2af441043a39436) (w 0xece5978820875f 0x20821dacae51041 0x18c35b43bb9192 0xf6603188d287af)) (q (w 0x1eba1edc0630d11 0x18c53643df80c6 0xfae03188fa87cb 0x242a203c0630f61) (w 0x149c410441380c6 0x106656e8820882b 0x208220dcb311041 0x2f04410441f9486)))) (q (q (q (w 0x10a603187b28847 0x2082215cc351041 0x18c62c442d98c2 0x10d64ed88208867) (w 0x208221bcb0d1041 0x18c1c7443d98fa 0x10fe2fd8ab8871f 0x2e8a226cc711041)) (q (w 0x2aa4410445780c6 0x117e6f9882088bb 0x2082233ca5b1041 0x2dc4410446991ea) (w 0x11be486882088db 0x2082239c5fb11ad 0x2f3441044779c9a 0x123e649882088f3))) (q (q (w 0x2082249cbc71041 0x18c7214495966a 0x127603187a88937 0x208224fcecf1041) (w 0x2a9c41044a98dda 0x12c67558820895b 0x208225bcc471041 0x18c27d44c19d36)) (q (w 0xf4e03183d2898b 0x2e82263c0631839 0x3c9c41044cb8bf6 0x1b6036882089b3) (w 0x2082218c4311041 0x18c3df44df8b92 0x13c651e882089c3 0x208227cc5fb0e1d))))) (q (q (q (q (w 0x1f5441044fb8eea 0x13fe0318a9689fb 0x2082280c5fb1341 0x2cf441044398872) (w 0x2e00588208a07 0x2082282c8451041 0x18c2d7450b95ae 0x144e0318a348a1b)) (q (w 0x20ca28bc06310c9 0x2082292c82100c6 0x17ec00945278c26 0x14f60318f2a8027) (w 0x20822a0ca1d1041 0x18c577454592d6 0x15564ab88208aa7 0x20822acc8471041))) (q (q (w 0x17ec383455b92ba 0x159e5f088208abf 0x2a0a2b1c5631041 0x18c538456b80c6) (w 0x7ce0f988208ae3 0x208204bc0971041 0x18c3f044d789ae 0x15de61588208ae7)) (q (w 0x34822c0c0631999 0x134441045858bf6 0x161e031880489a3 0x1fea2c6c063177d) (w 0x2fb4410458f8bf6 0xc62fd80308b2b 0x20820eac1d51041 0x75c410447588ea)))) (q (q (q (w 0x16a63ca882083af 0x2082173c2e71041 0xdfc410426984d2 0x16b60318b0086ff) (w 0x20822d7c06319f1 0x17ec08043238646 0x16c651c88208203 0x65a114c0630451)) (q (w 0x194410419780c6 0x5560aa882080cb 0x20820c2c0630309 0x18c05f4095812a) (w 0x18c0bc40bf8bf6 0x16602c882082f3 0xa620a5c0630295 0x18c0d842998bf6))) (q (q (w 0x40e08188208363 0x20820aec06302b9 0x18c10045b9931e 0x84603182108403) (w 0x2082031c0630461 0x1d6c41042319836 0x2ce05988208b77 0x2082146c28d1041)) (q (w 0x124410415382a6 0x600088208093 0x2082159c2b31041 0xb1441040818102) (w 0xb7e16f8820858b 0x26122dfc8fd109d 0x254c1f245c58312 0x172620884cf0b8f))))))) (q (q (q (q (q (q (w 0x173e23d8ba50bed 0xd9a2eec2d50b59 0x176432245df8c42 0x1c322ecc6870d0a) (w 0x5340b645e187ae 0x15fc6c4414d98ea 0x178e2058c2e8aff 0x138c1cb45ef89ca)) (q (w 0xe5c18385ee8be7 0xe5a183c5530b5a 0xe5a2f7c84b0fae 0xe2c2b845fb89d6) (w 0x180e37983de8bfb 0x6642a4460b9812 0xcc0528071149a 0x66625c8422814b))) (q (q (w 0x1342306c26f1e1d 0x1044184460f861e 0x16441c18b648c23 0x16b2309c6671722) (w 0x58436d4615861a 0x186618781608c2f 0x163230ec769080d 0x81c632461f882e)) (q (w 0x67e0d3819e840f 0x6fe15f81bf0579 0x182a00bc0171859 0x29ac40a847d01ce) (w 0x5cc11881a317fe 0x3c3a118c33f006a 0x145c20884170516 0x138c11885cd0cf2)))) (q (q (q (w 0xa8c40a8511102e 0x5cc6168b23006a 0xfda118c51f1a16 0x9421d2c3a500c2) (w 0x189e007862580c2 0xf340d683a517fd 0x144400385cd0bb6 0x373428f80350546)) (q (w 0x32e464643a59646 0x37341d289f10be2 0x35c6168b2302e6 0x9fa118c2311a16) (w 0x2c8c01a823113fe 0x2cac0b98c2d1a16 0xd46e4423182e6 0xdc787427f86e6))) (q (q (w 0x20546b1880f090e 0x205c0738c9101ee 0x11142288509075a 0x1fcc0bb827f01b6) (w 0x259c03c8a151032 0x8c4658817b1a22 0x138c0b98005000e 0x49c19b8de480f3)) (q (w 0x36e225845306c2 0xdcc13f80350099 0x259c40c817701b6 0x32c4688817302f6) (w 0x36e0b98b2b009b 0x13428e851f1ae5 0x351400f80988463 0x2ac0b180670116))))) (q (q (q (q (w 0x342c01a8231015a 0xdcc03c8173185a 0x36c026851d0a3e 0xd619e85ca803f) (w 0x1a4a026c5910ab5 0xd46854079890e 0x22e25180358a36 0x3bc37a8111006d)) (q (w 0x20546b1880f025e 0x1f6440b87f30a5a 0x203401a84e30a0e 0x206201bc08b022e) (w 0xd401b808b82ee 0xde06089c6806b 0x1154158856d01ca 0x1c4c4c8835c8183))) (q (q (w 0x183206dc86304be 0x152c65b40e58c42 0x58e2a58ac2825f 0x1b4c00ac4170029) (w 0xa5c0544177844e 0x322c15e422798f2 0x27a42b5835303de 0xf9438083df0d5e)) (q (w 0xb6c518423184ee 0x3bc3058897112a 0xa5e699883684ff 0xc7a158c213063d) (w 0x305c11f41e783ce 0x60e1d08183142e 0xfaa11fcef71141 0xac455642bd979e)))) (q (q (q (w 0x178419342b184a6 0x6744668866864f 0xd762798a2e86a7 0xd86501893d07c9) (w 0xe9616b84870bd9 0x118a1e6cbdd1859 0x205441184870c06 0x10bc22386651032)) (q (w 0x39c297853318d2 0x31e29a80c70822 0x22f2222c6651045 0x67442144479336) (w 0x1ffc412419d86a6 0x11460b43539dea 0x343a228c81f1022 0xca4005445389aa))) (q (q (w 0xca62b8881a8017 0x18b20dac0ef0369 0xd842d6849d0882 0x15dc0b544418b86) (w 0x102222ac13b068a 0x6bc1ba85610afa 0xb6c0da81ed09fe 0x1cec1ed86fd0fb2)) (q (w 0xc4411e41b587d6 0x1a9c0da41ed9022 0x203a0dac64f102a 0x6c5dd44099e96) (w 0x141e37c8cf089ab 0x130c2958dff1ed1 0x30e46a285098f72 0xd1400484dd18ba)))))) (q (q (q (q (q (w 0xa2421e8479028a 0x15f44be8564887b 0x29242fb881b11f2 0x84c1ef876719ca) (w 0x6c4460451b98ba 0x1fcc5ce8825176e 0x38c40a084d305f6 0x204426a851b0252)) (q (w 0x36bc40c8409102a 0x130c174852b0a62 0x104423c4141887a 0x17220d8c53d0a26) (w 0x171c2c242e98252 0x204c02182e908f2 0xba626181290a5e 0xba42718b9d0279))) (q (q (w 0x6c626181290362 0xc3442882211731 0x344c64081ac8443 0xc3c30c8213092a) (w 0x12942e88c0685d3 0x1026216841e85f7 0xaac64280810529 0xf240a98a74852b)) (q (w 0x107c1b783710856 0x14bc13884b1052a 0x74c1dd81e9061e 0xc002821703a2) (w 0x14b414a84b08857 0x7a4187842b086a 0x85c0e980050776 0x12c429380b2852b)))) (q (q (q (w 0xa32059c30f091e 0xa2c16f84191d3a 0x2cc0038475035a 0x9c4297801d0ac6) (w 0xeec0f4830f1932 0x5ba059c295042e 0x1a41488503006e 0xf742da800902be)) (q (w 0x40c53a8c6f0792 0x114c6d2403784e2 0x6343b640699a76 0x19320afc16d02de) (w 0x57c20a8c570b22 0x31ec09580690612 0x6040d6805300be 0xdc00389c902aa))) (q (q (w 0x9c4297801d0092 0xa541dd81e9061e 0x85c05981cf022e 0x18242ea83b2806f) (w 0x2d2c16881c9190a 0x14e1878ab106e6 0xecc5518a490c2d 0x10bc029848f003a)) (q (w 0xf2420f80070962 0xdcc1c283a70712 0xc3c5588095096e 0x5bc0244053806e) (w 0x119c461811702d2 0x4ac1a185270892 0xed42ca836b0952 0x1064558809505a2))))) (q (q (q (q (w 0x1a61878053082a 0xa400483c508b9 0x179c0d38da70b46 0xc1ca40b3861e) (w 0x12dc19d852f0792 0x14c1b780371562 0x9c41ca412b861e 0xb4463d852f0f5a)) (q (w 0x14c1b780371562 0x1a409582c5061e 0x4ac13880b28257 0xdc55884b705a2) (w 0x1a4187805306de 0x1c29783c880a7 0xc3c55884b700a6 0x11ac3bc4053803a))) (q (q (w 0x2ce1c28bd680d3 0xecc296865f08b9 0xdc18780690612 0xa41f84069803a) (w 0xe5404089c7000a 0x14b40d6841f0ef2 0xdc187837f1546 0xd1c004406980d2)) (q (w 0x1a41d987790726 0xc3c0598ac506da 0x106c02f801d006e 0x14bc56240b380a6) (w 0x2ce18780b306e2 0xa40a9825114e9 0xe5422e8003195a 0x14bc1b7803704e2)))) (q (q (q (w 0x16d400e8371086e 0xa618780530166 0x1a41d982710ef1 0xa6014801d006e) (w 0xdb41d385f7086d 0x2cc2da801d006e 0x14bc014403780a6 0x140c0a34029806e)) (q (w 0x14e4d58372806f 0x14602d8051155d 0x182a034c32b1d01 0x14da059c58d053e) (w 0x117c490412b84e2 0x57e38e85ce82a7 0x20320b4c61b0fb1 0xd408b89b51366))) (q (q (w 0xf5c1cb88110f2e 0x208c3ec82f51512 0x69c039403589c6 0x16645bf8bb080e7) (w 0x15242ce8c5682df 0x12425c82178cce 0x5fe0bf8810851b 0x2b401180670131)) (q (w 0x288c2ce83b10156 0x15241b5851918ae 0x2212011c52f0cca 0xb404c8055016e) (w 0x282c03880ad0152 0x5fc0118543095e 0x379c0b9852f0092 0xca2011cde71a16))))))))) (q (q (q (q (q (q (q (q (w 0x289c5a78ab70716 0x14bc0bf88131a7e 0x9c440a847d1a16 0x172016c0231bce) (w 0x5942608be90a0a 0x16741d880ad0736 0x146462b8d3f1446 0x14bc024854902fe)) (q (w 0xdac0d4817304e2 0x8c0168d0b0cca 0xf3404940239bce 0x237c1288d4b00c2) (w 0x49405d828d001e 0xe0433381eb024e 0x5cc0d3827106d2 0x34b41ab402d8046))) (q (q (w 0x12e400781730256 0xbe2011c023005a 0xb618288a30a0a 0x1560e2883f169d) (w 0xe645c583e11b81 0x2a3c33384bb011a 0x1540198d3f011a 0x4ac6b78c8f001e)) (q (w 0x1240c6828c80ab 0xe2a02ac05512de 0x2ba033c0e70596 0x2d14333859d18ae) (w 0x40c07140938092 0x39c1c582c90522 0x740d381a904e2 0x150c19480998092)))) (q (q (q (w 0x24c23e842d0a8e 0x9c402a8557102a 0x1dc45ef40ab968a 0x10742bc40af87ca) (w 0x2ba05bc5930392 0x2d140498b890a96 0x14bc2c9801d1ade 0x35bc40b80ab04e2)) (q (w 0x24c38f83688127 0x1192049cd6f168a 0xf7c37980ab91f2 0x85c23e80aa8177) (w 0x2ae1ef86f30a5e 0x150c25783210131 0x19c0f483810cc6 0x2ac073838b0592))) (q (q (w 0xa40248055034e 0x88a049c2710126 0x24c2a381911762 0x24e13888150092) (w 0x24c5648d6f0445 0x6a459f86be8127 0x24c6b78c8f034e 0x9bc68e409986c6)) (q (w 0xf94221870104b2 0x167418285ef097e 0x62c6b1833d08fa 0x264254808708ee) (w 0x1540498023102e 0x24dc23b409984e2 0x9c402a809309f6 0x9c421685548157))))) (q (q (q (q (w 0x16b40c1882e81c7 0x2174743882e82cb 0x1fac16a8f208307 0xf7c3b381831dda) (w 0x69c0d4881502ca 0x36c40f41658afa 0x93440581651132 0x9bc23b84fd0afa)) (q (w 0x9642e085b3060a 0x112c2218a21093e 0x38c2a580990046 0x330c0558b53012a) (w 0x12a413880550126 0x12fc1d584768157 0x15413884a90156 0x9c420440ab8126))) (q (q (w 0x8c23e875881b7 0x20940498819102e 0x2ac41241658156 0x22643ac80e08307) (w 0x2d743ee418b9016 0x62c303825f01c2 0x2adc412880b1132 0x9c45d8838108da)) (q (w 0x1540118817034e 0x59405580990126 0xb54183886681c3 0x210442988b90f0a) (w 0x62e45187f110ce 0x212c0e4c2d50c29 0x7ae3f3883710b6 0x85e138818b0eb2)))) (q (q (q (w 0x1f742448b630fbd 0x62c10b81eb102a 0x24641ac418b84e2 0x62a0f5c4e910de) (w 0x62e33286211762 0x85e138834b1029 0x240c57082bb0b05 0x85c3ef87eb072e)) (q (w 0x2054332862103b6 0x5945d884e904e2 0x60c01180550132 0xe0412641db902e) (w 0x9ea10bc1a70426 0x226c2e1802d1a7e 0x227460b880b042e 0x20dc42d82d51762))) (q (q (w 0x62c0c181db0fce 0x594332862101c2 0x15404980990156 0x219a011c8170046) (w 0x22e445184470bda 0x332c437829705ae 0xfac3ab8815090e 0x1d4a016c02304e2)) (q (w 0x1566988dab07e6 0x2660bc81970d59 0x155c1d58beb0bad 0x11dc254891100ca) (w 0x19604381d509a2 0x2ae162830309e1 0xfbc04e809f0649 0x1c5c203872d0772)))))) (q (q (q (q (q (w 0x1044d7409f87b6 0x28ec24d84c9099e 0x10620b848b0902 0x314a0b2c6e70aa9) (w 0x203c0f788510572 0x69c412819f0a46 0x160c1e8837282f3 0x199c67286ad0b2e)) (q (w 0x9bc1d082d3059e 0xaf420889c70b2a 0x5e42ab847d11f2 0x87c29c800f102a) (w 0x413883db0e2e 0x1cc2998811101a 0x12a429c800f102e 0x2ec4672417988fa))) (q (q (w 0x14cc0bc8423035a 0x142a0bcc47d102e 0x24f410041838df2 0x14ac280800e8317) (w 0x339408c8824832f 0x7a429f41198a66 0x392c73d41db8cce 0x346068894a83d3)) (q (w 0x8f41ad81e30169 0x59a05ac7170d6a 0x1a7c11441679b46 0x4071816483c7) (w 0x1502071c55704e2 0x3941d0415382a6 0x9c42b340e587b2 0x2e0058d0e82cb)))) (q (q (q (w 0x275a02ec1a900b9 0x9c426c42179ca2 0x8a611685568447 0x2d72116c1d30595) (w 0x1ee4407882504ba 0x161c411423d9016 0x201c3f9424d808a 0x208a12cc811104a)) (q (w 0x2782138c8250402 0x7a633381e90afa 0x31a213dcd530be9 0xa3621183af153e) (w 0x16b214ac61d1b11 0x180407f4297860a 0x3bc2d783a107d6 0x180415f40ff85b6))) (q (q (w 0x94214fc2d70666 0x109a15fc1cf011a 0x646037819111b6 0x208c40d86a70d25) (w 0xb2a162c81f102a 0x14bc29680f90366 0x6cc1f382c48367 0x204420387690a5a)) (q (w 0x39e41f341b3822e 0x944386880b055a 0x203c40f830d07ae 0x6cc0e980b9104a) (w 0x13fa0d9cd9d003a 0x1a9c1f382ad8f56 0x20544118e79058b 0xb3e05c81b30a5a))))) (q (q (q (q (w 0x107a162c2c51045 0xdbc31086230a96 0x15f42d0835f0aca 0x1e8c2fa85f70b82) (w 0xb46203876907ae 0x206c18682c514f6 0x209440888f91046 0x74295852f022e)) (q (w 0xb3c0d9852d102a 0xc6c17186a48367 0x1c34628849d0aa6 0x6cc40742cf87ae) (w 0x1240c681248367 0xb2c47982990162 0x3a6407c84b915aa 0x6cc00281171cf2))) (q (q (w 0x6440bf821885a7 0x15a42be8db3035a 0x1441288f91036 0x6cc29688151a46) (w 0x101c3b483d70e1a 0x14ac08b81af038e 0x71e169852f003a 0xe0c2c28ae3098d)) (q (w 0xc024819d13da 0x45c601880f0e8e 0x14b440a801d0a56 0x2c40e342198a5e) (w 0xb2c4058219101e 0x182a0e3c8f1045a 0x75c14e8b5d0222 0x207c12f88250fb2)))) (q (q (q (w 0x101c3868773101e 0x45c4058d4707ae 0x205400e852b0a5e 0x152c07382d30a5a) (w 0x9c2bc858b0af6 0x9440d981c7004a 0x9e0e380251b3a 0x14ac0d68e7b0125)) (q (w 0xaa40b5422d8366 0x1bc42de8ad50a86 0x14ac69189710dc6 0x5fc11e416b8366) (w 0x8640b5822d0322 0x6401280271a96 0x740028117038e 0x2044169852b1a46))) (q (q (w 0x26d430f4019822e 0x5ae0e982c6804f 0x5ac137853f004d 0x205400e81d30032) (w 0x11b429588170a5a 0x2052013c01903a6 0x39c1f5873b0202 0x14b4295802508da)) (q (w 0x9629780270032 0xf6c3728a251349 0x6bc2ab81ef0b66 0xe8c081804902a6) (w 0x64296852b022e 0xb2a0b5c025004e 0x64600c8df7004a 0x94166826f0199))))))) (q (q (q (q (q (q (w 0x5ac29683df0f12 0x36a2012c0270a56 0x33605383ed0466 0x90c12381ef1982) (w 0x1b9400c80050006 0x6ce297852b07b6 0x29c1c382370be9 0x29e2978cc11022)) (q (w 0x14ac00280030199 0xa5440e40cd8032 0x1eec2fb857d038f 0x29c12481ef019a) (w 0x6bc05880210366 0x8ec08b881b004a 0x9c0b583db0dca 0xc0c889fd0322))) (q (q (w 0xe0c00c852f0a56 0x202a00cc02702d6 0x184200cc0191e16 0x864678b610c42) (w 0x96177804705e1 0x9e037834102e1 0x33a45008173044d 0x11e29c8c2d1a8a)) (q (w 0x1ce40628c4301d1 0x29ac2258b5301ea 0x30b2053c0df024e 0x5cc50085391a56) (w 0x2240538d448163 0xcc66881a90162 0x14e46168ce91402 0x28c08f40a782e6)))) (q (q (q (w 0x37c05384a10546 0x33a4500803319a2 0x3b040b98539185a 0x2804674803319a2) (w 0x28e29c8173185a 0x126a053c1af071d 0x34c40640b186f6 0x3365248ce4818b)) (q (w 0x26a470d81bb001d 0x285451b861b02d2 0xf5c2a98ce50ea2 0x13ac24e830b101e) (w 0xd3c40c88170fe6 0x34e29a85310a5a 0x12ac1d4800b08f5 0x3743cc8b230a3a))) (q (q (w 0x14d41f3840d01fa 0x2e14181a90a62 0xcfc60a851f04c1 0x37c005804481bf) (w 0x2e0698553069e 0x206429a8a3719c9 0xd43c040d38a5a 0x34c41183e705ea)) (q (w 0x14c429a812b007a 0x339201ec52d1032 0xf44068931142a 0x14b440c800b035a) (w 0x3444672400b8a6a 0x14b440c85350016 0x65417987d88017 0x2c9c0d68369066e))))) (q (q (q (q (w 0x10c2d5854d1036 0x2fe43dc85c1103a 0x101c3b984030796 0x45c40688191026) (w 0x33946888a150256 0x14d400580d39022 0x2e29688190a62 0x1c62069c0d31031)) (q (w 0xa9437483d90922 0xfe41fe86cb04da 0xd3c4d484c5044a 0x17042ff85aa81bf) (w 0x17d4483881d0086 0x7940ee8bf90672 0x37c37e87970ee6 0x204c1ed83d7080e))) (q (q (w 0x4ac51b85e91032 0x34c1a789a9101a 0x8ec2018d11142a 0xc1417987d9001e) (w 0x2064409880d098a 0x344450a8a3701a6 0x1534496881a81bf 0x1dcc2b985ab03de)) (q (w 0x173440e8043080e 0x3a640b85f50b82 0x3c12a80990fb1 0x6b414d80e91016) (w 0x20644098817007a 0x37c0958d1101a6 0x14c4296800b08b2 0x83c345400b8a6a)))) (q (q (q (w 0x19943108038807b 0xe5c1e5847d0b82 0x14d4095803d1046 0x14b440c85311dea) (w 0x1762005c00b104a 0x340201cc33f1646 0x7bc6f6403d8252 0xb74152835a8133)) (q (w 0x316c4bc40d38c62 0xa1c56582fe81bf 0x3a600281731a4e 0x35c50380710545) (w 0x6b46588c2d0066 0x5cc72380e906ca 0x14b40078c0f0016 0x34fc0a181ac81d3))) (q (q (w 0x5cc6588c2d0012 0x5cc1b280fd801e 0x3ec015811c823f 0x349c658800901ba) (w 0x2c0b9811f002e 0x5ea00bc0e90a5a 0x5c5aa8cb119c2 0x5e296800f0016)) (q (w 0xae07d802b0249 0x208a074c8cb0241 0x3dc0af8a491c52 0x14841868009084a) (w 0x1c744c988250056 0x30b40b9812b003e 0x172c4088017101e 0x14c4271852d0016)))))) (q (q (q (q (q (w 0x303c4098ceb0a6a 0x3dc074401f8a6a 0x7c0a6814900e2 0x5c0b9853101ba) (w 0x14b42e58c2d1962 0xcc151401f8016 0x5cc0378071035a 0x7c07e8c2d1962)) (q (w 0xae296800b0b96 0x53406b80f70759 0x14c40b980170056 0x172c658801f01fa) (w 0x312074c52d0016 0x2a40f7824b0ad6 0x6b407483e30472 0x2b409480c90066))) (q (q (w 0x35c0158aaf029a 0x14c4095801f01fa 0x30b4658853502e6 0x14b400785cb101e) (w 0x11a00bc00b002e 0x2c2e58017000e 0x5e296800f181e 0x303c0038047001d)) (q (w 0x5cc1b4800b0a5a 0x844411401f8016 0x24fc412880f101a 0xabc19f832b1b8e) (w 0x32c440b8305054e 0x14d409580171bce 0xae296800b0a62 0xcc0d682350b35)))) (q (q (q (w 0x7c01580fd0346 0x379c6168cb11026 0x14b429a8c0f002e 0x129c68540178016) (w 0x14b40058c0f002e 0xa2c17b8f0e8017 0x35c01381ac802f 0x1c404d8884803f)) (q (w 0xb9405c822a804f 0xce73286648057 0x1dda023c00b1029 0x2c29b409b8016) (w 0x26e04d88188153 0xb7410086ad0245 0xf5c2d687a305c2 0x2e62a589f8815b))) (q (q (w 0x207a062c00b13bd 0x203c2c5830d0932 0xcc41288110202 0x199464282c901ce) (w 0x11f40d481ab0cce 0x45c062852f003a 0xf5c38683eb0e76 0xce023809b0a56)) (q (w 0x13bc080872101bd 0x21442198201021e 0x205c408880f16ba 0x14bc00e847d104a) (w 0xfac39d8117018a 0x14ac1eb87a30e1a 0x11c241848d0136 0x1fcc37c82fc8193))))) (q (q (q (q (w 0x4a42c2835d041a 0x20940d680d11a02 0xcc06481db102e 0x314297801d08fa) (w 0x11c1f587470032 0xce3ec809b0a56 0x203420b82770165 0xe2c0628817101e)) (q (w 0xcc40a809b0a56 0xef433240c98016 0xdf413c8b1081af 0x105c4fd82bd0166) (w 0x14bc40b880d1026 0x205429583eb0e8e 0x11cc0d640e98016 0x105c059826f1a02))) (q (q (w 0x4a406b88170202 0x11f424180c901d2 0xe2c062852f003a 0xcc40a83eb0e76) (w 0x1f6404d852b0016 0x3260f886648067 0x43408089ab0095 0x11f40b985490a5e)) (q (w 0xcc40a83eb0e76 0x31404d852b0016 0x87c05640338fb2 0x108c40881ad061a) (w 0x14ac40b8093022e 0x2b6407801d104a 0xbb42a884ef0e35 0xa471b881f17be)))) (q (q (q (w 0x209440b855d1492 0x108c0c9865c81d3 0x14943f981c91022 0x209440780ad101a) (w 0x123400e847d102e 0x31404980470906 0x2b604d80330a56 0x1240d689211a01)) (q (w 0x45c00c8423051e 0x2d2207bc52b0126 0xacc27783010252 0x5943b081ad0e42) (w 0x15cc2a5855103de 0xa471b8c6b17be 0x205c049855d1492 0x204c00e88250a56))) (q (q (w 0x9bc12240fb8a5e 0x6e44e282c301fb 0x43c678880a821f 0x104423c81ad0566) (w 0x3ec40d88f9057a 0x1d1c3b886fd0ece 0xfac1f283db07be 0x3dc1c5880d1026)) (q (w 0x11c2468483015a 0x11f400580c50126 0xcc04d852f0a56 0x17ac19340ad8fb2) (w 0xc345c1881f0d22 0x45c2118811035a 0xcc049811109c6 0x74412852b018a)))))))) (q (q (q (q (q (q (w 0x1524025836f101e 0x26c23e80ad02e6 0x3c3c17585de821f 0xaf451d8411099a) (w 0xb0440d88f9037a 0x1e8c3b886fd01d2 0xf6c13782750e8e 0xe841f583d707ca)) (q (w 0x204c407810f101a 0x14bc00e8817104a 0x11f40b9854909c6 0x120c2468111021a) (w 0x31400580ad102a 0x3a6019809b0a56 0x199c40d88f90171 0x1d9c37c80fb09ae))) (q (q (w 0x14a413787470ee2 0xe841f583e507be 0x3a407b880d0096 0x123424180c50126) (w 0x74295810d0222 0x2c40a80330a5e 0x26c05681730a92 0x7f2019c7d908fa)) (q (w 0x20443d08819006a 0x2c40a81171046 0xe2c07f8d38806b 0x24e1f5873b1046) (w 0x2c40a8033006a 0x3fc6048894806b 0x342c08b880d01de 0x1cec0198815006a)))) (q (q (q (w 0xe5a01ac00b07d6 0x28c4444809b83ee 0x221c43e885705ca 0x3392056c1170016) (w 0x2064411881102b2 0x2b408b853307ae 0x203201ac0350066 0x2054056c82301fe)) (q (w 0xd60058033006a 0x205468581170159 0xd60058033006a 0x16b2056c13510dd) (w 0xb941cb83d90cde 0x31604d88248173 0x204401982e50172 0x2e640c81171046))) (q (q (w 0x15d4405854b026d 0x342c05c40e992e6 0xb6c40640b9822e 0x1044072880c81ef) (w 0x2054019838b08c6 0x3dc1f5873b0016 0xd641180b9006a 0x39205cc2e70359)) (q (w 0xb6c072c3eb02ae 0x188c03a40f79046 0xf5c08b88970f2e 0x28c203ac0930c16) (w 0x45c412881107ce 0xd400e8823101a 0x15c441c40ff8066 0x2d12086c52f1062))))) (q (q (q (q (w 0x209423288510eaa 0xfac1eb873b0e1a 0x43e172801d0066 0x6408782970a89) (w 0x45c1e782e50092 0xcc295852f0052 0x14ac0148033021a 0x20440ac80ce821b)) (q (w 0xe2c40d811707ae 0x3fc0148823021a 0xd4023852b0016 0x14ac13f40cf8066) (w 0xd402380cf003a 0x33c07780f70066 0x24a067c033008e 0x42c5184093822e))) (q (q (w 0x74019882500ea 0xd4295800b102a 0x1a4c77f40759046 0x2ec085881b09fe) (w 0x205403a80291046 0x14ac297800b019e 0x2ea03ac033006a 0xe2c40a852f0066)) (q (w 0xb9451840cf8016 0x24c41188251022 0x11c00e852b0016 0x2032049c033006a) (w 0xac41140e581ca 0x3a435d880e8057 0x119423183750822 0x1cec3b8857d0c42)))) (q (q (q (w 0xfac1f284ff07b2 0xac0728047103a 0x14bc40b88130176 0x11c41180930a56) (w 0xae019803500ea 0x2144182850b101d 0xf5c386838b0b5a 0xffc277826481cb)) (q (w 0xb14635881f0d22 0x204c40e815d061a 0x1e8c3bd870d102e 0xb941ec862b07ae) (w 0x208c29788251022 0x7403a8033008e 0x203a01ac0350a56 0x39c1c580350482))) (q (q (w 0xae049800b0056 0x45c00581b51019 0x118a015c8230056 0x231435786f3053e) (w 0xae01587d8806b 0xebc6618a9f1b01 0x1d6015800b0846 0x384005828d0359)) (q (w 0x12b41428af88127 0xa32070c1ad05ee 0x2e2455140e98016 0x3de0058593061e) (w 0x36aa07fc2d90a7d 0x3db2085cd3107e6 0x436005858b03ce 0x136c04a859500a5)))))) (q (q (q (w 0x3dc18781810782 0x3b4c40740538a66 0x162c4058e23103e 0xe2c4128db3192e) (w 0x14dc305801d01ce 0x20540158033102e 0xaa04ac1ab0016 0x14ac40c80f7819a)) (q (w 0x27ea04ac095021f 0xddc06f814b0022 0x2e64075838b01da 0x744128c0b0866) (w 0x1d1c38684170c16 0xf5c40b85370e76 0xcc407810f07d6 0x204c00588150aba))) (q (q (w 0x6b401e89fa81bf 0x6405b814b01a2 0xe2c076882506ee 0x1cec3a3846101d6) (w 0xfac20b860b003a 0xac01988170a6e 0x204c00588150aba 0x25406f810f007b)) (q (w 0x302c1cf8176812b 0x2de1f583970e76 0x14bc068cdaf1032 0x2054408809507d2) (w 0x256019800b0aba 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9298280538107340922913),(5,215),(6,103375480398456633684475911),(7,15033811097),(8,1824007880823758854),(9,9298276019114752237646),(10,6937391256114866212516770131591240),(11,1121511768084078706),(12,15100993671),(13,102816082436129),(14,2072801),(15,5131994377749018893908951772061841),(16,62480652945560966867165760774480781391),(17,136903828775026),(18,1414163272303001611),(19,557139516162480238034152538257),(20,1058472921126355058),(21,2031768),(22,2810220603309908539453653293358832571992727584),(24,7505085835300621971024521898885170),(25,1245273),(26,1042382087327481035551121268758),(27,8338910191807794069618),(28,1139543210299138205),(30,571994192207915514758318415897),(31,1121499123834839191),(32,57491565274013368737156950738342133766),(33,128657490829387),(34,136352328237113),(35,86),(36,123707944304754),(37,15101305032),(38,9335174024612338540658),(39,8486511180289892745369),(40,56825823015510043947835531),(41,9187537021628080095346),(42,1058470171877269679),(44,71031291772857637833588850),(46,1053967119858131113),(48,8265123247398658908303),(49,123151477047328),(50,9335174024062448279666),(51,117658885488663),(52,842272646657949843),(53,108208011521560239305146455),(54,9003029023752843591794),(57,1058472368484507821),(58,8265123230358107783282),(59,7018337717187497962871710070562898),(60,4464621029226963460152),(63,1121528813870391449),(64,9039963065737721258098),(65,9298212975316300472413),(67,139104933027954),(69,123155772538913),(73,1121516166265012338),(74,8523260536752869474329),(75,604181540218852525506794217586),(76,6899906534668695191595),(77,76469022639588679740751904),(79,32342123337935603393560593),(80,1103450635766685788),(81,72846451466283398330064929),(82,68008313073482067216572558),(83,752164366870962246),(84,15034171598),(85,9150643533480057020530),(86,309514329630174497402702463008),(87,9298240005709620797519),(88,463918595677175822),(89,75259875432023019672190998),(90,8782565628357388804040473824280608),(91,284757040223115862520848039968),(92,9335043399329470808178),(93,1035941169899167766),(95,70730646931578211273465906),(96,1103506163989913714),(97,111834272426527463511351346),(98,37481164957016888856477728),(99,14161666199),(100,9187537013379595411631),(102,136904701493345),(103,126458938179736),(104,554659703754225972714138091552),(105,7545848691664692194682847879233561),(106,132503232143528),(107,1121515067021893786),(109,1099002568523849842),(112,9187518980838137331826),(113,75264266383184930909462561),(114,35560033601928548482345556750431944727),(116,1121516166265086066),(123,127007418679393),(125,7343089006293245856804583244464200),(126,6644457523),(127,9187320822455069958316),(128,103371644061222677013782550),(129,8338910223695779127410),(130,1062978718568669323),(133,1058470171139072175),(134,616566985868074764701076414579),(137,102816082665638),(138,4612194975767178207264),(139,1581239),(140,136903895515233),(141,66498926889056840163991697),(149,123159933730930),(151,108208048433061136637419590),(158,138553499271261),(159,8670956099179688108171),(160,1121516716289335471),(162,986391134678147211),(165,20771520163811004558456401839370944518),(168,114852565094406978030247963),(169,842273747042017394),(170,68312352552513623454531698),(173,2535600817310994151401200980156456),(174,4612167953621134778447),(176,9298240006267967332527),(177,13208954254043841880134),(178,124257364779122),(179,75264635363102955760984214),(183,1121528814138826921),(186,9298258015164019155059),(188,5050889501762491855947771490811993),(190,4169401059854355226653),(191,105563317993505),(193,6899906534668695027826),(194,481918149437284378),(197,126039704146220043983134779),(199,584378731273543600310540943520),(203,8080511674432131113075),(204,1121520014421336178),(205,103367622153040725921095702),(206,1135012671697158205),(207,1035930730847658157),(210,222104838832168),(216,75264266189509808718831703),(219,16107921505),(221,842273747377684630),(223,767611684168065468537604784168),(225,72846082427810885567455377),(227,1053905541703458854),(229,8670987648019868278954),(230,4543735174600477716932271952494728),(234,1139547609687761010),(235,896338411952406323784640643119),(236,8486322025257118056582),(239,35364179619045444489150503),(241,63144820480369490011009666832805216262),(244,7261719197535719403374964743430247),(245,37783211994024354503131168),(246,11806997176647462387744),(248,1103511113872875695),(249,136904768397426),(250,1085496165540421801),(253,1058470171138973866),(255,8670987648019868278957),(257,11409670190),(259,113811198943371),(261,1121523313359118511),(267,1053944579131539591),(269,1135043461982658740),(272,53175488817531951890326901203159859232),(273,8338910206652744671346),(275,52896408273392877385687182),(276,1085493969268687023),(279,824258249356419210),(280,433321934859523318918655778842),(286,9297996778347480752160),(287,9298276029017134923869),(288,102816619348082),(294,614085966415816465603772252192),(297,1040445325121503367),(299,990912328102002771),(300,96723363592960381536296992),(301,12618608887587232473170),(305,9298276030114096889970),(307,37783175096033157212422223),(308,1139531664151781490),(309,842266599142613106),(312,114857250995246417595342907),(317,132503701938349),(318,9150666030035837780000),(320,12886179873),(322,100617462112370),(324,102816485367922),(327,102816619585650),(328,100617327632498),(329,102816350888050),(330,517972787999858726),(332,1103484175300837491),(336,1008911882198048801),(342,132499272040504),(344,8523328109992760893555),(347,4612231017210795745367),(349,563013732679770189),(350,47834259308566),(351,1040445325658415249),(359,14315236417676849315872),(360,337600155644437991727081479475636868792380),(367,1121525515335147634),(372,8855495628299160641650),(379,136905640812658),(381,72846451511323793389117610),(385,139104664068210),(388,134155586912370),(391,129208120270962),(392,131954281414705),(393,886401642377635721902182555727),(394,111829881506892948957519927),(396,842271545871089778),(399,15705333875),(400,134705409581170),(401,73752518646206061589266546),(402,1441187618644951072),(409,1693419988130136120),(410,1693419988130267224),(412,1693419988130267192),(418,120410684416114),(420,136904768757913),(424,1121528812863389868),(425,9298140861647639371873),(426,8043627195683057139855),(428,1711436585663037532),(429,1441187618913452064),(430,104576695600647841765367834),(432,563012083009683516),(435,1711436585662906428),(449,15436898419),(453,117659959230487),(454,1612416770911297606),(455,517972787932479526),(459,53332488683552),(460,8486434630093356777606),(464,30790016974870),(466,36574175444400187866800160),(481,113812004266123),(489,53332421484570),(491,413),(492,66528238829624),(493,432),(494,995415378242396298),(495,420),(498,416),(501,428),(519,8855419025870922981469),(521,481935743771099215),(527,9003029041347177382002),(528,846853145309220565352855535686),(529,136903694655602),(532,4243215057748501389391),(534,124259378307186),(536,124257498996850),(537,11806208973589042167833),(540,1017933924591100018),(541,4462669912695872074095269986320417),(543,76171514195260711850270835),(544,309521281802300121991927529504),(546,16376332408),(550,846779544618819698),(551,108202698242195238399959087),(552,9150666030035836985376),(554,544759812652633238847762882674),(555,63779392733266),(564,846779546565165170),(566,102816619479154),(567,76171477274727327368290418),(568,136354542829625),(572,1121511768487010418),(585,9335174027361318928498),(587,113643491624268673533354039),(590,35738154827808),(593,105563586494497),(596,139104932790386),(598,1121520564311597170),(610,1116992767508578336),(613,6936818044912748806259),(616,134155587002482),(618,1008909132612771873),(623,9335133493863080435826),(624,307045703955184262902547415072),(635,15975704609030874193934),(636,851282596436689011),(639,66527433523256),(640,837770147750289523),(641,124255217016946),(642,6936818041062914310258),(643,842272098110210205),(644,1794192),(646,96720965439677298989531168),(647,121510733349021),(649,50583642456090),(651,1053962173397303378),(657,1035927981598785704),(670,517964540790104090),(671,136901748514982),(684,1139547610090717298),(687,571992983282041853086264336499),(696,463919145969901590),(697,486447589735653418),(699,115461405974642),(703,108203325485551235583762470),(704,96722736381154319414001696),(705,1837521980254511180),(706,104580717454789895864901658),(708,891425031574052344718489616454),(710,63779392602162),(711,9334894774494520754291),(723,100615582834826),(724,9334894770645156020338),(728,842273747377660018),(732,71032915262005098922950770),(733,100617461874802),(735,8855301948774091194429),(737,563013732679901244),(738,542279700448223087761007190156),(750,292766964819165209),(753,4169401056006064472113),(754,76171477306278366437277864),(758,36574175444400737622622240),(761,121502545149984),(764,139104932995265),(765,436899197539844125),(766,64684246648829265239007311),(773,517963990832963606),(775,1099007517198622834),(777,5111783785292146880856301776625779),(783,522480784801194034),(786,67707889642701909814091921),(787,8265123247399531389073),(801,1121531011081502901),(822,8670811988391068262553),(837,563016481593196636),(840,563009333223759931),(845,788216256721461387),(849,216055242899462),(852,222652312666118),(853,224851335921670),(860,12282150963),(867,3318049),(868,3350817),(871,3187043),(882,3547439),(885,34456378341592113233592338),(888,1121515066753458342),(889,3449175),(891,100617394970796),(892,103916399558813),(894,3547447),(896,3416379),(900,1135043459431538720),(901,136355616710823),(907,3547457),(912,222656742391880),(913,224306009833544),(919,3514703),(920,186372858675272),(921,1053962173196869770),(925,3514711),(928,1008912429940408353),(931,3514715),(940,563003285842886688),(942,1824024375511933004),(947,3449191),(952,3416427),(958,579421832480597857292998754439),(960,76472675203001665288863776),(963,3416435),(969,1058470171944280203),(972,1139531664017686696),(974,8892371075658583056529),(978,111834788881267204559659058),(981,1974377),(1022,100617461899411),(1025,1013430876128878737),(1028,1134992874514653275),(1064,11806479192865622130720),(1120,562985690770702365),(1132,16107307105),(1138,544999334170386520),(1145,100617059246215),(1148,126457662332999),(1151,129204092354606),(1152,12282380311),(1160,139104596893867),(1165,1121528812594954408),(1167,139104395624616),(1168,102814874558598),(1169,113811198910599),(1176,544971292731113504),(1177,810744151469572235),(1180,136345952133207),(1181,136354474958935),(1182,3416445),(1186,12953542829),(1189,842273747645841542),(1191,1062978718233223343),(1193,3416411),(1204,119854485659731),(1206,1085494517078286505),(1207,15101075609),(1210,1040432130981970062),(1214,128650578813027),(1221,100617059377294),(1222,102816619372691),(1226,1135030266030686301),(1227,129206173802669),(1237,136904701575369),(1242,138555109056627),(1244,50780788071051228687237254),(1248,15772475506),(1250,108202661326189092844003375),(1256,96718677547955175890878481),(1259,1053944579131539622),(1260,1139544860908806312),(1265,103915594293390),(1270,119857236893723),(1275,129204361502859),(1277,12765664862997775466522),(1281,14020088508102268911676),(1284,127005338247303),(1285,136904298930380),(1287,136904768684149),(1288,8486524694388450672815),(1290,139104395559032),(1304,563016481593032760),(1316,16712081639),(1318,123709622419609),(1321,1085495068109471917),(1323,7379454322192350847116),(1327,136905372819636),(1343,106115422724249),(1357,1139543211641249949),(1361,136904701575337),(1365,8560329705974331457736),(1371,12282355881),(1378,8707921672962785788108),(1395,26297235985448724523532298),(1396,111829881547431942942285874),(1410,16175161517),(1415,96218677207186),(1417,1666466560019808338),(1418,138546317598781),(1420,16711876725),(1425,139103053611165),(1427,16175128745),(1437,1085496717980950733),(1442,1843278),(1450,846779546028187787),(1451,1058449279075721355),(1453,96718677800186443045756969),(1454,562985691509030944),(1458,76171182131347189529133243),(1460,16175128777),(1462,129204361732238),(1467,9334894773395344654475),(1469,113811735830663),(1472,1085496717980852429),(1476,8560329705974532849870),(1477,136903761952921),(1479,136905372786904),(1480,136905372664009),(1496,136905372663977),(1500,127558851780647),(1508,139104597278893),(1514,16711065705),(1519,109417084915129649931706447),(1523,779210707002597518),(1528,1117015867454570701),(1532,16980517099),(1536,1121523315976560841),(1541,12618090910408166268998),(1545,139104932790453),(1546,1139547609687883957),(1558,123158188392481),(1569,1058448728716075162),(1576,11806479223652350337056),(1577,562985691509047338),(1578,1747432393037717551),(1579,123709890822301),(1585,842272097640358027),(1588,981904030141407378),(1589,131957099831405),(1595,1049426684309282956),(1611,127005875363990),(1616,111829918476942290041921591),(1617,66496823744058005826723980),(1618,11437499272096421175334),(1624,123158188490785),(1629,12618554794363924963398),(1631,131956429406352),(1632,113259361722383),(1641,1080987069697146934),(1643,16107962447),(1644,16107962574),(1645,127007485976711),(1646,127008761045127),(1647,1040455770481770634),(1648,12953264273),(1650,16107815009),(1653,16106922063),(1656,846779546363879592),(1662,824256600088977543),(1663,16174653611),(1664,102816283992218),(1665,109420848037343917704527946),(1666,8523413693231168536710),(1668,927847086019059776),(1669,123158188458017),(1672,16980517037),(1695,96218610016391),(1699,1843290),(1702,130304208887976),(1703,15503646895),(1704,12282355878),(1706,1085496717980590253),(1708,1103484724587069579),(1709,130303873360038),(1710,8892384613396641079462),(1713,16980123835),(1717,9664471119),(1719,16712081577),(1723,3408064),(1729,11142342363015744405542),(1732,13208386729564038815782),(1734,1058470171138973835),(1737,127005338443918),(1741,1085496165540421798),(1745,9187577558970112794774),(1749,129205167054990),(1751,1695834),(1753,1121523862846480534),(1757,13355924648408021327914),(1758,981870491076845706),(1761,8744815150663501963406),(1779,1581089),(1802,842270998598623371),(1808,127005875388591),(1810,69823804974949733793865862),(1819,15503081578),(1826,100617059377302),(1827,846779546028318867),(1837,11437787536558037327910),(1847,1824026575072108616),(1853,837770148085809267),(1854,222109000056931),(1866,136905574195431),(1867,16175161549),(1868,136905574064281),(1874,1085496717511073962),(1879,1396207697397170198),(1882,12953297049),(1890,136904768585881),(1891,1121528812057993369),(1894,1013430876934217881),(1897,4612194960923368480800),(1906,1067481767030939687),(1910,508942496047685664),(1915,9298276025712023183453),(1917,1134960438518939680),(1918,1135026959375073312),(1921,139101979648157),(1927,134154512908402),(1929,4612231007314721300512),(1935,102816082665614),(1938,113813010628679),(1957,15033966779),(1960,96218677125259),(1964,846779546565230738),(1972,737358),(1974,9187564043226314358990),(1977,13208954180916923195430),(1978,1139547606465912911)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2088121 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206c4098429102d 0xcc04a80df902a 0xe346d9410f8016 0x1d9c07380670223) (w 0xcc00583df0ae2 0x23e42b8838b0056 0x130c7b488151036 0x2c04a8033021e)) (q (w 0x1dac4be858880cf 0xff408c8e6f14be 0xe5c200876719ca 0xac327803307be) (w 0x14ac40c84c31ed2 0x43c40a881b11f2 0x19e005809500ce 0x1e4406986b90c3d))) (q (q (w 0x139c60583790e42 0xe2c39d870d09ca 0xfac1eb839701ce 0x193c019860b0eb2) (w 0x2c40a881b0056 0x14bc6d788191022 0xe82033c09500ce 0x20341c5826f05aa)) (q (w 0x7bc407846905fa 0x11042b98305061a 0x2094524881f18d6 0x204c40b8537003a) (w 0x2c4e08e371022 0x25601580670c9e 0x14ac069c0cd1031 0x1aa204ac02b012a)))) (q (q (q (w 0xb840d286eb004a 0x1c34380830d0866 0x203c07580ed01ca 0x60c2b883d707ca) (w 0x740248019104a 0x204440d88130a6e 0xad404a8033102a 0x2c07481ad043e)) (q (w 0x396033802b0046 0xac01985f303a9 0xff43988420821f 0xe5c37983d509ea) (w 0x3dd4015411d87be 0x14ac40c84c31ed2 0x48608e8824823f 0x130c7b48033023e))) (q (q (w 0x205447c852b1032 0x43c090411f8016 0x206440a88f9023e 0x394261852b1ed2) (w 0x25403380330016 0x206c2fe881281cb 0x47e00588150066 0x9a418285dd0fe9)) (q (w 0xe5c27184eb182a 0x47a090c02b0066 0x209204ac0e5012a 0xcc03a87590242) (w 0x209408781ad1032 0x20646d780330eb2 0x19c29980230a5e 0x19e04a88110056))))) (q (q (q (q (w 0x4cc013803d101d 0x13b42a48ae71416 0x132409484e309de 0x302c1bb814b13f6) (w 0x254c37988251026 0x3ac076801d0a5e 0x128c0bf83e507be 0xcc20b860b1a16)) (q (w 0x2c40a81730056 0x9e03388170aba 0x199415485430875 0x11e42bb80171e1e) (w 0xf7c37984630822 0x6b407082f70716 0x8c00588150066 0x295a00bcd0b0056))) (q (q (w 0xf60378549096a 0xf42a189ab18ad 0x342c251817f002e 0x9c011806702e6) (w 0x14ac68540178056 0x5e0338017004f 0xd9a03acd0b00cd 0x138c2a18c77141e)) (q (w 0x203c037803d061a 0x3a40c1893d035a 0x204406f83e50046 0x2094251817f0032) (w 0x1d400e852f019e 0x2c0b9802b0066 0x5e00b8067004e 0xd8a013c60b1b5d)))) (q (q (q (w 0x164425f84430aee 0x9c015842303e6 0x45c40a838b0a6e 0x18a01ec0330016) (w 0x36ba031c1d509c6 0xf40d680631df6 0xe2c29b80270046 0xac00b8117102a)) (q (w 0xf640c800b0066 0x206401e853301ed 0x2c0138536807b 0x18c29980ba80c7) (w 0x2c1c588150066 0x75405c4067822e 0xcc40c839709c6 0x1d601580670046))) (q (q (w 0xf403a80331df9 0x3da203ac819002e 0x25601585f919ae 0x2e67b488f90239) (w 0x19c00588150066 0x130c2998095104a 0x206403a8017007a 0xcc3058816807b)) (q (w 0xf41c5852b102a 0x19e00b81170016 0x152c07e8eaf0af5 0x1d4057881680eb) (w 0xdd45248b45101a 0x1bf4379846508c6 0xcc01483db07be 0x2c1c5801d102a)))))) (q (q (q (q (q (w 0x19c03ac017022e 0x47c015803d0a56 0xf42978017022e 0x5c3a0808a807b) (w 0x182c6a3403d807a 0x205440680ef0066 0xf40058017022e 0xac01e852b00ea)) (q (w 0x45c01e852f023e 0x11a00bc7d9002e 0x353c022402b9276 0x208c40c8ce5055a) (w 0xce0158017001e 0xf600b8c97001d 0x11c01983e901a1 0x1322015c02b0aba))) (q (q (w 0x3340154033876e 0x3d414c40679032 0xf43328e210a7e 0xf600b800f039e) (w 0x1be419888090a79 0x310c17e81ad0252 0x205411d88ff0192 0x391a03ac80f0016)) (q (w 0x2ddc0d680090662 0x199431083531826 0x20742ba858b103e 0x203c1588075063e) (w 0x2cc1ba826f04ee 0x36bc20b8533057a 0x22e551800b102a 0x1d84390801107a5)))) (q (q (q (w 0xf943c383150a9e 0x9bc58c861e812b 0x15742d2809500ea 0x1d6551800b102a) (w 0x203c04acb191941 0x2c1f28787102a 0x6c406b40af9b5e 0x2092064c00b102a)) (q (w 0x163c182813d1406 0x3240d682050996 0x20740578b8f103e 0x203404580f300ea) (w 0x11fc2428aa3007a 0x14cc6d780b708fa 0xf5c3d1806707d2 0x3c0058819102a))) (q (q (w 0xae015855d002e 0x6b4117813f063d 0x65c479855f1a0a 0xf600b800b039e) (w 0x1a1435183050049 0x26d40df85110dae 0x78407880f30c42 0xd413b8ca507b2)) (q (w 0xf44068045092e 0x206426a8487101e 0x3c11d88231022 0x30b4658855d002e) (w 0x1c041eb879707be 0x20541ed86fd07ca 0x34c00585370056 0x32942be8bb8804b))))) (q (q (q (q (w 0x20340228497062a 0x2c40a8823057e 0x20642998817185a 0x3c40884d5101e) (w 0x3740284035802e 0x325c73d84f90b4e 0xf600b81cf12ea 0xce29d80330b05)) (q (w 0xcc605839f0029 0x1aac3b087270a9e 0x2cc07980110d46 0xc5413b81310266) (w 0xd401e880d0462 0x204440c84d5101e 0x14cc0468817082e 0x1e1c37e802507d2))) (q (q (w 0xf6c3cb873b0e8e 0x3c1eb83eb07ca 0x30b4658855d002e 0x56005802b102a) (w 0x2242012cb27197d 0xfcc4f1402b874a 0x4e40344033932e 0x93c3858dc2806b)) (q (w 0x14cc00586270bea 0xf600b800f011a 0x1460d681c11cf5 0x1e4c00b822f0ded) (w 0x165c32140679aaa 0x2e2c0d68ec50cca 0x2a2034c0171d8e 0xe0c00b800f00ce)))) (q (q (q (w 0x121c1564075802a 0x1d440c8823008a 0x1a203ac00b102a 0x355403a80a91676) (w 0x5c00780150706 0x8bc028407599b2 0x2fe438480748117 0x355403a8b8100d2)) (q (w 0x5c00780150706 0x8240fd40af9032 0x8bc08580508167 0x207a028cd8d002e) (w 0x204441180450bda 0x1440238939019f 0xe0c03a80af0166 0x34600b800f002a))) (q (q (w 0x203413b8b190b19 0x2cc023841700a2 0x3c00a838300ea 0x45441240d3802e) (w 0x174c408881f027a 0x34c5c583bf0b6e 0x1d40578533101e 0x34400b80150706)) (q (w 0x206403a8533102e 0x5c00780750216 0xb2a03ac0150706 0x66c073881d014e) (w 0x1cec40a837b1046 0x206c7b4800b07d6 0x5403a80a90986 0x199c1c686f0814f))))))) (q (q (q (q (q (q (w 0x39c08882ca815f 0x1d9c057847d0176 0x2c4c33240d187be 0x342069c47d08b6) (w 0x29c0d6881b11f2 0x5c0078501102a 0x206a053c0150016 0x1eac6c440d1802a)) (q (w 0x6bc0688f7310e2 0x205405381ab1cf6 0x1d400583df0ece 0x24e440a40a79032) (w 0x1792070c00b01af 0x18c07382c90f32 0x3841cb84e3102a 0x14cc00b800f0a02))) (q (q (w 0x1d40058015014e 0x2bc4be80d281cb 0xf943c3881508fa 0x34e00583df0ece) (w 0x6bc2be8d890105 0xb241658db30f32 0x18c1cb80e709c6 0x1d9c0d680e501a6)) (q (w 0x206c005881507be 0x3c28080a70a66 0x39600a8075002e 0xa544478f131161) (w 0x6bc41285f70afa 0x205468885f51ab6 0x2c00b800f0a66 0x2f5430240eb80ea)))) (q (q (q (w 0x105c40e854d1b12 0xf943c3800b102a 0x39ec0d783df0ece 0x12cc52940ed8356) (w 0x246c481e90afa 0x39ec0d780ed111e 0x1d41ef876701d6 0x81c0d5853311e6)) (q (w 0x5c00780a701ca 0x22053c81901a2 0x121c411803f028a 0x3d407c80bb0a6e) (w 0x5c00781bb01ce 0x3c023827b0016 0x3564004403f802e 0x121c4118bb10cca))) (q (q (w 0x5c0dd80f508fa 0x14cc0dd80e700c6 0x3c01f804716f6 0x5c007827b002e) (w 0xfe00a80a71032 0x121c4118bb103b1 0x5400b800f08fa 0x2c001803f102a)) (q (w 0x138c12b405780ae 0x17c02b839704b6 0xfac39d881500b6 0x15e054800b002a) (w 0x3c02b8f510a11 0x148a02bc0a9002e 0x15c10e805b83ea 0x5401f8017001e))))) (q (q (q (q (w 0x2e441cc405780ea 0x93c02f847d01c2 0x5c0078015011e 0x32ea001c0570006) (w 0x93c02f80031e4a 0x205400b800f011e 0x14cc00583eb0e76 0xfc02d400380ae)) (q (w 0x1d4001821d002a 0x13a001c017001e 0x5c00181a719fe 0xe40c803f002a) (w 0x2ec402bc1410359 0x3c23e84871046 0x2c29b8815002e 0x208c02282ac80b7))) (q (q (w 0x35bc02b405f807e 0x5c007805b00be 0x67c00585370006 0xc01f8017001e) (w 0x3241a84057802a 0x11f42438daf1046 0x285202dc00b102a 0x30c09e82b90f02)) (q (w 0xe5c2718811101a 0x15c299805b00c6 0x5c007819f102a 0xf943c38003007e) (w 0x206403a800b002a 0x38201fcce50007 0x540d6881b01a6 0x1d400b800f0a02)))) (q (q (q (w 0x8fc2bf808280af 0x1e640d780311b46 0xb24165826f0556 0x18c1cb80e709c6) (w 0xf7c3b381ad00ae 0x206c00b800f0a02 0x14cc1f28787102a 0x2c03a8003007e)) (q (w 0x6bc0e34031802a 0x35c3338e7b0afa 0x2c03a881b08fa 0x15e01881ab002a) (w 0x105c2a6862108ad 0x3bdc44a88b11792 0x77c2bf405b89c6 0x1394205807911ca))) (q (q (w 0x1d9c6d7881f103a 0x17e1cb83d507be 0xb24310826f017d 0x17c02d80839b46) (w 0x15c031839701ce 0x205440d8031043e 0xfc2998017001e 0x2c00a80750006)) (q (w 0x3fc0648dae8063 0x9c23e84871046 0x5c00781bb01ce 0x2fc1378f58804f) (w 0x263421f86210662 0x121c411853f0cca 0x6ac299801708fa 0x16e05b888c80af)))))) (q (q (q (q (q (w 0x16c02f80831045 0x87c02b806301ce 0x14cc0188047004e 0x5c007803f07d2) (w 0x9e03a80150006 0xb1c33182ab1cf5 0x9e01388188063 0x208c20b8b1908ad)) (q (w 0x11f42438daf12fa 0x1d400588151036 0xc9202bc015007e 0x139413982b90bc6) (w 0x2044406881f0186 0x15c03183971b5e 0xf5c386803f0a66 0x5400183e50f0e))) (q (q (w 0x2c013881500ea 0x19c67540039032 0x5c00785371026 0x9e00580150706) (w 0x3c01380b300a1 0x9e00a8383002e 0x207c18980311045 0x6bc00b800f1aba)) (q (w 0x2c40a837b071e 0x6c40e80151036 0x15341bd85650afa 0x3c40d8c2d1026) (w 0x2c40a8015002e 0xc60138003103a 0x2f9c11380070439 0x1112003c017049e)))) (q (q (q (w 0x2c40a847d090e 0xfc480860a807f 0x153422b826f0c42 0x205c40d841715d2) (w 0x9c40e80310a66 0xf941ef87870ece 0x20640058815002a 0x20940228a30804f)) (q (w 0x208c2fa84870b9a 0x3c6aa8b3b00d2 0x14dc0138383002e 0x33ac00a800b102a) (w 0x1a401e40319026 0x3c0468b6d1702 0x11403c403f802e 0xefc79240519046))) (q (q (w 0x15e23e8b8b1976 0x15c04a810b101d 0x205c01f881f00a2 0x30b40188533011a) (w 0xe0c00b800f1036 0xc013880d102a 0xf943c383eb0e76 0x33aa018c00b002a)) (q (w 0xdec2b2857d0bee 0x2c1ef8767102a 0x207400a881b0a9a 0x6c407403f8062) (w 0x204c2998817062a 0x206c616854d007e 0x203440a8017001e 0xc018881d004e))))) (q (q (q (q (w 0x2c00a83e50f0e 0x18840ba40039032 0x152c00e801708ae 0x14bc00c81cf1a0a) (w 0x14ac02389690016 0x274440740158006 0x6e40888250f72 0xc143f98b570b4d)) (q (w 0x97424e88c109ee 0x6c40888250f72 0x1c341ed801d002e 0x544058cc107ae) (w 0xb3a00dc0030a5e 0x115c2a786cf18aa 0x20944da8823082e 0x1fc013c811102e))) (q (q (w 0x2c143ce81ad0536 0x169400e80170036 0x14ac00a880b0aba 0x2200dc0470006) (w 0xc14407898d16ae 0x207c7768ed304b2 0x1c3400d8811104a 0x5c00a880b07ae)) (q (w 0x560018019003a 0x2bc00dc26f0f49 0x1d9c1f287870592 0x2c40a852b07be) (w 0xb22018c01d104a 0x17440d6816f0036 0x11f40188e97158a 0x40406f882501ce)))) (q (q (q (w 0x7440d881511f2 0xfac39d83830a5e 0x2c00a83e50f0e 0x22a00dc0030a56) (w 0x72c0b081ff042a 0x14bc00e852b002e 0xb245ab894a8063 0x39c12c8305101e)) (q (w 0x209440f8eed1da6 0x202c40888150202 0x1c3439d801b0062 0x541c183d707d6) (w 0x14ac297801d0016 0x1fca00ac0030032 0xcd4279847d1d9a 0x26d441184170826))) (q (q (w 0x205c412881d0096 0xf5c3cb8b45102a 0x2da47b68aab0afa 0x14bc00e80170016) (w 0x5418f80030a56 0x188474c80128037 0x21c420b854d0c0a 0x5c005886910d6)) (q (w 0x4e295852f003a 0x209440e841704cd 0xc640a897d102e 0x206c1f287870026) (w 0x14ac00e800b0036 0x203a009c0150006 0x360c09482590132 0x1614412881f1da6)))))))) (q (q (q (q (q (q (q (w 0x1d1c3728811102a 0xf5c1f583db0e1a 0x38940d781cf1016 0x14bc00e800b1a0a) (w 0x5418f80190a56 0x206a009c0030026 0x545a280130062 0xc295801d0016)) (q (w 0xf5c38682208027 0x160200ac3e50e02 0x54407810d08e2 0x8ec5938b05035a) (w 0x16941eb870d0a5e 0x6e00e8825101a 0x9a01fc07f0089 0xfc1ad83171492))) (q (q (w 0x2044412801b1016 0x1c3400e80170b4a 0x2054001852b07ae 0x6e2ae800b0026) (w 0x15f401f89b50671 0x2da47b68aab1046 0x7400b801b063e 0x4c1eb87970a5e)) (q (w 0x78a00dc0030016 0xd74279831d025a 0x12c2a4818d0fe6 0x11f402088231722) (w 0x204c41280f101e6 0x23e440b810101be 0x5c00d8811101a 0x1e8c386852f003a)))) (q (q (q (w 0xfac3a3873b07ae 0x4c40a80030a56 0x3b4c00a401b8016 0x18143108e98802b) (w 0x5842c0854b008a 0x105c408801d002e 0x2054001852b102e 0x146430940278016)) (q (w 0x2d5c2a4804b07ba 0x96418284b9031a 0x9c4058eed08a2 0x5c2d28015101e) (w 0x1e1c1eb870d0a5e 0x2034408852b07ca 0x207c00e88250026 0x1522009c01b0006))) (q (q (w 0x1ee40c688030236 0x13cc09484050fe6 0x4c28b858509c6 0x205c412881f082e) (w 0xfac3a3801b168a 0x7400b800b102a 0x4e001852b0a5e 0x91a00ac15106b9)) (q (w 0x73c405807d04ba 0x2c00c8d05035e 0x1eac19c401b8a5e 0x540c3801b008a) (w 0x152c2a787610d8e 0x1fc41189b5056e 0x14e400b81090aba 0x1d1c1eb87a30f2e))))) (q (q (q (q (w 0x20541ed86e507d6 0x205c408800b0026 0x209429788130a56 0x9e2d28003003a) (w 0x17045c8868b1045 0x15240c784e30096 0x9c1c180df08fa 0x5cc297852b0016)) (q (w 0xc00e88250026 0x1d843638186804f 0x542a5854f0036 0x14e400b8109056e) (w 0xfac3a383d70f46 0x2c40a83db0dca 0x14bc409852b102e 0x562ae801d104a))) (q (q (w 0x12e44d5804b0a91 0x1d74518401b802e 0xaec2a780450ec2 0x208c4da82b7002a) (w 0x20540b9855d0036 0x205c408800b0026 0x169400e88250a56 0x560018027103e)) (q (w 0x11f42a484e300ed 0x9c00a838301be 0x1d1c0b9852f003a 0x14ac40b841707d6) (w 0x2c00988150006 0x26d42be8334802b 0x6c23e8b891046 0xc4271881b0a92)))) (q (q (q (w 0x105c00a831f0a2e 0xf5c3cb88171026 0x2c0098173102a 0xc295852f003a) (w 0x4e4b780168007 0x5c08b80d5009d 0x6e0098002802b 0x105c4f684eb0a25)) (q (w 0x36bc40c880f0fe6 0x3ad400588150152 0x1422013c0170006 0xc013803199c2) (w 0x6c0018f4b002e 0x73c14282c68007 0xbdc74a401b8006 0xa4400440278006))) (q (q (w 0x155c5bd820704c6 0x2adc0d68b051a22 0x3d4164403f8006 0x23c020c0090522) (w 0x73c0018b7b04a2 0x1382023c017001e 0x183c26f40518eb2 0xc134833f0606)) (q (w 0x364c1fa896c80af 0x275a02fc91f00b7 0xb7c06d86630ade 0xc0d5842305ee) (w 0x132031c017001e 0x7547818b231716 0x1102026c003002e 0x27dc2ab4067861a)))))) (q (q (q (q (q (w 0x2c3fe8155045e 0x6b203ac003002e 0x262c023807517ce 0xa040b9812b001e) (w 0x2c61680610006 0xf40034047802e 0xd82003c017001e 0x8a42cf403d861a)) (q (w 0xbdc25d80db0cc6 0x8c00b80e90846 0x13ac12640758006 0x1de40c88110616) (w 0x1dc3f98b690071 0x11406780ad104a 0x204400b800f0036 0xe640c8823090e))) (q (q (w 0x1de00b8d4f001d 0x33c056805f1049 0x3c01c8077008a 0x2044001812b002e) (w 0x208c243880f102e 0xe640c800b102a 0x188418181eb1049 0x155c0828f0f0b82)) (q (w 0xa140aa822f018e 0x5c00587fd0b76 0x207a02fc8170006 0x17c01f405180a2) (w 0x2054243881b00a2 0xc40b800b1046 0x11405680c4807f 0x5c0078039007e)))) (q (q (q (w 0x205c40880030256 0x20544118487101e 0xf201cc8190016 0x204401ec825027a) (w 0x17448881ac807f 0xfc02b806d049e 0x206c3108e371382 0x1c40f807907b2)) (q (w 0x30b40238061008a 0x121c01c81730502 0x205400b800f1046 0x2064001812b0016) (w 0xe60318007901e 0x5f43f9804d0079 0x38dc40f8039035a 0x205c40c88111492))) (q (q (w 0xc0038023101e 0x24f423e82708073 0x209409e8d770eb2 0x2c327881700ca) (w 0x204440c8075035a 0xc0118017001e 0xf6003880f0072 0x1d40d68b6d01c5)) (q (w 0xf461680610072 0x2c40c80070046 0x1e0018017001e 0x208c3f984870bf5) (w 0x5c40c88171d6a 0x1c6f3800b102a 0x5411484308073 0x206446c8a4906c6))))) (q (q (q (q (w 0x45c01c8ce10046 0x5c0078003000e 0xc0c2688684800f 0x11b200ac0030862) (w 0x276201cc003039e 0x2c1968303012e 0xd54127403d8006 0xfe0d682050662)) (q (w 0xe5a023c05b007a 0x2654028c8151272 0x11c140800b00af 0x3c00380030256) (w 0xf402b4047802e 0x3c003800b0352 0x6844dc403d802e 0x3c01f800680bb))) (q (q (w 0x2c312403f802e 0x14202fc017001e 0xa04023800b081e 0x5c00781c500be) (w 0x11c01f8056808f 0xfe0058281007a 0x1c1958cdb0a09 0x3c001812b007e)) (q (w 0x4ac02d8507002e 0x5c00780070006 0x1ccc1fb4047807e 0x2440e885790b46) (w 0xcac5aa85050722 0x15e00182e90352 0xcbc02dc2530a09 0x15c00181ad040a)))) (q (q (q (w 0x2164015883480af 0x248c2d48823005a 0x15c0e2805f185a 0xe440a803f008e) (w 0x3c001800b0256 0x172015c007002e 0x15bc128802d811a 0x31a4331800501b2)) (q (w 0x59421182f7018e 0x8c003800b08f2 0x3c01580030256 0xb44f14039802e) (w 0xbf46de8147017a 0x198c1908d011c2a 0x81412981130ade 0xc0958023035a))) (q (q (w 0xac00b800f0072 0x140c135402d800e 0xec0e6403f8006 0x6b4102803f020e) (w 0x5c00780030046 0x3c7a01dc00b000e 0xb4600803b00c2 0xe40d6820504a6)) (q (w 0x3c105800b0256 0xac0118017000e 0x31a4211402d8006 0xc0058479006a) (w 0x81402d812a806b 0x6b400b800f065e 0x8c003802d006a 0x51a015c0030056))))))) (q (q (q (q (q (q (w 0x310c78780cb0786 0x594144855703e2 0xcc2ab402d8006 0xc005810308d2) (w 0x6b41028523040a 0x16c201ac02d0067 0x19ec78740398006 0xc644a7834d0196)) (q (w 0xfcc1aa800900b2 0x155c1098dab0122 0xf0c0d3802d0006 0x1df425e403b806a) (w 0x3040938bf1085a 0x6840e680c70612 0x240488d3f005e 0x1c02a812b0016))) (q (q (w 0xbe00b800f0006 0xbc22683050989 0xe41e1803b006e 0xa04408802d006a) (w 0x5c00780030256 0x4aa016c02b000e 0x5c0078003006a 0xc0168023000e)) (q (w 0xcac508402d8056 0xbe00181650512 0x1c015802d0066 0xc0958017001e) (w 0x24449080588067 0x2201ac5571b56 0x4ac01983c31246 0x5c0078003000e)))) (q (q (q (w 0xa4c2d48262806f 0xf0c01a8037000a 0xc09580330046 0x1c015802d005e) (w 0x1640c8017001e 0xc19182f70079 0xae0028de7000e 0xac0d6802300a1)) (q (w 0x26546f38003128a 0x2c00380051ac6 0xb653f80168057 0x14016802b1031) (w 0xd1466f4005800e 0xc18780ab0f26 0x1e0028017001e 0xae40882810989))) (q (q (w 0x15bc00a802d833a 0x6c0d589d70bee 0xce00b8007001e 0xb201ac3050055) (w 0x1c019803509be 0x5c007801b0006 0xcc0138cd88067 0x208a019c0050a66)) (q (w 0x334c01585bf074a 0x1440882810a66 0xb448f800b102a 0xcc00b800f1a9e) (w 0xae0028533019a 0x71469f85b913ad 0x3c001800b034e 0xb60028533002e))))) (q (q (q (q (w 0x1424016802b1031 0x1444134402b800a 0xc3426240338006 0x30b44078811006b) (w 0x209400b800f0036 0x6e002802b0066 0x143c10b84550011 0x6c0c4869b16d2)) (q (w 0xac06e81ab000a 0x6e0018017001e 0x203c408804510a1 0xce1ed8717104a) (w 0x14cc003801b19c9 0x13742bb4007800a 0x62403885c502e2 0x12ec5c5850f197e))) (q (q (w 0x14cc0038423004e 0x5c01580dd000a 0x5b2003c8190006 0x5c0c4801f161e) (w 0x9f200dc6871a9a 0x1a1c11b801b185a 0x3c28883411536 0x143a00dc005002e)) (q (w 0xd4407401f96d2 0x4ec65140279a12 0x1a6c504801f0012 0x9c0c4801f80de) (w 0x14412802b0a66 0x30b2013c017001e 0x3c0138173003e 0x33940158005002e)))) (q (q (q (w 0x14cc0d680770036 0x20640158007000a 0x38dc03388108037 0x4524881f101e) (w 0x13441280530c9e 0x1c0d6802b0006 0x1e40c80050036 0x14cc003802d0049)) (q (w 0x27dc0044007800a 0x5c00787fd11e6 0x27dc04480408037 0x142400d81ad16da) (w 0x1400b800f0006 0x6e00b800f156e 0xc41184870171 0x6da00fc5330986))) (q (q (w 0x9640c800517f2 0x1c005801f1029 0x7e0028025104a 0x13c2fa85b30611) (w 0xccc05184110c42 0x1e5c40f804504b6 0xfac1eb84010e76 0x7c4118813090e)) (q (w 0x14cc00b800f0006 0x6c003800b102a 0x124a00dc819000a 0x12a425d8b8b0ba6) (w 0x167a00fc003002e 0x2e2c10a86631d4a 0x108c11782f70976 0x1400780030352)))))) (q (q (q (q (q (w 0x27dc0204025802e 0x9e00b88f30006 0x1e4a015c017001e 0x2c1400481670642) (w 0x391416481ad0522 0x3c47980050006 0xc445ae402d802e 0x85417d880f1022)) (q (w 0xb407a8009078e 0x2094012802b185a 0x5c00788f3003e 0x7e002801b000e) (w 0x3c0398e9700d1 0x7c2998ce5002e 0x206400280070036 0x17d47728f728037))) (q (q (w 0x8440f800b102a 0x205400b800f090e 0x204c41180030aae 0x1e5c1f5873b1036) (w 0x6c1ef876707ae 0x1c00580050a66 0x262c499401f9032 0x246b58025810a)) (q (w 0x10e425684c31ed2 0xc003801b0aae 0x3c00f88f3000a 0x2092015c819002e) (w 0x96c20885590172 0x130c001801702f2 0xfac39d8557102a 0x14cc00d800b0056)))) (q (q (q (w 0x206400f8007000a 0x23cc01280088057 0x3c00184ad0872 0x1b2012c005002e) (w 0x560018087002a 0x9400a80011031 0x155c00f802b185a 0x600180070036)) (q (w 0x33f400480f50481 0x3c001828f028a 0xe5a003c005002e 0x131404d83d9162a) (w 0x2c40a8823090e 0x40038811008a 0x14cc06640099032 0x5640c8009000a))) (q (q (w 0x3da40bc811d0231 0x130c001801711f2 0x5440a80050a66 0x2400080070016) (w 0xa8400040079032 0x60038017001e 0x40028031002d 0x400e80328003)) (q (w 0x2d2003cd4f000b 0x2d740fc83db04aa 0x20944078e37061a 0x202c408801d056a) (w 0x140018001000e 0x20946358358800f 0x19843108d77127a 0x145428c83730b22))))) (q (q (q (q (w 0x12e42a48a4909c6 0x742958029000e 0x5c0018049031a 0x70416840078002) (w 0x2c0138d5103da 0x1c5c40d88230a56 0x74412830d07b6 0xb42004c0011022)) (q (w 0x8f4769881f0386 0x209418680091016 0x2044411881b11f2 0x63440a852f101e) (w 0x2c00380170092 0xc000801d0a56 0xc11180168013 0x80a007c0010a56))) (q (q (w 0x2c40f781f900f6 0x209440e804318a6 0x203c408881b1026 0x242ab800f04de) (w 0x2c00388150a5e 0x14000852b003a 0x20940c58d76800b 0x1524271880f1022)) (q (w 0x1240c680050972 0x400e8003002e 0x1e0098000800b 0x24c2374005800a) (w 0xa3c4908d010306 0x14ac014801d0032 0x155a004c0030002 0x40c14781530cda)))) (q (q (q (w 0x14ac00180170016 0x3372004c0090002 0x7bc2828dbb0a96 0x114262850d060a) (w 0x12400488111026 0xf6c38b8d770ee2 0x14bc2958817000a 0x3e00080031c6e)) (q (w 0x152407d839d0095 0x5c024818d0972 0x5746bb877112a6 0x14bc40980031c6e) (w 0x205c00e8825000a 0x400588150a56 0x1b3c68185f4802b 0x31444058c5508a2))) (q (q (w 0x54411800f1262 0x15740148e370086 0x2440688111026 0x1c5c6bb87710092) (w 0x74002882507b6 0x429780030a56 0x27c69f87b8801f 0xc1440e850519e2)) (q (w 0x204c02284c50b02 0xf6c38b80091022 0x205447c852b102e 0x124017852f0016) (w 0x3c00280030002 0x540118506802b 0xc0028049005e 0x5600780010a56))))))))) (q (q (q (q (q (w 0xc4118e5b04c5 0x5941a48001003a 0x6e44e2857d0a96 0x206c00a880b089e) (w 0x203437e8767001e 0x204400483db07be 0xc00280170092 0x14bc409800b102a)) (q (w 0x1600080130002 0x5c0008e971499 0x145432684d0801f 0x4e000801d0006) (w 0x4c2a4821b01b5 0x74295800302ca 0x4e00281730002 0x15f40e7804509fd))) (q (q (w 0x11f441185f71b36 0xa45b4804b0a92 0x5cc00080030a56 0x4473e4015800a) (w 0x54405818503ae 0x12c2a4847d001a 0x1440a817316d2 0x1cbc6bb8771102e)) (q (w 0xc3400583eb0e76 0x204400e8825101e 0xa40218e370aba 0x14bc409852b0006) (w 0x56c2b9400d8002 0x2f7c6358b5b0b86 0xa471b800d103e 0x208c40988170aba)))) (q (q (q (w 0xf6c38b8d770ee2 0xc34295852f0006 0x204400e8825101e 0x58c0c7400d8002) (w 0x152427186910b82 0x20444128173001e 0x14ac00e83df0ece 0x3447c881b101e)) (q (w 0x14bc0058005102a 0x2f9c2f2400f8002 0x1ec04e87b9014a 0x5c00780430162) (w 0x124002881502e6 0x14bc001800b1026 0x3440d852b003a 0x1b24391400f8002))) (q (q (w 0x840c384810916 0x1ac2a583fb080a 0x3440d800f103e 0x205429c80170212) (w 0x204c024814f000a 0x1e5c1f5873b1046 0x2c1ef876707ae 0x36000852f0006)) (q (w 0x15242be847d09fd 0x2da42e0804b0be2 0x38dc0218bdf0b56 0xc00281730052) (w 0x204c295801d102e 0x202a007c0010a5e 0x206c03589c50452 0x2034022854b001e))))) (q (q (q (q (w 0x1d9c00680090026 0x208c6bb83df0ee2 0xc024800b102a 0x26000852f1026) (w 0xa45248c6b0d21 0x7441280030a56 0x12e42a484e31022 0x5cc00080170012)) (q (w 0x4bc20f400d800a 0x24f43b383670c42 0x206c47c8d7707be 0x2c40a830d001a) (w 0x74412852b0a5e 0x152428a84e31022 0x5cc00b80090972 0x40018049000a))) (q (q (w 0x38dc0ae80fa801b 0x20944098817102a 0x12e42a4804b073a 0x140b980170012) (w 0x203c6bb877112a6 0x14ac00e800b001a 0x3e000852f0006 0x14ac01181991235)) (q (w 0x152400180490a2a 0x5cc00b80090972 0x4ba008c001000a 0x14640d68b650102) (w 0x6640118c6307ba 0x5c00484b90a92 0x203c1ef876702e6 0x740018049001a)))) (q (q (w 0x3c47c881b0a56 0x14bc0058005102a 0x1342005c0110002 0x2c2ab881d0142) (w 0x138c0078011103e 0x209400484b90a92 0x400e8003002e 0x3800502e6)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h40 h55 h59 h61 h79 h88 h92 h95 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2088121 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3952,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1046 u17 17),(R u40 Z2019 40),Z2922⟩,⟨⟨Z319,Z4119,Z319,Z319⟩,Z1262,Z2226,(R (R Z3224 u125 125) u128 128)⟩,⟨Z558,(R (R Z1497 u95 95) u125 125),Z2355,Z3591⟩,⟨Z795,Z1766,Z2654,Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3978 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1077 18),(R Z2089 u33 33),Z2965⟩,⟨⟨Z384,Z4139,Z384,Z384⟩,(R u18 Z1302 18),Z2253,Z3318⟩,⟨(R Z614 u92 92),Z1520,Z2376,Z3639⟩,⟨(R Z827 u79 79),(R u34 Z1801 34),(R Z2697 u114 114),Z3868⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4049,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1141,(R u34 Z2134 34),Z3004⟩,⟨(R u65 Z441 65),(R (R Z1366 u31 31) u59 59),Z2273,Z3451⟩,⟨Z654,Z1546,(R Z2458 u47 47),Z3735⟩,⟨Z948,Z1886,Z2753,Z3903⟩⟩,⟨⟨⟨Z244,Z4075,Z244,Z244⟩,Z1192,(R (R Z2191 u47 47) u59 59),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z506 u66 66),Z1411,(R Z2327 u125 125),Z3539⟩,⟨Z713,(R (R (R Z1653 u88 88) u92 92) u95 95),Z2604,Z3773⟩,⟨(R u18 Z974 18),(R u98 Z1938 98),(R Z2800 u114 114),Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3960,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1053,(R u40 Z2026 40),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z332,Z4123,Z332,Z332⟩,Z1268,Z2230,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z565,Z1502,Z2361,Z3596⟩,⟨Z814,Z1780,(R Z2673 u50 50),Z3837⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4029,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1089 18),Z2100,Z2977⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4156,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,(R u82 Z1322 82),Z2257,Z3325⟩,⟨Z618,Z1530,Z2380,Z3649⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),Z2710,Z3880⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4055,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2152 98),(R Z3015 u114 114)⟩,⟨(R u65 Z449 65),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z2297 u47 47) u61 61),Z3475⟩,⟨(R Z667 u79 79),Z1550,(R (R Z2487 u104 104) u128 128),Z3741⟩,⟨Z952,(R Z1900 u97 97),(R Z2776 u50 50),Z3909⟩⟩,⟨⟨⟨Z276,Z4103,Z276,Z276⟩,Z1200,(R u111 Z2197 111),Z3177⟩,⟨Z515,Z1447,Z2332,Z3547⟩,⟨Z719,(R (R (R (R Z1657 u88 88) u92 92) u95 95) u128 128),(R (R Z2619 u55 55) u59 59),Z3789⟩,⟨(R u82 Z1000 82),Z1958,Z2859,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z3966 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1063,Z2064,Z2948⟩,⟨⟨Z345,Z4129,Z345,Z345⟩,Z1277,Z2235,(R u63 Z3268 63)⟩,⟨Z584,Z1509,Z2365,Z3616⟩,⟨Z818,Z1791,Z2681,Z3848⟩⟩,⟨⟨⟨Z176,Z4038,Z176,Z176⟩,(R u82 Z1109 82),(R Z2114 u97 97),(R Z2991 u50 50)⟩,⟨⟨(R u1 Z417 1),Z4160,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1334 82),Z2262,Z3335⟩,⟨Z637,Z1535,(R u127 (R u111 Z2420 111) 127),Z3697⟩,⟨Z922,(R Z1850 u104 104),(R (R Z2726 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4063,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u98 Z2160 98),Z3086⟩,⟨Z460,Z1398,(R u111 Z2303 111),Z3493⟩,⟨Z674,Z1617,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3758⟩,⟨Z962,Z1905,Z2783,Z3915⟩⟩,⟨⟨⟨Z288,Z4109,Z288,Z288⟩,Z1236,(R u111 Z2203 111),(R Z3198 u61 61)⟩,⟨Z528,(R (R Z1470 u31 31) u61 61),Z2338,Z3561⟩,⟨Z723,(R u98 Z1739 98),Z2630,Z3803⟩,⟨Z1025,Z1997,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z3972 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1070 u81 81),Z2077,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z352 u79 79),Z4135,(R Z352 u79 79),(R Z352 u79 79)⟩,(R Z1286 u81 81),Z2241,(R u63 Z3272 63)⟩,⟨Z604,Z1514,Z2370,Z3620⟩,⟨Z822,(R Z1796 u97 97),Z2691,Z3860⟩⟩,⟨⟨⟨Z187,Z4044,Z187,Z187⟩,(R Z1126 u88 88),(R u34 Z2119 34),Z2997⟩,⟨⟨(R u1 Z426 1),Z4164,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1344,Z2268,Z3384⟩,⟨Z650,Z1540,Z2435,Z3719⟩,⟨Z935,Z1866,(R (R Z2748 u119 119) u125 125),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4069,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1187,Z2170,(R Z3093 u59 59)⟩,⟨Z488,Z1403,Z2311,Z3517⟩,⟨Z698,(R Z1628 u31 31),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3763⟩,⟨(R Z967 u81 81),(R u40 (R u34 Z1918 34) 40),Z2793,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4113,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1251,(R u111 Z2214 111),Z3220⟩,⟨Z546,Z1479,Z2343,Z3577⟩,⟨Z791,Z1754,(R (R Z2645 u119 119) u123 123),Z3823⟩,⟨Z1038,(R u40 Z2013 40),(R (R (R Z2911 u88 88) u104 104) u128 128),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3957,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1048 u17 17),(R u40 Z2020 40),Z2932⟩,⟨⟨(R Z322 u15 15),Z4120,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1264,Z2227,(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z559 u79 79),(R (R Z1499 u95 95) u125 125),Z2356,Z3593⟩,⟨Z796,(R Z1769 u33 33),Z2664,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3979 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),Z2093,Z2966⟩,⟨⟨(R Z400 u88 88),Z4140,(R Z400 u88 88),(R Z400 u88 88)⟩,(R u18 Z1303 18),Z2254,Z3319⟩,⟨(R Z615 u92 92),Z1527,Z2377,Z3641⟩,⟨(R Z828 u79 79),(R u40 (R u34 Z1810 34) 40),(R Z2699 u114 114),Z3873⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4050,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),Z3007⟩,⟨(R u65 Z443 65),(R (R Z1367 u31 31) u59 59),Z2276,Z3456⟩,⟨Z663,Z1547,(R u111 Z2462 111),Z3737⟩,⟨Z949,Z1888,Z2755,Z3906⟩⟩,⟨⟨⟨Z249,Z4076,Z249,Z249⟩,Z1196,(R (R Z2193 u47 47) u59 59),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R Z509 u66 66),Z1412,Z2329,Z3540⟩,⟨Z715,(R (R (R (R Z1654 u88 88) u92 92) u95 95) u128 128),Z2610,Z3774⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),(R Z2802 u114 114),Z3929⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z3963 u15 15) u79 79),Z88,Z88⟩,Z1057,(R u40 Z2028 40),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z333,Z4124,Z333,Z333⟩,Z1271,Z2231,(R u63 Z3265 63)⟩,⟨Z571,Z1503,Z2362,Z3613⟩,⟨Z815,Z1781,Z2678,Z3840⟩⟩,⟨⟨⟨Z172,Z4030,Z172,Z172⟩,(R u18 Z1094 18),Z2106,Z2978⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4157,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,(R u82 Z1323 82),Z2258,Z3327⟩,⟨Z625,Z1532,(R u127 (R u111 Z2411 111) 127),Z3661⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),(R (R Z2721 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4056,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1167,(R u98 Z2154 98),(R Z3016 u114 114)⟩,⟨(R u65 Z450 65),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3488⟩,⟨(R Z668 u79 79),Z1551,Z2488,Z3742⟩,⟨Z953,(R Z1901 u97 97),(R Z2778 u50 50),Z3912⟩⟩,⟨⟨⟨Z281,Z4104,Z281,Z281⟩,Z1202,Z2198,Z3194⟩,⟨Z516,Z1453,Z2333,Z3553⟩,⟨Z720,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2620 u55 55) u59 59),Z3799⟩,⟨(R u82 Z1012 82),(R u40 Z1959 40),(R u40 Z2875 40),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z3969 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1064,Z2065,Z2958⟩,⟨⟨(R Z348 u79 79),Z4130,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1280,Z2236,(R u63 Z3269 63)⟩,⟨Z595,Z1510,Z2367,Z3617⟩,⟨Z819,Z1792,Z2682,Z3849⟩⟩,⟨⟨⟨Z184,Z4039,Z184,Z184⟩,(R u82 Z1119 82),(R Z2115 u97 97),Z2992⟩,⟨⟨(R u1 Z421 1),Z4161,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1337 u92 92),Z2265,Z3337⟩,⟨Z638,Z1536,(R u127 (R u111 Z2422 111) 127),Z3706⟩,⟨Z924,Z1852,Z2733,Z3885⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4064,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2161 98),Z3087⟩,⟨Z471,Z1399,(R u111 Z2306 111),Z3495⟩,⟨Z675,Z1618,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3759⟩,⟨Z963,(R u40 (R u34 Z1906 34) 40),Z2787,Z3916⟩⟩,⟨⟨⟨Z289,Z4110,Z289,Z289⟩,Z1239,Z2205,(R Z3199 u61 61)⟩,⟨Z532,(R (R Z1471 u31 31) u61 61),Z2339,Z3572⟩,⟨Z777,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2636,Z3806⟩,⟨Z1027,(R u111 Z1999 111),(R (R (R Z2907 u88 88) u119 119) u128 128),(R (R Z3940 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z3975 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1072 u81 81),Z2080,(R Z2962 u123 123)⟩,⟨⟨Z353,Z4136,Z353,Z353⟩,Z1288,Z2242,(R u63 Z3273 63)⟩,⟨Z606,Z1515,Z2371,Z3632⟩,⟨Z823,(R Z1798 u97 97),Z2692,Z3861⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4045,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1129,(R u34 Z2125 34),Z2998⟩,⟨⟨(R u65 Z434 65),Z4166,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1355,Z2269,Z3385⟩,⟨Z651,Z1541,Z2448,Z3722⟩,⟨Z936,Z1867,(R (R Z2750 u119 119) u125 125),Z3900⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4070,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1189,Z2172,(R Z3094 u59 59)⟩,⟨Z489,Z1404,(R u111 Z2313 111),Z3521⟩,⟨Z701,(R Z1629 u31 31),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3764⟩,⟨Z970,(R u34 Z1922 34),Z2794,Z3923⟩⟩,⟨⟨⟨Z300,Z4114,Z300,Z300⟩,Z1254,(R Z2220 u123 123),Z3221⟩,⟨Z547,Z1490,Z2344,Z3578⟩,⟨Z792,Z1763,(R (R Z2646 u119 119) u123 123),Z3826⟩,⟨Z1039,(R u40 Z2014 40),Z2912,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1051,(R u40 Z2021 40),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z329,Z4121,Z329,Z329⟩,Z1265,Z2228,(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z560 u79 79),Z1500,Z2357,Z3594⟩,⟨Z797,Z1778,Z2665,Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3980 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1087 18),Z2094,Z2971⟩,⟨⟨(R Z401 u104 104),Z4154,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u18 Z1306 18),Z2255,Z3321⟩,⟨(R Z616 u92 92),Z1528,Z2378,Z3642⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1827 98),Z2700,Z3874⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4053,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3010⟩,⟨(R u65 Z446 65),Z1381,Z2283,Z3458⟩,⟨Z664,Z1548,(R u111 Z2465 111),Z3738⟩,⟨Z950,Z1894,Z2767,Z3907⟩⟩,⟨⟨⟨Z262,Z4077,Z262,Z262⟩,Z1197,(R (R Z2195 u47 47) u59 59),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R Z510 u66 66),Z1413,Z2330,Z3543⟩,⟨Z717,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z2615 u55 55) u59 59),Z3784⟩,⟨(R u18 Z983 18),(R u98 Z1950 98),(R Z2804 u114 114),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3964 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1058,(R u40 Z2029 40),Z2946⟩,⟨⟨Z336,Z4127,Z336,Z336⟩,Z1273,Z2232,(R u63 Z3266 63)⟩,⟨Z572,Z1504,Z2363,Z3614⟩,⟨Z816,Z1782,Z2679,Z3841⟩⟩,⟨⟨⟨Z173,Z4032,Z173,Z173⟩,(R u82 Z1107 82),Z2109,(R Z2989 u50 50)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4158,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,(R u82 Z1331 82),Z2259,Z3328⟩,⟨Z627,Z1533,(R u127 (R u111 Z2414 111) 127),Z3684⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1840 98),(R (R Z2722 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4059,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),(R u98 Z2157 98),(R Z3017 u114 114)⟩,⟨(R u65 Z452 65),(R (R Z1393 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3489⟩,⟨(R Z670 u79 79),Z1552,Z2499,Z3745⟩,⟨Z960,(R Z1903 u97 97),Z2781,Z3913⟩⟩,⟨⟨⟨Z282,Z4105,Z282,Z282⟩,Z1205,Z2200,Z3195⟩,⟨Z521,Z1455,Z2335,Z3559⟩,⟨Z721,(R u98 Z1735 98),Z2623,Z3800⟩,⟨(R (R Z1021 u88 88) u92 92),(R u40 Z1962 40),(R u40 Z2878 40),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z3970 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1065,Z2070,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z350 u79 79),Z4131,(R Z350 u79 79),(R Z350 u79 79)⟩,(R Z1282 u81 81),Z2239,(R u63 Z3270 63)⟩,⟨Z596,Z1512,Z2368,Z3618⟩,⟨Z820,(R Z1794 u97 97),Z2683,Z3854⟩⟩,⟨⟨⟨Z185,Z4040,Z185,Z185⟩,(R u82 Z1120 82),(R Z2116 u97 97),Z2994⟩,⟨⟨(R u1 Z423 1),Z4162,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1341,Z2266,Z3339⟩,⟨(R Z639 u15 15),Z1538,(R u127 (R u111 Z2425 111) 127),Z3716⟩,⟨Z926,Z1854,Z2736,Z3886⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4067,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1184,(R u98 Z2163 98),Z3091⟩,⟨Z472,Z1400,Z2307,Z3496⟩,⟨Z694,Z1620,Z2525,Z3760⟩,⟨(R Z964 u81 81),(R u40 (R u34 Z1916 34) 40),Z2788,Z3917⟩⟩,⟨⟨⟨Z293,Z4111,Z293,Z293⟩,Z1247,(R u111 Z2207 111),(R Z3200 u61 61)⟩,⟨Z541,(R (R Z1473 u31 31) u61 61),Z2341,Z3574⟩,⟨Z789,Z1746,(R (R Z2641 u119 119) u123 123),Z3813⟩,⟨Z1032,(R u111 Z2002 111),(R (R (R (R Z2909 u88 88) u104 104) u119 119) u128 128),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z3976 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1074 u81 81),Z2083,(R Z2963 u125 125)⟩,⟨⟨(R u40 Z362 40),Z4137,(R u40 Z362 40),(R u40 Z362 40)⟩,(R u18 Z1290 18),Z2243,(R u63 Z3274 63)⟩,⟨(R Z612 u92 92),Z1516,Z2374,Z3635⟩,⟨(R Z825 u79 79),Z1799,Z2693,Z3864⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4046,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1130,(R u34 Z2131 34),Z3001⟩,⟨⟨(R u65 Z437 65),Z4167,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1363 u31 31) u59 59),Z2270,Z3441⟩,⟨Z652,Z1542,(R u40 Z2450 40),Z3724⟩,⟨Z937,(R Z1875 u33 33),(R Z2751 u125 125),Z3901⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4073,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1190,Z2174,(R Z3096 u59 59)⟩,⟨Z497,Z1406,(R u111 Z2315 111),Z3524⟩,⟨Z702,(R Z1630 u31 31),Z2594,Z3765⟩,⟨(R u18 Z971 18),(R u98 Z1936 98),Z2795,Z3924⟩⟩,⟨⟨⟨Z310,Z4115,Z310,Z310⟩,(R Z1259 u17 17),Z2223,Z3222⟩,⟨Z548,(R (R Z1495 u95 95) u125 125),Z2345,Z3579⟩,⟨Z793,Z1764,Z2647,Z3827⟩,⟨Z1043,(R u40 Z2016 40),Z2920,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3959,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1052,(R u40 Z2025 40),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z330,Z4122,Z330,Z330⟩,Z1267,Z2229,(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z564 u79 79),Z1501,Z2358,Z3595⟩,⟨(R Z799 u15 15),Z1779,(R Z2671 u50 50),Z3835⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4019,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1088 18),Z2096,Z2972⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4155,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R u82 Z1319 82),Z2256,Z3324⟩,⟨(R Z617 u92 92),Z1529,Z2379,Z3644⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z2706,Z3875⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4054,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),(R Z3013 u114 114)⟩,⟨(R u65 Z447 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2285,Z3473⟩,⟨(R Z666 u79 79),Z1549,(R u111 Z2468 111),Z3739⟩,⟨Z951,Z1898,Z2768,Z3908⟩⟩,⟨⟨⟨Z275,Z4078,Z275,Z275⟩,Z1199,(R (R Z2196 u47 47) u59 59),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z512,Z1414,Z2331,Z3546⟩,⟨Z718,(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R Z2616 u55 55) u59 59),Z3787⟩,⟨(R u82 Z999 82),(R Z1955 u104 104),(R Z2805 u114 114),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3965 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1059,(R u40 Z2031 40),Z2947⟩,⟨⟨Z342,Z4128,Z342,Z342⟩,Z1274,Z2233,(R u63 Z3267 63)⟩,⟨Z575,Z1507,Z2364,Z3615⟩,⟨Z817,Z1789,Z2680,Z3847⟩⟩,⟨⟨⟨Z175,Z4035,Z175,Z175⟩,(R u82 Z1108 82),(R Z2112 u97 97),(R Z2990 u50 50)⟩,⟨⟨Z406,Z4159,Z406,Z406⟩,(R u82 Z1332 82),Z2261,Z3333⟩,⟨Z628,Z1534,(R u127 (R u111 Z2416 111) 127),Z3686⟩,⟨Z917,(R u98 Z1841 98),(R (R Z2724 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4061,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R u98 Z2158 98),Z3071⟩,⟨Z459,Z1395,(R (R Z2302 u47 47) u61 61),Z3491⟩,⟨Z671,Z1606,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3756⟩,⟨Z961,(R Z1904 u97 97),Z2782,Z3914⟩⟩,⟨⟨⟨Z287,Z4108,Z287,Z287⟩,Z1235,(R u111 Z2201 111),Z3196⟩,⟨Z522,(R (R Z1469 u31 31) u61 61),Z2337,Z3560⟩,⟨Z722,(R u98 Z1736 98),Z2624,Z3801⟩,⟨Z1023,(R (R Z1984 u47 47) u55 55),(R Z2881 u55 55),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z3971 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1069,Z2076,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z351 u79 79),Z4132,(R Z351 u79 79),(R Z351 u79 79)⟩,(R Z1285 u81 81),Z2240,(R u63 Z3271 63)⟩,⟨Z598,Z1513,Z2369,Z3619⟩,⟨Z821,(R Z1795 u97 97),Z2690,Z3858⟩⟩,⟨⟨⟨Z186,Z4041,Z186,Z186⟩,(R u82 Z1121 82),Z2117,Z2995⟩,⟨⟨(R u1 Z424 1),Z4163,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1343,Z2267,Z3341⟩,⟨(R Z640 u15 15),Z1539,(R u111 (R Z2430 u79 79) 111),Z3718⟩,⟨Z934,Z1860,(R (R Z2747 u119 119) u125 125),Z3896⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4068,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1186,Z2166,(R Z3092 u59 59)⟩,⟨Z486,Z1401,Z2309,Z3500⟩,⟨Z695,Z1623,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3762⟩,⟨(R Z966 u81 81),(R u40 (R u34 Z1917 34) 40),Z2789,Z3918⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4112,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1248,(R u111 Z2209 111),(R Z3201 u61 61)⟩,⟨Z542,Z1478,Z2342,Z3575⟩,⟨Z790,Z1751,(R (R Z2642 u119 119) u123 123),Z3816⟩,⟨Z1037,(R (R Z2007 u104 104) u119 119),(R (R (R (R Z2910 u88 88) u104 104) u119 119) u128 128),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z3977 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,(R Z2088 u33 33),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u40 Z363 40),Z4138,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u18 Z1297 18),Z2252,Z3317⟩,⟨Z613,Z1519,Z2375,Z3637⟩,⟨(R Z826 u79 79),(R u40 (R u34 Z1800 34) 40),(R Z2696 u114 114),Z3866⟩⟩,⟨⟨⟨Z194,Z4048,Z194,Z194⟩,Z1135,(R u34 Z2132 34),Z3003⟩,⟨(R u65 Z440 65),(R (R Z1364 u31 31) u59 59),Z2271,Z3445⟩,⟨Z653,Z1545,(R u40 Z2453 40),Z3733⟩,⟨(R Z940 u17 17),Z1881,(R (R Z2752 u119 119) u125 125),Z3902⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4074,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1191,Z2185,Z3111⟩,⟨Z498,Z1407,(R u111 Z2317 111),Z3536⟩,⟨Z711,(R Z1631 u31 31),Z2598,Z3771⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),Z2799,Z3925⟩⟩,⟨⟨⟨Z316,Z4118,Z316,Z316⟩,(R Z1260 u17 17),Z2224,Z3223⟩,⟨Z554,(R (R Z1496 u95 95) u125 125),Z2351,Z3589⟩,⟨Z794,Z1765,Z2652,Z3828⟩,⟨(R Z1044 u17 17),(R u40 Z2017 40),Z2921,Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
