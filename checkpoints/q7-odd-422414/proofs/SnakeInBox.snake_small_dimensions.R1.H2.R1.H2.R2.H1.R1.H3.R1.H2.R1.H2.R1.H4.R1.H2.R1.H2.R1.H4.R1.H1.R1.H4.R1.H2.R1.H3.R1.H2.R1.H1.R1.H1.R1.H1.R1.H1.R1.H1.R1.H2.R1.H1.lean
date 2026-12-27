import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2047656 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11289920813158069854226) (lf 15705358563) (lf 3424633)) (node (lf 114908697043081) (lf 32439015923739) (lf 1135039063399170220) (lf 136352327729216)) (node (lf 35736342732817) (lf 581639) (lf 136905641238745) (lf 35736342732817)) (node (lf 1417261) (lf 1744981) (lf 3522871) (lf 1417261))) (node (node (lf 13356032135) (lf 12416622771) (lf 1908841) (lf 95667175669776)) (node (lf 14161240211) (lf 68723839311931) (lf 132506990543024) (lf 138555109113976)) (node (lf 100617059377319) (lf 8560262142083443769480) (lf 139104664395965) (lf 100617059377319)) (node (lf 26941189316623) (lf 188022394601542) (lf 3342661) (lf 26941189316623))) (node (node (lf 10403045515) (lf 100617327796375) (lf 1080992019110232232) (lf 136349911810076)) (node (lf 5973155863) (lf 139101174472885) (lf 1099011914909499570) (lf 5973155863)) (node (lf 11879653543) (lf 14832771277) (lf 3293443) (lf 11879653543)) (node (lf 62126769446959) (lf 190221686292506) (lf 3473755) (lf 62126769446959))) (node (node (lf 918828892453707914) (lf 66524816023593) (lf 68727060930667) (lf 105565330604086)) (node (lf 102264984453258) (lf 106115557171361) (lf 139104664576181) (lf 102264984453258)) (node (lf 58827831861259) (lf 16174948557) (lf 3309861) (lf 58827831861259)) (node (lf 106114751766673) (lf 1810649) (lf 3285391) (lf 106114751766673)))) (node (node (node (lf 9799024774) (lf 133602810945683) (lf 57731273252903) (lf 3391869)) (node (lf 7674638247921714299016) (lf 1414162721943142426) (lf 70926084153425) (lf 133056342933606)) (node (lf 12953329821) (lf 13423403142) (lf 136905574121688) (lf 12953329821)) (node (lf 11879686315) (lf 14832804051) (lf 3473723) (lf 11879686315))) (node (node (lf 92918464454791) (lf 12685090997) (lf 66528037642281) (lf 126453501706256)) (node (lf 117108525670547) (lf 68723570810909) (lf 64329148424243) (lf 117108525670547)) (node (lf 127005875314855) (lf 614411) (lf 139104597278908) (lf 127005875314855)) (node (lf 1360112928808026126) (lf 1777753) (lf 3457359) (lf 1360112928808026126))) (node (node (lf 13624369291) (lf 100617260679318) (lf 59930564976683) (lf 1523770)) (node (lf 32437539397651) (lf 139100905971869) (lf 66528306159701) (lf 32437539397651)) (node (lf 12416589993) (lf 15906480269) (lf 3482023) (lf 12416589993)) (node (lf 35737416572945) (lf 8389369941) (lf 3318163) (lf 35737416572945))) (node (node (lf 1140973575) (lf 136901614297269) (lf 132507057873101) (lf 136351656640566)) (node (lf 103914654638235) (lf 106115490054304) (lf 136905641074869) (lf 103914654638235)) (node (lf 96218878664843) (lf 14027399313) (lf 3359023) (lf 96218878664843)) (node (lf 132504104607913) (lf 1777825) (lf 3457393) (lf 132504104607913)))) (node (node (node (lf 10134560903) (lf 133603213598867) (lf 1612345298024710182) (lf 3383707)) (node (lf 1204243) (lf 846779546229620890) (lf 13577380161132188794928) (lf 133056611369066)) (node (lf 1417385) (lf 14564270279) (lf 2072701) (lf 1417385)) (node (lf 12685025453) (lf 16443449557) (lf 3375425) (lf 12685025453))) (node (node (lf 109962438246537) (lf 16443220149) (lf 136904835915977) (lf 138548129792016)) (node (lf 188435) (lf 106115557187741) (lf 1666395641519685682) (lf 188435)) (node (lf 127005338427527) (lf 1679437) (lf 8658067569) (lf 127005338427527)) (node (lf 96768768655502) (lf 729161) (lf 3408215) (lf 96768768655502))) (node (node (lf 42333143965709) (lf 4362543159) (lf 1630361895557480490) (lf 1966192)) (node (lf 3959644179) (lf 9298010295745849426076) (lf 68727597867061) (lf 3959644179)) (node (lf 15637881001) (lf 183623811153990) (lf 3522823) (lf 15637881001)) (node (lf 97318524526737) (lf 12839492372788570325020) (lf 3359079) (lf 97318524526737))) (node (node (lf 79174434898054) (lf 136902151184565) (lf 130307900154029) (lf 128655343566906)) (node (lf 8117288054694580748428) (lf 178126521466952) (lf 1135043461982617780) (lf 8117288054694580748428)) (node (lf 129204227498123) (lf 1728595) (lf 3506479) (lf 129204227498123)) (node (lf 8855234388183685070992) (lf 14564335777) (lf 3424627) (lf 8855234388183685070992)))) (node (node (node (lf 11208351879) (lf 1089973376486105234) (lf 127558852821190) (lf 3506559)) (node (lf 10403111059) (lf 102816283967642) (lf 132507057660081) (lf 136355548954736)) (node (lf 1368103) (lf 15638077641) (lf 14020102025498824769596) (lf 1368103)) (node (lf 15906349229) (lf 9003002018649834406036) (lf 3547567) (lf 15906349229))) (node (node (lf 9597722763) (lf 1396146674501730326) (lf 136905372803241) (lf 105563585773596)) (node (lf 12215050386) (lf 103916399599773) (lf 133605898215603) (lf 12215050386)) (node (lf 1035923583082487942) (lf 14027432139) (lf 8657969217) (lf 1035923583082487942)) (node (lf 62125695688749) (lf 16711885001) (lf 3539287) (lf 62125695688749))) (node (node (lf 95118293082253) (lf 8120639543) (lf 129758144512170) (lf 105564793733166)) (node (lf 102814874558603) (lf 11806492703664571351072) (lf 139104933028083) (lf 102814874558603)) (node (lf 58827831877675) (lf 1712209) (lf 3244315) (lf 58827831877675)) (node (lf 132503030849705) (lf 14832738461) (lf 3539303) (lf 132503030849705))) (node (node (lf 26940249612303) (lf 1116998273120764072) (lf 139104127393965) (lf 126456722931776)) (node (lf 8117414157133615890572) (lf 14228750536) (lf 13872528070710125199448) (lf 8117414157133615890572)) (node (lf 129205167022219) (lf 679955) (lf 3408183) (lf 129205167022219)) (node (lf 32439284424723) (lf 194620672491619) (lf 3309941) (lf 32439284424723))))) (node (node (node (node (lf 1138823) (lf 102816619602099) (lf 16242229475) (lf 3449251)) (node (lf 114910844559501) (lf 1414163272303001642) (lf 1974385) (lf 138551351017536)) (node (lf 4362346513) (lf 6912794631) (lf 136905641238713) (lf 4362346513)) (node (lf 7315234859) (lf 7852466261) (lf 3359035) (lf 7315234859))) (node (node (lf 7305658333200028598407) (lf 12685058227) (lf 66528037642343) (lf 100065222246416)) (node (lf 14161436819) (lf 68723570860061) (lf 132506722107568) (lf 14161436819)) (node (lf 96218610196615) (lf 1663051) (lf 139104127525053) (lf 96218610196615)) (node (lf 1360113478899417126) (lf 188022394601494) (lf 3359055) (lf 1360113478899417126))) (node (node (lf 11476787339) (lf 101167352135846) (lf 1117020816129196200) (lf 138548935098396)) (node (lf 5973155873) (lf 106115557073053) (lf 133605831098546) (lf 5973155873)) (node (lf 12416524455) (lf 15906513101) (lf 3326211) (lf 12416524455)) (node (lf 62125695688721) (lf 190221686226970) (lf 3490139) (lf 62125695688721))) (node (node (lf 1171471) (lf 8120705081) (lf 68727060930637) (lf 126456051843126)) (node (lf 1286173) (lf 106115557105825) (lf 134706483601589) (lf 1286173)) (node (lf 10994736874783114616842) (lf 14027432081) (lf 3326245) (lf 10994736874783114616842)) (node (lf 132504104607917) (lf 1810641) (lf 3375473) (lf 132504104607917)))) (node (node (node (lf 1543626759) (lf 102816619585683) (lf 1612345848116297798) (lf 3416479)) (node (lf 7674638256168252850316) (lf 103916399648939) (lf 70926084153393) (lf 136354877866086)) (node (lf 12953329809) (lf 15436669062) (lf 136905574121656) (lf 12953329809)) (node (lf 12684992683) (lf 16443416787) (lf 3506491) (lf 12684992683))) (node (node (lf 110510650499207) (lf 12416622741) (lf 136905372803303) (lf 131951059927056)) (node (lf 98966516703378) (lf 68723570745373) (lf 63228563054643) (lf 98966516703378)) (node (lf 127004935774343) (lf 129206375243915) (lf 139104060407996) (lf 127004935774343)) (node (lf 97318524510375) (lf 8120901717) (lf 3490127) (lf 97318524510375))) (node (node (lf 13624500363) (lf 1515577) (lf 1630362445917470794) (lf 1572928)) (node (lf 1946378259) (lf 139100905906333) (lf 68727329415253) (lf 1946378259)) (node (lf 11879653513) (lf 8707854109071898132620) (lf 3514795) (lf 11879653513)) (node (lf 62126769446953) (lf 8389369933) (lf 3514795) (lf 62126769446953))) (node (node (lf 3154255887) (lf 106115288719529) (lf 132507057873069) (lf 138550679928886)) (node (lf 103914386186381) (lf 106115489988768) (lf 1135043461982863540) (lf 103914386186381)) (node (lf 129204361732267) (lf 132505178546321) (lf 3408175) (lf 129204361732267)) (node (lf 132503030800529) (lf 1712289) (lf 3482023) (lf 132503030800529)))) (node (node (node (lf 11208302727) (lf 837769598330101906) (lf 128108608643271) (lf 3408255)) (node (lf 82814444134824463330082835) (lf 103366643826858) (lf 13577380161131920359472) (lf 136355146301546)) (node (lf 1482921) (lf 15638012103) (lf 68727329366077) (lf 1482921)) (node (lf 11879686285) (lf 16443482325) (lf 3440961) (lf 11879686285))) (node (node (lf 2885804043) (lf 1499191) (lf 136904835915945) (lf 1277980)) (node (lf 188423) (lf 139101174472891) (lf 1666395090623021106) (lf 188423)) (node (lf 127005875298439) (lf 6241755211) (lf 8658067521) (lf 127005875298439)) (node (lf 96218677297294) (lf 991321) (lf 3424599) (lf 96218677297294))) (node (node (lf 86321394720907) (lf 66524816023607) (lf 130307900334251) (lf 1982578)) (node (lf 3959644171) (lf 1581121) (lf 13724918087124272185396) (lf 3959644171)) (node (lf 15637749897) (lf 183623811153934) (lf 3490065) (lf 15637749897)) (node (lf 132503030849709) (lf 16980353237) (lf 3424615) (lf 132503030849709))) (node (node (lf 95667176464522) (lf 136902151184553) (lf 139104396091597) (lf 131953878499386)) (node (lf 8117414157133615939732) (lf 1679561) (lf 2039929) (lf 8117414157133615939732)) (node (lf 102816082649227) (lf 696403) (lf 3522863) (lf 102816082649227)) (node (lf 1466419) (lf 120960776274080) (lf 3506547) (lf 1466419)))) (node (node (node (lf 13355835527) (lf 1482805) (lf 127558852821158) (lf 3539327)) (node (lf 12013723795) (lf 1548349) (lf 132506789224625) (lf 138554572243056)) (node (lf 56628540153895) (lf 14027399305) (lf 14020102025498287898684) (lf 56628540153895)) (node (lf 15906218125) (lf 5973368855) (lf 3178821) (lf 15906218125))) (node (node (lf 10403029131) (lf 1396146124410372118) (lf 132506789159081) (lf 126454307012636)) (node (lf 12215050374) (lf 139100906021037) (lf 134156727894226) (lf 12215050374)) (node (lf 1035927981128999046) (lf 14832738507) (lf 3162371) (lf 1035927981128999046)) (node (lf 35737416622121) (lf 6241738779) (lf 3359067) (lf 35737416622121))) (node (node (lf 112710479126669) (lf 4362543157) (lf 129758144315562) (lf 128654538260526)) (node (lf 85772310036618) (lf 11806492703664571285536) (lf 136905641320661) (lf 85772310036618)) (node (lf 32438747488267) (lf 7583965261) (lf 3522845) (lf 32438747488267)) (node (lf 106114751783057) (lf 16980353181) (lf 3359083) (lf 106114751783057))) (node (node (lf 82209907429036952849072140) (lf 1531963) (lf 1135039063399416012) (lf 128655746220096)) (node (lf 1318945) (lf 1630279) (lf 13872528070710125199416) (lf 1318945)) (node (lf 837765199746654346) (lf 7718199315) (lf 3424567) (lf 837765199746654346)) (node (lf 63225878470707) (lf 194621209362531) (lf 3342709) (lf 63225878470707))))) (node (node (node (node (lf 1204359) (lf 133602945179827) (lf 16242262243) (lf 3187075)) (node (lf 6493974569610265067656) (lf 1414163272303001626) (lf 62129722695729) (lf 128658296356966)) (node (lf 106113677893777) (lf 127007083520135) (lf 136905641107641) (lf 106113677893777)) (node (lf 7315267629) (lf 7852499029) (lf 3391803) (lf 7315267629))) (node (node (lf 1140924423) (lf 12148170901) (lf 62129454243881) (lf 102264245534736)) (node (lf 1946329107) (lf 68723839311925) (lf 1085497268139327664) (lf 1946329107)) (node (lf 127005338443943) (lf 630859) (lf 139104597410012) (lf 127005338443943)) (node (lf 1360113478899417102) (lf 188022394503190) (lf 3408207) (lf 1360113478899417102))) (node (node (lf 13624270987) (lf 101167352135830) (lf 1117024664621220008) (lf 1425454)) (node (lf 5973155849) (lf 139101174472877) (lf 2007157) (lf 5973155849)) (node (lf 11342766217) (lf 14027432077) (lf 3350935) (lf 11342766217)) (node (lf 35737416605713) (lf 190221015138330) (lf 3539291) (lf 35737416605713))) (node (node (lf 1140973579) (lf 8120639529) (lf 68727060930605) (lf 128655075131446)) (node (lf 85837127663781805736280084) (lf 106115288670369) (lf 139104933028053) (lf 85837127663781805736280084)) (node (lf 10994736881380184383498) (lf 132505178579089) (lf 3162411) (lf 10994736881380184383498)) (node (lf 132503030833297) (lf 1810593) (lf 3408241) (lf 132503030833297)))) (node (node (node (lf 79187223900077411688054791) (lf 133603213631667) (lf 1612345848116297766) (lf 3539325)) (node (lf 7674638256168252850312) (lf 103916399583387) (lf 13577380161132188991568) (lf 138553901154406)) (node (lf 105563922071696) (lf 5973286983) (lf 136905573990584) (lf 105563922071696)) (node (lf 11611234445) (lf 14295916693) (lf 3522875) (lf 11611234445))) (node (node (lf 110512261177481) (lf 16443187381) (lf 132506789404873) (lf 133050571571216)) (node (lf 116560313360530) (lf 106115557187765) (lf 1666395641519816786) (lf 116560313360530)) (node (lf 100617059360903) (lf 13691871370) (lf 3129472) (lf 100617059360903)) (node (lf 96768768688294) (lf 729173) (lf 3539279) (lf 96768768688294))) (node (node (lf 15944059559947) (lf 3825655861) (lf 1630362445917470762) (lf 1884262)) (node (lf 1946378251) (lf 7084401006900703232156) (lf 64329148440629) (lf 1946378251)) (node (lf 15637815465) (lf 5436432455) (lf 3547567) (lf 15637815465)) (node (lf 62126769446929) (lf 6241755165) (lf 3162467) (lf 62126769446929))) (node (node (lf 96216999387275) (lf 136902151184567) (lf 139104127639757) (lf 105565599039546)) (node (lf 121508719730829) (lf 106115221553312) (lf 1117027414004367540) (lf 121508719730829)) (node (lf 102815948431499) (lf 16174948497) (lf 3440943) (lf 102815948431499)) (node (lf 132504104607889) (lf 14832836769) (lf 3539313) (lf 132504104607889)))) (node (node (node (lf 13355786375) (lf 1089973376620331187) (lf 128108608643239) (lf 3441023)) (node (lf 10403094675) (lf 103366643826842) (lf 132507057856721) (lf 138554169589866)) (node (lf 1482925) (lf 13490512009) (lf 14020102025498824900700) (lf 1482925)) (node (lf 15906250925) (lf 14832803989) (lf 3473729) (lf 15906250925))) (node (node (lf 2885902347) (lf 1396146674501828646) (lf 128108608430249) (lf 100066027552796)) (node (lf 450583) (lf 103916399665309) (lf 134706483716275) (lf 450583)) (node (lf 819750800968704134) (lf 6241787981) (lf 8658034801) (lf 819750800968704134)) (node (lf 1450033) (lf 8120901717) (lf 3473751) (lf 1450033))) (node (node (lf 95117487743115) (lf 3825655849) (lf 130307900137643) (lf 2031736)) (node (lf 10404224881745549475850) (lf 35737953509409) (lf 13724936101522781667380) (lf 10404224881745549475850)) (node (lf 1400875) (lf 183623811121166) (lf 3522833) (lf 1400875)) (node (lf 106114751783081) (lf 14832803997) (lf 3457383) (lf 106114751783081))) (node (node (lf 95667176464518) (lf 864792845495992488) (lf 139104396091565) (lf 136351925076026)) (node (lf 8117414157133615939724) (lf 1745097) (lf 66528306077753) (lf 8117414157133615939724)) (node (lf 129205167055019) (lf 7718215763) (lf 3162419) (lf 129205167055019)) (node (lf 32439284441139) (lf 1859683) (lf 3539315) (lf 32439284441139)))) (node (node (node (lf 11208417415) (lf 7852171315) (lf 127558852591782) (lf 85771570872336)) (node (lf 14161207443) (lf 35738222026805) (lf 132506990739664) (lf 136355683172466)) (node (lf 56628540203047) (lf 15638143177) (lf 139104664527069) (lf 56628540203047)) (node (lf 8707709976289488486540) (lf 5973270551) (lf 3260741) (lf 8707709976289488486540))) (node (node (lf 11476770955) (lf 101717107957927) (lf 136904835670185) (lf 128653330300956)) (node (lf 3825475607) (lf 139100906021021) (lf 134156727894194) (lf 3825475607)) (node (lf 1384489) (lf 15906480331) (lf 3187075) (lf 1384489)) (node (lf 62125695688745) (lf 5570650139) (lf 3391835) (lf 62125695688745))) (node (node (lf 112711552966797) (lf 66524816023605) (lf 129207784521898) (lf 131953073193006)) (node (lf 102265051635858) (lf 11806492703664302850080) (lf 136905641320629) (lf 102265051635858)) (node (lf 58827831894059) (lf 7583965257) (lf 3178789) (lf 58827831894059)) (node (lf 132504104607919) (lf 139103053652125) (lf 3391851) (lf 132504104607919))) (node (node (lf 82209907429036952849072136) (lf 33539064487963) (lf 1080994218401956012) (lf 131954281152576)) (node (lf 2214830097) (lf 598087) (lf 13872528070710125068344) (lf 2214830097)) (node (lf 1053937981860438154) (lf 14228807826) (lf 3473719) (lf 1053937981860438154)) (node (lf 63225610002451) (lf 194621209395299) (lf 3252619) (lf 63225610002451))))) (node (node (node (node (lf 1204363) (lf 133603213615283) (lf 1892455) (lf 3375485)) (node (lf 7674566190327676371080) (lf 1414163272302936090) (lf 62129722499121) (lf 131956831289446)) (node (lf 10805813393) (lf 15436677319) (lf 136904835801273) (lf 10805813393)) (node (lf 7315365933) (lf 14564368595) (lf 3440955) (lf 7315365933))) (node (node (lf 2751602697) (lf 16443154611) (lf 66528037642313) (lf 105562780467216)) (node (lf 5704491029) (lf 68723839311901) (lf 1990771) (lf 5704491029)) (node (lf 100616656707719) (lf 876619) (lf 139104597409980) (lf 100616656707719)) (node (lf 1360113478899384334) (lf 188021991850006) (lf 3440975) (lf 1360113478899384334))) (node (node (lf 11476885643) (lf 101167352037526) (lf 1925227) (lf 1490998)) (node (lf 1269787) (lf 139101174472861) (lf 68727597867123) (lf 1269787)) (node (lf 15637749927) (lf 15906611405) (lf 3449251) (lf 15637749927)) (node (lf 62126769446957) (lf 1810525) (lf 3178845) (lf 62126769446957))) (node (node (lf 25839664226311) (lf 106115288719541) (lf 139104396091627) (lf 131953610063926)) (node (lf 85837127663781805736280076) (lf 106115490054320) (lf 139104933028021) (lf 85837127663781805736280076)) (node (lf 102816082665643) (lf 16174948553) (lf 3244331) (lf 102816082665643)) (node (lf 106114751733905) (lf 1777873) (lf 3441009) (lf 106114751733905)))) (node (node (node (lf 9597689991) (lf 133602945163411) (lf 1612345848116068390) (lf 3359103)) (node (lf 7674638256168252833928) (lf 102816351084699) (lf 13577380161132188991536) (lf 131957099724906)) (node (lf 160532187676712) (lf 14027399367) (lf 136904768684216) (lf 160532187676712)) (node (lf 15906218155) (lf 14832836821) (lf 3350935) (lf 15906218155))) (node (node (lf 109962438189190) (lf 12685058197) (lf 132506789404841) (lf 136349106503696)) (node (lf 1237015) (lf 106115557187757) (lf 1666395641519816754) (lf 1237015)) (node (lf 127005875364007) (lf 15705137290) (lf 8658067577) (lf 127005875364007)) (node (lf 96768768688270) (lf 8120901705) (lf 3359063) (lf 96768768688270))) (node (node (lf 24740957921293) (lf 66524279136309) (lf 1630362445917274154) (lf 1917034)) (node (lf 3959660571) (lf 9298023808194401697964) (lf 68727597867093) (lf 3959660571)) (node (lf 12416524425) (lf 5436399631) (lf 3383707) (lf 12416524425)) (node (lf 106114751783085) (lf 8389369885) (lf 3309923) (lf 106114751783085))) (node (node (lf 96216999387271) (lf 136901614297257) (lf 139104127639725) (lf 126456320278586)) (node (lf 6936696433977169445004) (lf 696397) (lf 1135041812513849524) (lf 6936696433977169445004)) (node (lf 129205167038635) (lf 1080978823225868432) (lf 3457327) (lf 129205167038635)) (node (lf 8855301943827497320616) (lf 14832771233) (lf 3391859) (lf 8855301943827497320616)))) (node (node (node (lf 10134610055) (lf 1089971177462849682) (lf 128108608413863) (lf 3473791)) (node (lf 12013707411) (lf 103366643761306) (lf 132507057856689) (lf 133057014022256)) (node (lf 12081004712) (lf 14564335817) (lf 14020102025498824900668) (lf 12081004712)) (node (lf 12684992653) (lf 16443416725) (lf 3522881) (lf 12684992653))) (node (node (lf 5033517067) (lf 1396146674501828630) (lf 136905372803273) (lf 102265050841116)) (node (lf 10134634630) (lf 139100906021045) (lf 134706483585203) (lf 10134634630)) (node (lf 1035927981531660455) (lf 7315628109) (lf 8658034753) (lf 1035927981531660455)) (node (lf 35737416622125) (lf 16711885013) (lf 3490135) (lf 35737416622125))) (node (node (lf 95118293049483) (lf 66524279136297) (lf 129758144512202) (lf 2064508)) (node (lf 102814874558611) (lf 11806492703664571351088) (lf 13724936103172250435636) (lf 102814874558611)) (node (lf 58827026571307) (lf 183623408467982) (lf 3391763) (lf 58827026571307)) (node (lf 97318524493969) (lf 16980353229) (lf 3506535) (lf 97318524493969))) (node (node (lf 95667109314694) (lf 1116994424628740264) (lf 132507057627309) (lf 138550948364346)) (node (lf 8117414155484147122316) (lf 1745101) (lf 66527500640313) (lf 8117414155484147122316)) (node (lf 129204361715851) (lf 942163) (lf 3359031) (lf 129204361715851)) (node (lf 63225878454323) (lf 63229100089443) (lf 3277173) (lf 63225878454323)))) (node (node (node (lf 13355901063) (lf 7852204085) (lf 127008761233574) (lf 1179664)) (node (lf 12013756563) (lf 35738222026781) (lf 132506990739632) (lf 138554706460786)) (node (lf 56628540137479) (lf 15638012041) (lf 139104664527037) (lf 56628540137479)) (node (lf 1433647) (lf 5570617367) (lf 3293509) (lf 1433647))) (node (node (lf 13624254603) (lf 101717107957911) (lf 1117024664621465800) (lf 131951865233436)) (node (lf 5972959255) (lf 106115557138589) (lf 134156727763122) (lf 5972959255)) (node (lf 3825606697) (lf 13758980237) (lf 3227907) (lf 3825606697)) (node (lf 35737416622097) (lf 190221686292554) (lf 3440987) (lf 35737416622097))) (node (node (lf 918828891648401546) (lf 4362543145) (lf 1941613) (lf 102266795671606)) (node (lf 102265051635850) (lf 106115557171377) (lf 139104664576213) (lf 102265051635850)) (node (lf 58827026554891) (lf 7583965201) (lf 3227941) (lf 58827026554891)) (node (lf 132503030849681) (lf 1135028616360984732) (lf 3457387) (lf 132503030849681))) (node (node (lf 114908697059469) (lf 33539064422427) (lf 1135037413930401964) (lf 133053792796736)) (node (lf 4362346525) (lf 843847) (lf 13872528070709319761976) (lf 4362346525)) (node (lf 1053944578930204810) (lf 16242073746) (lf 3506487) (lf 1053944578930204810)) (node (lf 63225878437907) (lf 133606435250403) (lf 3375481) (lf 63225878437907))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19660e181cd0cb1 0x196431081c10c4d 0x196618b82f88c43 0x15b22e8c6110ba1) (w 0x16422b6c5d30c06 0x15342cb46a38c22 0x1a9630186008b2f 0x180c2f346a78b26)) (q (w 0xffc20c46018c02 0x1aae30885688d53 0x14b2356c42309f1 0x183a2a7c54f0c1e) (w 0x18442c146af8c22 0x1ac62a485d48b07 0x50c12246b38822 0x83c00446b58492))) (q (q (w 0x1abe35785fe8d6f 0x1aee35686b98a5a 0x11122b4c6a30ad1 0x18442f146bd828e) (w 0x1afe29684930c1e 0x6ca2a9c5cb0aa5 0x4740d146c182ea 0x1b1635585e28d87)) (q (w 0xb72363c20d0525 0x186429646c98382 0x1b360ae81a48d97 0x22367c6450c92) (w 0x18142ba46d18422 0x80608782010aba 0x13c22bac2a105ad 0x10a424746d3845a)))) (q (q (q (w 0x4c01741bd837a 0x6bc022845a8dab 0x5ac0e9846b0daf 0x1b6e11082128db3) (w 0x1b760c5818f0a4d 0x12fa36fc4670939 0xac433b46e189b2 0xaf433646e38d06)) (q (w 0x1422371c6e3058e 0x17ac2d446e5886e 0x1ba60f482ec8dcf 0x15c42d5c5cb0b55) (w 0x151e2a3857a8dd7 0x15ee06b80d90011 0x162a2ddc6110b75 0x182c2c2458b8a96))) (q (q (w 0x162e2c585c28ddb 0xb42377c5bb0c0d 0x1bc617482ed0322 0x158c17885450b41) (w 0x185630a852c8de7 0x1bd61eb83d305f1 0x14ac37bc19505d5 0x7ec32346f9858a)) (q (w 0x1bf609781ac8df7 0x37237fc5490add 0x15da06ec0df000e 0x152c2bf40df8c22) (w 0x15de30185b28a97 0x17fc2bfc6110b5d 0x124c2a685ec8b5f 0x15bc2f586168b67))))) (q (q (q (q (w 0x1c060d3856f8a5a 0x169a381c54d0ae5 0x5a40d747058aee 0x1c260e782ea8e0f) (w 0x4bc124470b858a 0x1c3e30586088e1b 0x45a388c147022d 0x73c08b471383aa)) (q (w 0x1c5e16282ea8e2b 0x151608785450ac5 0x14322b1c0410365 0x75438a471989b2) (w 0xb9c0c482928e2b 0x1374388471b855e 0xa4a388c50d0a1e 0x6b238ec295008e))) (q (q (w 0x5d422d471f82ea 0x1c8e0ee82e68e43 0x168a392c3ff08b1 0xd9c37a45a38c22) (w 0x1ca630585bc8e4f 0x1c9e32b87270ca1 0x192c395c5370ca9 0x1cbe26c85088e5b)) (q (w 0x1072398c3770ca5 0x1c5a399c125085e 0x16d238bc1170e2a 0x78c17547358d62) (w 0x90a39cc2c50e6f 0x180c2d3473b8446 0x4bc39d87148e7b 0x1cfe097841c8e77)))) (q (q (q (w 0x1a223a0c12f0365 0xa7c321474386ee 0x1a8c30747458542 0x103a307c52d05b6) (w 0x158c14b46a38846 0xfdc327456382e6 0xc6422147478ca6 0x6c23a4c4a1093e)) (q (w 0x18623a5c12103aa 0x80c14946198b96 0xc74251474d855a 0x15242f4474f862e) (w 0x10123a9c4930ea3 0x116a3aac04908b6 0x12023abc18b0332 0x18442ed47598686))) (q (q (w 0xa8c0ae82868bb7 0x44408a82768c23 0x1d760df82dc8eb7 0x17c2362c6c5091d) (w 0x1d7e2c385f18c06 0x128c24f834308fd 0x15e23b1c1510ec3 0x1d962f785798c16)) (q (w 0xb423b3c1f30525 0x17fc27f47698452 0x88411482948ed7 0x1dbe0c481168edb) (w 0xa5414c818b02f9 0x1dce302853a8ee3 0x1dd608780010aba 0x19520abc15702be)))))) (q (q (q (q (q (w 0x182c2f7415f898e 0x1d963b282368bdf 0x20afc15f0cad 0x179229dc53d0a76) (w 0x131c258453d8e1e 0x1dde0c4817e8bcb 0x16143bcc60b0ad5 0x7a416882e68ef7)) (q (w 0x1dfe08881130efb 0x14622a6c54d0b19 0x474208458d898e 0x1e0e2c186068f03) (w 0x11723c2c5490af9 0x11723c3c0470092 0x1daa3c4c043008a 0x108c27f476b8846))) (q (q (w 0x17a42a485948f17 0x14923c6c2dd0a93 0x94c325478f88ce 0x1e4e26285288f23) (w 0x16242efc5eb0bbd 0x14ac11885248f2b 0x62c0c881ae8f2f 0x1e6e0a081ae8f33)) (q (w 0x13b22eac7850ba9 0x1e1629585250462 0x113a3cec1fb0509 0x1e54143479f82ba) (w 0x17723cac15d089e 0x131429347a18c16 0x1e9613582e68f47 0x14aa2eec7790bb9)))) (q (q (q (w 0x108420547798726 0x1ea615985288f4f 0x1e2a3d5c4a30ca1 0x6fc315478b8766) (w 0x67c0e0865d8cba 0x1976310865c8f5b 0x1a023d7c4610a35 0x118424847b184b2)) (q (w 0x180e30185d28f67 0x18e2362c6c5034d 0x53422146398546 0xbe23dac49d0942) (w 0x15e42de47b78772 0x16f608882788af3 0x13ba3dcc45b0cf5 0x1eee284850f045a))) (q (q (w 0x131c3dec3b309f9 0x103c2ea82388f7f 0x1f0626285088bab 0x9d23e1c4210a1d) (w 0x54422047c58442 0x143a3e3c5090a1a 0x177c22747c9829a 0x1d640cc86f68f97)) (q (w 0x15ce2d985728def 0x92412281430271 0xbb411482ea8b67 0x43b9859a8f9b) (w 0x7e43ba477385e2 0xac41ef47cf83ea 0x52413b47d18566 0xbe23e9c2eb05d2))))) (q (q (q (q (w 0x83414c47d586ce 0x1f6615782968faf 0xba2379c6f3021d 0x14923edc2ed0322) (w 0x136429247dd8722 0x1f8621e85088fbf 0xc223f1c02d05f1 0x83412447e58622)) (q (w 0x1fa61c984ba8fcf 0x1fae28481510a19 0x13f23f6c20d0985 0x131c357c52d0d5e) (w 0x1fc639486128fdf 0x8da3f9c52d077e 0xddc0fd83c10af2 0xc9419487728af3))) (q (q (w 0xc64187841c8feb 0x14cc15382d88fef 0x1fee1a3847e8ff3 0xa0622882810965) (w 0x112a3fec1e9093d 0x10ac25147ff88c2 0x185e30b852c9003 0x108425145eb8bd6)) (q (w 0xb7427f8803836a 0xedc3db480584c6 0x1f561b087d48f6f 0x201e11382310525) (w 0x23c045800f005d 0x1e6e3cd81b29013 0x13c2405c20d0979 0x16da406c11708de)))) (q (q (q (w 0x9cc08b454b8a96 0x2046217841a901f 0x50409c48138252 0x184e309852c902b) (w 0x182630488178c16 0x186629686190b6d 0x145240cc18f02f5 0x1684178481b8c12)) (q (w 0x120409588108b43 0x1254284412b822e 0x16de2e585b69023 0x160240ec1790da1) (w 0x8dc30d85818b32 0xa8c142481f8a5a 0x208e12582ec9043 0x12342f4c5eb0bd1))) (q (q (w 0x209e37a8528904b 0x91a414c1e905cd 0x143a415c021003e 0x20740bd482d84de) (w 0x91400e8138905f 0x1ae427f48318486 0x1734302859a8d73 0x108c205459b85e2)) (q (w 0x20d60a482469067 0x91241bc26b0485 0xc8c22e4839813a 0x107c00f82489077) (w 0x106c0a1850e907b 0x4a420d483f8866 0x81425e48418866 0xc184484389ba))))))) (q (q (q (q (q (q (w 0x1452423c32d108b 0xc2229ec48d0a7a 0x212620c841b0042 0x1af620c86bd083d) (w 0xa1c2c2c8170b09 0x212e1188294902f 0x1102426c42b0a11 0x81425f484f828e)) (q (w 0x2b4078485189ba 0x167e2cf82f090a7 0x12ec261822709e1 0x215e21c811690ab) (w 0x170a42cc3e905d1 0x12c19645c38b96 0xa122e5c45908ae 0x1cf42e945858b0a))) (q (q (w 0x1cf61e985248ba7 0x78c08b485b89be 0x16a62f585a890bb 0x17ae29687f10781) (w 0xd423f8c6f50a49 0x62c0bd485f85fe 0x26c00448618516 0x2196215849c90c7)) (q (w 0x219e122801d0485 0x1b52434c26d0a19 0xb4c32e46d5828a 0x1ab629a86ac8cbb) (w 0x1cea0dec5350379 0x1504000473b85be 0x150e2a180008a83 0x32000c53f0001)))) (q (q (q (w 0x155c049400d8aa2 0x14fe2ae810e8127 0x43a2a8c55f021d 0x1674178410f8ac2) (w 0x14b630d852c85e3 0x1552049c60b0125 0x16642ad45558b32 0x362cc800c8aaf)) (q (w 0x15922adc6050b99 0x17f4000455d8c0a 0x15462fe85508003 0x1502178c5e105e1) (w 0x17242cf45418b92 0x150e2c785428abf 0x1d522b0c5330ae9 0x1cd42054565808e))) (q (q (w 0xebc1d5855e8aeb 0xebe09982128757 0x45a2c7c0a306f9 0xc9c42f45998316) (w 0x167e39485a48b3b 0x4e22d2c0cf1041 0x28c25e40138026 0xb622e4c4bb06fa)) (q (w 0x1ca430945cd853e 0x17f619387f28bc3 0x1fc2302c3470941 0x11c0be460b88e6) (w 0x1404e85b28c37 0x1d562a785908e6b 0x45a3f9c5e90921 0x16bc1d1482183d2))))) (q (q (q (q (w 0x78c41044fd89fa 0x1fa61c487e88b5f 0x208625e838b0985 0x1274251819508fd) (w 0x14a40cc847c90bf 0xf0a39ec73d10d7 0xf3c067851b0dde 0x136c42646ef8546)) (q (w 0xc0417e877290db 0x21c616182ea90df 0xfca439c75505b9 0x2741be4875820e) (w 0x91c0a8844490ef 0x21ee2d4835290f3 0x1a9e16e86a709fd 0x7cc43ec371097d))) (q (q (w 0x17862f083c290ff 0x220628584150485 0x1fca441c2b30a55 0x504121488588c2) (w 0x21b61db886c910f 0x13f2444c6090a31 0x9c440744fd816a 0x222e3aa82d8901f)) (q (w 0xf02411c1b51045 0x12a628c85a50952 0x1202446c45f08ad 0x224622e888f831e) (w 0x13f2449c0190011 0xbf43fa44fd84b2 0x172a44bc301112b 0xafc08b489988ce)))) (q (q (q (w 0x119423186f29137 0xba40c881f088c7 0xabc175446585da 0x21ac29246f383c6) (w 0x2276272852490d7 0x143244fc42b1091 0x228628c824b098a 0x12a2451c2a10c1d)) (q (w 0x1cd2254c3cf019e 0x8c429547358146 0x31c0f98294914b 0x22a62f885be914f) (w 0x3e407a80950159 0x22b60c881169157 0x45a3eec38f0fb9 0xbaa0f5c1eb03ca))) (q (q (w 0x101420c48af83da 0xe9400583569163 0xffc22b400b8602 0x13fc10f84d49167) (w 0x138425e48b589f2 0xcd41998350916f 0xcd608282ea8667 0xbb245cc1e7022d)) (q (w 0xcfc04348bb83da 0x107c189841a917b 0x23061598296917f 0xffc459833b0b95) (w 0xa5c11182169187 0x36414b48c58532 0xdf2464c179118f 0xe82465c32d000e)))))) (q (q (q (q (q (w 0x5bc24048cd85fe 0xa5a467c45d08ae 0x11cc3c248d182de 0x172c216840291a7) (w 0x90a46ac4670dbe 0xd1c44748d7841a 0x58a447c45708ba 0xb9a0b1c5510ace)) (q (w 0x8409a455184da 0x8622b3c41b0832 0x236612482470442 0x236e12583a90a19) (w 0x106246ec43705f1 0xc4442448df8862 0xe4c3dd48e18832 0x2396215884d11c7))) (q (q (w 0x19661c783410cb1 0x45a473c4690939 0x1d5c29548e98292 0x11b417c48eb88de) (w 0x23be15082d891db 0x142a478c2a105b5 0x14aa479c4e704d2 0x14a247ac46f0576)) (q (w 0x85a47bc4e7056e 0x23e61498297013e 0x23ee17a83190f75 0x23f630a85f10959) (w 0x922446c3231119 0x9a428648ff8416 0x240e11884ee9203 0x14aa482c83f022d)))) (q (q (q (w 0x20fa483c46f0596 0x9bc08b490987ea 0x24360a4850e9217 0x13ba487c4e7022d) (w 0x1b7a488c4410226 0x7c3f246df8faa 0x23361bb88cc9227 0x2332473c7d511cd)) (q (w 0x137448046198c32 0x8340b78292919b 0x245641f85669203 0xa5248bc1990a51) (w 0x81c25f4919841a 0x1ac4205491b89ba 0x247e02c8084923b 0x1f7a490c4750a4d))) (q (q (w 0xb9a491c2f908e6 0x8344184925855e 0x12a615184a8924f 0xbe2494c14d0881) (w 0x13a4286492b88d2 0x10e42158138925b 0x12cc10e84d6925f 0x11bc293421d895a)) (q (w 0x11ac0f284a089af 0x227644e82f89263 0x1e12425c2271095 0x45a499c2f908da) (w 0x151249ac2c50582 0x123a0e3c1c70396 0x142c1738421036a 0x24de13682e88397))))) (q (q (q (q (w 0x128a49cc4010b91 0x88c109493b8292 0x1b4c11882e8927b 0x10bc3fe493f89e2) (w 0x25062af85f88ffb 0x234a4a1c5b70be5 0xd0c17c48d385ee 0x251e17b847c928b)) (q (w 0xe824a4c3770745 0x108c249494b86ee 0x253e3688294929b 0xa1a3b5c54f0ed5) (w 0x1bd449949518b16 0x254e28e85c89267 0x142a4aac4e70a19 0x11b42924957901e))) (q (q (w 0x256e270852892b3 0x12724aec5810471 0x203a4afc2f9068e 0xb94287496188ea) (w 0x1274280852492c7 0x9cc287496588e6 0x25a60ca852692cf 0x143417483931205)) (q (w 0x25ae1c884ee9207 0x133c231496d8a16 0x33c1e044cf89a2 0x25c61ff86bc92df) (w 0x25ce00e809d0011 0xa624bac2630cd1 0xffc22e497782ea 0x25ee151851a92f3)))) (q (q (q (w 0x14623d9c5490f65 0xa9615282d9043e 0xf561ec83d505f1 0xa7614e825b05b1) (w 0x6de0db81bb021d 0x6ee1c883870975 0x10624bec06f0361 0x12640d7497f87ea)) (q (w 0x6c24c0c1750e42 0x6ba4c1c4150936 0xe1c1be498583a6 0x26261118528930f) (w 0x1dde0d887770365 0x262e1db88e70f6d 0xcb21c3c38710ed 0x21de22e8459067a))) (q (q (w 0x21c245ac9411169 0x84414a494183c2 0x263e15f82e8931b 0x1a9a4c8c2c31135) (w 0x3e2353c1c10846 0x20224c9c0f5012a 0x26560478153063e 0x265e0c881950a55)) (q (w 0x22424ccc1470275 0x12f2448c8b307fe 0x6b24cdc20709ba 0xab408b499d824a) (w 0xa4a4d0c2af133f 0x12824d1c297013e 0x65c02f49a58322 0x18ca4d3c0f101e6)))))))) (q (q (q (q (q (q (q (w 0x1e0c3d749a98546 0x69a308c2a30c22 0x130c32947838232 0x238e47185089357) (w 0x24463dd89110f8d 0x26b608881d30e91 0x69a4d7c7030349 0x89c10945738ae6)) (q (w 0x23c24d8c4c30976 0x91a3d9c1cd0f66 0x63c24f49b3825e 0x107c0a38134936b) (w 0x1dec14341358832 0xa7c08082da936f 0x1dee3bd82829373 0x206622e881908ad))) (q (q (w 0x12c22eec5dd089d 0x117c22d49bb83f6 0x15762ae853e937b 0x68a4dfc5ef0961) (w 0x7ec11a49c18e06 0x271611385269387 0x24922b4c5690345 0xb8413a49c783c6)) (q (w 0x272628687eb0452 0x6a24e5c1990901 0x6c20f477b8ef6 0x54425149cd8032) (w 0x27460df88f0939f 0x14aa4dec1551379 0x1d3c495447988f2 0x274e0ce81169257)))) (q (q (q (w 0x13e026804f0ee9 0x32e06580a501c9 0x12723bac3f7095d 0x13642e449d5886e) (w 0x149a4ecc1bb13af 0x88408b846f0576 0x276428687eb0db6 0x136425e84bb0146)) (q (w 0x116419e845c93b3 0x276e035861e867b 0xd524eec1c10c95 0xc1c01149df85fe) (w 0x278e1af849293c3 0x36a2b7c56f0351 0x6ec2e449e581f2 0x27a60a4850a93cf))) (q (q (w 0xcb24f5c46b08b1 0x66422e82970092 0x45c0b7833d08b2 0x143436d87eb0442) (w 0x12ec4f384bd0146 0xc184813493cf 0xbfc1ab49ed865a 0x272c14b49ef8d0e)) (q (w 0x5fa4e5c33d08b2 0x224a4f8c1ad0316 0x224e0d781ad0082 0x59c4f9c2971346) (w 0x13b24fbc11713eb 0x27e629585270726 0x224a4fdc167022d 0x2084369489383a6))))) (q (q (q (q (w 0x62c14a49fd897a 0x22fc18449ff8532 0x280e17f86789403 0xa4a502c3ff0835) (w 0x50c0d64a078452 0xbec20f4a098292 0x283615d88f89417 0x13b2507c38906f9)) (q (w 0x245c29247798ef2 0x6cc0b58776922f 0x284e23784589423 0x13aa503c221140d) (w 0x1f5425144eb8ef2 0x2856233849e8ef3 0xa5a50bc32706a1 0x85c14c416d82da))) (q (q (w 0x286626c8526842f 0xba250dc3f70cc5 0xd1c23e4a1d855a 0x28860a181b0943f) (w 0xba2511c17510ed 0x1172512c2ad140e 0x131443e4a2782ea 0xab4504811690fb)) (q (w 0xbd41ef4a29855e 0x9cc17643df85e6 0x263405084be9457 0x28b6230864e931b) (w 0x287e2938a1f0a51 0x28be0d681750ec1 0x25f2518c2b305d5 0x1b400441238246)))) (q (q (q (w 0xda417c406f80de 0x740d8497d86c6 0x63c08b4a33802e 0x28de5198862946b) (w 0x45a51cc2470486 0x6544fa4a3b83a6 0x5ac4f54a3d8332 0x290618e884e947f)) (q (w 0x143a521c50b0a1a 0x13bc1c882f5109e 0x50c13c484f9486 0x25fe17d897e84f3) (w 0x8c440380470529 0x6540d64a45844e 0x10c0bf4a47831e 0x4445048a498362))) (q (q (w 0x123a525c1490286 0x293e0e08a4d8846 0x1e3a528c2b305cd 0x14aa452c467114a) (w 0x10ac24f4a538dea 0x1cb43aa89b894ab 0x1bd43ea852509ca 0x187c15d8649037e)) (q (w 0xb1432582cb0c66 0x26e623a836714a6 0x62c4f584150359 0x26b45298191093e) (w 0x1bd429287d509ca 0x11d44dc864506ce 0x295e193887a935b 0x193c52b8063035d)))))) (q (q (q (q (q (w 0x1494272872d135a 0x62c1ac86f50faa 0x6444dc8645058a 0xdb423a836714a6) (w 0x26b621b86f48e5b 0x143c28e81490949 0x1bd439383b90fc2 0x120e21c84830a22)) (q (w 0x120c3db836112c9 0x13940a487788e4f 0x1c9c3f0c7eb0a1e 0x10e43f047278872) (w 0x26e627385088fc3 0x10dc2738229104d 0x294e2338526904f 0x139c4dc88270a19))) (q (q (w 0x1eda3f0c7e1022e 0x1f8421b85010c16 0x139c114850a8c17 0x26e623987b6904f) (w 0x209e27388270a4e 0x1f844138483022d 0x25943db44838c16 0x12643ee87d4904f)) (q (w 0x26e424f4499904e 0x120c30587e10932 0x12663a3864c8907 0xbe2305c3270785) (w 0x174c205436b86d6 0x14c423088248ba7 0xb2616485288fbb 0x18ca3f0c4330835)))) (q (q (q (w 0x1bbc0cd819901ee 0x209632b845f0902 0x209e20d814d0361 0x45c0bd81251401) (w 0xc224b2c04b07fe 0x4440b585670626 0x14104820f12ca 0x22b4250496587fe)) (q (w 0x84c43c842f0a56 0x163c42a85c909c2 0x230c19682f70672 0x212400f802108aa) (w 0x12c4b28009060a 0x3dc4d4487987fe 0x163c295885492cb 0xa2c461832d05ee))) (q (q (w 0x12c22a83ff10f2 0xc24002837c8b1f 0x21e417985ca90f3 0x11542c784c31042) (w 0x1bac0d3458f87fe 0x12414b82129353 0x45c094832d000e 0x2154113846f0a3e)) (q (w 0x22fc46584bb0986 0x163c19e845905ea 0x163c19e884707fe 0x11b442a458f87fe) (w 0x211e1ff82f910f2 0x125c10381b102f5 0x22cc0c788910256 0x208417b89cd08ba))))) (q (q (q (q (w 0xd6c45a412b87fe 0x1d442ff848d06ba 0xecc1d085b50afe 0x194425d853506e2) (w 0x4ac288846709be 0x108420b88470702 0x129c42288490612 0x117c32a82fb07fe)) (q (w 0x222095c58f1166 0x6a40d189db036a 0xd541af87aa8aff 0x1eae044861f13b6) (w 0x138432b852f0c2d 0x45c2b38205097a 0x1bfc2d587ab0282 0xf4322857f0ae2))) (q (q (w 0x195417d878902ee 0x11740aa88b3031e 0xc54189830f0b1e 0xffc09588bf0232) (w 0xc561d984fc8627 0x206410884c306e2 0x14d409481250c8e 0x119c2708651022e)) (q (w 0xffc22e88b3031e 0x9143234845898a 0x25cc27ec3b309fa 0x1b4c29783710146) (w 0x1314422865710aa 0x22fc18980090b92 0x163c09582f5060a 0x2412095c3ff0caa)))) (q (q (q (w 0x232c459845d031e 0x136c1ff82f30622 0x136c43c812b09ba 0x49441743138256) (w 0x45c219841b0042 0x1ada2c7c12b07fe 0x1ade20d85670042 0x1400f82470425)) (q (w 0x1adc20b85030612 0x163c088816f02d6 0x137426d82f9067a 0x105e1ff84c30256) (w 0x145428b83c712c9 0x117c0cd81990c0e 0x194422c85310a9e 0x44435b8a3f02d6))) (q (q (w 0x25c324890507fe 0xc1400486d1013e 0x130c20b83110862 0xffc26284dd0626) (w 0x279a04bc6570256 0xc4e1ff84bd040a 0x206443c82f70659 0x105e1ff84bb1422)) (q (w 0x45c20b820d13cd 0x8442484330626 0x28c0048305139a 0xffc04b84bb097a) (w 0x1b7439240978256 0x814420811708de 0xffc26c89d9097a 0x14242188308860b))))))) (q (q (q (q (q (q (w 0x1c00184bb130e 0xffc0958305012e 0x22fc11e850e8627 0x136c17c83110862) (w 0x45c0b8833d0626 0xc1404b82051082 0x45a189c3ff0256 0x10c441f8915147a)) (q (w 0x116419e82f90622 0x136c26e8213103a 0x25c003800307fe 0x279c189812b060a) (w 0xc4609583ff0626 0x5143d586eb0afd 0x45c3ac86450282 0x5540c78177007a))) (q (q (w 0xcf446543138232 0xc4441084c308ba 0xbec189441787fe 0x106c02588b30f12) (w 0x105c0b881170866 0x12f426e8305012e 0xc4e1ff812b0622 0x11a417c874f107d)) (q (w 0x10cc20d81410626 0x12c0b888b3022e 0x12f441084dd082e 0x4ac18280970622) (w 0x10b417c409787fe 0xbcc448412b88d2 0xc46270812b088a 0x81425e882109ba)))) (q (q (q (w 0x5c44598135022e 0x51c001804b02ee 0x25c35483ff083e 0x28c098800882e3) (w 0x266c25d84bd02f6 0x4c40bd431389ba 0x12f405182070012 0x138c18844178976)) (q (w 0x115408b8313082e 0xffc20f8147031e 0xc460b880970d52 0xdc44b9852f09f9) (w 0x8b427088550cae 0x195426284e3044e 0x107c08a8313082e 0xc4e0b8809707fe))) (q (q (w 0x1428182450269 0xe2c25b837d09e2 0x51c189811702d6 0x25c20f89730d52) (w 0x221c5c17107fe 0x105e05183af875e 0x5c420b838b0979 0xc4c08b851102de)) (q (w 0x1aa41ff841f028e 0x83c09a438b812e 0xebe20f83af000a 0x170c1df83c70a55) (w 0xc8c32885350d96 0xdc40c583111166 0xe2c32b84d90caa 0x5ac1d784c3097a))))) (q (q (q (q (w 0xc4c08b816f02e2 0x1aa41ff841f028e 0x1cb42504417812e 0xe2c32b841708ab) (w 0x5ac0b783af0986 0xc4418981170312 0xffc20f814702e2 0x13520b8c0970d52)) (q (w 0x6e42a283b50bf6 0x123c0de84ff09f6 0x15f406f87510bfe 0x107c08c8259046a) (w 0x187a06fc6470a6a 0x12340da835f0112 0xfc2a785e3091e 0x191409880090f12))) (q (q (w 0x12f40f9820501be 0xc6418f821b09c2 0x194422281170a6a 0xc14233846f0caa) (w 0x51c21084a70a22 0x117404b86a9083e 0xffc0b8845908be 0x4bc51e821281bf)) (q (w 0x70c36241b9822a 0x1e24044861f13b6 0x4643548421075e 0x116422f8097083e) (w 0x6f632283ff02e2 0x59412782570ab9 0x68c0d382350066 0x123c2f687030b02)))) (q (q (q (w 0x2734044861f0386 0x9ec1068647026a 0x7cc0dc8645037a 0xc6418f84f1097a) (w 0x111c32a844505ea 0x107c0a381190842 0x14c422f80970d52 0x60408a86570ca2)) (q (w 0xcf4240819b032a 0xffc0b8845901be 0xbe426d89e68067 0xcf404b86a90862) (w 0x209209ac3ff02e2 0x83432483af0092 0x12ec0dc838d026a 0xbe426d87e91042))) (q (q (w 0x14c408a80330862 0x107c35486510902 0xc8c19e8459012e 0x195c1ff817108ba) (w 0x12407b403381be 0x27b40988009007e 0x89432486ef0c66 0x14bc10282070446)) (q (w 0x195408b87e91042 0x10ac21689eb0256 0x51c06f86570066 0xcf404b86a9083e) (w 0x116422f845d0646 0x2082019c3ff02e2 0x27ac09581170412 0x25c354841f028e)))))) (q (q (q (q (q (w 0xcc1ff817108b2 0xbd426d897081bf 0x4ae21882f881ef 0x45c23780f710aa) (w 0x51c05182090976 0x116404b86a9083e 0xcc1ff8171067a 0x1384240403381be)) (q (w 0xbe4218880d022a 0x37c01984bd1042 0x51c0b88459067a 0xffc04b86a9083e) (w 0x25e13689248067 0x185a06fc26d0485 0x178207bc3f70d66 0xecc32a4135819e))) (q (q (w 0x5c6136850e82cb 0x7540dcc26b05d9 0x110424d81ae837b 0xbdc1b7421b8632) (w 0x89c121424f85ea 0x73c16282e684af 0xc4602181ac860b 0x91c121809b0431)) (q (w 0x5de0bb86d68627 0x17a188c3110361 0x3e4295803b0692 0xdb44ed438b81e6) (w 0xed60198652875f 0x1d8428583911255 0x250c25944178a1e 0x6c2216c3771292)))) (q (q (q (w 0x1d8225bc14d028e 0x49408b44e38872 0x218a27fc40109fb 0x145614a829702e6) (w 0x16322aec53311e1 0x14c43d7457f8a5e 0x163e29a8a4e8b1b 0x1eca2f0c5310c21)) (q (w 0x44427146118a72 0x1ace29a86ba89c7 0x14f235bc52f0fdd 0x14cc152453d8a62) (w 0x1aee29b8804854b 0x1ce039800300e9 0x1d605c80050175 0x274205cc2111319))) (q (q (w 0xbcc46a40bb8a66 0x1b4e29988a28d8b 0x183a353c5390d4d 0x63c23e46d7853e) (w 0x208427884bc8dbb 0x1bae09688d889e3 0xb9a377c3f70819 0xb0417347258eb6)) (q (w 0x63c0bf474f84ce 0xb9a3adc1ad0622 0x99c08b47ab84ce 0x11fa3d9c26b0f5f) (w 0xbfc207447f85e6 0x201619c832c8fdf 0x203610c80050271 0x1d2240ec2ff0d19))))) (q (q (q (q (w 0x91a412c12f0242 0x11fc221482f802e 0x11fe0978a428887 0x22fc2224845848e) (w 0x42c30f44458836 0x193a42ac35f108f 0x108c350486382d6 0x1fa42e448798d1a)) (q (w 0x115c025817a9123 0x8c428548a388b2 0x142c11382449167 0x232e2858654916b) (w 0x235622c833d0901 0x1a2634484230d39 0x107a478c2670e29 0xc9c3dc49059402))) (q (q (w 0xc9c22847b98646 0x12741a4885e922b 0x115623a845490bf 0x6b2495c09901b5) (w 0xc7c017496582d6 0x25c61a48060863f 0xa524b9c1e3012d 0x186c14a498d8132)) (q (w 0xab408a874d0c37 0x26e623388829337 0x12923d2c1e90f49 0x11d429549d187e2) (w 0x11d4275892093b3 0x27b60c782929243 0x249e493814111ad 0x2492500c203022d)))) (q (q (q (w 0xd7c3164a3d839e 0x1a6c2638696947f 0x29660ea82e6949f 0x12406d4a5b84e6) (w 0x13ea52ec9a3052e 0xab445c4a5f8846 0x22e617482ed055e 0x29860f081e71401)) (q (w 0x914531c0990531 0x235c00e824494cb 0x28041224a67841a 0x2522534c01d024e) (w 0xf6c06d4a6b8766 0x27e44a384ec94db 0x12642574947943e 0x12be00c882e8933))) (q (q (w 0x20be18c83170a1d 0x29be106820309dd 0x29c614c80410f31 0xa4a539c12d0365) (w 0x6441884a7194e2 0x29961058a6494eb 0x1b0253bc0990489 0x6544fc4a798f12)) (q (w 0x65422c4a7b928e 0x70c30f4a7d91aa 0x110e221876094ff 0x2802540c12f0485) (w 0x2a0e12282470252 0x2a1629786090afd 0x181c1e0887d0a31 0x2a1e365854f0b86))))))))) (q (q (q (q (q (q (q (q (w 0x10e4544c96d02e1 0x2a360ea899c9517 0x194c547c0330c9d 0x142c4b5850e9523) (w 0x2a5613984331527 0x8da546c1751519 0x9a44854a9783f6 0x2a6e15b82949533)) (q (w 0x69a54ec1671345 0x17743664a9f8ada 0x125c28545dd82ba 0x20a448782e70a4e) (w 0x24d4414c2e703c6 0x24d626c850a921f 0x142c287851f13a1 0x243c0f484391456))) (q (q (w 0x243e4b088299052 0x20a24b0c2b30525 0x10ac2b349d1901e 0x140c39684a49543) (w 0x78c41482c50a4e 0x1752396c90f13a2 0x57433245d5823a 0xec02f465f8cbe)) (q (w 0x6ba414c0f901e6 0x243e001801902fe 0xba24e8c0cf0c65 0x27042964aa38582) (w 0x19a408e868a9383 0x2a9e2988616954b 0x1e360e0878d0b1d 0xb6a509c16f1425)))) (q (q (q (w 0xd242404aa98382 0x29144c680088903 0x90c122801d0462 0x105a522c227045a) (w 0x26ea20bca550856 0xe44e949bb86ee 0xc9c34240398086 0x10e1aa835305fe)) (q (w 0x18863d686210cf9 0x7ba3d6c14903dd 0x52e04580870296 0x42c4e9c1db05d5) (w 0x2ab610684be9557 0x16f2557c1e105d5 0xd7c44245bd822a 0x25441e14ab18a62))) (q (q (w 0x17ee0e385fa92a3 0x45a39ac73506f9 0x134a559c1d103ae 0xc4a10fc21f0bf6) (w 0x48408b44d3894e 0x29c60b98a708bf7 0x145a55ac0d70011 0x123a55bc48f09ea)) (q (w 0x45a55cc4fb0a26 0x241255dc2bb056e 0x4b40d84abd939a 0x2b06215850a957f) (w 0xffc3f0c1250fc1 0x2b161b684a09587 0x2b1e261882106f9 0xf0a564c1190475))))) (q (q (q (q (w 0x1f52224c51b0892 0x29244ce4acb90da 0x2b3e1158828959b 0x2b4626e82710a19) (w 0x1c8a19ac1db0669 0x2852569c2230442 0x644cc4a15885e 0x2b5621b87789333)) (q (w 0x161256bc4d90a51 0x8b42944ad983f6 0x2b760e086d295b7 0x8e256fc9950949) (w 0x9c41744ae184b2 0x8d2572c11715c7 0x28c1094ae784b2 0x2ba623384a08427))) (q (q (w 0x2bae0c4819508b5 0x1284251847711b9 0x23741b2836a91bb 0xdae02c808a86cb) (w 0x26cc1218311146d 0x89c4274a37825e 0x8a42934aed9486 0xc4451c4aef845a)) (q (w 0x2bc61fb84b29473 0x1c6449a831d1251 0x110418e850c9253 0x183a479c8f309ce) (w 0x108c35f4af38382 0x88c114824295eb 0x10ee21d82f895ef 0xc4a3cfc3270f3d)))) (q (q (q (w 0x26dc3664af98242 0x77441846cd82ba 0x17924dbc26d0856 0xddc2584afb86ee) (w 0x2bfe0968a3895fb 0xa5a463c173118d 0x1912580c199031e 0x18c08c81a10362)) (q (w 0x10e42514b03836a 0x11c6238845a960b 0x29523c0c2ff0f01 0x11c2583c1990322) (w 0x6243ec4b0982de 0x51c12347d9924a 0x2c36219841c9617 0x1ec24bac25112e9))) (q (q (w 0x5bc4f547b184a2 0x2c3e05b824693d7 0x2c460eb81210361 0x2c4e09088350361) (w 0x2c5626c87eb022d 0x2c5e38e82bb022d 0x1e4e1e387930961 0xa4a4f6c2bb13d9)) (q (w 0xaec468461b8c36 0x276615d89d891a3 0x6fc31782530c45 0x1a6a58cc2db05b2) (w 0x277a58dc63f054e 0x16124d4c11d1352 0x4a41894b1d83e6 0x191c129888a963f)))))) (q (q (q (q (q (w 0x10ac2874b218caa 0x2c9609488d69647 0x186a1b5c1e506d5 0x299c0044b27840e) (w 0x2cae02c80869653 0x2cb6001800501b5 0x1b2616c86c91635 0x1b420b6c2b902d9)) (q (w 0x45a58dc2951192 0x140704b2f844e 0x16c0784b318006 0xb2c1ee84789667) (w 0x2bce29c8af287bb 0x116a59aca6f0a19 0x50c20d4b37865a 0x156406a4b3982a2))) (q (q (w 0x114c44840018002 0x27e206ac5270a52 0x13742864559938a 0x2cee08e87ee938b) (w 0x2cf615c82b5022d 0x12ca59fc2ff0cdd 0x2d0e0fd8b4186ee 0x3c2009c1450025)) (q (w 0x1b6a0a2c2cf032e 0x1b6e25d84bd0146 0x84e25d82130979 0x149a5a2c0d30a81) (w 0x55422f8293096a 0xfd420284510896 0x3460688b44968f 0x142a206ca9f0819)))) (q (q (q (w 0x4645054a9f89ba 0xdd61ba87729417 0x1d7e259875f0511 0x1bba3b9c199093d) (w 0xb144904b45823a 0x29fe53f86509243 0x12f25a4c703034e 0x7c25a5c2230462)) (q (w 0x1dea5a6c113022a 0x12d414c477b82ba 0x138450f48d591aa 0xabc5574b4f822a) (w 0xa5438e80da96a3 0x7840f387ae96a7 0xc4a5aac2eb05d2 0x2d5e0948433126a))) (q (q (w 0x25525acc1e1022d 0x7a45824b5b84d2 0x79c0828a2a960b 0x2d7e547864c96bb) (w 0x5040a688d71511 0x1ba25b0c26b0226 0x2bdc18946e984d6 0x3d41ca80ac96c7)) (q (w 0x45449040ef81de 0x248600b87e6872b 0x1a5a082c1051281 0x1a524a0c69b0d6e) (w 0x2c7a5b2c67702ba 0x80c4cd4b1f8226 0x25064a086989337 0x2a2e13581131515))))) (q (q (q (q (w 0x287a5b3c17908b9 0xe1c25d496992d2 0x135a50fc4d90e32 0x50417344d7858a) (w 0x135a5b4c2431062 0x135e162846f09d6 0x91412381411401 0x10bc3b044eb94a2)) (q (w 0x45a5b5c11103d2 0x27441424b6d840a 0x2dc60ca81f096df 0x15425b9c42b02e1) (w 0x278a5bacb4d0462 0xc4a2f4c1c30bd2 0x88c4184b77909e 0x20c4406831296f3))) (q (q (w 0x1a3c5278774901b 0x118440d47758d2e 0x1df6088877c949f 0x1dce0f1877305d5) (w 0x214045831b005d 0x1904254869c805f 0x1cda18dc6750d42 0x54c18f46418586)) (q (w 0x1a760cd8970863f 0x1882240c19b0901 0x3640b64621833e 0xe56396839482db) (w 0x22d226bc11509ad 0x26c4c6473784d2 0x22d60898a948137 0x29324b8c439136d)))) (q (q (q (w 0x1cb4545498d8a6a 0x1cf61e9873c936f 0x2d5a526c2f515a9 0x14e43c64a8b84de) (w 0x2a261368a888f1b 0x1cf254ac447168d 0xc5c47d473d89be 0x23ee0898a8a862f)) (q (w 0xd92442c5311109 0x1dd4343436583ca 0x2d343d547758d32 0x6240be4a8b8582) (w 0x6e60f381b895ab 0x1932551c2671545 0x262c5b94b4785fe 0x28761338a1c96af))) (q (q (w 0xa4606381f30521 0x21e635c86b710f1 0x11945a681410625 0x41444d4b4d85da) (w 0xbac0f187ae96f7 0x2d8408b47af85d2 0x2a225b0c191055a 0x142a544c113029a)) (q (w 0x9b4111823112e2 0x2dfe1af89de96fb 0xbaa2f0c0cf0bc1 0x2a8c15986c70ede) (w 0x263430086ac9703 0x1ab6090871e8c03 0x11124c6c20b0011 0x21e43444b83825e))))))) (q (q (q (q (q (q (w 0x28dc32246898d72 0x110e221874890f3 0x45c39d826705d1 0x250239dc1cf03aa) (w 0x1f3408b46898d12 0x1ba432281dd0e93 0x7540e7889a9283 0x45a44dc2ed05d2)) (q (w 0x6e45bd487190e2 0x23c44384a3796aa 0x21c644d826704d6 0x27c2384c2c30e11) (w 0x1cec09782eb0622 0x226e211864c8e77 0x1f427d80c509f1 0x17b42f385550d4a))) (q (q (w 0x18a2062c35f13c6 0x17ea2aac6870386 0x28f412282470406 0x31621180c48bcf) (w 0x13ea478c10b0c61 0x44c57c44fb9136 0x27c61358b1e9137 0x193c31983cf0bc1)) (q (w 0x195c2f0c6510c92 0x195c2f0864495f3 0x263e133898e8bc3 0x1df23c1c1b50f05) (w 0x25a23bec11304d6 0x221c418496989da 0x1934062861e910f 0x276c53f86510caa)))) (q (q (q (w 0x18cc07e861e818b 0x6b258fcb5901fb 0x117c3004a499492 0x45a300c4c50a56) (w 0x45a385c70b037a 0x2a8c38b4b559546 0x29ec1358b808e2f 0x2a8c15982eb05d2)) (q (w 0x2abe1628aae94f7 0x145605b80990a29 0x6ae12181ab0525 0x2d6611e89fb0359) (w 0xba0d5ca010355 0x1a9a5bdc1af031a 0x27740d146a784c6 0x15a62b482da9703))) (q (q (w 0x2bc23aec7550eb9 0x4840d64af186ee 0x28c41c4b8583b2 0x262611389889073) (w 0x27e04f80a10985 0xdd25c3c60b0c9d 0x1804294437586f6 0x1806353865086f7)) (q (w 0x6c40d9814913f5 0x27ee23b81168d4f 0x1fc6179846d0fe1 0x45a5c4c43d1059) (w 0x91a383c7150e0e 0x7bc0444b8b8b7a 0x2e3e52e845c971b 0x2e4607f81030c39))))) (q (q (q (q (w 0x16325c9c1030c55 0x5042714b95854e 0x2e5e550842b0836 0x10ac27482750a1d) (w 0x2b5a5ccc84d107e 0x13024e4c4d91392 0xb5a260c3890726 0x203c17445498a92)) (q (w 0x2e763d886609737 0x2e7e29a852f0d35 0x1a623adc75b0941 0x1c1a5d0c52f0a62) (w 0xebc32281dd0f9a 0x167c305470780c6 0x2e8e2fe864e8b3f 0x254215fc2bf15c5))) (q (q (w 0x254619380cf0546 0x113c305827f0b19 0x153c2ef85c30c0e 0x11842988aa70d96) (w 0x2c74543427f864e 0x2a1e26e884c889f 0x15ba58ec1e91455 0xd04302456f823a)) (q (w 0x2e961a387b48c0b 0x271408b43418682 0x45a4e2c1e305ca 0x33c22742bf857e) (w 0x9fc328444f8546 0x28b65168650974f 0x2ea613987c91455 0x28aa350cb9f0d41)))) (q (q (q (w 0xc9c3ff4bab83aa 0x2eb60e082d68fff 0x2ebe34985350d1d 0x2ec632a85350ca1) (w 0x12fa5d9c8330c99 0xfd43ff4bb58a3a 0x192c07f8632976f 0xdc45db84ba81ff)) (q (w 0x195c2978654976f 0x1a865d086a09773 0x2eee32b85330c95 0x253a5dec5310ca1) (w 0x1b443b8494f918e 0x24640238ab48ee3 0x2ad44a74bbf8d8e 0x494586494f918e))) (q (q (w 0x193c3ff8650956b 0x50c20e4bc18cae 0x2f160b681169787 0x27ca3b8c57b0ee1) (w 0x2f1e16c81b50536 0x2f261a3833b0e41 0x2ab25e5c9db0349 0xb725e6c3890726)) (q (w 0x2cb414a4bc7978e 0x2f46193864e979f 0x1c4a593c1dd164d 0x5d44b089f3040e) (w 0x52449447138566 0x246402386c697a7 0xd361a68492808f 0x912480c2bb1201)))))) (q (q (q (q (q (w 0x2f5608b8a01140e 0x2f540908a09048d 0x29ce00b8a7297af 0x19122b1ca750ac5) (w 0x6bc3224a758d4e 0x259a5ecc06300d6 0x9c449649678872 0x9cc4b68966925b)) (q (w 0x25b639681130872 0x255c54c81490f89 0x10042158ac10946 0x2eea3e2c47708d2) (w 0xe925edc3b91246 0x14cc32b4bdd8b6e 0xd2c01e845a97bf 0x1d401180090656))) (q (q (w 0x814104813700e6 0x7740f18031022e 0x10e41838bdb03da 0x1284432849d0802) (w 0x12ec3ea87b70f8a 0x191a018c3b9097e 0x2d1c1ab403d816a 0x55422d8323026f)) (q (w 0x16d438186e7034a 0xf44ed83a30b72 0x7b40ee89710c8a 0xe82195c1b50752) (w 0x207434685758aea 0x280c2ba86788f8b 0x128419587c50a66 0x10044c584690842)))) (q (q (q (w 0x1edc3ea83f50752 0x177c193844a8657 0x15d605a83a30b6a 0x19aa2dac67b0cc2) (w 0x16d429986950aea 0x117c23b89571532 0x21942158ac107fe 0x12e43ea87b70656)) (q (w 0xee449183a907ea 0x1982018c03106e2 0x19e2195c66b0a66 0x172225cc68d0a66) (w 0x7a432540318062 0x127423b8bdf022e 0x248c3ea87b70ef2 0xc428084dd0772))) (q (q (w 0x14063ea83f28063 0x15d6526843712c5 0xbe423489c50941 0x259c28087d50aea) (w 0x15d60f188dc8a03 0x16d62e484dd022d 0x1004330ca87022d 0x15d63ea85750b6a)) (q (w 0xfac3b9850305d9 0x259c2ba47c583c6 0x248a280c0310a02 0x23a22bac4d90dca) (w 0x654284850f09ba 0x1b9652689d5086e 0x143c24e814913f5 0x248e37282f90ef2))))) (q (q (q (q (w 0x276c195811d0819 0x6d40e98645110e 0x45c25a893111ba 0x12e426e83f50802) (w 0xdf458789b08657 0xc0038297102a 0xcf41a5832f0092 0x6240c881d30326)) (q (w 0xcac2da847711ba 0x108421c842b0a06 0xbe42ba84dd1246 0xc428087d50dca) (w 0xbfc2e983568657 0xf41b883a6865f 0x45c54c8221097e 0xc8c4ed832e867b))) (q (q (w 0xd940e98aeb0c8a 0x102c2eb85b7067a 0x100423484a105fe 0x172425c842107ea) (w 0x213428487eb0a1a 0x1f5437282f90656 0xc601885010aea 0x2b5c23a82291629)) (q (w 0x1754323432b8fbe 0x27cc322864d168e 0x45c23584010db6 0xb8401e84a1146a) (w 0x2eec496886905ca 0x1fac43683f30656 0x143412585090842 0xcae01883b709b6)))) (q (q (q (w 0xcb4383832f0c99 0xfd4200845b0646 0x1bcc17582130316 0xcbe17b83eb022e) (w 0x285c4e883cf0b3d 0x193c5a386490c66 0x21a4197433d8cae 0x10843f5886d125a)) (q (w 0xcac40885090936 0x2eec01883b709b6 0xedc19588110fbe 0xc6329803109b6) (w 0x1f5437a87b70dc9 0x1422195c3d307ae 0x25742dc432f935a 0x2d1c32383a7023a))) (q (q (w 0x424320434b8c9a 0x259c1ef8117081b 0x2eec21b850909ba 0x11a632980310656) (w 0x100423583e30941 0x45c0f1886d0fd2 0xcac5dd896715a2 0x181417c80310ca6)) (q (w 0x11a44b3811703c6 0xc41958bbb15a2 0xc601883e10ca6 0x6c2195c0190275) (w 0x11a609d831100e2 0x24b442687c5022d 0x128c1a187790f6e 0x1cb421588b514aa)))))))) (q (q (q (q (q (q (q (w 0x12e61f584a088ef 0x14060c5818f05d6 0x203c2bac9a10e45 0x640d78501121e) (w 0x1cb427184770276 0x5fc13885748b3f 0xc440d68501022e 0x5fe39684e30b3e)) (q (w 0x14061b084950b95 0x8c42bac3e90a19 0xbb408482d10b3f 0x5fc0ba872d0e46) (w 0x288a2dac031094e 0x6409d877f0f12 0x16d408481ad035e 0x100c396880f05da))) (q (q (w 0xc4253817f08ee 0x6b44cc81ae8277 0x4ec235816b093e 0xc4253847702fe) (w 0x5fe20185008277 0x150a1a5c3770695 0x2dcc2d0864d0606 0xe8c1d383a9061a)) (q (w 0x191c1368245015e 0x13402880a703e6 0x32c07282850f3a 0x155c2a6857701ce) (w 0xa8c4b785c50b7e 0x19241bb89d1079e 0x1cb430f86330cae 0xc4085810901f6)))) (q (q (q (w 0x45c156809a814f 0x91406f8a69016e 0x9b44b989b71402 0x3960be88068197) (w 0x5544d785ad026d 0x39422b82930646 0x129c201864513b6 0x6d4287850d092e)) (q (w 0x129c4b6811705ce 0x1c05389c70062 0x1012072c3e90216 0x10ac550850f1316) (w 0x25b405380cb01ca 0x22072c031094e 0x2f3c05380e50e3a 0x15d2072c0a70212))) (q (q (w 0x271c0728117044e 0xc4253896d014e 0xc4253896d1342 0x29541a540e5814e) (w 0x92c01e8031146a 0x9c417282e111f2 0x32c32280e504e6 0x39601884a7014e)) (q (w 0x32c07281dd0275 0x29e01884a7014e 0x195a072cbbd0cad 0x5d45c740e78a62) (w 0x4ee1168274826f 0x89e12581b510f1 0x70e0da81c310f1 0xb6c554822705b1))))) (q (q (q (q (w 0x9a412b850c844f 0x11de0e789648697 0x2b02280c1491135 0x2da12bc26904ae) (w 0x26922abc003000e 0x65440045b588ea 0x2b6c3e945d390ca 0x175e22f87f28bab)) (q (w 0x14aa302c1750f35 0x2e2437a46e588da 0x297422d470787c2 0x1e6e1058a628eff) (w 0x158c3e2c23d14e1 0x219613782448fd3 0x17aa44dc12f083d 0x231c09b48dd86ee))) (q (q (w 0x15ec58d48c79446 0x20f6099883c921f 0x15dc11d8a0b074d 0x5fc25049238a8e) (w 0x128a0bfca55093e 0x280a496c43913d2 0x21d2498c2fb0832 0x10ec36f495792fa)) (q (w 0x25761bb83c48dbf 0x139c28682290a51 0x139c577850c92c7 0x6440cb808e92cb) (w 0x16fc2bb83a292cf 0x12b44a183a692db 0x20fc20e83f505f6 0x1faa4a1c50f0286)))) (q (q (q (w 0x1952496c92d07ce 0xf9c486498b8906 0x243621c849d093e 0x266608b87b712c5) (w 0x192c29b81991315 0x26963cb81168a6f 0x26941f08965022d 0xd841b3889c92cb)) (q (w 0x24344b285b507c6 0xd9e29b864b0e56 0x14ac1f189d50de9 0x266428e832e8a6f) (w 0x11cc23a87270f6e 0x192c39583670a6e 0x195c32585390ca2 0xcb2197c64b0a66))) (q (q (w 0x26d44c243678676 0x1fac2cc447583a6 0xf0228ec50d0452 0x14de14a8729018e) (w 0x25722ccca0711f1 0x1e5432245b58646 0x61c0c182868e4f 0x61e4ba8b9c8307)) (q (w 0x85e003804b042d 0xf02395ca21022d 0xddc1d3489d86ee 0x25961bb88fc921b) (w 0x172a4ccc1030eb9 0x27d24d2c4570672 0x21cc32549ad83a6 0x9bc0908a38935f)))))) (q (q (q (q (q (w 0x21241878418936b 0x27160858a30936f 0x254a4eac10b05d9 0x230e1ff88c307a6) (w 0x13dc47e897f1295 0x1d44249842109ea 0xddc36586170b6e 0x2344024836689ef)) (q (w 0xdea4a9caeb11ea 0x2b1a1bdc3f30752 0x276c0d3497f81ae 0xf3c22749e98232) (w 0x1e645a584fc889f 0x21dc463804514f2 0x13f60ba83ff12f2 0x209e2228abd104d))) (q (q (w 0x6c2463c15510ed 0x79c4ea49798e2a 0x27ee42c850e93ab 0x145a503c5b7074d) (w 0xaec23c4a0b8c12 0x28c619786ca88f3 0x14341f089590f6d 0x83453b8b2892b3)) (q (w 0x196c08c8b80949b 0x24ac48a87e70d1e 0xf6c0aa816714f6 0x14ac50c829307ca) (w 0x27fc15d8b1713da 0x177c2e28703041a 0x196e1fa86570b82 0x2e1a347c755044d)))) (q (q (q (w 0xaec4f6852b078e 0x27fc063865b0cae 0x27c563465b841a 0x8344ff865b1257) (w 0x298e31089c08cb7 0x9b4045832f0c8a 0x5540c4818d00ee 0x2a744fc83e307ca)) (q (w 0xaec4f6852b1346 0x4641228007000a 0x195c4ff80990492 0x1a84136871a8133) (w 0xf143948613065e 0x1a5434f832706ee 0x14aa34ac9ff018e 0xaec58b89ed14da))) (q (q (w 0x27fc32d80990d2a 0xf6c08486f88133 0x1a7e49b8a7a8d2b 0x11145d880c50c89) (w 0xb9c04b823d16b2 0x1ea429584c5032a 0x1a7c07d83e50216 0xaec04c865b080a)) (q (w 0x17bc3c98ba28133 0xcbc329861306ee 0x1a7e4df86128cb7 0x26615d80990cb5) (w 0x196e08881150a22 0x1e4e1188223097d 0x23e24d1c26b14b1 0x23d40ba88070e26))))) (q (q (q (q (w 0xb9a389c7a90566 0x6ae51e89a30356 0x1d2c090831100e1 0x6ae15681aa8623) (w 0x183a3a5c109131d 0x244c287498f865e 0x28a417649a3848e 0x26fe0ba81dd13e6)) (q (w 0x185a514c151022d 0xf6459947cb8f96 0x29b621784a294b3 0x27ca459c2291165) (w 0x27ce0b382af039e 0xc22538c271153d 0x4ec2874a778036 0x14c4505413b8a12))) (q (q (w 0x2841be4a0b88c2 0x2d2c495829494f3 0xcac0d6492b840e 0x28642cc432b835e) (w 0x2f1a53dc189032a 0x229c11d4a8782ea 0x2a7612c86ae914f 0x2c8a3fec7fd022d)) (q (w 0x1f4a4b5cac112d6 0x42420682e9159e 0x26845724a9f8562 0x12fa550c6f3163a) (w 0x2e605c8207141e 0xdf23e5c3270f95 0x283e14a84c3013e 0x29da53cc38914f1)))) (q (q (q (w 0x13fc39981b10fee 0xc9c1e24acf822e 0x2b6e327865306ee 0xe8a304c6090a35) (w 0x16a42ce47318e62 0x16442ff86ba8b3b 0xd741ad85a08d77 0xba40a4876e86b7)) (q (w 0xa7c4c74ae585d6 0x1b2a080c2d30202 0x2bbe17f898f97ba 0x206a587c2a10c11) (w 0x1f6c197481b898e 0xaa4155853e8fb7 0xaae1d986ae8553 0x2c5e197826d0d41))) (q (q (w 0x102a38dc71b022d 0x2bbc30183a90f86 0x1f0e17f83f70c2a 0x26ba58dc32f0c25) (w 0x46438049af865e 0x1c0c53f81a49653 0x24dc5b082ec9667 0x14c43654b4b84da)) (q (w 0x6ae13381aa96b3 0x2d41d2854b152d 0xce445e454b8766 0x2d8606d8296917b) (w 0x2e26294880711f1 0x288a048c0910a85 0x75c036899d0806 0x20125cec60502ea))))))) (q (q (q (q (q (q (w 0x183c3254bbb808a 0xbd418e8b34978f 0x80c1068a930882 0x2e1451d81ac966b) (w 0xd7c2eb4a3b8406 0x19441dc86f50a56 0x76430f850f1526 0xcbc1458b11029a)) (q (w 0x25e453981b50ede 0x904101820d15fe 0x76611f898d095e 0x29ce4ed8b330a59) (w 0x194c58d85ef0931 0x100c50980988933 0x10dc2188511022e 0x14342878a6f087a))) (q (q (w 0x7cc17982f50f6e 0x26611f8203041a 0x196e47a89d90cb5 0x194c32687c30c9d) (w 0x5344fd47c3865e 0x1f0a4fdc2b314a2 0x100a509c4051082 0x14ac1458459161a)) (q (w 0x256427282f908da 0x196c08b89fb1426 0x2bc10181f30dea 0x83411f801f0482) (w 0x2bfe3108bca9427 0x182586c7591349 0x15d40838a6f05ee 0x2bfc586808d0112)))) (q (q (q (w 0x21dc29681550e06 0x53421984390806 0x80c1068a930222 0x194a588c645065e) (w 0x15d4262896592ca 0x5bc43b83f5065e 0x12bc0088b11022e 0x8fc10180991426)) (q (w 0x2e160ec898d041a 0x2f2e32889e30c3d 0x188419786170ea2 0x66c22d4bcf8842) (w 0x234042880517b7 0x100c4b58bcf170a 0x2c4408b816f10ee 0x2a4c32284af0022))) (q (q (w 0x80c0ec80991426 0x2e16106898d047e 0xcb452e81071179 0x2f3c5c28aeb0322) (w 0x5bc43b840312d6 0x12bc3228b11022e 0x2645098a930022 0x8fc106898d03b2)) (q (w 0x100c46748bd8406 0xbdc08b832d0866 0x15d406d8a6f0fb2 0x22f40658b4b0212) (w 0x2645098a930416 0x80c11f820d131a 0x18a42aa8ab08fb3 0x1556342868d0d0e))))) (q (q (q (q (w 0x187c32880e70bd1 0x32c5a5810b0c8a 0x1f64202841f0f86 0x8345098a930842) (w 0x7c12080af0406 0x2640ec823f131a 0x143426284988133 0xf3c516853c8197)) (q (w 0x76632886570c66 0x194432b8a2d091d 0x14f617f890c847f 0x17a6044818d02f9) (w 0x11e23ecc9490cfd 0x704328447987ae 0x233e35f8650917b 0x18a2509c1731475))) (q (q (w 0x1d0c1d14a3b95de 0x1974307474395de 0x26400180b694bb 0x5e43bf40998416) (w 0x29ce1978a728eff 0x1a6e34d81c10d05 0x2ac63258af30ca1 0x272a588c2bd01fd)) (q (w 0xba4e5c1790f0e 0x4e202ac00300aa 0x18724b5c24712d6 0x15416c8657054e) (w 0x153c3ae81b50b22 0x10e4549475d90e6 0x2c045624b8584de 0x80c5c2811703d6)))) (q (q (q (w 0x2f3e0208073041a 0x794086875d0c95 0x2f7607f832f03cb 0x127c20e846b0931) (w 0xdfc1cc84c50a06 0x1f543db83e30612 0xc5c5ee800306c2 0x2ac08b8bcf03e6)) (q (w 0x8f41368645178a 0x2e144b5820b0496 0x80c10680990006 0x1d7446e867e893f) (w 0x22408683f3078e 0x141c580819b018e 0xc25184a1063e 0x9b407f832f0496))) (q (q (w 0x2f1407f849f03ca 0xcbc3228bcf022e 0x2644b5824b04da 0x8341018b850006) (w 0xd843db80ca821b 0x74c36c8b010942 0x4bc11e89c71126 0x4340b98a1317ae)) (q (w 0x264105820d03e6 0x1fa4097884e8197 0x8340b98bd70ac6 0x91a086c0990406) (w 0x5ce04c82031216 0x8f40f2ca8315d9 0x5ce04c820d02e6 0xcbc32881c1047d)))))) (q (q (q (q (q (w 0x153c2f1864b0c8a 0x834549832f0842 0x2ef4296423f8406 0x19144ed8b490cae) (w 0x272c11f892514c2 0x8f409c8a93082a 0xc101820d0232 0x32c08681730222)) (q (w 0x1644364864a8273 0x2c5c125823f8a9e 0x9b4322816d01fe 0x4340b98139048e) (w 0x91a065c0990196 0x45c1378b8503ca 0x43604c8203041a 0x28e209cc1ab0bf5))) (q (q (w 0x5b60ea812104d6 0xc4a0b9c4c50d5d 0x228a0d5c14117a6 0x118433d41e58806) (w 0x124c246869b0382 0x8fc322431f865e 0x174a230c32f01fe 0xd7c1aa449f9596)) (q (w 0x17ee083808c8ac7 0x19fe0a1876d022d 0x1a6e13484dd1581 0x241400189cd1421) (w 0x76c17646c9825e 0x2d41d2475d8216 0x24dc1598b4a8fd3 0x45c0908a48909f)))) (q (q (q (w 0x6e445682ec9127 0x2d8c0c88b6c9147 0x9b40dc893705da 0xb1c49b490b81be) (w 0x2abc5aa49258212 0x11924b5c10b0372 0x24da4e3c2ed0282 0x228e1368aa31146)) (q (w 0x15424e5c96b0d41 0x37a4e6c2c503c2 0x8145688a711482 0x99c57b82e89427) (w 0xbb45be885c9473 0x217613686e9126e 0x290655183e51149 0x2da44938a891669))) (q (q (w 0x90a493c26d0aa2 0x28f42f380990272 0x264123413984da 0x28f613680df0bcf) (w 0x86010801f0fcd 0x26a490c0191241 0xe92524c79b0316 0x221432b4a618766)) (q (w 0x62c33f4885951e 0x91412489190fae 0x2bc43274a71841a 0x283608a8a0c9527) (w 0x11f221dc43b0ef1 0x90a36ec6dd141a 0x49c13785e78bce 0x2c5e5c8864a95db))))) (q (q (q (q (w 0x12ea473c2f711cd 0x29c1974b3589b2 0x272e4e5832e814f 0x23ba39ec2f70e79) (w 0x14e455448ef8a66 0x29660838a589553 0x254258fcb1f01fd 0x14bc3df4951879e)) (q (w 0x15608880548f7f 0xd02485c84f1215 0x12410b434185e6 0x152e12c854a842f) (w 0x11ea53dc19114f5 0x14c452746dd8dba 0x2bd629a8af4949f 0x283a113c539044d))) (q (q (w 0x4445bd44c18982 0x1dfe464877e8a73 0x250a464c5351571 0x2e7c34449438866) (w 0x3165d880c48d13 0x1daa507c9a1065d 0x14bc40d476b8a6a 0x2ae62998b0e9037)) (q (w 0x14e2479c26911e5 0x754188453983a2 0x1a2627986888623 0x2c3e1d683b10b41) (w 0x12fa5a4c4330801 0xacc14a87a914f2 0x14a41a38a1894f3 0x10cc2188abb05f2)))) (q (q (q (w 0x1e443234abb89b2 0x2d2e5e189348f23 0x1a825b1cb790de1 0x14d431547af8f5e) (w 0x16bc57445358c5e 0x1922520ca410c57 0x90c3a681f30b4a 0x69c0d2811902aa)) (q (w 0x1ac29687030a9a 0xb940ee85af0c8a 0xa6c30442e5836a 0x194a2d2c3cf0f56) (w 0x1df40a388d71036 0x11ac2d2811704d6 0xb9425084a308be 0x29045dc8657079e))) (q (q (w 0xfac0848633108e 0x99415445a58caa 0x33435c851b0a76 0x2c1bc842108be) (w 0x2e8c25184a10c16 0x1ca438786e70b6e 0x185c36583cf05ca 0x211c5dc86570c26)) (q (w 0xecc1f581090c66 0x169432783270caa 0x19240678794819b 0x5b4528829b0c8a) (w 0x45c22f826b0f4a 0xc9c3a784550942 0x1ac2ee864884cb 0x14ac322899b08be)))))))))) (q (q (q (q (q (q (w 0x6d417181dd0b5e 0x193c19380cd04ca 0x18cc42383eb0b4a 0x5ca066c3e50212) (w 0xb1417385290496 0x191453f87f282e7 0x117c0b9811702da 0x20da0b9c74f0ca2)) (q (w 0x161432681f30252 0x131406781170d66 0x1494324829b058a 0x1d3c0b988830a56) (w 0x215408486330216 0x2ec41d983e50ca2 0x14aa0b9c655019a 0x5cc0da82e30bae))) (q (q (w 0x2ec41f2865110aa 0x13dc3294173819a 0x133c32686af110a 0x278c2148423084e) (w 0x185c3a886550922 0x1ffc43142658cae 0x99c1fa8117035a 0x19440e18b83025e)) (q (w 0x5b40da86130f42 0x2c0c351416d9762 0x5b43268b4716fe 0x1ac41328a7f0c8a) (w 0x5cc32b86170dce 0x2ec432888550766 0x42c32a8847019a 0x18c4297862e819b)))) (q (q (q (w 0x5ce160895a82db 0x22c3e68197022d 0x7b61b681ed115e 0x99606689cb0372) (w 0x25040358b5502d9 0x334374806304ca 0x62c4c2864485cb 0x1ce40b687af00d6)) (q (w 0x99406686e905ca 0x1c2c322416d80c6 0x14d4350806b1546 0x18c066826502da) (w 0x19345a386a282db 0x1ac4132c6550ca2 0x28e408c812f0c2e 0x276c32281bd022e))) (q (q (w 0xbaa172c0cd02da 0xb92214c1cf0f32 0x276c32284291282 0x1d22172c063019a) (w 0x6e403181db0852 0x194a267c0cd05ca 0xa6c1e78033150a 0x18cc57c8b630cae)) (q (w 0x1d2c55182e91172 0x33417281b904ce 0x99e26786450caa 0xf3c3ab83230269) (w 0x18cc57c86490cae 0x4145a88aaf05d6 0x6e4133811703c2 0x133c32280cd05ca))))) (q (q (q (q (w 0xb940dc81ed02da 0x2b7a09ac0cd00c6 0x12820b6c1970332 0x7b60f182eb0332) (w 0x99e33a852f0ced 0x1d5c34983b30d71 0x16a41a98323064e 0xd643b984211772)) (q (w 0x1bc4175824b03da 0x190439c86f303c6 0x7b60668135022a 0xbb451c81b51651) (w 0x250409a876905a2 0xba2172c0cd03da 0x7b417284cf8f66 0x33426742e5819a))) (q (q (w 0x1ba417289a103da 0x1ba45aa8bb9019a 0x45a172c0cd03da 0x33437482e50e96) (w 0x116c34941ed83da 0xf142f28323064e 0x17bc329865706ee 0x31c0f986130e52)) (q (w 0x27e435082970526 0x2b9417586c7032a 0x33450e81ed055e 0x194c57d865485cb) (w 0x7cc30985ef0cae 0xacc46b86a10486 0x6e40de82e9138e 0x2874172811704d6)))) (q (q (q (w 0x2d32172c1ed019a 0x133e17281ed019a 0x1a9432a815f0f79 0x7b45d085110c2a) (w 0x194c0cf84cf0496 0x2bd4442864c89ef 0x19543288a7f06be 0x14440f684f70c3e)) (q (w 0x14d6066887089ef 0x2e84324844f0c65 0x18745bf863a8b4b 0x7b42d245d78c7e) (w 0x13dc322853505ca 0x19445a385628b4b 0x1894254862c8bbb 0x1c3c37385d70bba))) (q (q (w 0x184c30b86ed0e52 0x28e423b81168baf 0x16942eb873b025e 0x13dc32281bd0a6a) (w 0x2e841728135019a 0xecc344447783da 0x1c3c39486ed0636 0xc6e2888ba10c26)) (q (w 0x2eec19682f31011 0xc6c27884010eae 0x6b4036812f047a 0x65c125818b0852) (w 0x1d7429a87cd05a2 0x14440f681db13a6 0x33423b81b905ca 0x3c022807680db)))))) (w 0xd4c1ac89670116 0xbac0cb87570646 0x4583c2 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(5,1540414696908734471),(6,130868802688602808906743815),(9,126455515504777),(16,1094484123408851079),(23,53198934889708114599313542),(24,136905371951218),(25,16309379303),(28,71333560143779537324466315),(30,1490967),(33,1504330933837889550),(34,827014977755763317002172768270),(35,1094478076094898315),(39,15717511525130361974661126),(42,6494033124651959435403),(54,1116998822742319229),(55,96217066512527),(57,11678122127),(58,1491095),(72,224859992965126),(73,126033542186047456325828627),(75,9187347846252058771629),(76,1121499123834839191),(77,103366643605651),(79,133605830647955),(83,136905372213377),(92,9003105604188365086901),(93,96718677547955175890878481),(98,74962256289169476333985824),(101,9298280512273448853643),(102,136352395354273),(104,222655064268806),(106,9335151513212546416811),(110,12483526811),(111,1121502422369714342),(114,16913399937),(115,16912490609),(119,56826155070416369027793036),(123,4722884455657577693222),(126,10470162465),(127,12886179873),(128,292766414593564689),(130,106114483200145),(134,9298280512273448853676),(135,222104838832168),(145,792729753027223687),(149,1121524415823773900),(154,136352395354127),(155,8670987631525918793884),(156,1121502422638190767),(157,9187523502581048852648),(162,41875144472763757057525538908229812372),(165,4868293345967603203088656224075916),(171,32340684347767820887670790),(175,138555109056627),(177,32038452888361113923944458),(178,2031705),(182,72845455328593169156931729),(184,1121523865061171383),(185,1139544311153041589),(187,1062978716488294539),(191,9187568552324171129008),(193,1414190210337841178),(195,136352328237113),(213,42041886280970012701146392644845707433),(219,1819489987075645487),(220,869295344739156113),(221,133605831155925),(222,869295345141883040),(225,8523224524998146662417),(227,1842034374364004401),(229,7464543302034975121872213387386988),(236,76171182126805101088407632),(242,73148720008360224731021484),(245,132503232192657),(246,136355616661687),(256,34456378341592113233592338),(265,9003105606937009897652),(267,8929138465216331677835),(269,70428415436174596618125454),(270,921139219441970303187357958226),(271,297140974715081595626671513649),(275,96722588789153246367678496),(287,623994322433260892518481256480),(295,131955691233424),(299,9187564043223428407462),(306,1612425022148493350),(307,1135043458022514746),(316,1116998273120764071),(319,563012083009683515),(320,7505387856700126030729720984199195),(328,846779545691775003),(334,11806492703664504217632),(338,114859759342597481028821024),(340,1747465378990456861),(341,70376865300536),(351,9187347838004714799261),(356,1139544860908757149),(370,136352395387063),(376,220457719136328),(386,1139516820946280621),(392,7121267467402305732742),(393,8929061902373466046630),(394,576527280542203959),(395,1135044011537080521),(399,7464550728467797665528642026471471),(405,8486322025807343861928),(407,1572993),(409,183624683593798),(410,869298093920854161),(414,9298212981918739431504),(416,1117025214175879373),(421,1121515066753458342),(422,111225898279992691249438768),(429,224307956056145),(434,1121528812594897041),(435,14832722058),(437,72845455256526777952116878),(442,4243124977508542398470),(445,5131994386212237500954510483054640),(451,14564352151),(453,626464157735231702525732356240),(458,1139543762806513837),(469,222659225526348),(471,132505177284623),(474,15772475506),(490,14832697501),(494,139101979648157),(495,138553297805468),(518,132504104575133),(523,76171514199764861501964460),(532,869290946961080462),(534,517967839123357718),(541,1085484072120484009),(545,623996742093032377854448730280),(546,9150666051479267508390),(548,7708172342585058639872488351555610),(551,1094445086584299549),(554,139104395591853),(560,9298239982624977420344),(561,37783101318056363772248104),(562,72542670448848202592682128),(564,69519950035413760782499974),(568,1058458625931321514),(570,1085495065290580110),(571,1116998822742065277),(572,139101979762861),(575,75264635363083714307678375),(576,138554573168781),(577,139104932995244),(588,8929278100444950724658),(591,1121529914053157037),(596,940939013525417482116043071517),(599,101167351849095),(603,128104850071694),(604,132506990280865),(608,8966135554847280685234),(615,74962329909534579689373840),(617,6863017558368784269427),(619,9335169527061300125869),(625,9298280541963685331113),(629,76471679376112044857458838),(637,113647513122576329358581816),(638,1094503917570973871),(639,8634098642579275219111),(640,8929061901823307538601),(650,846779546028138630),(654,1121530462130905259),(662,3539072),(667,15385431337019995029586),(668,6457139636504540332166),(669,213856219643910),(670,188024206712854),(671,213308745809960),(672,222652312666118),(673,224851335921670),(674,224853617901608),(675,3449143),(676,13614273622888107409456),(677,544998781528530999),(678,3547451),(679,3383424),(680,1121502422705299632),(681,3514641),(682,76171182126845784897667119),(683,1237131),(684,9335169527061367193779),(685,3187043),(686,11806479192865622065184),(687,222656742391880),(688,11806479192865622130736),(689,1504264402646474766),(690,1090000867430719627),(691,8560329705972183711912),(692,316932297315451575566866890784),(694,2941231),(695,4722830383870988599310),(697,316946806048744545341571121166),(698,136905573728417),(699,3449175),(700,34760011780573319361937430),(701,102814874558598),(703,14020088512500852293692),(704,3547447),(705,3383611),(706,576493741612089370),(709,2842939),(710,14020088508102268911676),(711,111225640025577860217970735),(715,3547457),(716,8929070911222122463402),(717,195168951697480),(718,70375925669968),(719,1121500223413592225),(720,224306009833544),(721,3383631),(724,2744448),(725,3514703),(727,132504104632497),(729,8486326530506415587462),(730,190229135646746),(731,3514711),(733,3383643),(734,136352328261805),(737,3514715),(740,134156727894228),(741,129758144512204),(742,96718788228419618752167965),(744,3383655),(745,1121528813870252205),(746,626472621396655216634583498912),(749,3383659),(751,3481963),(752,9298240005715527057564),(755,1121499123901980838),(756,4746598883509989897574609851596936),(757,70374918864922),(759,3416435),(760,3449203),(765,7674638254518985408648),(766,70375925579858),(768,72540013752862732687106080),(769,3449191),(770,1058448728514699406),(775,576496490458251296),(776,309519165923712737481087778833),(777,3408000),(778,3440768),(779,3473536),(780,70376462540888),(781,8633923006042299809964),(784,1080969473349263407),(789,9335137998013805895860),(796,7084252354570109820987),(800,1085473624679514269),(812,14832836817),(813,76473487305651705364193330),(814,1080959577744744497),(815,8633913996085943459883),(816,75264598474125007253766312),(831,842274846687944858),(839,69822218167598691608133664),(842,139101174341789),(845,9187573055923462529205),(846,130302598029450),(847,576524531696025650),(848,138555110064257),(849,13208413754460270542886),(850,3449209),(851,6899915548466227757198),(852,1094503917638443206),(853,3383599),(854,8670811988390934077609),(855,576527280542253112),(856,3481959),(858,100617260703894),(859,563016481593032760),(860,576527279736946744),(861,124528251687765581851271200),(862,9150666051479267770566),(863,576522881690370096),(864,1058448728514674830),(865,11142297321521979711530),(866,9335142504913780211913),(867,1094478076094898346),(868,8523413677836462317741),(869,3506304),(870,32340979549718945017839630),(871,11142671185715952746510),(872,1094477525801844870),(873,562985691509030944),(874,13423141001),(875,4722659249284238802973),(876,1085496714558021771),(877,9003105606937009922230),(878,73148867591322213893497014),(879,9335137998014074421417),(880,1139547611231568050),(881,851266649557827642),(882,1139539913106628796),(883,3481935),(885,73146875099735434166681735),(886,3416379),(887,13208386729564038815782),(889,1085473625619144864),(890,16980353224),(891,9298240007366338158752),(892,1139531664957218976),(893,100063276130355),(894,1040432131049119914),(895,3481903),(896,576487143736918030),(897,3547439),(898,2810191),(899,1139547609754951849),(900,869290946961080477),(902,1040432131183337622),(903,3416445),(904,9187573042176412975271),(905,76473229051237972233863343),(906,106114953126063),(907,9334921796642174992544),(908,1139547611231617208),(909,7121285486749356015784),(910,103366643826827),(911,1058448728581857446),(912,1062978718233223343),(913,1085473625686343855),(914,9150454358654328373421),(915,52592258131882136448753690),(916,3416411),(917,6826106051974229491854),(918,139104932995265),(919,1139547611231748312),(920,188032729415702),(921,1085494517078286505),(922,1035944476689227950),(923,1121523862846480534),(926,1139544312495554773),(927,1044962120432017583),(928,1040432130981970062),(929,12618662943979584815126),(930,1134992872366907451),(931,133056611278947),(933,106115154485405),(935,1139516820879220912),(936,3481969),(937,15680308985534809243696),(938,2629760),(939,129206173802669),(940,1135039063399211180),(941,72846414644858892733243558),(942,106115221545105),(943,34760233245086644238106650),(944,9298244509318241452204),(945,76171219020309195453202601),(946,1670866251771428886),(947,103366643761203),(949,544997684231733304),(950,102816753819802),(951,98967926169768),(952,73450877460084016800678022),(954,7505115550093248009750285254524978),(955,8633913992245169733770),(956,132506722140336),(957,32340979549720044529565710),(959,1062978717293699211),(960,1612345298024587311),(961,1360184405452513294),(962,9335169527061367455956),(963,129207784136843),(964,129207784038539),(965,13872528070709923864632),(966,299615645646426766220542205984),(967,1139544862318485724),(968,105565331071033),(969,133604757184693),(971,139104060407989),(972,103915594293390),(973,842273747041968275),(974,11585073225236054728730),(975,1630362445917151279),(976,3416427),(977,139104060145781),(979,1612416766616289350),(980,1139544860908855483),(982,8855301948225745174700),(984,136352327213111),(986,9150670557827942711496),(987,16711885004),(988,1062955076584824896),(989,9298280542513307254996),(990,1693423836756607032),(991,1693422187489157176),(992,136904768684149),(993,75264561549111111076741142),(994,56524108186546137139044491),(995,9187577558973267247304),(996,1121515066820534441),(997,70375992811562),(998,106115020226720),(999,17833685210871661313736710),(1000,8154415755863763951803),(1001,9150454358654328406176),(1002,16174973137),(1003,1094477526070542490),(1004,12618662923086179336214),(1005,101166680899713),(1006,563012083009781840),(1007,1139547611231781084),(1008,1121523315976298665),(1009,954875282531164297),(1010,14564253830),(1011,1094477526070509718),(1012,188022394503223),(1013,136905573990569),(1014,1094498968359362743),(1015,196819561537574),(1016,139104597401805),(1018,378343605217148934),(1019,127007620407462),(1020,11806479192865420607517),(1021,1135037413930541228),(1022,8892393620046609809580),(1023,1630371792169033826),(1024,1121528813870252208),(1025,132505110650929),(1026,14027415690),(1027,134702725243050),(1028,62871522110316105037914252),(1029,1099011914909311159),(1030,599232499111769452597506064552),(1031,136902151184556),(1032,9187577559523492823249),(1033,1085494518957400233),(1034,1035925232752582790),(1035,576493741612023834),(1036,8670987639222433071242),(1037,563016481593196636),(1038,138553901154375),(1039,576491542320398358),(1040,133605831123122),(1041,106113609965617),(1042,74962293209700666021634215),(1043,9150666051479267565734),(1044,544755279439118145865691332752),(1045,109413756493959),(1046,1121523865061089449),(1047,136903225057464),(1048,8486331036855090659496),(1049,13208413754460270772294),(1050,824256049930616982),(1052,116010826260627),(1053,129207784259659),(1054,1040455771018903687),(1055,1121523315976634537),(1056,1121523315976364201),(1057,1121529913046130869),(1058,75264635363083714307678358),(1059,12953329680),(1060,127558852821192),(1061,134702725243034),(1062,1121530463808970968),(1063,1121502422638190752),(1064,1121529911972389045),(1065,544757696995555425099690688652),(1066,106113677533265),(1067,1121528814004240556),(1068,119309965164728),(1069,139104530301141),(1070,1121528811319910560),(1071,9298244509318241714317),(1072,851278747542053002),(1074,1121496924475957398),(1075,101167352135815),(1076,1121530462130938039),(1077,9335151511563212128460),(1078,1121529914053157077),(1079,378344154905853962),(1081,576496490189815840),(1082,990910679237238929),(1083,129207784259722),(1084,1040432681274703918),(1085,70374113493006),(1086,133602609111123),(1087,134156726722611),(1088,75264635322574957228515506),(1089,1139540462862344379),(1091,8486331036855090684078),(1092,576529479565541436),(1093,576496490458316832),(1094,129207783759947),(1095,9298240006267967611082),(1096,134156727894237),(1097,70729023460508926341406892),(1098,378343605150040070),(1099,46184522113042),(1100,1139543212648317132),(1101,1040455772025577647),(1102,190223229878298),(1103,1121528813870399688),(1104,940909693458729988909940834361),(1105,9335174003719402684561),(1106,1139543212648267957),(1107,93698687838108845269540886),(1108,3039579),(1109,66498742345067554189582476),(1110,103915929870504),(1112,1089999768255258822),(1113,136904768463029),(1114,9298280542513239957673),(1115,1139544311555596466),(1117,1085473625417711761),(1118,131945757810735),(1119,127008761258150),(1120,1139516821147566234),(1121,1139544312159985885),(1122,8929066404872709161106),(1123,129207783997483),(1124,7627097172625338603273428251639856),(1125,134155989352568),(1126,1121529912375042229),(1127,1080934286293073968),(1128,1139539910891774106),(1129,9335169527061703000269),(1130,5111773884190569820362239156502682),(1131,1094477526137757862),(1132,8929061901822569136274),(1133,136905572950073),(1134,70376462450714),(1135,1121523315976511686),(1136,127558852821209),(1137,9298280542513307295960),(1138,76171514204273961841959128),(1139,132506923630797),(1140,101716906614956),(1141,1139539913106604205),(1142,1139541013624946888),(1143,11806479192865622130720),(1144,1135013219774988304),(1145,76473745650164369345388712),(1146,1139539913106481325),(1147,1139547609687875765),(1148,8929070911221921120426),(1149,9335174024610325127337),(1150,576524531696156754),(1151,842273746773524627),(1152,9335147005211651268781),(1153,623997044361322215168565248160),(1154,127008760971398),(1155,1139539913106366621),(1156,1121523315305160803),(1157,9187347844051894534289),(1158,188024206442518),(1159,8966176069101917806726),(1160,623997044361407791259610415304),(1161,14564253847),(1162,199018786078762),(1163,139104597278893),(1164,1094478076094898330),(1165,1121529911972421813),(1166,1914087023150121030),(1167,53199119357155448965939336),(1168,1094477526070321287),(1169,127247965928060373904539670),(1170,1139547607875903645),(1171,5111783786803820614661358690427054),(1172,76473745663680668939780273),(1173,133605830910133),(1174,136905574195369),(1175,9187564044322335940742),(1176,1044959371249377344),(1177,9335169527061300281544),(1178,1139547611231748280),(1179,1121502422705299616),(1180,1099011915446534356),(1181,1085495067505270953),(1182,851282596369686674),(1183,9298276040561604960416),(1185,616563962999956733693547659286),(1186,130306356682952),(1187,626472622208523650349258932396),(1188,188024206589974),(1189,188024206590022),(1190,111225898316026437949849648),(1191,8965964399368870273158),(1192,563008781253165085),(1193,1139539910891806893),(1194,1139547609419415733),(1195,990910679505674385),(1196,1139547611298881720),(1198,190223229730842),(1199,8892375600151817486536),(1200,1139516821147631786),(1201,1139547609688113333),(1202,133049497845858),(1203,7674696810111240904840),(1204,5132063721132225743674323850657969),(1205,139101174423697),(1206,190771173670934),(1207,1558296054108479517),(1208,75264524651099022461124785),(1209,9187564022332975931565),(1210,136351656190009),(1211,1058448728716075162),(1212,869293695874416782),(1213,114852675792881974466011165),(1214,14228791441),(1215,8966135536154911678619),(1216,72846451542859436610936974),(1217,72846377854976078946623630),(1218,1085463729074946190),(1219,14564352146),(1220,139102986346675),(1221,139104395559032),(1222,842273747645841542),(1223,70374650331158),(1224,106115557032093),(1225,8117414157133615882380),(1226,8597119583838905966732),(1227,139102986313901),(1228,576496490189807633),(1230,1040428282691272873),(1231,869298644482097320),(1232,106115557187752),(1233,9187523493234663153830),(1234,129758144512209),(1235,544755278406032920444406988938),(1236,3800389597394148646926),(1237,124258908258418),(1238,1085470876840091821),(1239,105556874756128),(1240,8966135548799832473746),(1241,1040432681274695830),(1242,1121496924341788841),(1243,127558852821201),(1244,9335137998014611202235),(1245,1666395641519497271),(1246,129206173147179),(1247,8892389095555858817184),(1248,576487143736950822),(1249,11437499272096421175334),(1250,1139516821147615377),(1252,76473745663669672883962017),(1253,1117024661265326209),(1254,9335174003719402791057),(1255,1085481871822160041),(1256,10469466139),(1258,106115221495953),(1259,1139547611231699156),(1260,1139543211641364653),(1261,9664061455),(1262,105560699969583),(1263,183625354706958),(1264,69520614073150672412409991),(1265,13577380161131920097297),(1266,544750442702745451429784289418),(1267,9187577560622870315190),(1268,1360178906350878767),(1269,1085496717980688557),(1270,1139541010403442861),(1271,12323506031599903391758),(1272,8929264569304701395113),(1273,106115422871725),(1274,846779546095444141),(1275,6936818043812968784040),(1277,9335174003719671316649),(1278,9298276039463032791218),(1279,102816283992218),(1280,842273747646120104),(1281,126456722677824),(1282,1094503917638443174),(1283,235850747658262),(1284,101716571013289),(1285,563013732679901244),(1286,9335142475223409205418),(1287,103916399558785),(1288,6862977020473640075402),(1289,75264598469620856327168181),(1290,9335137998015349260457),(1291,183625623142470),(1292,1139547611231781052),(1293,8486321992267675230262),(1295,9335174031210079256727),(1296,833262699832221838),(1297,1058470169796796554),(1298,869297544567799968),(1299,1058470170803527855),(1300,128105521250476),(1301,1121502421899878560),(1302,131957099831405),(1303,623994626140594960057253593254),(1304,3506368),(1305,96768768532615),(1306,130304208887976),(1307,869295344135151761),(1308,869295345544511648),(1309,8486150862627385032720),(1310,1121502422638190758),(1311,1089950282312196177),(1313,9187577558973266985127),(1314,134702725259445),(1315,130303873360038),(1316,842273747243294867),(1317,1053944579802652841),(1318,8965959894120512315530),(1319,563013732679901276),(1320,1139516821147680944),(1321,1139544862318485692),(1322,1121528814205984944),(1323,70375925481486),(1324,923324245609709713),(1325,1121502422705234089),(1326,72541969292404120854429728),(1327,113643749955257346237980728),(1328,188024609095702),(1329,72542633375190773190180902),(1330,842274297670353043),(1331,1094477526137757831),(1332,6899911046515666509959),(1333,188024609464342),(1334,1085494517749383337),(1335,9298262511619103187123),(1336,1094477526070411414),(1337,1080969473349247018),(1338,6899915548465623580718),(1339,13423403151),(1340,9335151513209727836338),(1341,76473745411448850015985837),(1342,9298240006267967250602),(1343,131951059410991),(1344,1040432681274720431),(1345,8523238036351483216022),(1346,563016481593065532),(1347,792352656434416219274722344992),(1348,76171514204247570341306537),(1349,76473413397076021429518480),(1350,8671010152272834715817),(1351,16309346410),(1352,15503081578),(1353,1666460512705896498),(1354,109417121750045719400374346),(1355,11437499272096421175318),(1356,136901614297260),(1357,1139513522210095258),(1358,576527280542253111),(1359,5030634335302997038115642437509264),(1360,1121528811319943328),(1361,1139516820879220896),(1362,9150620988537844391975),(1363,28455182449),(1364,11806425149670160719904),(1365,106115489980561),(1366,1099011913835569335),(1368,1080969467712102432),(1369,98967926202513),(1370,1121523314097250473),(1371,63145794043468081231188187460934246448),(1372,563009333223759931),(1373,76473745663676820716421307),(1374,127008760971407),(1375,824255500577259655),(1376,1121530463808970936),(1377,9187573052624927580329),(1378,132506990280849),(1379,133605830836370),(1380,1396207697397170198),(1381,1121529914053157073),(1382,579425760714622238660811366566),(1383,4888640140242279976045529305309356),(1384,1121529912375124149),(1385,1085473625216540847),(1386,1053939631262097546),(1387,1139547611231649980),(1388,4722884429816101527578),(1389,190231753867290),(1390,4612194960923368480800),(1392,1396182408629633046),(1393,1121502422705283232),(1394,869298094256513184),(1395,1396182408629731366),(1397,129206173704365),(1398,1121499123834757255),(1399,70375657111574),(1400,1666395091227172914),(1401,508942496047685664),(1402,544997684231667760),(1403,103916131229862),(1404,9298240005715526909999),(1406,203417436708914),(1407,11142914389993918423082),(1408,130304678666394),(1409,3288653839),(1410,1121528812326625449),(1411,1121528813870096557),(1412,1058458625931436205),(1413,1049439880529387670),(1414,9298240006267967512748),(1415,27381145676),(1416,1139516271526109217),(1417,824254950418858126),(1418,9335174031209408135340),(1419,105563586428961),(1420,6490985146439458115534816635379744),(1421,3408064),(1422,1121528811319795872),(1423,810745250981314593),(1424,9150404786065225777184),(1425,1121528813870317752),(1426,8966158054153451397289),(1427,4929222291515573203759488478617772),(1428,752171509736661006),(1429,62870525914072482363588744),(1430,10470252679),(1431,134702188298408),(1432,12483518599),(1433,15975961310911032279054),(1434,1139547611231699154),(1435,1062978718367301770),(1436,127008761127081),(1437,1612345848115945519),(1438,103916399558813),(1439,126456320024634),(1440,203417369460786),(1441,1666395090622832695),(1442,108203104088588605979025455),(1443,1884231),(1444,1121524965713928361),(1445,76473745663676270960492713),(1447,9335147007963584495797),(1448,869297544030847121),(1449,846779546229506194),(1451,75264524660127665413955767),(1452,28723617905),(1453,1139547609419407541),(1454,1121502421430018193),(1455,16308322406),(1456,6936818038314068230282),(1458,9298212957725321977899),(1459,1058470170803527819),(1461,9298244509318174482601),(1463,1414216048928317490),(1464,8855504605810728960144),(1465,9187564043225643098295),(1466,616568195125877223662843969680),(1467,5111783787408652625982233968566452),(1471,1504264404861067278),(1472,11142698173774585741350),(1475,190231215833114),(1476,76473487305652255388516522),(1477,9150449852305317871766),(1478,39881059090166605439738300584648867976),(1479,8670987631525918752924),(1480,85771571175457),(1481,1080943082922844193),(1482,114852565058373786924490781),(1483,623997044324487282064853745838),(1484,616566985868164852638690050230),(1485,1121502422705209504),(1486,8929282580403937681553),(1488,136355549028477),(1489,128651451138130),(1490,74962293182699961126068424),(1491,1080932637227057211),(1492,1121515067424448672),(1493,1121502421832769696),(1494,96718788444595699669467183),(1495,1117024664687747178),(1496,16644964481),(1497,13208904651218371756102),(1498,9335147006313444819122),(1499,109416789780675347084042323),(1500,16913465473),(1501,14027415695),(1503,8965964399369407144070),(1504,1630441619681263714),(1507,864761501226237984),(1508,1058467422225785007),(1509,13577884581334226894896),(1510,1094496219781619895),(1512,1917003),(1513,76473745663680668939722921),(1514,6899906536868590977174),(1515,6899906538517992652950),(1516,96768431890447),(1517,1058456974717698189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2047656,get4 s2047656 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2047656 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76e0668a3708ed 0x3343e687831471 0x11457c431b826a 0x1bfc373831b022e) (w 0x1b432281db0c2e 0x14445d084770372 0xb940f68135019a 0x133a0edc65700db)) (q (w 0x9ae066826b0372 0x25ba23bc4d7022d 0x184c1bb83c70e52 0x19c431e86f9099f) (w 0x11dc08b8baf0d22 0x7b406681db1546 0x11de0cf826b05ca 0xb141e9896905d5))) (q (q (w 0x3340ed81170df2 0x270226bc44703da 0x6d43508b650232 0x135c3e68aa31472) (w 0x3341358477088e 0x67c03682e503da 0x1b3c243879e84d7 0xc9c1a986490ca2)) (q (w 0xb940f68135033e 0x1b9c37f86130f42 0x7b45d8864f0c2e 0x11de0aa883a85cb) (w 0x29fc1af8af50c99 0x7b432a8651151e 0x187c172844704d6 0x11418d811684d7)))) (q (q (q (w 0x1b2c29685ab0e06 0x7b44e5819f026a 0xb9413580cd0372 0x6f438b81da808b) (w 0x11606680450c8a 0x1a5417588e905d1 0x1b40668657058e 0x179a022c0450e96)) (q (w 0x24a40d3880d0232 0xc141738645036a 0x454022826d058a 0x14c438186570222) (w 0xc4c50f88f080db 0xfd408c8a3d048e 0x2dfc244840b081e 0x1b42d685d913be))) (q (q (w 0x45417f84070a62 0x1b6022826d0fb6 0x29a40a0851503e1 0x179c52882b309d6) (w 0x45a066c04504da 0x4d6203804511e6 0x44c022826d0355 0x1c641d483a48357)) (q (w 0x9b41238313015e 0x122c0d341db808a 0x464090840f0c8a 0x33409a811303b6) (w 0x169c38185770c06 0x42c42a89df0b5a 0x6ac08b413585fe 0x4d442782ed1546))))) (q (q (q (q (w 0x39c203804504da 0x484322406d80da 0x10cc49a89f0826b 0x33408b864d03b7) (w 0x76a066c04504da 0x3320edc04504da 0x256420240cd8216 0x2a044898205083e)) (q (w 0x42c545884508fe 0x44c273895511e6 0x336022826d019a 0x45c0d5c1db0355) (w 0x213c0f6c2ed1546 0x11413680e7019a 0x116c56d406d80da 0x16ac42a83530646))) (q (q (w 0x69c2b585710e52 0x179c4608119018e 0x12c2066c04504da 0x13c2d081f7099a) (w 0x13e02680510a86 0x32405281ff0125 0x1341ba804f0162 0xc0417e802700a2)) (q (w 0x194c1aa807d00f6 0x16ac3248855108e 0x15ac2b885ef0aa6 0x3341898119034e) (w 0x2dc40da81891432 0xb1418282e70c8a 0x3ec0888115139a 0x114136806d0fb6)))) (q (q (q (w 0x15d2013c5310cae 0x1d3c136831309b2 0x276c322404d808a 0x1141368305139a) (w 0x1344ed8134809f 0x2622028c1ab0216 0x25544798a8107da 0x1444ed81170c8a)) (q (w 0x13c022826d0216 0x9b40f640518cae 0x1f6c32b806d808a 0x14c4022826d00a2) (w 0x29a404d80b680a3 0x195c159804f09d6 0x14c401380510bce 0x9e328804504da))) (q (q (w 0x13e32185310c7d 0x50403681170e96 0x9b442782ed0fb6 0x18ca028c027008a) (w 0x14602880270212 0xc4c1738b711431 0x4441628305139a 0x11451e826d022a)) (q (w 0x9c492863280f7 0x1c141d2407d808a 0x1ac40e809396fe 0x194429886310d1a) (w 0x19141d484b51082 0x5340de8ba90a16 0xbb412380af01be 0x1d2c18981091216)))))) (q (q (q (q (q (w 0x28f4013807d009e 0x146022826d00a2 0x1d2c02887db022d 0x9c03e804f0212) (w 0xe8a013c04504da 0xd3c3a9404f86ea 0x6d4013898f0c2e 0x88c12280af0842)) (q (w 0x8c443488b30752 0x9b41768191022e 0x19143808045126e 0x28e408c823108fe) (w 0x6d449b8191022e 0x9c022826d05da 0x16dc0ad804e80a3 0x1b2c4e0830105fa))) (q (q (w 0x1a5c17c8331131e 0x191442180510ce6 0x2bc1d483b7082a 0x21a4521847f063a) (w 0x8c44598119048a 0x9c08b8a390446 0xbb40c881b5109e 0x13e022893704da)) (q (w 0xe8a028caef0d0d 0x1b9c2db8353077a 0xd7c55386cb0b0a 0x2bbc346862900d6) (w 0x1141d489370536 0x7cc0de86450372 0x142c25a884100a2 0x2bc54480df029a)))) (q (q (q (w 0x9b41768141048e 0x1140278ba90752 0xbfc049407d804e 0x1f4312866f00d6) (w 0x2bc25a884100a2 0xea406f82470a16 0x504544814d0c8a 0x13c0dc81bd1752)) (q (w 0x114136884f05da 0x2bbc326404f804e 0x1f61f4804e80a3 0x4440a682d10aa1) (w 0x1fbc3264093808a 0xd2c30b81190d62 0x143c210802716ee 0x2062052c04504da))) (q (q (w 0x12bc42a833d12f2 0x83c2ab80b7065a 0x4641fa80df048e 0x185c358840f0816) (w 0x424022826d05fe 0x24c22082f30c9a 0x42401380a51426 0x1f42878421009e)) (q (w 0x1f6328804504da 0x233c21083e902e1 0x9b40e18045004e 0xd7c03e804f008a) (w 0x1f602788470ca2 0x21da049c847009d 0x29bc38d40a582de 0x142c0b8839116ea))))) (q (q (q (q (w 0x9b42f3812f0252 0x278c32840c9808a 0x9c0d386ab0bc6 0x32421080930232) (w 0x179c097864513b6 0x42c022826d00fa 0x267c2a84093809e 0x24a04bc045012e)) (q (w 0x179c0948097036a 0x24e022826d00fa 0x1f40228139124d 0xfa441640938126) (w 0xb8c04b80c9828e 0x13c03e85e70126 0x45a027c04504da 0x2944162804d0192))) (q (q (w 0x9b42a882ed0e9e 0x2032026c045009e 0x6ac4798117060a 0x1f6022826d1252) (w 0xc144608b2d1029 0x50427381170ede 0x13403e85e71486 0x114027892504da)) (q (w 0x2dc41f2852a809b 0xacc0a0812f0216 0x11413685e7109e 0x1c0203ec04d009e) (w 0x6d4013810b13b6 0x228c23240938c8a 0x11413681190126 0x24e027807d0356)))) (q (q (q (w 0x24c03d896b03e1 0x1ee027807d0356 0x1b408b84e70ae9 0x1f40d5807b060a) (w 0x1b6027804504da 0x294416281db022d 0x13403685510e9e 0x136022826d009e)) (q (w 0x10a027c5a916fd 0x4e4022406d8b52 0x1f6583841680f7 0x2dcc34d89131161) (w 0x9b4122888712e2 0x78c0f48117008a 0x136c4344093809a 0x66425083f10faa))) (q (q (w 0x1c8c5698219022e 0x1340ee82ed00f6 0x91203dc04504da 0x1c4003807b016e) (w 0x9b4257875d0622 0x42c45d407b808a 0x13442e8044812f 0x25c45ab80928193)) (q (w 0x774022826d110e 0xea40284093809a 0x2bc12082570696 0x78c08b8045014e) (w 0x24c02680c903d2 0x144594824680a3 0x6d40ee864513b6 0x114053826d012e))))))) (q (q (q (q (q (q (w 0x2612028c04d0192 0x15440c5804d00f6 0x43203dc04500a2 0x114026872d12e6) (w 0xb440cc84b88127 0x1cb411181090126 0x32402880450aa2 0xfc42514093809a)) (q (w 0x144064804d02e2 0x167c08b40cd808a 0x32402680cd0872 0x11413680510aa2) (w 0x44403d88308193 0x1544049807d0192 0x9b4026872d00a2 0x2ec30f4045808a))) (q (q (w 0x1460208054809b 0x45a03dc7890c09 0x1ec511407d9312 0x1284402845a80f7) (w 0x11ac0b586d903a6 0x3ec07980fe8127 0x21dc3c382968177 0x37401d80f88193)) (q (w 0x51407940cd81c2 0xa5c0638b8681bb 0xaec4f6852a81bf 0xd2419f845681cf) (w 0x4d65768116821b 0x2ea09cc1411069 0x3820a2c0fb019a 0x27e04f815b8082)))) (q (q (q (w 0x5c6002800700e1 0x6e606e81ab815a 0x276c32281670365 0x94c34c41b380c6) (w 0x19520dec6670cfa 0x205a0e1c64d14be 0x1f2c32741db93a2 0x116c19f832c83db)) (q (w 0xa4a0ffc19b0076 0x1f7a10cc2af15ca 0x2452118cad70332 0x1924547824182ba) (w 0x19440e6861e84a7 0x48a12bc64b039b 0x52446b412383ae 0x1272135c1210d5a))) (q (q (w 0x186a136c4a1029a 0xb8e3d482b3096a 0x44420084ff1599 0x19da182c1d505cb) (w 0xc463a28637054e 0x3ca164c4e10591 0x28d422e40cd819a 0x19644af431388ae)) (q (w 0x20fc189431b871e 0x61429f431d87fe 0xb6409f851b054a 0x98c32a413f85b6) (w 0x18cc14f8b6e830b 0x11c0be86c6854b 0xaf45338bbe808f 0x29fc4ed857285b7))))) (q (q (q (q (w 0xcfe328835912fa 0x1f2a1a7c2b31621 0xecc577437582aa 0xa8c56c438f807a) (w 0x2ee21c8c64913a2 0x3fc3fc43bd8062 0x2c6a1f6c64b0c66 0xf1c3288b950e1e)) (q (w 0xf5431986f50cae 0x20b408b43f18c96 0x1a6c215849f0636 0x105e0228a8f07e2) (w 0xc6e215831b11c9 0xa9c19780ff0d1d 0xf5431980450c96 0x105c18d86510cae))) (q (q (w 0x3fc11344178dea 0x192c13183ec88cb 0xa9c2bf860d0b2e 0x192a23fc0450c96) (w 0x105c244c65504c6 0x2b145c84417808a 0xb5c16c845f036a 0x153c38785910a36)) (q (w 0xfb2245c32f1636 0x11419784170eaa 0x105e1ea86f50cae 0x61c28c84c51581) (w 0x2c6c245870f0496 0xb4c29982a707e2 0x18cc37a8657078e 0xfc6547841707aa)))) (q (q (q (w 0x45c25082ad164d 0xf941f186f30ff6 0x181c39484488917 0x27442a7861303b6) (w 0x2dac24586490546 0x1bd432b83c7077a 0x2a3c25383d50c66 0xfc61f8864b0066)) (q (w 0x13143d08bb71745 0x19442988a4f0c26 0xf1c547803307e2 0x16621f8c6f50cae) (w 0xa6c32581cb06ea 0x12a42c68b950c92 0x178c303854d0e52 0x14b430984c502be))) (q (q (w 0x193c5168a4f0a9e 0x194c1ea8633078e 0x1944298841707e2 0x15e20e5c6f50cae) (w 0x162c3ce444993a2 0x122e15189d112de 0x12b224ec0ff15e5 0xd9c44783f506ee)) (q (w 0x206c14d845f0efe 0xf1c32a815f150a 0x1ca425486490bde 0x153c30386530c26) (w 0x1944298852d0a9a 0x18cc1f886f50cae 0xefa1b3c1cb07aa 0xe9c0da8421069a)))))) (q (q (q (q (q (w 0xf417588e306ee 0xa9c32583e507c2 0x16dc2f183c70536 0x194c30987290d96) (w 0x1bd432b85310a9e 0xf54319841707e2 0xa541f0851c869b 0x116c1fa84b303e6)) (q (w 0xefc0638323111e 0x12a432485ef0bd6 0x14b42a686130e52 0x146426283d50c66) (w 0xd3428d845f0ca6 0x72c2a7860706ce 0x195c328853107e2 0x194c1bb83c70dea))) (q (q (w 0x96432341cb87e2 0xecc35b434d8caa 0x12c61a6865506cf 0x12c218ac3770629) (w 0xfc432981cb0636 0x72e37a8657082e 0x1bd45dc815f0629 0xc6e32386530caa)) (q (w 0xc6a1f8c5af05d5 0x195c1e3865508fe 0x194c1ea86330dea 0xf1c26288888637) (w 0x18cc32582a7065e 0x105e37a865707aa 0x143423fc24b1115 0xc6c20b80ff07c2)))) (q (q (q (w 0x11432582a7065e 0x1bd432b83d50c66 0xefc1918456882f 0x146c327845f06ee) (w 0x181c5ac85c30b1a 0x12c632885310a9e 0x191c01e88a711b9 0x160409b8645023a)) (q (w 0x191c20184b10536 0x12a432483c7082e 0x181c3298b590b86 0x14c4296854d0a9e) (w 0x193437a86570ca2 0x4de1ea86330396 0x55446e829115e1 0x193c5168747089a))) (q (q (w 0x1924258829b026e 0x15343d085ef0952 0x14b430985c30c0e 0x19442988b590a9e) (w 0x18cc37a8657078e 0x1934201865307aa 0xddc5d141378396 0x240a148c653078e)) (q (w 0x1bd44f5880f07ca 0xf8418d81cb0806 0x195c1c881370522 0x194c1ea86330dea) (w 0x1922148c4170c8e 0x29c1bb848b1542 0x1bd432b83c70522 0xc6c32983d50c66))))) (q (q (q (q (w 0x4de09b84170c8e 0x1ca428d888d077d 0x153c3098ba30c0e 0x100c32983c706ee) (w 0x192c153832f0396 0x195c1ea8633026e 0x247430b41378dea 0x10845a3829187ea)) (q (w 0xcec49c88e708ae 0xef432682f7068e 0x72c09b84a70dea 0x224421082908637) (w 0xc6c3db8509168e 0x129c37a83bd0c9a 0x192a148c1cb026e 0xc6e14d82a707e2))) (q (q (w 0xcee26284dd1112 0xa421c8c3f51349 0x195c1e383e50676 0x1bd41de83d50c66) (w 0x25ea148c137094e 0x192415181db137a 0x1ac19186451302 0xd4430f864f00c6)) (q (w 0xd641b6859d13be 0x81c18d433b8c66 0x25ec28d84bf0c92 0x1ed417c845f0712) (w 0x2d1c19d86330682 0x153c30386170dce 0x4dc25383bd0522 0x1bd432b81cb0c9a)))) (q (q (q (w 0x224218dc3c707aa 0x2f341c7433b8802 0xd1c4bd82f90c92 0x18cc32b83c708be) (w 0x181c32a864d07aa 0x129c37a83bd0a9e 0x1ed40e58291026e 0xa440e5831b07de)) (q (w 0xd0622786488637 0xe4c17c87d51749 0xa460e582910636 0xff4212855b0551) (w 0x191c25387811676 0x1914153864b008a 0x193c15186491792 0xe4c527851905f2))) (q (q (w 0xf5431983c7098a 0x153c30381cb0c9a 0x194429886170d62 0x4dc14886f50cae) (w 0x19541fa89e68553 0x47418dc6a30822 0x2f3439a43478466 0xd1c3238341155a)) (q (w 0x19341ea8633033e 0x14c430b86b10396 0xa4437a86570ca2 0xbe21a0c1370552) (w 0x113c3248bc9179a 0xca4048806e868f 0xd541ab861f06b6 0xbe40318381009e)))))))) (q (q (q (q (q (q (q (w 0x1f3a027cbc90d82 0x25ec0c183c3006e 0xa8c4e881db16de 0x46c08f804f0c92) (w 0xd1c323831b0232 0xf1c5a383410c8a 0x170c2d583d50c66 0x181c0e5864d16b2)) (q (w 0x1ac4296854d0a9e 0x195c32885310c2e 0xaa409b82910dea 0xaa409b81cb0676) (w 0xc8c1fa888e806f 0x1b9c35883510816 0x102c1c8864e809f 0x143c5a384210b3a))) (q (q (w 0xe9a037c3590c9a 0x2461bb894b0182 0x11b4329840113ad 0xea41db87b71296) (w 0x4de54386448237 0x27442c881c10c92 0x194c46e854f10e6 0x19520c1c2d3065e)) (q (w 0x1a020e5cbb1071e 0xcbc33e8679129a 0xf5c1e9812a83b7 0x1e8c47e412b932e) (w 0x1bec3af429186ee 0x283432489d102ba 0xcbc01381cf0c8a 0x6240c881950522)))) (q (q (q (w 0xfdc326402786ee 0x10dc4cb83db004e 0x28644cb812b0dea 0x9e3278191032a) (w 0x6440ca8a190ca5 0x1162013c0270257 0x9c37a84310806 0x6440ca8a190312)) (q (w 0xfd42b34027932e 0x25bc2df85f1095a 0x1d944dd429186ee 0xa8e31a80b503f6) (w 0x199c311806b16fd 0x1b9c2f889bb0cc6 0xddc4b785c10b7e 0x142426282a30522))) (q (q (w 0xf1c088824b0c8a 0x114013899707b6 0x143c0e781e10e5a 0x18ca148c12b004e) (w 0xcbc267899707b6 0xa464cb812b0522 0xa8e06382970c91 0xb7457e87670cd9)) (q (w 0x17142df85970be2 0xddc58f82a30782 0x6240888115036a 0x149c26283db078e) (w 0xcbc0c88195132e 0x9c287824b008a 0x28640c48a0c804f 0x9c3248191032a))))) (q (q (q (q (w 0x76a013c12b0522 0x4ae33e862706be 0x62630b86e706ad 0xa4a0edc32706a5) (w 0xadc1038b4f01aa 0x5545da845a81ab 0xa1c0f983230ca6 0xf0c1b88377170e)) (q (w 0x25bc067829f054a 0xf1c31986490c96 0x2d4a143c5bb0b06 0x16442e6409b8136) (w 0x18cc3258649050e 0x9c3e94287865e 0x11408a82c505d6 0x17ac43f8652804f))) (q (q (w 0x2ec44e884490b0a 0x148c3e8826d0c92 0x1f4c12c829b0a42 0xf1c08b8ba90caa) (w 0x25ba148c0450c8e 0x29e41b8864912da 0x14dc2d842a3897e 0xddc22489490c92)) (q (w 0x19541d982a30ca6 0x92c1388221045a 0x191c14882c105d2 0x11401e83c70c66) (w 0xf5c1e983db004e 0x9e1f083e507c6 0x31c06788d10c91 0x194c1bb8ba311ba)))) (q (q (q (w 0xf6c1e38633022e 0x191a067c027065e 0x98c12886550e0e 0x2e8c36f86510306) (w 0x33c325865306ee 0xcbc1eb83d3078e 0x33e1ed802701fe 0x230c32286010c99)) (q (w 0xf5c1e986df04d6 0x195413182870766 0x9c07f864b0e0e 0x21f4357429187b6) (w 0xa1c10682911746 0x1c1c32a83b304c6 0xf6c07f832f078e 0x2a52148c0270c96))) (q (q (w 0x7cc26184bf0a42 0x184c40f83710f42 0xf1c3278ba3064e 0xa9621e872e8547) (w 0x230c154c38f0c99 0xf432382870546 0xa9432a82910f22 0x9c07f832f07c2)) (q (w 0x672148c03707b6 0x23440b7895303fe 0x17220ffc2bb08de 0x1abc3d084c5152a) (w 0x7fc32783270c26 0xecc13182870576 0xf6c07f832f07a6 0xa1a0ffc0270c96)))))) (q (q (q (q (q (w 0x92c13a84011202 0x1cbc38c89d70862 0xa4408b81ff0caa 0x3fc1f083d3006e) (w 0x33e06783db004e 0x3520ffc4d90fd5 0x1b1437a40d589c2 0x33c1f18a5309c2)) (q (w 0x194412881828523 0x3fc1e3864b0c8e 0xa4406a83db004e 0x298a06ac0cf056e) (w 0x1dc08c86450296 0x9240aa817500c2 0x26c149871d165a 0xa4406a82031536))) (q (q (w 0xf941f183d707b6 0xadc08a8027065e 0x170c56d40d5819e 0x1f2c33241838d96) (w 0x61c2ac823708be 0x2552148c1f3065e 0xa5c0aa82910eda 0x16040c180c71536)) (q (w 0xf415b832f0a5a 0x2a6c06381828523 0xcbc1f082910406 0x35606a80cf004e) (w 0xadc06a84e10171 0x92c14340d5819e 0x9c07f83e112aa 0x33e06a80cf07b6)))) (q (q (q (w 0x192c32a8263050d 0x9c06a80cf01fe 0x6fc080402787b6 0x4bc59040cf8c3e) (w 0x55422a81ad0906 0x1b5c40b81b5039a 0x19240678645053e 0x19244e88b17065e)) (q (w 0x58a06ac6330c96 0x9741ab8329064e 0x115416c8bd91316 0x7242d5859702aa) (w 0x205c0da81cd038a 0x2d1c08086cb0a5a 0x2c5c30f80cf01aa 0x192414f89d1065e))) (q (q (w 0x1aea067c64b0c66 0x3fc2a780d58766 0x192c19784551316 0x205a080c0cf06da) (w 0x1914452864f02ba 0x9c08081df03d6 0x192414f89d1065e 0x406067864b0c66)) (q (w 0x18cc324829f0939 0x58e08086510c96 0x61c1ab839f0471 0x46409780630c8e) (w 0x138455981ad035e 0xf141b886e1097e 0x170c2d58a8f064e 0xcbc29685810d96))))) (q (q (q (q (w 0x6b445b8ab2838b 0x994419811907ea 0x72632686510caa 0x1f7c08d89630599) (w 0x2d1c0e48ad70462 0x16dc08080cf038a 0x7cc30a86030d96 0x274440b81550b0a)) (q (w 0x192c3198649053e 0x9c0b18645065e 0x11742328402819f 0x2b641e286470646) (w 0x33c3298adb06ee 0x205c2e1859702aa 0x40432886cb0a5a 0x192414f89d1065e))) (q (q (w 0x1ff2067c64b0c66 0x248a080c467114a 0x2b6c20285bf007a 0x9c1ca810102c7) (w 0x192432981fb06ee 0x58a080c0450c8e 0x192432981fb06ee 0xf120b1c0450c8e)) (q (w 0x161c2df828908ee 0xddc022803d1246 0x250c08b41c583f6 0x11b426284e70f6e) (w 0x14ac29488eb007a 0xf145d8829b0646 0x15342e18613050a 0x2d0c2fa85f30bde)))) (q (q (q (w 0x4040b181c507ea 0x194c0fd8377004e 0x40602286470c92 0x26ec12584c512b1) (w 0x16c42c085ef046e 0x152c1d386550b72 0x19240fd8377007a 0x22a457841638c8e)) (q (w 0x58c329864f15b6 0x7ec0808b470c9a 0x33c02286470ca6 0x18aa080c64913a2) (w 0x119c452885b0faa 0x2ea40e54163804e 0xfac1f386f9022e 0x28aa0e2c027008a))) (q (q (w 0x1be45d8811717a6 0x9c1d483e915de 0xcc3268163007a 0x27240e541c9808a) (w 0x9c0e281c907e6 0x58c019864d008a 0xa6c182872682c7 0x14a4109845f022e)) (q (w 0x19240228525122e 0x9b20e2c64f02e6 0xeac00541c98faa 0x2e1c08787cf079a) (w 0x170c0fa816102b2 0x161440b85ab0b6e 0x4f40e48bb10d96 0xa6c162851f022e))))))) (q (q (q (q (q (q (w 0xc9c02286470c92 0xb9a005c6550c9e 0x10ea09ec1d51496 0x1f2c5d885af08e6) (w 0x192409e864502ba 0x9c295845f0c9e 0x5660ca8724827b 0x2c295813d022e)) (q (w 0xc9c0e284d909be 0x4040b981630c9e 0x9c319864913a2 0x562005c0cf008a) (w 0x33e013852b008a 0x29b2080c7b703fd 0xfe447e413d83d2 0xe141d6861902b3))) (q (q (w 0x15042e385cf07a2 0xf0419283290a76 0x2cc0588377078a 0x8a447d811682c3) (w 0x7cc2948655048a 0x12cc2d084c50992 0x19341fc82fd095a 0xcbc1bb86191296)) (q (w 0x9e20b1cb0f008a 0x14a412282490452 0x87426281f309e6 0xbfc1fc84ad0966) (w 0xbbc19283bf0666 0x150c2e785f902c6 0x241c0b080d301a2 0x38c01385110c9e)))) (q (q (q (w 0x2bc19783770016 0x16dc2d580b30162 0x11458d85ef0b86 0x58e44d864482c3) (w 0xccc19b82fb0f3e 0x19140db82d682e7 0x7dc122870d0496 0xe1434f81f304fa)) (q (w 0x19342e3817307a2 0x34c06883f70a76 0x17f456d84050502 0x165c0b08447064e) (w 0x2c6c29687a10bde 0xddc00580e30a22 0x114325832f0ca6 0x16ac05980b1015e))) (q (q (w 0x101446f40e38b86 0xf7448384e505f2 0x23ec5ad8117122e 0x19541d482fb168e) (w 0x16dc5358949074e 0x11419786cb01c6 0x9c323865306ee 0x98c15540e38016)) (q (w 0x8c426281618caa 0x13640b04173922e 0x2d1c1d34161898a 0x12ec39e83711026) (w 0xc9c22583f50b92 0x11458d87a10c9e 0x656013852508be 0x4045a38a610ca9))))) (q (q (q (q (w 0x6560ca87f10066 0x40432a82630f15 0x1e3c3f8864d0ca2 0x19120e2c0270066) (w 0x71432788930f3e 0x117c0ca80af0272 0x5cc08b81610a4a 0x1b2c30a85b70d4a)) (q (w 0x2c6c197864b0f42 0x38c1648647008a 0x1f4a071c0270016 0x2b5c0b0c045058e) (w 0x9c16482c70212 0x1e7c3de869282e7 0x8e408c8a470c8a 0x117c3d085810d4a))) (q (q (w 0x14ac58d852d0c2a 0x241c16584c50f62 0x2d401389170462 0x2c0b9832f01c6) (w 0x1a943de8654832b 0x71619787b10c2a 0x17dc435833105e1 0xe0c20e84d5085e)) (q (w 0xe9c1d182fb061a 0x84c25f840106e2 0x7d408c81c5098a 0x1ec440f823903e6) (w 0x160425382330a22 0xcbc36585b70a5a 0xbec5a541c5816a 0xea420083a50866)))) (q (q (q (w 0x71426c87eb0426 0x2d411986cb0b6e 0x11b408041c5865e 0x1b7a0e5c0270fbe) (w 0xaa20efc46710b6 0x7140e58655065e 0xb240ca81170466 0x38c0058173004e)) (q (w 0x65408b81c50066 0x2c01382c902e6 0x7ec329417381c6 0x1ec40cac32f103e) (w 0x7160b980e3016a 0xb1c08485d505d1 0x8cc0058027038a 0x4245cd41c581c6))) (q (q (w 0x6520f5c695058e 0x194a0fac0b50496 0x38c58d85ef1376 0x2c0e281eb02e6) (w 0x9443ec41f7898a 0xea436581950b6e 0xcbc0fb81f50a1a 0x2d40b981c503d6)) (q (w 0x2e324800b01c6 0x5340a08a770839 0x1724043808f0802 0xbcc17b83430692) (w 0x1e603c82d681c7 0x5ce0ed89df16bd 0x2641378b0b0a1d 0x194a04cc29311f2)))))) (q (q (q (q (q (w 0x131458d85ef15fa 0x60a0cac1f30fd6 0x128c539864502ea 0xaf4013838b07d6) (w 0x255c0aa832f0016 0x2b406385030292 0x2640ca829501ae 0x139458a82bd03d6)) (q (w 0x2c47b81170fd6 0x7345e54099804e 0x25141f981070c96 0x10e421e86170ea2) (w 0xcbc04c850f0842 0x139415e81eb0a56 0x2c47b81170fd6 0x23b40c14099804e))) (q (q (w 0xbe437287c281af 0xb620cac4e50a3e 0x194c3258b470122 0x165c0ca852b0536) (w 0x1b2c296803d0b6e 0x10cc21e81470bce 0xcbc005802702a2 0x2d1c486409181fe)) (q (w 0x12b20e2c653032b 0x194c0e283771212 0x2c6c36585ef0b6e 0xf419787eb098a) (w 0x45c3f58091105a 0x9c00588f7162a 0x9cc4fd40918132 0x1b2c2db87308133)))) (q (q (q (w 0x191431089ae83d7 0xc2400d81b103eb 0x72c0718401083a 0xd3c0f589d70202) (w 0x1494294892d007a 0x5240a8814f0286 0x9c125850504de 0xea40058099065e)) (q (w 0x38e1dc83b707d2 0x24d44ac8abb0801 0x40600584d913ae 0x1b2c01e85b70e85) (w 0x72e21981470bce 0x1b2c2db8b470235 0x46e0058099065e 0x21243db846d0809))) (q (q (w 0x4040e583b90236 0xcbc1d480e3076e 0x259208dc00b0132 0xee442481eb87ea) (w 0x12620fbc3a90396 0x21940f9828b08b2 0x16dc3a180af007a 0x14ac0fb84030d96)) (q (w 0x72c28584c50236 0x2c04c832f004e 0xedc07181010752 0x23dc08b80990122) (w 0x187a048c00b004e 0x16ac17d86510ac6 0xcbc0a686cb083a 0x18c5468125133a))))) (q (q (q (q (w 0x2e7403d86050806 0x2aa4325409982ea 0xa5c14d834f01c7 0x1072080c6450082) (w 0x12bc00d811b82a2 0x100c094810100ee 0x16ac1ab832308ba 0xcbc2a785911462)) (q (w 0x496005809900c6 0x21dc0a8841d0805 0x72e00184af024e 0xbec0e5810100ed) (w 0x16440058099024a 0x2a0a080c32f0a9e 0x49600581510aae 0x14a407d829b01c5))) (q (q (w 0xbd418784ed07e6 0x164401383090fca 0x220e5c32f0a9e 0x10740a8812514ca) (w 0x1882092c00b0252 0x10fc24783190112 0xcbc210814d02a6 0x21c1f4832083ef)) (q (w 0x183c095402d805a 0x153c2f18621162e 0xda4016412b865e 0x2ac1f48398805b) (w 0x70450140ab8296 0x2ac1ac849106a2 0x7dc095802d1266 0xa5c14d82bd0a3e)))) (q (q (q (w 0x1e1c191803f06fe 0x21dc22e845f000e 0x72c092840308b2 0x2643228a310b56) (w 0x244197854f0bc6 0x9c00581170202 0xcbc4ee8490824b 0x23408380608257)) (q (w 0x2d0451f41f78112 0x1ad409c81f303ee 0xd640018015003e 0x123c0fb862083ff) (w 0x1074210814d02a6 0x117c095835903fe 0x17bc197832d08b6 0x100c1fa81271636))) (q (q (w 0x24ca0a9c00310ee 0x4940a982f305ee 0x45c04c86450202 0xcbc2a785e30016) (w 0x2cb446241018122 0x18844f44125800a 0x54e21a802d083a 0x4aa071cb1701c5)) (q (w 0x24cc07180ab06b2 0x100c22f851f02a6 0xec02087870aca 0x16441bf88c501b6) (w 0x14b4381854f0bc6 0x4940e5829b065e 0x19140808b89057a 0x2c01381170132))))))))) (q (q (q (q (q (q (q (q (w 0xfa40a5403b8122 0x116c28f839907ce 0x9c17b832d00c2 0xb2055c00b057a) (w 0x1e14499869d086a 0x25405080e30156 0x164404c8645004e 0xa6c048832f0a9e)) (q (w 0x21dc201800b057a 0x2d043294095800e 0xfd404a829903e6 0xec003887700ee) (w 0x2e2415e81250396 0x191458d85ef0202 0x2c01381170132 0x2e2201dc6510122))) (q (q (w 0xec04ac0450566 0x7da01dc00b004e 0x4ac00a814d06b2 0x1af44248abd120a) (w 0x56197854f0bc6 0x192c055c58f0c99 0x2ac32a40e3954a 0x2e0408c80150c96)) (q (w 0x1c0c57f854f0bc6 0xbd4328832f0a5a 0x117c236845309da 0x19140bc852b0a52) (w 0x2c01381170132 0x56048803b02aa 0xb5c1258243030d 0x464325832f0382)))) (q (q (q (w 0xa6c14586511702 0x19142c88703002a 0x264197854f0a5a 0x5540058091022e) (w 0x2ec429640158076 0x191408589db1666 0x55400a82b315ca 0x2c08b80990076)) (q (w 0x42c0f840158122 0xee0058a5105d2 0x464222824301c5 0x178c38186511702) (w 0xcbc2a7852d0c8a 0x5540ba84530076 0x117c2948293045a 0x44c3cb8989056e))) (q (q (w 0x2440058027002a 0x55419781ec802b 0x14a44a3845f100e 0x89c326403b8a56) (w 0x16443288b210e8e 0x55448a864b0a9e 0xcbc0c180c70532 0x3fc14d8b1b0f42)) (q (w 0x2c01d82bd0c9e 0x2660488015004e 0x194459082270389 0x16dc2a785910c96) (w 0x1912071c32f0d96 0xd3c01e8bd71562 0x38a080c0af0536 0x2641458101069e))))) (q (q (q (q (w 0x54005803b0536 0x35a01dc0270122 0x262454d80c71762 0x1b744a382f305ee) (w 0xec02288830566 0x2440058027002a 0x8b45108276802b 0x2aac39181dd02e2)) (q (w 0xee022861b16a6 0x2b9417383eb139d 0x9c03e898903d2 0xec19a8a9e80fb) (w 0x25403e861b008a 0x24400a88d30016 0x126201dc0270a52 0x23e408b81f31026))) (q (q (w 0x101400588070526 0xec0138529098a 0x14ac22f8375002a 0xec19780270c9e) (w 0xd5c58180f68077 0x183c4098b470c9a 0x193c07f83271642 0xa6c20286530c96)) (q (w 0x45c19786cb0b56 0xec15b82b3057a 0xee04880150016 0x3fc50a81b5178d) (w 0x45c201829b057a 0x2264452832f0a56 0x234c01d89b908ce 0x2440058027002a)))) (q (q (q (w 0x137c4058b20802b 0xa6c30781b50876 0xadc08b80ff065e 0xacc15e8091002a) (w 0x2c159864b0016 0x19145928b188077 0x29b4125836d159e 0x183c2cb81b505b2)) (q (w 0xec32584010a5a 0x5404881df01fe 0xadc08b82bd0536 0xee00582b3065e) (w 0xec17b84730391 0xee00582b7022e 0x235a03ec0210611 0x99204ac1290236))) (q (q (w 0x2aa432840998ba2 0x48432280990b22 0x25423f82430232 0x1f6179820d00fa) (w 0xa6c048818705b1 0x25600582b3065e 0xacc197807d0eaa 0x5414d82b7022e)) (q (w 0x1f601d800b0122 0xcbc16c8aa90379 0x19443c884fa8133 0x2642c986a50caa) (w 0x3fc03e40d7865e 0x192c00582b3057a 0x2da03ec00b0566 0x114c04e87d7165a)))))) (q (q (q (q (q (w 0x83440586b5155a 0x194454780aa81c7 0x2642ca87510caa 0x2ae5a38bb28133) (w 0x3de2e886510caa 0xfd407b85910129 0x26432284fd00f6 0x11f4071844708be)) (q (w 0xacc01d851f00fa 0xa6c15e82b7022e 0x1ee0058091002a 0x1ea04ac5490921) (w 0x2c15982bd01fe 0x92c41c818680f7 0x100459289748133 0x1b4400480990986))) (q (q (w 0x14b42cb82d90496 0xcbc04882b7022e 0xaf400a80ff0536 0x1ad204cc00b0566) (w 0x2644ba8557041a 0x45c296859705b2 0xa6c1978091056e 0xacc15e801501fe)) (q (w 0x299c0c340998016 0x165c16c824b0132 0xacc07f832f0a5a 0x5414d800b057a) (w 0xb452e40998122 0x299c010892102a2 0x1844bb864501ae 0x861978003165a)))) (q (q (q (w 0xb42c886ab15fd 0xcbc125815105b2 0x15a4016865c81af 0x35c46b8119028e) (w 0x1e6c030807702aa 0x1ad432280b70aae 0x1642016c32f04d6 0xb40c382d901ee)) (q (w 0x12d4010830b065e 0x2642e583f507fe 0x216c26280ff05f2 0x54048807b0a4a) (w 0xadc08b82bd0536 0xec00582b3004e 0xacc325402180fa 0x2712010c0210016))) (q (q (w 0x2a72016c00b03ce 0x5441d987791762 0x31201dc65505ce 0xb8c32280fb0836) (w 0x7a40ea814105d2 0x24401d8149029a 0x45c01684df098a 0x54010852909c2)) (q (w 0x58201dc0270016 0x14a427080910212 0x18601380150042 0xee022803b0c8d) (w 0x1ee4b084b5171d 0x2b9407d8a8f0189 0x26e4389864500f6 0xb4030803b088e))))) (q (q (q (q (w 0x45c2628091008a 0x54010852909c2 0x2462016c0270016 0x1e341258187149a) (w 0x195454786510c9a 0x83404d86b48077 0x1ee07f803a80c3 0x4741bd8423067d)) (q (w 0x191c32681c101f6 0x195454786510076 0x5e40ba8645065e 0xb4325844708ce) (w 0x14ac22f852909be 0x2c04880150042 0x25fc48c403b804e 0x191403d803b041a))) (q (q (w 0x2440bc817508a6 0x192c005801508be 0x14ac2338447005a 0x32201dc0270042) (w 0x2c01d8293096a 0x5401380210a52 0x1ca41cd83c48077 0xc9c58d86af103e)) (q (w 0xcbc32a87910c8e 0xa4c0f9807b8c9e 0x14a42628297018e 0xb401d80270042) (w 0x7b203ec00b0122 0x9c295832f08be 0x1f40aa802d0076 0x524519402d8042)))) (q (q (q (w 0x11c03082db177e 0xec016820d0d6a 0x8429484e1022e 0x560058027002a) (w 0x39c0f9820d0cb5 0x86013800b002a 0x1b7456b80cf00f5 0x276448b84c508f2)) (q (w 0x31c07381f311ea 0x9c15d852b1602 0x2e010800b002a 0x560cb818d0d8d) (w 0x86181811f0821 0x9e33883f70cdd 0x622016ca1b0cc9 0x19ec193832f1406))) (q (q (w 0x1ae41ce82388077 0x1862d581da808f 0x6c203dcb930cf9 0x8bc07a407d904a) (w 0x1c02980ad0123 0x26e022864a8133 0x70a05bcad50bd1 0x2a4c32640c582be)) (q (w 0x9240a88a008193 0x1dac32840cf848e 0x19541d980d784c6 0x16dc1d140e38c9a) (w 0x3de2c2864881cf 0x29c2080c0050dd5 0x1fb456380a1013a 0x276c021409d841a))))))) (q (q (q (q (q (q (w 0x46e19786170dce 0x4b40b381d30359 0x5bc2b28b368243 0x8fa092c46b0d52) (w 0xc44445412b865e 0x195c3ee86508297 0x1944308864a82a7 0x10e449d850e82c3)) (q (w 0x173c26581588307 0xca419385410fea 0x1f343798a2882b3 0xdcc2fe418985da) (w 0x2b8c57241bd8792 0x7400b86c08387 0x72e1d987e88393 0xba20efc2210e19))) (q (q (w 0x222a0f6c2711166 0x7c6169832f09ea 0x285a0fbc4db12f9 0x228447741ff8b52) (w 0x151c54b421d8542 0x8c60fd869e845f 0xba41758a7b0fa5 0x8fe08a82b3008a)) (q (w 0x9ae327815d0c91 0x81c0a4823f022d 0x258417482eb0b32 0xcbc022826b0566) (w 0x2894197420782aa 0x9ae2d7832e847f 0x1bcc08b81e90ec5 0xbb2136c32f0d42)))) (q (q (q (w 0x9e619781e90ec6 0xcbc379823f022d 0x1bcc103815504f2 0x8fe10380e5065e) (w 0x9e62be86b10f01 0x84181800d0bb1 0x55c3128067004a 0x93412a81fd012e)) (q (w 0x9e411c823b0496 0x4740ae832f016a 0x57433782670062 0x129c2028b97004e) (w 0x99c29886730062 0x81c11f865f16ca 0x5740cf832f008a 0x2c072400d8c9e))) (q (q (w 0x960058bb88043 0x360068021014e 0x9e361856d1689 0x19e19782210b5d) (w 0x25e335852f0cd1 0xba40abc0a71771 0x394197800b00ce 0x29c07240678016)) (q (w 0x19c19782eb1772 0x2d2459a40678016 0xb840aecbb1126a 0x24f40518223042a) (w 0xcbc02280670566 0x81c5158bb0840f 0xcbc07282c5022e 0x45a103c0670446))))) (q (q (q (q (w 0x24f410a80a302ba 0xb7c11180450566 0x19c1038191065e 0x2c744d040a381ca) (w 0x29c01884a7042a 0x19c111832f008a 0x25a0aecbb90146 0x193204bc32f008a)) (q (w 0x1bfc1d786c314da 0xa0c4e885890d9a 0x191c3278649022e 0xb14135829b03e6) (w 0x88c00680a3058e 0xcbc02280670566 0x684573420782ba 0x68619780450c8e))) (q (q (w 0x193409e835903b5 0x151c0d0877b023a 0xa0c2c485870dce 0x193c4c58649022e) (w 0xb1414d81f30c8e 0xacc111800d0146 0x574197804500ce 0x208c4e14067840e)) (q (w 0x161c37f85470d86 0xcbc0fd82830b12 0x27f432940a3823a 0x19c00680970146) (w 0x18d2033c4070802 0x28c335899112a2 0x19c01882730c9e 0xb8414d800d008a)))) (q (q (q (w 0xbb43248067865e 0x268204bc157065e 0x55c04b82ed04e6 0x1a2a04bcbb9065e) (w 0x283c5b5868d0a5e 0x2c7408b40a3865e 0xabc15680a3014e 0x1f3419740a3865e)) (q (w 0x215c252413d814e 0x18ec22f83590586 0x1ac4a8879f03b6 0x162437385df027a) (w 0x198c34281fb0506 0x2e5c34686290cde 0x11401884a7080a 0x28c14d800d065e))) (q (q (w 0x1ae5dc819f012e 0x45c5b580670d19 0x1f3416982c30dc6 0xcbc035810b05da) (w 0x44413682d0812f 0xcbc02282770147 0x5760b68116827b 0xbb404b813d163a)) (q (w 0xdb4197810b0f9a 0x42c3e6409780d6 0x42c0ae413d865e 0x1ac09e836d065e) (w 0xbb458e80a282bb 0x1ac09e832f0216 0x19c33a40a382ba 0x42c1768b1d0d16)))))) (q (q (q (q (q (w 0x2dac04b852f00d6 0xcbc05182b102ba 0xcbc0ab82ea80cf 0x2e5c326406780ce) (w 0x11401884a7080a 0x191a035c19f065e 0xcbc022806b023a 0x19940168914812f)) (q (w 0xb6018832f008a 0x108408b81ed065d 0x193c0358031004e 0x68c2b587a1005a) (w 0x129c2028b97012e 0x7a40cf80450062 0x19c0da815703c6 0x365dc800d065e))) (q (q (w 0x32013c5ab13bd 0x12ac4d5400d8016 0x82016c37107ea 0xffc53e400d801a) (w 0x1ae1ff844080cf 0x25e0f1846b02fd 0x22cc215849703c9 0x9c43e682e9055a)) (q (w 0x340cf8097022e 0xc4253832f163a 0x29c010400d8042 0x39a006c025001a) (w 0x774072403186e2 0x2c197800d0c8a 0x203c583832a812f 0x11417682eb163a)))) (q (q (q (w 0x8404b8025065e 0x84053800d0c8a 0x62c4074097804a 0x25c01282ed05d6) (w 0x34322832f03ba 0x360128021014e 0x7344d740218a5a 0x174c33040258c96)) (q (w 0x124c16a86b8812f 0x153c2f1842706ba 0x118c55b40a3801a 0x3416b825d04c2) (w 0x2c82053c5a1038e 0x12ec55684011596 0x194422f84c50942 0xdc42c6851b0a32))) (q (q (w 0x17f43248607036a 0xf3c227854f0c1e 0x18cc32b864f054e 0x34005864b01fe) (w 0x10840f888ca81cb 0x156c26283fd0816 0x181c125813f0a32 0x153c44586030b22)) (q (w 0xf3c3268b470c2a 0x18cc32b8033054e 0x2c32580ff094e 0xce00680e5088e) (w 0x1c542148a2b022d 0x42e5ae82be81cf 0xdb418e81f70f8d 0x27d419e413d86d2))))) (q (q (q (q (w 0xebc08b86450f32 0x16ac1ac804300c6 0x4fe006800b0d96 0x6bc3cc818d01f1) (w 0x269408d4157822e 0x191a08dc3590806 0x10c0d98119046a 0x185436585470b56)) (q (w 0x26dc26189b103e6 0x19220aec00d06b2 0x5b632586570ac2 0x68636585ab02e5) (w 0x16a41aa41b3801a 0x6c0d8864513b6 0x71e006841d05f6 0x18c5dd83130085))) (q (q (w 0x344b241db86b2 0x10540d685e083c7 0x2d4417582130a3a 0xfac13a81e1020a) (w 0xda43e385090016 0xf9c3f5811706da 0x7a60068bac83cb 0x165c2d183530f72)) (q (w 0x2c18f85ed0bc6 0x28b40e0809483db 0x191432586570ca2 0xa6c0c8851d0dfa) (w 0x1141f383590016 0x3435f4095801a 0x6d40fbc65103e3 0x3d40ad80e100aa)))) (q (q (q (w 0xf8c1ac80951326 0xdb41b487c707d6 0x1641f385090842 0x3e204ac0450066) (w 0x25415c8aad071a 0x794022803300b2 0xf8c26d87eb022e 0x25f412583e707d6)) (q (w 0x1f1c033802e812b 0xc02584db0fd6 0x20145dd803f05f2 0xda41b18095027a) (w 0xf9c1f5800b06da 0x344ed81a0807f 0xd6412780930c8a 0xf9c3f58117007e))) (q (q (w 0x17243ea806a8097 0x14243f583190096 0x276c1a9404b87ce 0x73c2d583230c8a) (w 0xcc17586cb15d6 0x19e00683eb06b2 0x64c402804901e9 0x1ae1f583e315d6)) (q (w 0x2014024805701e9 0x22ac0c68bda8093 0xfac1f180670092 0x19144ed887a8093) (w 0x664191880502ee 0xd6402481910eae 0xabc0194049801a 0x136c02440578572)))))))) (q (q (q (w 0x17c00380ac8093 0x17e45583451052 0x188432689a90c8d 0x1de4360864513b6) (w 0x28140a4835902e2 0x1f543ac40678286 0x20144d3828d08b6 0x2561f583e30016)) (q (w 0x5e406c877911a9 0x2b404a413d8016 0xb3c09e882d00ce 0xcc00583e300be) (w 0x45c0a483eb1752 0x136c281803f0092 0x15c2033c3e70096 0x2bfc4ed864d004e))) (q (q (w 0x116c39081550c8a 0x201403383610686 0x281402f82cf027a 0x2ea40a181490066) (w 0x136c2818049022e 0xf8c1ac800b0096 0x9e01f83e707d6 0xa340d881ab01e1)) (q (w 0xf8c1f5805f02fa 0x1dc40e389e08093 0xd640248a0900e6 0x544019814f0286) (w 0xd1417980750292 0x1c06c88528093 0xfac1f183450092 0x78066))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(3,22199165592745493541841115267823932260943943508112),(5,253),(6,129),(9,126455515504777),(10,1094477526070567053),(16,432),(18,1080969473349320736),(19,9187573052623451267252),(22,97863179329587),(23,53198934889708114599313542),(24,235859404849174),(25,16309026972),(27,1810632),(28,71333560143779537324466315),(29,1053968769527316494),(30,1490967),(31,9187573038328189452433),(33,1504330933837889550),(34,1581239),(35,767561514447743917806426972198),(38,96719378794449253836382240),(39,8620648075875979903781224093188166),(40,6494033124652630548619),(42,6494033124651959435403),(43,133603347882157),(47,4462655062553335355883543346782352),(48,235852425461774),(53,8670911070331582390429),(54,1053968765232480270),(55,886440332468502436960385040512),(57,11678122127),(58,1491095),(60,792320313167218020417454350351),(61,1080969473349779489),(62,74962293209700666021634190),(72,66497598520821549844570252),(73,132506923163821),(75,75264598474125007254061224),(76,544757696257672149702823518347),(77,1499200),(78,133605830910135),(79,1094498966748487823),(81,4464621020979015458849),(82,1058470169796780170),(83,4237642536536581450522740695042061408007585844),(85,1612415118556930146),(91,579418808948415062281202778248),(92,9003105604188365086901),(93,8117432186925086834721),(98,931007081019862647212843343928),(100,1666460520423514162),(101,9298280512273448853643),(102,66497856892333821558685842),(103,8597025012095827361942),(104,222655064268806),(106,15201202598604196814880),(107,1080930437935333441),(110,5111711971772808855189187672096916),(111,12766200844686458175580),(113,136355549855809),(114,133606367821980),(115,9187347842403231072398),(119,56826155070416369027793036),(123,837739903462031386),(126,10470162465),(127,12886179873),(128,8929061901823173116039),(130,106114483200145),(133,9187347838004177903761),(134,129207784546445),(135,222104838832168),(141,73148719985830682124484655),(144,8892172917275381571719),(145,96218610016391),(146,40047760313751450884016660335352455323),(149,76171181937653912711847968),(154,9187320822455069933703),(155,792352656434204515457015595040),(156,100617193595030),(157,9187523502581048852648),(159,596757829582444373504471400604),(162,66498004475307903537004577),(165,76169189527148972936200224),(169,1135039054674198608),(171,4462575824416703410329549863551118),(172,2596457949037615978382004429406214),(173,102264984453263),(174,330793345272107535696944173561300605075512),(175,138555109056627),(176,594269251908491981723906867217),(177,1040455772025577518),(178,2031705),(182,11807051219845809373232),(185,183634749947918),(191,9187568552324171129008),(193,1121528812863619241),(194,16643530809),(195,136352328237113),(196,8892380088356604084384),(202,188031924330518),(217,16308109326),(219,1819489987075645487),(220,343041183926536317528518335496813043384463),(221,133605831155925),(222,70377133662293),(225,1121502422705201312),(226,188032730578966),(228,1058448728514551943),(229,188024609095735),(230,131951059542065),(236,76171182126805101088407632),(237,100953792458023869313515663),(239,8523229028602338467990),(241,16241295458),(244,11806425149670160793647),(245,133056141721716),(246,2676410689261861663180255370221468386127634446),(248,62129386946608),(250,8855301942176215662624),(251,131948375310384),(255,70375925481542),(256,34456378341592113233592338),(267,8929138465216331677835),(268,7121285484550198501536),(269,70428415436174596618125454),(270,63144820787416098778774548763889852448),(271,297140974715081595626671513649),(275,96722588789153246367678496),(279,15532676456459941634070),(280,4722888963653842198583),(288,1630361895557357615),(295,131955691233424),(297,13356537211081242460207),(299,131954281414705),(306,1612425022148493350),(319,563012083009683515),(334,11806492703664504217632),(370,70730536107033769406750889),(392,1135009371148263485),(393,1058470170803470504),(394,576527280542474295),(395,1135044011537080521),(414,9298212981918739431504),(421,1121515066753458342),(422,16644489273),(434,1121528812594897041),(435,68727597850680),(437,72845455256526777952116878),(451,14564352151),(471,132505177284623),(474,15772475506),(490,14832697501),(495,138553297805468),(502,1441257444344832056),(518,132504104575133),(534,517967839123357718),(545,623996742093032377854448730280),(551,1094445086584299549),(560,9298239982624977420344),(564,69519950035413760782499974),(568,1058458625931321514),(570,1085495065290580110),(576,138554573168781),(580,16644571193),(591,1121529914053157037),(599,101167351849095),(603,128104850071694),(604,132506990280865),(608,8966135554847280685234),(617,6863017558368784269427),(625,9298280541963685331113),(640,8929061901823307538601),(668,6457139636504540332166),(670,188024206712854),(672,222652312666118),(674,224853617901608),(675,3449143),(679,3383424),(682,76171182126845784897667119),(686,11806479192865622065184),(687,222656742391880),(688,11806479192865622130736),(695,4722830383870988599310),(698,136905573728417),(699,3449175),(701,102814874558598),(704,3547447),(710,14020088508102268911676),(715,3547457),(716,8929070911222122463402),(717,195168951697480),(718,70375925669968),(720,224306009833544),(725,3514703),(729,8486326530506415587462),(730,190229135646746),(731,3514711),(734,136352328261805),(737,3514715),(740,134156727894228),(741,129758144512204),(745,1121528813870252205),(749,3383659),(751,3481963),(752,9298240005715527057564),(755,1121499123901980838),(759,3416435),(760,3449203),(765,7674638254518985408648),(769,3449191),(775,576496490458251296),(777,3408000),(778,3440768),(779,3473536),(780,70376462540888),(784,1080969473349263407),(796,7084252354570109820987),(800,1085473624679514269),(814,1080959577744744497),(831,842274846687944858),(847,576524531696025650),(851,6899915548466227757198),(855,576527280542253112),(856,3481959),(858,100617260703894),(859,563016481593032760),(860,576527279736946744),(864,1058448728514674830),(867,1094478076094898346),(868,8523413677836462317741),(869,3506304),(873,562985691509030944),(874,13423141001),(877,9003105606937009922230),(883,3481935),(886,3416379),(887,13208386729564038815782),(889,1085473625619144864),(891,9298240007366338158752),(894,1040432131049119914),(895,3481903),(897,3547439),(900,869290946961080477),(903,3416445),(904,9187573042176412975271),(911,1058448728581857446),(916,3416411),(917,6826106051974229491854),(921,1085494517078286505),(923,1121523862846480534),(927,1044962120432017583),(928,1040432130981970062),(931,133056611278947),(939,129206173802669),(940,1135039063399211180),(941,72846414644858892733243558),(944,9298244509318241452204),(945,76171219020309195453202601),(949,544997684231733304),(950,102816753819802),(951,98967926169768),(954,7505115550093248009750285254524978),(955,8633913992245169733770),(960,1612345298024587311),(969,133604757184693),(972,103915594293390),(976,3416427),(979,1612416766616289350),(982,8855301948225745174700),(986,9150670557827942711496),(987,16711885004),(989,9298280542513307254996),(990,1693423836756607032),(991,1693422187489157176),(992,136904768684149),(994,56524108186546137139044491),(995,9187577558973267247304),(996,1121515066820534441),(997,70375992811562),(998,106115020226720),(1002,16174973137),(1003,1094477526070542490),(1008,1121523315976298665),(1009,954875282531164297),(1010,14564253830),(1011,1094477526070509718),(1013,136905573990569),(1015,196819561537574),(1018,378343605217148934),(1019,127007620407462),(1023,1630371792169033826),(1024,1121528813870252208),(1025,132505110650929),(1026,14027415690),(1028,62871522110316105037914252),(1032,9187577559523492823249),(1035,576493741612023834),(1039,576491542320398358),(1040,133605831123122),(1043,9150666051479267565734),(1044,544755279439118145865691332752),(1045,109413756493959),(1046,1121523865061089449),(1047,136903225057464),(1052,116010826260627),(1054,1040455771018903687),(1055,1121523315976634537),(1057,1121529913046130869),(1061,134702725243034),(1062,1121530463808970968),(1064,1121529911972389045),(1066,106113677533265),(1068,119309965164728),(1071,9298244509318241714317),(1072,851278747542053002),(1074,1121496924475957398),(1075,101167352135815),(1078,1121529914053157077),(1079,378344154905853962),(1081,576496490189815840),(1082,990910679237238929),(1083,129207784259722),(1084,1040432681274703918),(1088,75264635322574957228515506),(1093,576496490458316832),(1098,378343605150040070),(1099,46184522113042),(1102,190223229878298),(1103,1121528813870399688),(1109,66498742345067554189582476),(1110,103915929870504),(1114,9298280542513239957673),(1118,131945757810735),(1119,127008761258150),(1123,129207783997483),(1124,7627097172625338603273428251639856),(1126,1121529912375042229),(1127,1080934286293073968),(1131,1094477526137757862),(1132,8929061901822569136274),(1133,136905572950073),(1136,127558852821209),(1143,11806479192865622130720),(1148,8929070911221921120426),(1150,576524531696156754),(1151,842273746773524627),(1159,8966176069101917806726),(1160,623997044361407791259610415304),(1165,1121529911972421813),(1167,53199119357155448965939336),(1168,1094477526070321287),(1173,133605830910133),(1175,9187564044322335940742),(1176,1044959371249377344),(1183,9298276040561604960416),(1188,188024206589974),(1189,188024206590022),(1191,8965964399368870273158),(1198,190223229730842),(1202,133049497845858),(1203,7674696810111240904840),(1214,14228791441),(1216,72846451542859436610936974),(1217,72846377854976078946623630),(1218,1085463729074946190),(1219,14564352146),(1222,842273747645841542),(1225,8117414157133615882380),(1226,8597119583838905966732),(1228,576496490189807633),(1230,1040428282691272873),(1233,9187523493234663153830),(1234,129758144512209),(1237,124258908258418),(1238,1085470876840091821),(1241,1040432681274695830),(1242,1121496924341788841),(1243,127558852821201),(1245,1666395641519497271),(1247,8892389095555858817184),(1248,576487143736950822),(1256,10469466139),(1258,106115221495953),(1261,9664061455),(1262,105560699969583),(1263,183625354706958),(1266,544750442702745451429784289418),(1269,1085496717980688557),(1271,12323506031599903391758),(1273,106115422871725),(1275,6936818043812968784040),(1279,102816283992218),(1280,842273747646120104),(1283,235850747658262),(1285,563013732679901244),(1288,6862977020473640075402),(1297,1058470169796796554),(1299,1058470170803527855),(1302,131957099831405),(1303,623994626140594960057253593254),(1304,3506368),(1305,96768768532615),(1309,8486150862627385032720),(1314,134702725259445),(1316,842273747243294867),(1322,1121528814205984944),(1323,70375925481486),(1324,923324245609709713),(1325,1121502422705234089),(1331,1094477526137757831),(1332,6899911046515666509959),(1338,6899915548465623580718),(1345,8523238036351483216022),(1351,16309346410),(1352,15503081578),(1353,1666460512705896498),(1356,136901614297260),(1366,1099011913835569335),(1370,1121523314097250473),(1372,563009333223759931),(1374,127008760971407),(1375,824255500577259655),(1377,9187573052624927580329),(1380,1396207697397170198),(1381,1121529914053157073),(1384,1121529912375124149),(1386,1053939631262097546),(1389,190231753867290),(1390,4612194960923368480800),(1392,1396182408629633046),(1394,869298094256513184),(1397,129206173704365),(1398,1121499123834757255),(1399,70375657111574),(1403,103916131229862),(1404,9298240005715526909999),(1407,11142914389993918423082),(1409,3288653839),(1410,1121528812326625449),(1412,1058458625931436205),(1414,9298240006267967512748),(1417,824254950418858126),(1421,3408064),(1422,1121528811319795872),(1423,810745250981314593),(1425,1121528813870317752),(1429,62870525914072482363588744),(1431,134702188298408),(1432,12483518599),(1433,15975961310911032279054),(1436,127008761127081),(1438,103916399558813),(1439,126456320024634),(1440,203417369460786),(1443,1884231),(1456,6936818038314068230282),(1458,9298212957725321977899),(1459,1058470170803527819),(1471,1504264404861067278),(1472,11142698173774585741350),(1477,9150449852305317871766),(1478,39881059090166605439738300584648867976),(1484,616566985868164852638690050230),(1491,1080932637227057211),(1492,1121515067424448672),(1493,1121502421832769696),(1501,14027415695),(1503,8965964399369407144070),(1504,1630441619681263714),(1507,864761501226237984),(1509,13577884581334226894896),(1512,1917003),(1514,6899906536868590977174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2047656 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x10c03189db14e9 0xdbc3fb86cb0b56 0x20b43b084db000e 0x5440a181490fd6) (w 0xfac1ac81171752 0x2c013803f07ce 0x93c4554007801a 0x27400a84011596)) (q (w 0xfac1f1803304ea 0x15c0888027007e 0x12d42844015800e 0x233a024c3e702ba) (w 0x6d41be80490842 0x864175824f0422 0x15c00a80450de6 0x92c1f58359000e))) (q (q (w 0x1e0068027007e 0xb0c17581931155 0x39c03181b2802b 0x1f5400a8af90c8a) (w 0x2c1f583e306b2 0x21b420086da802b 0x11400a824f09b6 0x560038027007e)) (q (w 0x334063829b01ed 0x7cc107838d01ba 0x21b420088210976 0xfac1f1824f09b6) (w 0x1c0058027007e 0x44400a82750066 0x40c0b04049801a 0x192c32b861f0c92)))) (q (q (q (w 0x5402487d50c9e 0x2c013803f06b2 0x136c02f4015800e 0x2ea43f58033059e) (w 0xfc0038015022e 0xf9c1f583e30016 0x1b2c4ed8060800f 0x2694364864f0c8a)) (q (w 0x118200ac00d06b2 0x11c43ab816b1156 0xd1408b8015080a 0x9d41b783430672) (w 0x13bc0a887d50f8e 0xf9c1f583e30f76 0x1c00583170496 0x3d405480e0802b))) (q (q (w 0x1e640ab8169031a 0x10c1d786450436 0xfac1f1835903b6 0x4fc2d5849b0222) (w 0x126c201817f0d96 0xf9c284884d1022 0x44400a824f000e 0xebc3224027801a)) (q (w 0x16ac0ed804308ea 0x100c08883590d96 0x269201fc00d000e 0x1c201803f08d6) (w 0x1261fa81e2807f 0x1314281803f136e 0x541278007004e 0x2c0a5864a804f))))) (q (q (q (q (w 0xe5c41480fd001a 0x9c16781170fd6 0xfac1f1801505ee 0x56005824b07ce) (w 0x8c004821716cd 0x13140248b99060e 0x712013c0750fd6 0x9c0028309083a)) (q (w 0x138c03986150aee 0x1eec01e824f145e 0x50c0a4814f105a 0xc5c1f3811102a2) (w 0x3400a800b000e 0x26dc0928404804f 0x27fc47f85b3125e 0x141058a490612))) (q (q (w 0xfe1b0800b062e 0x227c52a846b0809 0x27ac2d580428097 0x276c02584030d96) (w 0xae44554043801a 0xdbc1a284610097 0xc5c1f583e3049e 0xe5c4f2405f8016)) (q (w 0xa5c14985090196 0x1dbc0c981910936 0x17c01f80430faa 0xfac1f183590c8a) (w 0xfe005831707ce 0x26140d687c500e1 0x10e0b3812103a6 0x4bc3a084051579)))) (q (q (q (w 0xdbc48883391612 0xf9c0b38043049e 0x45c01f800b062e 0x92c00a802704ea) (w 0x2b942cc4015800e 0x70a013c045055e 0x8bc324403f8316 0x9c00686150c8e)) (q (w 0xf41f586530496 0x45c0038015008a 0xfac1f380151752 0x20145dd8054802b) (w 0x2c07385e08087 0x18c5e8835280ab 0x16ac021845b00aa 0xfc0f081050d96))) (q (q (w 0x2ea437b8117004e 0x1c1f383eb06b2 0x3400a836d0016 0x10840f68650804f) (w 0x76c37e89b70c8a 0x9d412583590b56 0xd8c005847b0222 0x62c0c8829b06da)) (q (w 0x34365403f80c6 0x236415c846080ab 0x1e6400286d50022 0x15401f802f010a) (w 0xfac00581970322 0x101408882750496 0x2afc29c403f86da 0x6341498af880bf)))))) (q (q (q (q (q (w 0x1b5411e8085123e 0xfac02f864506da 0xa3c59840618016 0x67401780110492) (w 0xf8c02c891f01ea 0x184230811107d6 0x11ec12583eb00be 0xbe1b683630016)) (q (w 0xcf202fc00b08c1 0x2c02f81670d92 0x20f43e3405f880a 0x56c14783970012) (w 0x22ac4c980f501f2 0x1fc01c819d00be 0xfac1f18359005e 0x44413a824b07ce))) (q (q (w 0xdb41b1847b080a 0xc5c00a8027007e 0x7da017c0070016 0x3e41cb85090842) (w 0xf9c1f183591156 0x20c0e8846107d6 0x92c01f802f036a 0xdb40058007062e)) (q (w 0x4aa017c027002a 0x6440358645163e 0x4441b6800b03a2 0xfe12584608073) (w 0x7cc58d85ef1681 0x144070816f0526 0xfc02c899301ea 0xdb432983e30016)))) (q (q (q (w 0x10c18983f50eae 0x92c00380270072 0x54088802f07d6 0xfc0b586fc807f) (w 0xe402183130806 0xfac0888275005e 0x9c00a80070496 0x18542bb81c4802b)) (q (w 0x131401e8049107e 0x45c0a887eb105a 0x341f38007002a 0x2840118008800f) (w 0x104c029807f0102 0x12fc07c80f3082a 0xfac1f18033097a 0x16441f686568013))) (q (q (w 0xdfc05080f30a9e 0x1f1c004897d0732 0xfac1f1800b06da 0x8ac11082710496) (w 0xc6413480750452 0xf9c003822d0a12 0x95c0f84009801a 0x108413883590ca2)) (q (w 0xf9c003822d0a12 0x11a432240158012 0xcc1bf811b000a 0x1f5424d88290732) (w 0x541b0884d1022 0x8a413485090012 0x454138822d0456 0xf9c1f180070226))))) (q (q (q (q (w 0x55c322400787d6 0xfac1f18063075e 0x136c1cb817f00da 0x14341ac87d509d2) (w 0x126c21c84951646 0x3400383e70a1e 0xcc0bf813e8013 0x10e424a8b230012)) (q (w 0xfac287849b05da 0x1c28687d509d2 0x2b4066400987ce 0x28b432b4015859e) (w 0xd64246845f134a 0xf9c003850f0842 0x2c2a785e30012 0x7ac0048651001a))) (q (q (w 0xf9c003850d098a 0x27740f84023801a 0x9e21086450ca2 0xbb45d488ad05d1) (w 0x143401184dd07d6 0x22aa017c3e7000e 0xdba01cc1930322 0x6e201fc05d00b2)) (q (w 0x6bc20a809f12fa 0x12c0c58027035a 0x45c01c803f1156 0xf8c1ac800b0882) (w 0x24417850f07d6 0x1c28684db09ba 0x8c017803307ce 0x1854301806e8047)))) (q (q (q (w 0x10cc00581110eb2 0xf9c003850f0046 0x1b4a003c00d0012 0x2c32b8649039a) (w 0x40c30f40098c96 0x24013c64b0047 0x1ffc54740098faa 0x195432b86510156)) (q (w 0x185c30185df005f 0x1f542e483f50c2a 0xfac0038009127e 0x8c201fc00d0016) (w 0x57c324864706ee 0x24022803f0ca6 0x26006800b000e 0x19341d782fb02c5))) (q (q (w 0x193c3a38a5703fe 0xa8428b845f134a 0x191c1fa80450c96 0x129c0af89bb12ca) (w 0x153c303865706b2 0x2c00386150be2 0x8c369403f801a 0xeec1a84043836a)) (q (w 0x4bc40b8ab9168e 0x1f40d8815508be 0x192c1508043035e 0x19140318657008a) (w 0xfc3298173075e 0x1c36585ab0c92 0x2c004824f06b2 0x1e44774043801a))))))) (q (q (q (q (q (q (w 0x3432581870542 0xbb43e6872a8093 0x10c024840d03ba 0x18cc03183af0c8a) (w 0xfc329844f02e6 0x153c36585910b56 0x2412783eb06b2 0x192430f800b0cae)) (q (w 0x1d82004c00d000e 0x1bcc4df81dd0312 0x1d5c0b788f8807f 0x16ac1a84043822a) (w 0x3454786cb168e 0x1941e780008093 0xd4c4ae83bf00d2 0x1a7c2d585c303fa))) (q (q (w 0x57c00683770d96 0x9ec1ac80490ca6 0x111c0058657000e 0xebc2b7864c8003) (w 0x12543228155136e 0x2694513845d161a 0x10c0af896507ea 0x191c00580070ca6)) (q (w 0xfd40174043801a 0x276c3228981144e 0x16ac2ef89df00c6 0x1b2c30b864d0c06) (w 0xc8c0218a8f0c2a 0x241ac84470002 0x191c005861f000e 0xfd44db4001801a)))) (q (q (q (w 0x19440a987ff0842 0x10e005865706b2 0x107c2108119008d 0xbec30a8547136e) (w 0x4c44a74047801a 0x260c019841d167a 0xfc3998047080a 0x276c3228043069a)) (q (w 0x193417d835300c6 0x16740ff85ab0bbe 0x193c5e886cb0c2e 0x2c32a86470002) (w 0x1c00483eb06b2 0x144c2254001801a 0x222c19383f50bbe 0x2a3c04e86170d5e))) (q (q (w 0xfe00680450c96 0x26642008591026d 0x194c04e803f0a9e 0x61401183b306ce) (w 0x2c30f86570caa 0x400680450c96 0x28b2000c0070012 0x41b6845f134a)) (q (w 0x24c2004c00b0cae 0x13e40c280450842 0x1ef432383f50742 0xddc18a89650766) (w 0x17fc32a865302be 0x1c30a85770a9e 0x99201fc00d0016 0x12345818421136e))))) (q (q (q (q (w 0x5cc1fa80090922 0x16ac2ef803f005e 0x1b2c30b85e30c06 0x2c328854f0c2a) (w 0x41b6800706b2 0x131c47e4001801a 0xd4a003c00d06ee 0x8143294009912e)) (q (w 0xfe1048652805f 0x194a021c4dd0ca5 0x129c2024047897e 0x12e25a86528093) (w 0xb5a028c00d05b9 0x3428c405d801a 0x186106865280bf 0x194a032c4db0ca5))) (q (q (w 0x1c443294067841e 0x1ae253840280d3 0x207a036c4a70f75 0x1f9c329406f801a) (w 0x1d6428865280e3 0x1aba03cc00d0a9d 0x3430a407d801a 0x206006861280ff)) (q (w 0x194a041c00d0c2d 0x3430c4095919a 0x2860dd8652813f 0x2362054c00d0539) (w 0x299c32940ab894e 0x3663638652815b 0x22d206ec8d70ca5 0x2ab432940e1894e)))) (q (q (q (w 0x3c648d865281cf 0x194a07ac00d0c1d 0x2b0c32940f79086 0x3f600689c081f3) (w 0x1dd2081c00d102d 0x3435c411b894e 0x4964a786528243 0x113a095cbbf0ca5)) (q (w 0x194a097c653001a 0x129c28041318fae 0x4f64878652826f 0x194a09fc00d10e5) (w 0x344cc414b95a2 0x55e495865282a7 0x194a0adc00d15dd 0x130432940b98172))) (q (q (w 0x58600687ca82bb 0x2b6a0b1c7930ca5 0x3451d4167894e 0x5ae24f865282d3) (w 0x1a7a0b8c00d1795 0x24843294177801a 0x5fe129865282f3 0x2f1a0c3c00d1115)) (q (w 0x5cc3294189801a 0x406253810082e7 0x562062c00d0189 0x2743294159801a) (w 0x62e00681bc813b 0x194a006c00d0439 0x3943294097812e 0xce019865281cb)))))) (q (q (q (q (q (w 0x90a02bc0570ca5 0x454089822d165e 0x666011813e831b 0x181a0cec1110ec5) (w 0x1ca404041a180f2 0x6be1b883c50357 0x17a0d9c251030d 0x1e42c841b9898a)) (q (w 0x25242bb807e8377 0x70e0f98046837b 0x61a0e2c1490f91 0xddc0bb41c78542) (w 0x73e3588082839b 0x45a0e1c4c50385 0x2d40de41d3896e 0x26740ba804883b7))) (q (q (w 0x2af20eec1491672 0x6b40d881750092 0x6b6503805482eb 0x1b202ec1bb00b9) (w 0x1a0a0ddc2f50862 0x22720f0c3110c72 0x6842c641e3879e 0x784188866c8343)) (q (w 0x79605a8ae083c3 0x87a0cec19d0885 0x6840c380f5070a 0x241aa40f59416) (w 0x108420e864c8013 0x48408c82fb0812 0x160412c81e50396 0x59402a85b70042)))) (q (q (q (w 0x31c0d741a189e6 0x3c40d58166835f 0x6ae0638bd1035e 0x4541348a690bcd) (w 0x10c409d4135826a 0x6f426288da835f 0x7ba0bbc17700de 0x61a0e5c8090322)) (q (w 0x53c042809b0046 0x2b408b824b0292 0xad415c857b02f2 0x36414d80e901d6) (w 0x27bc1af81688047 0xbf43fa8009083a 0xde41b982fb0602 0x15dc37383a3074a))) (q (q (w 0xf44ed807f0106 0xea40a0814d0c8a 0x2ea417681e71756 0x3ec0228273163a) (w 0x191c128805c8013 0x22ac14d82cf0bce 0x44432587b700b6 0x5240a081b5004e)) (q (w 0x44c0e283b707c2 0x1da042c00b01f6 0x234047801b00a6 0xf543f1843d0642) (w 0x1fac1f9806507b2 0x26452c40538002 0x22c01480770082 0xedc3db805b011e))))) (q (q (q (q (w 0x9c042805307c2 0x2407d80010066 0x1060ad864c8053 0x1f9455a89b5007a) (w 0xea401381d70246 0xb92029c0290012 0x3b407c87e1024a 0x10f4190808f0616)) (q (w 0xf641ea81230fc6 0xcc1f981c5004e 0x19408980fb0002 0x2401480530fd6) (w 0x2bc123803c8013 0x14e12b81708053 0x10f41ea83f3020e 0xcc000850f0842))) (q (q (w 0x6b2032c0790bc6 0x7cc4d58371168e 0x9bc01e8647046e 0x1fc2a384010496) (w 0x19c04e801480ef 0x44c057803d0d6a 0x56019800b0222 0x2841f483e10082)) (q (w 0x100403b80650752 0x2043d08bc080cf 0x4a44d1841c80ef 0x1da042c43304de) (w 0x194470808b87ea 0x196219800b09c6 0x19459c83f51781 0x138c03380810f42)))) (q (q (q (w 0x21540ec40658016 0x143c26284210ca2 0xbb408483e90aea 0x2c271806504e6) (w 0x56c2aa864480cb 0x2c03381e71756 0xfa41d481410052 0x1940a4814d0a1e)) (q (w 0x19c045841a80cf 0x1940a681410016 0x22ac14d818880cf 0x19c58e885f0066) (w 0x143c1f483e1076e 0x1940da8149029a 0x400580090226 0x19e5a383a480cb))) (q (q (w 0xa428783a90081 0xed40a08149029a 0x2340fa408b80ca 0xc84185801b0362) (w 0x143c1258143029e 0x60c1f983d5087a 0xea403340998002 0x19e03f85770132)) (q (w 0xf841db804b0029 0xa40a380690a16 0x2bc01e886504de 0x22c019811100ce) (w 0x560048065076a 0x1e42f1842100a5 0x143c12580248053 0xfa408381830052)))))))) (q (q (q (q (q (q (q (w 0x240198001002a 0x19445bf861e8013 0x276c04186e70c9a 0xb44034871e802b) (w 0x2eac52d810907d2 0x2c088811303aa 0x2c1400a402984e6 0x9cc4ea80290c8a)) (q (w 0x403283b50012 0xa612881c68013 0x179a025cb3d0255 0x14e137882d028e) (w 0x1ba011c0230261 0xe2032c07d0386 0x4cc0554039822a 0x195c0df86d280cf))) (q (q (w 0x1a6322861f0c92 0x1d41348839130d 0x73c3774075812a 0x26614d81868117) (w 0x17fc15088c90ce9 0x28603c805d0bc6 0x3ba056c0270049 0x3a602c810712ce)) (q (w 0x4fc0da875b0159 0x3a403980270c96 0xd7c30f40ad8002 0x2b2012c02500f6) (w 0x884125800f1662 0x2ac01984af0492 0x11400280170032 0x16ac012817280f7)))) (q (q (q (w 0x1cc049802580aa 0x2cc4000807b01d2 0x884125800f00c6 0x2ac01984af0492) (w 0x11400280170032 0x108c0508b64801f 0x70432a864d034a 0x1204196845b0076)) (q (w 0x19140bd80ef00b6 0x19440128123020e 0x107425180830dfe 0xb3c0a481510012) (w 0x884019800f022e 0x12bc12480ab0496 0x18c00c801b002e 0x40028003008a))) (q (q (w 0x192a007cb310016 0xed200dc04501c6 0x209c3bb83f5000e 0x19140c281e8800f) (w 0xa8403c80070b22 0x195c32486550ca2 0xc00d81330136 0x1582003c00f0016)) (q (w 0x5940c281211006 0x6e32a80790b22 0x402286570c96 0x1e32480070016) (w 0x45c07480270099 0x193420784210e6e 0x40028657168e 0x1e42c880071662))))) (q (q (q (q (w 0x46409380830d62 0x40a012c00b008a 0x27440358167118e 0x170c001803303c2) (w 0x2c0228a310c92 0x192400980248077 0x9a012c6450076 0x23bc32880fb06d6)) (q (w 0x13632b82a103d2 0x92c1378269022e 0x192401d8025048e 0x11432280790b22) (w 0x1c007800b0002 0x9240178116804b 0x4b45088b130202 0x13432440638006))) (q (q (w 0x92c54c80790b22 0x4cc03382470066 0x1140318645004a 0x3c0058001000a) (w 0x30c0de4025800e 0x195c0bf816d0da6 0x177c32486510382 0x191403c80830b22)) (q (w 0xfd4057800b008a 0x7c20e842b083e 0x1360038025003a 0x219c1d481f30859) (w 0x74c1da8a990696 0xfd402687771422 0x3c001841f083a 0x7400f80af000e)))) (q (q (q (w 0x7840c4404d804a 0xf8411280cd0176 0x9a41a5857510ce 0x140228af7031a) (w 0x18e0038b310016 0x18c08b81370011 0xc5088a33036a 0x3e00e8007001e)) (q (w 0x45c004826f09a5 0x8940794063800e 0xd2c2ba886707c2 0x2cc457b818d04d2) (w 0x9c0344007800e 0xec003806301d2 0x4400e804d001e 0x40028045004a))) (q (q (w 0x3ba003cb310016 0x3a402c802b0396 0x3e08a8005020e 0x1e02280070c95) (w 0x2caa012c15f0399 0x195430f8135020e 0x5c3df815307da 0x90c124824b0022)) (q (w 0x4cc0038001008a 0x1644005809b0cae 0x187a015c0790bfe 0xfb41ea850710ea) (w 0x92c45f841b02a6 0x9425985e707ea 0x16442f8802b03e6 0x4022807900fe)))))) (q (q (q (q (q (w 0x195c1bb8133000e 0x107a012c00b0136 0x20ac015c1c90092 0xaa01dc1331366) (w 0x16d200fc133003e 0x31c02a8aeb0b86 0x64455e82970092 0x80c50086a70ede)) (q (w 0xec0ee801f0492 0x1c012864502ea 0x2f44228401f8266 0x1442c885db0c9e) (w 0x2e41c383f301f6 0x6d457b818d008e 0x26c0008a330d4e 0x1c41da817900c2))) (q (q (w 0xfd409980dd0496 0x1c0118155013a 0x96022801f0066 0x16f4400865d0331) (w 0x940be8ad5016e 0xed401180110496 0x1c406e81790066 0x114099809b003e)) (q (w 0x7e00380010006 0x9602a85b70329 0x92015c401013a 0xdf40234025815e) (w 0x1dbc3da818d05ea 0x402287ad0292 0x276c59980208077 0x4d401d84a10bf6)))) (q (q (q (w 0x8c0aa816f08a6 0x374030809d0066 0x7400b802b004a 0x1402280af0022) (w 0x7c0cf80070002 0x2e0425086508023 0x8407e8703036a 0x464200815508a6)) (q (w 0x1c404e80330046 0x7c0038001008a 0x645c640178022 0x760228013024e) (w 0x53c047810708c1 0x92412587ad1402 0x1ed457f801d048e 0x1142e582f3021a))) (q (q (w 0x67c00380010016 0x55401087030022 0x7c00b806b10ee 0x41c077401d8006) (w 0x128c2308aff0902 0x2804430828f0272 0x924067824b0406 0x140018045048e)) (q (w 0x67c00380010016 0x55401087030022 0x6d42fd89da8047 0x19fc0d181a901b6) (w 0x4640098a690032 0x21dc0aa801d0046 0x1c00080050006 0x84381806b033e))))) (q (q (q (q (w 0x46a00ec01f002e 0x7cc125819d018a 0x4e409386b5048e 0xc00e817d17aa) (w 0x440cf80070016 0x1fc2f880790bfe 0x2e2c00ec017003e 0x21a011c011008a)) (q (w 0xa5c4ed80db020e 0x2b540c88193034e 0x40028003036a 0x84381819f000e) (w 0x17ec0cb8b60804b 0x5544ed802b8112 0x1400181a3034e 0x8438180070002))) (q (q (w 0x22f40cd84b88077 0x276c3258089011a 0xc01540498002 0x160038001000a) (w 0x128c210808b0c9d 0x6a40aa80050c42 0x64012803b0092 0x193401181190026)) (q (w 0x1c0c0cf8001008a 0x7400f80170042 0x1c001801d014a 0x7600f801700d6) (w 0xc0098019016d 0xa3c00784608047 0x8c12382490496 0x2b540c784a115fe)))) (q (q (q (w 0x4005804502aa 0x843818011033e 0x7409a80a515da 0x1c00f801700d6) (w 0x17c4064400f8006 0x4412481f300fe 0x1ac00e8135014a 0xc003801f002e)) (q (w 0x128c21087ee8023 0x9401d80050c42 0x4408c80130032 0x4d4052864d001e) (w 0x1ac04186b1003a 0xc022819f002e 0x1600f80070002 0x2bc12481f31525))) (q (q (w 0x14322812d0a7a 0x17c402a85b70c9a 0x7c200809d00fe 0x1ac0bc400f800e) (w 0x4b40078a230d82 0x1c00f80050c8a 0xd414240038006 0x77c4d940058506)) (q (w 0x3e06389fe800f 0x460da81b710f1 0x4e01f8043008d 0x11a00bc1050215) (w 0x296200cc22d0442 0x1b200ec05b0122 0x143200fc50909d2 0x2632011c269148a))))))) (q (q (q (q (q (q (w 0xf2c2d040258196 0x97c12d800d0a8a 0x1e40c385910c0e 0xd61fa87a68057) (w 0x194201dc219022d 0x192421582a1044e 0x8c32b864b032a 0x14345978245015e)) (q (w 0x44c08a801f04d2 0x1140b2800b0752 0x1e42c880550b6e 0x6542af8010803f) (w 0x3412580c10796 0x192436988ef0152 0x2c1d486570c96 0x1542db804502ca))) (q (q (w 0xec403c86070b22 0x2cf4149400d875a 0x59c0f1816f0c66 0x45c01289ff018e) (w 0x7c00680530cae 0xc0b2800b0752 0x5da006c0550b86 0x1924323837703f6)) (q (w 0x7e006803d02ca 0x8e3b6884b0a19 0x5dc18081fd1129 0x191c1bb895d035a) (w 0x192a01fc0550b86 0x45c14d80e10366 0x5dc0f989ff052a 0x8c323819506ee)))) (q (q (q (w 0xeb400f803f018e 0xf40b2800b0752 0x3600680550b6e 0x2fc0ca81bb006d) (w 0x407d83f30016 0x3402a85b70752 0x604015400d82ca 0x25432581170542)) (q (w 0x2c32b8009008a 0xf2c2cd401f8c92 0x19445e0827f07f6 0x101c04b83b51522) (w 0x5432240238cae 0x45c00b86410e12 0xa4325814b0212 0x4bc3d086330046))) (q (q (w 0x192400f86470102 0x2c00083a90cae 0x59400483ad0762 0x15ec4ff4015801a) (w 0x2540308033022e 0x5e00480450006 0x157c02b83cb01bd 0x5540ab85cf022e)) (q (w 0x2f040b083f507f6 0x25c1da8a91145a 0x195c0048001080e 0x7cc016401f8016) (w 0x4743c0823b0057 0x4ec2108170805b 0x27cc4d681b503a2 0x15c016864513ee))))) (q (q (q (q (w 0x6b41b880f1022e 0x180c00f864d168e 0x170c2f187a10b02 0x1e4040802100fe) (w 0x5c01e864700aa 0x241d883ad002a 0x5600683a902ca 0x12143268b47009d)) (q (w 0x1743278a91090e 0x194413f80831572 0x9c08b82a106ca 0xf1c02280950c96) (w 0x59400680090186 0xbd4324800b0cae 0x5407d83f3006e 0x6e2016c3a90002))) (q (q (w 0xdc41e1804704fa 0x2d1c08f81ad0fea 0x160401182390c9a 0x7e42e186070f42) (w 0x1e4040802103e6 0xb4323806f00aa 0xf1c00586570c92 0xea400080fb07e6)) (q (w 0xeb41d880c3017e 0x340b28009002a 0xb60a5803a8047 0x4ec3268b470069) (w 0x2cf4016801f02ba 0x7cc2e187a10c06 0x154040807f07be 0x5c323803700de)))) (q (q (q (w 0xeb40b280090046 0x2c05f80c30762 0x5407d83f3001a 0x2522006c3a90002) (w 0x5602a85b7007a 0x106432283f50481 0xc403240178e7e 0x8e12c801f80aa)) (q (w 0x61435b402d8caa 0x191c02286570c96 0xc6006800b0caa 0x198a01ac15b0cf1) (w 0x23bc59f403782b6 0x16dc2c88657074a 0x2c006805500f2 0x26409e403b84c6))) (q (q (w 0x98c01980030076 0x341da8045006a 0xd61da800d006e 0x1e432580d501ad) (w 0xd401e864d008a 0x401883b50caa 0x340ed8031801a 0x3401880b5005a)) (q (w 0x560228014805b 0x195c0de80bd0d6d 0xc632a800b001a 0x6c09c804b0c91) (w 0x1dac21086510946 0x2f4326864b0242 0x3fc32b8041015e 0x195400080450006)))))) (q (q (q (q (q (w 0x2c0168031076a 0x340204035801a 0x8c3234037807a 0xc432a8035007a) (w 0x1ada011c00d005a 0x195432b864b04c6 0x56006800b002a 0x192200fc01f0c8d)) (q (w 0xbec1b8801701ce 0x108426283a50746 0x48403e85b70f42 0x7c32780550102) (w 0x195400a80410912 0x192200bc00d0046 0x61c477829b0256 0x7e03c8591007a))) (q (q (w 0x2ae405183cb014d 0xa8400d8a2d0ca2 0x1644327818b0002 0x134403c86070bc6) (w 0xc131801f00fa 0x5c32b864b007a 0x54006865501ca 0x12a00dc00b0046)) (q (w 0x6c32480610d6a 0x5c057803d0006 0x5600a802301ca 0x5402281a10c8d) (w 0xbc44040158caa 0x2a6408b804301ee 0x194456e8648802f 0x2a6421586451506)))) (q (q (q (w 0xf432b8737000e 0x340de800b015e 0x2572003c115002a 0x92c008815901a2) (w 0x2c401e80b305fa 0x252c05488ef0aba 0xddc0de800b0cae 0x1e42db85c30b22)) (q (w 0x101c006864900aa 0x45c007895c8023 0xc0428159004a 0xf4059865705fa) (w 0x16dc2e183a10162 0x1541bb81bd0016 0x3e2038015001a 0x1e32580070022))) (q (q (w 0x1c008c09f0c99 0x6ac14a4007801a 0x1bc14d864903e6 0xf412881b30052) (w 0x195c00a80750c8e 0x944037401b8016 0xa4c323803d03e6 0xa840aa864901b2)) (q (w 0x28b407a81610536 0x6c08b816b0ca2 0x2a44325800b0cae 0x1c00484f3076a) (w 0x142a0401b802a 0x2a412f810f0402 0x7c2c886ed0542 0x20432480b10166))))) (q (q (q (q (w 0x195c025815b00f2 0x193400580330006 0x8cc00d800d0c96 0x2403a81170302) (w 0xda002c007002a 0x1922002c0050036 0x1edc069801d001e 0xf2c1e483f310de)) (q (w 0x25741df80c7078e 0x195c4a582fd02b2 0x400587290aee 0x20403f80b10166) (w 0xddc0de80ff004e 0x101c07d8015001a 0xf840a24007800a 0x4c023850d044a))) (q (q (w 0xdc4078801902c6 0xf403f85770746 0x3408b80170086 0x2022007c0150012) (w 0xfcc1dc83b70072 0x2e9c324401380b2 0x24001804b1522 0x6bc1e3800b0cae)) (q (w 0x174c00983e107aa 0x3fc0138001001e 0x1c004800501f6 0x1f0402f4007802a) (w 0x6d41e383e1132a 0x5b402c80130542 0x1c3c2cb81170c92 0x8400480750096)))) (q (q (q (w 0x2f432580110102 0x3fc01380030082 0x400580370cae 0x1407d8015001a) (w 0x340de4001800e 0x58c42c4003807a 0x107a002c14b04e2 0x1dc1fa802b1592)) (q (w 0x1408b816b0c8e 0xe941d182fb06e2 0x8403f85810aee 0xf4005800d076a) (w 0x160048001008a 0x1400080450005 0x40228037002a 0x0))) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  intro h15 h31 h55 h59 h61 h76 h79 h95 h97 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have u109 := (R u127 (R u112 (R u111 Z2411 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2414 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2416 111) 112) 127)
  have u39 := (R (R (R Z3969 u15 15) u79 79) u103 103)
  have u43 := (R (R (R Z3970 u15 15) u79 79) u107 107)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have good : Claims4 f s2047656 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1259 u17 17),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3860⟩,⟨Z392,Z1464,(R Z2805 u114 114),Z4077⟩,⟨Z791,(R u43 (R u39 Z1764 39) 43),Z3111,Z791⟩,⟨Z1076,Z2117,Z3579,Z1076⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1316 82),Z2647,Z3900⟩,⟨(R u65 Z450 65),Z1504,(R (R Z2909 u119 119) u128 128),Z4167⟩,⟨Z948,Z1850,Z3222,Z948⟩,⟨Z1135,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3641,Z1135⟩⟩,⟨⟨(R u65 Z231 65),Z1381,(R Z2696 u114 114),Z3959⟩,⟨(R u12 Z575 12),Z1539,(R Z2962 u123 123),(R u12 Z575 12)⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),Z3325,(R u82 Z997 82)⟩,⟨Z1191,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3738,Z1191⟩⟩,⟨⟨(R Z298 u66 66),Z1412,Z2755,Z4035⟩,⟨(R (R Z670 u79 79) u109 109),Z1644,Z2998,(R (R Z670 u79 79) u109 109)⟩,⟨Z1043,(R u112 Z2051 112),Z3495,Z1043⟩,⟨Z1222,(R u112 (R u111 Z2462 111) 112),Z3823,Z1222⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1271,Z2604,Z3874⟩,⟨Z402,(R (R Z1473 u31 31) u61 61),Z2876,Z4155⟩,⟨(R u112 Z819 112),(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R Z3118 u123 123) u128 128),(R u112 Z819 112)⟩,⟨(R u82 Z1103 82),(R u98 Z2148 98),Z3594,(R u82 Z1103 82)⟩⟩,⟨⟨Z173,(R u82 Z1325 82),Z2665,Z3912⟩,⟨Z492,Z1519,Z2922,Z492⟩,⟨Z952,(R u45 (R u39 Z1867 39) 45),(R (R Z3226 u125 125) u128 128),Z952⟩,⟨(R (R Z1155 u31 31) u55 55),Z2223,Z3684,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1393 u95 95) u123 123),Z2710,(R (R Z3965 u15 15) u79 79)⟩,⟨Z624,Z1545,Z2968,Z624⟩,⟨(R u82 Z1007 82),(R u98 Z1950 98),Z3335,(R u82 Z1007 82)⟩,⟨Z1199,(R u45 Z2335 45),Z3756,Z1199⟩⟩,⟨⟨(R u39 Z307 39),Z1424,Z2782,Z4048⟩,⟨Z700,(R (R Z1655 u95 95) u128 128),Z3007,Z700⟩,⟨Z1052,(R u112 Z2055 112),Z3536,Z1052⟩,⟨Z1226,(R u112 (R u111 Z2468 111) 112),Z3829,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1280,(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨Z406,(R Z1494 u95 95),(R Z2883 u55 55),Z4159⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),Z3177,(R u82 Z906 82)⟩,⟨(R u82 Z1113 82),(R u98 Z2157 98),Z3614,(R u82 Z1113 82)⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R u82 Z1332 82),Z2681,Z3917⟩,⟨(R u43 (R u12 Z516 12) 43),Z1529,(R (R Z2935 u59 59) u61 61),(R u43 (R u12 Z516 12) 43)⟩,⟨Z962,Z1905,(R u63 Z3266 63),Z962⟩,⟨(R (R Z1180 u95 95) u119 119),(R u43 (R u12 Z2232 12) 43),Z3718,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z262,(R u12 Z1400 12),(R (R Z2726 u55 55) u61 61),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u45 Z637 45),Z1551,Z2978,(R u45 Z637 45)⟩,⟨(R u82 Z1011 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3349,(R u82 Z1011 82)⟩,⟨Z1211,(R Z2355 u48 48),Z3784,Z1211⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1433,Z2789,Z4060⟩,⟨Z719,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3017 u114 114),Z719⟩,⟨Z1059,Z2064,Z3542,Z1059⟩,⟨Z1231,(R u112 Z2479 112),Z3837,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1286 u81 81),(R (R Z2641 u119 119) u123 123),Z3885⟩,⟨(R u65 Z443 65),(R (R Z1499 u95 95) u125 125),Z2901,Z4163⟩,⟨Z917,(R u98 Z1837 98),(R Z3200 u61 61),Z917⟩,⟨(R u82 Z1120 82),Z2166,Z3620,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1366 u31 31) u59 59),Z2691,Z3946⟩,⟨(R (R (R Z561 u76 76) u79 79) u107 107),Z1534,Z2958,(R (R (R Z561 u76 76) u79 79) u107 107)⟩,⟨(R Z966 u81 81),(R u98 Z1932 98),(R u63 Z3273 63),(R Z966 u81 81)⟩,⟨Z1186,(R u112 Z2266 112),Z3724,Z1186⟩⟩,⟨⟨Z287,(R u12 Z1404 12),(R (R Z2748 u119 119) u125 125),Z4019⟩,⟨Z652,(R Z1629 u31 31),Z2992,Z652⟩,⟨Z1032,Z2011,Z3445,Z1032⟩,⟨Z1215,(R u112 Z2370 112),Z3792,Z1215⟩⟩,⟨⟨Z361,(R Z1446 u76 76),Z2799,Z4073⟩,⟨Z723,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3092 u59 59),Z723⟩,⟨Z1069,(R u45 (R u43 Z2077 43) 45),Z3574,Z1069⟩,⟨Z1247,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3848,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1262,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3861⟩,⟨Z395,(R (R Z1469 u31 31) u61 61),Z2859,Z4078⟩,⟨(R u12 Z794 12),(R u43 Z1766 43),Z3112,(R u12 Z794 12)⟩,⟨(R u18 Z1083 18),(R u34 Z2131 34),Z3589,(R u18 Z1083 18)⟩⟩,⟨⟨Z139,(R u82 Z1319 82),Z2652,Z3901⟩,⟨(R u65 Z452 65),Z1510,(R (R Z2910 u119 119) u128 128),(R u65 Z452 65)⟩,⟨Z949,Z1852,Z3223,Z949⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3680,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1389 u95 95) u123 123),(R Z2697 u114 114),Z3960⟩,⟨(R u12 Z584 12),Z1540,(R (R Z2964 u123 123) u125 125),(R u12 Z584 12)⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),Z3327,(R u82 Z998 82)⟩,⟨Z1192,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3739,Z1192⟩⟩,⟨⟨Z300,(R u12 Z1413 12),Z2767,Z4044⟩,⟨Z671,Z1646,Z3001,Z671⟩,⟨(R Z1046 u17 17),(R u112 Z2052 112),Z3496,(R Z1046 u17 17)⟩,⟨Z1223,(R u112 (R u111 Z2463 111) 112),Z3826,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1273,(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨Z403,Z1478,Z2877,Z4156⟩,⟨(R u112 Z823 112),(R (R (R Z1798 u97 97) u103 103) u107 107),(R (R Z3119 u123 123) u128 128),(R u112 Z823 112)⟩,⟨(R u82 Z1107 82),(R u98 Z2151 98),Z3595,(R u82 Z1107 82)⟩⟩,⟨⟨Z174,(R u82 Z1328 82),Z2678,Z3914⟩,⟨(R (R Z506 u66 66) u76 76),Z1520,Z2932,(R (R Z506 u66 66) u76 76)⟩,⟨Z953,Z1888,(R (R Z3227 u125 125) u128 128),Z953⟩,⟨Z1156,(R u43 Z2226 43),Z3686,Z1156⟩⟩,⟨⟨(R u65 Z239 65),Z1394,(R (R Z2721 u55 55) u61 61),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u45 Z625 45),Z1546,Z2971,(R u45 Z625 45)⟩,⟨(R u82 Z1008 82),Z1955,Z3337,(R u82 Z1008 82)⟩,⟨Z1200,(R u45 Z2337 45),Z3763,Z1200⟩⟩,⟨⟨(R u39 Z310 39),Z1425,Z2783,Z4049⟩,⟨Z705,(R (R Z1656 u95 95) u128 128),(R Z3013 u114 114),Z705⟩,⟨Z1053,Z2056,Z3538,Z1053⟩,⟨Z1227,(R u112 (R u111 Z2470 111) 112),Z3830,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1282 u81 81),Z2623,Z3882⟩,⟨Z429,(R (R Z1495 u95 95) u125 125),(R Z2884 u55 55),Z4160⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),Z3195,(R u82 Z907 82)⟩,⟨(R u82 Z1114 82),(R u98 Z2160 98),Z3616,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1341,Z2682,(R (R Z3940 u15 15) u79 79)⟩,⟨(R u43 (R u12 Z521 12) 43),Z1530,(R (R Z2938 u59 59) u61 61),(R u43 (R u12 Z521 12) 43)⟩,⟨Z963,(R u34 Z1910 34),(R u63 Z3268 63),Z963⟩,⟨(R (R Z1181 u95 95) u119 119),(R u43 (R u12 Z2233 12) 43),Z3719,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z275,Z1401,Z2733,(R (R Z3978 u15 15) u79 79)⟩,⟨(R u45 Z638 45),Z1606,(R Z2989 u50 50),(R u45 Z638 45)⟩,⟨(R u82 Z1012 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3397,(R u82 Z1012 82)⟩,⟨Z1212,(R u112 Z2367 112),Z3787,Z1212⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1438,Z2793,Z4061⟩,⟨Z720,(R u98 Z1735 98),Z3071,Z720⟩,⟨Z1063,(R u45 (R u43 Z2065 43) 45),Z3543,Z1063⟩,⟨Z1235,(R (R u112 Z2487 112) u128 128),Z3840,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1288,(R (R Z2642 u119 119) u123 123),Z3886⟩,⟨(R u65 Z446 65),Z1500,Z2904,Z4164⟩,⟨Z926,(R u98 Z1838 98),(R Z3201 u61 61),Z926⟩,⟨(R u82 Z1121 82),(R u43 Z2174 43),Z3632,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1367 u31 31) u59 59),Z2692,Z3955⟩,⟨(R (R (R Z563 u76 76) u79 79) u107 107),Z1535,(R (R Z2959 u123 123) u125 125),(R (R (R Z563 u76 76) u79 79) u107 107)⟩,⟨(R Z967 u81 81),(R u98 Z1936 98),Z3317,(R Z967 u81 81)⟩,⟨Z1187,(R u45 Z2285 45),Z3733,Z1187⟩⟩,⟨⟨Z288,(R u12 Z1406 12),(R (R Z2750 u119 119) u125 125),Z4029⟩,⟨(R (R Z666 u79 79) u109 109),(R Z1630 u31 31),Z2994,(R (R Z666 u79 79) u109 109)⟩,⟨Z1037,(R u39 Z2014 39),Z3458,Z1037⟩,⟨Z1216,(R u112 Z2371 112),Z3801,Z1216⟩⟩,⟨⟨Z377,Z1447,(R Z2800 u114 114),Z4074⟩,⟨Z777,Z1746,(R Z3093 u59 59),Z777⟩,⟨(R Z1070 u81 81),(R u43 Z2080 43),Z3575,(R Z1070 u81 81)⟩,⟨Z1248,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3849,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1265,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3866⟩,⟨Z400,(R (R Z1470 u31 31) u61 61),Z2872,Z4153⟩,⟨Z817,Z1782,Z3113,Z817⟩,⟨(R u18 Z1089 18),(R u34 Z2134 34),Z3591,(R u18 Z1089 18)⟩⟩,⟨⟨(R u12 Z146 12),(R u82 Z1322 82),Z2654,Z3902⟩,⟨(R u12 Z460 12),Z1513,(R Z2911 u128 128),(R u12 Z460 12)⟩,⟨Z950,(R u45 (R u39 Z1854 39) 45),(R (R Z3224 u125 125) u128 128),Z950⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3682,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1390 u95 95) u123 123),(R Z2699 u114 114),(R (R Z3963 u15 15) u79 79)⟩,⟨(R u12 Z585 12),Z1541,Z2965,(R u12 Z585 12)⟩,⟨(R u82 Z999 82),(R u98 Z1944 98),Z3328,(R u82 Z999 82)⟩,⟨Z1196,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3741,Z1196⟩⟩,⟨⟨(R u39 Z304 39),(R u12 Z1414 12),Z2768,Z4045⟩,⟨Z694,Z1649,Z3003,Z694⟩,⟨(R Z1048 u17 17),Z2053,Z3517,(R Z1048 u17 17)⟩,⟨Z1224,(R u112 (R u111 Z2465 111) 112),Z3827,Z1224⟩⟩⟩,⟨⟨⟨Z113,Z1274,(R (R Z2616 u55 55) u59 59),Z3879⟩,⟨Z404,Z1481,(R Z2880 u55 55),Z4157⟩,⟨(R (R Z824 u76 76) u79 79),(R u34 Z1801 34),(R (R Z3120 u123 123) u128 128),(R (R Z824 u76 76) u79 79)⟩,⟨(R u82 Z1108 82),(R u98 Z2152 98),Z3596,(R u82 Z1108 82)⟩⟩,⟨⟨Z186,(R u82 Z1329 82),Z2679,Z3915⟩,⟨(R (R Z509 u66 66) u76 76),Z1527,(R (R Z2933 u59 59) u61 61),(R (R Z509 u66 66) u76 76)⟩,⟨Z960,(R (R (R Z1900 u97 97) u103 103) u109 109),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z960⟩,⟨(R (R Z1177 u95 95) u119 119),(R u43 (R u12 Z2227 12) 43),Z3688,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z249,(R u12 Z1397 12),(R (R Z2722 u55 55) u61 61),(R (R Z3975 u15 15) u79 79)⟩,⟨(R u45 Z627 45),Z1547,Z2975,(R u45 Z627 45)⟩,⟨(R u82 Z1009 82),(R u39 Z1959 39),Z3339,(R u82 Z1009 82)⟩,⟨Z1202,(R u45 Z2338 45),Z3765,Z1202⟩⟩,⟨⟨Z329,Z1427,Z2787,Z4050⟩,⟨Z717,(R (R Z1657 u95 95) u128 128),(R Z3015 u114 114),Z717⟩,⟨Z1057,(R u112 Z2057 112),Z3539,Z1057⟩,⟨Z1228,(R u112 Z2474 112),Z3832,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1283 u81 81),Z2624,Z3883⟩,⟨(R u65 Z437 65),(R (R Z1496 u95 95) u125 125),Z2897,Z4161⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),(R Z3198 u61 61),(R u82 Z910 82)⟩,⟨(R u82 Z1115 82),(R u98 Z2161 98),Z3617,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1363 u31 31) u59 59),Z2683,Z3944⟩,⟨(R u43 (R u12 Z522 12) 43),Z1532,Z2947,(R u43 (R u12 Z522 12) 43)⟩,⟨(R Z964 u81 81),(R u34 Z1916 34),(R u63 Z3269 63),(R Z964 u81 81)⟩,⟨Z1182,(R u12 Z2239 12),Z3721,Z1182⟩⟩,⟨⟨Z276,(R u12 Z1402 12),Z2736,(R (R Z3979 u15 15) u79 79)⟩,⟨(R Z639 u15 15),Z1623,(R Z2990 u50 50),(R Z639 u15 15)⟩,⟨Z1023,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3399,Z1023⟩,⟨Z1213,(R u112 Z2368 112),Z3789,Z1213⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z1441 u76 76),Z2794,Z4063⟩,⟨Z721,(R u98 Z1736 98),Z3086,Z721⟩,⟨Z1064,(R u43 Z2067 43),Z3553,Z1064⟩,⟨Z1236,Z2488,Z3841,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u18 Z1297 18),(R (R Z2645 u119 119) u123 123),Z3896⟩,⟨(R u65 Z447 65),Z1501,(R (R Z2906 u119 119) u128 128),Z4165⟩,⟨Z935,(R u98 Z1839 98),Z3220,Z935⟩,⟨Z1126,(R u43 Z2179 43),Z3637,Z1126⟩⟩,⟨⟨(R u65 Z226 65),Z1369,Z2693,Z3956⟩,⟨(R u12 Z571 12),Z1536,(R (R Z2960 u123 123) u125 125),(R u12 Z571 12)⟩,⟨Z970,(R u98 Z1937 98),Z3318,Z970⟩,⟨Z1189,(R u45 Z2294 45),Z3735,Z1189⟩⟩,⟨⟨Z293,Z1407,(R (R Z2752 u119 119) u125 125),Z4030⟩,⟨(R (R Z667 u79 79) u109 109),(R Z1631 u31 31),Z2995,(R (R Z667 u79 79) u109 109)⟩,⟨Z1038,(R u39 Z2017 39),Z3488,Z1038⟩,⟨Z1217,Z2375,Z3803,Z1217⟩⟩,⟨⟨Z378,Z1453,(R Z2802 u114 114),Z4075⟩,⟨(R u12 Z788 12),(R u43 (R u39 Z1751 39) 43),(R Z3094 u59 59),(R u12 Z788 12)⟩,⟨(R Z1072 u81 81),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3577,(R Z1072 u81 81)⟩,⟨Z1251,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3854,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1268,Z2594,Z3873⟩,⟨Z401,(R (R Z1471 u31 31) u61 61),Z2875,Z4154⟩,⟨(R u112 Z818 112),(R (R (R Z1793 u97 97) u103 103) u107 107),Z3117,(R u112 Z818 112)⟩,⟨(R u18 Z1094 18),(R u98 Z2145 98),Z3593,(R u18 Z1094 18)⟩⟩,⟨⟨(R u12 Z158 12),(R u82 Z1323 82),Z2664,Z3903⟩,⟨(R u12 Z472 12),Z1516,Z2912,(R u12 Z472 12)⟩,⟨Z951,(R u45 (R u39 Z1866 39) 45),(R (R Z3225 u125 125) u128 128),Z951⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3683,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1392 u95 95) u123 123),Z2700,(R (R Z3964 u15 15) u79 79)⟩,⟨Z618,Z1542,Z2966,Z618⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),Z3333,(R u82 Z1000 82)⟩,⟨Z1197,Z2329,Z3742,Z1197⟩⟩,⟨⟨Z306,Z1421,Z2781,Z4046⟩,⟨Z695,(R (R Z1654 u95 95) u128 128),Z3004,Z695⟩,⟨Z1051,(R u112 Z2054 112),Z3521,Z1051⟩,⟨Z1225,(R u112 (R u111 Z2466 111) 112),Z3828,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1277,(R (R Z2619 u55 55) u59 59),Z3880⟩,⟨Z405,Z1490,(R Z2881 u55 55),Z4158⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1826 98),(R (R Z3122 u123 123) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1109 82),(R u98 Z2154 98),Z3613,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u82 Z1331 82),Z2680,Z3916⟩,⟨Z512,Z1528,(R (R Z2934 u59 59) u61 61),Z512⟩,⟨Z961,(R (R (R Z1904 u97 97) u103 103) u109 109),(R u63 Z3265 63),Z961⟩,⟨(R (R Z1179 u95 95) u119 119),(R u43 Z2231 43),Z3716,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z261,Z1398,(R (R Z2724 u55 55) u61 61),(R (R Z3976 u15 15) u79 79)⟩,⟨(R u45 Z628 45),Z1548,Z2977,(R u45 Z628 45)⟩,⟨(R u82 Z1010 82),(R u39 Z1965 39),Z3341,(R u82 Z1010 82)⟩,⟨Z1210,(R u45 Z2339 45),Z3773,Z1210⟩⟩,⟨⟨Z332,Z1429,Z2788,Z4059⟩,⟨Z718,(R u34 Z1723 34),(R Z3016 u114 114),Z718⟩,⟨Z1058,(R Z2060 u103 103),Z3540,Z1058⟩,⟨Z1230,(R u112 Z2476 112),Z3835,Z1230⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1285 u81 81),Z2630,Z3884⟩,⟨(R u65 Z440 65),(R (R Z1497 u95 95) u125 125),Z2898,Z4162⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1836 98),(R Z3199 u61 61),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1119 82),(R u98 Z2163 98),Z3619,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1364 u31 31) u59 59),Z2690,Z3945⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),Z1533,Z2948,(R (R (R Z560 u76 76) u79 79) u107 107)⟩,⟨(R Z965 u81 81),(R u34 Z1922 34),(R u63 Z3271 63),(R Z965 u81 81)⟩,⟨Z1184,(R u112 Z2261 112),Z3722,Z1184⟩⟩,⟨⟨Z281,Z1403,(R (R Z2747 u119 119) u125 125),(R (R Z3980 u15 15) u79 79)⟩,⟨Z650,(R Z1628 u31 31),(R Z2991 u50 50),Z650⟩,⟨Z1027,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3403,Z1027⟩,⟨Z1214,(R u112 Z2369 112),Z3791,Z1214⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z1444 u76 76),Z2795,Z4064⟩,⟨Z722,(R u98 Z1739 98),Z3091,Z722⟩,⟨Z1065,(R u45 (R u43 Z2076 43) 45),Z3572,Z1065⟩,⟨Z1242,Z2499,Z3847,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u18 Z1303 18),(R (R Z2646 u119 119) u123 123),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u65 Z449 65),Z1503,(R (R Z2907 u119 119) u128 128),Z4166⟩,⟨Z937,(R u98 Z1841 98),Z3221,Z937⟩,⟨Z1129,(R u43 Z2185 43),Z3639,Z1129⟩⟩,⟨⟨(R u65 Z227 65),Z1370,(R Z2694 u114 114),Z3957⟩,⟨(R u12 Z572 12),Z1538,(R (R Z2961 u123 123) u125 125),(R u12 Z572 12)⟩,⟨(R u18 Z981 18),(R u98 Z1938 98),Z3321,(R u18 Z981 18)⟩,⟨Z1190,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3737,Z1190⟩⟩,⟨⟨(R Z296 u66 66),(R u12 Z1411 12),Z2753,Z4034⟩,⟨(R (R Z668 u79 79) u109 109),Z1643,Z2997,(R (R Z668 u79 79) u109 109)⟩,⟨Z1039,(R u39 Z2021 39),Z3491,Z1039⟩,⟨Z1218,(R Z2380 u109 109),Z3806,Z1218⟩⟩,⟨⟨Z383,Z1455,(R Z2804 u114 114),Z4076⟩,⟨(R u12 Z789 12),(R u43 (R u39 Z1763 39) 43),(R Z3096 u59 59),(R u12 Z789 12)⟩,⟨(R Z1074 u81 81),(R (R (R Z2116 u97 97) u107 107) u109 109),Z3578,(R Z1074 u81 81)⟩,⟨Z1254,Z2525,Z3858,Z1254⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
