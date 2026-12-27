import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2401217 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15033720928) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10994736873683535806474) (lf 114912858316945) (lf 25636634718)) (node (node (lf 96217938927759) (lf 131955220676686) (lf 96217938927759) (lf 96217938927759)) (lf 6863008549520194945170) (lf 15101288605) (lf 3473719)) (node (lf 101715631349911) (lf 12550758555) (lf 108807456308923179341512744) (lf 3178857)) (node (lf 53328528777241) (lf 58829979639883) (lf 132506722107568) (lf 136349106503696))) (node (node (node (lf 9597689991) (lf 13825851470) (lf 9597689991) (lf 9597689991)) (lf 3288702989) (lf 12470512450370236071954) (lf 3285391)) (node (node (lf 7674566190327676371080) (lf 133055940280416) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16443220149) (lf 1135030266031079580) (lf 3522881)) (node (lf 50029859659787) (lf 139100906021021) (lf 1630361895557480490) (lf 3482023)) (node (lf 123705863938193) (lf 1053962173398221003) (lf 2007157) (lf 131951596797976))) (node (node (node (lf 5033287691) (lf 126456051843126) (lf 5033287691) (lf 5033287691)) (lf 11745452175) (lf 7852433429) (lf 3211543)) (node (node (lf 14161240211) (lf 136355146301546) (lf 14161240211) (lf 14161240211)) (lf 3825655861) (lf 15101206689) (lf 3408207)) (node (lf 8043492070650799079562) (lf 1441222253529727024) (lf 68727060930605) (lf 3219847)) (node (lf 1417385) (lf 15906480269) (lf 139104933028053) (lf 128653330300956))) (node (node (node (lf 112710479126669) (lf 138550948364346) (lf 112710479126669) (lf 112710479126669)) (lf 32439284441139) (lf 53332287234073) (lf 3309861)) (node (lf 10256632912558071889926) (lf 136901614182553) (lf 1612345848116297798) (lf 3318163)) (node (lf 10805829775) (lf 12027628456416746422278) (lf 1974385) (lf 85771570872336)) (node (lf 7046766631) (lf 113813011087502) (lf 136905574121656) (lf 128653464518686)))) (node (node (node (node (lf 1204363) (lf 15704809578) (lf 1204363) (lf 1204363)) (lf 129205167055019) (lf 132506252353741) (lf 1056893)) (node (node (lf 113811198697611) (lf 123159932829786) (lf 113811198697611) (lf 113811198697611)) (lf 4094074931) (lf 14698520733) (lf 3359035)) (node (lf 828746454143238280) (lf 4094124077) (lf 132506789404841) (lf 3359083)) (node (lf 2214797329) (lf 99739700883462732043010058) (lf 64329148424243) (lf 10200834072))) (node (node (node (lf 13355835527) (lf 15436464230) (lf 13355835527) (lf 13355835527)) (lf 11879686315) (lf 133605361361107) (lf 3416479)) (node (node (lf 1204243) (lf 15704342629) (lf 1204243) (lf 1204243)) (lf 31339772796951) (lf 6510338127) (lf 3227973)) (node (lf 85231410240267290920763402) (lf 1135011022429913260) (lf 129758144512202) (lf 3424627)) (node (lf 1008894837821472912) (lf 1679437) (lf 68727329415253) (lf 86871887822876))) (node (node (node (lf 10403045515) (lf 136351656640566) (lf 10403045515) (lf 10403045515)) (lf 7583703085) (lf 2007253) (lf 3490077)) (node (node (lf 46731190542357) (lf 138554572243056) (lf 46731190542357) (lf 46731190542357)) (lf 8120639543) (lf 106993846205060452603936802) (lf 3162451)) (node (lf 10478020867438799962132) (lf 581699) (lf 139104396091627) (lf 3441021)) (node (lf 1368103) (lf 12322848423588720623686) (lf 1135041812513849524) (lf 138548935098396))) (node (node (node (lf 1171471) (lf 827459) (lf 1171471) (lf 1171471)) (lf 63225878470707) (lf 1794139) (lf 3309863)) (node (lf 100615985504407) (lf 33539064487979) (lf 128108608643271) (lf 3473761)) (node (lf 1318945) (lf 127007486173319) (lf 62129454063665) (lf 11678122000)) (node (lf 11879653543) (lf 62127843434569) (lf 136905574121656) (lf 138549069316126)))) (node (node (node (node (lf 1105927) (lf 16241680498) (lf 1105927) (lf 1105927)) (lf 8633859947400709554314) (lf 1080987069898670284) (lf 8657969249)) (node (node (lf 6420178585566483398790) (lf 131956025983066) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 7852204085) (lf 16980385997) (lf 3522875)) (node (lf 17044376608787) (lf 68723570860061) (lf 136355080093864) (lf 3178861)) (node (lf 88521357631641) (lf 129206509478091) (lf 1666395641519685682) (lf 102264782405656))) (node (node (node (lf 84122371432583) (lf 16644423800) (lf 84122371432583) (lf 84122371432583)) (lf 11879686285) (lf 16309182611) (lf 3547567)) (node (node (lf 5570224147) (lf 16912449637) (lf 5570224147) (lf 5570224147)) (lf 1396146674501730326) (lf 6375989279) (lf 3162439)) (node (lf 120407194837147) (lf 1499311) (lf 129207784521898) (lf 3342709)) (node (lf 811043) (lf 5436448781) (lf 112434528969722038816768052) (lf 100066027552796))) (node (node (node (lf 13624369291) (lf 119859250413626) (lf 13624369291) (lf 13624369291)) (lf 11216124826914660876304) (lf 14094483606) (lf 3440927)) (node (lf 117110136348821) (lf 8120639541) (lf 133056343859362) (lf 3211609)) (node (lf 1302559) (lf 630857) (lf 139104127639725) (lf 3359103)) (node (lf 10847144904496058220550) (lf 114912858300615) (lf 66528305946681) (lf 100066161770526))) (node (node (node (lf 43432789811215) (lf 16241279043) (lf 43432789811215) (lf 43432789811215)) (lf 92487031301390908245950482) (lf 1558297154224209946) (lf 3211569)) (node (lf 10671546515) (lf 11584825526706189451290) (lf 127008761233574) (lf 3162467)) (node (lf 53328528793629) (lf 7047028807) (lf 13577380161131920359472) (lf 113259361976336)) (node (lf 15637815465) (lf 62128917192781) (lf 14020102025498824900668) (lf 12215148598)))) (node (node (node (node (lf 4764852231) (lf 16912769148) (lf 4764852231) (lf 4764852231)) (lf 4094009387) (lf 1728595) (lf 3187075)) (node (node (lf 82209907429036952849072140) (lf 15033213024) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16443154611) (lf 16980222109) (lf 3408193)) (node (lf 50031738724379) (lf 8389107741) (lf 59930565173291) (lf 3285391)) (node (lf 123705863954585) (lf 129207314800843) (lf 134156727894226) (lf 123155503644696))) (node (node (node (lf 1138699) (lf 113261912113206) (lf 1138699) (lf 1138699)) (lf 11879702699) (lf 5973385299) (lf 3244303)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (lf 12416639127) (lf 12987084341976450662432) (lf 3195211)) (node (lf 120407194820747) (lf 4094107697) (lf 62129722712109) (lf 3424633)) (node (lf 1859747) (lf 1712333) (lf 136905641320661) (lf 119857237147676))) (node (node (node (lf 86321394720907) (lf 128655343566906) (lf 86321394720907) (lf 86321394720907)) (lf 132503030833297) (lf 14094483606) (lf 3178789)) (node (lf 17044108140551) (lf 136901614297269) (lf 893029) (lf 3440987)) (node (lf 10551960966121102983182) (lf 1736908) (lf 132507057627309) (lf 3473791)) (node (lf 8486322021408760414342) (lf 114363102478534) (lf 13872528070710125068344) (lf 119857371365406))) (node (node (node (lf 87420906365067) (lf 123159127523406) (lf 87420906365067) (lf 87420906365067)) (lf 133602810945683) (lf 120410617757850) (lf 3326259)) (node (lf 6715326495144419672198) (lf 1414162721943142426) (lf 62129454243881) (lf 3408231)) (node (lf 2214846481) (lf 7047028745) (lf 132506789224625) (lf 126453501706256)) (node (lf 1400875) (lf 62128917192721) (lf 16980549821) (lf 13825761358))))) (node (node (node (node (node (lf 1138823) (lf 15435874339) (lf 1138823) (lf 1138823)) (lf 129204361732267) (lf 132506252353743) (lf 8658067577)) (node (node (lf 113810124972175) (lf 133054732320846) (lf 113810124972175) (lf 113810124972175)) (lf 8929061900174174208146) (lf 16980336853) (lf 3506487)) (node (lf 101715094462601) (lf 846779546229620890) (lf 108807751456828358694338600) (lf 3211625)) (node (lf 2214830097) (lf 50033081278475) (lf 1085497268139327664) (lf 138548129792016))) (node (node (node (lf 13355786375) (lf 14631157850) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 14698586323) (lf 3293443)) (node (node (lf 7674638247921714299016) (lf 136354475212896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443154581) (lf 1135026967093543068) (lf 3547567)) (node (lf 50031738740763) (lf 139100905971869) (lf 130307900334283) (lf 3506545)) (node (lf 123705863905425) (lf 981897982156300426) (lf 68727597867123) (lf 133051108442136))) (node (node (node (lf 2885902347) (lf 128655075131446) (lf 2885902347) (lf 2885902347)) (lf 792729753094504590) (lf 1745107) (lf 3244315)) (node (node (lf 14161436819) (lf 138554169589866) (lf 14161436819) (lf 14161436819)) (lf 66524279136309) (lf 15101198496) (lf 3457359)) (node (lf 8043618172539944263826) (lf 1441222253529727008) (lf 110016382146554406048989228) (lf 3375485)) (node (lf 1482921) (lf 1695823) (lf 139104933028021) (lf 131951865233436))) (node (node (node (lf 918828891648401546) (lf 13825065027) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225610018867) (lf 66526963769369) (lf 3326245)) (node (lf 87421443301523) (lf 833265998702641304) (lf 1612345848116297766) (lf 3375457)) (node (lf 10671579287) (lf 12027736542807803314182) (lf 62129722695761) (lf 86871082516496)) (node (lf 3825606697) (lf 1712209) (lf 16712106168) (lf 131951999451166)))) (node (node (node (node (lf 1335435) (lf 16107044899) (lf 1335435) (lf 1335435)) (lf 129204361715851) (lf 123709085556881) (lf 8658034801)) (node (node (lf 113810124955783) (lf 14630559834) (lf 113810124955783) (lf 113810124955783)) (lf 7852171315) (lf 16980336797) (lf 3391803)) (node (lf 828750302635278472) (lf 4094124061) (lf 136904835915945) (lf 3391851)) (node (lf 53328528744465) (lf 99740291179273090748661770) (lf 63228563054643) (lf 10939990040))) (node (node (node (lf 11208417415) (lf 15704899690) (lf 11208417415) (lf 11208417415)) (lf 12684992683) (lf 133604958691475) (lf 3449251)) (node (node (lf 1543675923) (lf 16107044965) (lf 1543675923) (lf 1543675923)) (lf 30239992635415) (lf 6510338079) (lf 3260741)) (node (lf 85232590957988797898440714) (lf 1532087) (lf 129758144512170) (lf 3539315)) (node (lf 319523) (lf 5436448843) (lf 68727329415221) (lf 10469269532))) (node (node (node (lf 11476787339) (lf 138550679928886) (lf 11476787339) (lf 11476787339)) (lf 3288670225) (lf 1745045) (lf 3522845)) (node (node (lf 86321931657363) (lf 136355683172466) (lf 86321931657363) (lf 86321931657363)) (lf 66524279136297) (lf 106994141370980030466244642) (lf 3277139)) (node (lf 10478020867438799962124) (lf 614467) (lf 132507057873101) (lf 3473789)) (node (lf 56628540153895) (lf 12322848423588720623630) (lf 1135043461982617780) (lf 10603487262))) (node (node (node (lf 17043571204107) (lf 15435874371) (lf 17043571204107) (lf 17043571204107)) (lf 63225610002451) (lf 50033349713947) (lf 3162411)) (node (lf 10671562903) (lf 33539064487963) (lf 128108608413863) (lf 3490145)) (node (lf 18144022470681) (lf 15503777927) (lf 13577380161132188991568) (lf 100065222246416)) (node (lf 12416524455) (lf 62128917192783) (lf 2072701) (lf 1425443)))) (node (node (node (node (lf 1543577607) (lf 16643981347) (lf 1543577607) (lf 1543577607)) (lf 8633913990596238000266) (lf 1008921229322190992) (lf 1056881)) (node (node (lf 7600842271574581174410) (lf 133055537627226) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 7852236853) (lf 15101173917) (lf 3277117)) (node (lf 32437673631771) (lf 4094074909) (lf 136355549880488) (lf 3244397)) (node (lf 88521357631633) (lf 113813212455051) (lf 1666395090623021106) (lf 10201096216))) (node (node (node (lf 92919001391241) (lf 16912859260) (lf 92919001391241) (lf 92919001391241)) (lf 15906250925) (lf 133605361344659) (lf 3383707)) (node (node (lf 3422773267) (lf 128658296356966) (lf 3422773267) (lf 3422773267)) (lf 1396146124410372118) (lf 1843297) (lf 3211591)) (node (lf 120407060603027) (lf 1499295) (lf 1941613) (lf 3252619)) (node (lf 1368227) (lf 14027432139) (lf 112434676543674628493180980) (lf 102265050841116))) (node (node (node (lf 13624500363) (lf 123157785346106) (lf 13624500363) (lf 13624500363)) (lf 132503030849709) (lf 1720470) (lf 3473695)) (node (lf 954862087519248530) (lf 8120639529) (lf 133056612294818) (lf 3342681)) (node (lf 18144022454287) (lf 696393) (lf 130307900154029) (lf 3383707)) (node (lf 127005338443943) (lf 114912858300559) (lf 66527500640313) (lf 102265185058846))) (node (node (node (lf 43432789794827) (lf 16643981379) (lf 43432789794827) (lf 43432789794827)) (lf 92487031319405306755432466) (lf 12765570287405265141786) (lf 3162419)) (node (lf 12282159251) (lf 1414163272303001642) (lf 1908841) (lf 3309923)) (node (lf 18144022437905) (lf 5973352521) (lf 132507057856721) (lf 119856431841296)) (node (lf 12416524425) (lf 53331750395921) (lf 1711438235534524476) (lf 12482723875)))) (node (node (node (node (lf 2617434119) (lf 12215238710) (lf 2617434119) (lf 2617434119)) (lf 3020251149) (lf 63228026200147) (lf 3195139)) (node (node (lf 82209907429036952849072136) (lf 126458870415456) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12685090997) (lf 1135030266031145164) (lf 3440961)) (node (lf 32437673615379) (lf 95509714816837451367415836) (lf 1630362445917470794) (lf 3375473)) (node (lf 123705863954577) (lf 120410416439435) (lf 134156727894194) (lf 10201374744))) (node (node (node (lf 1006739467) (lf 119858981978166) (lf 1006739467) (lf 1006739467)) (lf 97318524510351) (lf 7852433491) (lf 3326223)) (node (node (lf 12013723795) (lf 138553901154406) (lf 12013723795) (lf 12013723795)) (lf 12282388631) (lf 12987084341976450596896) (lf 3244363)) (node (lf 120409073868947) (lf 4094107681) (lf 68726792478797) (lf 3449251)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 136905641320629) (lf 123155772080156))) (node (node (node (lf 95117487743115) (lf 131953878499386) (lf 95117487743115) (lf 95117487743115)) (lf 132503030800529) (lf 66526963769429) (lf 3195173)) (node (lf 30238650343447) (lf 136901614297257) (lf 958565) (lf 3473755)) (node (lf 10551960966121102950414) (lf 1630279) (lf 1080994218401956012) (lf 3506559)) (node (lf 1384489) (lf 936862535504150670) (lf 13872528070709319761976) (lf 123155906297886))) (node (node (node (lf 113809185431691) (lf 13825253454) (lf 113809185431691) (lf 113809185431691)) (lf 133603213631667) (lf 15101288661) (lf 3359031)) (node (lf 1253401) (lf 12685107371) (lf 66527500755017) (lf 3424615)) (node (lf 53328528793617) (lf 1663051) (lf 132506990739664) (lf 128652524994576)) (node (lf 58827831877675) (lf 101553901283135817486237712) (lf 16980484285) (lf 14630469667))))) (node (node (node (node (node (lf 1204359) (lf 15436374118) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 123709085573265) (lf 8658067569)) (node (node (lf 113811198713999) (lf 136353267253326) (lf 113811198713999) (lf 113811198713999)) (lf 1482805) (lf 14698586269) (lf 3522871)) (node (lf 720660063086346376) (lf 1548349) (lf 108807751488355205353373736) (lf 3309929)) (node (lf 53328528777233) (lf 58829174300683) (lf 1990771) (lf 85772107743256))) (node (node (node (lf 10134610055) (lf 15033811040) (lf 10134610055) (lf 10134610055)) (lf 7315365933) (lf 16309199059) (lf 3326211)) (node (node (lf 7674638256168252850316) (lf 138553498501216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1499191) (lf 1135030265628426396) (lf 3178821)) (node (lf 50031738707987) (lf 139100905906333) (lf 130307900137643) (lf 3359091)) (node (lf 725166411895472272) (lf 1053955576194228362) (lf 66528306159701) (lf 136349643374616))) (node (node (node (lf 5033385995) (lf 131953610063926) (lf 5033385995) (lf 5033385995)) (lf 1450033) (lf 16443416787) (lf 3293467)) (node (node (lf 7748434236364146507923) (lf 133057014022256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825655849) (lf 1859683) (lf 3490127)) (node (lf 8043618172539944263818) (lf 1441222253529661472) (lf 110016824868412175078228012) (lf 3391869)) (node (lf 1482925) (lf 44535523139655) (lf 136905641074869) (lf 133051376877596))) (node (node (node (lf 918828892453707914) (lf 14630469699) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225878454323) (lf 12691792317210304249880) (lf 3162407)) (node (lf 10268893331) (lf 1116994424628740264) (lf 1612345848116068390) (lf 3408225)) (node (lf 10671546511) (lf 15503843527) (lf 62129722695729) (lf 9663963152)) (node (lf 7046832169) (lf 53331750412365) (lf 136905574121656) (lf 133051511095326)))) (node (node (node (node (lf 1335443) (lf 16107462768) (lf 1335443) (lf 1335443)) (lf 129205167022219) (lf 132505178579089) (lf 8658034785)) (node (node (lf 113811198697607) (lf 126458467762266) (lf 113811198697607) (lf 113811198697607)) (lf 4094107701) (lf 16980386005) (lf 3473723)) (node (lf 828750302635262088) (lf 8389107771) (lf 136905372803241) (lf 3457387)) (node (lf 6509830169) (lf 99740291233316286277107722) (lf 1666395641519816786) (lf 11678187544))) (node (node (node (lf 13355901063) (lf 16107552880) (lf 13355901063) (lf 13355901063)) (lf 15906218155) (lf 16309248211) (lf 3482023)) (node (node (lf 1812127763) (lf 16241279077) (lf 1812127763) (lf 1812127763)) (lf 1396146674501828646) (lf 6376087631) (lf 3293509)) (node (lf 87421711769747) (lf 1532079) (lf 1062978719843958954) (lf 3277173)) (node (lf 352291) (lf 7315497035) (lf 68727597867093) (lf 10940022812))) (node (node (node (lf 13624270987) (lf 12482797626) (lf 13624270987) (lf 13624270987)) (lf 7583703081) (lf 14161600663) (lf 3359007)) (node (node (lf 99516339658901) (lf 138554706460786) (lf 99516339658901) (lf 99516339658901)) (lf 66524279136281) (lf 133606435250403) (lf 3342675)) (node (lf 10537312397) (lf 680003) (lf 132507057873069) (lf 3506557)) (node (lf 56628540137479) (lf 12322848423588720590862) (lf 2039929) (lf 10940039198))) (node (node (node (lf 17043571204103) (lf 15704342595) (lf 17043571204103) (lf 17043571204103)) (lf 63225878437907) (lf 1558297154224275530) (lf 3244331)) (node (lf 10268893319) (lf 33539064422427) (lf 127558852821190) (lf 3514795)) (node (lf 18144022470673) (lf 126457663250566) (lf 13577380161132188991536) (lf 102264245534736)) (node (lf 15637749927) (lf 53331750412305) (lf 68727329366077) (lf 1425571)))) (node (node (node (node (lf 1543626759) (lf 16644333688) (lf 1543626759) (lf 1543626759)) (lf 1417261) (lf 1080978823360118928) (lf 1056865)) (node (node (lf 7600842271574581174406) (lf 136354072559706) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 12416622771) (lf 16980385949) (lf 3350935)) (node (lf 50029859676187) (lf 8389107765) (lf 1925227) (lf 3309933)) (node (lf 123705863954589) (lf 129207314784459) (lf 134706483716307) (lf 113259898847256))) (node (node (node (lf 92368641532038) (lf 102266795671606) (lf 92368641532038) (lf 92368641532038)) (lf 15906349229) (lf 1089990970819895442) (lf 3178765)) (node (node (lf 5570256915) (lf 131956831289446) (lf 5570256915) (lf 5570256915)) (lf 12416639155) (lf 53332287299617) (lf 3342663)) (node (lf 120407060603019) (lf 1433759) (lf 68727060930667) (lf 3375481)) (node (lf 1400995) (lf 1679563) (lf 112434676557187076642734132) (lf 10469531676))) (node (node (node (lf 7453250302387237781643) (lf 12483076154) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030849705) (lf 14094483606) (lf 3490079)) (node (lf 1237015) (lf 8120639513) (lf 827491) (lf 3359067)) (node (lf 17044242358287) (lf 11953940565911115726914) (lf 139104396091597) (lf 3408255)) (node (lf 127005875314855) (lf 114912858267791) (lf 13872528070710125199448) (lf 10603749406))) (node (node (node (lf 43432789794823) (lf 16912449603) (lf 43432789794823) (lf 43432789794823)) (lf 133602945179827) (lf 14698569931) (lf 3277107)) (node (lf 10671546503) (lf 1414163272303001626) (lf 66528037642343) (lf 3342691)) (node (lf 2214846489) (lf 7047094345) (lf 132507057856689) (lf 123154966773776)) (node (lf 15637881001) (lf 62128917192777) (lf 1711438235534458940) (lf 12483584058)))) (node (node (node (node (lf 4764917767) (lf 12483674170) (lf 4764917767) (lf 4764917767)) (lf 7315234859) (lf 63228026183699) (lf 3219847)) (node (node (lf 97317584773263) (lf 128657893703776) (lf 97317584773263) (lf 97317584773263)) (lf 12416622741) (lf 1008926177527169180) (lf 3473729)) (node (lf 50029859659795) (lf 139100906021045) (lf 1630362445917470762) (lf 3408241)) (node (lf 88521223381137) (lf 129206509461643) (lf 134156727763122) (lf 126454038577176))) (node (node (node (lf 1812062219) (lf 123157516910646) (lf 1812062219) (lf 1812062219)) (lf 11879702695) (lf 7852466261) (lf 3375377)) (node (node (lf 14161207443) (lf 131957099724906) (lf 14161207443) (lf 14161207443)) (lf 828762948696850582) (lf 106390194929471083827036192) (lf 3293515)) (node (lf 120409073868939) (lf 4094042145) (lf 68726792478765) (lf 3539321)) (node (lf 1417379) (lf 1941709) (lf 139104664576213) (lf 10469810204))) (node (node (node (lf 112709673787531) (lf 133053390143546) (lf 112709673787531) (lf 112709673787531)) (lf 797232803100295312) (lf 53332287332377) (lf 3227941)) (node (lf 30238650327059) (lf 136901614297241) (lf 1892455) (lf 3490139)) (node (lf 88521357582479) (lf 56630151028807) (lf 1135037413930401964) (lf 3539327)) (node (lf 3288670247) (lf 114363102478478) (lf 136905641238713) (lf 10604027934))) (node (node (node (lf 87420906365063) (lf 126457662455886) (lf 87420906365063) (lf 87420906365063)) (lf 133602945163411) (lf 15101288653) (lf 3408183)) (node (lf 84122774184073) (lf 12550824107) (lf 66527500754985) (lf 3457383)) (node (lf 6509830175) (lf 50033081294923) (lf 132506990739632) (lf 131951059927056)) (node (lf 58827831861259) (lf 123709085573325) (lf 139104597409980) (lf 14631067738))))) (node (node (node (node (node (lf 1335431) (lf 15704342563) (lf 1335431) (lf 1335431)) (lf 129204227498123) (lf 132505178595473) (lf 8658067553)) (node (node (lf 113810124955787) (lf 138552290541646) (lf 113810124955787) (lf 113810124955787)) (lf 3825639475) (lf 16980336845) (lf 3211577)) (node (lf 828750302635278484) (lf 4094124085) (lf 136905372803303) (lf 3342697)) (node (lf 6509830173) (lf 58829979607051) (lf 64329148555347) (lf 86871619387416))) (node (node (node (lf 11208351879) (lf 1425509) (lf 11208351879) (lf 11208351879)) (lf 7315234829) (lf 14295916691) (lf 3350935)) (node (node (lf 7674638256168252833928) (lf 15435874405) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 31339772796967) (lf 6510338139) (lf 3195205)) (node (lf 50031738707979) (lf 851282596235411612) (lf 129207851638955) (lf 3391859)) (node (lf 1008894837821505688) (lf 1053962173263995018) (lf 66528306159669) (lf 138548666662936))) (node (node (node (lf 13624254603) (lf 133053121708086) (lf 13624254603) (lf 13624254603)) (lf 3288702993) (lf 14295916693) (lf 3391773)) (node (node (lf 15944596496403) (lf 136355548954736) (lf 15944596496403) (lf 15944596496403)) (lf 3825655833) (lf 63229100089443) (lf 3260753)) (node (lf 1286173) (lf 1441222253261226016) (lf 110016824881924623227781164) (lf 3416479)) (node (lf 98967590600866) (lf 44535523139599) (lf 1117027414004367540) (lf 136349911810076))) (node (node (node (lf 918828892453732493) (lf 15033172035) (lf 918828892453732493) (lf 918828892453732493)) (lf 32439284424723) (lf 12691900403601361141784) (lf 3211559)) (node (lf 87421443301511) (lf 1531963) (lf 1612345298024710182) (lf 3440993)) (node (lf 720663361889681550) (lf 13893165191) (lf 62129722499121) (lf 10939924496)) (node (lf 7046897705) (lf 53331750412361) (lf 16712007864) (lf 136350046027806)))) (node (node (node (node (lf 89070240874630) (lf 16241279011) (lf 89070240874630) (lf 89070240874630)) (lf 6862972516324592599178) (lf 132506252353681) (lf 1056889)) (node (node (lf 113811198828687) (lf 128657491050586) (lf 113811198828687) (lf 113811198828687)) (lf 3825639445) (lf 15101239453) (lf 3506491)) (node (lf 1269787) (lf 33539064504349) (lf 131957033582760) (lf 3506539)) (node (lf 6509830161) (lf 120410416455883) (lf 1666395641519816754) (lf 100065759117336))) (node (node (node (lf 13356032135) (lf 16241770610) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 14698569875) (lf 3514795)) (node (node (lf 3422740499) (lf 16643981413) (lf 3422740499) (lf 3422740499)) (lf 1396146674501828630) (lf 6376087583) (lf 3342661)) (node (lf 87421711769739) (lf 1532063) (lf 129758144315562) (lf 3309941)) (node (lf 417827) (lf 7315529805) (lf 68727597867061) (lf 11678220316))) (node (node (node (lf 11476885643) (lf 113262180548666) (lf 11476885643) (lf 11476885643)) (lf 7583703057) (lf 1720518) (lf 3408159)) (node (node (lf 117108525703317) (lf 138555109113976) (lf 117108525703317) (lf 117108525703317)) (lf 3825639449) (lf 128658297348258) (lf 3178841)) (node (lf 6936696433977169445004) (lf 811075) (lf 139104127639757) (lf 3539325)) (node (lf 10846928731713944436742) (lf 12322848423038629232654) (lf 66528306077785) (lf 11678236702))) (node (node (node (lf 43431850270727) (lf 16107044931) (lf 43431850270727) (lf 43431850270727)) (lf 92484965266054652776169490) (lf 1558297154224275482) (lf 3309867)) (node (lf 12282175639) (lf 32439015923739) (lf 127558852821158) (lf 3539297)) (node (lf 2214846493) (lf 5973286983) (lf 13577380161132188794928) (lf 9664225296)) (node (lf 12416589993) (lf 62127843434513) (lf 1711438235534524524) (lf 12214255651)))) (node (node (node (node (lf 2617368583) (lf 16912449571) (lf 2617368583) (lf 2617368583)) (lf 3288703019) (lf 1080987069898653840) (lf 3162371)) (node (node (lf 1187857) (lf 138553095848026) (lf 1187857) (lf 1187857)) (lf 12685058227) (lf 16980287645) (lf 3375425)) (node (lf 50029725442067) (lf 8389107757) (lf 59930565173323) (lf 3342701)) (node (lf 88521357598865) (lf 129206375243915) (lf 134706483585203) (lf 119856968712216))) (node (node (node (lf 92369178402950) (lf 12214362166) (lf 92369178402950) (lf 92369178402950)) (lf 15906218125) (lf 1744981) (lf 3211535)) (node (node (lf 5570453523) (lf 133056342933606) (lf 5570453523) (lf 5570453523)) (lf 101717107957911) (lf 12987084341976450662480) (lf 3162443)) (node (lf 120407194820755) (lf 102266796621982) (lf 62129722712141) (lf 3408249)) (node (lf 1466531) (lf 15906480331) (lf 139104933028083) (lf 113260167282716))) (node (node (node (lf 9887797121271134789642) (lf 126456320278586) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 132503030849681) (lf 1622166) (lf 3522847)) (node (lf 17044108140563) (lf 94300641405253634983526424) (lf 860261) (lf 3391835)) (node (lf 10551960966121102983190) (lf 1745101) (lf 139104396091565) (lf 3441023)) (node (lf 6715398561535624495238) (lf 113813078204559) (lf 13872528070710125199416) (lf 113260301500446))) (node (node (node (lf 9961593089371192508422) (lf 119860592590926) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 133603213615283) (lf 120410684874907) (lf 3309875)) (node (lf 12282159239) (lf 1414163272302936090) (lf 62129454243913) (lf 3359079)) (node (lf 53328528793625) (lf 7047159881) (lf 132507057660081) (lf 9664503824)) (node (lf 15637749897) (lf 53331750363153) (lf 16980549869) (lf 13825064995)))) (node (node (node (node (lf 4765048839) (lf 1425475) (lf 4765048839) (lf 4765048839)) (lf 4094042157) (lf 12470404363979179180050) (lf 3227907)) (node (node (lf 6493974569610265067656) (lf 131956428636256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16443187381) (lf 1135030266031145116) (lf 3506497)) (node (lf 32437673615371) (lf 139100906021037) (lf 1630362445917274154) (lf 3457393)) (node (lf 123705863938201) (lf 129207314768011) (lf 133605831098546) (lf 128653061865496))) (node (node (node (lf 2885804043) (lf 12214640694) (lf 2885804043) (lf 2885804043)) (lf 11745452199) (lf 5973385237) (lf 3457297)) (node (node (lf 12013756563) (lf 133056611369066) (lf 12013756563) (lf 12013756563)) (lf 1515577) (lf 12987084341976047943712) (lf 3359055)) (node (lf 6862900449933387776138) (lf 3825606689) (lf 68727060930637) (lf 3187075)) (node (lf 1482915) (lf 1679501) (lf 134706483601589) (lf 126454307012636))) (node (node (node (lf 95118293082253) (lf 136351925076026) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 66526963769417) (lf 3260709)) (node (lf 30238650327047) (lf 136901614280857) (lf 57731273482311) (lf 3539291)) (node (lf 10805829783) (lf 56630151012359) (lf 1135039063399170220) (lf 83572547584016)) (node (lf 3825541159) (lf 114363102445710) (lf 16712106216) (lf 126454441230366))) (node (node (node (lf 113809185431687) (lf 128656685744206) (lf 113809185431687) (lf 113809185431687)) (lf 133603213598867) (lf 16980386011) (lf 3424567)) (node (lf 101715094462613) (lf 12550824091) (lf 66528037642281) (lf 3539303)) (node (lf 2214830105) (lf 58829979623499) (lf 132506990543024) (lf 133050571571216)) (node (lf 10994520700901422022666) (lf 132505178595533) (lf 1056863) (lf 15033172003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da2468c42d089d 0x12a41e448d3849e 0xd3c27048d587d6 0x6c427148d78692) (w 0xd6c22748d98356 0x2376469857091b7 0x193246fc7530ded 0x238634b864d8ea6)) (q (w 0x238e44d84f51145 0x55a472c7530d2d 0x129c0be88e78246 0x23a644a87e710be) (w 0xf72475c04b0121 0x23be04288ed8802 0x1a7a350c6310d41 0x23c632a83470c5e))) (q (q (w 0x1a6c479c73b0e71 0x23de091885291eb 0x1b9a47cc4cd09d9 0x12f439cc7390e76) (w 0x175247ec5d911f7 0x48c42b48ff89ea 0x19343714901911a 0x1802482c15b1207)) (q (w 0x1b8a483c6330ea2 0x1d4c3a849098ea6 0x1804486c6e31217 0x1cd2488c4bd121f) (w 0x1d4c344491391be 0x198248ac6e30d13 0x245e0dd86ad0dc2 0x18b437e491986aa)))) (q (q (q (w 0x1cd248ec4e71237 0x247e300890b9216 0xf7a490c1ed0a25 0x1d4c38d4923804a) (w 0x249e2008358924b 0x1c4a494c6310cad 0xd542a286a90e66 0x24ae2ca85288a8b)) (q (w 0x1d723adc75b0c01 0x195e32b86010c62 0x1ee2496c30b0f85 0x562497c3430616) (w 0x24ce0be89318246 0x1f6246ec4f511b9 0x1f6a49ac4a70956 0x24d649a8889095e))) (q (q (w 0x24de0be81790ee9 0xd1c25e85d30ae1 0x174e34b86e30e36 0x24e60db827f001d) (w 0x19ca49dc40507bd 0x9c432c86738e7e 0xb2415642718376 0x24fe1868340927b)) (q (w 0x1bde2b589250ded 0xdb4492c3ff06b1 0x5dc06d815a9283 0x251614a82809287) (w 0x251e115822d0bf9 0xbcc4a4c6890d2d 0x181c0be830d0686 0x25362a4857a9297))))) (q (q (q (q (w 0x1b924a7c5490a51 0x130a4a8c7450e8e 0x1b4423349538806 0x18cc3a1461d8c3a) (w 0x255637686ea8da3 0x1c8436149578d3e 0x256630a87da8d87 0x19fa362c6ed0d89)) (q (w 0x240c25d462b8c56 0x1d143a386988cff 0x3a4aec34512b7 0x1b524afc133026a) (w 0x258e37189618ea6 0x1a2a4b2c62f0d1d 0x259e327868b8e8e 0x214a4b2c9650db9))) (q (q (w 0x182445249698c2a 0x25b630a888892d7 0x1d0a3fec7fd001d 0x2064007496f92c2) (w 0x25ce400800e92e3 0xd623fac7f5001d 0xf624bac491091a 0x11f41ac497786ca)) (q (w 0x25ee3ab860092f3 0x50a4abc9570689 0xd620a1c1450012 0x4e4007414587fa) (w 0x1d4c33d497d826e 0xbd24c0c69712ff 0x18bc341498384be 0x19424c2c6550562)))) (q (q (q (w 0x1fc400746518c56 0x261e39087588fe3 0x1d124c4c48706b1 0x18bc32a498b8e8e) (w 0x20f416488a28cab 0x1a1c3a0865a931b 0x1bac25d46878376 0x188433a462f8c5e)) (q (w 0xd52310c65f04e6 0x20640e3498f8d4a 0x6ec31386629033 0xd5414789168c4f) (w 0x245e2db85e28cc7 0x14ba4c8c42f08a5 0x16dc2cd42098412 0x18a436b846e9327))) (q (q (w 0x1afe3a986be8c53 0x1d1c36b49958dc6 0x266630187e8932f 0x194a4cdc5b70bbd) (w 0x184445146538d86 0x15542bf499d8c16 0x185430788a2933f 0x42607281089343)) (q (w 0x18761aa861d0d4d 0x268e41084b10f9d 0x2696186830b0f91 0x18041a288e50ea1) (w 0x21724d3c31911cb 0x20ca4d4c7c50616 0x22524d5c7af0632 0x13924d6c7e7095e)))))) (q (q (q (q (q (w 0x23c40ad49af89ea 0x22bc34382d691e3 0x1a1e3f6800e85af 0x1f7a3fcc7f9001d) (w 0x1f824d8c89b0956 0x26d63f289b3898e 0x22844dbc4c71139 0x1f324dcc9b50956)) (q (w 0x2222400c8010956 0x114a4ddc7bb022a 0x7b42c049bd884e 0x14442be41e983d2) (w 0x270632b815a937f 0x267444f860d118d 0x270e316871e933b 0x271611582350a5d))) (q (q (w 0x105a4e3c3bb0abd 0x1d4c384441786ae 0x1ca24e4c7350e13 0x1d4c39247298e76) (w 0x15f41dd855c9397 0x7bc12e49cd8b02 0x17cc4ad8342939f 0x274e384874293a3)) (q (w 0x272c38d49d58a36 0x2766211835893af 0x276e39387470cf9 0x17cc368c6d10e49) (w 0x17fc13483110b1e 0x27761b383e08e4b 0x277e07a80f1001d 0x175c2f7898b0e6d)))) (q (q (q (w 0x278634b83428e6f 0x278e1a1894905e9 0x19644f2c73f0c2d 0x1f9a4f3c1bb0002) (w 0x1d1c39349e98b46 0x27ae122857e8e4f 0x1fa24f6c2c91181 0x185c00049e993d2)) (q (w 0x118c25f46178c32 0x18664c5871c897f 0x25ca38ec5a30b21 0xb243d249ef826e) (w 0xb2440d49f1858e 0x27d61ad845093e7 0x27de01280b9001d 0x17d2318c6310d21))) (q (q (w 0xc442f946918a66 0x6e426849f98bfe 0x27ee344874289a3 0x18b434049fd85ea) (w 0x27fe4fe85f28d03 0x15fa500c39907c1 0x1342984a038826 0xb241a34a058096)) (q (w 0x282627a85da940f 0x1a72505c5490a55 0x12ac3eb462d8c5a 0x12c43ed4a0d8952) (w 0xe64506ca0d10f2 0xc2c4f14a0f926a 0x18b438f49e38bfe 0x284613489e28c5b))))) (q (q (q (q (w 0x284e3c384ab0f31 0x285641e84ab0fa1 0x262250bc2690b25 0x200400749898906) (w 0xd0c4c082ae9003 0x114607284509433 0x6ec364873f0cb1 0x209425587ce9437)) (q (w 0x227425587e0943b 0x1c36390870c943f 0xbd2340c6810df9 0x1d1c3854a2184d2) (w 0x288e31882f28e17 0x1b22512c5330af5 0x289e35286c98e7e 0x221a35bc73f0d6d))) (q (q (w 0x11ec4bc4a298b46 0x22c047868692f3 0x28ae1cc84788117 0x17d2504c5ff1411) (w 0x110c1ac4a2d8a6a 0x11e2518c453145f 0x14d42b74a33885a 0x28de39d86fa946b)) (q (w 0xf7251cc36507c1 0x3cc2294a3b8092 0x28fe04783dc947b 0x113a520c0b908a5) (w 0x7c42884a43885e 0x1162522c57b0afe 0x14cc4f54a4786ce 0x179c14f85c893d7)))) (q (q (q (w 0x3042294a498bbe 0x29360b083dc9497 0x28c2527c44308a5 0x57c2614a518772) (w 0x29561e8844e94a7 0x179a52bc5a10bbd 0xa541714a5989e6 0x178c0fa850e94b7)) (q (w 0x27542fa4a5d8bbe 0x100c1ec49d58bfe 0x1e2e3c5800e94bf 0x18ce31987430be9) (w 0xd5400089e50d49 0x98413389e68d4b 0x17e415085ca84c3 0x27961dc84c28543))) (q (q (w 0x298640d82c70f19 0x12824abc9570971 0x1c8a24fc49f06ae 0x10b422944a18dda) (w 0x298e22485988e47 0xe641ec44298852 0x177c0fa85e294cb 0x188631081ba94cf)) (q (w 0x11e2534c2fb0bf9 0x1d1c3274a6b876a 0xbd44b3815894db 0x17624b3c30d02f2) (w 0x168c485c6011216 0x29c648784b894df 0x11b4539c9970ea9 0x129c3038a758c02))))))) (q (q (q (q (q (q (w 0xdf41c186a494ef 0x29ee266859894f3 0x29f6157865102b5 0x29fe30483190685) (w 0x1b52540c3bd0ab9 0x146a36ac46d0c66 0x8c01b4a838a6a 0x1602542c1f30047)) (q (w 0x29b436b4a878a0e 0x48c23888e70daf 0x2a26204835894db 0x2a2e1c0811508e1) (w 0x16042bd82331501 0x2a3608981569503 0x13d423188fb0bb5 0x294010803691f7))) (q (q (w 0xd9422c4021814e 0x1460288a3a951f 0xe4451dc54f0a51 0x128625086ea9523) (w 0x6ec27c824d0ad9 0xd5435686e10cc2 0x17d421e8293062e 0x1bae38d87430bde)) (q (w 0x13de27b83f50ad5 0x20ca549c42d1045 0x15340e34a958a92 0x299c52e8295152f) (w 0x2a544164a998bc6 0x15aa54ac60b0c06 0xf9c25e4a9b87d6 0x2a7e0bb878c953b)))) (q (q (q (w 0x1802550c65711cd 0xc843d74aa38eaa 0x1d143a387548643 0x17bc3aac6010e8b) (w 0x1abe3578354954b 0x17c2553c1070f19 0xaec2294aa98e86 0x195c0ab4aab8b3a)) (q (w 0x1b74376875a955b 0x18044c386fc955f 0x20b427a84e1130f 0x2ace077878c9563) (w 0x2972555c4491555 0x178a54bca67152e 0x9dc54b4ab5928a 0x167422980bb156a))) (q (q (w 0x244c2ed4a978b72 0x20a441684f509c2 0x12e4484867a9227 0x36c0bb8909855e) (w 0x256e4ad85f4956f 0x2ae6186818d0686 0x206c4f9817d1211 0x242612f87cf094e)) (q (w 0x20cc1978ab91039 0x1e3416689130a92 0x206c299890901d6 0x114c06a844f06b6) (w 0x24261f184ba859b 0x1a43a983dd0dc6 0x5f41578a7d0cf6 0x3ac3e7881b13e6))))) (q (q (q (q (w 0x35416684630f1a 0x166426284a708a6 0x20c4224859d04be 0x208c55587ed152e) (w 0x19ee3ac8600859b 0x2ac441449138e42 0x1a44f98a7c9563 0x100c26183dd02d2)) (q (w 0x206c3e784af1562 0x1bdc2704ab981aa 0x100c41684f50def 0x2ae404383dd07c6) (w 0x113c05d835b001e 0x97c166882508a6 0x11242cc859d098a 0x1fb45558a971062))) (q (q (w 0xb3641188290a66 0x207254bc5730bbd 0xc343194aab861a 0xcbc300881d0ea2) (w 0x1d142fa46338f9e 0x83449c47458c02 0x2aee318875c9573 0x113a55ec60105f2)) (q (w 0xb361668abf86da 0xc4417a89150975 0x4f4028881d07c6 0xdb405d825f001e) (w 0x43c22784530b3a 0x1f3c4af87af02e2 0x17d248ac7ed12fa 0x257e18882f513f6)))) (q (q (q (w 0x209450e89151065 0x25f423d84830892 0xb363f682cd08f2 0xdb405d839d001d) (w 0x167c241c44f08a6 0xb3616685230fda 0x1a1248ac6a114fd 0xabc3ae86858d46)) (q (w 0xc443d7497d8c02 0x113c01684529583 0xf7401483d8805b 0xb3601682cc9587) (w 0x291c1b3802507c1 0x1f3c1978aaa958b 0x2b2618882f4958f 0xb3616684cd14c5))) (q (q (w 0x16642ce84cd1531 0xb3454a88310b72 0xb455f42cd8fda 0x1da404187ce952b) (w 0x12ec48181589533 0x1da409183f902f6 0x3c043807b0f9e 0x1fb41ee8ac300d2)) (q (w 0x83a481c81d094e 0x23fa55fc04b1572 0xef41ac4acb923e 0x12ea166c2cd159b) (w 0x5f42378acf92c6 0x10941ac4ad18246 0x15ac489871e95a7 0x244e0bd87ce8e3f)))))) (q (q (q (q (q (w 0xb3616684251599 0x179a566c4f509c1 0x2b5628584ef03d6 0x13ba56bc2b50b35) (w 0x166a56cc50b03aa 0xd5256dc5bb04ea 0x243c25b46a98d52 0x18642f74add87d6)) (q (w 0x24842784adf8ad6 0x177a570c4ed1243 0xe4454a4ae38a0e 0xf72572c2cd0a52) (w 0xe44297804b0772 0x158c52b85ee95cf 0xf641ad84e109e6 0x1d0c37d84b707c6))) (q (q (w 0x1d5c3a9873b0dc6 0x20b441486010ea2 0x251c1074a57894e 0x295c41985b714d2) (w 0xe4429787ed15ce 0x20c4e087ce94af 0x12d41ee876900d2 0x1f3a534c3e307f2)) (q (w 0x277c0728a9f953e 0x1da2573c7ed001e 0x240c2008ae9831e 0x12ec5738009041a) (w 0x1d443a986e314d2 0x3541c884a70c02 0x14bc5628a5708a6 0x131441682cd0722)))) (q (q (q (w 0x1d461ac8a9515ca 0xf7402889f708a5 0xe541dc8a950fda 0xd643a8882314d6) (w 0x1d4e25789c08ea3 0x11f40b487cf1046 0xf74261806902c2 0x2a5406a81450722)) (q (w 0xd643a8882508a6 0x20cc4ba88248ea3 0x282481c6050c22 0x124c4d549f78062) (w 0x29a62d085f294af 0x1d42572c12308e1 0x13823a8c82d1206 0x1d5c39d86fb11b6))) (q (q (w 0xe4429484c50c02 0x1bee25382cd06b2 0x209441884f50c16 0x16740e285ca8e77) (w 0x3c09d80bf041e 0x1cec4118a6b009e 0x1fb41c88ac50a5e 0x1cee2f58359059a)) (q (w 0x2a52356c6ad06a9 0x1d4441688290e76 0x1f3c4ef84528e77 0x12bc30047578fda) (w 0x277e23e882291b7 0x1c843ac875711b6 0xd6c02584e10dfa 0x14bc1ec83dd098a))))) (q (q (q (q (w 0x182c1c883fd0a52 0x1bf6414882d09ea 0x172a3acc4c50b31 0x2bae2cc859f0532) (w 0x2a5248fc91f0bb5 0xd64166873b0dfa 0x209237ec7511062 0x13d43058a950df6)) (q (w 0x20a441687511062 0x208c37e883312ea 0x1bee37e88331312 0x16722a2c2230a89) (w 0x8a40e38abf0b76 0x2b0c2bd857f0a1a 0xe441ff852f07ba 0xb341ac86fb152a))) (q (q (w 0x63c54c46fd8fda 0x3943c6473b82fa 0x29123a8c46308a6 0x1bec1ac82cd07fe) (w 0x291237dca950dfa 0x265425d46fd8812 0x207254cc0710796 0xc8609181150642)) (q (w 0x2ad2513ca2706a9 0x3c297820d0576 0x114c01680bb0906 0x1bb436e4ab58fda) (w 0x16741668ab48dbb 0x11e255ac6fb0b72 0xcbc3e74abf827a 0x1802577c81d15db)))) (q (q (q (w 0x2b2c4164abb9576 0x112437d4af19052 0x45408c8aee95e7 0x26fc203825c95df) (w 0xa041ee81c31562 0x14bc106804b040e 0xaec1ad8483001e 0x113c0168a950176)) (q (w 0x20c416687ed08a6 0x1664262859d156a 0x714140448395e6 0x2fc09f820f0666) (w 0x14bc23c82fd009e 0x278a57ac399090a 0x1e343d78aef02fe 0x3ac40e89f3091e))) (q (q (w 0x1f3c229832f0666 0x208c25384af104a 0x97c2418a9515ea 0xb343f68af30b3a) (w 0x120e55a88310df6 0x14ac29480530745 0x278e55d82f48fdb 0x2ace4f982d51565)) (q (w 0x1834419848d1049 0x35422a4abb8c06 0x243425d445586b6 0x2aec24148db91b6) (w 0x120e37d8ab51062 0x1bee3008a7308dd 0x914486c4f30af9 0x2ad61da835894e7)))))))) (q (q (q (q (q (q (q (w 0x120c266852914c6 0xd942274483859a 0x2bce283857a9577 0x56257ac0711381) (w 0x101446e4af780e2 0x6e426748dd87c6 0xa0e0db8282899f 0x134a0ebc1b303ad)) (q (w 0x6d410744d38372 0x84e0da8212841f 0x762108c1b50421 0x6dc14041d98366) (w 0x25160db89448503 0xa82045c0870115 0x6b410042a18892 0x23fe30588fe8403))) (q (q (w 0x16ca280c4d70a01 0xd241b145b389b6 0xe361a5838c86c7 0xe221c5c34b0715) (w 0x135c28143898696 0x141626b85048a07 0x16c22dac4db0b69 0x6bc13945b189b6)) (q (w 0x9be0d7826e84e7 0x151a0e7c1ab039d 0x13642a1454789b2 0x107e1a6841e8a87) (w 0x7fa210c34d0841 0x6ac0e841ff835a 0xd861a4836083a3 0x132a264c1b10991)))) (q (q (q (w 0x12ac4a144cb8362 0x2be607289bc9287 0x11c2473c4af11cd 0x12ac4994afb894e) (w 0x9c60d782709267 0x29e216bc81305ad 0x18544ab4a798696 0x2bf62538a7092af)) (q (w 0x236a4d3c609134d 0x12ac55b48db8956 0x23ee30688fa956f 0x1baa2e9c60f0ba5) (w 0x188c00046eb8c12 0x189631280008c47 0x230dc61b0001 0x19640dd40018c3e))) (q (q (w 0x196632d81ba8c3f 0x6ea32dc65d0375 0x19840dd465d8cbe 0x197e35383548377) (w 0x18021aac6ab06a9 0x1d1c32346018eba 0x18fe390863e8c8f 0x192a324c6ed0c91)) (q (w 0x1cfc378464b8d46 0x1a8e39f86b08cc3 0x19aa332c73f0cc9 0x1d0435c466b8e7e) (w 0x186e3a0861a8d4f 0x197a32cc7410cb1 0x1ccc000465f8e82 0x196e399865a8003))))) (q (q (q (q (w 0x1b1a354c7330d51 0x1c6432e46ab8e32 0xd5638c83548cbb 0x1af2322c6e10c89) (w 0x1b8431146b18dc2 0x1ab637086ac8c47 0x19e231dc6950c75 0x1a5431246798d2a)) (q (w 0x6ce0d9800e8c4b 0x3a0dfc1bf001d 0x6d400741b98372 0x6de0db800e836b) (w 0x3a0dec1bd001d 0x201400746958f9a 0x1af6408800e8d73 0x3a363c80d001d))) (q (q (w 0x205400746e18f5a 0x1bc6404800e8ddb 0x71a007c767001d 0x2c0e34007800e) (w 0x3600681c68017 0x132a0e3c34f0991 0x13540e344c9869e 0x132626a84c8838f)) (q (w 0x29b2265c609127d 0x181c57e4719895e 0x1cce30388da8e43 0x1bea39fcad30905) (w 0x1d0624987af15de 0x1d1e241873f0832 0x1d761ee804b0d0d 0xe443b3c08b07b9)))) (q (q (q (w 0x12bc41087cf07fa 0xd6c1ec47ad895a 0x10c43d687468f9b 0x20ca3a3c73f0906) (w 0x20164ba87ad8c12 0x120c21688230e8e 0x20261da8a2e8e8f 0x1602360c9970d81)) (q (w 0x157411981c10a22 0x2b22408ca45101b 0xadc4a248158232 0x24fe05d845291b7) (w 0x29b63a384cf0b31 0x175a564c3590892 0x1cd42b685f10672 0x2a8c48389c31316))) (q (q (w 0x10945644ad38cf6 0x1c0db4ac986b2 0x1d4c3e74afd8016 0xe4c1ee806902ba) (w 0x2ec34383fd02d2 0xb454a89e501aa 0xed41ee415d88a6 0x20843e783fd0116)) (q (w 0x10643a084ad095e 0xc2c1a147538186 0x133c3a9859a95ff 0x29b44118ac90e8e) (w 0x11bc08c87ae8ea7 0xb5453f4a6d8926 0x1d9e3b387ce9603 0x1d4a581c3bd0afd)))))) (q (q (q (q (q (w 0xdcc48c4753900a 0x175421f821b03c6 0xbdc2b5856d0bae 0x270c47981490296) (w 0x1d2c3a4864b0c62 0x13d429a85f30e9e 0x1ebc41683110232 0x209c24983b91502)) (q (w 0x20ac1d487eb103e 0x1554522464b9066 0x13ec27e89188e93 0x167c0ae8822900b) (w 0x5763a38ac9099e 0x2b062498ac10be5 0x12bc582c9070d2d 0xcac4f987cf14fe))) (q (q (w 0x25d44198831065e 0x2c1c325881c960f 0x172c0e182850a22 0xd5c24989750f5e) (w 0x20c42d087471046 0x27940b487531052 0x1d0441145119592 0x1a841a2464b8832)) (q (w 0x192c2578aec8e83 0x10c43b3464b9046 0x29b425684af1042 0x2074560874312c2) (w 0x208c1da83b90c96 0x14442db88330832 0x1d4c0ae85a11592 0x144619987ce82bb)))) (q (q (q (w 0x20cc41685550df9 0x2b2441886030c16 0x1bf606a84528c97 0x192e32585b70f59) (w 0x57233bc6230ced 0x2b2423e87530c96 0x1024481882c82bb 0x192e2218a628813)) (q (w 0x1d4e2cd84450b3d 0x194e1e7865302b1 0x1d6c36e8aef08e1 0x5643e747678702) (w 0x29b602683a694c7 0x2082560c3df07b2 0x20ac22783650ece 0x2aec41047679046))) (q (q (w 0x1ebc3b38ac9895a 0x11ec24784431046 0x1604119855c8ecf 0x1c3433d455d8af6) (w 0x2bb6415882d1506 0x1d9a583c4251575 0x1d9e1ac815d0e8e 0x2b8a584c3170c4d)) (q (w 0x10643ac4b0b8b72 0xfbc4e1856e8eb3 0x17d43b488d30e96 0x27942f58a570336) (w 0x295e18c85f48337 0x1f3c54589610e86 0x124c3d785350336 0x26ac3a086de8337))))) (q (q (q (q (w 0x15fc1228aef08e2 0xee43d7819b105a 0xe042f583bd0926 0x15ba3a0c9e502d2) (w 0x1d043b34b0d849e 0x25da3a0c7471056 0xd12587c3fd076a 0x2c3c410495b92b6)) (q (w 0x1d063b3815d0e82 0x2aaa108c04b0421 0x2c141a34aab8656 0x2c4631286cc961f) (w 0x2c00680070d0d 0x2c5620c859c9627 0xb4c1384b1784be 0x1d04248883284e3))) (q (q (w 0x14d43a247418ece 0x2c6e415882d1633 0x2a024fdc9fb05ed 0x9144ad4b1d8a0e) (w 0x141c2bd85810a66 0x2c7e29a882c92b7 0x1d063b3874113bd 0x22c078843108b1)) (q (w 0x1f3c1fe836507be 0x208c25684af1042 0x5743b3874108fa 0x20b458588308e83) (w 0x123441986050c06 0x1d9e0ae874106b2 0x20b43018b1d1061 0x1d1c4ba89031066)))) (q (q (q (w 0x1d043b3840902ba 0x270c46e8a9482bb 0x123c4d585f30e96 0x57441785a30886) (w 0x20b41ac848d1066 0x100c54a44099052 0x1d1e20e8a788e83 0x1d9e256846f08e2)) (q (w 0x1d0246ec35b0791 0x20c420487418886 0x1d542f9440986b2 0x17ba4efc9ab1207) (w 0x2acc1a14b218a66 0x17cc3a786a108a6 0x20bc2d184431356 0x123c261816902ba))) (q (q (w 0xd64418848d1066 0x277c41944098812 0x20c441985a31357 0x20bc1ac848d091e) (w 0x2b2441149df82ba 0x110c20489df1593 0x1b52204c35908f6 0x18a236ac5350702)) (q (w 0x25f44d58aa30b12 0x35457782b91036 0x178c15f87af08a6 0x123c2248443091a) (w 0x20bc1ac847b1046 0x2972314c40902ba 0x110c23d86291592 0x26ae20483590892))))))) (q (q (q (q (q (q (w 0xd642248ae30e81 0x277e58283428e83 0x9142fa85330afd 0x1f3c3a08a529593) (w 0x26ac31484af08a6 0x11ec41184430812 0x1b0c1e7440986b2 0x20542c4846e88f7)) (q (w 0x16242f946298be6 0x20562998ade8e83 0x168c18c895d0be5 0x26ae0ab87ce92bb) (w 0x14c4529c22d0abd 0xf442688529160b 0x2a9a591c44f1576 0x2a9e15f8ab305aa))) (q (q (w 0x68c3508b010f19 0x25742f988d30e9e 0x234e0b485a30632 0x1632580c0d508ad) (w 0x1ab43824b258b42 0x150c35687148e0b 0x1c40ad4b27844a 0x196438185009653)) (q (w 0x2cb602686869657 0x131c47f89c91505 0xc2c4ef48ff8b46 0x150429f89189393) (w 0x2cc629a856a965f 0x114a599c29b1625 0x16842f14b358832 0x2b7a59cc2bf166f)))) (q (q (q (w 0x4643144b3b8b42 0xd1c31685708c53 0x2cfe08a846e967b 0x25725a0c9e50811) (w 0x20b40b4857f048a 0xee43d7883311a6 0x10241de849312ea 0x2d04418815d105e)) (q (w 0x2576279857a91a7 0x1b644798b418baa 0x2b7441646d988da 0x10642274b439042) (w 0x11b45a3c35b168b 0x25845a5c8d51693 0xecc36c4b4d8d7e 0x8742a346d986f6))) (q (q (w 0x2d462908b4f8a36 0xd6426285bd0b31 0x15ec29985550a36 0x11b425b841907c6) (w 0x1c2c4aa85d509e6 0x2a8c3ad88f3132e 0x255a5a9c38112f6 0x15fc3d78245030e)) (q (w 0x17f41dc8499060a 0x2d241e449578aaa 0x12dc37186bf12c2 0x14241178b129693) (w 0x2d241f1857b0afe 0x289c2104b498bfa 0x2d41f383e516ab 0x25542368471096e))))) (q (q (q (q (w 0x14cc28d870f0dba 0x2d4e5a9882e8e1f 0x2d5e26683b91489 0xd645ab86d90a51) (w 0xb342418419084a 0x20bc4188b531056 0x17f414b8b488db3 0x131426783810e1e)) (q (w 0x120c2cc859d1056 0x255c1ac8437084a 0x209c5a186d90b42 0x20cc4118821103e) (w 0xe0453a46d9905e 0xd8e00c83628e1f 0x255e1f583cb11aa 0x24f427981c909dd))) (q (q (w 0x27cc40e82690bb6 0x1f3c199832f1036 0x17540f3850094eb 0x23cc26385871216) (w 0x1c0c3898b5112f6 0x1c3c20d865f0d52 0x1406551870b0702 0x176c2748ab308ad)) (q (w 0x29140be84f314ea 0x140441585490af6 0x12dc1f183e707ca 0x29c434288f312aa) (w 0x209c300897b0eb6 0x2b744168833103e 0x9a440d47039062 0x1e32559c333103a)))) (q (q (q (w 0x1c0c4124b4381d6 0x208c41286d91042 0x6431286b48db3 0xf2c4ab841d007a) (w 0xfac236847111aa 0x255e07584528e07 0x2d2624b849906b1 0xf34087806902cd)) (q (w 0x115c20c835b08de 0x5f43e780eb12ae 0x1e341f584bb16a3 0x1b14551899708c6) (w 0x1eba5a9c75b12aa 0x255c3e78a8b092e 0xd64415870f0832 0x17f25abc5550a92))) (q (q (w 0xd1c1828aa70546 0x96c12c8b13068a 0xfb42bf8769048a 0x2d42553c4bb07c6) (w 0x2d5c5538b51896a 0x1e344108b53105a 0x265c30086a108c6 0x1d6c4aa86c51546)) (q (w 0x126624c87ec96a7 0x2d5e08a8b490f5d 0x2d4e4188b531045 0x12ec4ab81530f9d) (w 0x255420c84710796 0x1d6c38789970d8a 0x12ea0a9c3811546 0x265c362895516a2)))))) (q (q (q (q (q (w 0x11b25a8caa30eb6 0x10645acc52906f6 0x20ca5adc483099a 0x1b6641286d916a6) (w 0x17f25a9c41908b1 0x61c2d087af0646 0x9642798b130baa 0x1da42bf857b04b6)) (q (w 0x23cc25b83e307da 0x1d6c4bd8a7112aa 0x2d6c5224b5d9066 0x2d8612c8b1296bf) (w 0x14025b1c18d0f19 0x140625b83e707ca 0x17ba5b2c18d0685 0x168c5524b679316))) (q (q (w 0x14cc166882f16d3 0x15c40f185d696d7 0x13d40e344ff89fe 0xa24146858f0bae) (w 0x1ab437984ff0376 0x17bc2f985410a7e 0x262c4e1845f08b6 0x19ec56e872911e6)) (q (w 0xfac2d1897b1546 0x2cc16182ae89ff 0x73c53c81bb015a 0x138c2a0835f03ba) (w 0x13242b585711562 0x20a433386f309ea 0x2d6c237865f0d5a 0x270c22f845b06fa)))) (q (q (q (w 0x29dc3428a37132e 0x25ec551867b15ba 0x10645b583eb0c02 0x20b427f882f0906) (w 0x20ac413881f0fd6 0x14d42f740ad9062 0x262c2d184ff0587 0xf0c36c437d9546)) (q (w 0x20c41be84690966 0xdf6413881f0fd6 0xdf4333c1690975 0xdf61f5875b12aa) (w 0x115c22780bd0869 0x2dbe25986d896db 0x2dc62f9817d158d 0x2a8c4c58b6f0b46))) (q (q (w 0x15245534b6f9062 0x17cc1128542954f 0x20cc2d182258bde 0xf943548713154e) (w 0x207c4138b6f0976 0x1804350882d0786 0x116c22f8aa31316 0x1d9a553c82b1062)) (q (w 0x4545568159002a 0x6740cb87af0f9e 0x5a425d83ed0ed2 0x150a0cbc7eb104e) (w 0x1d431247138e26 0x1f3c1ad8121079e 0x1fac40f8957089e 0x1b741c084710d8a))))) (q (q (q (q (w 0x1c3c20e84190eb6 0x2a9c0a983e50d5e 0x116c231878d032e 0x11a440f882708be) (w 0x255436e865506fa 0x2d720cbc8310eb6 0x28923b3c8330a92 0x168c2ea85ef09e6)) (q (w 0x262c4bd88f30ece 0x255425b83e31546 0x14f40dd47678eb6 0x17bc2f9828d03ce) (w 0x168c53786ad0baa 0x20ac38785010836 0x12dc1f383e50ece 0x2554479898b032e))) (q (q (w 0x209c3ad897b1546 0x20b441887eb103e 0x13142c7419786fa 0x175c539834686fb) (w 0xc3440e832b13e6 0x1d9e07781d68a03 0x57c2294a738056 0x2d760778456954f)) (q (w 0x1d6c4aa86670db1 0xfac23484b30786 0x54c0564667905a 0xfac41884630f1a) (w 0x1082056c667105a 0xd543e7811d0d96 0x265c1f2895708e2 0x1c3c55181530832)))) (q (q (q (w 0x54e40f88270702 0x1e340a982cd1055 0x20bc22f845b08c6 0x12ec1f18b5e8843) (w 0xd642068ae88ccf 0x1b662418b5f084a 0x1d6c4cb89550cce 0x54c415882f1546)) (q (w 0x117c22d84630f1a 0x20c40cb80ad0842 0x54e2128452815b 0xd8e1e583630791) (w 0x20ba210c0ad15b9 0x15544194667859a 0x10dc21d83590bde 0xf9c1f28b550a66))) (q (q (w 0x255423884b7016a 0x2a8c3ad89971316 0x199c41583810e1e 0x1b62333c81f104e) (w 0x20bc5518a71132e 0x2b4210882d0cce 0x10ec5a046d9832e 0xf8c1f383e516aa)) (q (w 0x255423884b7016a 0x2a8c3ad88f3132e 0x20ac1c0870f12f6 0x207c41386670db2) (w 0x20b405681971062 0x133457540ad8842 0x10860be8510832f 0x14a2288c0eb02cd))))))))) (q (q (q (q (q (q (q (q (w 0x10942cc4667899a 0x16625a0c5bd0db3 0x2dc20f4b5f8832 0x120a5b7c58f0b1a) (w 0xe542944b73885a 0x1041c64b758a96 0x2a7a1c6c3cd0792 0x2a7e57380f501da)) (q (w 0x26aa573c42f0d0d 0x115a4d5c0d501d6 0x2de62708b7786b6 0x17ca5bdc6270e0d) (w 0x2a8c4c5890b0676 0x2a04274844e8677 0x133a485c42d16e6 0x10b42cc890b0906))) (q (q (w 0xcec2d085a3105e 0x12dc1f18a710bd6 0x1eba19dc75b12aa 0x20cc245890b830e) (w 0x2b744168a710676 0xcee05688231062 0x25462f989510971 0x2074188826913fd)) (q (w 0x43c09a813d0f5e 0x3bc1cf881b08f2 0x1d44229802d0d0e 0x27fe2d184630f1a) (w 0x71c11286d116dd 0x263c37987150d92 0xea41ac42258d5a 0x14544ff8423044a)))) (q (q (q (w 0x116c22f881f104e 0x13742d185611046 0x121408887ae844b 0x29ac03a83590c2e) (w 0x1f3c08783cf0072 0x255c4d5835b0d0e 0x1d44229844f005a 0x118c3c687eb103e)) (q (w 0x1a842d185008223 0x12d44bd88f30c02 0x1b245b7851706c6 0x14ec32f898f0d66) (w 0x1b142f785f30a66 0x2a8c3ad87291316 0x1374112882b12f6 0x116c22f881f104e))) (q (q (w 0x27fa112c82f0b46 0x17bc299852908ea 0x289c5b743638b46 0xd8c41584c70a76) (w 0x2a8c394898b0bde 0x89441484d112f6 0x207c413882f0b46 0x89622d845f1046)) (q (w 0x12ec0ad83c70221 0x255c3e7845301aa 0x263c0be84630f1a 0x207c41385ef0a76) (w 0x255c3e7845b08be 0x180449484630f1a 0x25543628aa31316 0x97c4be41118eb6))))) (q (q (q (q (w 0x4442d085d10b3a 0x3bc40d8b731056 0x894216845301aa 0x118c3c680ad1046) (w 0x2c42088c8310676 0x16342c78b6f016e 0x139c01c85cf039a 0xd6c343881b09c2)) (q (w 0x114c227802d01de 0x116c3f5881f0ea2 0x208a112c4630f1a 0xd8e41980ad1312) (w 0x262441941118222 0x209c28a84ff0a03 0x2b441187eb103e 0x20bc088882d1062))) (q (q (w 0xb0e2d182c289ff 0x3ac364c17d0f9d 0x20ac16183628da3 0x2a8c4c5882f09fe) (w 0xd8e4188111105a 0x1ebc27fc1351465 0x1f3c46a817106f6 0x113c4ab8a9f06b6)) (q (w 0x12ec1b1842d08a6 0xfac3ad86c512aa 0x2b44118111105a 0x20c419d84630f1a) (w 0x4464ae84e0815b 0x199c19dc3b50fd9 0xdac22b4363899a 0x27fe33f815692bb)))) (q (q (q (w 0x1a1a513c697068d 0x312588c0ed01ca 0xb4c2654b7d8196 0x146417944cb849a) (w 0x2dfe18688e48a33 0xd025c0c5d10be5 0x16b459782d3049a 0x2e0e2fa85f30b5e)) (q (w 0x2b605688d31049 0x2cd2469c4930811 0x10642c84b8581aa 0xfbc1278570970f) (w 0x2e2e5c2846e9713 0x178c56382bf0685 0x14ac0fc82f2971b 0x207440d853304d2))) (q (q (w 0x2b1c19783330c66 0x2e3e551868b0f9e 0x2e46244848506b1 0x294a5c9c1870f5e) (w 0x294e2948531077a 0x17cc15f85a10bc1 0x1b94350898b0686 0x256c1f184bb0dde)) (q (w 0x196c336820092b7 0x2e5e07a895c972b 0x2e3a4adc50712b5 0x2b4563895b09a2) (w 0x243c25d4b99905e 0x20b45cec3eb1737 0x2e4c41288331732 0x7bc2f34b93904a)))))) (q (q (q (q (q (w 0x2e7e0c384ba9733 0x2e4e41189891725 0x75a382c7050a05 0xcbc5594ba1805e) (w 0x13bc5d084ec9567 0x2e8e1bb89189743 0x15f45d0825b0ed1 0x14cc283895b031e)) (q (w 0x2b1c19986331636 0x2c744164ba58f9e 0x2b25d3c3e307d6 0x2e325d2c833174a) (w 0x17cc2d086010d42 0x2e36551898b158e 0x5a40c68b4302cd 0x11e41d2804d171a))) (q (q (w 0x164c087841914d6 0xcbc559881d05ea 0x1f3c05683c3158e 0x1a2c4bd8729098e) (w 0x2e9441588291546 0x25545cf43a59066 0x178a5a1c3eb0eb6 0xe925cfc343057e)) (q (w 0x20bc5c984d31312 0x29221d2c823104a 0x2e4e2838ae3088a 0x15ec0f78b610825) (w 0x5f425d4ba58afa 0x2eae2a585289753 0x29225d6c0f712b9 0x141c5718baf8892)))) (q (q (q (w 0x2a525d9c0ad1763 0x13445ba83c3145e 0x152c2bd4bb39766 0x2ede2e485e2976b) (w 0x2ee63ad89551751 0x20945d9882d07d6 0xd625d9c823074a 0x26245d94bbb8a9e)) (q (w 0x2b9c2274bb39046 0x2ef6186834295cf 0xd12382c1e50e09 0x1cc30b4bbf861a) (w 0x2f064e08aad0166 0x17825e1c25f0579 0x2ee25e2c5c305b2 0x2f025e3c0ad174e))) (q (q (w 0xd6c1af845701aa 0xea41f384e1131e 0xd6425d85a909e6 0x5c42c685931492) (w 0x2a543d784190886 0x1b8c51b87291722 0x20a4263890712f6 0x1fac40f8827178e)) (q (w 0x20ac41780ad0786 0x208c5d989891066 0x28ea1d2c3a5104a 0x1940514bb3872a) (w 0x2f1e23e84089783 0x17d21d2c3a51046 0x19ac0ff4bc98ace 0x16325e5c61f0cd7))))) (q (q (q (q (w 0x23c25e6c97b0e52 0x10644ab48f180e2 0x6342c9878d179f 0x2e3c5598b8d098a) (w 0x2f464bd87290f9e 0x20cc41280ad105e 0xd5c5908ba497a7 0x29242f385a10b8a)) (q (w 0x2c86419850715c6 0x2ea641683eb1751 0x1b8c5e983c31642 0x2b441289070e86) (w 0x441f38a789643 0x109c0be86870e66 0x8342f783590b52 0x14c440e85330a96))) (q (q (w 0xdec091811d0a52 0x2a5420c8a7708de 0x20cc1e187eb104e 0x1d6c36e89070e86) (w 0x2ea4268882f074a 0x2f4c48386e31642 0x2e2c0ab4b21904a 0x2ea616c85e29717)) (q (w 0x2e925e9cad51625 0x15ec2f385c30772 0xf0c2a4850715c6 0x2d443c64bd5815a) (w 0x12ec0b48add031a 0xfac1d289070dc6 0x20945908bd5105a 0x14345cc857c96a3)))) (q (q (q (w 0xcec2944b998a92 0xb845b1433b8a92 0x177c2f385c31626 0x14cc2a8856b09e6) (w 0x2d0c24c87ae97ab 0xfac37184bb17aa 0x11a4268833b105a 0xe94483871b0786)) (q (w 0x2b44128b2116a2 0x2c86114825c8933 0x14a25a1c3570811 0x152c1da8b5189a2) (w 0x14a25eac4090a0e 0x10241de83b509d2 0x29241d2846916da 0x2f5e24c80ad1686))) (q (q (w 0x297428781c30b91 0x29245ea8bd717b3 0x25d424c8b43015a 0x161c56f44998932) (w 0x20b457683eb0a6a 0x20bc1d2870f0702 0x14ec3524adf9056 0x146c1af835d0086)) (q (w 0x20a426384e10a42 0x1c2c57d8adf0a0e 0x106c20e86dd146e 0x1c3c3ad897b1546) (w 0x2b43f5881f104e 0xe944158381105e 0x2e944164adf89e6 0x17142f785330a6a))))))) (q (q (q (q (q (q (w 0x177c2f383570b42 0xf0c48387431492 0x20cc56f882b015a 0x18ba56fc499104a) (w 0xc94589462f87c6 0xdbc38143238646 0x141c41688d515ba 0x2b43f5881f09ba)) (q (w 0x1b7436288250702 0xe9424c882b0eb6 0x2d143874703905e 0x20a426384e106b6) (w 0x20bc4bd8a370e06 0x13cc1d284991056 0x2d165ab87ce8e07 0x1c125d2c55717a5))) (q (q (w 0x23542b7856b06e2 0x14cc5d2882d07d6 0x13742e6881f104e 0x13b41f188dc8e0b) (w 0x1c145a5882d0af6 0x1b7420d83590752 0x1d6c387871b0d8a 0xe04269882f120e)) (q (w 0x20941d284991056 0x1c0c2ef85c30b82 0x4a2382cadf015a 0xc0c322832115de) (w 0xbbc40e81ff0cde 0x177c2d0858f04be 0x43c0fc821d0086 0x1074238851b0a42)))) (q (q (q (w 0x1c3c36e87290e16 0x131c3ad897b1546 0x2b7c38187051052 0x20ac1c0882f015a) (w 0x20b2190c3a50932 0x292420485070336 0x2b41d284991056 0x66e41983211686)) (q (w 0x14cc088835b16d9 0x28dc3858a890a36 0x131c4bd8aa315da 0x11a4419819b1052) (w 0x12644158381105e 0x25d41908b43074a 0x106c3a341118642 0xc861f185808337))) (q (q (w 0x25ea1d2ca891769 0xf8c2bf44998e52 0x1c0e2dd8ba88c8b 0xfb42bf82590ed1) (w 0x10cc2cf470587c6 0x2376186895a8e8f 0x242a4adc5330bf9 0xd4c28143238646)) (q (w 0x36c0ab43538b62 0x166429a8b3a9217 0x2e9c28384e9105a 0x20ac1e184f3152a) (w 0xd6256fc44f1066 0x2cee58e8aed8772 0x2892598c3eb1661 0x1d0c25b85ef07c6))))) (q (q (q (q (w 0x2b8c2d089070dc6 0x2b456e882d0a0e 0x14cc5ad4a25904a 0xfac598856b1056) (w 0x1d6c416871b0dba 0x2b42798507120e 0xf22598c8250222 0x2d45aa83e706de)) (q (w 0x1c3c29d8afb0872 0x14cc5ad882b0702 0x1b742ef85a10bde 0x241c3ad87430d8a) (w 0x4442c2881f104e 0x2cc45128825015a 0x133c5af870e944b 0x25f440d4b319056))) (q (q (w 0xb7c5b142b7856e 0x28942874b4b9626 0x2d8e0568a671066 0x2d2c11483b90afd) (w 0x131427083c50976 0xd641bd85290a5e 0xb3420c842508da 0x299c5b18b310906)) (q (w 0x209405681110bc6 0x1d6c36e89070dc6 0x2894414897b146e 0x2d621e2c4f31066) (w 0x120c5acc4190b2a 0x2e9620c8a9496c7 0x14cc5b1882b0e1e 0xf0c1e285a10bde)))) (q (q (q (w 0x1b7448387430222 0xf164198a250eb6 0x14cc3ad86dd16b1 0x16842f785351056) (w 0x120c08889070e86 0x16842f785351056 0x2b408883c50bbe 0x289641989070e86)) (q (w 0x2d525accb630221 0x12dc1e4843906de 0x1da40f78b6096c7 0x2d8c1f183ed0b06) (w 0x1c3c29d8afb016a 0x20b45ac882b0702 0x16ec2f78533144a 0xf142ef85e70b42))) (q (q (w 0x1b8c3a186c50dba 0x207c41389070eb6 0x20cc05681110b0a 0x2dcc56f43c5904a) (w 0x2dcc4114583885a 0x2b7e08883c5144b 0x133c2cf825f056d 0x20ac29a882d1676)) (q (w 0x16e415f85ef15be 0x160c2ef85e70b42 0x2b4216845301aa 0xf144118833104a) (w 0xade48387430222 0x12ec2b5832312b5 0xfac48386e30e36 0x177c2798a67104a)))))) (q (q (q (q (q (w 0x2b415b81110b6e 0x160e2ab85fc878b 0x2cc2191cb4b0646 0x177c1e2882d0a0e) (w 0x2b415b81110b6e 0x17f43828b3292b7 0x256c41147058a92 0x243c25d87051312)) (q (w 0x20941e2882d0646 0xadc2db85e314ce 0x4440ae80ad0222 0x4461bd87cc815b) (w 0x13b215bc3110c51 0x22c53143c586ca 0x3c44de462980d2 0xd6449887cf0116))) (q (q (w 0x1d5a382c3dd00d2 0x2bec23681230832 0x2584382837b073a 0x12e437786e31252) (w 0x83a382c0ad1042 0x1cec1ee4757845a 0x29dc54f8b348e77 0x1f3639d837b073a)) (q (w 0xd6c41484c709c1 0x298e1ec897712b7 0x106455d895b089d 0x298c1bd8a7712b7) (w 0x28dc3e6882b15bf 0x2b4410872112f6 0x2be43434afb905e 0x250c298878d041a)))) (q (q (q (w 0x25dc03484d106b2 0x279a106c3dd1586 0x98c0e581cd062e 0x298455b82b10686) (w 0x20a406a8b110f1a 0x11b420c8abb08a6 0x474106837b073a 0x206c3e78b8b0242)) (q (w 0x1a144b0832b065e 0x1b8c40e86a11252 0x209c25c87050dde 0x2b441087eb103e) (w 0x13cc57d4705905e 0x152c375882c9287 0x13441d485290a66 0x209c4bb820d1052))) (q (q (w 0x25f2106c7eb103e 0x2c442708a610b16 0x114c414835b01aa 0x29dc20c8abb089e) (w 0x206c106837b073a 0xdcc091881d0656 0x1f345c684bb1716 0x2b44108adf1056)) (q (w 0x241c371894309e6 0x28dc3ad86dd0caa 0x2462106c82f12f6 0x196433846eb83ba) (w 0x248c22b425184a2 0x834419465986ce 0x25f42c584e0841b 0xdec40d856314ee))))) (q (q (q (q (w 0x14a43e682b90e66 0x20b429a882b171e 0x20a42f382bf0af6 0x2b44108abb09a2) (w 0x114c06a844f06b6 0x25ec51b8a49088a 0x241c3a185ef0a66 0x8342ef85a1105e)) (q (w 0x170452e420d9066 0x1524338c3590b17 0x25dc26885290a9e 0x1f3624b83588e67) (w 0xe442388aef0f5e 0x11b2399c73306f6 0x1ebe531837b12b6 0xd1c538821f1745))) (q (q (w 0x206c131817d0686 0x114c55982b90f9e 0x78420c841b0752 0x139c2c6858f06b2) (w 0x20a45b684c706b6 0xf142d085c1057e 0x1ebc27985df0bce 0x209c399882b09a6)) (q (w 0x2b441087eb103e 0x241c34b820d08d2 0x1ca451b875b0dba 0xf820f0c82f12f6) (w 0x29dc588837b00f6 0x10645b68457082e 0x209455d83650a0e 0x5f45e8420d88d2)))) (q (q (q (w 0x20bc48386e30976 0x20cc41281e107c6 0x1a8c3678466882f 0xdbc5b68361086e) (w 0x138c270801f06b6 0x83441484c708cf 0x1734417882109e6 0x2dc2106c78d08d2)) (q (w 0x20aa367c5df0b42 0x25ec51b8417041a 0x63441986cf096e 0x7841f186e30976) (w 0x209405689070e86 0xd942218b6c841b 0xf4451d44179576 0xc8a367cb6d06b2))) (q (q (w 0x17042c585e314ce 0xc8e20b84d10d9e 0x142c22b8a7309e1 0x1f3a367c365078a) (w 0x16842c7817d1566 0x131c23384f30bbe 0x20ac26986cf1052 0x1e342e6882f0646)) (q (w 0x12ec1068821031a 0x1b8c51b8729096e 0x7841f1890712f6 0x78641280ad08d2) (w 0x83603f807b0d0d 0x14b4012808b11d5 0x109c236837b07c2 0xc8e22784570832)))))))) (q (q (q (q (q (q (q (w 0xc8e19183d10a51 0x208425d86e312c2 0x2d9a233c3e3015a 0x12ec23386e50a66) (w 0x1adc1c5446787c6 0x241425d452d931e 0x5943b487cf02f6 0xf841f18069041a)) (q (w 0x2b4410839907b2 0x242453146b781aa 0x1b8c51b818d071e 0x25ec3c6835909e6) (w 0x134c36783c5120e 0x108c22b86b71056 0x20bc55d8365085e 0x208c41280ad1042))) (q (q (w 0xc0423c46cf83c2 0x12c343820f085e 0xd62399c65907ba 0x271c54b881d8892) (w 0x8b439989890776 0x1cce1cc85290a62 0xd5c2f7855d163d 0x20ac2ef8a490b42)) (q (w 0xd6c57348eb9066 0x131c53184e10736 0x262447549058cb2 0x20bc415890509e6) (w 0xe4135862491d7 0x2a7c35a85931036 0x115c1b0841901de 0xd6c1b7801f089e)))) (q (q (q (w 0x1fac40f84e109c6 0x16343688b348d6b 0x1ad427985df0b42 0x12ec25b818d0f1a) (w 0x242654f8a708da3 0x1ca436883e311d5 0x25ec3718743146e 0x1ccc41584c7120e)) (q (w 0x20bc41180ad1042 0x784367882909a2 0x2cb41ef41e1904a 0x1b3e1b289770cb2) (w 0x1b3a296c0450a59 0x1f3a368cabb085e 0x2f422b473382b6 0x1b3e55d83650d9e))) (q (q (w 0x1cca475c0ad1042 0x1cce03480d502ca 0x248e05684171041 0x114c41984271775) (w 0x12c3998b6b0d0e 0xf7429485310e76 0x1cee05688210cb2 0x106422987511211)) (q (w 0xdec1ce846d0d0e 0x2b441086590e76 0x1cee3ad86dd0caa 0xf441ce8a9f08ad) (w 0x12ec2b585330a52 0x2b4410873b07c6 0x19ec4e1875b12aa 0x248c41484d109ea))))) (q (q (q (q (w 0x7844188825105a 0x12c1ee473b9046 0x24261ce85310097 0x114c3a88a9f0e09) (w 0x20cc4848687084e 0x29142a5854906b2 0x2b441088310cb2 0x168c233470589a2)) (q (w 0x20cc2a4832288cf 0x12ec371896108ce 0xffc3b48359031e 0x134438283e3080e) (w 0x2b441088311246 0x209439d882f1046 0x2dac294432383c2 0x20841cc86d109a2))) (q (q (w 0x10bc35b4467815a 0x20841b28abb08ae 0x205429446b7815a 0x1adc41484d109ea) (w 0x20bc2d1846707c6 0x2b441083991062 0x7844128501105a 0x1adc41244678646)) (q (w 0x15245b488328a03 0x140426885290a66 0xe6441781e11062 0x119c05688210646) (w 0x115c588878c8647 0xe445d5446788c6 0x63c5ab8b8a8a03 0x17542d1883314ea)))) (q (q (q (w 0x2b441083c509e6 0x24a4342896111e6 0x12dc37786e30dce 0x208c4178831104a) (w 0x2b84203876907c6 0x134c47581e106ca 0x1ade05688210646 0x115c3c680030ecd)) (q (w 0x2aea368c46308ce 0x2b841ff83590846 0x7b436886b70d9e 0x20941b283c509e2) (w 0xc8c26981e11062 0x17ca35bc0ad1042 0x1ce425c46d18b46 0x7c35983608dcf))) (q (q (w 0xfc42d284e30cbe 0x2ac457884f507ea 0x2b440f8827105a 0x16964bd8a371052) (w 0x1f3c1ee808315d1 0x14cc28d817d06f6 0x12dc2d28705948a 0x131c056882114e2)) (q (w 0x2a8c38589070dc6 0x1eba2d2c8311052 0x2b4410882d09ea 0x25ec51b875b0dba) (w 0x1cee411882f1052 0x106423589ab08a5 0x173c299858d0a36 0x1cec38287af148a)))))) (q (q (q (q (q (w 0x208c2d284630f1a 0x195426380ad1042 0x1ca451b875b0dba 0x20a4551870b12f6) (w 0x2412382c82f1062 0x89420c858d0b9e 0x208438284690b4a 0x1ca451b84c7015a)) (q (w 0x20bc418882912f6 0x1da44ab8912844b 0x20b42c684070832 0x1e3435a84f50b9e) (w 0xf8c25b84bb08c6 0x131c0568821044a 0x1ca451b89070dc6 0x20bc418882912f6))) (q (q (w 0x209419186b71056 0x93431341e183c2 0x72c27142258492 0xb345ad432389fa) (w 0xf722d2c4831526 0x1ade10686b586f6 0x120c20c843114ee 0x20cc0f08a250e0b)) (q (w 0x1da41f180ad1042 0x209448784b707f2 0x10ac1ac473b905a 0xda61b486870906) (w 0x1d46541875908d9 0x189c383873106a5 0x15ac2b781e5043e 0xf8c36743538526)))) (q (q (q (w 0x209c26e83530ecf 0x1ba44e185850fd6 0x1b944c585ef0bea 0x1cbc2d843538a6a) (w 0x1ad43a846e98d5a 0x10b42188823041a 0x1c2c2f785a10b32 0x1d6c55187430dba)) (q (w 0x208436784cf120e 0x20b44158535015a 0x12dc1f183f90ed2 0x2094419873b121e) (w 0x2d12397c82d03c2 0x11bc1bd83e10116 0xd94371896108da 0x2aec20c84311526))) (q (q (w 0x100458383588e77 0x1d460c786cf0ed2 0x12dc1f186cf14b9 0x16dc0568821121e) (w 0x20940f088310e5e 0x243c3b384b68e5f 0x1d9e41280ad1042 0x241c39a89f30bb5)) (q (w 0x13d448784b90842 0x1cbc3b3882d1052 0x16944154421904a 0x20b4371896106a6) (w 0xd4e05688211066 0x1b3c1f187510975 0x2b441083530b4b 0x1cbe59a846e86a7))))) (q (q (q (q (w 0x1d46149843d0dd1 0x1a1c3b3c39d07b9 0x10c451e47af841a 0x19643d78768902b) (w 0x16623d7c3e307f2 0x17ba475c4250b72 0x1c123a8c5f50ea2 0x1ebc25d8ae9124e)) (q (w 0x208c2418431084a 0x2094056882116e6 0x1c16419882d03c2 0x1c12482ca771045) (w 0x87c32e4705921e 0x15ac2b7872d09f2 0x10f414983f10b62 0x1d0c27b85ef0ea2))) (q (q (w 0x14d44838b1b0e36 0xd4c41487051056 0x1fac40f88271066 0x20b40f08585104a) (w 0x1cec2d243538842 0xd4c41280ad1042 0xd4c2db8a5d03c2 0x15aa1a9c1e11062)) (q (w 0x241c2f7871b0b9e 0x1f3a27bc5350eaa 0x115c1f180eb1772 0x118c3c683650d9e) (w 0x2b1a2d2c0ad1042 0xd8400e801902b6 0x6ec35981dd09ca 0x87c2d786ad0cbe)))) (q (q (q (w 0x15b42f784b507e2 0x1d0c32a8a370ad6 0x1d6c4bd8b1b0e36 0x1c144158535120e) (w 0x1fac40f88271066 0x13d4056845b08be 0x209421085a51052 0x14b200ec353105a)) (q (w 0x15ac237846d075a 0x241c3ad871b0dba 0x1c161c888ec8a5b 0x14b239dc20d06b2) (w 0x10b421888230f5e 0x209c28a84830832 0x13d40568821103e 0x1b264ab86c88a5b))) (q (q (w 0x2ac4271801f06c1 0x1b2420c846d0a2e 0x15ac29b865f0d66 0x13d440f88270976) (w 0x1c6c371882d1052 0x28dc3ad86dd120e 0x1da359c0ad12f6 0xe4272815b039a)) (q (w 0x2c441ad87cf1036 0x113c4ab80d501de 0x1adc23646c988a6 0x18ec36484190862) (w 0xfe41f887690d5e 0x209c35983e3096a 0x14b441584f5103e 0x20b422f845b1052))))))) (q (q (q (q (q (w 0x28dc3ad86dd0caa 0x2084231878d12f6 0x262441185a5015a 0x20942108353003a) (w 0xe441ec401d83c2 0x2aec2ca83c486a7 0x1d721e2c50715c6 0xd6429783ff0cb2)) (q (w 0x120c2188425059a 0x2584236837b0843 0x1da40c784b90dc6 0x106421284310e76) (w 0x20945b984831046 0x14b62188452896b 0x169603d820d153e 0xe4c54f852d0d0d))) (q (q (w 0xd6431dc5a507ba 0x19640c788eb0ed2 0x241c37184b707c6 0xf1425a84cf14e2) (w 0x208400e81e1104a 0xe7421044b5815a 0x120c21886590d0e 0x10862418425124a)) (q (w 0x145c20c842d1209 0xd6c39984e108a6 0x2d5228bc3d907ba 0x1a1c23680a90872) (w 0xdec1c783931046 0x14cc2bd84f30a2e 0x209c25d83730ea2 0x1b8c32c8585103e)))) (q (q (q (w 0x1b7432a89070e86 0x20a44bd8a370eb6 0x20c4210882b078a 0x145e1d480ad1042) (w 0x145c0c7863b0ed1 0x145e05688210cb2 0xd6231dc0bb1289 0x20cc28b86b391d6)) (q (w 0x20c41e28421099e 0x1aca28bc0ad1042 0x1084267851707fe 0x20c40568821078a) (w 0x20c40f08825096a 0x7bc2c043c5803a 0x145e2218482896b 0x145c35bc4cf0c95))) (q (q (w 0x16dc57183ff06b2 0x15fc11785fc8a2f 0xa542aa8b130d93 0x133c5a0859b06b2) (w 0x2b8c53385e30842 0x20c41e285170b6e 0x2b4410801d03c2 0x1a1c01384f0878b)) (q (w 0x25dc53683de804f 0x1094492451786ca 0x1a92367cabb0d9e 0x6c06e80390752) (w 0xab4157868706b2 0x206c12f80c3084a 0x1744555859b0b32 0x18cc2f785f50b42))))) (q (w 0x207c4138a450a66 0x25ec31585cd0fd6 0xf8c32c8aa31316 0x12e425d845f08b6) (w 0x108448386e3099e 0x18ce05688210d9e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(14,1080987067549220958),(16,62870636630567371377090700),(17,109412682498185),(19,69823804902874545086652554),(22,1720455),(37,936862535503929483),(40,114363102093451),(69,113810124980367),(86,95666102321231),(132,828746454009012360),(136,114363101438023),(161,981886983952629915),(162,123709286916303),(169,16309198998),(174,16309297326),(203,76171477315286115515269330),(205,2332724719933924086383570313297926),(217,91819019944070),(218,94018043199622),(219,98416089710726),(220,124804368777350),(221,14905419600110310195234),(222,95117554827398),(223,99515601338502),(227,194620672491619),(231,1324087979945549830),(232,1324114368224616454),(235,819750800968704134),(236,1035927981128999046),(240,1089994266803961950),(244,132505111175335),(255,1342104577746755594),(256,1342130966025822218),(260,1062978718233223343),(262,932340790176391311),(263,837765199746654346),(264,1053937981860438159),(265,1053944578930204810),(274,15089945614031377539106),(296,277328793864097631546246447120),(304,16616688732438838669006218255830958086),(311,11289668611578937106450),(312,2454453842596057850413397265711122),(313,11289920815357093109778),(320,837769598330101906),(321,1089973376486105234),(336,16645005501),(347,63145348290971402350547985950191345693),(353,114852675792889122835538027),(358,133606569500846),(363,614054529363309102598229131288),(400,132506721845329),(401,13208413748962376736809),(413,9335137998015014060238),(425,1058460275534569670),(426,14794739153262386675778),(432,1468216364308684806),(433,8966180598543021719758),(436,601709892007925292405209022602),(446,1666456664482406450),(452,12175256455500821782538),(453,12175328513094859710474),(454,6775141880085588885621298107613254),(466,8892389116998885998797),(482,1008901982633525342),(516,123708749758592),(523,133056410894543),(527,1522266157712302098),(528,1094507216374456494),(532,133605831172309),(552,115462009725075),(554,14093443095),(563,7305694355398568190041),(573,15680155844453767626766),(577,133606435078318),(588,24898437214),(591,138553499271324),(592,3023201),(602,1085495067505270953),(607,106390195037559123614105625),(612,194621209395299),(613,11806479223655571611689),(615,15705358563),(616,16242229475),(617,16242262243),(635,316950433453541338961670774864),(639,1094495119531548811),(640,1085496717980852429),(641,13282196222757367775272),(642,13282196226605859799080),(648,720663361889706126),(651,8634116677870720508108),(652,94904698711896048877920306),(662,16308682899),(673,13429734148749316948012),(674,2515288693821595292415957181939761),(675,13429788193594314162220),(686,9298244509318241714380),(705,1139544862318100653),(709,1139547611030405333),(722,73449881277341297470611489),(728,13724918087124272185396),(729,13724936101522781667380),(730,13724936103172250435636),(745,1020099166546597750554042433568),(768,28992077918),(779,14351864145614343323654),(780,3121521),(781,14499438098204019736582),(782,297135835857880420980431011864),(783,14315123789751604543522),(784,2312442300355490579888528234397714),(785,14942159955973048975366),(786,15089733908562725388294),(787,15089887040847405711394),(788,708164270802527116120000036890),(789,3449143),(790,3023169),(791,15828247737940170227744),(792,3547451),(793,4929222273379287549047402570432544),(797,837771247731761303),(799,3481873),(802,132506990280785),(803,3416349),(804,3514653),(805,16309305557),(806,3383583),(808,2547999),(809,232756606401022273084432007182),(810,3514655),(811,19261292638),(812,13960339591),(813,14647165183078376472610),(814,14794739135668052885538),(815,14499591248083033849922),(816,3187043),(817,16617053857906804222971012032785301525),(818,3186983),(819,1094504467595583690),(821,1751932143837470730),(824,1139547611030405324),(825,3186995),(827,11326598117525976858630),(828,3350835),(829,28455207006),(831,10589007612394208886816),(832,2941239),(834,3547447),(835,95667310641286),(836,3383611),(837,3416379),(840,1711498159119638588),(842,711649014735487006),(848,3547457),(849,3187015),(850,2028448957264014187361744988487686),(851,3219787),(852,14647165200672710262850),(853,3285329),(854,14942313105852063088706),(855,15052993570294320398402),(856,3318091),(857,136905506963660),(858,114363101986891),(859,133606368133333),(860,1035908187906162790),(862,1089951383434608754),(863,3383631),(864,2842959),(865,3481935),(866,3514703),(867,1080944184179867760),(868,9335151512113102061741),(871,1094507216106021038),(872,14020102025499160502332),(874,2596457948433337590067419230625852),(875,2842911),(876,134156727894229),(878,3514715),(880,702641815480746012),(883,13909421545661928243232),(884,2434178864865468816033824912195636),(885,16617053857906804222948496783695994914),(886,1116972981198831736),(888,1053922586415644778),(891,316946806196426614562297086022),(893,576512435457507354),(894,1720343),(897,136905506611381),(898,1058459725644046478),(900,3383659),(901,3416427),(902,3481963),(903,4722848419712927940687),(905,14610325769466728251436),(908,3357640720225304567830),(910,13651153631026661179442),(911,4722875449008146071632),(912,563003285842886688),(913,16309248150),(914,309520072913306434918288908317),(915,3416435),(916,3449203),(919,1558327940751253530),(921,10552321319519751225376),(923,38690238458685894813351992),(924,3088737),(927,133606435029166),(928,114852675792885822152736819),(930,576529479028686908),(931,1094498968963268755),(932,9335169526511208890573),(936,517250467903357363642553964614383215116354),(937,133605831123122),(938,25569525854),(939,1067455377946534026),(940,134156726853715),(941,28723642462),(947,1058460275534053515),(965,684627416971264024),(982,16912859265),(998,16980213917),(1014,8707921672962785788108),(1016,819735405792378934),(1018,837749804301860922),(1020,927821796849270862),(1022,981864992377716826),(1024,8264852994036614611039),(1026,20106703344301110340738612848971055138),(1028,1728715),(1030,623996742093045890855978270924),(1032,76171477306278366437572812),(1034,16308953235),(1036,1135006073687965820),(1038,2007244),(1128,16309248198),(1129,123706736353408),(1130,12322934001327489499206),(1131,196819561537603),(1132,196819561537571),(1133,837771247530205330),(1134,5050916748228390501086357476565024),(1135,3383655),(1136,2629919),(1137,9150621011627119288416),(1138,576512433376854048),(1139,10551947470165694996502),(1140,708176663915671796788658708502),(1143,932357836364963985),(1144,2596381185873150654672487250575377),(1145,3449209),(1146,3088705),(1147,8264979067335235330075),(1148,1094503917638443206),(1149,2454451367624149564049094705676313),(1150,2596448045819348736853068325781536),(1151,309521584070648513799190675530),(1152,8486484160886587252763),(1153,576529479565557820),(1155,27717009502),(1156,1058470171206344843),(1157,86441664338047417159204889),(1158,132506990280809),(1160,4722803383716452892704),(1162,1950127361886519325),(1163,139104933011640),(1164,2028448957264014187371642338213922),(1165,3481959),(1166,1914086473058533414),(1167,4722911475605470642232),(1168,9150666052579115155654),(1170,132505379938511),(1171,116562259992721),(1172,3547423),(1173,9039999100585275711690),(1174,1080949679992578107),(1175,792347517355773034457127649312),(1176,86441664500191847218667534),(1177,10551974509357457203214),(1178,123159933337695),(1179,123154966257695),(1180,1094477525801844870),(1181,1013423728900579470),(1182,1396182408629731366),(1183,14094327955),(1184,8892366588004559020166),(1186,837771247731761298),(1187,139104596893867),(1188,2629947),(1189,37782510797050629058805791),(1190,1139543212648366288),(1191,1139543212648317130),(1192,316950433269001833483308859424),(1193,132506252337312),(1194,3514721),(1195,14094164121),(1196,123155906568222),(1198,15503376519),(1199,38690238400107759683215386),(1200,3383643),(1201,2892123),(1202,2842939),(1203,309513421755047010233657466894),(1204,123157785616442),(1205,138553498542176),(1206,123159933100122),(1207,3121499),(1208,1134987379708313724),(1209,1008886590141939808),(1210,2072801),(1211,127007553347786),(1212,1843419),(1213,28186771550),(1214,4722789852024635015190),(1215,3383607),(1216,2629943),(1217,1414228693312036890),(1218,1292563883072208918),(1219,24093130846),(1220,2072795),(1221,3416445),(1222,1117015865104793657),(1223,14315123807345938333762),(1224,14698070163),(1225,1139547611231699122),(1226,2892111),(1227,3416411),(1228,1134993976173994014),(1229,139104933011688),(1230,136355549806721),(1231,1139543210836205744),(1232,16644833409),(1233,113261375897695),(1234,138548934582331),(1235,563001633689305117),(1236,1089973374874959933),(1238,1117012564959494239),(1239,13208413754460270542886),(1240,1035951070201561183),(1241,8633787858466026315806),(1242,8929278060856559296542),(1243,8634085096041432768608),(1244,73148646171804746002489439),(1245,8265123215508995563547),(1246,14295416979),(1247,9150670557827942449320),(1248,4722789838828884639758),(1249,3481969),(1250,129206173802669),(1252,4722789853673969418269),(1253,3383667),(1254,9298244509318241452204),(1255,833263249520951440),(1256,4722929496598767927328),(1257,3121515),(1258,37782916841616125547069500),(1259,3039601),(1260,14698569932),(1261,3039543),(1262,113813010628743),(1263,576512433376919584),(1264,1855553419247812640),(1265,4722789854223926706202),(1266,15101173920),(1267,2028404384168011861222355525255174),(1268,9298275992726473170974),(1269,132505110683697),(1270,1117021357562339383),(1271,67707926288481080732336224),(1272,136349642858551),(1274,14094090311),(1275,62870046267194771252543623),(1276,14020088509750730776605),(1277,1715904447336759322),(1278,1715904447336824858),(1279,316941969976531196553514401814),(1280,1058466322848465038),(1281,72846488503903778604712080),(1282,129207784038539),(1283,11806492734450561318944),(1284,113643491664804369251631160),(1285,1139543212648317098),(1286,123159128031327),(1287,1058469071358771295),(1288,284754923200821343185275166746),(1289,1008893188150911000),(1290,1008906382693097526),(1291,13651108582383788974135),(1292,38687840089188797795008534),(1293,12507342870528068485154),(1294,123156980547679),(1295,1053965468711075935),(1296,11585073225236054728730),(1297,1950091627960090666),(1299,1855553418979311648),(1300,9298086821201158496334),(1301,1058466323049865370),(1302,14020102025498623565884),(1303,1728716),(1304,1671318),(1305,133605361270938),(1306,111225898334040836727767088),(1307,3449191),(1308,127007486197902),(1311,936862535503962271),(1312,14094131347),(1313,14698463379),(1314,1117025214578606288),(1315,115462613680263),(1316,1135044011537268948),(1317,10403102867),(1318,936862535503847583),(1319,1745046),(1320,1712278),(1321,1135039063265132746),(1322,115462748365003),(1323,1711438235534458909),(1324,16711614569),(1325,833265998635532440),(1326,136905574187238),(1327,1085491219147604166),(1329,886427939908814106850570887272),(1330,1058466322915647686),(1331,16712106153),(1332,1711502557166149692),(1333,120410617782426),(1335,38690238458685344117882936),(1336,576514084926324768),(1339,563003285842837578),(1340,2028466290842674116885172300431366),(1341,1099011915513651410),(1342,232749654376493142173167042574),(1343,1441220603993653277),(1344,1135039612953886928),(1345,13356005721448725102666),(1346,109413823348873),(1347,1121528813870252208),(1348,132506252378321),(1349,104576031423285595509874717),(1350,86441664356061815668711446),(1351,127007687565462),(1352,1139539913509298381),(1354,15436759246),(1355,1121530463809020113),(1356,2596388618047743773859212368797713),(1357,111225898279994892219064399),(1358,871548476862227118711013711904),(1360,38689094625413994817773590),(1361,27918336094),(1362,576529479565672542),(1363,14094180511),(1364,15200693646216236204092),(1366,4722789838828884672534),(1367,23287824478),(1370,1736907),(1372,8966176068551625236614),(1373,15503868111),(1374,4722789853673566847002),(1375,986403780672577675),(1376,8634058125577939419334),(1377,114363102478471),(1378,115462614106247),(1380,114856845130852399227306033),(1381,38690090862213657397018712),(1382,13208413754460270772294),(1383,12802616901239355080736),(1384,316941969976580763640494776351),(1385,316950433453554853060027416670),(1386,136904701657257),(1387,1099011914909294775),(1388,1121523315976364201),(1389,1121529913046130869),(1390,4722875442960160981071),(1392,1117024664487215302),(1393,136905574195431),(1394,12765570287404728147999),(1397,9298276039463033012434),(1398,1736913),(1401,1121528814205984976),(1402,38689094571355955815170065),(1403,86441664446133808216096785),(1404,14295441555),(1406,810746350761476242),(1407,11806492700365767835677),(1408,1622039),(1409,132505111470256),(1410,76171182140359338062610634),(1411,133606166667471),(1412,123617277192007761833295906),(1413,1121529914053157077),(1414,13577380161132188794897),(1415,576512433108418592),(1417,98967724851368),(1418,134156727500883),(1419,134156726722611),(1420,4722929494952654913596),(1422,9298280541963685781712),(1424,797232803033186448),(1425,623994928667413960369993539788),(1426,1666466560019808338),(1427,2271899778577775247328590166507581),(1428,86441664446133808216064017),(1429,2271889873848535090615370251567138),(1431,20771479616325677961960456857401491490),(1434,1228883),(1435,16711614581),(1436,16711065657),(1438,38689795660247137419395104),(1439,12765570287405264789533),(1440,139104530219221),(1441,123709353738368),(1442,1139506373840298011),(1443,680007),(1444,2072733),(1446,124825760276271967656075338),(1447,7383693401798483610300883088785451),(1448,1090000867968205002),(1449,13288783955),(1450,282280555201983913344918634514),(1454,13289054361),(1455,134156727894099),(1458,11806492721256757395481),(1462,133055538430150),(1463,111838108835827811588194388),(1466,1085496717980950733),(1467,1228871),(1468,1612371136950886498),(1469,13318999609771288756258),(1470,63475173277808086433841299),(1471,4722929484504072847392),(1472,114852675792889121090273337),(1473,517282369436115811950656172815412319715362),(1474,679959),(1475,1666447868389384242),(1476,13577380161131920351249),(1480,1794205),(1481,9298280542513911357651),(1482,262473513392650549699564290058),(1483,15503450247),(1484,1139547611097555113),(1485,576514084926259232),(1486,4722875442960160907296),(1487,11807037737630337302560),(1488,8560329705972183711912),(1490,15436726355),(1494,15503646855),(1495,1135044011738677480),(1496,1135044011537342695),(1497,1139539913509396685),(1499,9298280542511964815540),(1500,576514084926259231),(1501,139104127639764),(1502,11806492736649853075488),(1503,11806492736649853009952),(1504,4219246330294658328979492876402824),(1505,828762947891413043),(1506,1139547610493149365),(1507,123709756391552),(1508,114852675792884722506891313),(1509,247605539200120032794440384522),(1510,4722888963654916227154),(1511,10671562835),(1516,76171514204273412220436692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2401217,get4 s2401217 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2401217 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7439dc3b71019 0x1da420385a5148a 0x1b3c2e68633031e 0x20cc05688210842) (w 0x10ac01383de8843 0x1404484835906d2 0xa02013c483099a 0x1cec5224369852e)) (q (w 0x120e1bd83e08857 0x740f084211049 0x2d143144421878a 0x10b421888230116) (w 0x1bbc494873308b2 0xf6402684670972 0x119e056882107be 0x15542678b4106b1))) (q (q (w 0xd9452282cd0b4b 0x1734056882108ce 0x2d0455d84ce859b 0xffc1ac873f084a) (w 0xb360568821059a 0x9e2a480271489 0xf7c106843108a1 0xd942d28a44841b)) (q (w 0x1da42038027041a 0xb340c6818f0f1a 0x108405688210b9a 0x784412801d078a) (w 0x1384279855c803b 0xf7c1ee835b071e 0x7861ba84e0804f 0x1482106c2691431)))) (q (q (q (w 0x2f455d42cd83fa 0x2a3a1bac36508ae 0x2aea1e2c0c10172 0xb842f344218832) (w 0x119e1dd835888a3 0x12f42ed8569068d 0x241c4aa88f30d2e 0x15c22d2c75b12f6)) (q (w 0xe6c34344a18942 0x18ce07281048c53 0x2922367c8d30039 0xb0c531883109e6) (w 0x28dc4c585291056 0x20cc416897b1546 0x25dc2c284d1077a 0x51436784a3076a))) (q (q (w 0x2b4410801d1686 0x25dc2c28b508e67 0x208400e8b43028a 0x261c531473b815a) (w 0x15ec279873b1056 0x128c1da83bd0e66 0x20845a181450d9e 0xbda056c01d015a)) (q (w 0x2f1c00e46cf92ca 0x57441740ad815a 0x72056c01d015a 0x178a00ec0ad12ea) (w 0x185441240ad8b86 0x1cee2218a948e67 0x177a39fc7ad0039 0x1cca3aec57b0bee))))) (q (q (q (q (w 0x7639f801d12ea 0x1382399c63105ed 0x16b459746818d02 0x46423745ad8b5e) (w 0x1da64c685d68e7f 0x1e3601580bd0365 0x11ba3d6c36708ad 0x10fc33147af979e)) (q (w 0x5240f182210762 0x4b43f842218296 0x10fe29a8842825b 0x10bc22c83d708f1) (w 0xb544244459826e 0x118c075878e8cc7 0xc6442547eb9092 0xd9c23b83e0901b))) (q (q (w 0x4bc0964477948e 0x209e1cc883a825b 0x20a608d811f0c49 0x20ae16883150685) (w 0xc541a182910be5 0x47409086228523 0x124c2478358905b 0xc1c16783429067)) (q (w 0x23ae206899e91a7 0x179a476c39111dd 0x8e0118a8503ee 0x23be006800b0fe1) (w 0x124c248880d0f61 0x203600388ee8923 0xf82477c3350fa1 0x14cc32249058112)))) (q (q (q (w 0x243e04783de8c8b 0x1d6a489c3b3074d 0x7dc01049238c2a 0x7b40ec4021814e) (w 0x199c2668b049287 0x1fc449c874692b7 0x9dc2dd859a8e8f 0x1d663ac8a8284ef)) (q (w 0x1fc249cc22f0afd 0x5624b2c0b900a2 0x27ea4c3c115095e 0x168429785f303f2) (w 0x10bc520499f899e 0x23450e49ab926a 0xd941f080491002 0x2832024ca0d078a))) (q (q (w 0x97c4fe43c58f5a 0x14cc4e3c59d0bea 0x90a4f9c52f1646 0x28d450e81c9048a) (w 0x26e446f89c309ce 0x28b432587430e96 0xc444f98a1f099e 0xf5409e804f0fa6)) (q (w 0x1ea44d8880106b6 0x2e4227802d0fd2 0x26245c8810f0092 0xf8c2ff84790892) (w 0xd6421184530fc6 0x283452a8a0d126a 0x101c49a83590846 0x2002024ca0d0802)))))) (q (q (q (q (q (w 0x1ec1ee44018172 0xf6a3a5c049141a 0x24d24f9c36700fe 0x10bc52089fb88f2) (w 0x1d2c40049fd926a 0x12450689f313fa 0xd9c03f83de8e97 0x1bfc15f891480ff)) (q (w 0x10ae21580270bc6 0x2e4422487a90302 0x26e457c8a130fb6 0x133c1c783590852) (w 0x1fa41b289b1141e 0x1fc40083df1312 0x28343a5839b0092 0xf5c2274181926a))) (q (q (w 0x1fc400842f0302 0x24d43a5839b0092 0x3dc4004181941a 0x1fc40049f381e6) (w 0x2866520880093fb 0x1ea2512c9891269 0x26e45c889d50632 0x26c426783590852)) (q (w 0x24d41c7837b06ca 0x28943f48535141a 0x283c50f81810fc6 0x10a457541818e96) (w 0x118c47f87e5085a 0x27f247fc7e90fce 0x24d41cd80491486 0x1260c0874b141a)))) (q (q (q (w 0x200422980b908f1 0x28342278367126a 0x16845cf89e88303 0x1be4350898b13f2) (w 0x1fa418885ff0dfe 0x27f65d785de8e97 0x25541f184bf1425 0x28543a68a8101de)) (q (w 0x13d439289f90fc6 0x13cc4fe87e713d2 0x1fa42ff874b09c2 0x2e443d4818506b6) (w 0x1243b187db126a 0xd6432589b90fca 0x4f41dc84530fa6 0x133c49a89fb00a2))) (q (q (w 0x604506844f09ba 0x1f8c52e88fe8303 0x1ea44dc842b09ba 0x1fa45c8864b0892) (w 0xdec26e84cf143e 0x284c0c583d707a2 0x20041c7835915f2 0xd9c49a81810736)) (q (w 0x1243b18a0d089e 0x9a42c741818fb6 0x12fe5ec8a488857 0x13d42c689d70ad5) (w 0x1c962ff87e713d2 0xf743a5c0891439 0x20044a083590726 0x108c21784dd06ce))))) (q (q (q (q (w 0x23fe50689350302 0xf641cd86591001 0x23fc4928a0d126a 0x604211842f141a) (w 0x941e248ff926a 0x10b421184be878b 0xfe439284dd126a 0x14d43ed80490ec6)) (q (w 0x23fc3f18a1f0fd2 0x24d421687e51372 0x2422024c1810832 0xd9c40083590776) (w 0x6065078a0d0a52 0x14a40c0846714c9 0x10bc216842309a2 0x6065078935141a))) (q (q (w 0x13442998311138d 0x4f4298852f0fa6 0xd644008449009e 0x17fc22983b90172) (w 0x283c23c810f158a 0x24d45068b910f52 0x119c0288a1888cf 0x283c0c08ac508f2)) (q (w 0x24d450687e90092 0x1d2c400404989ba 0xf161f083c50303 0x122233c65b0d75) (w 0x1f7a024c9351312 0x1aee50680491576 0x1243ef83650789 0x24d435d842f141a)))) (q (q (q (w 0x1241c783588093 0x283449a86bb0846 0x113c3c684568093 0x1aee55d8a0c878b) (w 0x167c2ce8311133d 0x200409d80bf10a6 0xee45c880510f76 0xef44c4810f114a)) (q (w 0x12ac2ff838f14d6 0x113c1b386bb0092 0x257a05fc935141a 0x4f429788530a66) (w 0x2e412f8801009e 0x114c2ce810f0f76 0x112451988a5090a 0xd9c2ff8a0f144a))) (q (q (w 0x113c05f8359126a 0x1adc02484ab141a 0x2fe35d80bf06b2 0x14d448d8027113d) (w 0xc4417a89d50d1a 0x2834429811304d2 0x26e450f88a1126a 0x12425588a51362)) (q (w 0xcb450e4027942a 0xdec1eb83d1004e 0x1eec05c89f308f2 0x12ac4c4848508a6) (w 0x200435d80bf0092 0x24d4506844f06ce 0x17cc18887ba804f 0x22942ff813b890a))))))) (q (q (q (q (q (q (w 0x12425589351312 0x13cc27086f91316 0x113c1ad80bf1372 0x179c59b86bb1362) (w 0x90c19881d887af 0x1eea346c1f9143a 0xbda392c113090a 0x1bfc318851d0bda)) (q (w 0x1a322f6c6f90e16 0x287404483dd0af2 0x7d42708a5d0bda 0x24d41cd89b109e6) (w 0x27f20fac5a1141a 0x15e649a8989017e 0x138437c898b0275 0x1c942bc84f303ea))) (q (q (w 0xd9c1ad85ff07ae 0x26c405f89b9143e 0x9c4c488a50d76 0x12ac49a8a0d089e) (w 0x13f450d41f58092 0x13845b781fb04ca 0x237c4e582f705ea 0x1d3c3a183110c62)) (q (w 0x17fc242813b0f76 0x1ffc44c893508d2 0x168c21b80490956 0x214c39281f51146) (w 0xe6c4c488a5157e 0x24d450f89b9004e 0x113c1ad86bb1362 0x12ac05f88a1141a)))) (q (q (q (w 0x13c20040278092 0x283c298847908a6 0x113c1b38935004e 0x1aec05f84d1141a) (w 0x1444d58800804f 0xe3c23c83670772 0x2834227802706b2 0x6041ee4027926a)) (q (w 0x11d4506842f1586 0x108c5768935004e 0x6da013c935004e 0x110c57640498176) (w 0xa6414040bf88f2 0x6062cf85990277 0x167a0fac91307bd 0xa642cf43d7885a))) (q (q (w 0x167a200c42d0b32 0x100621684010502 0x9a2bcc1c51781 0x7b40eb45ed866a) (w 0x115a276c4ed09e2 0x17b4411468d86ca 0xc2c0c183448d77 0x1c9606581068dff)) (q (w 0x1d2e4ab8447020d 0x17b435d84a71049 0x1e3609c89ee8d77 0x14a2400c5ed1049) (w 0x20823abc5310eae 0x23fe40084a90bda 0x9a484c36509e1 0x594013408b8116))))) (q (q (q (q (w 0x116404588fe82cb 0x59401388ff0d76 0x41c21180d28117 0xafc163878b12ae) (w 0x5940c38a1082cb 0x6e40df84010d7a 0x5963f887f50dc2 0x17b40b284771041)) (q (w 0xcbc19988010952 0x59c09c8131021e 0x596013808b0d76 0xf7222cc35b09cd) (w 0xe6c09c80bf817e 0x59441080f50d0e 0x12a435d85ed004e 0x59a07ac08b1002))) (q (q (w 0x22c07a813701e2 0x1272045c6bb004e 0x163207ac5fd077a 0x57c0134137898e) (w 0x29441ee415f8116 0x11de393859082cb 0x18a22c6c2690559 0x208c2298165085e)) (q (w 0x57c41284a70f5a 0x13544f3415f8bda 0x57c47f4165869e 0x9e045802702c2) (w 0x13ba045c3e30d69 0x123c0a2415f8a0e 0x131c44741618986 0x45c06381488bdb)))) (q (q (q (w 0x45e263858e818f 0x2bf42a8831f0bf9 0x178c5338945052a 0x16dc2cd85990186) (w 0x14ac1db85308c53 0x1a1e4d1801c876f 0x216c3f181130f85 0x1aee2a6852a8d6b)) (q (w 0x251410283b70d65 0x299c2f1829515fa 0x1e2e2cd85990186 0x200630486131191) (w 0x1802412c6111535 0x19ba47fc30d1446 0x1af2489c1ff0c46 0x1fd249ac00b000e))) (q (q (w 0x2506006800b000e 0x34003800b0d29 0x267e26684ee92bf 0x14aa2e3c4490b8d) (w 0x22024d1c2030aa2 0x16024d5c3ed07f2 0x15242be49b19512 0x271e1c083c89373)) (q (w 0x11b41ad847b0db5 0x1b6e514888288f7 0x17f24eac9e50945 0x131c42049d78b6e) (w 0x1a464c5869093cb 0x2c522adc3bd0ab5 0x156c2fe49ef8b42 0x114c01680f88ab7)))))) (q (q (q (q (q (w 0x102e205835893e7 0xee44ba89890939 0x1aea4fcc4491692 0x18142f749fb8406) (w 0x104e1ab8412941b 0x12ea507c1ef0af9 0x96c4af4a1187d6 0x1a8c30f4a1384b2)) (q (w 0x27e64fc85fc942b 0x24e250cc5070af9 0xc742fe4a1b8aae 0xeac375431d8b86) (w 0x12ec271851b043e 0x246c38683470686 0x19ec23086a10dc6 0x18545388601120e))) (q (q (w 0xafc16f8787030e 0x1f2c13b85e3136a 0x9c14287dd0faa 0x177c27987e10966) (w 0x10dc57187df099e 0x51c2598469093a 0x1bae4ba87da84ef 0x2d243ec87a904ee)) (q (w 0x14cc1de85c31312 0x283a13bc31d0a92 0x143453385e70bee 0x126624c858e863b) (w 0x9de13b831d12bd 0x1f7c13489b50931 0x7ac16d84ef0fa2 0x14345cc85e709a6)))) (q (q (q (w 0x1f4c2db87e50b42 0x12cc013861504ee 0x2d520f5c6eb14ce 0x9a41d880c906e6) (w 0x52c0a484bb0972 0x255417a873f018e 0x1a7c34489610c8e 0x4641a186970d32)) (q (w 0x2d243ec87a90616 0x1f6c30a818d1312 0x1e1c3e88975004e 0x1f5415f82df05b2) (w 0x257c2e185e30fba 0x31e13b87d303d6 0xdb2064c38108e1 0x7ae21a8b6d000a))) (q (q (w 0x9de30285350e3d 0x1e2c2cd82b50bc5 0x2b5c3c542b58a46 0x243ab42db899a) (w 0x74e0ea81d30502 0x167c2dd8ab912be 0x13ba0eac4cd0b32 0x2ae44af850903a6)) (q (w 0x199c298895b045a 0x30c49f41d3899a 0xc741b58694863b 0x10c434a449980a6) (w 0x12642cf86eb86d6 0xd6224cc4cd00a6 0x133424c83b70c96 0x16642df81d28933))))) (q (q (q (q (w 0xd5c3a984251682 0x82c3e741d3899a 0x1c7e26684990a62 0x1bac0e98bbb15d5) (w 0x126433384cd06d6 0xbc0ea41d38e3e 0x8b44af850b09de 0xed40e984cd0cce)) (q (w 0x16ec2dc8359076e 0x75637584cd03a6 0x13340ea86eb0b31 0x14ac15a853083ab) (w 0x13340e981d5040e 0x12662dc8358856b 0x257c10383b7056a 0x74c0ea827515b2))) (q (q (w 0xedc1ac42b5899a 0x16ec1408ab909df 0x2400184cd0b72 0x1e2c15a81d303aa) (w 0xad60e984cd056a 0x133415a875309dd 0x81c56a895e89df 0xad42cd85bb09de)) (q (w 0x74e26681d303aa 0x144c0eac54b06b1 0x9d42cd87530b76 0x81c33384ed12be) (w 0x7b400180530416 0x74c47c84cd09e2 0x74c26684f1078a 0x9d6218859e840f)))) (q (q (q (w 0x23e215ac7310b65 0x1acc26681d31242 0x13b62668207076e 0x7544af85bf0db1) (w 0x13c40f684ed0d76 0x81c29581d311f2 0xe641ee41d3899a 0x101404283dc83db)) (q (w 0x13b630a896a840f 0x63430a82c7161d 0x131c48e867a89df 0x165c06182828a27) (w 0x119c1c542838532 0x2ec15d813a8533 0x1d4c21284530b32 0x165e0e987e48277))) (q (q (w 0x242a2d9c50d1399 0xccc3e945bf82d6 0x63c3ed46b38656 0x20e235dc9370ec6) (w 0x43236cc84507d6 0x58c0a746eb819a 0x33437581050536 0x38c07387f08e3f)) (q (w 0x18245df40e781d2 0x23e62578ae481d3 0x2bf2485c6051469 0x180c368491d801a) (w 0x24863028a2c8da3 0x2cfa49bc4ad1515 0x12c457b493f895e 0x24c6257893092b7)))))))) (q (q (q (q (q (q (q (w 0x248a415c6031055 0x6c40b249238956 0x25ae3088a1082cb 0x2d524e6c61516c9) (w 0x136c3744a11869a 0x244e0d689128dd3 0x2b2a2d9c1c10b65 0x64438f4a1d8c16)) (q (w 0x287e3018a6e8e3f 0x2742511c61115b9 0x136459749d18c12 0xa463048290944b) (w 0x20122d6c4d90b59 0x180c569480589ae 0x24c00180949453 0x256254896a8127))) (q (q (w 0x288a161c60b0585 0x12b4387496b8952 0x288e3048b7e8e1f 0x237247fc60911fd) (w 0xc2c47248dd8c2a 0x431c8076945b 0x1d4c2e5859a8c73 0x26c612b89b0946b)) (q (w 0x138a51dc399040d 0xe6405f4a3d898e 0xbc27589429483 0x221c1f68782805f) (w 0x291e1d983a29487 0x14ac2948053041d 0x140e5bd850294a3 0x29563ba83ef10f1)))) (q (q (q (w 0x298604680890d29 0x157a531c0ef0f0d 0x1482536c52b076e 0x1b9c2ed4a6f8702) (w 0x50605c81408bb7 0x1b9e49f896f0be5 0x28a1e0c3c100c9 0x171c2c14a73810a)) (q (w 0x2c00681b894eb 0x340d94a8b800e 0x111622285c88367 0x1a4a547c2191795) (w 0x112425f46938cba 0x2a4e27a85d6897f 0x178a54dc42d0059 0x18644854a6994d2))) (q (q (w 0x89435746199242 0x171e2e385fc9217 0x163a54fc5c10bc5 0x1d543684aab8e4e) (w 0x27bc2f94ab18c06 0x1b743a189ef88de 0x1f82559c75b120e 0x2ade3f281d383a6)) (q (w 0x28ca55cc269055d 0x9a55fc04f00a6 0x1c3784ac392f2 0x6d2562c00d0016) (w 0x1fe2563c00d000e 0x1fe6006800b000e 0x24c4565c1130f71 0x141c5d04ad382b2))))) (q (q (q (q (w 0x2b2e0918aca95af 0xb256cc3810e31 0x2e6a56ec3590886 0x118c5384adf8c1a) (w 0x9c42987910c1a 0x34003897295cb 0x6140074ae78016 0x2c00680070dc2)) (q (w 0x46409187a8830b 0x12b425787d695d3 0x2bbe08a87b295db 0x1dd2578c997126d) (w 0x1ae257bc17302ee 0x1ae6005800d000e 0x2a5249ac00d1269 0x13a405d81b70736))) (q (q (w 0x192c54d88d10b3a 0x1c8c51983590892 0x194a57dc42d14d6 0x181433d46538962) (w 0x2c1608985be95fb 0xd0a588c04908a5 0x6d258ac2c702ea 0x3e258dc0e501da)) (q (w 0x2400182df05b2 0x13b42e189a0963f 0x2cb636b893e9647 0x2cbe0a780610935) (w 0x2cc6309860f118d 0x2c3a599c0090501 0x18243734b3b8592 0xb843fc46e78632)))) (q (q (q (w 0x9ec2ce42e185be 0x2cfe0cc84c284f7 0x150a5a1c6cf08e1 0xb544e645438e2a) (w 0x273618a8b088e2b 0x14c2584cbc91735 0x117c54e4b45873e 0x2d2e00d81d0953b)) (q (w 0x16b25a8c0af04e5 0x2140f64b5586de 0x2d6603483de96af 0x2d6e30f866503a1) (w 0x185a5b0c70d0a39 0x141c2f04b63823e 0x196e32d87128bc3 0x1c4e2fa89eb0689))) (q (q (w 0x27ae29a8b6115f9 0x18025b2c40f0afd 0x5f44ef47338e66 0xe442974b678956) (w 0xe542974b698a96 0x10142614b6b8a96 0x130c247840a96e3 0x2cfe2018b3e96e7)) (q (w 0x27be4c5899713dd 0x2dee30283f90975 0x185a5bfc40b0985 0x7e41214b8b81be) (w 0x541b986a4971b 0xec401d84410156 0x55c25c84bb0be6 0x1d0c0a5814902b2)))))) (q (q (q (q (q (w 0x1a24324865512aa 0xc4408982f50d1e 0x27fa01dc6070956 0x2ae30384ab0246) (w 0x24da1d8c3f11215 0x2e32220c95b0dae 0x10ec2da4b8f80d2 0x2e7e332861e8b6b)) (q (w 0x28825c3c5a1170d 0x2a4a5d0c6970d12 0x195c4ad4ba38c16 0x139c1b885048caf) (w 0x1324191437189c6 0x141608d8b6289cf 0x3745c54b638c3e 0x2e9e22f84b69717))) (q (q (w 0x2ea606a82bf055d 0x164a5d5c55506b1 0x71c2dac58f0b6a 0x187c31386610e62) (w 0x18a62668628975f 0x6ec0e385a70b1d 0x15242bf4bb58de6 0x189c21e82b49777)) (q (w 0x27be09189ee856b 0x14c4502804f017d 0x48c4c189ee940b 0x27be1c088f89307) (w 0x2efe11482330a5d 0x15662bf855906b1 0x1564206c40d06b1 0x17e02f80a49783)))) (q (q (q (w 0x2f1e14f829b0bf9 0xdc25e4c3ad0a8d 0x1341d14bcf8e0e 0x2f4e16487b097a3) (w 0x4aa139c67704e5 0x2112095c0010c86 0x9ca33bc80d0a1a 0xd1a139c1af0166)) (q (w 0x2f5e1628bd58496 0xa2418dc6930635 0x154e2a9852e8d27 0x187a5ecc3190f6d) (w 0x1d40954bdb8582 0x8bc50c412b80e6 0x8142a94235846a 0x1dc41f5877c840b))) (q (q (w 0x96c2c045539356 0x1e3a3b8c4070a1a 0x2b1a331c9f10cc6 0xb7c2f149ab8016) (w 0x1daa563c5c313e3 0xc825eec7810592 0x128404a432189e6 0x45444844a187d6)) (q (w 0x185c3884bdf8f86 0x2194387886c97c3 0xc4c3134be3869a 0x278a5f2c3430d5e) (w 0x4643db4be784be 0xb244ef4be990ee 0x179a5f5c7e70fa2 0x19544c34bed8a0e))))) (q (q (q (q (w 0x17cc1d78b26930f 0x96402f4b278bde 0x265c1d5847080bf 0x233a5f7caa31736) (w 0x17a5f8c7c70632 0x48c41a405f880e 0x38632080e097e7 0x194a320c0cd020d)) (q (w 0x282329c3490696 0x9a44f14bf580b2 0x4321812897ef 0x2544224001816a) (w 0x61c0c787608253 0x2e9e1f38ba68c87 0x66e238819b08dd 0x2fe616f85bb0bc5))) (q (q (w 0x22025fdc03f0c45 0x1f1a5fec87f0a6a 0xb244424bd397a6 0x61c3db4bff9072) (w 0x18540c38a2c9803 0x166c0618944945b 0x49c3114c038b32 0x15545794c05824a)) (q (w 0x4841c38472980f 0x7c411489aa9813 0x216449b87b283e3 0x216c549885e9817) (w 0x24c43f44a9390ae 0x1a442bf4c0d90c2 0x303e0c687a08d23 0x30460be818d0f0d)))) (q (q (q (w 0x304e3ca84631109 0xfb43c084630ebd 0x304e25c84bb1826 0x118e3d38463119d) (w 0x62e0bd818b0f0d 0x62c3b181770ebd 0x221c5fe85f48317 0x1d5e1cc875697fb)) (q (w 0x244260ac54914a1 0x303444b4c1787d6 0x21840918896981b 0x306e1dc849a9833) (w 0x2b8202dc05b0145 0x1c0d94ae186ca 0x13d448f41b38016 0x1ecc08a8850983b))) (q (q (w 0xe7e1cf84fe983f 0x13fe54688e70f71 0x1f0a610c5351549 0x2242611c76107f2) (w 0x2b9442f4c259242 0xde0fb8036984f 0x29820fbc2370781 0x12b44e343c1811e)) (q (w 0x29863098b88938f 0x30225c4c4a70e7d 0x12a454e4c09895e 0x2dee2538b7a953b) (w 0x140a5d3c60d174d 0x71453a450389ae 0x2f2e0d68bca94eb 0x196a547c1ad151d))))))) (q (q (q (q (q (q (w 0x6745b9465b89b2 0x23f630688fc9853 0x2d9a255c4ab13fd 0x5c401d49ff8c2a) (w 0x9860d782608077 0x195a5b3c6071205 0x129c4c146578962 0x2e0e3098b829307)) (q (w 0x2e9a54ec60d1539 0x181c2f944a98952 0x32625680c8974f 0x2cea250c6110941) (w 0x9645e04b3b8c1e 0x129e2538b669783 0x260a0cdc4ad0335 0x8b44d549838c0e))) (q (q (w 0x30ae29a889c96cf 0x1f0a616c1190f91 0x22320b5c7e302d6 0x214a617c7bf0232) (w 0x1e822edc85f0bb6 0xd6c580416b82d6 0x14bc11d83dc9603 0x105620a84c28477)) (q (w 0x258417a8b170e7d 0x10b454a4b178d12 0x28365128a0c9863 0x102a619c11305e9) (w 0x258c0644a4f949e 0x1f624b1c119012a 0x29b261acae91596 0x6343c84c37836a)))) (q (q (q (w 0x1e8418687149873 0x167238ac8c910b6 0xcc400e4c3b8892 0x30fe1cc8a52987b) (w 0x292a3b3c07b0ecd 0x82c5a24a4b8172 0x3545568a62968b 0x3106212859c94c7)) (q (w 0x1ea2621c19d029d 0x1f5a622c18702fa 0x5f43ef4c4782fa 0x312e0be86949893) (w 0x2fee0dd801517f5 0xb44169821702b2 0x28b44ff87330caa 0x3136185875b155a))) (q (q (w 0xfd421c82871215 0xd0c5388bef13c6 0x28b408c8b9b1712 0x1b7448386970616) (w 0xc34584490b8eb6 0x2c2648387431446 0x1cba627c48b0f8d 0x2ab406a875b0dba)) (q (w 0x1b0636089c68e5f 0x31460d781b10b25 0x2f52025c0530095 0x1d241ac4bd585a6) (w 0x9d613e82748e93 0x3054505822b14e9 0x6dc5058a3484fb 0x6fe0dc81b5037e))))) (q (q (q (q (w 0x28d61ab83ff0e91 0x94260ac42f12e1 0x101c3b34c5385a6 0x1b860c386e098ab) (w 0x260a62bc64b0935 0x264262cc68b061a 0x12c443b4c5b81aa 0x1f7a258caed0fb2)) (q (w 0x1fa2576c88d095e 0x1ff262ec897095e 0x1f8a62fc695095e 0x1f3a630c891095e) (w 0x31023e7c823095e 0xcc43e74c418b7a 0xf7404487ce98c7 0x319e0a9814498cb))) (q (q (w 0x272c5668b47026d 0x4de263874311be 0x2d1e44784af0fc1 0x2a5209bc1370585) (w 0x168c09b42c38846 0x111e2238104826f 0x31a644984af0fc9 0x2042635c20b0f9d)) (q (w 0x318a408ca45077a 0x96402d4c639586 0x318a02dc07b0016 0x6e44844c638666) (w 0xdd61b28375078a 0x208a026c3df009a 0x512256c821095a 0x17fc1064c6d8846)))) (q (q (q (w 0xdac01584f0841b 0x12bc41d402b92ba 0xdd21b5cc630fa2 0x31be4bb839d0cb2) (w 0x12be42884af0fa5 0x12ba638c2c906d5 0x9a4639c7cf065a 0x145c1c9837498eb)) (q (w 0x1344529437592ee 0x25dc1da851698ef 0x12c401384031022 0x4dc57645179586) (w 0x134c28b8c6115c2 0x317463489ad168e 0x2b0c01384b112ea 0xef44bb8a44826f))) (q (q (w 0x2ae46394811876a 0x17bc3a78c738d0a 0x31c452280d50a66 0xd642218c6f08a6) (w 0xdac2ff84031022 0x9c4ba8c5d0b46 0x17be56184b1135a 0x9c4ba83b514a5)) (q (w 0x175c639873c98f3 0x2b0c1b585ff18e2 0xd64221845301aa 0x2bb426884f518f2) (w 0x25d462e85a318de 0x4dc2f78c61135a 0x2b0c63480270962 0x2aec1e88c768e7b)))))) (q (q (q (q (q (w 0x1cf40a28443089e 0x9c4ba81370bde 0x4de5618c690962 0x145e01389750a2d) (w 0x1cda2f7cac30f9d 0x2242f747378bfe 0x10c440481b707ba 0x1cdc2d085990b36)) (q (w 0x25d462e853518e2 0x13d42678b47004e 0x4dc32c837515da 0x26b428b8c610962) (w 0x2aec35b41b79586 0x9c0db8145084a 0x6de56181370962 0x16742918c650091))) (q (q (w 0x1094224864b08a6 0x19644088a4506b2 0x12c409b81b718de 0x202452945179586) (w 0x2822291c64b15d6 0x2b3419185f516aa 0x262c47988d911ae 0x1a5c34c869b11be)) (q (w 0x12bc4d289d10686 0x148c26287cf065a 0x2bb428b8c6109ea 0x5a46388c6f1066) (w 0x4dc4d6836b0bfe 0x25d462e84b1036e 0x9c2618ac3004e 0x14cc635852e8a2f)))) (q (q (q (w 0xf4402484f50dee 0x113c2ce8aed06b6 0x109422484c5099a 0x2b744ba8c610a46) (w 0xff4201814518ce 0x4dc0db851707c6 0x12c401385ff135a 0x31d408b41379586)) (q (w 0xd6c27086f90e4e 0x178c2d0844916da 0x31a4263836b057e 0x25d409b89fd09e6) (w 0x2de20dbc0271586 0x83434b80d511be 0xcb425789a50686 0xdac2ff81b70f9e))) (q (q (w 0x131c41984c302d2 0x13cc5a38aed18d2 0x19641ba897513fa 0x2b0c2588137004e) (w 0x83625f8a5c836f 0x10c422980490b3d 0xf743e7808918be 0x6dc3258359076a)) (q (w 0x12c432c8375099e 0x8ec2bf41b79586 0x15e21b5c3b5077a 0x694171808504ae) (w 0x40407c80370012 0x110c22484530bc6 0x14342f7836b06b2 0x25d42618c6313fa))))) (q (q (q (q (w 0x12c40db86591066 0xde5618027026e 0x114c2f1863b0b39 0xcb41ac84250892) (w 0x318c01b85ef06d6 0x2b0c2588137036e 0x14bc12087ce806f 0xd641da83bd07ba)) (q (w 0x31bc01b8a5d0892 0x4dc56184b1036e 0x112455d8a5c806f 0x100c0a281b78886) (w 0x2b0c2588137006e 0xcd42564037804e 0xdae078852c826f 0x9c01b8aa70985))) (q (q (w 0x12b60de8c3686eb 0x186209bc137006d 0x6e425644af849e 0x12c618c8920895b) (w 0x178c5338a5b0b35 0x9c4bc8136897f 0xdd44048a4c826f 0x21821bac037026e)) (q (w 0x1ecc42c885b0962 0x9c1ba84c28a2f 0x148e2128a9486eb 0xcd420445799616) (w 0x17be31683408813 0x255a30cc5791511 0xa74069462d8886 0x1fb2069c1050216)))) (q (q (q (w 0x17fc204463b8a92 0x9c09b83fd006e 0x1b04064402786ea 0xde428884f10b2) (w 0x230c44380c9112d 0xdd66168896826f 0x3221d0c3b50741 0x309444743fd955e)) (q (w 0x265c09b846f0813 0x2faa2ffc0271316 0x9422b46b7804e 0x182438940298052) (w 0x1a5c327898b134a 0x181446346c18c9a 0x5bc3b046f78c06 0x45401b46f982f2))) (q (q (w 0xde3e988510f66 0x1f643eb870f0fc1 0x9c091846e8e27 0x1cf603887828e6f) (w 0x93c06d82c711e1 0x67c0d087910eda 0x1cda3b0c02702d2 0x228a3e7c8e70dae)) (q (w 0x2554609883d1676 0x204601380e90d3e 0xd0c12286910d31 0x13b418686631022) (w 0x2046014836c8d23 0x12ea46bc4131835 0x23c6013816909da 0x2294276818f0975))))))))) (q (q (q (q (q (q (q (q (w 0x2bdc3ed49ad804e 0x1ada0c5c18b0f32 0x311c43c4a09861a 0x296e0be889c949b) (w 0x1dd41868a55095d 0x1df2257c89f113a 0x2956186818f1242 0x17fa561c18f0ef5)) (q (w 0x1f622ffc0d5166a 0x296c3f04aed82fa 0x7412b877295ef 0x225c56586c112b6) (w 0x2d0a360c0270fb2 0x2cd6013838115d2 0x2d1e3ec816f0f71 0x24825aac1750f09))) (q (q (w 0x147c06482ed85da 0x241c38686dd0e86 0x14d43028afd0eb6 0xc34204451f804e) (w 0x2bf60138a708813 0x27be44889ef0fc5 0x1ecc28b896f126d 0x2abc39f496f90b2)) (q (w 0x304e54a841916f3 0x2ace0138be71565 0x13341de864b0945 0x4645594c2586c6) (w 0x30de19a801c985b 0x168458b4c47804e 0xc445de89d10d2e 0x2ffa62ec0270c12)))) (q (q (q (w 0x1b9a62fc027187a 0x179c2d08507174a 0x317415f8c5f0bc6 0x1f5c3db8be902de) (w 0x2aca373c88710ee 0x311c304830d15d2 0xb243508bbc98bb 0x2254304883b0c02)) (q (w 0x1b045814c5f804e 0x317c2bc8a890946 0x1ee40b7801d0662 0x311c3738c5d0fb2) (w 0xbc12146c1804e 0x115c20782571502 0x1a406a87830662 0x2b644ad81f9003a))) (q (q (w 0x26940b78b351262 0x1b7c49487c90fd2 0xdd401388c30192 0x311c37386c1112e) (w 0x2a2c16c83368d83 0x165411482390bc6 0x14a4297857f0a1a 0xef41da83a5148a)) (q (w 0x110c4ea84a30982 0xb9c3608c25152a 0xc345594229988e 0x8a64198228874b) (w 0x9142cac0271445 0x1b9e561889c8d83 0x1c3a511c41914ed 0x1b042bf4a778832))))) (q (q (q (q (w 0x1b0624d83b9077a 0x229452189ad0f05 0x13a40728180935b 0x1cda521c44f08a6) (w 0x9c2768419155e 0x2b0c5218a949587 0x13b41738a090d22 0x311c11486bb11ae)) (q (w 0x91435080e88d23 0xef439b857f0dbe 0x192c20c849b0e26 0x1a4458e84cf152a) (w 0x311c35d8a8109da 0x2e6a348c22911ae 0x222443b877307da 0x8a435d84ed0d22))) (q (q (w 0x741988027188e 0x1b5c0644691804e 0x290e0918ab291af 0x13b458e8ac39412) (w 0x2c2c5614ad9861a 0x13b456c83b90936 0x192c3604ac3861a 0x30f2360cac3099e)) (q (w 0x311c3608ac3804e 0x262c5c046c18452 0x9c5518a7113fe 0x1a1e12b868695b3) (w 0x126c1dc83bd0afe 0x225446e84cf0c96 0x1b0444487d915b2 0x8a42768c47061a)))) (q (q (q (w 0x1d12360c0270d22 0x1d16013857f0a66 0x146c254853b1421 0x1c4c3858955024a) (w 0x1f9c551875b1566 0x10dc3258b0b098a 0x16143a283b90936 0x1f841c087dd0fb6)) (q (w 0x311c1148257004e 0x3bc53b84528e8b 0x1f846088745066e 0x1a4427682e70fb6) (w 0x8a462386c1149a 0x110c24d4745861a 0x14cc2bf859d0772 0x17d412b825f0b42))) (q (q (w 0x1d0c00e82f50be6 0x32436f89610c62 0x9c2768a5b0246 0x284c56d833691bb) (w 0xef42bf8a4504ae 0x133c325849b0772 0x1a4417388dd0e8a 0x8a462386c1149a)) (q (w 0x2bb44444691861a 0x8a436086910e8b 0xef462b4691988e 0x2822360c363099a) (w 0x237601384ed187a 0xf941f382910dd1 0x2e6c350898b087a 0x180455184a70e42)))))) (q (q (q (q (q (w 0x15344af46e9804e 0x28262c0857f0a1a 0x1f5c46e85cd0dd1 0xc342c287db0faa) (w 0x13b46238a4309da 0x279a46ec30d0452 0x138c1af822303ba 0x174426284e10682)) (q (w 0xee425b87ed0b9e 0x17d42998a4507c6 0x28dc09381250b5e 0x129c350898b12aa) (w 0x2a8c3ad897b1566 0x1f7418687e70c02 0x9c3ef87cb0faa 0x284c3818336896f))) (q (q (w 0x2f441214a1384ae 0xee410181c90a5e 0x13142bf895f09c6 0x1e2c29982df09e6) (w 0x17d42f185df14ce 0x129c4c58a370b42 0x1f6c1988aa312f6 0x296e01386c10fbe)) (q (w 0x1c0c24d83b91411 0x296c54a83370886 0x1f6c60884b71426 0x1a4436084ed05ce) (w 0x237452686bb061a 0xc345218229188e 0x256a25bc22909da 0x19fe01383ed0cfe)))) (q (q (q (w 0x29a2348c3c711f1 0x27fc4c58703857e 0x2c0a46ec0271546 0x237444a4a098772) (w 0x1f64576830d15b2 0x13b462384b71112 0x1b3c39b44b78452 0x2c2c60d46cf8246)) (q (w 0xff444e48dd963a 0x9c39743fd90f2 0x9c1fe4a138246 0xee41de8a4487fb) (w 0xed45df8a089487 0x4de557813694b7 0x24a44cb86911819 0xb9c3008aa31736))) (q (q (w 0x5f401387e9112e 0x221c11488a509da 0x8a625b8c470fd2 0x147a25bc30d17f9) (w 0x20cc5e9451f8702 0x18043508bbd0666 0x8a437b83a50232 0x147c3e04691804e)) (q (w 0x93c3bd4a698f86 0x2dfc0b4841494ef 0x124c247869102d2 0x12dc1d2811914d2) (w 0x8a437b8aa31316 0x147c3f04415804e 0x262c25b84150fc6 0x9c11486f71546))))) (q (q (q (q (w 0x124e01386d4882b 0x1bdc20a81230749 0x1d5420444158452 0x8a437b84150d23) (w 0x29543734415804e 0x262c25785531736 0x303a257c0271546 0x14d420c889f12ae)) (q (w 0x12a45c146d58e1e 0x227440388bd1182 0x1b9e37b85f509b2 0x1f8c46389570e29) (w 0x1c3c29a8419113e 0x2f8c18685f50dce 0x262c4aa8123096e 0x2a8c3ad83a50d42))) (q (q (w 0x9c37b82e70c02 0x8a437b84150d22 0xc446164415804e 0x147e28f89ee8d23) (w 0x9c1f584f712d5 0x1a4441987b689ef 0x20cc3e146e78dee 0x27be11486f70d22)) (q (w 0x13943d881cd02c9 0x16bc1ae833309c2 0x49c0928ae90a82 0x17d42f98b8309ea) (w 0xc3426587bf1566 0x30943de87ab0f6a 0x1a8434884150dce 0x28dc551898b0c02)))) (q (q (q (w 0x27bc11486f712f6 0x1f1a092c833004e 0x1a4409281659066 0x59a092c2290dee) (w 0x644373c4571022 0x227c3f1871501d6 0x1fdc14c471585ce 0x204625485ac8533)) (q (w 0x26ba4f7c89b1006 0xd74602883d039a 0x23642d681bb0952 0xd2c14c89ef09ea) (w 0xccc54a841908da 0x15042d784d9024e 0x2042093c0270a7e 0x1f5c3ed87d50f96))) (q (q (w 0x1c542658123024e 0x17d42f9810f0246 0x265c30086a11566 0x1d6c4aa8aa31316) (w 0xc34013897b146e 0x3ac37341278dee 0x43c3f387a50533 0x2acc62c8169031a)) (q (w 0x9c1868aa31612 0x1b0409388a3118e 0x8a437b8125093e 0xac2092c4150a2a) (w 0xe32093c2cb0396 0x6ec44686b106ba 0x14cc2a085af06c6 0x17d42f9835107d2))))))) (q (q (q (q (q (q (w 0x262c36284cb1706 0x1804551875b0d42 0x1fec44588650a2a 0x1bdc013830d10ee) (w 0x8a420a88951122 0x1b543744125824a 0x17d42c2889f117a 0xb2e0138aa31316)) (q (w 0x25740b380790de1 0x2c240c6879f01d6 0x64c1658535113a 0x262c18685f506d6) (w 0x1f82165c0271546 0x20cc25782cb0a3e 0x262c25b8be314d2 0x1a440878123132e))) (q (q (w 0x173411483a51546 0x1b02165c027024a 0xb2e1658c251066 0x17cc1a8c5a114b9) (w 0x262c092830d06bb 0x9c11482cb1546 0xe3605d88da8597 0xb2a1d2c09300a9)) (q (w 0x1a2c4c142cb8c12 0x8220ac64f07d3 0x240a010c3b9077e 0x13a42cc44af8b42) (w 0x2c143cb44b78bbe 0xcc40d187d91076 0x93c00e8773066a 0x132e013816901d2)))) (q (q (q (w 0x112425bc4b7089d 0x132a29fc4430a3f 0x10243a786a11252 0x22443dc8c2513aa) (w 0x494114853f1066 0xcd457644cb8596 0x1d344aa801d012a 0x132c44486c10812)) (q (w 0xb2c114889110ee 0x12bc52e4409804e 0xc3411488910c0a 0x9c09282cb0812) (w 0xa601489f6824b 0x184c6128375026d 0x9c11481251192 0x2b3c47c41379066))) (q (q (w 0x212a165c02702fa 0x1a841998347058e 0x1e9c3c186ef049e 0x5a40c8819311e2) (w 0x230c1c082cb0fd2 0x184c452888707d6 0x9c5a64191912e 0x59c07587a68327)) (q (w 0x26b404a8079031a 0x4bc0c881930dc6 0x1fa41b58b9712e2 0xfac46183810596) (w 0x4dc24f88a50d82 0x23243098897110e 0x1f2209bc229024a 0x232430988971826))))) (q (q (q (q (w 0x9c09281370452 0x43c14c41919066 0x5a40c6846f0f4e 0x9c5518b9b132e) (w 0x64c56887e88327 0x229454a83eb0832 0x184c44388970322 0x4dc11481251192)) (q (w 0x5bc5aa4125804e 0x646615889e826f 0x22420c9cb5f0e1d 0x2a0a114c87707d6) (w 0x1cfc3e042998702 0x2a8c4cb80270e1e 0x1f3c3eb42cb804e 0xb544e4437590ee))) (q (q (w 0x9c44287b70f2a 0x114c06a84fe8813 0xb2c06484190fc2 0x1954551899715d2) (w 0x2252165c0270eb6 0x25d409244af8c1e 0x14fe01389068997 0x21e443b8b890f6d)) (q (w 0x1f5c526872e8a83 0x16b60138ae91342 0x22743dd89370fb5 0xb2c5518c45132e) (w 0x16b4165c9a1004e 0x12745f38c408b5b 0x19fc3b9868711d6 0x1f640c3830b1596)))) (q (q (q (w 0x16b443b87b91112 0x132c09280271342 0x242c44045ad988e 0x218c3fb87b7149a) (w 0x9c4d0887910f6 0x1eec0b787da8b5f 0xb2c2d7467f988a 0x22245ce88908597)) (q (w 0x16b433f82cb10ee 0x9c62384cb1342 0x60405d859e8597 0x2d2416544cb88a6) (w 0x2d2409242cb824a 0x9c4c281568b5b 0x18ce06586328b5f 0x313455680af13c5))) (q (q (w 0x1022343c0270616 0x10260138be90f5e 0x298a138c2c904e1 0xc2c5f5834305aa) (w 0x35455087a90fce 0x1a84237841908a6 0x2ba45518601132e 0x1b5662386b1804e)) (q (w 0x1b54373c9751341 0x12722d6c5ad024a 0xd8c26683bd1682 0xd0c14782708dab) (w 0x1a8405782170292 0x278c39988e50c8e 0xc2c5518601155a 0x311c3ec8acb004e)))))) (q (q (q (q (q (w 0x222425784950f72 0x16142d6888b112a 0x1d243e14149824a 0x2554204873f012a) (w 0xee4551875b132e 0x2a5420c8443093a 0x9c601384b31342 0x25543a480951121)) (q (w 0xc2c16483430d3e 0x21dc44a87b91076 0xee44d0833304e2 0x1b5454a8443093a) (w 0x52425981250596 0x1f64565868684e3 0x222c3fd88950f72 0x268413886b110ca))) (q (q (w 0x4945a481490966 0x1f5c1f587e28293 0xa3e168861e84e3 0x2a5452184430939) (w 0xd8e2a4836312ea 0x1eea204c9750da9 0x10644ba802716f2 0xb2c0928409152a)) (q (w 0xd8a257c1251692 0x16b64d08b31092a 0x1ee420581830ee5 0x222424684950986) (w 0x5240b485ad095e 0x15c2246c1250596 0x13d422d88250a8a 0x1efc25483eb12d6)))) (q (q (q (w 0x1f1c3de87b50f86 0x1c6c36e873f0a82 0x12cc483875b0dc6 0x61c3dc44af804e) (w 0x110c24e83a9095e 0xd8c2048a950832 0x5242d685150bd6 0x123425981250596)) (q (w 0xd0a0a4c1251692 0xcd444f867f0c26 0x97c4c984cf0a0e 0x1b7c34b863105ea) (w 0xc2c00e80c9162e 0x222443c87bb0232 0xb2e01385b7113a 0x115c14d80eb05c5))) (q (q (w 0x264c62084e901ea 0x177c48b8333128a 0xd8e1b585b714ce 0x133c19989450b35) (w 0x245c2db836b06c6 0x841d281bc86c7 0x69c1718bad0662 0x258c3f14021877e)) (q (w 0x69e3e787a90fc2 0x1f644b68acb0955 0xdd40538553034e 0x115c06a81030202) (w 0xb744a2899309d2 0xc9c11789470042 0x3d41dc83bf0536 0x10642188443093a))))) (q (q (q (q (w 0xe845338507096e 0x177c48b82bf0596 0x25d41b181430b6e 0x8617381250292) (w 0x166c2188c3d1289 0x245c01084cf152a 0xb9c09281490b6e 0xb9c1b1867f004e)) (q (w 0x2d24092814912ea 0x16dc16d4021824a 0xa6c4e28326814f 0xb9c4ba80f51012) (w 0x2d2422189170b6e 0x245c01080a7152a 0x1baa010c1250292 0xbd2053c281128a))) (q (q (w 0x1b5452140f595d2 0x9c08c8b168207 0x50e01388e4824b 0x526304860f119d) (w 0x20d44b089370d65 0x91453f8b3b0d2e 0x1e4416a80271412 0x216443087b310be)) (q (w 0x9140a141a7909e 0x27540b481491412 0x1f9a0dec49f0946 0x22143e388c1126e) (w 0x124434b8b3b12c2 0x9140138663068e 0x6f4197832b1412 0x128c0a48021034e)))) (q (q (q (w 0x69e24f89d502d2 0x1f4c3b681150881 0x6f642788590f66 0x2fc2165caf11545) (w 0x9140a184911676 0x9c0a4832b1412 0x69c0cc81a3037a 0x8425189d502d2)) (q (w 0x30dc07c4199893e 0x8c42be41a7804e 0x24c02a8067046e 0xdc19682ff05fa) (w 0xf8c20781a712ae 0xd6c274855d0576 0x113c54a80490176 0x192c56e859d08a6))) (q (q (w 0x6641ab84430892 0xde24f83a10042 0x1c2457584c50531 0x145c24987430832) (w 0x21843d9885b0632 0x1260a4884f10b2 0x572033c02713bd 0x840248093865a)) (q (w 0x1ea2024c49f006e 0x4de09b878702fe 0x1fa20cccbd9110d 0x9c18c88c30596) (w 0x2a8c2ff8aac834f 0x2c643e041bd804e 0x6f45ef81150f92 0x12c20dec0270d6e)))))))) (q (q (q (q (q (q (q (w 0x1fa43f087e30eaa 0x1d62118c02702de 0x3084387870b0b42 0x1f0c11bc3811546) (w 0x8c43e487b70f82 0x12c2118c0270292 0x1ecc42d829913a6 0xaee427885910c2)) (q (w 0x69c5e9897d0f61 0x52419781bd0332 0xcbc1184199804e 0x97c15d827b0332) (w 0x114c2ce84c501aa 0x12422184490c96 0x24fa01bc021006e 0x106462387d3155e))) (q (q (w 0x843d98c25152a 0xb2448a4049804e 0x52402441998c02 0x8240ae4049806e) (w 0x127c25183bd076a 0xdc612873b0092 0xcac0cc883a806f 0x225c0a48027112a)) (q (w 0xdc3dc802110a2 0x5bc19787d88093 0x1ee401088510092 0x9c11b4037806e) (w 0x178c15f8a7e8093 0x1a843a185f30b42 0xc6423686df12c2 0x21843d983810c12)))) (q (q (q (w 0x9c428884f10b2 0x69e30488968333 0x5a401080930331 0x2c7454a841913aa) (w 0xdc24f85791512 0x213c4b787d28333 0x840ae832d066a 0x21420ccc49f0332)) (q (w 0x127c01081990126 0x282411c815c8127 0xef454a88090a5e 0x24c612873b0946) (w 0x24ac52e415d893e 0x128c1de815d0333 0x309454a873b1012 0x2a6201bc0370126))) (q (q (w 0xcb4428409387da 0x6f62218c3a82bb 0x32401e806f0001 0x1afc4b083cb08da) (w 0xe041f684bb0dc6 0x9c0494001804e 0x284408e80c880df 0x116c22f86dd07ca)) (q (w 0x1c844918b9b0e1e 0x237442f4093804e 0x161419a87d30126 0x214c430885509da) (w 0x1f4a049c8591066 0x214c049817d066a 0x8401b8833109e 0x24e010815d065a))))) (q (q (q (q (w 0x8c601388d702b1 0x284211bc41913e9 0x106423d427b88b6 0xaee013845308ae) (w 0x24e01380930039 0x2165c0270039 0x95c3b6818f00de 0x20cc24d88531412)) (q (w 0x213443083810c12 0x843f9884f10b2 0x133c3258037028e 0x9c00e832d0126) (w 0x214419688228003 0xb2a000c0210002 0xcb400e406f865a 0x6460c888a48127))) (q (q (w 0x213c42c86050091 0x84049886110b6 0x574000c0270002 0x600088230042) (w 0x1db432a80db1651 0x67c0d0875b0f22 0x130c3e9883502d2 0x123c54483350662)) (q (w 0x2732024c027109e 0x263c357866109ce 0x2b7c53883e508b6 0xcd43e9817d13fe) (w 0x25ec4aa8a370952 0x161441a82c90eb6 0x215442787f30a2a 0x218442f8603109a)))) (q (q (q (w 0x4360885710a6 0x138a049c0270042 0x27341a384c903ba 0x263c35785d10cc2) (w 0xc5c22d8805164e 0x2b64538882b07ca 0x1a5c51b8adf153a 0x25ec0be898b12aa)) (q (w 0x1f4c551875b120e 0x214c42b80930666 0xdc2c280490d82 0x213c3f980010a2a) (w 0x217c301884d10aa 0x9c2b0802110c2 0x57641980368093 0xfac1998bb90fa5))) (q (q (w 0x180c0ae88530126 0x12442d886110be 0x1260138021109e 0x24e4298c3915c9) (w 0x12601380490039 0xb6e1de83b50411 0x9c00e832d0091 0xbf604a885a8093)) (q (w 0x1f4c11c817d1412 0xed41de83350a5e 0x6660cc8a9485ff 0x214c42782ff0039) (w 0x8448386e3004e 0x4360873b0936 0xbfe013815d09da 0xa745978169161d)))))) (q (q (q (q (q (w 0x178c01384ed057e 0xc0459089ab0b76 0x14bc122850d05f6 0xee4504857b040a) (w 0x126c16d83b5077a 0xef402480370332 0x1cec24d82ff076a 0x6000815d0d82)) (q (w 0xf9413d403792ea 0x1f4c0be84bb0972 0x12a406480b512ae 0x24c20c86e30dba) (w 0x217c38789070eb6 0x213c42c885310aa 0x216a024c02712d2 0x2584371809515c6))) (q (q (w 0x24e19a87d3126e 0x2d642c84cf0325 0x1ecc0c380930039 0x9c2db885310a2) (w 0x1242db80b51692 0x2144000858512d2 0x8442c8037109e 0x117c3508be4803b)) (q (w 0x1bbc124824d08b6 0x13d404a84a10bb6 0x1fcc1d4810310b6 0x18344268855109e) (w 0x214c3d9818710be 0x8400086d510ae 0x1cec24e4049804e 0xdc00086d50092)))) (q (q (q (w 0x217c41a82c9003a 0x2d2400040498042 0x18bc5dd40498092 0xc9c1a1822f0d3e) (w 0x15244eb8bc7060a 0x61c48b8a5d057e 0x25a42db88530f66 0x1243148b49004e)) (q (w 0x40108037003a 0x9c4bd401d80de 0xde0138b3a8043 0x206a024c32d1041) (w 0x60c3b14093865a 0x300443c40b58f52 0x228c0be87e68207 0x20f40be87d082bb))) (q (q (w 0x66601386fa8327 0x72102c5b714cd 0x1be405a401d9586 0x5a4261840f016b) (w 0x2a5439d81ea84f7 0x1b6c44242db803a 0x1a40e4824285f7 0xd1c0ad82b1048a)) (q (w 0x9c35089290d0a 0x55e013815685ff 0x12f20adc02702b5 0x9c25c4301804e) (w 0x5660138158864f 0x11ba1b1c02708e1 0x9c236436b804e 0xe8601384ba86eb))))) (q (q (q (q (w 0x174a1d2c02708e5 0x9c1e543bf804e 0xf3601383cc8797 0xf3a1e4c0270791) (w 0x9c4e043cf804e 0x110601389a68813 0x259a236c02714f9 0x9c50f446f804e)) (q (w 0x11ce0138a8c88e3 0x25f223dc02711f5 0x9c514448d804e 0x124e01386008923) (w 0x1d6a24dc0271545 0x9c33d449f804e 0x12a60138abc8943 0xada257c0271559))) (q (q (w 0x9c48842b7804e 0x12e601388fe896f 0x9da25dc0270e7d 0x9c2894277804e) (w 0x139e0138bcc897b 0x13ba289c02711f9 0x9c5cd44ef804e 0x15060138a1c8a2f)) (q (w 0x2a922a2c0270b7d 0x9c5694553804e 0x15e60138ab08abb 0x2d0a2d6c02713c5) (w 0x9c58245bf804e 0x176e0138ade8ba7 0x2fba2ffc02713d5 0x9c3994601804e)))) (q (q (q (w 0x18be0138af48c53 0x2fda330c0271459 0x9c60e467b804e 0x1ac60138c208d0f) (w 0x247a27fc02709fd 0x9c4a846b3804e 0x1b060138c168d7f 0x2a822d2c0270b49)) (q (w 0x261c24f4027804e 0x1b7c49481568dab 0xed4518836301aa 0x182446646db86f6) (w 0x25e416d46e992ea 0x15345df857e8dd7 0x1bde30487e88ddf 0x113a2dfc1190b7d))) (q (q (w 0x1b6a37cca5f1012 0x5a419a86f7022a 0x130c41987c90596 0x14b20d3c609034e) (w 0x2240d2897101ca 0x69c1ee8a3f040e 0x196441986090596 0x637480010986)) (q (w 0x1ba400084030c31 0x69e4ba800192f2 0xdaa30cc00913e5 0xe9a1b5c64f132e) (w 0x2bba1d3c3dd0c32 0x128a30cc15711ce 0x1c40ad46db9412 0x134c1e289088dd3))))))) (q (q (q (q (q (w 0xf161cd83650732 0xe921e6cb010799 0x118435746f7970a 0x23840ac46fb88ba) (w 0x26f237fc1130dfe 0xe6c35e470981e6 0xaf419582828e2b 0xf941d042838bc6)) (q (w 0xcae0898158857b 0x2b8a1f2c0d70c49 0x26541d0472f8b82 0x2bcc1198a868e67) (w 0x1cfe2a68a188467 0x20ba281c1e70a05 0x5f43aac7e5066a 0x1d6e49484928eb3))) (q (q (w 0x2e0a3b9c1231125 0x124c29f86a10e86 0x1f123cac609061a 0x1d6445081831066) (w 0x1ec5fa47a58efe 0x1f140b787548f5f 0x1e943ac88a11852 0x1e964c5849a8eab)) (q (w 0x2dca3e7c6a10925 0x1d64450881182d2 0x5fc3e281890efe 0xf823aac7550f46) (w 0x2f1c2f141f583ea 0x208e06387e68eb3 0x151a36bc6d70749 0xed41d1454797c2)))) (q (q (q (w 0x2a245d8873a91af 0x13b400085850806 0x2a9a46dc8010292 0x13b446d84c30886) (w 0x28c02381f691bb 0x18244b840a387ba 0x16145d886eb0cb2 0x52427688010002)) (q (w 0xb6402d81f791b6 0x2a144fe850d0e12 0x6945d886eb0df2 0x110c229810111ba) (w 0x20cc22485e30986 0x524000858511b6 0x29ca02dc4ed1002 0x2c7c165806504ae))) (q (q (w 0x69402d82e3038a 0x178c0808a8511ba 0xd5c221844908a6 0x27f428688330986) (w 0x16145d886eb0df2 0x236c40081490002 0x23c0d2405b89da 0x2740e282df139e)) (q (w 0x2cfc129809080cb 0x27403282e3001a 0x23c08481a480cb 0x172415181c504ba) (w 0x692047c09d0bc6 0x23c03282dd0666 0xf7404e803503ee 0x16c36d8359076a))))) (q (q (w 0x1964261883312f2 0x27f42868bb10dd6 0x13b4000858511b6 0x2eda032c8010292) (w 0x97422981c50202 0x21c0448435034a 0xf7404e80650012 0x16c1ac86db076a)) (q (w 0x25e44fe86eb0a1a 0x236c26188331762 0x20040a480010b0a 0x1854573400189da) (w 0x19612982ca80b7 0x178c2868b2300b6 0x21e00089750bce 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2064513),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(14,16309240014),(16,3440768),(17,136902553567369),(19,4722776342873476685846),(20,7674566194725924208775),(21,15503999111),(22,1720455),(23,128106460790951),(27,66524144861216),(29,2535548817783202240660741470543901),(36,13825957966),(37,114363102224523),(38,8523332624589384106118),(40,114363102093451),(45,1008905284121591937),(47,72845418363038630533013646),(50,16174686381),(51,70372771168288),(55,187),(63,114363102011527),(67,1121528810715881601),(69,113808983597131),(73,12550848566),(74,1585329197751590944),(81,586846450401634976841080094856),(83,460568707343608968540253733000),(85,309514329630138465305336471574),(86,139104932528309),(90,86871888756769),(95,986402131404865678),(99,9335174030106943537182),(100,1558304301049831450),(105,64078972100324597892792456),(112,14462490561363849658374),(115,716156463526002742),(116,1441220604195110944),(122,94906506713487256108621874),(129,1008919576698273825),(136,114363101438023),(139,13651113095330943262770),(146,124830593980743173806710813),(147,11437526317883373985814),(148,106394327382951211756339232),(149,14955417426364607916704153666395979791),(150,6715331001493094449206),(155,86871888822305),(157,133605831123130),(160,8043492070650799120522),(161,70372771102752),(162,123709286916303),(169,16309198998),(171,1288047087694594070),(172,1288047087694594062),(173,1288047087694561294),(174,1117015863494377505),(175,1121528813870399654),(176,123708950970525),(178,136354542321692),(181,8855148809893817745441),(192,8966135548799832473746),(194,54408008319310177917214753),(197,1008893188151312417),(200,9298240005718076661856),(201,1008906382692761633),(203,76171477315286115515269330),(204,70374851756058),(205,7017998479299016757760075512365062),(211,1121528813466951794),(217,98967590600871),(218,94018043199622),(219,136905305530575),(220,124804368777350),(221,14905419600110310195234),(222,16309199026),(223,74962367019223544285446278),(227,194620672491619),(231,1324087979945549830),(232,1324114368224616454),(233,1094501713648107550),(234,132507057873108),(235,819750800968704134),(236,1035927981128999046),(240,13208332681419164295238),(244,132505111175335),(245,8929260079450714431694),(246,1058466322915647630),(248,128105185681579),(250,8634058125027579117706),(255,1342104577746755594),(256,1342130966025822218),(258,139104933011625),(259,1013423729169260689),(260,1062978718233223343),(262,1135044011537334502),(263,837765199746654346),(264,1053937981860438159),(265,1053944578930204810),(272,25942769221037435847080815516898551768567796441114),(274,15089945614031377539106),(276,8855419053355559501905),(280,32342123337914710390685710),(281,1121528813870252205),(282,1121528813870096557),(283,10067009607),(285,71335294263840300300902575),(296,277328793864097631546246447120),(304,2028404386284037923462673126735878),(311,11289668611578937106450),(312,8855364983771751915550),(313,282270278373146871828672757766),(314,133605830877331),(315,563012083009781840),(317,1085491215858892833),(318,626472622208528154501192302766),(320,837769598330101906),(321,9187428909396083916950),(327,117270269065076169429549090),(328,1711543788650274848),(332,109412398870107956041179215),(336,16645005501),(346,2515308503280075520234416035397666),(347,7708172398800220013494626989596701),(349,675589977186844686),(350,12987084341975443939360),(353,126458535780558),(357,174),(358,13355924648406880313355),(363,614054529363309102598229131288),(365,15436824782),(368,9187406391946964574286),(374,114852565058373784709718043),(381,9298276038911934242894),(382,106394327400965610265853984),(383,8782716688778993129001801920798742),(384,12987084341976047943712),(397,2515266397298923014271456770277404),(398,1466515),(400,132502963167313),(401,13208413748962376736809),(403,1585337444088872992),(405,10551803340134145040398),(413,9335137998015014060238),(424,136905305669749),(425,1058460275534569670),(426,14794739153262386675778),(430,114857140422928841950863420),(432,1468216364308684806),(433,190221619118106),(436,851282596369686674),(437,157786026164250),(440,891425031574052344718489354278),(442,190221619183690),(446,1666456664482406450),(452,12175256455500821782538),(453,12175328513094859710474),(454,102266997989527),(463,1094503916765421707),(464,1585337444088807456),(466,1558295504352788506),(467,38884340962000073626939334094597849230),(472,18777373921608059924081185396179214370),(475,129207784546474),(479,124523824041332732282142752),(480,932341339932188702),(482,1089998118115205323),(484,1504246261309063238),(485,1504246261309063182),(486,1504246261308645390),(487,1504245711217672206),(491,133605831172274),(498,1012654900665982928595003195398),(500,1032515439619671655611281924127),(510,70730425516612727025131546),(512,8966135553747634798738),(516,576478346570022926),(517,123709286916241),(518,132505379938449),(521,1008923428546789520),(522,710651029405472784137509625887),(523,133056410894543),(527,1522266157712302098),(528,15503843411),(532,133605831172309),(533,13651113095330338922551),(543,8633895950355312517174),(544,68722698223645),(546,1135041812513841332),(547,7859263322892843270280),(552,136904768299161),(554,14093443095),(556,1612398074918617126),(561,9298275989428407902297),(563,12212194965348715659298),(566,16926990841650492131688462),(567,37781108803954884980383758),(568,563016481593032760),(569,10551803340134145040406),(571,1878064824006098994),(573,299615645461932312132019552281),(577,113812742193227),(582,576491542320398358),(584,4612231017761558331496),(585,3539072),(588,136905641320652),(589,3408000),(591,3506304),(592,3473536),(595,563013731606028348),(596,576493191252230170),(597,38689205256323997699883030),(598,9298240006262598221958),(599,576478346570055702),(600,1711436585461702685),(602,1085495067505270953),(603,576514084523606048),(604,68723436568618),(605,1558295504352665629),(606,4722884455657577693222),(607,9187577560622265974936),(612,194621209395299),(613,1094498968359354550),(615,15705358563),(616,16242229475),(617,16242262243),(627,576524531696156754),(631,53330005327897),(635,38690238458684245478744143),(639,86446239585456102966550550),(640,1085496717980852429),(641,297137347494716231541116469282),(642,117570471193471488694116358),(648,720663361889706126),(649,36574286124865180886564896),(651,70375254392864),(652,94904698711896048877920306),(655,1121529913381920978),(657,133606099558606),(662,16308682899),(671,3383424),(672,544999334170386520),(673,14905473674646081077292),(674,10551785325185745502233),(675,20605305834435705607050464214988701702),(681,70377133736044),(684,1085484072388919469),(685,9335151511563211866284),(686,86446239585456102966550542),(700,68727597850684),(705,1139544862318100653),(709,1139547611030405333),(710,11437499272096421175334),(714,68723436552224),(715,1058472916629209118),(722,38690090848694061414940704),(726,576493741612089370),(727,16926990787607296603275286),(728,13724918087124272185396),(729,9298280541963685331113),(730,921139219441970303187357696050),(735,3357640720776872411165),(739,9335169527061367193780),(745,10551803352778528759833),(749,66526963695648),(752,1121530463808970936),(758,8634058074443668545626),(759,1661898635270881328),(767,563012083009732650),(768,4722803382066446860314),(779,14351864145614343323654),(780,86445058993852977741291542),(781,14499438098204019736582),(782,297135835857880420980431011864),(783,14315123789751604543522),(784,2312442300355490579888528234397714),(785,14942159955973048975366),(786,15089733908562725388294),(787,15089887040847405711394),(788,576493741612023834),(789,3449143),(790,14295490713),(791,4722722284834474082321),(792,3547451),(793,720662262310920328),(796,193138594659002634868287946758),(797,76473450479738995181469900),(799,3481873),(800,6789217058629136621718),(801,85771571437601),(802,132502963200081),(803,3416349),(804,3514653),(805,16309305557),(806,3383583),(808,2547999),(809,2914887322415409610766),(810,3514655),(811,4722722284834474115089),(812,13960339591),(813,277331515939561726010775109666),(814,14794739135668052885538),(815,14499591248083033849922),(816,53330273763357),(817,136351656902713),(818,3186983),(819,1094504467595583690),(821,1751932143837470730),(824,1139547611030405324),(825,3186995),(827,75264229273503114548084790),(828,3350835),(829,4722884429816101527578),(831,123155906789409),(832,1400676665629884486),(834,3547447),(835,4722911480553876947000),(836,3383611),(837,3416379),(838,15503843478),(840,8965694149300729634845),(841,2515266397298923009767857142906908),(842,711649014735487006),(848,3547457),(849,3187015),(850,2028448957264014187361744988487686),(851,3219787),(852,14647165200672710262850),(853,3285329),(854,14942313105852063088706),(855,15052993570294320398402),(856,576529479565713515),(857,576527279736946744),(858,8855274911783164182555),(859,74960116142588953004081182),(860,1035926881885814886),(861,123155906691105),(862,1089951383434608754),(863,38690238436157449973497888),(864,4722875442959758254112),(865,3481935),(866,3514703),(867,1080944184179867760),(868,9335151512113102061741),(871,3357676749573891375135),(872,1711436585998639164),(874,4722776328030002585614),(875,1292583126337929242),(876,8855364996965891448886),(878,3514715),(880,5756041752418271895585),(883,16980574337),(884,10551893412126692392977),(885,15436882126),(886,1116972981198831736),(887,1085496716772851885),(888,1053922586415644778),(891,1558295503815524375),(893,123314123386405014953541657),(894,1720343),(895,316930483483928229463072055310),(897,14020646962703607758905),(898,1058459725644046478),(901,3416427),(902,3481963),(903,576519582283087951),(905,70730204155700337332338718),(906,73148092692946082948235378),(908,3357640720225304567830),(910,13651153631026661179442),(911,6678437513345541177480),(912,563003285842886688),(913,16309248150),(914,6789122481387425939603),(915,3416435),(916,3449203),(919,1139547611097522389),(921,1508776250423509024),(923,1558295504352665631),(924,3088737),(925,15436783822),(926,9297807599670978142223),(927,9187564045425672847533),(928,114852675792885822152736819),(930,1008926173902356513),(931,601707171482019217629267410998),(932,9335169526511208923344),(933,7859141725703306944662),(936,517250467903357363642553964614383215116354),(937,133605831123122),(938,16241279009),(939,71032730817082911062605962),(940,1139547611298889909),(941,2351232),(942,1139547611097530576),(944,37388310308301185847306183533889249311),(947,1058460275534078091),(948,7626800096939074717809861051875424),(952,1121528812259319953),(953,8929205979070312210459),(965,9187577560622870315190),(966,8265127720761850642528),(970,309521583996802971465259900962),(978,3121280),(982,13892763783),(983,62871780292669494613074056),(998,16980213917),(999,2629760),(1013,74960116147105199498666038),(1014,8707921672962785788108),(1016,819735405792378934),(1018,837749804301860922),(1020,927840490828922958),(1022,981864992377716826),(1026,2454431560583041301546289728946210),(1028,1728715),(1030,819754099772031030),(1032,123705595404321),(1034,16308953235),(1036,1135006073687965820),(1038,2007244),(1041,9335137963375833579550),(1042,13577312604388730871887),(1043,8670902071378999722038),(1044,123615100291544634567647238),(1045,1441220608355901472),(1046,122407096840658888262115334),(1049,1843357),(1128,16309248198),(1129,11806492700365566509081),(1130,12322934001327489499206),(1131,119860593516682),(1132,196819561537571),(1135,3383655),(1137,9150621011627119288416),(1139,10551947470165694996502),(1140,708176663915671796788658708502),(1142,1058459725644292241),(1143,100067302621214),(1145,3449209),(1146,3088705),(1147,8264979067335235330075),(1148,1558295503815794719),(1152,8486484160886587252763),(1154,932356186829086859),(1158,132506990280809),(1159,936862535235526815),(1161,19949416044135956002979846),(1163,139104933011640),(1164,2028448957264014187371642338213922),(1165,3481959),(1166,98968060395688),(1168,1711436585461702716),(1169,28723388447),(1170,132505379938511),(1171,116562259992721),(1172,3547423),(1174,1080949679992578107),(1175,792347517355773034457127649312),(1176,10551947470165694996494),(1177,10551974509357457203214),(1178,1089970077414260850),(1179,12765628834200219279389),(1180,1085497266528559277),(1181,1013423728900579470),(1182,1396182408629731366),(1183,1558295504352436253),(1184,837768498281513018),(1185,1049465169229701254),(1188,2629947),(1189,37782510797050629058805791),(1190,1139543212648366288),(1191,1139543212648317130),(1193,132506252337312),(1194,3514721),(1195,14094164121),(1196,123155906568222),(1197,10551893412126692425745),(1198,15503376519),(1199,810742502202261534),(1200,3383643),(1202,62871780391747587306209334),(1204,123157785616442),(1206,123159933100122),(1208,1134987379708313724),(1209,1008886590141939808),(1210,2072801),(1211,127007553347786),(1212,1843419),(1215,3383607),(1216,2629943),(1220,2072795),(1221,3416445),(1222,1117015865104793657),(1223,14315123807345938333762),(1224,14698070163),(1225,1139547611231699122),(1227,3416411),(1228,1134993976173994014),(1229,139104933011688),(1230,136355549806721),(1231,1094503917638443174),(1232,16644833409),(1233,1139539913509036205),(1234,138548934582331),(1236,1089973374874959933),(1237,98967590625448),(1239,13208413754460270542886),(1240,8892375602350840471697),(1241,8633787858466026315806),(1242,8929278060856559296542),(1243,8634085096041432768608),(1244,1139543212648366256),(1245,8265123215508995563547),(1247,9150670557827942449320),(1249,3481969),(1250,129206173802669),(1251,12322906976431257542726),(1253,3383667),(1254,15089999657227509891106),(1256,563013729122713632),(1258,9298172442926768193692),(1259,1139547611231781052),(1260,14698569932),(1261,3039543),(1262,113813010628743),(1264,1855553419247812640),(1266,8486321992267675230262),(1267,2028404384168011861222355525255174),(1268,9298275992726473170974),(1270,1117021357562339383),(1272,136905573703833),(1276,139104060317884),(1277,1085496717980590253),(1278,138555177189608),(1279,53330340937759),(1280,1058466322848465038),(1281,72846488503903778604712080),(1282,8670987648569691422859),(1283,11806492734450561318944),(1284,16174915760),(1285,1139543212648317098),(1286,63140865388220204789723465664258441250),(1287,1085497268139139241),(1288,34458075586179676921987090),(1289,576510784042172447),(1290,12064621012759039246370),(1291,13651108582383788974135),(1292,1121528814205984944),(1293,1139543210836074669),(1296,11585073225236054728730),(1297,950328247362216010),(1298,2535581007851665260734022372622370),(1299,1855553418979311648),(1301,1058466323049865370),(1303,1728716),(1304,1671318),(1305,133605361270938),(1306,9335169526511208882381),(1307,3449191),(1308,127007486197902),(1309,8670983144970063831185),(1310,13208386729564038815782),(1312,1058466322848104590),(1314,1117025214578606288),(1315,981899631557959818),(1316,1135044011537268948),(1317,1269907),(1318,1008919576832491553),(1319,123709085106321),(1320,8707921672960638042284),(1321,1135039063265132746),(1323,1711438235534458909),(1324,16711614569),(1325,132506923409581),(1326,136905574187238),(1328,1657386792259280913),(1330,1058466322915647686),(1331,16712106153),(1333,120410617782426),(1334,9298240006267967209642),(1335,13355924648408021327914),(1338,9335169527061702738093),(1339,1053921485226065969),(1340,2028466290842674116885172300431366),(1341,1099011915513651410),(1344,1135039612953886928),(1345,13356005721448725102666),(1347,1121528813870252208),(1348,132506252378321),(1349,124806650757288),(1351,30225396254380090508771338),(1352,1139539913509298381),(1353,7626800101776549144912080545464376),(1354,15436759246),(1355,1121530463809020113),(1357,16309248135),(1358,12987052816778052313120),(1359,139104932765880),(1364,15200693646216236204092),(1365,1878064824006230066),(1370,1736907),(1371,1040418382992457758),(1372,11437499272096421175318),(1373,15503868111),(1375,133605361016971),(1376,8634058125577939419334),(1377,183),(1378,1053941280395296874),(1379,139104932503705),(1380,114856845130852399227306033),(1381,981870484633411611),(1382,13208413754460270772294),(1386,136904701657257),(1387,75264524642109965081100456),(1388,38690238458675446231072799),(1389,1121529913046130869),(1392,1117024664487215311),(1393,136905574195431),(1395,1008905284121591904),(1396,711654509138894875),(1397,9298276039463033012434),(1401,1121528814205984976),(1403,1053965468711075873),(1404,14295441555),(1405,133606300934298),(1406,70375254458400),(1407,11806492700365767835677),(1408,581655),(1411,133606166667471),(1413,1121529914053157077),(1414,13577380161132188794897),(1416,115460734533766),(1417,98967724851368),(1418,11806492700915456532505),(1421,94018513068170),(1422,9298280541963685781712),(1423,9187311814154826997899),(1425,134705208270977),(1426,1666466560019808338),(1427,517250467903347459517702984785826153037890),(1429,2271889873848535090615370251567138),(1430,1292583126337576989),(1432,16644964481),(1433,837769598330101899),(1435,16711614581),(1436,16711065657),(1438,38689795660247137419395104),(1440,139104530219221),(1442,1058470171944280203),(1443,981871590655082529),(1444,2072733),(1445,1324114368224616471),(1447,7383693401798483610300883088785451),(1448,11289920815357093109783),(1449,13288783955),(1451,8670956117324985655441),(1452,114363102445583),(1453,252569993078367505851036745734),(1454,13289054361),(1456,1914089222441812010),(1457,16616688732437931716369072554770653190),(1458,1085497267669303441),(1459,130304208887976),(1460,1085496716705767594),(1461,1085496717511073962),(1462,133055538430150),(1463,111838108835827811588194388),(1464,123708950970513),(1465,123705796829329),(1466,1085496717980950733),(1467,1228871),(1469,106390084321065885076029457),(1470,63475173277808086433841299),(1474,679959),(1475,1666466566462398514),(1477,117570471175457090184601610),(1478,792729752825872427),(1479,792729752825061391),(1480,1794205),(1481,9298280542513911357651),(1482,262473513392650549699564290058),(1484,1139547611097555113),(1487,10884029392041627942946),(1488,11843327642267988451354),(1489,13872496542763753201720),(1490,15436726355),(1491,1711436585662947388),(1492,1396217599444312114),(1493,139104396091604),(1495,4125806661722910743014263376384913609589063714),(1496,1135044011537342695),(1497,1139539913509396685),(1498,549957784193497929607120731413282958934050),(1501,1139543212648169648),(1502,11806492736649853075488),(1503,129206173704365),(1504,132505379643537),(1505,828762947891413043),(1506,1139547610493149365),(1507,139104060121269),(1508,13429788193594314154028),(1509,30225285546889652440727562),(1511,1010267275345448851108805279782),(1513,1116992773615460380),(1514,11806492734449621663761),(1515,11806492698165737947153),(1517,117269494108169190139822114),(1518,1116992772810154000),(1519,8855419025868774957083),(1526,136905372786872),(1529,6863008500583537827867),(1532,136905506594969),(1533,16616688715104353277841031299877453839),(1535,1117005969499996217),(1537,9003105606937009922230),(1539,9335174030110903369933),(1540,12765628834200420605963),(1541,856725236208822013031818412063),(1542,708177872841491411418101317646),(1544,86871619936289),(1546,9298145417475747004540),(1548,9298140900131283918875),(1551,8043618171433854951451),(1553,8855139796093801996316),(1555,9150593969141250998304),(1556,123705595469969),(1559,8486484144393913065499),(1560,133606099607758),(1561,11584825526706189361181),(1562,981871590654828571),(1567,9298240006267967594703),(1569,56825306493165181198278796),(1571,159),(1572,1035914782559707169),(1573,5829828728713110102049),(1575,1139547059864403996),(1576,203417369329699),(1577,2454448890835900699883448677187600),(1578,1085496716705276043),(1581,14698045463),(1587,1094498418536603798),(1590,1013430326843285711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2401217 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a047c6e70001 0x7bc1ac8555178e 0x23c043800112ea 0x15542bd85dd0d92) (w 0x21c492800106b2 0x2eac2bf4087811e 0x21e0008925010e 0x27630a8613113d)) (q (w 0x4043810192ea 0x4260db8b30810f 0x113c50d83d11389 0x2f1c22185fd00b6) (w 0x178c53389750a92 0x42404780010b82 0x90c4ab83368293 0xae41ea802f05c6))) (q (q (w 0x177c2218453089e 0x8ac117831f1436 0x299c2f1829b00b6 0x42404789750b82) (w 0x2ae2017c0870002 0x228441e84c70d02 0x6de30a889b113a 0x2c7c5638091074d)) (q (w 0x15cc197898900b6 0x25a42fe8583065a 0x13cc5338001036e 0x3542f182bf0bbe) (w 0x113c016835b0572 0x2d04017844308a6 0x1cbc2f18149099e 0x42404789750b82)))) (q (q (q (w 0xbe000808706ae 0x299c2f1829b1355 0x42630a889c810f 0x2720a4c26910b5) (w 0x6de0178407080a 0x96402d8b230eb1 0x1dc40db80010afe 0x7de4d0802f013a)) (q (w 0x8440a08303066d 0x114c042807b0106 0x15d416c82950146 0x178c56380230886) (w 0x16c56083590bbe 0x15542a485fb0bee 0x26245a481f70aae 0x2743b881b70002))) (q (q (w 0x44ba89a1005e 0x8c30a88788047 0x7f40fd8546805f 0x27630a87748107) (w 0x2a52051c1010001 0x241d1410195c6 0x2a542aa8a2e8283 0x8c0008a870afe)) (q (w 0x1cea0dbc08f0146 0x95c0db840d0e5e 0x256403882cb013a 0x311c05180230002) (w 0x2760008975011e 0x20dbc5c1152d 0x143422841f79312 0x2b545cc84d28423))))) (q (q (q (q (w 0xb6c151c50d1336 0x23c05181f70046 0x125413d40238002 0x9ee62380a30002) (w 0x9ec33f8b490001 0x18544dd427b988e 0x14bc4e280868573 0x15241b185fd06f6)) (q (w 0x8c43278109132e 0x45a482b902b2 0x9ec04e808f0146 0x7dc4b68c4712b2) (w 0x296c1188108810f 0x28c5a483590572 0x311c4ac827b013a 0x16c2e081f712da))) (q (q (w 0x404780870b86 0x1b5c49840238046 0x25d4011405b8246 0x25d400040238002) (w 0x2082000c023005e 0x1fe42ab8a1904a6 0x8e57185c30546 0x8c4928bab15e5)) (q (w 0x14fc51340238e5e 0x1384088851a805f 0x8424d8a370e16 0x1ae44c98935098e) (w 0x1524545891d158a 0x13cc00085330aae 0x2b9a043c75d0a1a 0x5e4063408f92ea)))) (q (q (q (w 0xa9c1ad8347121e 0x1ca427184e10b1e 0x14fc0108697146e 0x178c2d083310cee) (w 0x24d426384f30002 0x1bc4589891d1326 0x26ac5458a0b000e 0x1584286800b001a)) (q (w 0xbc0c7808e813b 0x95c007809d057e 0x2c00386b91626 0x1d742868001001a) (w 0x1e043857f048a 0x1c047c0650afd 0x1a42044007810e 0x40638137074e))) (q (q (w 0x110c22980d5188e 0xb640e289891692 0x15541ac85c30bc6 0x2f1c0038ac70a92) (w 0x8c00385c30bc6 0x21e0008066800f 0x101c20183050d76 0x2a7c492409d800e)) (q (w 0x276003809d057e 0x44298aff0f75 0x27e40db89248147 0x276003809d018f) (w 0x178a084c61910a1 0x13fc08441118536 0x143450785e88213 0x2d240c28516836f)))))) (q (q (q (q (q (w 0x100c088800115ce 0x17e40db83e3080e 0x19ec45041118bf6 0xafc09289e0830b) (w 0x222408c8185122e 0x1eec42989890306 0x6160008775107a 0xc7c0c286430a2d)) (q (w 0xc142fc8111064a 0x101c20183330002 0x15244fc411187c6 0x27408880c6830b) (w 0xecc3f64007800e 0xcc441040c78a52 0x11542464111800e 0x178c27982bf09c2))) (q (q (w 0x10640108a370bbe 0x9a42c785930b42 0x20e4010872910fa 0x400380230222) (w 0x6dc024884e836f 0xa02024c0071106 0xb840618583063e 0x12fc2cc859b158e)) (q (w 0x1c08889170b6e 0x220c26380488187 0x21f428a84cf0186 0x235a024c023000e) (w 0x152429480531312 0x12443f80c39416 0x2d240814111800e 0xafc18289750686)))) (q (q (q (w 0x444268891713ae 0x1a5c024887f0a92 0x401180070a7e 0x1264e184a08047) (w 0x1482081c4770935 0x1512088c1ad0362 0x101c2bf41b7822a 0x8c6284858083ef)) (q (w 0x128213dc4e90bbd 0x14fc55442a38e1a 0xe8215cc5350c0a 0xa2431042d987f2) (w 0xb8e1f5830085c3 0xc060e285c30ab5 0xdc2181c1e51655 0x1b1424f4333854e))) (q (q (w 0xe9e4cc87e68747 0x24ba1d9c7a50be9 0x10435243d18002 0x12ec47c80b10872) (w 0x56400a86dd0c02 0x44c257849f0caa 0xf5628b8afd06e6 0xfc00a81fb13cd)) (q (w 0x1954257815905ee 0x114624d868b093e 0x50a22ac6070a2d 0x12ee18584778002) (w 0x154a1d9c30d0765 0x92c14744bf8b46 0xa3e1a28343048e 0x1b1a276c16f15fd))))) (q (q (q (q (w 0x126a079c0f301ee 0xa8c29040f78002 0x13fe164885e8547 0xf42284c001005d) (w 0x216a1e8c851168e 0xae22a2c8910246 0x155c4df42b9861a 0x9a425445478382)) (q (w 0x6de59681b68aa7 0x2ef22adc605093d 0x21b22b9cab91302 0x15d61a5834f0a36) (w 0x22dc0e68ac3108d 0x27fc18382248b37 0xcb442e82c9006e 0xfc435783350fca))) (q (q (w 0x1d5440788ad10e2 0x232c22d845f108e 0x1af457c8ab48b87 0x12a22e4c3dd0096) (w 0x13c13080bf0ee6 0x2be435e803900a6 0x90c0fc85c9124e 0x11ec12282490f46)) (q (w 0x1d544568871167a 0x1f94196885d010a 0x232c27a82c9066a 0x426e859b0392) (w 0x14e19888470396 0xb243aa85c30b49 0xcc402988471196 0x11ec3d140538002)))) (q (q (q (w 0x1fc3d683e301da 0xe6c05f459b8eaa 0x9c2d78893021e 0x187c18389fe8b5f) (w 0x1af401c85af1716 0x22b4438892715f2 0x40428755101e 0xcb442e8331108e)) (q (w 0x12822d7c3350fca 0xf7c1ad89af1236 0x11ec3d185af0b87 0x934124808500a6) (w 0xcc442382c9167a 0x232c27a80010eaa 0xd0c41989a888f7 0xcb43aa84930d42))) (q (q (w 0xcc442382c90002 0x11ec1f185c28b5f 0x2284000808500a6 0x22842cd88cb0b5e) (w 0x211c46582c90b5e 0x10841d240538662 0xbfc44986df0246 0xdec29380d50732)) (q (w 0x2b8451c868d09a6 0x232c1648053116e 0x211c00080850eaa 0x1f94196885d0662) (w 0xe92029c561066a 0x193c55d89970832 0x35444988e70246 0x28e4346837b078a))))))) (q (q (q (q (q (q (w 0xcb442e80850eaa 0x83217fc3350fca 0x1bda1e2c9270b16 0x2332210c8e70246) (w 0x22fc1ac858b0572 0x108444981ed071e 0x15843aa8a5d0b42 0x265c49483dd06f6)) (q (w 0xbfc1e2849b0926 0x4042856100a6 0xcd43f2832d10ba 0x8b4292821280a7) (w 0xd944a182430096 0xf741ef85810afe 0x101c12b807f80fe 0xcc41968053118a))) (q (q (w 0x2544504053810a 0x1f943aa8a128427 0x23342458893188e 0x442e89a9061a) (w 0x8b600087550286 0xbd417fc3070375 0x37c03982610c46 0x24a4257815901ba)) (q (w 0xe3e00084930c62 0x224c3e284810425 0x220c1c781230226 0x21c429f86e300a6) (w 0x1f943aa880f115a 0xcc44238001188e 0x93c124882f0efe 0x14e42e822d049a)))) (q (q (q (w 0xcc412b808500fd 0x1d6c498407f880e 0x231403f82ca8427 0x2d8c0ac422d80a6) (w 0xb041628309071f 0xbc0a1892901be 0xf1600084930812 0x1eb405f842f0e29)) (q (w 0x564449810f08a6 0x102449480d51262 0x311c3f287550926 0xc1c30f44218002) (w 0x11ee0aa8b8b05ea 0x12bc246850517b5 0x124c318826108f6 0xc240a142618002))) (q (q (w 0x1a5c5eb8261048e 0x1ac03680010a7e 0x203c45688710842 0x108662387e50eaa) (w 0x24a406f850502b1 0xc1c30f84930812 0x21c41a38343048e 0x311c3f2880f115a)) (q (w 0x11ee000875517ae 0x24a406f8247071d 0xb042498409078a 0x1d5440788ad10e2) (w 0x11ec0008c470fca 0x211c000875517ae 0x108403487cf0662 0x21741658331108e))))) (q (q (q (q (w 0x8b6116877f0002 0xe3e1ce820b0a61 0xb14039807504c1 0xd141a383c50612) (w 0xf16000853f0d2e 0x44c44984850f89 0x1bf40ab44218246 0x124c49484430842)) (q (w 0x1d5462387e50002 0xf141228a088843 0x203c3aa8c470fca 0xd0a23dc871115a) (w 0x7740f182ad05d2 0x10841ac45258002 0x20bc198884708f6 0x14c462822d1106))) (q (q (w 0xe64502405390ba 0x108606d8026845b 0x1f6a23dc1851775 0x166e608879902ea) (w 0x223a2d7c9b71135 0x45c3e045c3822e 0x1726000849e822f 0x1f7c4da8aab01ed)) (q (w 0xcac3f445dd8fca 0x2dc22f4c8610f92 0x16245d345f78342 0x265c4c582f50e6e) (w 0x24c4091864f0d16 0x17ee04283de8bf3 0x1a309c50d0b01 0x16dc2cc40078786)))) (q (q (q (w 0x18663048bbc8b33 0xb8a16cc61105b1 0x68c5b842e38c22 0x183e3078bd48d03) (w 0x2e52303c6070d7d 0x5bc37f46a5835a 0xc0e26b83028d73 0x1ac22b9c6090ae5)) (q (w 0x18542d246b18c0a 0x20e0d680828b4b 0x13da30ac61515b1 0x41a244f78c1a) (w 0x56c32686970c1b 0x182e30586868d7b 0xeca25fc603097d 0x184436043b38c12))) (q (q (w 0x18461de89d68c07 0x1fa2343c2c90fa1 0xe342ce46bf8e7a 0xc3420a8932871b) (w 0x15fc0f8857a882b 0x31e1db854b018e 0x7c63c882d510bd 0x1f5c43b8123109d)) (q (w 0x1e6421088528af7 0x1b063ed8889107a 0x1b26218831d0b3d 0x56236dcb33041d) (w 0x167a2aec55d183e 0x145a13fc43104fe 0x1da236fc17b07da 0x267444f88a311c6)))))) (q (q (q (q (q (w 0x1bc634387e68dcf 0x231a27fc4ff1069 0x186237bc8450592 0x1bfe44a86f98592) (w 0x1c263f1824f0ec5 0x31238ac24f0285 0xc64430473781ca 0x14c239ec9a50f66)) (q (w 0x23323aac52916ce 0xbdc17c830d04d2 0x1eec0c1877485ef 0x27144eb41838c86) (w 0xfac42d46438aa2 0x133456a87548eb3 0x184e12a86128eb7 0x1d762dd8adb0f15))) (q (q (w 0x17d414882230c3d 0xd161a2834303c6 0x10c3b4c2170d49 0x3d23b9c2f505e6) (w 0x8823bfc7a90616 0x2ad41ee422186e6 0x1b241e04145828a 0xe9a364c4cf0596)) (q (w 0x262c07b41a7834e 0x1fa43f184b1074f 0x12c641987a912ea 0x115c22984eb0505) (w 0x2d2141c0ef05ba 0xd0c299824516ca 0x262c34b85f50682 0xd0600080f70a7e)))) (q (q (q (w 0x1bc42f985a10bc1 0x3dc1a0898b057e 0x1fa430483190962 0x2b0c41987a912ea) (w 0x161c14c41d383a6 0x18143ec87d70e26 0x126c38584170fc2 0x1f944bc87e10d62)) (q (w 0x1fa43f1860503a6 0xc642bc441792ea 0x1fa43f287e70963 0x20cc3d481d312ea) (w 0x25d418c87e889d7 0xb2a2c3c8330f52 0x1f4c1ba837b0412 0x1f6424d8997056e))) (q (q (w 0x1ea4249863112f2 0x17d429987e51066 0x105c29f87430b0e 0x1fa43f1860503a6) (w 0x2ea4229420992ea 0x82420c85890bc6 0x13ac2c385f30b42 0x14fc24987430d0a)) (q (w 0x2b0c0e987e50fa2 0x25d43f487e30c0a 0x1f9c2bc87e48413 0x1fa410481d31762) (w 0x25d43f4831912ea 0x1fa20e9c8330f52 0x1f9c41987a90962 0xd72104c7e512ea))))) (q (q (q (q (w 0x181429f87430632 0x25d43f482090fc6 0x82641987a903a6 0xade0e989530dd5) (w 0x1d0c564435d8412 0x1fa418c853f0882 0x441987a912ea 0xd7426081690412)) (q (w 0xafc18c83408413 0x20cc3d489750fd2 0xd6452d895e8633 0x179c2dc85bb0a1a) (w 0xc6610483190bc6 0x192c00e86c90289 0x74c4bc8319099e 0x295c3f441458412))) (q (q (w 0x16140d388330f52 0x51452285330412 0x1e94260897503a6 0x8244ba8585034e) (w 0x281c4604145856e 0xa7408241a79086 0x2ba43d941d38216 0x8265658851022a)) (q (w 0x1eda14ec36b02ad 0x2fcc41d42b78616 0x1f8c0b787c28633 0xd762f7856e8683) (w 0x25da1b5c3ef1619 0x146a026c659009a 0x138a1d7c3ab075e 0x2a1a0f3c1e703be)))) (q (q (q (w 0x1d4a1ddca190776 0x31a20bc4251622 0x300c2f140c796ea 0x1e140c387988883) (w 0x6340bf87ba8937 0x131c42b449b8936 0x279442144b190b2 0x138e00084928983)) (q (w 0x1f8a1e7c6c5079d 0x2412275c77d02f2 0x6144a6456f873a 0x161e09183a4830b) (w 0xba024c0490ae1 0x6845b9402f848a 0xe74025852e8343 0x2f405c8a2a8b13))) (q (q (w 0x5a452784c28173 0x3bc2f0c67f016a 0x12c02a45ef826e 0x1ec028839300ba) (w 0x145c2b383b280ab 0xb4c506405d8b2a 0x20dc228460585a2 0x6b405782a9107e)) (q (w 0x16b4257824b050e 0xc342ca80670c52 0xa842ce46098c12 0x1e40b342a186d2) (w 0x12640804369825e 0x10b4391816314d6 0xeec585835882c7 0x6cc545815e8933)))))))) (q (q (q (q (q (q (q (w 0x741b2804c8367 0x1345838924809b 0xe342f1404d803a 0xd6421285b908a6) (w 0x15fc11d820e86cb 0x2da41c8854b0dde 0x12d42f3420f87fe 0x9ec22744b58a1a)) (q (w 0xe361c685e484f7 0x132a286c51f06b1 0x9fa28fc44f09d2 0x147e227851f09d2) (w 0x1bcc2d481c709cd 0xe0c1c0862314f2 0x16a619a87e68707 0x20c22f2c5350765))) (q (q (w 0x1b428245a98b52 0x1472325c15b02ae 0x2d8a364c1ad0362 0xcb402946ef91a6) (w 0x1c4e116875680a7 0xe923a9c0010a7d 0x1b7408e84af0162 0x1ccc1e543a5893e)) (q (w 0xe8224fc47906f6 0x43c0ac864d0dc6 0x14c417449f893e 0x12bc17582ae80a7) (w 0x124e249868501b6 0x1bea399c3eb08a9 0xb2403343e587ca 0xa4c48c46fb939a)))) (q (q (q (w 0x175c10f837308b6 0x8447983430d66 0x2bf21b9c53f0d2e 0xfcc0dd86ad08b6) (w 0x20ac307824707ee 0xf821fbc53f0d2e 0xd9e1cc8367011a 0x12bc03382eb0919)) (q (w 0x6843af47578002 0x1e9629984be8f47 0x1e121d1c3a3138d 0x1e1c00084ed092a) (w 0x2b0c3314785988e 0x5e42ca47858f0a 0xcfc2b847c5849e 0x5e43d147cf8bae))) (q (q (w 0x1e8e6238787026e 0xcc4000866300cd 0x1e143c84067861a 0x19c3d347858d2e) (w 0xb2c3d187910f0a 0xc34381861880cf 0x1c0c4ba87a68e07 0x434b874300ce)) (q (w 0x1bc3a987a30f22 0x1c41e686e880cf 0x18463088052879b 0x14a1ebc3d700a5) (w 0x1c441c43e987d2 0x1c444247858ed6 0x245c02947a38f02 0x1fe638083708fcb))))) (q (q (q (q (w 0x15fa033c0db00cd 0x203e2aa880193f2 0x14a410c01d00a5 0x99417a459f8b3e) (w 0x44c3e3430f861e 0x1104029482f8b52 0x1aa40f083a28883 0x7fc489866d06be)) (q (w 0x8451b83810546 0x14b402941e18002 0x24b41a0814283ff 0x720a1c00110b6) (w 0x2d40b48b7112f2 0x1d0c3a0401d8cfe 0x429f85ad0332 0x126000804886bf))) (q (q (w 0x1d7a296c2230cb5 0x1e1a29fc76302ea 0x62629f818902f2 0x14fe091830d05e9) (w 0x196e42d8acd10ad 0x78c13482c10ee5 0x1aa6266875c8cdb 0x14a216c42d00a5)) (q (w 0x16ec029427984f2 0x16762ce80528b77 0x134a266c4cd00a5 0x41a344d38b0a) (w 0x10d62c28434868f 0x14a193c001064d 0x16f402945b78b6e 0x176600085d88b7b)))) (q (q (q (w 0x175a2eac0010ba9 0x109402945d78002 0x10ce2198052884b 0x15aa218c43100a5) (w 0x42fa456b8002 0x15b6000856c8beb 0xe822f8c0010be1 0x42f943a18002)) (q (w 0x16e62dc80528be7 0x15c21a1c0010685 0x420445718002 0x1d0651980528813) (w 0x2922268c58509a1 0x457e475f8b0a 0x10a621480528ec7 0x1232418caeb00a5))) (q (q (w 0x65c029448d8002 0x211e2c28b6c832f 0x14a42ecb0b00a5 0x401048719682) (w 0x128600084a08043 0x12a2387c0010e1d 0x425744a98002 0x220e2c28bb0895f)) (q (w 0x1d42333c66700a5 0x234402947518002 0x205640a80529127 0x14a200c40100a5) (w 0x425b478b8f16 0x1d1e3a38052896f 0x12f2450c58513f9 0x427344bd8002)))))) (q (q (q (q (q (w 0x22b64c9805289cf 0x145a45bca9b00a5 0x425545178002 0x22fe2c28a748957) (w 0x14a462c9d700a5 0x16142e3413b8276 0x6060c080528b8f 0x16b2465cabf00a5)) (q (w 0x458a45ad8002 0x234657d8052919b 0x195a391c72300a5 0x435b46578002) (w 0x234e0008b268d6f 0x18a2300c0010c01 0x45eb46298002 0x18be000862e91af))) (q (q (w 0x19ea46dc0011525 0x29ec029467b8002 0x2386618805291bb 0x14a359c0010d65) (w 0x161413e427584ea 0x9e000802684fb 0x14a0dfc1bf00a5 0x132c02948e598ce)) (q (w 0x49609280528997 0x1a420ccc0010331 0x832348c0530002 0x161417d420d8b0a) (w 0x1d86000876085f7 0xaf2475c5851725 0x16140f542bd8002 0x16662cc805283d7)))) (q (q (q (w 0x1112478c99b00a5 0x427644458b0a 0x1ae600086b889db 0x11422a9c0010aa5) (w 0x421044518002 0x23ee0008afe8843 0xa3a47ec99f00a5 0x436a428f8002)) (q (w 0xa8e00082a28dab 0x17721eac00107a9 0x408145dd8b0a 0x190e32180528207) (w 0x14a3adc75b00a5 0x438a475d8eba 0xdae000836a8e2b 0x84a17bc58505ed))) (q (q (w 0x81402942138002 0xe7e1cf8052840b 0x14a2c2c0010d81 0x41ae427f84fe) (w 0xd16000834486bb 0x69a20ac41500a5 0x13402941a78002 0xbe000802e809b)) (q (w 0x14a0b1c16300a5 0x41fe42a18542 0x176000805c87fb 0x14a360c0010dbd) (w 0xe34029450d8a1a 0x105e20b8052871b 0x1bba0a9c15300a5 0x41c146df8002))))) (q (q (q (q (w 0x126624c80528707 0x14a291c52300a5 0x4249451f8a3e 0x127e000849e8927) (w 0x1bea1d2c0010749 0x41b946ef8002 0xfde00083f686e7 0xe8a0dec1bd00a5)) (q (w 0x43e743a38002 0x600087028df7 0x14a1b2c36500a5 0x2fe4029401d803a) (w 0x14e35480528e07 0xc2417882170c19 0xb1416082a90c3e 0x216a178c6310d42))) (q (q (w 0x131c53746a9925a 0x118e23188a48f9f 0x2ae247fc2c7010d 0x2d82481c69712fe) (w 0x17c2483c4a1098e 0x12f442b4909861a 0x13d451e490b90b2 0xec61fa83b0921f)) (q (w 0x216c4298603109d 0x244e134848c9223 0x24563d08845058e 0x61c48bc9751079) (w 0x24765a487b09233 0x18b44ea49199232 0x1f440bf878f12f2 0x20f40b4891902de)))) (q (q (q (w 0x14420bfc7b1030e 0x39c085418782d2 0x30a40c98187025e 0x1fc2085c17f02d2) (w 0x64c03ec07900fa 0x5fc614810b0196 0x1fc2085c169021a 0x41402c80ed01ca)) (q (w 0x1660b4817f029a 0xca2086c81102fd 0xcbc38f8c43045e 0x39c03c812f013e) (w 0x24640b4810d0326 0x42c07f805902fe 0x3fe5b9819281cf 0x291c1ae8bbf087d))) (q (q (w 0x59c41a8131061a 0x21140c9832f06d2 0x249c206840b101a 0x28412281ef07c6) (w 0xafc48c884b013e 0x33c0e980590216 0x5fc0b480e7020a 0x16403e80fe80b3)) (q (w 0x5a407381050196 0x20440d405982fe 0x1f60bf8c290326 0x1442040cc2902fd) (w 0x5fc0b48193025a 0x20403e80590062 0x63c419883c80b3 0x16403ec76b02fe))))))) (q (q (q (q (q (q (w 0x1f6086807c80b3 0x1e3c03e818d1079 0xc34043407d80b2 0x20641a807d1096) (w 0x17c204fc8ef1035 0x2082050c6991316 0x67c0b040e78902 0x42e032880081ff)) (q (w 0x9142f382bf0a11 0x71418f85c6821b 0x3ac0b4874a825b 0x19fc49c849b081a) (w 0xb9419285570306 0xa944ba81c1038a 0x16f44928a44825f 0x22fc2fe8821009a))) (q (q (w 0x4be4c4812f0aae 0x9640fb8a1905b5 0x155c4c4812f0306 0x2b5a097c9751692) (w 0x5360e08a1904a6 0x21a0bfc91b0941 0x61e3db884f0616 0x46447d830b1741)) (q (w 0x63644787c110b2 0x1cb438383330b69 0xb04162865d0c4e 0x21c1828800831f) (w 0x21543f9818f005e 0x155c10a85eb0ac2 0x843948a37025e 0x1c31d419380de)))) (q (q (q (w 0x155c08541d394b6 0x17340c984b1063e 0x42e4c484d103a6 0x4b427f8305010d) (w 0x20020c9c557117e 0x7be18f8557005e 0x24dc20c89570fbd 0x1e74011888d0e1e)) (q (w 0x22cc3df81ef058e 0x64c0e9810b10ae 0x4bc15280f7132e 0x42e26889891692) (w 0x30bc3df830b0cf5 0x282c2f6818e8327 0x4640d681f91116 0x23ec51082f30592))) (q (q (w 0x8542f585610616 0x1a8413484d1025e 0x1ca451b84e30c62 0x2d2408581930042) (w 0x131c3e041199312 0x16840e9811683df 0x45e2ab85fd117e 0x282c16481ef031d)) (q (w 0x45c182822b010e 0x64c08c87ab0f7a 0x9a40108a370e52 0x17ac2b084d10216) (w 0x26245a4812f042a 0x16841be814c8217 0x45e2ab85fd117e 0x21a08cc98d0145))))) (q (q (q (q (w 0x8d4510882f0592 0xa941348117060a 0x18c40858b49025e 0x45e010872909c6) (w 0x141c11a818509a5 0x214a0a6c557029a 0x1a7c4aa89750742 0xd0a0c9c4ff0686)) (q (w 0x64a0e9c5d711ea 0xc1450d83e3022e 0x42c0a6812d117e 0x42e1528557025e) (w 0x145a08bc2c903a5 0x155c2bf812d87c6 0xf8c0978516829b 0x228a0c9c5570afe))) (q (q (w 0x15f42798193022e 0x23120c9c12f0aae 0xa020e9c5571436 0x133c0de86430282) (w 0x8c220849d0786 0x28642db81d30772 0x155c0e282a50326 0xb9c0858b491312)) (q (w 0xee40268a448283 0x112424e810b118a 0x50411789890bfa 0x24320a0cb490aae) (w 0x217c27f8117005e 0x91423b402f854a 0x112424e8a090327 0x155c017831f0bfa)))) (q (q (q (w 0x5045a4812f1312 0x8bc0a68852805f 0xbc46281d3863e 0x42c09785570282) (w 0x1a7c4aa83a0805f 0x8bc02685468283 0xbc2d085831312 0xafc3f241ef8216)) (q (w 0x49434b80a303ef 0xc7c0e988890f76 0x8bc0f7814d0b06 0x262401785a10b06) (w 0x25d40858b49025e 0x127451a8820805f 0x26244ba85fd0892 0xbc18288c51692))) (q (q (w 0x2624026810b0aae 0x2d2c156402f8216 0x84c3e8404d855e 0x19fa085c8351076) (w 0x5ec00741259692 0x95c165412f92e6 0xf5c05d8722829b 0x29ac1ac417b8802)) (q (w 0x1d1a0e9c42d0852 0x74c0bd813d116e 0xf8c25587d0827b 0x43c3f889650272) (w 0x133c41e8a2b0172 0x10b403e8abb12f2 0x1c8c06a88b7027a 0x4f42668a9483a7)))))) (q (q (q (q (q (w 0x1faa0f7c42d03a6 0x2543e8884502c6 0x1d34494895508e6 0x1f42f986070e9e) (w 0x74c41c872301aa 0x1ec41888979107a 0x58e4c4884b1722 0xec3e887eb0ec5)) (q (w 0x16842ce838d04be 0x1fbc41f883502c6 0x1c8c216807d106e 0x20f45c887b109d2) (w 0x133c4c4884b12f2 0x24c0f78893027a 0x24e39480208077 0x3da09ec68509c5))) (q (q (w 0xa7c0d94163932e 0x9541298bed15c6 0x7be164834283a7 0x241a10ac3a71241) (w 0x13f42eb422f8a6a 0x94e1d88516846b 0x1ec12acc4b12e5 0x249c1ed42e58d76)) (q (w 0x48c36b42e780f6 0x2d64204431f91ce 0x222418f8852864b 0x249c1a98358863f) (w 0x1fd2194c425089a 0x1ff4097832d004e 0x2f406a83c10112 0xcce07683290596)))) (q (q (q (w 0x1fd21a9c0890595 0x1ff4097802700de 0xccc1f0839d0d2a 0x113405e80d501da) (w 0x145c2c243338652 0x19641f183290316 0xccc07c82cb065a 0x211a194c0bd1586)) (q (w 0x113419483338886 0xd762b782ca8653 0xd740da81b90a61 0xca45008399004a) (w 0x56a194c44d017a 0x9434a89731896 0xf8405e80d500d2 0xd7622685c90caa))) (q (q (w 0x11341ae89050595 0x940fa435d88ea 0xd7422680bd0d2a 0x120c1ba43698652) (w 0x1b743ec844d0832 0xda41a9835d0b92 0xd74226833286a7 0xf8c1d0831e8667)) (q (w 0xb2c48283df06f6 0x1d4c20486e300d2 0x354192431f8832 0x354037831e864b) (w 0xc7e226835306ba 0x1aec173839306b1 0xc7c2268333084a 0x4bc076818a85cf))))) (q (q (q (q (w 0x102403481f4825f 0x113405e80d5025e 0xb9c1a9832906ba 0xd4c2268324825f) (w 0xccc212812f124e 0x249c22683de8317 0x4be1998425025e 0x2f4097802505c9)) (q (w 0x5e4204412f8316 0x9404283c1001e 0x3e05e80d500d2 0x62e0fa8c6d07bd) (w 0x3e097844d001e 0x9407c86810121 0x2b0c05e800f0316 0x1fd2007c12f089a))) (q (q (w 0x68c02d8091065a 0x1ff41bd84c302d2 0x113420c8a6507b2 0x1a5456180f900d2) (w 0x2f4097800f004a 0x16c1e9853080b7 0x2f401281b50372 0x20241f0400f801e)) (q (w 0x2412007c44d001e 0x113400782cb1012 0x29c2ce400f988e 0x112c07e80cd0b96) (w 0x10d44104025829e 0x2461ab848900b7 0x2a02053c501018d 0x1c2430640bd8772)))) (q (q (q (w 0x2aec007868c818f 0xf243228574801f 0x172407b86c50e16 0x33628a834b0692) (w 0x1f542e48071079d 0x1dbc1a58349066a 0x1f52066c0cd04ae 0x33416540f9865e)) (q (w 0x1f52066c00f10c6 0x44c32940fd866a 0x1c40b6832d109a 0x6dc4bc8864825f) (w 0x103c26181a30f26 0x20cc3da812f0ede 0x168c46e416d869a 0x21d408b84230b42))) (q (q (w 0x2eec43984f303aa 0x21b454385810afe 0x354255418b819a 0xf8c206842308a6) (w 0x95c0b8830b0316 0x1ed4196884d0226 0x62c0cc88648317 0xd34196884d0226)) (q (w 0x4bc3b7816d10ce 0x7e4367412f8f6a 0xd64432830d076e 0xd34266813b02f6) (w 0x3a20c5c32d109a 0x6de18686190cda 0x164c39586a10c62 0x21a41a7818b04d2))))))))) (q (q (q (q (q (q (q (q (w 0xcb442682a5069a 0x11ea0c5c0cd10da 0xd1c0f78245060a 0x2d2443a41d58592) (w 0x219c0be812f0316 0x3c431412f82da 0xd3c50b412f825e 0x4bc40f416d869a)) (q (w 0xd341a58586825f 0x3e609780f88317 0x152c05381c514a1 0x1f5419a813b06b2) (w 0x33443684cd025e 0x24c0b640cd81f2 0x2132066c0cd0127 0x4bc3ea80cd065e))) (q (q (w 0x21945c887b4819b 0x1b74350818b09da 0xcd43ea85c909c6 0x3f207cc32d109a) (w 0x24c426412f8316 0x3e607c881e82db 0x8451b8a5909c1 0xd3c1a482c910e6)) (q (w 0x3e415f80cd10d6 0x1dbc5b98866819b 0x1f5400e817902fa 0x35439140f982d2) (w 0xb9e1f1845485cb 0x1ed4433805102e2 0x2e444bc813f10ea 0x1c8c51580b91312)))) (q (q (q (w 0x62a028c151085a 0x14409fc86502c6 0x14640f832d109a 0x62a0b1c32d103d) (w 0x5ec09f418b8dba 0x1442678163109a 0x14640f80fd054a 0x14407ec16302d9)) (q (w 0x23c41d9887480a3 0xf2443984f30ac6 0x28dc3618acd09c2 0xd2c1a480210942) (w 0x24c0288863069e 0x2134066886f10d6 0x5ec432405182c6 0x13b424587b48127))) (q (q (w 0x207c16483350faa 0x219c2b38516827f 0xc1423f80f908ee 0x4fc43988c5066a) (w 0x1a8438685750a66 0x58c42684e30942 0x3e6066886f103e 0x1724426818b0fa9)) (q (w 0x24a09fc32d066a 0x13342e486dd025e 0x14407e832d109a 0x2192028c2a5103e) (w 0x2a0c43a80f9027e 0x14443684a10e1a 0x21bc1a7834b01fa 0x20da028c81f019a))))) (q (q (q (q (w 0x14640f80510662 0x2082049c30b1865 0x4840ac40cd801e 0x10342bf40f980e6) (w 0x93c0bc850881fb 0x138411b8592825f 0x58e4388358827f 0x1d020b6c4310369)) (q (w 0x6840c441798732 0x8de2cd818b826e 0x94a18fc9d908a5 0x5b2129c051067a) (w 0x199c1cb845312ba 0x21c41ac83b70a9e 0x105c0cb416d899a 0xc9626680090862))) (q (q (w 0xb2a194c15306b1 0x257419281b50416 0x82e2668329076e 0xca41cb875d0eb5) (w 0x5b60b6820b099a 0x8fc0eb81c10db5 0x147c2cf88fd04f2 0x6d4218827f04ea)) (q (w 0xca41db895d02da 0xdbc2ea416d899a 0x5ea0e0c4fb09c2 0x104c3af41d7899e) (w 0xabc32881568417 0x9e621c837484eb 0x67c31981f3020d 0x188c2a141f38196)))) (q (q (q (w 0x541d68041044e 0xd8c0a585f50162 0x191c4c58157127e 0x1a5c34c864d12c2) (w 0x1aa4043414b80a2 0x78c5fd832a844f 0x50c32a8265042e 0x12bc2d68629044e)) (q (w 0x1f8c455880b0b92 0xd0435487c310b6 0x3cc229414380a2 0x2ec40e859c844f) (w 0x10cc5258a6b0e46 0x9fe35a81428177 0x227a192c68b01ed 0x1024275817d0bee))) (q (q (w 0x8431582b3002e 0xb14160861f0a0a 0x216c3f188ab1016 0x7ec134891300a2) (w 0xbcc42d8a2b117a 0x9a406a832505ea 0x23241868c470176 0x216c525842f0916)) (q (w 0x36c0ba8572864b 0x31406587a1058e 0x1f8c42d80bb064a 0x122c464831d188e) (w 0x311c13f8a4b085e 0x2112062c0bb0152 0x31619680c51586 0xb2a192c0e508a5)))))) (q (q (q (q (q (w 0x131c45e40c5818a 0x10bc0048226865f 0xcce5c887c2844f 0x19543f187a10ba6) (w 0x9fa1a4c8450b92 0x89c1a487370196 0x1bc42d8a4b0152 0x9fe217831d0176)) (q (w 0x38e13f80e31321 0x38c1138c5b1229 0x2ee05d806f10b6 0x1df2071c90311f5) (w 0x216c21081730342 0x1f8c05d889100de 0x3940ff4227988e 0x89e11387a104ff))) (q (q (w 0x211400480f303fd 0x7cc01a40f3844e 0x30a407280358c66 0x22020cfc005033e) (w 0x211403381610c5e 0x1e843be81731586 0x68462387e3033e 0x1514134827482e7)) (q (w 0xb1c03781f390b6 0x19c0b981690f42 0x3cc5618845033e 0x3ce05d8c470fc6) (w 0x2a4165832d0285 0x311c3f180bb17be 0x12ba0a1c27f01e6 0x29ba0b9c84500ce)))) (q (q (q (w 0x5ca0cfc381169e 0x2f7c0a1816b1586 0x311c07980bb0fc6 0x1934371832681e7) (w 0xc943d0414382ae 0x265c1d5836282d7 0xa74255864f1422 0x5dc22e846102ae)) (q (w 0x114c06a80e50f42 0x1f8c44888ab0152 0x10c4079889f188e 0x36c0a140a98176) (w 0x10c4054816b02ee 0x311c3f18815108a 0x188a054c0f3113e 0x14431240f380a2))) (q (q (w 0x55e02883548287 0x263a0b5c0510d59 0x144357417380a2 0x7fe028865e82ef) (w 0x186a113c0510c2d 0x1443a8429d80a2 0xd2e0288a248693 0x20a21a6c0511059)) (q (w 0x144402434f80a2 0xd560288b8a86a7 0x234a1aec0510a09 0x144139436980a2) (w 0x4ae028812a84e7 0x20a1bac0510f29 0x144228408380a2 0x986028826086fb))))) (q (q (q (q (w 0x18721c9c0510789 0x1441ea439d80a2 0xeb602886388757 0x8821d8c0510761) (w 0x144302422180a2 0xf0602886de876f 0x192a1c1c0510705 0x1441b943c580a2)) (q (w 0xf3e02883f686e7 0xf920f0c05103c1 0x2d44158405180a2 0xf56326815887a7) (w 0x1fa1ebc0890d8d 0x544104407f865a 0x5c60b883aa8413 0x19fc05a8681026d))) (q (q (w 0xf6608986288757 0x210c03e883f06f9 0x6bc132826d0fa2 0x242c0ed85ad0cf6) (w 0xd6c00181c903b2 0x76c0c9824283b7 0x43c48284d1045a 0xeac19689890e7a)) (q (w 0xe6c51c8ac3009e 0x64e09a81390112 0x7642af85770485 0x6f414081c3038a) (w 0xee426784a50a5e 0x26240c9817b12f2 0x24001804f026a 0xe6c51c832d07ba)))) (q (q (q (w 0xe6c05f8ac30112 0xb643b540038112 0x2302004c845107a 0x230c42188590df2) (w 0xe00182ca809f 0x205c458837d1185 0x2fe11381728113 0x4d63f4817d1149)) (q (w 0x83a0bfc17f1479 0x64e1ff854b0b12 0x142418b82d30c3d 0x1d4c34b882b08ee) (w 0x70e1c282cc837b 0x187c1aa83350fc5 0x202c455885b060e 0xbcc02182f4838b))) (q (q (w 0x227c61487a083b3 0xd04275817d02ea 0xaa425741758fc6 0x1ca40c741db8b5a) (w 0x142426383091236 0x165423b84a10042 0x202c45588bd006e 0x8b601f86a4841f)) (q (w 0x16b42a982130612 0xb3616082c504d2 0x1a140fe852504c1 0x138c2a982130d2e) (w 0x22d410782d98ea6 0xcb645e880b1156 0x3c44082d90725 0x22f440588ab065a))))))) (q (q (q (q (q (q (w 0xb64184808685b3 0x15140f980df1122 0x81428741f390b6 0x89c30f42d991e2) (w 0x6062668180865b 0x1f4a19ac17d0fc5 0xb74083434182fa 0x2a2c3aa42dd81de)) (q (w 0xeae1f5849e8737 0x2112078c0f11321 0xddc1ce41498292 0xa341bb8502873b) (w 0x1b8c306834705c6 0xa7c571428d8d2e 0xfc1d642e397da 0x28844a481ee86ef))) (q (q (w 0xf9618185d687b7 0x27fc23b86490441 0x88649187630a2e 0x10740bb83870285) (w 0x6643008363002a 0x1b7408a86d5095e 0x96c11841158b92 0x56403a819a8463)) (q (w 0x38614e80e08337 0x3e449888e700ea 0x1d8c22d817284b7 0x172432a80f906aa) (w 0x19541f3819a853b 0x9421fbc5c90dba 0x24f4183830903ba 0x28aa200c1ef006e)))) (q (q (q (w 0x1632099c42f0266 0xa542ce413d827a 0x16842f8429f853e 0xd7e091835e881f) (w 0x34e069844708a5 0xa2209c06106b1 0x130c35d402982d2 0x311c0b48029082f)) (q (w 0x1086261859a8053 0xa662381690052 0x108662381690841 0xc408280cf0825) (w 0x108407688330d76 0xa662381690052 0x5a401484c30cfd 0x312444d4029988e))) (q (q (w 0xd061a088528843 0x1aec214c8330169 0x68409b442f988e 0x10bc01881378b36) (w 0x311c0c54031988e 0x3b441980d28317 0xc400281690316 0x62e2978af681a7)) (q (w 0x14016809106b1 0x3b408280cf124e 0x19fc2cd803102d2 0xa462380d30d76) (w 0x25e45c8867e800b 0x1e437089728053 0x126c0c180eb02ce 0x5a407880051722))))) (q (q (q (q (w 0x1e32016c02912f2 0xb409c81310dc2 0x1401480f112f2 0xb649383dc8053) (w 0x19ea018c30d0af1 0x5bc3e94079986a 0x25d439e40918f66 0x17bc048807d00f2)) (q (w 0x20446238029003a 0x1b4200ecc470852 0x168c2c889cb0e86 0x114c0b6841904d2) (w 0xc40c04091861a 0x166c04880e5089a 0x311c09a807d0682 0x34e1dc84108123))) (q (q (w 0x39422681811106 0xdb4561809102ba 0x311c00e859b000a 0x5b447580d281d7) (w 0x2440ae80eb08a6 0x74561800506da 0xe8c57b4091988e 0xa43a283e30122)) (q (w 0xd6c623801d149a 0x311c00e81248123 0x110c22740918122 0x3ae06a891281a7) (w 0xa4048805b089d 0x115a02dc09101a6 0x166c048805b01ca 0x4d202dcc47003a)))) (q (q (q (w 0x1acc22f83751692 0x57456186f109ea 0x5f43e587dd0cfe 0x129a048c421066a) (w 0x162c09a830d06a2 0x24600787450122 0x34e21285b90b39 0x34c33d82dd00b1)) (q (w 0x4d4186853f04be 0x19fc06781690b16 0x3c07b868b0246 0xdbc4d740598b36) (w 0x90c36981c908ca 0x1acc14581f9044a 0xcf419f85ad0c52 0x15c437d8085048a))) (q (q (w 0x1640ae88e30596 0x8438d8735146e 0x1f6c44f81230ea6 0x108404887ff1132) (w 0x101c4938437001e 0x1aec1a0874501f6 0xf8c62380290b36 0x3fc05a405980b6)) (q (w 0x16c02c84050312 0x5a420b4059988e 0x24604282ca80b7 0x104a05ac07f0595) (w 0x8e412a80a515f2 0x19fc00281690096 0x952025c05b010a 0x132c1ac843100aa)))))) (q (q (q (q (q (w 0x14ac57b84c70276 0x90c122856d0a66 0x72426283310096 0x5d427a89af159a) (w 0x2141ef835b00fe 0x28dc3a9871b000a 0x57402c805b0042 0x12e623801d0842)) (q (w 0x12c6238ac3066d 0x164623805b026e 0x16e62382368097 0x1c9203fc5a30921) (w 0x14ac1cb82551636 0x1fc29985290fda 0x5a427a8ba3057e 0x19fc268805b000a))) (q (q (w 0x108401487530e6a 0x740ae85a30096 0x168c484405b988e 0x16c522817480ff) (w 0x4d403f853300b2 0xd040ae87530e86 0x1f202dc01d188e 0x163c13482cb0662)) (q (w 0x3dc3938af7098e 0x4d402d815d0b46 0x311c00e83410842 0x2084623801d024a) (w 0x1ac2025c0290096 0x4d452e81750b42 0xcc0058b4900be 0x1ec3b387af15ee)))) (q (q (q (w 0x1aec33f859b02d2 0x2c13f82548017 0x166c00288210e06 0x3202dc1690986) (w 0x2be40838bc105be 0x27c202fc0e50196 0x1541ac807b8b8a 0x1dc402f82550016)) (q (w 0x19fc0028b49041a 0x5a4261859b0d76 0x16401482db00b6 0x62a005c04b188e) (w 0xa6c006822b0e1e 0xcc20c80c1029e 0x5a43198453020e 0xa43a280cb01ca))) (q (q (w 0xed40078c47149a 0x20cc1ac8061077a 0x1f2006c00b15f2 0xd435d40338cf6) (w 0x311c0028169001a 0x311c07285e101ca 0x22841418032801b 0xcc2bc815c8067)) (q (w 0xd0418687450246 0x3c4108b49026a 0x7433f800b0052 0x9343524033988e) (w 0x12425c821d0b56 0x9a41d984a7042a 0x2284279828300fa 0xcd413887dd061a))))) (q (q (q (q (w 0x1f6c2bc815d1106 0x1d141a0830d0066 0x1400682550072 0x3c4108b49026a) (w 0x7433f800b0052 0x1bc6238237188e 0x2e1d385f0800b 0x662006c2bf0bcd)) (q (w 0xa7200ec4af170a 0x1d4c3718027057a 0xce03a834e8053 0xd625b83210d65) (w 0x13cc2b485811179 0x1261f182450bae 0x3542fe85551461 0x168427186850562))) (q (q (w 0x942025c5a31186 0x12c0ee837307e6 0x173c2d38253117a 0xc1410f85170092) (w 0x201c22d81a7010e 0x1cd434b82a51152 0x12f2024c5cd0ea6 0xa8a025c0170032)) (q (w 0x23fa021c043008a 0xc243064045861a 0x16624587ba80ab 0x19a202dc04302b1) (w 0x222202fc1d101e6 0xce4336406191ee 0x1902060cab900fb 0x16943f140cb85be)))) (q (q (q (w 0x1c02067c7e70de2 0x1a5c0db40d3844e 0x3c607b868b0ea6 0x1ada082c05d0fd1) (w 0x11bc3c04107861a 0x2112098c85f0fce 0x4d641a88430bca 0x1fa209bcb9f0099)) (q (w 0x50c37a4107820e 0x5c441d41398992 0x20fc3f788350f62 0x145c1e383628287) (w 0x50e0a1883c82cf 0x1a840ac81670231 0x172427189970caa 0x8240a8867f01ee))) (q (q (w 0x5b606a816c82df 0x1ee4350830b03dd 0x5bc2718851112a 0x2b0c0a8867f0286) (w 0x116c03a80be8287 0x91414e80350812 0x13fc42f8509153a 0xc6415e88550fe6)) (q (w 0x25540308123023a 0x2fe2e4865501f2 0x217c41a8a9d0539 0x17244aa82bd10aa) (w 0x19540b3815882df 0x9a420041678b92 0x5d618b83e482e3 0x228c41e86f91149)))))))) (q (q (q (q (q (q (q (w 0x214a0c0c16710a6 0x2d240a1416f82de 0x60419880be8287 0x1a8407b89970662) (w 0x14165814309c6 0x7bc561883a817f 0x225c271830d0d42 0x1d1442888950286)) (q (w 0x1b4205fc151017e 0x25d443088330e7a 0x2fc42f80f71316 0x6064ba80be8287) (w 0x2124467830d1441 0x62641f87688307 0x6bc13682d501c1 0x1cf407a8079010e))) (q (q (w 0x1d403980271066 0x54407b868b0426 0x1a2c16583310306 0x50c091818101ee) (w 0x3d60668005017e 0x20ec164883307a1 0x138c35082cb0662 0x54405f80f5112a)) (q (w 0x3d618683da817f 0xc240ee81fd04c1 0xdc2a9858d01be 0x2ffc013821307b6) (w 0x15ec442887f1072 0x54443d87f7109e 0x221a0a1c4e30d0a 0x213c44288390df2)))) (q (q (q (w 0x13fc23888608303 0xc2417f418b90be 0x89c079828f0c1e 0x2ffc5a48186834f) (w 0x6de00780bf1586 0x1ac036828904e5 0x21c20484af091a 0x2b0c5ff808680db)) (q (w 0x2fc4278887061a 0x2fe002800f036e 0x21c246826304a5 0x216c22d803702de) (w 0x217c41a84ff10a6 0x21543f98911109e 0x7461aa861e836f 0xc24183803f049a))) (q (q (w 0x12a41c98213004e 0x212446382690b5a 0x89609188af1026 0xa6014845f0ec5) (w 0x59a113c3eb0a2d 0x8ae09185c90dba 0x3d415b8b49110d 0x8ac442883907b6)) (q (w 0x2fc56181b70246 0x8e61268260846f 0x37c109803700e6 0x9a41ed82750612) (w 0x1ffc44c88a3113e 0x8dc43c883d131a 0x2b0c05f81b70246 0x22441138888836f))))) (q (q (q (q (w 0x6de05f81b710ee 0x4c1bc846b0705 0x26c3748a610796 0x1c6c038824f07de) (w 0x12fa009c11d0ea6 0x21842d185d70aca 0xdc3a9873512ea 0x217c41a84ff10b6)) (q (w 0x24b424a88c88137 0x48c42283db01ea 0x2fc0db8ac30136 0x22c411c8036846f) (w 0xc24186884b102e 0x90e2bc884a8473 0x1d44ba82390cf6 0x89411b821300e6))) (q (q (w 0x6dc561809b0246 0x12544434237817e 0x20e41ed80f5056e 0x26c0918237110a) (w 0x26e0db80bf1586 0x20ec37c8975112d 0x225427186a11586 0x26e0db809b10a2)) (q (w 0x2fe12783f9077d 0x214a04dc00f0135 0x6de42f84ff0b4a 0x15c204dc0050135) (w 0x145a11bc3eb051a 0x26c06642398452 0x23604683d68137 0x218412ac73d0af1)))) (q (q (q (w 0x71e0e38b6e84bf 0xd1a141c14103a9 0x1ce42eb41418282 0x117c18a83030742) (w 0x50412389d10a26 0x1fcc26e88610b46 0x213c1f684ff10be 0x1db41f6828310a6)) (q (w 0x213c42f883510a6 0x2f720a0cac30ac2 0x14245ff898d0d82 0x152450182451586) (w 0x15a141c09b090e 0x26415e86350436 0x18fc4aa835505e6 0x1a7434f811f0d12))) (q (q (w 0x3a409886bd0d2e 0x9a41f686b9061a 0x21243c087a3119e 0x212a02bc1511026) (w 0x71a04cc595006e 0x55c0b586cb0de6 0x15e04c805682af 0x15e02b80991109)) (q (w 0x19540e3c3550789 0x1f4160868f0c3e 0x19ba10dc24b048e 0x37c100c20101e6) (w 0x46c10d85731296 0x9a41238131023e 0x21243c087a3119e 0x4c60a888af1026)))))) (q (q (q (q (q (w 0x172449486c50799 0x276c026421b89c6 0x114a026c669176a 0x3cc01c895d182a) (w 0x35406e80df009a 0xb24123824b08da 0x205c458878304d2 0x86a125c4dd1096)) (q (w 0xc40a0421b87da 0x15c098809b0496 0x145456181410506 0x3d40aa85728497) (w 0x92c3c286bf0592 0xa0c02b813102a2 0x15e28a8ac30282 0x20e407ac0f1110d))) (q (q (w 0x2b0c28a805710f6 0x274202bc2830282 0x2634098c30d0b46 0xa0c02b88a3114a) (w 0x55a02bcac30282 0x176415e8a9d08b6 0x1a7c4e588f312aa 0x13741a386970d36)) (q (w 0x213c42a809b08d2 0x50642f85a310a6 0x1cd422f831502e9 0x1fcc3a9818b010e) (w 0x217c43085a309fe 0x214c4c488610282 0x26c28a84dd09fe 0x3c20a0cac30ac2)))) (q (q (q (w 0x212446788af0a2a 0x1a644c586d082af 0x944111800a82eb 0x20ac074861903c6) (w 0x212c18685a302ea 0x1f22005c83f0fde 0x1a5c34480931722 0x5d61648269068e)) (q (w 0xc1c12881dd0279 0xb2404b85610612 0x13209ec8b1102e 0x6c0ee821701e6) (w 0x1a2449e8ab905e6 0x4f40f7869712fe 0x145426e811f0236 0x22c440b82c904d2))) (q (q (w 0xbdc0398200809b 0x19f432a868b02b2 0x9440ee858d0d06 0xc2418380dd01be) (w 0x5d402683db04ea 0x158428a88171162 0x4c41648269012e 0x26240ab800b0592)) (q (w 0x2b0c02b80970282 0x2742005c09b0ac2 0x2ffc17d8887061a 0x2b0c0a089890016) (w 0x176c42f400b8136 0x216c427885307d6 0x8da02bc00b009b 0xc1c04340978e36))))) (q (q (q (q (w 0x18c4393807d175e 0x138c07b8249049a 0x212446382690726 0x1ad209ec8af1026) (w 0x24b20a0c1510916 0x21140a083db0916 0x14542f5813d0136 0x2c561822709ba)) (q (w 0x122c3db413d80ae 0x50613486890126 0x1a5c0f7848b056d 0xb2c19888390282) (w 0x15c04d813d110a 0x212407888ce827b 0x4c44644141915e 0x4c628a81410dee))) (q (q (w 0x17443f783b71095 0xc1c09b41578592 0x21c13488171162 0x9340ab80810c32) (w 0x1a5c3a186850492 0x138c04c845f08b6 0x50409886030ea6 0x2c28a84dd1586)) (q (w 0x20e2098c13d00ae 0x221c165833101e2 0x145409e813110f6 0x93409b413180ae) (w 0xe4c09ec309060e 0x20f44c6826903de 0x138c34b86851586 0x226445188790ea6)))) (q (q (q (w 0x15c098889f0ffe 0x58a005c4dd0016 0x15e04d84cd1766 0x1334216813b032d) (w 0x2e005809b00ae 0x934039807504c1 0x15e1c984090492 0x15634b8055012d)) (q (w 0x26c4bc800f0015 0x25e4bc809a8017 0x97a005c0050015 0x60a098c85f1312) (w 0x2f4c0898a210486 0x1cf427180870c62 0x2b0c04d81311312 0x2292098c09b1722))) (q (q (w 0x5f4245813b8062 0x4c41a0815d0cfe 0x24a098c09b02a2 0x217c42487c704d2) (w 0x205c458817082af 0x136441241719096 0x4f40f7417589ae 0x5dc22d8326827b)) (q (w 0xbca0bbc2bd153a 0x76c276417d83f6 0x1d4c34b81130616 0x65c5c887c6832f) (w 0x217c0a8815d0136 0x24f20aecac31092 0x5dc0ee867907a6 0x87c4aa862b04a2))))))) (q (q (q (w 0x248c010821b062a 0x2624430803713fe 0x213c3f988550ac2 0x2b0c0ae84ff106a) (w 0x1d5a11bc1310136 0x90e01d82c905ca 0x8da125c0df02b5 0x574098809b0486)) (q (w 0x122c45242379586 0x65c04387bb061a 0x8dc429883d131a 0x26a11bcac30136) (w 0x13dc42d425f9312 0x90c427885910c2 0x574098809b04be 0x57600582371586))) (q (q (w 0x5ec07984c50385 0x37438583070376 0x21c124824d01be 0x227c1c9805701ee) (w 0x226443c883d131a 0x57444e88530ffe 0x4c4005809b046e 0x26e00780051586)) (q (w 0xce2048033095d 0xdf204bc0970135 0x1fbc04dc287015e 0x65c0498473107e) (w 0x11dc5e981e30226 0x172432a873d010e 0x98c4e30c62 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14020966784797604536352),(1,14698537099),(2,33),(3,139104932995279),(4,106394327572149129712156704),(5,1117021915707818015),(6,16712007737),(7,1892559),(9,2047628078051506941291794001784775734800301508877126688785),(14,50029926801434),(16,420),(17,139104932995150),(18,188591442872195216207427061292494920106301537737867378),(19,409860003831472150),(20,20106601917395091343323788918999220255),(21,15503999111),(22,954876934013198478),(23,139104395567159),(24,68727597850683),(25,123615579906890551083130902),(26,72844274430684240670031904),(27,66524144861216),(29,120408737988662),(33,58830448975883),(34,562982392705581081),(36,4746383463504526401792493467656224),(37,517972787932028935),(38,74962256262181968127934496),(39,792357796619918102712984354848),(40,16617317561419300461217300369379508230),(41,1121525515335147634),(42,68457675951880885720917219554778955808),(43,2292159897098957734867316498489366),(44,1139533865724674076),(45,86442144147048117584379915),(46,563012082338324512),(47,30829084315358019092299782),(48,8265123232001669980187),(50,16174686381),(51,1013393482733314071),(54,282267860447734166629275320337),(55,187),(60,65892287042749350055206967),(61,136903493329049),(62,777461105199692869254003482673),(63,14020088512500852424763),(64,1135009372893020214),(65,2515296122368783587787465577086982),(67,4026990624),(68,343043508290350041451459899711208093335570),(69,113808983597131),(70,8855369496720516964464),(71,132506990543021),(72,13892722831),(73,1414162721943052317),(74,1585329197751590944),(75,136354945515551),(76,9297978734806208741408),(77,1193225991038563485151610531389329626622017559),(78,9335174030109292347470),(79,12214255646),(80,1445724207648178236),(81,96722330548270654896406560),(83,1085496717980836020),(84,1080944732324888602),(85,309514329630138465305336471574),(86,139104932528309),(90,16174932113),(92,1058466322848080019),(93,131956093378672),(94,1135039612953886925),(95,15200662114420499152913),(96,6369444173131509922946491580030998),(97,1139543212648317134),(98,1080984320984899696),(99,96722920717973624549802014),(100,1558304301049831450),(101,9187293788211378331798),(102,15503933554),(103,614090801750051959004069101598),(105,1625818158386462726),(112,16321753051493542756696070),(113,34758794281953104350126102),(115,123708883837042),(116,1441220604195110944),(117,680106769611423799),(120,37783175091530654948974624),(121,1823976541990764550),(122,5111677286176934997575028611407904),(123,416),(124,10551947481160811274251),(126,1085497266796888209),(127,123708950945945),(128,1121530463808798926),(129,63779392602162),(130,76168156315809018391298078),(131,76171477040524195503800350),(132,86446239720617418101612566),(133,65893320177534707198853134),(134,136904768364576),(136,199018785882147),(138,156547669236556464681902587521164130902045),(139,4464634540573118095392),(140,792356586808438597562869219360),(146,139103254593569),(147,11437526317883373985814),(148,106394327382951211756339232),(149,1825612476385536330874805383479311),(150,14026547232),(151,62126165319697),(152,5111781294601472424994513891885087),(153,1058466322848129171),(154,8855491099960185692214),(155,51509653890049997393332488773183012898),(156,34458297014635613919461382),(157,9298167885994316791867),(158,29233489526839273614888698357685578835960189435936),(159,916183833466578105988018880562),(160,623996739915803103572584259616),(161,337598992326523045658965520909663547424799),(162,132506251935774),(164,8855274924974552252467),(165,3579439764158967585178246059538173872339894287),(166,16174686353),(169,14295416946),(171,777501304935043455967577399327),(172,1288047087694594062),(173,1288047087694561294),(175,1121528813870399654),(176,123708950970525),(177,139103389188210),(178,136354542321692),(179,104575662474886722212847642),(181,1824012830304206920),(182,129208119345175),(183,337597330142431757359596737468186002448407),(184,435612942355255766498880383385895665139728),(185,1747451636638908488),(186,1657386792058101839),(187,123323420653510604347793440),(188,1058466322848104562),(189,1017933924792713330),(190,11585037196439035723821),(191,517972787999858726),(192,792357796619792001923417751584),(193,777502516148259315945191202842),(194,1139543212648366268),(195,7600896313666168094752),(196,450642212826580781818586660874),(197,76171477058551791911370810),(198,4746623645332425819207001845456928),(199,33801217365467661710479232388333880489371964375074),(200,9298240005718076661856),(201,1085496716705767610),(203,265742616732360733),(204,6107578394),(205,470998318052152864109543248671212799516698),(207,7383693401798483610300884095459404),(208,15100780689),(211,53171574250564517535711672885842100230),(217,9187564043223227007144),(218,94018043199622),(219,614085966194455548264196816928),(220,124804368777350),(221,14905419600110310195234),(222,117270416733627991049125920),(223,74962293205176722878677106),(224,113652235457531251960594505),(225,13355924648407215857675),(226,39880612835046621321395870992745816074),(227,7890565455356656166736593024065546),(231,1324087979945549830),(232,2028377149487147582856308617043978),(233,1121528813869998255),(234,96723400707168341942788128),(235,8634112174819372351602),(236,1414163272303001611),(237,18136064266755552825303066),(240,1193230081073897613502191620003070664092303370),(243,1612345298024603689),(244,132505111175335),(245,8486484175187554713715),(246,1058466322915647630),(247,1441218405239021600),(248,1116994972370288697),(249,39881586497192807100286866479332458527),(250,8634058125027579117706),(251,139104931954745),(255,1769969634775760968),(256,32038157726939636452900870),(258,139104932405362),(259,1013423729169260689),(260,981886983817388059),(261,623997043992400840645837717619),(262,1135044011403034739),(263,4868357695575536308212293714706464),(264,136905372278937),(265,409860003831472142),(266,68727060914236),(269,436892596711972881),(272,247617326521964138564054917146),(274,41210936098283714778547633101478297631),(275,62128917176352),(276,8855419053355559501905),(277,3579078221300412710943),(278,32040223802813787805122575),(279,4612203994514123972650),(280,1085494517749325969),(281,1121528813870252205),(282,13872496542763081728041),(284,8855419053355559501856),(285,71335294263840300300902575),(293,10551785325735635435527),(296,277328793864097631546246447120),(297,279804675603032994063516573730),(298,9297996768450601492595),(301,47521746744197034613650580761506676754),(304,136122750940485778154724214206602305159174),(311,11289668611578937106450),(312,8855364983771751915550),(313,34456525915544701768908806),(314,16926990841650492131721238),(315,563012083009781840),(316,1558295504822640714),(317,1121530463137849554),(318,626472622171607639805522198643),(319,10268860530),(320,837769598330101906),(328,1711543788650274848),(332,109412398870107956041179215),(335,115461137539186),(336,74961149299900563212877938),(337,58830449360938),(346,2515308503280075520234416035397666),(347,927827290380279867),(348,563013732679901243),(349,675589977186844686),(350,1585320400450592800),(353,126458535780558),(357,174),(358,19109802622441665846501988808920391706),(363,614054529363309102598229131288),(364,1139547611030405234),(368,2312442301262406305528384630046738),(369,136905372786869),(370,14697775127),(371,114907354505248),(374,114852565058373784709718043),(376,71952335094390630085134960507564015639),(379,94909974516707936260407322),(382,106394327400965610265853984),(384,9335174029561348718773),(391,11585073224685896048666),(396,8043618185727237677083),(397,2515266397298923014271456770277404),(398,1466515),(399,14698512534),(401,13208413748962376736809),(402,14094114963),(404,13691437170),(405,10551803340134145040398),(406,247603725516224686323537100806),(407,8855491060922825105507),(409,131956093091868),(413,9335137998015014060238),(416,1008908581716049953),(417,175925887434784),(418,960756330244797695200460029984),(419,175925618933792),(420,7707625170669437038700102599409736),(421,309519165997517732022256468002),(422,14942272545964605792262),(424,136905305669749),(425,299613227610234533879222730786),(426,14351814606019314769930),(430,14351832620417824284678),(431,4612203982416341590047),(432,1468216364308684806),(433,190221619118106),(434,136902889390194),(435,1058466322848276615),(436,7707625169460437423101978996252744),(437,1657386792527716369),(440,891425031574052344718489354278),(443,23575640055607891937320966),(452,12175256455500821782538),(453,12175328513094859710474),(454,75264635327069211141005426),(455,1058470171138973835),(457,247611886318976968973818789919),(461,1058456975187476648),(462,36271648855103250889277464),(463,1058466319492538482),(466,409868250168680467),(469,542281209981927381692559122446),(470,23575307942155871548686342),(471,1630361895557537869),(472,279804675603033005058632851490),(473,8389492795),(475,7707625170971742303089255634116642),(477,1121528813870227632),(480,435578046205519662110949182453532078579718),(482,963203790936997240536834424849),(484,1504246261309063238),(487,2535600812172690388554471153336337),(488,96722109187342873920225336),(490,1860004240370647054),(492,270248416054075421),(493,36574249064727902658232346),(500,1032479775902164654429017956383),(507,19109680920556404512522970366168260634),(510,8634085146068742004762),(512,435612939698086789559169020407340656230416),(516,17594266599438),(517,123709286916241),(518,132505379938449),(519,1711502556964683836),(521,116558769823885),(522,37783138157505163081015310),(527,1522266157712302098),(533,13651113095330338922551),(534,14698569842),(536,14161174642),(546,1135041810433212531),(556,1612398074918617126),(561,9298276029012705771609),(563,12212194965348715659298),(568,563016481593032760),(569,10551803340134145040406),(571,4026925088),(582,30790016974870),(585,18438295717155610491609113),(588,1121528813869990002),(596,32438948806682),(597,3579028655864109285398),(598,9298240006262598221958),(599,17594266632214),(600,8634112156672665083962),(602,136905372598441),(603,53332220182560),(604,68723436568618),(605,32438814507037),(606,517972787932479526),(607,68727597850732),(608,8634112154473641828406),(612,194621209395299),(614,129208120270962),(615,15705358563),(616,15436898419),(617,15705333875),(625,432),(627,63779392733266),(630,1441184320109928477),(631,53330005327897),(639,1116994974383554617),(640,1085496717980852429),(644,3758489632),(646,1121523314902794354),(651,6510215200),(652,94904698711896048877920306),(657,126458133069938),(658,792375319070627035314632597536),(662,277331515939561726011110653986),(671,11585118278274758623263),(672,544999334170386520),(674,8855419042361449373723),(681,517946396431958042),(684,1085484072388919469),(685,28723617905),(686,86446239720617418101612558),(693,1657386792527921232),(701,8043708259925788049435),(706,554663030920027897868583698464),(710,11437499272096421175334),(714,68723436552224),(715,1058472916629209118),(716,1139547610090717298),(722,4464621025927824343072),(724,16643981342),(726,32989308665882),(727,8634112177563386011744),(728,13724918087124272185396),(729,9298280541963685331113),(730,921139219441970303187357696050),(732,136905641074802),(733,136905640812658),(735,3357640720776872411165),(737,916146359274931756155043266610),(740,428),(747,1693419988130267192),(749,66526963695648),(750,70730646661362233630933022),(754,68727060914235),(756,708177871660773688811612012558),(760,1711436585663037500),(761,208915598835772),(762,208915598770236),(763,123708950945937),(764,2535585955985303143781221217329166),(765,936862535235526801),(767,563012083009732650),(768,436899196801646618),(772,450647957179610338971116322833),(773,544997684231733304),(775,1441218403963764753),(776,1139547608681250930),(777,1121528812326477993),(778,4612231007312640475167),(780,1441220604195176480),(783,14315123789751604543522),(784,2312442300355490579888528234397714),(787,15089887040847405711394),(788,32989308600346),(789,3449143),(792,3547451),(801,9335174026810422042738),(806,3383583),(810,3514655),(811,355801964828901393),(812,13960339591),(813,886437612163849164542370693178),(814,14794739135668052885538),(816,53330273763357),(817,136351656902713),(818,3186983),(821,1751932143837470730),(824,1139547611030405324),(825,3186995),(827,75264229273503114548084790),(828,3350835),(829,517946946456313882),(834,3547447),(835,819742001720664094),(836,3383611),(840,563012631691485213),(841,2515266397298923009767857142906908),(848,3547457),(849,3187015),(850,32040223802813787805122570),(851,3219787),(852,1080966175620202557),(853,3285329),(856,68727262290027),(859,9150404802557564420126),(864,53331615801361),(866,3514703),(867,1080944184179867760),(868,199018853261347),(876,8855364996965891448886),(878,3514715),(883,931005871798895180185370263648),(884,10551893412126692392977),(885,15436882126),(886,1116972981198831736),(887,1012672735531866478068896120864),(888,1116992773749678110),(891,1117024661197946937),(892,11806479223651947700256),(894,1720343),(895,792356586586802898517040226336),(897,136901345615986),(898,1058459725644046478),(901,3416427),(905,8670987648569691291822),(906,62126433763345),(908,3357640720225304567830),(910,13651153631026661179442),(912,563003285842886688),(913,14698070130),(916,3449203),(919,1139547611097522389),(921,563012082338488352),(925,15436783822),(926,138550948626493),(927,9187564045425672847533),(928,120410080493682),(932,9335169526511208923344),(937,413),(939,2176968032515577339926),(940,8855274878243026100282),(943,1135044010866016371),(944,4564002723181297032928555589623839),(945,6510280736),(948,32040223802816536584192010),(953,6368939089060312379133258705018920),(959,94906506713487256041439262),(965,9187577556224219463794),(978,130300517490803),(982,13892763783),(994,563012079787958289),(998,16980213917),(999,109412029908202684592807978),(1010,139104932528242),(1016,819735405792378934),(1018,837749804301860922),(1020,960749673774033640112840310822),(1022,981864992377716826),(1030,819754099772031030),(1031,1139543210634739888),(1036,1135006073687965820),(1040,14631420018),(1041,9335137963375833579550),(1042,13577312604388730871887),(1043,8670902071378999722038),(1045,1441220608355901472),(1048,9298276030116244635762),(1049,1843357),(1059,119860996128883),(1070,1121528813870293106),(1080,139103389261938),(1089,1135044011470151795),(1097,14698463346),(1110,1139547610090455154),(1115,14697947250),(1125,120407999996018),(1126,1441184869798633497),(1128,128107802738802),(1130,12322934001327489499206),(1131,1441182120080048145),(1132,196819561537571),(1133,931005871798895159290219675704),(1135,3383655),(1136,126458535723122),(1138,1013424829016227954),(1139,10551947470165694996502),(1140,708176663915671796788658708502),(1142,1058459725644292241),(1148,1558295503815794719),(1149,1441184320109936669),(1151,32989040082969),(1152,8486484160886587252763),(1155,517973337956999210),(1157,70730646787462470421659686),(1159,108203325485551235583762470),(1163,139100435513398),(1166,139100435169308),(1168,1711436585461702716),(1170,132505379938511),(1171,116562259992721),(1172,3547423),(1177,10551974509357457203214),(1181,1013423728900579470),(1182,1396182408629731366),(1184,837768498281513018),(1190,1139543212648366288),(1191,1139543212648317130),(1194,3514721),(1197,10551893412126692425745),(1199,810742502202261534),(1200,3383643),(1208,1134987379708313724),(1210,2072801),(1212,1843419),(1220,2072795),(1222,1117015865104793657),(1233,1139539913509036205),(1237,98967590625448),(1239,13208413754460270542886),(1240,8892375602350840471697),(1241,8633787858466026315806),(1244,1139543212648366256),(1254,15089999657227509891106),(1256,563013729122713632),(1262,113813010628743),(1268,9298275992726473170974),(1270,1117021357562339383),(1277,1085496717980590253),(1279,53330340937759),(1284,16174915760),(1285,1139543212648317098),(1290,12064621012759039246370),(1292,1121528814205984944),(1296,11585073225236054728730),(1297,950328247362216010),(1307,3449191),(1309,8670983144970063831185),(1312,1058466322848104590),(1321,1135039063265132746),(1326,136905574187238),(1330,1058466322915647686),(1333,120410617782426),(1334,9298240006267967209642),(1339,1053921485226065969),(1340,2028466290842674116885172300431366),(1345,13356005721448725102666),(1347,1121528813870252208),(1348,132506252378321),(1349,124806650757288),(1351,30225396254380090508771338),(1352,1139539913509298381),(1354,15436759246),(1358,12987052816778052313120),(1371,1040418382992457758),(1372,11437499272096421175318),(1377,183),(1379,139104932503705),(1381,981870484633411611),(1382,13208413754460270772294),(1386,136904701657257),(1387,75264524642109965081100456),(1393,136905574195431),(1395,1008905284121591904),(1404,14295441555),(1408,581655),(1422,9298280541963685781712),(1426,1666466560019808338),(1435,16711614581),(1436,16711065657),(1442,1058470171944280203),(1444,2072733),(1449,13288783955),(1451,8670956117324985655441),(1453,252569993078367505851036745734),(1454,13289054361),(1461,1085496717511073962),(1465,123705796829329),(1466,1085496717980950733),(1467,1228871),(1469,106390084321065885076029457),(1470,63475173277808086433841299),(1475,1666466566462398514),(1478,792729752825872427),(1479,792729752825061391),(1480,1794205),(1490,15436726355),(1504,132505379643537),(1505,828762947891413043),(1506,1139547610493149365),(1508,13429788193594314154028),(1509,30225285546889652440727562),(1511,1010267275345448851108805279782),(1513,1116992773615460380),(1526,136905372786872),(1535,1117005969499996217),(1539,9335174030110903369933),(1540,12765628834200420605963),(1541,856725236208822013031818412063),(1542,708177872841491411418101317646),(1548,9298140900131283918875),(1553,8855139796093801996316),(1555,9150593969141250998304),(1556,123705595469969),(1562,981871590654828571),(1567,9298240006267967594703),(1571,159),(1575,1139547059864403996),(1576,203417369329699),(1577,2454448890835900699883448677187600),(1578,1085496716705276043)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2401217 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5764288c0b109d 0x20d211bc3fd1111 0xc640b342439586 0x2b0c41d883d1072) (w 0x9f20b3c5c90dba 0xf6212fc4d10662 0x256c629427d8616 0x13b4187827d042e)) (q (w 0x1a5c3d886610226 0x18c42e486550ea6 0x20fc41c883d09c6 0x2b0c24587ef1092) (w 0x59e2b081670486 0x30e04b84d10185 0x6b43dc87bd0051 0x28842a98197056e))) (q (q (w 0x8240ae811902ae 0x1b743a98697054a 0xa627186310b92 0xc8c24682170d25) (w 0x5bc01b81ef0f9e 0x216427f88570962 0x21543f9884f10be 0x1d4c34b82a510a2)) (q (w 0x3dc3858021146e 0xa60148147012e 0x222c44a86c10801 0x1d4c34b822b0ff6) (w 0x57613480210c56 0x10020a1c14310ed 0x1ffc44c88a312b6 0x9a40a1815d00c2)))) (q (q (q (w 0x1d4c34b82a50052 0x8431585c90caa 0x6ec15e816a8053 0xa242c7415d8626) (w 0x574115c31b0b4e 0x1d8c191821f08b6 0x12c401b81ef153a 0x213c42f885310ae)) (q (w 0x1a5c2f588550fe6 0x1ca451b87530dc6 0x374196415d8042 0xc240e581cd0386) (w 0x24f42638757060e 0x1eac3de8bd303de 0xa940ab87bf0f82 0x8431587530d2e))) (q (q (w 0x65c13484e30c62 0x5740cb848b0f6e 0x30c07b870b0052 0x15842f5809702ce) (w 0x214410483628187 0x75434b89611692 0xdec42f825f106a 0x25c268894f0732)) (q (w 0xc2c2df415d8186 0x7e441d891d02cf 0x253c1cc837b1416 0x1f1a121c25f09a2) (w 0x1a5c0ea889502ce 0x2d2410482f90d12 0xe640ae824304d2 0x282c4a781f906f6))))) (q (q (q (q (w 0x576061809709a2 0x1fcc42a81150f65 0x8aa08ac85110a6 0x116c22f8115028e) (w 0x7bc122821f006a 0x20d427f80370646 0x1fcc42a85eb1586 0x12c442b885910a6)) (q (w 0x28dc42f84e30d42 0x25c0ae80210e52 0xe9404141159312 0x84c00a82a30a36) (w 0x1441ce4083804e 0xd6c25b843709c2 0xf741f083e3124a 0x1c2c041837b070e))) (q (q (w 0x18040348015146e 0x9c263802101ee 0x22e446081230426 0x25c4578813112a) (w 0x19940b940518ac2 0x138430784fb039e 0xd6c3ba8437097a 0xf741f08407124a)) (q (w 0x28dc47c837b06fe 0x1b743508069002a 0x138c10980270042 0x2264451889b0b92) (w 0x59e2d78889113a 0xf740b9c3e30bb5 0x1804385808306f6 0x1304085806901ee)))) (q (q (q (w 0x2b0c41d83191086 0x25c0a8816700a2 0x57406185610bd6 0x2e341654083822a) (w 0x84c0b3c55300d2 0x173c09f41cf8246 0x73c44685c3098e 0x24f401a81c90092)) (q (w 0x28dc394824501aa 0x8401b87570c56 0x25c02882c904d2 0x20c0ae80c30bd6) (w 0x183c1d64035822a 0x7ec0fe869704c2 0x154c3a9804b01ba 0x228c44d8213004e))) (q (q (w 0x18444e87ff1132 0x25c04180351112 0x4540ae80c30786 0x1460898c4e806b) (w 0xd2041c48b02ad 0x44c02c40359312 0x116c2d3825280b3 0x6dc01b81ef11b6)) (q (w 0x2b0c061c83509fe 0x216c3a986970e6a 0x21543f9885f10a6 0x212208ac035012e) (w 0x4a441c415d9586 0x1b8c01a82cb0662 0x89444241298ea6 0x5d430f4225912a)))))) (q (q (q (q (q (w 0x5442bd854506ba 0x5645c785528457 0x6ac00d81dd0456 0x1d5c18383090392) (w 0xb240f7893d048a 0x9a41658225006e 0x1a5c01a8129054a 0x172432a87530e36)) (q (w 0x1a92094c0210c56 0xdc2d382170a4a 0xcc441e86e70aa6 0x228c43c80f90596) (w 0x4a444480611132 0x1d4c39a8697006a 0x8431585c90caa 0xc241004129812e))) (q (q (w 0x154c33d80dd007e 0x84c00a8ac31092 0x204c44a88e90246 0x8962e4865502a2) (w 0x172436e804111f1 0x18dc353838a8083 0x1041d68077074a 0x9c30080bf002a)) (q (w 0x20ec18c88450426 0x187a020c7530fde 0x8ae091835d1116 0x774115816702b1) (w 0xc240e481ab0036 0x24f41228757060e 0x9a401b82c903de 0x1a5c1128ac30082)))) (q (q (q (w 0x18ac2e486550ea6 0x8b200dc3c30042 0x154c2d38249049a 0x2b0c41e86e7006e) (w 0x2264451889f0426 0x4a400d888900c2 0xd404b87530e6a 0x56200dc1150a2a)) (q (w 0x187c1aa835d00e6 0x93406f8087060e 0xe4c02b807d0492 0x221416583311092) (w 0x231c42f8813115e 0x138c31885c90caa 0x45619888488083 0x14c402881f90aa6))) (q (q (w 0x217c02087130732 0x132020c51509a2 0xf8c5ab4051806a 0x1c6c05f856b0eda) (w 0xe6429485330ea6 0x215c27a80510e26 0x6c02084d110b6 0x712028c097006a)) (q (w 0xc240e5895b023e 0x7bc3ab858d0802 0x211437b81490596 0x202c45588b51586) (w 0x19543a986971102 0x25c010862b0b92 0x37c1838b5a8253 0x7bc49e8249049a))))) (q (q (q (q (w 0x2104134803700ae 0x1a5c43e88a71006 0x526010862b0ea6 0x1694183845b04a5) (w 0x20e45ff803703de 0x13d446c809510f6 0x4a416583310292 0x1a5c01a801b0082)) (q (w 0x8451b87530dc6 0x1b1a094c09700a2 0xc062808d13ba 0xcc4389408d8732) (w 0x43c520416789a2 0x21043bc8553010a 0x2142458c22844b 0x13d42b583e303da))) (q (q (w 0x23405f8167044a 0x14c429981f904fa 0x4a438983990a52 0x134402887530e36) (w 0x25c01a801b0082 0xcc424581188083 0x1d4c34b801b0596 0xa4422401b8082)) (q (w 0x25400d80350bd6 0x1d4c3718ac30286 0x30c42d40298036 0x1a5c42a87f310be) (w 0x982020c7530e6a 0x7ec0fe83ad11ae 0x84c06f80dd0aa6 0x230447488490246)))) (q (q (q (w 0x5444578813112a 0x172432a87530d2e 0x1bdc0f9884480a3 0xdec1d283ac810b) (w 0xf0c0fa83e10072 0x12c1ad808d80d2 0x20ec260810b159a 0x54442188410fde)) (q (w 0x21405f8021146e 0xf0c561804100a2 0x25c00d87530052 0x7f41d640c3806a) (w 0x124115855302b2 0xc1c0d580df01ba 0xabc124824d0b4a 0xdc16481ef127a))) (q (q (w 0x21405f80c304d2 0xf0c561804100a2 0x19543a986970052 0x6c010862b0b92) (w 0x4ba014c097006a 0xb2c0468331131a 0x243c1ad801f046e 0x226c44f8acd0426)) (q (w 0x227442987ff1146 0xa42d7888900c2 0xd400d8021146e 0x2544424029812e) (w 0x1063a986e3118e 0xc8c0e183090389 0x21142638757010e 0x220445a88bd0dee))))))) (q (q (q (q (q (q (w 0x3dc3858021146e 0x20e2028c0970596 0x2163a986e3012a 0x35402484c7027d) (w 0xb2415780498b4a 0x52427a808504d2 0x2b0c026804100a2 0x843948a370c56)) (q (w 0x10604b80350036 0x9241498a1506c1 0x7bc46d845f003e 0x196c4878323006e) (w 0x12c441a84ff036e 0x217c42c885b10ae 0x1cd434b88550fe6 0x7e0108a370ea6))) (q (q (w 0x13627186310105 0x9a401b82c90279 0x22d445388031082 0x8431587530d2e) (w 0x1d5c06a87ac80a3 0x31437b88450d8e 0x17ec16540838006 0x1304566835b02e6)) (q (w 0x1443a980bf0ed6 0x21604b8021146e 0x9a416480490ead 0x14404184f5010a) (w 0xf0c561801f009a 0x843948a370082 0xa404b80350036 0x2b3458084ae803f)))) (q (q (q (w 0x228c44d889f00b2 0xa400f85af10a6 0xd400d8021146e 0x8d4377401b812e) (w 0x5dc561883509fe 0x218442b884f0b46 0x1b8c42a87f310be 0x25c00d87530e6a)) (q (w 0x187c1ae895a803f 0xc240e681dd04a2 0x9a40f7893d060e 0x22ec42588b1102e) (w 0x1fbc169852c8053 0xc3430c882b0be2 0xa42d186f9057a 0x2b0c0c081410132))) (q (q (w 0x1b8c34b8561003e 0x172432a87530e86 0x145400d80210c56 0xc342f9401f812e) (w 0x214c45188a50b46 0x1d4c3a1801f0053 0xd7c44a401f8036 0x3c408a4035919e)) (q (w 0xc3401a87130083 0x1454457885f119e 0x116c22f8368806b 0x1d4c3a185170e42) (w 0xe643d285288093 0x21842d1804910a2 0x12628a84d110aa 0xc2401f852503a1))))) (q (q (q (q (w 0x212c0f782f7060e 0x30340138ac30132 0x225c60c88b1102e 0x19543a9869702a2) (w 0x18c4010862b0b92 0xc3430a404d89c6 0x187a041c04d00b3 0xc1c06f808586ba)) (q (w 0x30417b860f048e 0x205c425817103de 0x14cc0fc807f1162 0x59c29485310132) (w 0xd402480830732 0x1d0c34b851509a2 0x18c4010862b0ea6 0x1d0c014809709c6))) (q (q (w 0x7c2b0801b0ea6 0x4cc1b387f4803f 0xcc441e40298006 0x117c1db85d6806b) (w 0x150439a874308b6 0x215c27a85a30ea6 0x1fcc42f885b10c2 0x221c61f804c8093)) (q (w 0x23243a986e3012a 0x13602484d1119e 0x16445780f102b9 0x6c04b8049009a) (w 0xd2026c01f0a2a 0x13d418682cb022e 0x226c44f88a50b46 0x7c02688531146)))) (q (q (q (w 0xfea00fc01b012e 0x12fc28b853b079e 0x19cc3558177037a 0x145a01ac6750cf2) (w 0xc5c22d8353075e 0xb240f7818b0bae 0x2dc01a826f054a 0x1c2c41581c10b1e)) (q (w 0x255439a8a370e52 0x8407b85610d42 0x168c2e484e70ea6 0x215c258804909c6) (w 0x1fcc42f885910c2 0x1b3420f403590aa 0x37421d8627039e 0x163c18383090392))) (q (q (w 0xc8c122848d0b26 0x9a416481ef0b1a 0x1ca4561884b0132 0x843508685146e) (w 0x205c46184e3098e 0xd445d88cf1162 0x12604b801b003e 0x1360fd853d0a39)) (q (w 0x47c30f81c704a1 0xcc442481830582 0x1c2c0f1804d0596 0x165404386550c62) (w 0x172426384e301ee 0x22bc40988b91182 0xd4024830d0ac2 0x16404b801b003e)))))) (q (q (q (q (q (w 0x6c00f80350092 0x3545a94049812e 0x9a4164848d0b26 0x2b341ad8ac31096) (w 0x233c46188c9098e 0x843948a371176 0x230449088c680b3 0xc3430a87530e86)) (q (w 0x25c01a804900b2 0x228a00fc01f0036 0x6c00f88530276 0x14745e482a28037) (w 0x1c5c39885b505d2 0x1ca418383090c4e 0x88c28e401f8042 0x7740bf403583f6))) (q (q (w 0x21c284801f03ca 0x20cc0ab4049898e 0x6c27186311586 0x1fe4ba801a80b3) (w 0xf04079806b02b1 0x9441e280d901ae 0x1cf2041c1bb0c3e 0xfc3b4408d9066)) (q (w 0x20cc3e485e904fa 0x21c23b82d105a6 0x5442e48655011a 0x145403f88b110c2) (w 0x222060c01b00b2 0x1f24089809304da 0x21c16882d31066 0x21842718631011a)))) (q (q (q (w 0x16400d80c100fe 0x9f4116832a80b3 0x80203fc5c90caa 0x85c01f801504da) (w 0x11cc1958093035a 0x18c42e4865504fa 0x217c2ca816509c6 0x17ac41982548113)) (q (w 0x16400d85150112 0x14cc05083428113 0x78c16780828127 0x44c18782d68107) (w 0x20cc09887c7054a 0x18c438580350106 0x21c0f186550d2e 0x1d4c26384e301ee))) (q (q (w 0x230418685950b92 0x22bc40988b910be 0x1642f5801b012e 0x1972041c0890ac2) (w 0x1cf433a85f10a7a 0xb24169883304de 0x2863f988550bd6 0x10e41a9853b097d)) (q (w 0x21c23885d7062e 0x20ac2c780b70142 0x1a5c39a87430e52 0x12c43a9802109ce) (w 0x168c3f9885710b2 0x6c04480830062 0x10200dc059012e 0x217c16588af0a2a))))) (q (q (q (q (w 0x10410a88c08083 0x10642f88c7061a 0x26bc38e81c91785 0x2d74229835b0832) (w 0xafc27f81f101de 0x1cd451b87290bae 0x216c3a9802109ea 0x10401885a310ae)) (q (w 0x6e02c80970036 0x1f32018c49510a5 0x7bc1228305101e 0x8245618835006e) (w 0x1063a9869710be 0x7bc46d829304a5 0x2b0c41a84ff006e 0x1042a2876308b6))) (q (q (w 0x217c3f988551832 0x25c3a987350d2e 0xc660c82090062 0x24f2020cac30631) (w 0x37c11580598396 0x1d5c10f830705d6 0x1fec01b82c903de 0x18ac3a986970246)) (q (w 0x225444680410042 0xc604b80310246 0x2182020c1d503ad 0x313c46740839312) (w 0x10401d40898226 0x25c3a986971586 0xe7c0df40418036 0x118c45b84cf064a)))) (q (q (q (w 0x10b424287631062 0x120445240a18966 0x1043e480a1016f 0xc404180890226) (w 0xc2020c0970036 0x11c01240a19312 0x2b0c4b8819d0542 0x10b4391874101ca)) (q (w 0x2fc23188b70f06 0x2dc46484b30ec6 0x1d4c02080a10f92 0xc404181130112) (w 0xd62012c10f0036 0xc140a98031901e 0x20d401b81ef048a 0x1a5c43082cb0662))) (q (q (w 0x10625780d50ea6 0x93412482930569 0xdc043860b11b6 0x216c561883509fe) (w 0x6c3a987350082 0x217c3f98855004a 0x1d22020c09710ae 0x11e2678871124a)) (q (w 0x1cc126824904c1 0xd5417840838726 0x12bc271812f00d6 0x65c5a487c68113) (w 0x1044678ac31092 0x2de4ba889a8143 0x7bc12283050061 0xc63a98697006e)))))))) (q (q (q (q (q (q (q (w 0xca2060c01b1041 0x69a023c0470326 0x11c06040c380d6 0x6c04b84af01aa) (w 0xe406183ac808f 0x211405486c701ba 0x541e1880b1156 0x31638283288153)) (q (w 0x58a06bc0d50ef2 0x35c56684c51522 0x1eb41ad80a9017e 0x28dc3a9869708ae) (w 0x19540ac80690042 0x35e25780d50b92 0x2a606a87ad0151 0xb63bc83b50059))) (q (q (w 0x1dc01c8c090ff9 0x10c437986370992 0x114c0b581ff0832 0x13543b1845b08be) (w 0xd6c1d4802d159a 0xf0c3d6845706b2 0x8451b85c90dba 0x2fc06a801500d2)) (q (w 0x133c43880a90ea6 0x284023801b01ae 0x1a5c25780c10082 0x172432a81590ea6) (w 0xb601280971586 0xaac1d6803f0951 0x135448b80dd0112 0x115c1ad89af159a)))) (q (q (q (w 0x236400a80d50786 0x19540ac80a909ea 0x12bc3a986970b92 0xb405b8021146e) (w 0x25c02380c11586 0x28402080250036 0x249c20980a4805b 0x1e0c0a9819d1042)) (q (w 0x9143e480c30f4e 0x2640cb80dd01b6 0x1a5c06a8ac31096 0x1d4c2578069002a) (w 0x22c440b88970426 0x9400d80a1005a 0xb94257402d8082 0x9601680250036))) (q (q (w 0x2b0c42481db010d 0x217c18688950246 0xf0c410402d804a 0x39418e8b7c8073) (w 0x216c62a81bf0862 0xf3c32c83b10eda 0x145c613845b07c6 0x1a5c41580610e42)) (q (w 0x2154104810f0ea6 0x15ec41988510fe6 0xc6401b86f90072 0x1d4c34b81510412) (w 0x5bc04681ee806f 0x1a5c3f98851106a 0xe601285eb0ea6 0x1be431482d30311))))) (q (q (q (q (w 0xe418680990c32 0x1a5c415851500e6 0xdc0ac84af0ea6 0x172432a801b005a) (w 0xe601285eb1586 0xf8c472851710a5 0x54c1ac839107ba 0xfc070404181aa)) (q (w 0x18a416a87ef015e 0xc3430c86f90b5a 0x5401c81810082 0xdc257815900d2) (w 0x1d4c2e486970caa 0x6c01285eb1586 0xb84157402d805a 0x16430f4037824e))) (q (q (w 0xdc06f835504e6 0xc5c00e8121023a 0x20d427f882b03de 0x1fcc42f885710a2) (w 0x1a5c010862b10aa 0x2b0c01280970ea6 0x48c37f40378036 0x96c41d40398632)) (q (w 0x2bc01f8015075a 0x18a40ac81db035e 0xe430484af0b5a 0xc3430c866301f6) (w 0x13c2e48655006e 0x942f587530d2e 0x17c2016cac3005a 0x4aa01bc4db09b2)))) (q (q (q (w 0x51c24684090166 0x20d43f985eb094a 0x1db201cc84f01aa 0xb2c374865b1362) (w 0xd6c34b864d11be 0x120439e889303de 0x5e4427873b0072 0x29ac26284cf01aa)) (q (w 0x10b40bd872311a2 0x11a401285eb012e 0x20d442f801b005a 0x12bc0878ac309fe) (w 0xe6016801b05ca 0x1c8c07680e50dd9 0x1be42678bd3073e 0x21c01d817b032e))) (q (q (w 0x198c3a98697061a 0x2b0c01c830d010e 0x25c00d8025005a 0x1a5c0a583d48037) (w 0x1fcc39e87b30686 0x1cec252402590c2 0xb6465839f16d6 0xe608780691481)) (q (w 0x11e055808b0e31 0x6a027c97510c1 0xc140c2401b800a 0x1664dc824508ee) (w 0x2a1a03bc5070415 0x141c02c8077021a 0x1704206408d8036 0x6a04cc94d0bbe)))))) (q (q (q (q (q (w 0x23404c80a19106 0xd62046c01b0a0e 0xee460340a58e5e 0x972054c01b014a) (w 0x8cc54381e9047a 0x134c0af80a900ee 0x2b5a03bc01b011a 0x8c40d98257178a)) (q (w 0x2a62838233150e 0x2a6054872f0819 0x23426980770142 0x74c16540778036) (w 0x6c03b8499011b 0x202c45583f680ef 0x28611485451102 0x2841f5857b0039))) (q (q (w 0x2ae03b822902a2 0x15c10980150105 0x227c56180af907a 0x1ffc44c88791112) (w 0x2ae03b80ab10a6 0x227a059c0750105 0x226443c8889015e 0x1aa205bc8530ffe)) (q (w 0x216c422867b1692 0x2ac28b40bf8a8a 0x21e405788888157 0x2ac42987ff1132) (w 0x2ae03b8ac3017e 0x14fa057c24d068d 0x18c4427888704d2 0x8a405084e307d6)))) (q (q (q (w 0xc3433d40a18db2 0x1514464885b108a 0x2dc0508516817f 0x1de03b80ab1586) (w 0x221a050c759109d 0x2ba05bc88100ba 0x1d412540af858a 0x30603b882080eb)) (q (w 0x67c10e866b0e21 0x1c2c15e80f90a36 0x3dc37186550546 0x21643a985c90702) (w 0x2a52061c84f0962 0x145c20483c71446 0x10dc0088a7881af 0x115c15d81eb06da))) (q (q (w 0x35c06a8155152a 0x1b741f3819b023a 0x213c2e485170caa 0x4642a87f310c2) (w 0x10342bf854b06c9 0x46008885081af 0x225a06cc1230039 0x364445883b01e2)) (q (w 0x134428a833b0022 0x1b8c17e884e81b7 0x36411c40e18ea6 0x30406d80e581c2) (w 0x95c06b40db9586 0x213c291821b0eda 0x36e06d882081af 0x214406185eb0021))))) (q (q (q (q (w 0x30e06c80118ac2 0x164c2d084190201 0x223c13484c70b86 0x44061888d1076) (w 0x39400d80210e52 0x208406d8ac30182 0x2b9c01788a48023 0xbc410880cb0c32)) (q (w 0x1dd41aa889f033a 0x1c403987bb0106 0x65c34b80d501be 0x1d4c27180270426) (w 0x2224030883d0b0a 0x214c3ff889910f2 0x6c0a88ac30022 0x2b8c22284528023))) (q (q (w 0x26426980a880c3 0xb9c54340718a0e 0x1db40388861029a 0x1c600d884f0436) (w 0x57c11e83bb0149 0x141c19b805909a6 0x16840498a1880b3 0x2b8c0e9830d057e)) (q (w 0x3aa039c84b17da 0x2fb41718061057e 0x54402c833700e6 0x63a02cc0710036) (w 0x1862638049006a 0x11da038c9890021 0x72c5478bcb042e 0x241c28d817f070a)))) (q (q (q (w 0x250429984f3050a 0x184c07e8bc10b02 0xb2c206885504ae 0x2dd43b688590962) (w 0x213c41a83590436 0x1ce16184d110ae 0x2f0433b828504a1 0x1d7c2ca804d03ce)) (q (w 0x210c040876b0982 0x210441f87ef1096 0x24e0108a370ac2 0x78c04cc2c104a1) (w 0x165430c84c7009a 0x1de43bb87650ef6 0x2963a986970f06 0x2a645480f11185))) (q (q (w 0x131c02481fb031d 0x28dc45d88b1120e 0x30636480210e52 0xdc0f182170131) (w 0xc342ca86190972 0x14cc05486c90182 0x9a4052825701fa 0x17341ac8b750126)) (q (w 0x1d4c3a186970ac2 0x1cc10d82cb09a2 0x2ce42c740938586 0x221c26382690c32) (w 0x24c43f887d1072 0xb0c039835916ea 0x8439487530d2e 0x3dc385807109a2))))))) (q (q (q (q (q (q (w 0x2b0c008801b00b2 0x297420c8b2480b3 0x186030820e80e7 0xd64211844904f5) (w 0x1d4c37182fc8127 0x201c2ff88168133 0x213a052c1ad0362 0x17442240b7816e)) (q (w 0x212060c8351096 0x19ec16282c1042e 0xe4c18686190972 0x1a5c40588ab1192) (w 0x172432a80750ea6 0x30404c822704d2 0x2b0c02c8071016e 0x141c05e850c810b))) (q (q (w 0x5ec2668989085a 0x29ac08784aa8133 0x13a41c685b906b2 0x10b4391889301aa) (w 0x6e2050c0a102f6 0x5d404140b7916e 0x1d419983ab014a 0x17240cb871b0caa)) (q (w 0x13344c4842d0ea6 0x22042f2887e817b 0x26405080bd110e 0xec0bd8989099a) (w 0x6c0428ac30022 0x77c0d5805e8133 0x10b423e850c80bf 0x46c02f82b28143)))) (q (q (q (w 0x178a02fc2691572 0x1a42ae40bd8b72 0x22b421882808183 0xbb411740c38b32) (w 0xa4c27c832c8197 0x164c2c7813f0162 0x843948a3705ea 0x36606a84e30c62)) (q (w 0x32e3a987430195 0x36206dc01d1119 0x8640fe858f09b6 0x19ec1348553098e) (w 0x12bc06f80210e52 0x39601d831881b3 0x802075c3f10a2d 0x3740d6803f0432))) (q (q (w 0x5600a867b0aa6 0x242a01fc1b10271 0x5ec41040ed96ee 0x299207dc4cf01df) (w 0x2dec42d40fd825a 0x406428876d10c2 0x26cc085cba50b25 0x1ca43e987df04d2)) (q (w 0x26cc2c7410d8042 0x3c52e87df0b42 0x4fa08ac0210e52 0x26cc1348ab901aa) (w 0x1ca451b84e30d0a 0x27a421541178042 0x4663e987df1366 0x213c3b683ef04ed))))) (q (q (q (q (w 0x1e4348411d90c2 0x1e63d483110fb2 0xa6426f83ef0791 0x216408e876d0702) (w 0x216c4308851109e 0x48610182ca823b 0xb2a093c23f0595 0x23b416541298482)) (q (w 0x4b64fd82ca8257 0xb2a098c2070595 0x8ec16541399476 0x4f65a282ca8277) (w 0xb2a09fc9a30595 0xd9c1654141871e 0x51e0e282ca8287 0xb2a06bc0d70595))) (q (q (w 0xa4c0dd40298052 0x7bc075816b0492 0x117c1a380af0bae 0x1a5c39a800508b6) (w 0x1f743e587530c16 0xa9437887e309ea 0x6c3ed87e70fbe 0x1a5c09281d481d7)) (q (w 0x6c3f380eb0ea6 0xc34002808681d7 0x144e841258fd2 0x4920a4c7e9061a) (w 0xa943e986f101d6 0x1ea2075cc470036 0x21c1858125892a 0x3ac08382a50de2)))) (q (q (q (w 0x14152801b0fa6 0x540ac40eb988e 0x178c5c38a948297 0x13445488670829b) (w 0xd920abc0eb02ab 0x7dc04341598c22 0x3ac0ab8159060a 0x1f8c04a87d682b3)) (q (w 0x1b8c038815d8fb6 0x311c00281590ea6 0x57e15f814c82b3 0x58e26d84d50b1d) (w 0x40a0b2c5eb009d 0x354229841906a2 0x9a40a682bf1572 0x138c342815902ca))) (q (q (w 0x55c07580210e52 0xa7c321839a82af 0x6641b1841906f6 0x1b741e8804f186a) (w 0x11fc3a985c90d2e 0x1f9410282bf092a 0x3ac2f58157188e 0xd740a5404f82b2)) (q (w 0x87c18380df0c3e 0x24a44ff85090eae 0x84394816309c6 0xb1c097414b84d2) (w 0x17dc07f876d0f22 0x13c10680ea82af 0x93c0d1876c82b3 0x1cf447f84770f22)))))) (q (q (q (q (q (w 0x5425741658ec2 0x3c43f48c0d1832 0x84494872902c6 0x58200ac26909c6) (w 0x43c1104161832a 0xa40bc873d0f66 0x13c0ac88550fe6 0xd2c1bd827882cf)) (q (w 0xfc414883dd0692 0x145c39083e307ea 0x59c08088510122 0x21543f981590b9a) (w 0x21842ad89550dba 0x1a5c0578743009e 0x38442d80eb0ea6 0x25c2070c8530fa6))) (q (q (w 0x1f2400181330286 0x1022099c7e9032e 0x3f201cc1db0072 0xe43ef87db08b2) (w 0xb043b982a70552 0x165430c803703c6 0x30fc2628133061a 0x1d4c3a186970a2a)) (q (w 0x8451b84e30c62 0x35406287828073 0x306403484af0112 0x205c45888c9181a) (w 0x24a40ac804f0fd2 0x6427240c589c6 0xecc1d685650033 0xf42a289010e2a)))) (q (q (q (w 0x8451b840903b6 0x1a5c30c830d0b2a 0x1743ed403d8ea6 0xaa4133803d0fc6) (w 0xb043b981af054e 0x165430c803703c6 0xf0c01c80c5061a 0x1a5c070804f0a2a)) (q (w 0x138c31887530e86 0x232404a88868073 0xf63a986e3114a 0xeb42b2801910f9) (w 0x28dc3e283b300ae 0x1d0c01b85950042 0x18640ed811f0812 0x6618687530d2e))) (q (q (w 0x1d4019803f179d 0x47c00c88b51102 0x8451b892903b6 0x99c15482a7035e) (w 0x138c31882c10ee6 0x1a5c30c859503c6 0xc343a98743006e 0x145401e815d0033)) (q (w 0x173401c87530dc6 0x3840ac80eb009e 0x1cf407f87908067 0x93c0978477058e) (w 0x216c02781390eda 0x10201bc15911c2 0xe603380ff0182 0x56401c81570211))))) (q (q (q (q (w 0x208442d84e31252 0xcc0ac87d3006e 0xe64bc8032806f 0x48c56580ff0f2d) (w 0xc34022861903b6 0xcc3a98697018a 0x221c03a8082807b 0x205c45888c9181a)) (q (w 0x173428a803d0032 0x138c4948159009e 0x6601c803701d6 0x1140638c290f0d) (w 0x643f48079061a 0x1d4c34b80370072 0x146238033009e 0xa439e85f48033))) (q (q (w 0xe6443085290a66 0xa63a987431312 0x18c2f1829b029d 0x17140688af90352) (w 0xd644a087f5016a 0x1964280812d0282 0x214400e810f0412 0xa428b83e3096a)) (q (w 0x3ac42984d10fa6 0x8c09940298032 0x145400a80f10786 0x9a40b18019000e) (w 0xa407580210e52 0x1a5c0004007988e 0xd92000c7530e86 0x3ac00c80070326)))) (q (q (q (w 0xe4409d857e800f 0x23a014c54b07fe 0x2e422940338a9a 0x50c2118531036a) (w 0xd62001c0030732 0x1a40234037817a 0x140034039882a 0x8240128850800f)) (q (w 0x9a437e8274804b 0x110c2f182bf004a 0x20cc1ac82090892 0x8c2b08515028a) (w 0xf0c01484c302d2 0x6400389790806 0xa41b28c4701d6 0x1f4a003c01901d6))) (q (q (w 0xd62012c85300b2 0x13445ba80070586 0x54012403d8032 0x134401e833b0a2a) (w 0xf600280070032 0x84394816301e9 0x311c01e404184d2 0x214c06b87d2807b)) (q (w 0x2e443db404f988e 0x16600387d7032e 0x5ec016827f016d 0xa94003802d9312) (w 0x1e9a031c03d0032 0x233203cc59509de 0x1fa43d382c70926 0x1fe2041c7530d2e))))))))) (q (q (q (q (q (q (q (q (w 0x46c1ae803f054e 0x76c03a8773023e 0x1e6c3c382c50582 0xc3430c879d0f12) (w 0x18c03c8083008a 0x1a5c2b085cd0a2a 0x138c31889290ea6 0x13c02c8021146e)) (q (w 0x646238989000e 0x1e6201fc03d01d6 0xfc4528045005a 0xa940038989009e) (w 0x660758019007a 0x2082016c0010fd1 0x1401e80070032 0x6400386ea8033))) (q (q (w 0x6662387d2800f 0x1a01ec0cf0fb5 0x9c42ed403f801e 0x1c00587e70fb6) (w 0x1fa2027c03f188e 0x1adc078830b024a 0x145415287d30fba 0x13c62380070016)) (q (w 0x7740d58136809f 0x14242c68309060e 0x58c2718685010e 0x16613480210e52) (w 0x13a031c9e90291 0x2d24031404f800a 0x18e15287e70d0e 0xbcc0fc8b6b063d)))) (q (q (q (w 0x1a5c06a8c350d12 0xc2c47d80e307b6 0x1f9c34380630f52 0x1f4c0028269054a) (w 0x311c02780070016 0x2c6238596809f 0x1c2005c04f000e 0x1f4a027c007001e)) (q (w 0x1c26e804f00b2 0x13c056895e80c7 0x2b5409f8063057e 0x1da027c00b000e) (w 0x9ea031c007001e 0x1d61ac85c10886 0x162031c98900c5 0x13745638787058e))) (q (q (w 0x1e6006805880ef 0x14ba047c4dd0a16 0x15440908075076a 0x1f4c03b808f1516) (w 0x2c003804f00c6 0x13e4ba8005188e 0x2e4405188d5030d 0x178c25682bf0176)) (q (w 0x4f40278c3f0056 0x1d4c34b800706b6 0x1400585c90d8a 0x26ac27883590b8a) (w 0x14a456a812706f6 0x13c0058a6d0abe 0x13c0058883000e 0xe54529402b800e))))) (q (q (q (q (w 0xae027802b16ea 0x164c087841908f1 0x8439482690aa6 0x214c04287d280c7) (w 0x7e4293806280eb 0x24c0154063898a 0x1d203bc0070016 0x1ccc427408f8682)) (q (w 0x18c42d885310c2 0x14bc01f8005009e 0xae03b83950056 0xaa031cc4700e9) (w 0x2c4418077077a 0x52015c04f000e 0x15446440778a2a 0x3c403e8817114a))) (q (q (w 0x164318872902c6 0x1d4c27180210082 0xfc047404184d2 0xf8c0468a8680fb) (w 0x311c03e408d8a2e 0xac027807680fb 0xae0028c4700fa 0x173403185150081)) (q (w 0x2c027803f09ba 0x9641054041800e 0x10428382330e7e 0x13c003800b007e) (w 0x25e4015c0050056 0x4e00986568083 0x1cf408483550689 0x3e4009876d16e6)))) (q (q (q (w 0x18f43a189290d8a 0x138c2e481650d2e 0x214442787d30ea6 0x1fcc42a885b10c2) (w 0xac027800709ba 0x13c28a8015007e 0x1c4418c470082 0x4e002800b009e)) (q (w 0x21e200ac09910a5 0x1ffc44c889f0166 0x540b680990812 0x4c28a8ab7007e) (w 0x332015cc47000e 0x1c005802b0142 0xd62015c0050026 0x14c3c580a70b72))) (q (q (w 0x2c00984cd0056 0x45a003c2a5000e 0x1f4c37887e309ea 0xa9400d87e70fbe) (w 0x1c086400b800e 0x2c4c4820c8027 0x6441d988a48057 0x1f6c08287e2807f)) (q (w 0x13e12985088083 0xa9c131841b010e 0x168425e858f09ce 0xd5c4238a5d06b6) (w 0x1fcc01087290ce2 0x2164258885710aa 0x14e428885b000e 0x145c54180910115)))))) (q (q (q (q (q (w 0x214c02988610202 0x1b8c258885910b6 0x1c07b870b0ea6 0xb32029c02b0016) (w 0x201c0a5888f0246 0x84394826902c6 0x1de1a8858e80c7 0x843948269098e)) (q (w 0x37406f837680fb 0x239c49985530112 0x24a403e888d1202 0x1ca4134816309c6) (w 0x1a5c05780630042 0x154a044c0070ea6 0x314408887fb08d6 0x2bc0318089035a))) (q (q (w 0x8439487530d2e 0x18e00380f70e16 0x151402483390cf5 0x202c45a88bd041e) (w 0x9a40b180f70e16 0x22600380210e52 0x18c44d807d1139 0x17ac00380890786)) (q (w 0xac00581150b9a 0x2e003805304d2 0x29406c80cb1831 0x240406d4063800e) (w 0xa9405480bf00c6 0x2c029802b000e 0x2e029800b0082 0xac00580110025)))) (q (q (q (w 0x22e2005cc47000a 0xc1c196401380a2 0x6ac0e680b10492 0x163455c8509010e) (w 0x9a40b184e30d0a 0x1a5c05780210e52 0x18445a402b8ea6 0x3dc3858a371016)) (q (w 0x84394826902c6 0x35415580ec8083 0x19a028c007095e 0x15c3e08a771852) (w 0x1f8443f81970726 0x15e19788b480a7 0x65c3ce80ff0f7d 0x18602c87df058e))) (q (q (w 0x2a031c01b13d1 0x57c009406792f2 0x9a415284c700b2 0x1f608580210e52) (w 0x9a401087290152 0x1440ab82088113 0x84394801b00ee 0x6442d80070962)) (q (w 0x322028c00b00ce 0x10740f080438086 0x1b742c9858f0876 0x14e401087290b92) (w 0x1c2c1c0851b0a6e 0x10c5e5408b81ee 0x146c29c808b04c6 0x14442787cf0702))))) (q (q (q (q (w 0x3dc38585c90dba 0x2164258885710aa 0x216c057806710a2 0x10e00387530d2e) (w 0x1f840cb84950f81 0x2c0218c47000e 0x1f6424a877e80a3 0x14426380770036)) (q (w 0x138c3188c4700c2 0x19c00580210e52 0x18a028c04304d2 0x184263858f00ee) (w 0x9a405480210e52 0x10c00380510016 0x14c45e4051988e 0x9a40b1807d100e))) (q (q (w 0x10c02880210e52 0x632029c0070016 0x18600389ed092a 0x53424a82bf0319) (w 0x1ca41348061000e 0x70c1b040618042 0x182c01581cd06de 0x16d4164890f159a)) (q (w 0x187c32e86a30e5a 0x58c07b870b146e 0x164c3a98697015e 0x9a40108729098e) (w 0x1fda015c309060e 0x18e0d687fb0f9e 0x1d4c34b81ef0b51 0xa9400980630056)))) (q (q (q (w 0x42a009c0f70e16 0x9a40108729098e 0xac0af80588057 0x8439480610026) (w 0x10c02885eb04d2 0x14c0a8800b00ce 0x70c0a38ab88017 0xd419182c903de)) (q (w 0x83c440804100ae 0x17ac00588b5117a 0x138c34287530d2e 0x3dc3858021146e) (w 0x2e0288043000e 0x1c00580510111 0x6c08c400b8086 0x2e002800a8027))) (q (q (w 0x5e08f801700bd 0xae005800f00e9 0x1bc201ac975188e 0x1641528097188e) (w 0x2624055404189ba 0x15419c85188087 0x163c3f1871b104a 0x1f843ed85e30b42)) (q (w 0x13cc02187cb0fae 0x18c43a9800f001a 0x9a4010872909c6 0x137402c82c9057e) (w 0x2c01a8041000e 0xd60028975188e 0x102c247873d0429 0x5941b584c30eda))))))) (q (q (q (q (q (q (w 0x1d4c38d800f109e 0x1c42c88610a6a 0x178c39e840e8087 0xafc163879101fe) (w 0x10c015405190c2 0xd4005885b0fa6 0x102400b84ae8057 0x138c34282690566)) (q (w 0x1fa415c87e2802f 0x106422980d5002e 0x9a42f185a10206 0x2a40208059057e) (w 0xd400584dd0056 0x2e0028c47000e 0xc0200bc01b0031 0xa9445680c3052e))) (q (q (w 0x52015c00b000e 0x5c01584cf001e 0x564ba8019000e 0x1ac43b1843d0b61) (w 0x85418a89cd0e62 0x1fcc42980170b9a 0x144097403590aa 0x6840bd876d023a)) (q (w 0x17243628535054a 0x1d0c430885910b6 0x2c07b870b0ea6 0xd442b8007099e) (w 0x1cf43a98697015e 0x2c42d8017042a 0x54430800710b2 0xd43e980430fa6)))) (q (q (q (w 0x1a5c05788590016 0x218442d80070ea6 0xdac3b64017802a 0x5840ca884f16e6) (w 0xd410a873d002e 0x1d4c34b871b015e 0x5443085350016 0x14003885910b6)) (q (w 0x5e62387e2802b 0xc1c02740358036 0x1f9c3e587dd08b6 0x1f6c01e86b70de2) (w 0x311c152801b002a 0x33201ac005006a 0xac267800b1312 0x262015c035000e))) (q (q (w 0x311c3f44035801e 0x306400e8896807b 0x133c00582a502f6 0x42020c0070056) (w 0x5ec2a2404382f6 0xc3430c81db00ba 0x5400582a50082 0x1c3a98697099e)) (q (w 0x13e015803d0083 0x54027805d002d 0xf401a80418082 0x3c02040358056) (w 0xf404c8016807b 0x5401a804100ba 0x1c0158015007e 0xae4ba8017800a))))) (q (q (q (q (w 0x1f0a01ac0ff01cd 0xd43e487c10bca 0x5c00a800b032e 0x1f82005c0070056) (w 0x5e3f487e30bca 0x1143cf85e50f41 0xac00b800b0106 0x146238007002a)) (q (w 0x1ea424b80308017 0x1f9c15286b70616 0x311c005801b0fa6 0xa940eb4015800a) (w 0xae1e1809c802f 0x22b406182950159 0x1240a5889c8063 0x163402c81ab0396))) (q (q (w 0x3dc38584e30d0a 0x84394826902c6 0xf60be818e806b 0xbc411802b00e1) (w 0x5600580150b9a 0x18c4263801f0079 0x3dc3858a3709c6 0x84394826902c6)) (q (w 0x311c00a401f858a 0x14241228498802b 0x144ba80148057 0x6c6238118802b) (w 0x1c00a80210e52 0x24a4035805a805f 0x9ac246403d89c6 0xdc40e680f306aa)))) (q (q (q (w 0x27340dd861f0e0e 0x1a5c1a18315062e 0xfe0108a370ea6 0x1ca4020cb370b1d) (w 0x12c06940458042 0xaa4153815b06e2 0xfc15f804504d6 0x2d43b688d7007a)) (q (w 0x1a5c2b087d3004a 0x28dc27189290ea6 0x2c01785cd0042 0x12c442c88550fe6) (w 0x544308857000e 0xd43f44025988e 0xd63a986970c32 0x7e40b801f1175))) (q (q (w 0x158405480350002 0x205c02440018b9a 0x1d4c34b861900b2 0x9a40b180f70e16) (w 0x201ac0210e52 0x540058025188e 0x17c2000c02f000e 0x140004025966e)) (q (w 0x2144104801c8003 0x43e9883312f2 0x540094001988e 0x2cdc2ee4013800e) (w 0x85c30f8251038e 0x12e42ca81d9035a 0xb04162801f061a 0x4c2e68035057e)))))) (q (q (q (q (q (w 0x138c31889290ac2 0x9a40b180a90016 0x5401087290002 0x60028c47000e) (w 0x6ec428834d0039 0xab406f81dd02f6 0x1a1426782a5091a 0x442a87f309c6)) (q (w 0xd0c18b83150a12 0x218400387530d2e 0x3743104013802a 0x1d4c34b88d700da) (w 0x1db405a80fa803b 0xc5418b8013003a 0x1a5c00082a50686 0x21543f980070ea6))) (q (q (w 0x4e005801510c2 0x178a00ec0650ab1 0x744a0801f8b76 0xafc05e8925096a) (w 0x6c00580010026 0x1c26782a501de 0x41a009c0190002 0x6600a82a50036)) (q (w 0x2494381801d1031 0x16cc0bd81531042 0x14243ab824501aa 0x400384cf054a) (w 0xbe00a800b0026 0x12d400e801f1031 0x2f400a803707fe 0xafc07780010016)))) (q (q (q (w 0x541528083005e 0x640008007099e 0x14cc012401d8026 0x1d0c01b83ff0afe) (w 0xa9402182bf0ea6 0x914000800b099e 0x1a5c30c830d0b2a 0x7400980070ea6)) (q (w 0x6401680130032 0x1f2200ec013002a 0x400b401f9066 0x20cc3dc4017800e) (w 0x18640ed8123002e 0x1a5c0cb801f061a 0x5e00980150ea6 0x91415f8a09006d))) (q (q (w 0x5c3f485950c32 0x1a5c000801d0032 0x2c00980150ea6 0x1f4a000c005188e) (w 0x14623801b0032 0x21745448b1c8027 0x2c0468852802f 0x137403c80010026)) (q (w 0x4c000800b0a0e 0xac0054019800a 0x141c00680130002 0x6400580010026) (w 0x220c009400d800a 0x5c00580150002 0x40098007002a 0x1f42000c00d0016))))) (q (q (q (q (w 0x6c003c0011586 0x174425400b988e 0x441a8845107a 0x2b0c0058155001b) (w 0x35403984528027 0x20d44c4883b004e 0x2c01087290982 0x3400087d10026)) (q (w 0xb64006cac3188e 0x4ac194400b8016 0xfa406a86e50012 0x3401d883b0072) (w 0x212c18687d1107a 0x4d400088350016 0x2b0c000800b1096 0x26002800f188e))) (q (q (w 0x85c126828700fd 0x9f423b85ad010e 0x1454005c1130616 0x1ec4422883f106a) (w 0x27c00080091066 0x360028ac30002 0xd6c28d856509c1 0x4c4048893b06f6)) (q (w 0x28dc385824f0ed6 0x131c01080f70976 0x4e41987b11082 0x6c01881351095) (w 0x21144218013099e 0x4004800d106a 0x145618001013e 0x109c3f84009801e)))) (q (q (q (w 0x11c06a87ad08a6 0x20d442580031076 0x8c1ac84d10282 0x6c01480010786) (w 0x209c29840038012 0xc03481290bf2 0x8c425830d09a2 0x243e8801b0786)) (q (w 0xd94000883d106a 0x243e8801b0052 0x1ec25140038002 0x8c0968979101a) (w 0x130c0d284b50786 0x6c05a80290806 0xc41980090fa2 0xcc406400d8002))) (q (q (w 0x69400684d10e06 0x100c41984b50986 0x1f4400d80b50006 0x3c62380010012) (w 0xe2413284668007 0x241c29082f30a76 0xbbc020400d809a 0xafc0f18123001a)) (q (w 0x1c2c074830d0c12 0x212c04086310e52 0x8407b803d0d2e 0x13043a9802309c6) (w 0x210c41f87ef106a 0x3600d80011082 0xc442580e50c11 0x6c05a876b001a)))))))) (q (q (q (w 0x210c41a80090786 0x27c0018001099e 0x14561800f0002 0x1f4401d80108007) (w 0x1f44042883c8013 0x3656180030002 0x2b0c00180010011 0x26a004cc47001a)) (q (w 0x12bc2d68087049a 0x2c089830b0976 0x211441987d10f62 0x441a87ef107e) (w 0x146238ac30012 0x20f4042803a8013 0xc0008ac30022 0xa1c4ad82508017))) (q (q (w 0x16b4494821703c6 0x138c13e808708ee 0x20e43d881130616 0x441a87ef107e) (w 0x20cc00485610006 0x140038ac30016 0x6f188e 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h23 h32 h55 h59 h61 h95 h96 h97 h100 h107 h108 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2401217 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4000,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1046 u23 23),Z2041,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z334,Z4110,Z334,Z334⟩,Z1282,(R u110 Z2359 110),Z3577⟩,⟨Z597,(R u95 Z1487 95),Z2670,Z3793⟩,⟨Z790,Z1866,(R (R Z2910 u119 119) u128 128),Z3916⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4022 u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1088 18),(R Z2088 u43 43),Z3324⟩,⟨⟨Z401,Z4138,Z401,Z401⟩,(R u82 Z1332 82),(R u110 Z2379 110),Z3619⟩,⟨Z633,Z1536,(R (R Z2726 u55 55) u61 61),Z3830⟩,⟨Z818,(R Z1899 u97 97),Z2965,Z3936⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4044,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u95 Z1169 95),(R u34 Z2137 34),Z3424⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1395 32),(R u110 Z2476 110),Z3682⟩,⟨Z666,(R u32 (R Z1628 u31 31) 32),Z2768,Z3868⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),Z3003,Z3956⟩⟩,⟨⟨⟨Z288,Z4064,Z288,Z288⟩,Z1236,Z2241,Z3495⟩,⟨(R Z536 u43 43),Z1440,(R (R Z2615 u55 55) u59 59),Z3756⟩,⟨(R u95 Z758 95),(R Z1768 u43 43),Z2859,Z3896⟩,⟨(R u18 Z974 18),(R (R Z2010 u111 111) u119 119),(R (R Z3119 u123 123) u128 128),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4008,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1064,Z2051,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z342,Z4124,Z342,Z342⟩,(R u18 Z1293 18),(R u110 Z2364 110),Z3589⟩,⟨(R Z615 u108 108),(R u32 Z1502 32),Z2680,Z3801⟩,⟨(R u32 Z794 32),Z1874,Z2922,Z3920⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4028 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1103 82),Z2096,Z3331⟩,⟨⟨Z406,Z4143,Z406,Z406⟩,Z1344,(R u63 Z2390 63),Z3635⟩,⟨Z639,(R Z1548 u96 96),(R (R Z2747 u119 119) u125 125),Z3837⟩,⟨(R Z828 u96 96),Z1905,Z2971,Z3940⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4048,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1197 32),(R u110 (R u98 Z2160 98) 110),Z3456⟩,⟨⟨Z472,Z4164,Z472,Z472⟩,(R u32 Z1401 32),Z2511,Z3697⟩,⟨(R Z694 u46 46),(R u34 (R u1 Z1663 1) 34),Z2781,Z3876⟩,⟨Z917,(R Z1979 u55 55),(R Z3016 u114 114),Z3960⟩⟩,⟨⟨⟨Z300,Z4087,Z300,Z300⟩,Z1248,Z2276,Z3505⟩,⟨Z544,Z1452,Z2623,Z3761⟩,⟨Z777,Z1791,Z2878,(R Z3900 u23 23)⟩,⟨(R u82 Z997 82),Z2017,(R (R Z3123 u108 108) u128 128),Z3980⟩⟩⟩,⟨⟨⟨⟨Z88,Z4012,Z88,Z88⟩,Z1072,(R Z2058 u100 100),(R u63 Z3272 63)⟩,⟨⟨Z347,Z4129,Z347,Z347⟩,(R u18 Z1303 18),(R u110 Z2369 110),Z3596⟩,⟨Z619,Z1510,(R (R Z2697 u100 100) u114 114),Z3810⟩,⟨Z804,Z1881,(R (R Z2935 u59 59) u61 61),Z3924⟩⟩,⟨⟨⟨Z172,(R Z4032 u23 23),Z172,Z172⟩,(R u82 Z1114 82),(R u107 Z2106 107),Z3339⟩,⟨⟨(R u1 Z421 1),Z4151,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1366 u31 31) u59 59),(R u63 Z2402 63),Z3642⟩,⟨Z648,(R u127 (R u95 Z1597 95) 127),(R (R Z2752 u119 119) u125 125),Z3849⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1918 34),Z2989,Z3944⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4055,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1205 u23 23),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3463⟩,⟨Z504,(R u32 Z1407 32),(R (R Z2538 u97 97) u114 114),Z3726⟩,⟨Z724,(R u34 Z1719 34),Z2788,Z3880⟩,⟨(R Z940 u23 23),Z1985,Z3087,Z3964⟩⟩,⟨⟨⟨Z309,Z4097,Z309,Z309⟩,Z1259,(R (R Z2300 u46 46) u61 61),Z3546⟩,⟨(R u107 Z551 107),(R Z1468 u31 31),(R (R Z2646 u119 119) u123 123),Z3765⟩,⟨Z781,(R u34 Z1802 34),(R Z2884 u55 55),Z3906⟩,⟨(R u82 Z1009 82),Z2025,(R Z3199 u61 61),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4016,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1081 18),Z2064,Z3318⟩,⟨⟨Z377,Z4133,Z377,Z377⟩,(R u82 Z1323 82),(R u110 Z2375 110),Z3615⟩,⟨Z628,(R u32 Z1516 32),Z2707,Z3823⟩,⟨Z810,Z1892,(R (R Z2959 u123 123) u125 125),Z3931⟩⟩,⟨⟨⟨Z194,Z4038,Z194,Z194⟩,(R u95 Z1157 95),(R u34 Z2119 34),Z3385⟩,⟨⟨(R u65 Z443 65),Z4156,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u95 Z1373 95),(R Z2458 u46 46),Z3663⟩,⟨Z659,(R u32 Z1617 32),Z2757,Z3860⟩,⟨(R u82 (R u65 Z866 65) 82),(R u110 (R u98 Z1942 98) 110),Z2994,Z3951⟩⟩,⟨⟨⟨Z275,Z4060,Z275,Z275⟩,Z1224,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3488⟩,⟨Z517,Z1424,(R u34 (R u18 Z2560 18) 34),Z3737⟩,⟨(R Z748 u31 31),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),Z2795,Z3884⟩,⟨Z967,(R (R Z2005 u111 111) u119 119),(R Z3094 u59 59),Z3971⟩⟩,⟨⟨⟨Z328,Z4105,Z328,Z328⟩,Z1271,(R (R Z2328 u111 111) u125 125),Z3561⟩,⟨Z559,(R (R Z1473 u31 31) u61 61),Z2654,Z3786⟩,⟨(R u32 Z785 32),(R u34 Z1815 34),Z2904,Z3912⟩,⟨Z1023,Z2031,(R u110 Z3222 110),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4005,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1053,Z2045,(R u63 Z3265 63)⟩,⟨⟨Z335,Z4111,Z335,Z335⟩,Z1286,(R u110 Z2361 110),Z3578⟩,⟨Z599,(R Z1498 u125 125),Z2671,Z3794⟩,⟨(R u32 Z791 32),Z1867,(R Z2911 u128 128),Z3917⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4024 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1089 18),(R u107 Z2091 107),Z3325⟩,⟨⟨Z402,Z4139,Z402,Z402⟩,(R u82 Z1334 82),(R u110 Z2380 110),Z3620⟩,⟨Z634,Z1545,Z2732,Z3831⟩,⟨Z821,(R Z1900 u97 97),Z2966,Z3937⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4045,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1178 u119 119),(R u110 (R u98 Z2148 98) 110),Z3445⟩,⟨⟨(R u65 Z452 65),Z4161,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1398,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3684⟩,⟨Z667,(R u32 (R Z1629 u31 31) 32),Z2776,Z3873⟩,⟨(R u82 Z907 82),Z1958,Z3004,Z3957⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4079,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1239,Z2242,Z3496⟩,⟨Z539,(R Z1441 u96 96),(R (R Z2616 u55 55) u59 59),Z3758⟩,⟨(R u95 Z762 95),(R Z1770 u43 43),Z2871,Z3897⟩,⟨(R u18 Z981 18),Z2011,(R (R (R Z3120 u108 108) u123 123) u128 128),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4009,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1065,Z2052,(R u63 Z3269 63)⟩,⟨⟨Z344,Z4125,Z344,Z344⟩,(R u18 Z1297 18),(R u110 Z2365 110),Z3591⟩,⟨(R Z616 u108 108),(R u32 Z1503 32),Z2682,Z3803⟩,⟨Z795,Z1875,Z2932,Z3921⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4029 u23 23),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1107 82),Z2100,Z3333⟩,⟨⟨(R u1 Z408 1),Z4145,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1355,(R u63 Z2392 63),Z3637⟩,⟨Z643,(R u127 (R u95 Z1592 95) 127),(R (R Z2748 u119 119) u125 125),Z3841⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1906 34),Z2972,Z3941⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4049,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1199 32),(R u110 (R u98 Z2161 98) 110),Z3458⟩,⟨⟨Z486,Z4165,Z486,Z486⟩,Z1403,Z2513,Z3703⟩,⟨(R Z695 u46 46),(R u34 (R u1 Z1666 1) 34),Z2782,Z3877⟩,⟨Z926,(R Z1982 u55 55),(R Z3017 u114 114),Z3961⟩⟩,⟨⟨⟨Z302,Z4091,Z302,Z302⟩,Z1251,Z2294,Z3517⟩,⟨(R u107 Z545 107),Z1453,Z2630,Z3762⟩,⟨Z778,(R u107 Z1792 107),(R Z2880 u55 55),Z3901⟩,⟨(R u82 Z998 82),Z2019,Z3177,(R Z3981 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4013,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1074,(R Z2059 u100 100),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z350,Z4130,Z350,Z350⟩,(R u18 Z1306 18),(R u110 Z2370 110),Z3602⟩,⟨Z621,(R u32 Z1512 32),(R (R Z2699 u100 100) u114 114),Z3813⟩,⟨Z805,Z1882,(R (R Z2938 u59 59) u61 61),Z3926⟩⟩,⟨⟨⟨Z184,(R Z4033 u23 23),Z184,Z184⟩,(R u82 Z1115 82),Z2109,Z3341⟩,⟨⟨(R u1 Z423 1),Z4153,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1367 u31 31) u59 59),Z2435,Z3644⟩,⟨Z651,(R u127 (R u95 Z1598 95) 127),Z2753,Z3854⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1932 98),Z2990,Z3945⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4056,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1212,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3464⟩,⟨(R Z510 u66 66),(R u32 Z1412 32),(R (R Z2539 u97 97) u114 114),Z3732⟩,⟨Z726,(R u34 Z1720 34),Z2789,Z3881⟩,⟨Z950,Z1988,Z3091,Z3965⟩⟩,⟨⟨⟨Z315,Z4099,Z315,Z315⟩,Z1260,(R Z2302 u61 61),Z3553⟩,⟨(R u107 Z554 107),(R (R Z1469 u31 31) u61 61),Z2647,Z3773⟩,⟨Z782,(R u34 Z1810 34),Z2897,Z3908⟩,⟨(R u82 Z1010 82),Z2026,(R (R Z3200 u46 46) u61 61),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4017 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1082 18),Z2070,Z3319⟩,⟨⟨Z378,Z4135,Z378,Z378⟩,(R u82 Z1325 82),(R u110 Z2376 110),Z3616⟩,⟨Z630,Z1525,(R (R Z2721 u55 55) u61 61),Z3826⟩,⟨Z812,Z1893,(R (R Z2960 u123 123) u125 125),Z3932⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4040,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1158,(R u34 Z2125 34),Z3390⟩,⟨⟨(R u65 Z446 65),Z4157,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u95 Z1379 95),(R Z2459 u46 46),Z3665⟩,⟨Z663,(R u32 Z1618 32),Z2761,Z3861⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),Z2995,Z3952⟩⟩,⟨⟨⟨Z276,Z4061,Z276,Z276⟩,Z1227,Z2235,Z3489⟩,⟨Z518,Z1429,(R u34 (R u18 Z2561 18) 34),Z3738⟩,⟨(R Z749 u31 31),Z1746,(R Z2802 u114 114),Z3885⟩,⟨Z970,(R Z2006 u111 111),(R Z3096 u59 59),Z3972⟩⟩,⟨⟨⟨Z330,Z4106,Z330,Z330⟩,Z1274,(R u110 Z2356 110),Z3572⟩,⟨Z565,(R u95 Z1475 95),Z2655,Z3787⟩,⟨Z786,Z1852,(R (R Z2906 u119 119) u128 128),Z3913⟩,⟨Z1032,Z2034,(R u110 Z3223 110),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1058,Z2046,(R u63 Z3266 63)⟩,⟨⟨Z336,Z4112,Z336,Z336⟩,Z1288,(R u110 Z2362 110),Z3579⟩,⟨(R Z613 u108 108),Z1500,Z2673,Z3799⟩,⟨Z792,Z1868,Z2912,Z3918⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4025 u23 23),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1094 18),(R u107 Z2093 107),Z3327⟩,⟨⟨Z403,Z4140,Z403,Z403⟩,Z1341,(R u110 Z2381 110),Z3632⟩,⟨Z637,Z1546,Z2736,Z3833⟩,⟨(R Z824 u96 96),(R Z1901 u97 97),Z2968,Z3938⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4046,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1182,(R u98 Z2151 98),Z3447⟩,⟨⟨Z455,Z4162,Z455,Z455⟩,(R u32 Z1399 32),Z2488,Z3686⟩,⟨Z668,(R u32 (R Z1630 u31 31) 32),Z2778,Z3874⟩,⟨(R u82 Z910 82),Z1959,Z3007,Z3958⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4083,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1242,(R Z2245 u43 43),Z3498⟩,⟨(R u107 Z542 107),(R Z1442 u96 96),(R (R Z2619 u55 55) u59 59),Z3759⟩,⟨(R u95 Z767 95),(R u107 Z1789 107),Z2872,Z3898⟩,⟨(R u18 Z983 18),Z2013,(R (R Z3121 u108 108) u123 123),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4010,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1069,Z2053,(R u63 Z3270 63)⟩,⟨⟨Z345,Z4127,Z345,Z345⟩,(R u18 Z1299 18),(R u110 Z2367 110),Z3594⟩,⟨(R Z617 u108 108),(R u32 Z1504 32),Z2691,Z3806⟩,⟨(R u32 Z796 32),Z1877,(R (R Z2933 u59 59) u61 61),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4030 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1109 82),(R u107 Z2102 107),Z3335⟩,⟨⟨(R u1 Z417 1),Z4147,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1363 u31 31) u59 59),(R u63 Z2396 63),Z3639⟩,⟨Z645,(R u127 (R u95 Z1594 95) 127),(R Z2749 u119 119),Z3847⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1911 34),Z2977,Z3942⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4051,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1200 32),(R u107 Z2211 107),Z3460⟩,⟨⟨Z497,Z4166,Z497,Z497⟩,Z1404,Z2525,Z3706⟩,⟨(R u110 Z715 110),(R u34 (R u1 Z1668 1) 34),Z2783,Z3878⟩,⟨Z937,(R Z1983 u55 55),Z3071,Z3962⟩⟩,⟨⟨⟨Z305,Z4093,Z305,Z305⟩,Z1254,(R (R Z2297 u46 46) u61 61),Z3521⟩,⟨(R u107 Z547 107),Z1455,(R (R Z2641 u119 119) u123 123),Z3763⟩,⟨Z779,(R (R Z1795 u97 97) u100 100),(R Z2881 u55 55),Z3902⟩,⟨(R u82 Z1000 82),Z2020,Z3195,(R Z3982 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4014,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1076,(R Z2060 u100 100),(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z351,Z4131,Z351,Z351⟩,(R u82 Z1316 82),(R u110 Z2371 110),Z3613⟩,⟨Z622,(R u32 Z1513 32),Z2700,Z3816⟩,⟨Z807,Z1886,Z2946,Z3928⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4034,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R u82 Z1120 82),(R Z2115 u97 97),Z3372⟩,⟨⟨(R u1 Z424 1),Z4154,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u95 Z1368 95),Z2453,Z3651⟩,⟨Z653,(R u127 (R u95 Z1599 95) 127),Z2755,Z3858⟩,⟨(R u82 (R u65 Z862 65) 82),(R u110 (R u98 Z1936 98) 110),Z2991,Z3947⟩⟩,⟨⟨⟨Z244,Z4057,Z244,Z244⟩,Z1215,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3465⟩,⟨Z512,(R u32 Z1413 32),(R u34 (R u18 Z2551 18) 34),Z3733⟩,⟨Z735,(R u34 (R Z1729 u2 2) 34),Z2793,Z3882⟩,⟨Z952,Z1991,(R Z3092 u59 59),Z3967⟩⟩,⟨⟨⟨Z318,Z4101,Z318,Z318⟩,Z1265,(R u110 Z2307 110),Z3559⟩,⟨(R u107 Z556 107),(R (R Z1470 u31 31) u61 61),Z2652,Z3774⟩,⟨(R u32 Z783 32),(R u34 Z1811 34),Z2898,Z3909⟩,⟨(R u82 Z1011 82),Z2028,(R (R Z3201 u46 46) u61 61),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4018 u23 23),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1083 18),Z2083,Z3320⟩,⟨⟨Z387,Z4136,Z387,Z387⟩,(R u82 Z1328 82),(R u110 Z2377 110),Z3617⟩,⟨Z631,Z1533,(R (R Z2722 u55 55) u61 61),Z3827⟩,⟨Z814,Z1894,(R (R Z2961 u123 123) u125 125),Z3934⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4041,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u95 Z1160 95),(R u34 Z2131 34),Z3392⟩,⟨⟨(R u65 Z447 65),Z4158,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1391 u123 123),Z2460,Z3668⟩,⟨Z664,(R u32 Z1620 32),Z2762,Z3864⟩,⟨(R u82 Z902 82),(R u110 (R u98 Z1948 98) 110),Z2997,Z3953⟩⟩,⟨⟨⟨Z277,Z4062,Z277,Z277⟩,(R Z1229 u96 96),Z2236,Z3491⟩,⟨Z524,Z1430,Z2594,Z3739⟩,⟨Z755,Z1752,(R Z2804 u114 114),Z3886⟩,⟨(R u18 Z971 18),(R (R Z2008 u111 111) u119 119),Z3112,Z3973⟩⟩,⟨⟨⟨Z331,Z4108,Z331,Z331⟩,Z1277,(R u110 Z2357 110),Z3574⟩,⟨Z593,(R u95 Z1484 95),Z2656,Z3789⟩,⟨(R u32 Z787 32),Z1854,(R (R Z2907 u119 119) u128 128),Z3914⟩,⟨Z1043,Z2039,(R (R Z3225 u125 125) u128 128),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1059,Z2047,(R u63 Z3267 63)⟩,⟨⟨Z341,Z4113,Z341,Z341⟩,(R u18 Z1290 18),(R u110 Z2363 110),Z3582⟩,⟨(R Z614 u108 108),(R u32 Z1501 32),Z2678,Z3800⟩,⟨(R u32 Z793 32),Z1872,Z2920,Z3919⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4026 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1095 18),(R u107 Z2094 107),Z3328⟩,⟨⟨Z405,Z4141,Z405,Z405⟩,Z1343,(R u63 Z2385 63),Z3633⟩,⟨Z638,(R Z1547 u96 96),Z2745,Z3835⟩,⟨(R Z826 u96 96),(R Z1903 u97 97),Z2969,Z3939⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4047,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1196 32),(R u98 Z2152 98),Z3452⟩,⟨⟨Z460,Z4163,Z460,Z460⟩,(R u32 Z1400 32),Z2499,Z3692⟩,⟨Z671,(R u32 (R Z1631 u31 31) 32),Z2779,Z3875⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1962,(R Z3015 u114 114),Z3959⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4085,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1247,(R Z2247 u43 43),Z3500⟩,⟨Z543,Z1447,(R (R Z2620 u55 55) u59 59),Z3760⟩,⟨(R Z772 u111 111),(R u107 Z1790 107),Z2875,Z3899⟩,⟨(R u18 Z985 18),Z2016,(R (R (R Z3122 u108 108) u123 123) u128 128),Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4011,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1070,Z2057,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z346,Z4128,Z346,Z346⟩,(R u18 Z1302 18),(R u110 Z2368 110),Z3595⟩,⟨Z618,Z1506,(R (R Z2696 u100 100) u114 114),Z3808⟩,⟨(R u32 Z797 32),Z1880,(R (R Z2934 u59 59) u61 61),Z3923⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4031 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1113 82),(R u107 Z2103 107),Z3337⟩,⟨⟨(R u1 Z420 1),Z4149,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1364 u31 31) u59 59),(R u63 Z2398 63),Z3641⟩,⟨Z646,(R u127 (R u95 Z1595 95) 127),(R (R Z2750 u119 119) u125 125),Z3848⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1917 34),Z2978,(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4053,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1202 32),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3462⟩,⟨⟨Z498,Z4167,Z498,Z498⟩,(R u32 Z1406 32),(R (R Z2537 u97 97) u114 114),Z3725⟩,⟨Z718,(R u34 (R u1 Z1669 1) 34),Z2787,Z3879⟩,⟨(R Z938 u23 23),(R Z1984 u55 55),Z3085,(R Z3963 u23 23)⟩⟩,⟨⟨⟨Z307,Z4095,Z307,Z307⟩,Z1256,(R (R Z2299 u46 46) u61 61),Z3524⟩,⟨(R u107 Z548 107),Z1464,(R (R Z2642 u119 119) u123 123),Z3764⟩,⟨(R u32 Z780 32),(R u34 Z1801 34),(R Z2883 u55 55),Z3904⟩,⟨(R u82 Z1007 82),Z2021,(R (R Z3198 u46 46) u61 61),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4015,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1077 18),(R Z2063 u100 100),Z3317⟩,⟨⟨Z353,Z4132,Z353,Z353⟩,(R u82 Z1319 82),(R u110 Z2374 110),Z3614⟩,⟨Z625,(R u32 Z1515 32),Z2706,Z3817⟩,⟨Z808,Z1888,Z2948,Z3930⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4036,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,(R u82 Z1121 82),Z2117,Z3384⟩,⟨⟨(R u1 Z426 1),Z4155,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1370,(R Z2456 u46 46),Z3661⟩,⟨Z657,(R (R u95 Z1600 95) u96 96),Z2756,Z3859⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1937 98),Z2992,Z3949⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4059,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1218,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3467⟩,⟨Z513,Z1418,(R u34 (R u18 Z2557 18) 34),Z3735⟩,⟨(R Z747 u31 31),(R u98 Z1739 98),Z2794,Z3883⟩,⟨Z964,Z1997,(R Z3093 u59 59),Z3969⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4104,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1268,Z2320,Z3560⟩,⟨(R u107 Z558 107),(R (R Z1471 u31 31) u61 61),Z2653,Z3784⟩,⟨Z784,(R u34 Z1813 34),Z2901,Z3910⟩,⟨(R u82 Z1012 82),Z2029,(R u110 Z3220 110),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4020 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1087 18),(R Z2086 u43 43),Z3321⟩,⟨⟨Z400,Z4137,Z400,Z400⟩,(R u82 Z1329 82),(R u110 Z2378 110),Z3618⟩,⟨Z632,Z1535,(R (R Z2724 u55 55) u61 61),Z3829⟩,⟨Z816,Z1898,(R (R Z2964 u123 123) u125 125),Z3935⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4042,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u95 Z1166 95),(R u34 Z2132 34),Z3395⟩,⟨⟨(R u65 Z449 65),Z4159,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1394,(R Z2461 u46 46),Z3680⟩,⟨Z665,(R u32 Z1623 32),Z2767,Z3866⟩,⟨(R u82 Z903 82),(R u110 (R u98 Z1949 98) 110),Z3001,Z3955⟩⟩,⟨⟨⟨Z287,Z4063,Z287,Z287⟩,Z1235,Z2240,Z3493⟩,⟨Z529,Z1436,Z2597,Z3741⟩,⟨(R u95 Z756 95),Z1765,(R Z2805 u114 114),Z3895⟩,⟨(R u18 Z972 18),(R (R Z2009 u111 111) u119 119),(R (R (R Z3118 u108 108) u123 123) u128 128),Z3975⟩⟩,⟨⟨⟨Z333,Z4109,Z333,Z333⟩,Z1280,(R u110 Z2358 110),Z3575⟩,⟨Z594,(R u95 Z1485 95),Z2665,Z3792⟩,⟨(R u32 Z789 32),Z1860,(R (R Z2909 u119 119) u128 128),Z3915⟩,⟨(R Z1044 u23 23),Z2040,(R u63 Z3235 63),Z3999⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
