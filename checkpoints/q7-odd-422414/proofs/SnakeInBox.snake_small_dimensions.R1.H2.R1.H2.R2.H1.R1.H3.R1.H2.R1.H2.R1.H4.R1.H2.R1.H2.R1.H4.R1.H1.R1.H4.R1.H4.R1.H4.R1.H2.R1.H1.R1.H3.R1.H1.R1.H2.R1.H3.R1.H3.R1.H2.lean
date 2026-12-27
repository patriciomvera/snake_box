import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 7315365933) (lf 133055538430163) (lf 3457327)) (node (lf 5570224147) (lf 3825639445) (lf 1810525) (lf 3309923)) (node (lf 119859250954395) (lf 499771) (lf 7047274569) (lf 102264782405656)) (node (lf 1417385) (lf 1044953874296258696) (lf 206715971502136) (lf 12214640694))) (node (node (lf 110511187435657) (lf 25841409253391) (lf 16443482325) (lf 3440955)) (node (lf 30238650327059) (lf 31339772796951) (lf 121510263619740) (lf 3482023)) (node (lf 8117414155484147122316) (lf 175925887434800) (lf 130307900137643) (lf 113260167282716)) (node (lf 127005338443943) (lf 1679437) (lf 3260675) (lf 14630469699))) (node (node (lf 43432789811215) (lf 3288670225) (lf 118211594469526) (lf 3342661)) (node (lf 1253401) (lf 466999) (lf 1859683) (lf 3391869)) (node (lf 87971601793166) (lf 1745101) (lf 1941737) (lf 10604027934)) (node (lf 11879653543) (lf 5302214671) (lf 3277079) (lf 128657222615126))) (node (node (lf 13892968591) (lf 63225878437907) (lf 119311374549144) (lf 3424599)) (node (lf 50029859676187) (lf 1414163272303001642) (lf 2007269) (lf 100065222246416)) (node (lf 2214797329) (lf 127008023109831) (lf 134156727763122) (lf 100067235512366)) (node (lf 90068884478223274941366282) (lf 50033618231379) (lf 3178789) (lf 90068884478223274941366282)))) (node (node (node (lf 1630345) (lf 11611234445) (lf 7852466261) (lf 3162419)) (node (lf 46732801187861) (lf 7852171285) (lf 6241869853) (lf 3506535)) (node (lf 85837127663781805736280076) (lf 4094074909) (lf 15638257833) (lf 119856968712216)) (node (lf 1876141) (lf 58829979639883) (lf 7852630077) (lf 133053121708086))) (node (node (lf 5033287691) (lf 1360112928808026126) (lf 48934106587159) (lf 3350935)) (node (lf 10256632915856673923090) (lf 1396146674501730326) (lf 778271) (lf 3473779)) (node (lf 17044242358287) (lf 581699) (lf 129758144315562) (lf 15369207836)) (node (lf 12282355879) (lf 893005) (lf 3350935) (lf 16241279043))) (node (node (lf 43433863536651) (lf 97318524493969) (lf 729175) (lf 3244363)) (node (lf 119307280490633) (lf 466997) (lf 106994141370980030466244642) (lf 3359103)) (node (lf 2214846493) (lf 1630279) (lf 15839592624) (lf 133051511095326)) (node (lf 12416524425) (lf 13893189830) (lf 3244315) (lf 126458467762266))) (node (node (lf 2214731791) (lf 102816619602099) (lf 12765570287955625001034) (lf 3391835)) (node (lf 50029859659787) (lf 1414162721943142426) (lf 56631493189671) (lf 117657408552976)) (node (lf 88521357631633) (lf 1646665) (lf 7852679253) (lf 117659421818926)) (node (lf 129205167038635) (lf 50033618214931) (lf 3309861) (lf 129205167038635)))) (node (node (node (lf 1368215) (lf 15906250925) (lf 7852433429) (lf 3359031)) (node (lf 117108525703317) (lf 16443154611) (lf 761933) (lf 3342697)) (node (lf 121506572230805) (lf 499741) (lf 59930565173291) (lf 128653061865496)) (node (lf 30239724216359) (lf 99740291233316286277107722) (lf 208914994790460) (lf 119859250413626))) (node (node (lf 15944059559947) (lf 96768768688270) (lf 12617996333166656798742) (lf 3506497)) (node (lf 118208171548823) (lf 101167352135830) (lf 6376054863) (lf 3408249)) (node (lf 10551960965571011592206) (lf 598083) (lf 7315742765) (lf 10603487262)) (node (lf 1384489) (lf 14832738507) (lf 3547567) (lf 15369617486))) (node (node (lf 10671497359) (lf 11879653521) (lf 5973385241) (lf 3244369)) (node (lf 7969714099905612644488) (lf 101717107974297) (lf 133056612303075) (lf 3473791)) (node (lf 2214846481) (lf 12027664488512367419458) (lf 1666395641519816754) (lf 548899)) (node (lf 32438747504683) (lf 113813011087502) (lf 3490077) (lf 15436914790))) (node (node (lf 792721505079378060) (lf 102266796671155) (lf 121510733439179) (lf 3375457)) (node (lf 85232590831888008332066826) (lf 103366643826858) (lf 1612345298024710182) (lf 126453501706256)) (node (lf 88521290481808) (lf 729161) (lf 958517) (lf 126455514972206)) (node (lf 128655344107691) (lf 102158438002440724053245970) (lf 3309863) (lf 128655344107691)))) (node (node (node (lf 10268844169) (lf 1433647) (lf 14295916693) (lf 3506487)) (node (lf 30238247673875) (lf 16443220149) (lf 121510733389981) (lf 3244397)) (node (lf 6936696433977169445004) (lf 4094107697) (lf 1630362445917274154) (lf 95667980976156)) (node (lf 10847144907794660253730) (lf 129207314800843) (lf 3162371) (lf 128655343566906))) (node (node (lf 112711552966797) (lf 3288719405) (lf 118761685926086) (lf 3195205)) (node (lf 12282224791) (lf 1515577) (lf 6241853473) (lf 3539321)) (node (lf 87421577519247) (lf 11953940565911115726914) (lf 15906726061) (lf 10603749406)) (node (lf 3825606697) (lf 14832738445) (lf 3244303) (lf 119861129461846))) (node (node (lf 113810124972175) (lf 63225878454323) (lf 119311441764505) (lf 3293523)) (node (lf 1269787) (lf 1531963) (lf 958565) (lf 85771570872336)) (node (lf 2214830105) (lf 13893181639) (lf 134706483716275) (lf 1876003)) (node (lf 58827831894059) (lf 630801) (lf 3440927) (lf 16242221170))) (node (node (lf 1812111379) (lf 3825639475) (lf 120960977617050) (lf 3514795)) (node (lf 120409073885339) (lf 1548349) (lf 127558852821158) (lf 86871619387416)) (node (lf 417827) (lf 7047028745) (lf 7852597305) (lf 12214362166)) (node (lf 7315234859) (lf 133605361361107) (lf 3326251) (lf 7315234859))))) (node (node (node (node (lf 1171593) (lf 7315234829) (lf 1744981) (lf 3522863)) (node (lf 3422773267) (lf 7852204085) (lf 6241869909) (lf 3342691)) (node (lf 1286173) (lf 4094124085) (lf 7047274537) (lf 10201096216)) (node (lf 1482921) (lf 1663051) (lf 206715971371064) (lf 15369420854))) (node (node (lf 110512261177481) (lf 1360113478899417126) (lf 16443416725) (lf 3473723)) (node (lf 47830836371475) (lf 31339772698647) (lf 778331) (lf 3359091)) (node (lf 8117414157133615890572) (lf 175925887434784) (lf 129207851638955) (lf 117658213859356)) (node (lf 12282306727) (lf 630859) (lf 3285391) (lf 1876035))) (node (node (lf 43433863553039) (lf 11215841098488869093392) (lf 1777753) (lf 3162439)) (node (lf 31338296188951) (lf 3825655849) (lf 63229100089443) (lf 3416479)) (node (lf 87971601760398) (lf 1876173) (lf 15906709681) (lf 15369224222)) (node (lf 12416524455) (lf 5302181903) (lf 3375385) (lf 133055269191766))) (node (node (lf 113811198828687) (lf 92484965266054652776169490) (lf 119311240331416) (lf 3490135)) (node (lf 32437673615379) (lf 1414163272303001626) (lf 1892455) (lf 102264245534736)) (node (lf 270361) (lf 14430101703) (lf 133605831098546) (lf 102266258800686)) (node (lf 90068884532266470469812234) (lf 63227757764691) (lf 3195173) (lf 90068884532266470469812234)))) (node (node (node (lf 1237135) (lf 15906218155) (lf 5973385237) (lf 3277107)) (node (lf 10182981059645284720658) (lf 12416622771) (lf 6241869853) (lf 3539303)) (node (lf 85837127663781805736230924) (lf 499765) (lf 15638012073) (lf 10201374744)) (node (lf 1876149) (lf 50033081278475) (lf 7852499005) (lf 12482797626))) (node (node (lf 2885902347) (lf 97318524510375) (lf 47834326425623) (lf 3375425)) (node (lf 10256777044238889312274) (lf 1396146124410372118) (lf 6376087639) (lf 3539315)) (node (lf 10551960966121102983190) (lf 614467) (lf 129207784521898) (lf 126454307012636)) (node (lf 127005875364007) (lf 630797) (lf 3449251) (lf 117661569302606))) (node (node (lf 43433863667727) (lf 11879702697) (lf 5973401625) (lf 3342667)) (node (lf 119309428007061) (lf 3825541145) (lf 133606435250403) (lf 3383707)) (node (lf 2214846493) (lf 47834058006599) (lf 1990771) (lf 11677319203)) (node (lf 15637881001) (lf 113813011087502) (lf 3277083) (lf 128657491050586))) (node (node (lf 6493974569610265067656) (lf 133602945179827) (lf 12765570287955625000986) (lf 3440987)) (node (lf 50031738740763) (lf 103916399648939) (lf 1612345848116297798) (lf 119856431841296)) (node (lf 88521357598865) (lf 598087) (lf 7852679221) (lf 119858445107246)) (node (lf 129205167055019) (lf 63227757748243) (lf 3326245) (lf 129205167055019)))) (node (node (node (lf 1630359) (lf 12684992653) (lf 14564368595) (lf 3408183)) (node (lf 116560313417877) (lf 12685090997) (lf 6241755165) (lf 3359083)) (node (lf 103914386186381) (lf 103916399665309) (lf 58830516477995) (lf 133051108442136)) (node (lf 56628003282983) (lf 120410416455883) (lf 208914994659388) (lf 12483076154))) (node (node (lf 9887797121270329483274) (lf 96768768655502) (lf 12617996332616565440534) (lf 3522881)) (node (lf 12282175639) (lf 828762948696850582) (lf 6376054815) (lf 3424633)) (node (lf 88521357615255) (lf 630857) (lf 7315497005) (lf 95668115193886)) (node (lf 3288670247) (lf 15906480331) (lf 3383707) (lf 126457662455886))) (node (node (lf 11745239183) (lf 1466419) (lf 729161) (lf 3260753)) (node (lf 7969822190145161576596) (lf 101717107875993) (lf 827491) (lf 3506559)) (node (lf 2214846481) (lf 12027736546106405347394) (lf 1666395641519685682) (lf 13825064995)) (node (lf 58827026571307) (lf 647245) (lf 3522845) (lf 15704342629))) (node (node (lf 792721505079378056) (lf 133053122248883) (lf 121510733373595) (lf 3408225)) (node (lf 85232590957988797898440714) (lf 103366643826842) (lf 128108608413863) (lf 128652524994576)) (node (lf 88521156264080) (lf 860233) (lf 134706483601589) (lf 128654538260526)) (node (lf 1417261) (lf 102158438020455122562727954) (lf 3162411) (lf 1417261)))) (node (node (node (lf 11342585993) (lf 26941189349415) (lf 14832836821) (lf 3522871)) (node (lf 30238650343447) (lf 9002857885867424759956) (lf 121510666338508) (lf 3309933)) (node (lf 8117288054694580748428) (lf 4094107681) (lf 13355929156955920744490) (lf 100066027552796)) (node (lf 10847144912192706764834) (lf 119860593524939) (lf 3187075) (lf 133053390143546))) (node (node (lf 112161730035853) (lf 3288719401) (lf 972895731106496662) (lf 3227973)) (node (lf 14429708439) (lf 3825655861) (lf 761889) (lf 3187075)) (node (lf 720663361889681550) (lf 1679561) (lf 130307900154029) (lf 113260301500446)) (node (lf 3288670217) (lf 15906480269) (lf 3178773) (lf 14362124374))) (node (node (lf 113811198713999) (lf 32439284424723) (lf 119311441666201) (lf 3342675)) (node (lf 17044376608787) (lf 33539064487963) (lf 1876195) (lf 86871082516496)) (node (lf 2214830097) (lf 127008023060679) (lf 133605898215603) (lf 15435874339)) (node (lf 58827026554891) (lf 598033) (lf 3473695) (lf 128658296356966))) (node (node (lf 3422724115) (lf 4094074931) (lf 120960977551514) (lf 3539297)) (node (lf 120409073901723) (lf 4094124085) (lf 127558852591782) (lf 10200834072)) (node (lf 811043) (lf 14564270279) (lf 7852466233) (lf 113261912113206)) (node (lf 4094042157) (lf 133605361377491) (lf 3359023) (lf 4094042157))))) (node (node (node (node (lf 1237129) (lf 11879686315) (lf 6241820755) (lf 3211569)) (node (lf 5570256915) (lf 4094074901) (lf 6241869901) (lf 3424615)) (node (lf 33537319477275) (lf 4094124077) (lf 13282128667113555558440) (lf 113259898847256)) (node (lf 1876137) (lf 50033081294923) (lf 206715166064696) (lf 126456051843126))) (node (node (lf 1812062219) (lf 1360113478899417102) (lf 9003002018649834406036) (lf 3506491)) (node (lf 47832446984211) (lf 1396146674501828646) (lf 778327) (lf 3391859)) (node (lf 1302559) (lf 175925887369248) (lf 129758144512202) (lf 119857237147676)) (node (lf 127005875314855) (lf 7315497035) (lf 3293443) (lf 15435874371))) (node (node (lf 25840603750411) (lf 97318524526737) (lf 5973401685) (lf 3342663)) (node (lf 84628054252200188107210772) (lf 3825655833) (lf 106993846205060452603936802) (lf 3441021)) (node (lf 87421510402190) (lf 1876181) (lf 1941681) (lf 126454441230366)) (node (lf 15637749927) (lf 43435743043599) (lf 3490073) (lf 14630559834))) (node (node (lf 1187857) (lf 92487031301390908245950482) (lf 1794139) (lf 3539287)) (node (lf 50029859659795) (lf 1414163272302936090) (lf 57731273482279) (lf 9664225296)) (node (lf 270353) (lf 15503843527) (lf 2007157) (lf 11677491246)) (node (lf 102816082665643) (lf 63228026200147) (lf 3227941) (lf 102816082665643)))) (node (node (node (lf 1368207) (lf 12685025453) (lf 7852499029) (lf 3309875)) (node (lf 10182981059645553156114) (lf 12685058227) (lf 761941) (lf 3211625)) (node (lf 103914654638235) (lf 4094009373) (lf 1049465172316979368) (lf 15369175064)) (node (lf 125356406571176) (lf 58829174300683) (lf 7315628093) (lf 113262180548666))) (node (node (lf 5033385995) (lf 97318524510351) (lf 12617996333166656897094) (lf 3408193)) (node (lf 10671562903) (lf 828762948696850582) (lf 6376087631) (lf 3252619)) (node (lf 10551960966121102983182) (lf 680003) (lf 1941613) (lf 128653330300956)) (node (lf 15503581351) (lf 7315628109) (lf 3482023) (lf 119860592590926))) (node (node (lf 9961593097067841052682) (lf 11879702673) (lf 5973401625) (lf 3457359)) (node (lf 119309428072601) (lf 466985) (lf 128658297356515) (lf 3408255)) (node (lf 2214846489) (lf 56630687899719) (lf 64329148424243) (lf 12214255651)) (node (lf 8560118009301034123400) (lf 13893189774) (lf 3293467) (lf 133055537627226))) (node (node (lf 720655664502898824) (lf 133603213615283) (lf 12765570287955624935450) (lf 3490139)) (node (lf 50031738707987) (lf 103916399583387) (lf 1612345848116297766) (lf 9664503824)) (node (lf 88521223381137) (lf 5973286983) (lf 7852679221) (lf 11677769774)) (node (lf 102266259734699) (lf 63228026183699) (lf 3162407) (lf 102266259734699)))) (node (node (node (lf 1630375) (lf 15906218125) (lf 14832804051) (lf 3424567)) (node (lf 1237015) (lf 12416622741) (lf 761885) (lf 3391851)) (node (lf 121506572230797) (lf 103916399599773) (lf 1630362445917470794) (lf 86871887822876)) (node (lf 56628540153895) (lf 129206509478091) (lf 208914457788476) (lf 15369453626))) (node (node (lf 95118293082253) (lf 96218677297294) (lf 119311441748167) (lf 3547567)) (node (lf 14429659287) (lf 101167352037526) (lf 6375989279) (lf 3449251)) (node (lf 88521357615247) (lf 696397) (lf 13429720636300764741676) (lf 100066161770526)) (node (lf 3825541159) (lf 13758980237) (lf 3178765) (lf 128656685744206))) (node (node (lf 13892722831) (lf 32439284441139) (lf 5973286937) (lf 3162451)) (node (lf 7969822186296669536392) (lf 101717040857256) (lf 860261) (lf 3539327)) (node (lf 270367) (lf 118211393167559) (lf 1666395090623021106) (lf 14362001443)) (node (lf 58827831877675) (lf 647241) (lf 3359007) (lf 15705350250))) (node (node (lf 792721505079361672) (lf 133053390684339) (lf 120410684874907) (lf 3440993)) (node (lf 102815008792731) (lf 103366643761306) (lf 127008828350631) (lf 133050571571216)) (node (lf 319523) (lf 598025) (lf 134705476960436) (lf 133052584837166)) (node (lf 3288703019) (lf 120410953392339) (lf 3244331) (lf 3288703019)))) (node (node (node (lf 11342651529) (lf 26941189349391) (lf 16443449557) (lf 3359035)) (node (lf 47830836387863) (lf 1499191) (lf 121510666338460) (lf 3342701)) (node (lf 8117414157133615939732) (lf 4094042145) (lf 1630361895557480490) (lf 102265050841116)) (node (lf 100617059377319) (lf 128656686547147) (lf 3195139) (lf 13825065027))) (node (node (lf 1171471) (lf 3288719377) (lf 118761685926038) (lf 3260741)) (node (lf 118209782210711) (lf 3825655849) (lf 729121) (lf 3219847)) (node (lf 720663361889681550) (lf 1745097) (lf 15906480301) (lf 117658348077086)) (node (lf 7046832169) (lf 1695823) (lf 3277077) (lf 15369683030))) (node (node (lf 11745353871) (lf 63225878470707) (lf 119311374647496) (lf 3359063)) (node (lf 17044376608779) (lf 33539064422427) (lf 1908965) (lf 9663963152)) (node (lf 2214830097) (lf 14430052551) (lf 134156727894226) (lf 15704342563)) (node (lf 58827831861259) (lf 1513252360850833424) (lf 3490079) (lf 133056342933606))) (node (node (lf 1812127763) (lf 7852171315) (lf 990912328639266970) (lf 3162467)) (node (lf 102265185861787) (lf 4094124077) (lf 127008761233574) (lf 95667712540696)) (node (lf 434217) (lf 15638012103) (lf 7047159865) (lf 117659958689846)) (node (lf 3288702989) (lf 119861130461395) (lf 3408175) (lf 3288702989))))) (node (node (node (node (lf 1368201) (lf 12684992683) (lf 5704933397) (lf 3244337)) (node (lf 5570453523) (lf 7852236853) (lf 761947) (lf 3457383)) (node (lf 85837127663781805736280084) (lf 4094124061) (lf 15638257865) (lf 117657945423896)) (node (lf 1482925) (lf 58829979623499) (lf 7852630109) (lf 128655075131446))) (node (node (lf 2885804043) (lf 1360113478899384334) (lf 1761367) (lf 3522875)) (node (lf 47832447049751) (lf 1396146674501828630) (lf 778319) (lf 3424627)) (node (lf 18144022454295) (lf 175925618933792) (lf 129758144512170) (lf 10469810204)) (node (lf 15503532199) (lf 761933) (lf 3326211) (lf 15704342595))) (node (node (lf 43432789794827) (lf 11879702701) (lf 5973401673) (lf 3162443)) (node (lf 84628054252200188107210760) (lf 3825639449) (lf 106994141352965631956762658) (lf 3506557)) (node (lf 1318945) (lf 125358554317000) (lf 1908913) (lf 128653464518686)) (node (lf 12416589993) (lf 12322848423038629232654) (lf 3522841) (lf 15369715802))) (node (node (lf 26939175854093) (lf 92487031319405306755432466) (lf 51133398278171) (lf 3359067)) (node (lf 32437673615371) (lf 11584825526706189451290) (lf 57731273252903) (lf 113259361976336)) (node (lf 88521357631641) (lf 15503909063) (lf 958579) (lf 113261375242286)) (node (lf 129204361732267) (lf 63228026216531) (lf 3260709) (lf 129204361732267)))) (node (node (node (lf 1630351) (lf 11879686285) (lf 6241820693) (lf 3326259)) (node (lf 99516339658901) (lf 12148170901) (lf 6241820701) (lf 3309929)) (node (lf 121506840682651) (lf 499757) (lf 1925227) (lf 126454038577176)) (node (lf 1368103) (lf 99739700883462732043010058) (lf 208914994790492) (lf 117660227125306))) (node (node (lf 1155085) (lf 96768768688294) (lf 12617996333166656897046) (lf 3440961)) (node (lf 100615985504407) (lf 101167352135846) (lf 6376087583) (lf 3375481)) (node (lf 10551960966121102950414) (lf 811075) (lf 7315742797) (lf 133051376877596)) (node (lf 15503646887) (lf 7315496973) (lf 3514795) (lf 13825253454))) (node (node (lf 9961593105863934074890) (lf 11879686289) (lf 729173) (lf 3490127)) (node (lf 6789122479188201341064) (lf 466969) (lf 133056343867619) (lf 3441023)) (node (lf 2214846489) (lf 56630687948871) (lf 1666395641519816786) (lf 12482723875)) (node (lf 1400875) (lf 13893157006) (lf 3375389) (lf 15435874405))) (node (node (lf 792713258540826760) (lf 133603213631667) (lf 12765570287405265141786) (lf 3318163)) (node (lf 50031738707979) (lf 102816351084699) (lf 1612345848116068390) (lf 15369109520)) (node (lf 88521290514584) (lf 7047028807) (lf 958549) (lf 15369355310)) (node (lf 128654538801323) (lf 102157552558725185994768402) (lf 3211559) (lf 128654538801323)))) (node (node (node (lf 891803995751956616) (lf 8707709976289488486540) (lf 16443416787) (lf 3473719)) (node (lf 17044108140563) (lf 16443187381) (lf 121510733455517) (lf 3457387)) (node (lf 121508719763613) (lf 103915929829532) (lf 1630362445917470762) (lf 10469269532)) (node (lf 56628540203047) (lf 129207314784459) (lf 3129438) (lf 126456320278586))) (node (node (lf 112710479126669) (lf 1450033) (lf 119311441748119) (lf 3178821)) (node (lf 118209782161559) (lf 100617260679318) (lf 761945) (lf 3506553)) (node (lf 88521357582479) (lf 827477) (lf 15906726093) (lf 102265185058846)) (node (lf 7046766631) (lf 15906611405) (lf 3211535) (lf 133054732320846))) (node (node (lf 96217938927759) (lf 63225610018867) (lf 729113) (lf 3277139)) (node (lf 7969822190145161576584) (lf 101716906541208) (lf 893029) (lf 83572547584016)) (node (lf 2214830105) (lf 127007486189767) (lf 134706483716307) (lf 14630469667)) (node (lf 32438747488267) (lf 647185) (lf 3408159) (lf 16241279077))) (node (node (lf 1543675923) (lf 1482805) (lf 120960977617098) (lf 3490145)) (node (lf 120407194837147) (lf 102816283967642) (lf 127558852821190) (lf 85772107743256)) (node (lf 352291) (lf 7047159881) (lf 7852597337) (lf 102266795671606)) (node (lf 4094009387) (lf 133605092925651) (lf 3309867) (lf 4094009387)))) (node (node (node (lf 92919001391241) (lf 26941189316623) (lf 14564368533) (lf 3391803)) (node (lf 47832447000599) (lf 31339772796967) (lf 121510666272924) (lf 3285391)) (node (lf 8117414157133615939724) (lf 3825606689) (lf 130307900334283) (lf 10469531676)) (node (lf 11745435815) (lf 128657491853515) (lf 3227907) (lf 14362001475))) (node (node (lf 25840603766799) (lf 3288702993) (lf 118761685827734) (lf 3293509)) (node (lf 14429905047) (lf 3825655833) (lf 1585318752055656480) (lf 3375485)) (node (lf 87971601793174) (lf 1876169) (lf 1067481769849749676) (lf 119857371365406)) (node (lf 7046897705) (lf 5302214727) (lf 3211543) (lf 126458199326806))) (node (node (lf 13892837519) (lf 63225610002451) (lf 119311374647448) (lf 3408215)) (node (lf 32437673631771) (lf 32439015923739) (lf 1941733) (lf 95667175669776)) (node (lf 270365) (lf 15503794375) (lf 134156727894194) (lf 16241279011)) (node (lf 90067113590792198824411146) (lf 1728595) (lf 3522847) (lf 133056611369066))) (node (node (lf 3422740499) (lf 4094107701) (lf 120410617757850) (lf 3228003)) (node (lf 119857371906203) (lf 4094124061) (lf 1908841) (lf 100065759117336)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 206715971502168) (lf 119858981978166)) (node (lf 7315267629) (lf 133055269994707) (lf 3440943) (lf 7315267629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fa3f0c3fb0871 0x1b2c2ea47e3816a 0x17fa3f2c62b0bab 0x1b2c31547e78d6a) (w 0x1fae075812a8fd3 0xc9c319c5b10c65 0xc9c2d786308fdb 0x36417947ef8bba)) (q (w 0x1fce35a86b28fe3 0x2c1e747f58c5e 0x1fe61b1843f0fef 0x132c27b47fb8886) (w 0x1ffe005843e8ffb 0xd1a400c7f70881 0x1b2c2fd480388b6 0x1acc35a8674900b))) (q (q (w 0x20262ea8670900f 0x16bc405c6d30b2d 0x165a406c12f0bba 0x1abc407c5b30d92) (w 0x204e36586ae9023 0x1b2240ac6cb0ce1 0x205e2cb86710d96 0x19c430ec6cb0c39)) (q (w 0x18fc33785e89033 0x207619c881b82fe 0x1a1a408c8110b05 0x2086278881f8b5a) (w 0x13f4411c00d079d 0x209e3f485fa904b 0xf42409c8130c21 0xe6423b48298016)))) (q (q (q (w 0x20b61a483c89057 0xf22417c2b90561 0xfec23b483186c2 0x20d61b188009067) (w 0x20de1e4800f0799 0x177a41cc3950799 0x1541e745df8b62 0x20f60f582349077)) (q (w 0x65c111483f8352 0x210e0d482b49083 0x18441f48458166 0x211e13782f0907f) (w 0xf3a424c349079d 0x212e1a486e300b2 0xada426c0950561 0x1ee2427c4f1031e))) (q (q (w 0x4b2428c4a3094a 0x12a439f485381d6 0x76411248558946 0x1ccc42cc73710af) (w 0x21760d684fa90b7 0x1784304c6bb0c11 0x51242fc17f04ca 0xb041524861817a)) (q (w 0x10f420e855c90c7 0x13cc286486587ee 0xc04190486786fa 0x21ae14b857490d3) (w 0xc8c09682f90fe1 0x16cc2d6862b0bb6 0x4ba2d9c5fb0c02 0x18aa2fdc14f0136))))) (q (q (q (q (w 0xc8c17087f18c3a 0x13e2436c1550602 0x1b0c339486f8356 0xb4c06748718d82) (w 0x21d633c867690e7 0x1a8432648778c62 0x193e33c864e8c9b 0x18b22d5c5ab0c29)) (q (w 0xc9443cc6c10d86 0x21f6365866690f7 0x16bc312487f8ce2 0x220e361861e9103) (w 0x165a440c8810cd9 0x116440148858d9e 0x221e2d686009007 0x1eaa444c4a50ed1))) (q (q (w 0x1cf2445c73b0966 0x222e44584b50962 0x22363be84ab0efd 0x160a447c6cb0c21) (w 0x94c17148918fea 0x134c26b85149127 0x225e35a8660912b 0x1b2c32e48998bb2)) (q (w 0x22762d585d89137 0x165c30086a10da1 0x180a44fc2270c03 0xb043be46038b62) (w 0x228e0d582b69143 0x1b02452c4490ef9 0x16bc2ee48a78d86 0x99c2d1860a8b5f)))) (q (q (q (w 0x1ef40c645a38bce 0x179e31b83388bbb 0x16a60bf85a90bd5 0xa0619c82811035) (w 0x136c2f5c4e10abd 0x22a643b83249037 0x14a2455c4a50f1d 0x18c0a248ad83d6)) (q (w 0x22c62658526915f 0xf3a459c6c30cd1 0xd541e748b586c2 0x176e32685da916f) (w 0x22e60d0850909f5 0x1f2230ac7e70c29 0x1fa436447e787ce 0xc443f4c597064a))) (q (q (w 0x22f618887189177 0x1cf23f7c7ef025d 0x1d1a45fc4a50952 0x12a43a488c18986) (w 0x231625487429187 0x231e26d84e10ab9 0x1da2369c6790da5 0x141c1c048c98892)) (q (w 0x23362b385829197 0xf3a349c6cb0d25 0x76417248cf86ca 0x8f419348d1860e) (w 0xe0c1ef847e91a7 0x1a9e35a86a691ab 0xf3a351c6cb0d45 0x1841e748d786c6)))))) (q (q (q (q (q (w 0x4fa46dc36311b3 0x237e05888dd82ce 0x23860c0818705a9 0x238e2c988790645) (w 0x184e35286c30c25 0x1612472c1cb0701 0x137c29f48e78d5e 0x23a600983ce8a7f)) (q (w 0x23ae145829305e5 0xc8c476c7f105c5 0x23c635d859891df 0x23ce0bf80010bc2) (w 0x160247ac1d303b6 0x15a42c148f789fe 0x1cdc02c86e291f3 0x115c2c148fb8f1a))) (q (q (w 0x23fe17c82f291fb 0x1aba352c6c30d49 0x76411449018d46 0x89441383249207) (w 0x241612982ac904f 0x16662cd85990001 0x154a2cdc015079d 0x23a40a249078ace)) (q (w 0xaa440985849213 0x243610281f09217 0x243e30f86c30bf9 0xb92488c59b0469) (w 0x245619189138fe2 0x1eda48bc2c10ec1 0x129c3bd4919894e 0x247607d84789237)))) (q (q (q (w 0x247e25184a70f59 0xba221dc3490875 0x65c114492184ba 0x16c62d886269247) (w 0x23f2313c2bf0e0d 0x65c27848fd858a 0x133e26d84ce924b 0x185a493c05f0285)) (q (w 0x14b429345ad8b5a 0x24a61cc83d08c2f 0x154a495c3990799 0x1eaa496c2a50c26) (w 0x21441cc892f894a 0xb041934931894e 0x129c254873a9267 0x24de42a8399126b))) (q (q (w 0x23ba49cc0150465 0x24f612e893b85fe 0x1cd249fc4a90df1 0x129c49749418952) (w 0x1a5e3508696925f 0x1a86490851d0c46 0x13c415285ad0d0d 0x1a1e12e82e28b5b)) (q (w 0x1ba234ac6c30d29 0xb3c11e870702d6 0x25162d882e09287 0x247a4a3c4a70f19) (w 0x129c3d9494980be 0x195635d86549297 0x1aec323494d8c6e 0x253e1cc847e8c8f))))) (q (q (q (q (w 0x11fa4a8c355087d 0x1ad4342495387f6 0x255e00a844092ab 0x106c1a349598022) (w 0x257600a843e92b7 0x1102350c4c30d41 0x60416b495f86c6 0x160c480855292c3)) (q (w 0x10541a349638ace 0x259e361865e92cb 0x18da4b4c06307a1 0x23c619c800111e2) (w 0x25ae12a825b11e5 0xada4b6c4c10abd 0x243c490496f84de 0x25c613782f6921f))) (q (q (w 0x12c63b384b10ed1 0x25ce3b484ab0ed5 0xd1a266c4db0999 0x1ed2011c1850046) (w 0x129c3b34975894e 0x22a645484be92ef 0x127624e8341093d 0x1f8a4bcc3fb0879)) (q (w 0x10842ae497b9006 0x25fe1fc847912fb 0x23b617f88ed0649 0x5fa4c0c3990791) (w 0x80c40e45a38b46 0xb241668411075e 0x41c08485930b2a 0x18ac2e786bf0646)))) (q (q (q (w 0x11fc1d884788407 0x173e1378562875f 0x20424c1c6c30bad 0x205c25f49858ace) (w 0x261e45986cc902f 0x121c4c4c59708d2 0xe2c478498b8946 0x384101498d870a)) (q (w 0x11da101c1490622 0x2274097498f873a 0xc441914991854e 0x265644883229327) (w 0x15fa4cbc0fb05e5 0x13dc2ae84ff0aca 0x260e4c186689333 0x266e1f483e111e1))) (q (q (w 0x267625f831b0b05 0x11b24cfc3610881 0x21fc25f49a1890e 0x5ac0a149a388d6) (w 0x269e0568059134b 0x5024d4c26f0abd 0x26ae02c816901ea 0x6324d6c0f70281)) (q (w 0x26c62b989af8a72 0x13e24d9c89d054d 0x115c25f49b58a12 0x26e62438816936f) (w 0x1b4e2cb86d30cc5 0x19cc25f49bb8862 0x26fe3668596937b 0xad24e0c495102d))))))) (q (q (q (q (q (q (w 0x1b324e1c1a305a6 0x165c4e2c6c10d86 0xce24e4c58f138f 0x34c37e46418c82) (w 0x10c415c80c3028e 0x19cc32f8583097e 0x163c36086c30d62 0x159420e8423090e)) (q (w 0x272e24384be8187 0xad429c81a30319 0x160c21882b9012a 0x1b2c35a86af0cc2) (w 0x15cc2cb86c90d9e 0x10c24e6c76f0aca 0x163c04a86c112ce 0x30e2b284870186))) (q (q (w 0x26d24b3c019019d 0x26d60c681a7834e 0x13dc4e7c01509f1 0x26d40c089b093a3) (w 0x606265855d0ae6 0x18424d8c1551371 0x184615384bf102a 0x165a40ac09b029e)) (q (w 0xc043b146d18da2 0x27560b189b893a7 0x19e433149d7895a 0x26ee05389ba93b3) (w 0x4fc4c680d91341 0x10c404a80a507aa 0x19e40a386630cda 0x26ec399880b1372)))) (q (q (q (w 0x1db43a587650ec2 0x1652331c34f095a 0x1d8c1808597138a 0x1584243866304de) (w 0x12b41a780c30806 0x16c436a49c58a5a 0x264a174c59705d2 0x1cca4edc67b0c66)) (q (w 0x18d430d49dd827e 0x165c15386d50c37 0x278604f82c513bf 0x51c0a781430e65) (w 0x116437e8487102e 0x2fc220843d001e 0x10e4009843c93c7 0x257c4eb876693cb))) (q (q (w 0xb1440a87330176 0x116437e89e30ec2 0x10742b08253090e 0x279422184a313ca) (w 0x30c4168766902b 0x30e3b8852d138a 0x1bf4416c163102d 0x2cc4e189ae938b)) (q (w 0x25cc243876f138a 0x30c2b0826b0ed6 0x1dac40a876912e6 0x20dc33187668187) (w 0x20543b480c30806 0x2322061c7710ed6 0x30e3b580c3102a 0x198e4af83631051))))) (q (q (q (q (w 0x272240ac6c3137d 0x25cc414c565090e 0x147c2ae841d13ca 0x30e296876b0186) (w 0x19dc33c86c70b29 0x14b445e815f097e 0x1da446484a50e32 0x120424b841b13ca)) (q (w 0x2652363c0c308ee 0x3e439988bd02aa 0x273448b827101f6 0x1dc43b4834f1192) (w 0x279425885650ae6 0x158c4bf8767083a 0x1b1c28f83990aba 0x30e3b781810186))) (q (q (w 0x30c0c0c537068d 0x4415840c38ede 0x47438c46c7855e 0x51c17c80d9020a) (w 0x272c2ca846b020b 0x1ad433886bf0cd6 0x10b432e86610d96 0x232441b8767069e)) (q (w 0xfdc20c84150ed2 0x1dbc29b8347090e 0x1dc406183df0a5a 0x54c39948bd8946) (w 0x54e02a805f0dbe 0xd3c3b38973879e 0x232425f842d0692 0x1b2c36186710cbe)))) (q (q (q (w 0x121c23486670cd2 0xecc1a383f70ed2 0x1dbc25188bd0706 0x197e3b880c307be) (w 0x602333c0a70255 0x30c32f876b07f2 0x1440a141818ede 0x22f64ae82b68cbf)) (q (w 0xce433e86bb0c6d 0x26be0e382b48c6f 0x271633a8897085d 0x14aa4e6c013056d) (w 0x18ec19c49d783da 0x278e27f89d08c77 0x15fa4f3c36509f9 0x205430f49e393c6))) (q (q (w 0xbca40ac2e50c3f 0xd9441249e98532 0x275a4f6c4cb13d7 0x14240c6826d0736) (w 0x157c4f684cb13a2 0x14dc1a383f9082e 0x132c061876f0a72 0xe0c41b40c38302)) (q (w 0xd1c1ca88368303 0x4fc06c846c93af 0x18fc19c49ed931a 0x158c148857493df) (w 0x1dbc4eb49f18aba 0x27ce05d865e93af 0x5540b287330dbe 0x27de40b89f5828e)))))) (q (q (q (q (q (w 0x27ee4f289f98886 0xfa41f0809513d9 0x1984216843107aa 0x1b0c35a87330cd2) (w 0x1b34367814702aa 0x1d2c3b28597102e 0x23241a784a30eda 0x1d9c4fd87690cd3)) (q (w 0x1dc4251848713ae 0x11dc24089fa8d9b 0xd1c366876b072e 0xe5c33189770ede) (w 0x1b343b5876f068e 0x25364a6833893af 0x1dc20389ed87e6 0x41c21684310a02))) (q (q (w 0x1a242e9865d09d6 0x19c433c86350d96 0x12fc1a786770cf6 0x20dc25888c90ece) (w 0xc440af89d70ed2 0x36424084990e32 0x1db43b283af08ee 0x149426083a10a96)) (q (w 0xd1c366876b072e 0x1de3b880c30ede 0x1d8a203c6790cd9 0xa9a258c2ef05d2) (w 0x121c334465d814e 0x249a334c7690ee2 0x19b637e8167015a 0x17c0a1810f0289)))) (q (q (q (w 0x276c25f46778172 0x27c0b186108d13 0x19dc3b089170cda 0x1d9c1298769093e) (w 0x1c640af89b8893f 0x19b64ea86fc8c23 0x127c21286110122 0x121c46489b10e66)) (q (w 0x119403b83410cd2 0xe6c29244258ac2 0x18460068142893f 0x1b0c27f86b10afd) (w 0x164c12886c10a92 0x14d40f98201031a 0x1b7c31f866f0d36 0xf541e983d70672))) (q (q (w 0x1dbc3b687650ece 0x164a31fc4870a1e 0x1b1425f89a1020a 0x41624386750cd6) (w 0x34c0a281670201 0x1ccc37e805f0172 0x245c4d882cf0b9e 0x1ad435985830572)) (q (w 0x15642928383020a 0x4122acc56508ca 0x26c439941818302 0xb3c15886fd015e) (w 0x1acc2c182b9122e 0x18fc2ac81810d6a 0x108c21088c91052 0x30c21285650ae6))))) (q (q (q (q (w 0x26e20c0c0770806 0x1ccc4d386df02ca 0x19a43b384611362 0x187c17144258886) (w 0x60621281808ab3 0x279422188030cd9 0x60403b83410ede 0x10963fa83228303)) (q (w 0x1d9c2e7c399106d 0x14041e989ec8c3f 0x10c421684eb0102 0x1b3c35a86610d0a) (w 0x1db43b28597069e 0x187c31fc4030a96 0x1dc2ae84c11192 0x1da40c0876b0ee2))) (q (q (w 0x1dc431f80768c3f 0x73c258463f8302 0x13042b1852704a6 0x3643b388c90c7e) (w 0x187c21084791056 0x6043b580770186 0xe6433144b18ed2 0x3e44e983228c3f)) (q (w 0x125436587190c56 0x58c2cb88170d92 0x200c23c86fd059e 0x1dbc4f284430836) (w 0x106c4f2463f8682 0x1dac31f84b08cc3 0x1daa03bc0770302 0x25dc44484a30c3e)))) (q (q (q (w 0x261c235407780ee 0x13fc2bf41818b2e 0xb9a258c9d11192 0x1acc35a86210602) (w 0xbbc3b189e50962 0x15940e7897f01b2 0x157420e856304a6 0x2662173c3410736)) (q (w 0x41435a86b306ca 0x128c2ae85651192 0x4141b08438820b 0x108417383990ed6) (w 0x1574458841d0846 0x30c26585250706 0x132c3b789f100ee 0x104096407780ee))) (q (q (w 0x41600a82b68083 0x21aa173c4dd10cd 0x13842ba442189c2 0x143626e850c8873) (w 0x7822bac94910a9 0x135428241e182ee 0xe4619583908a0b 0x78a1c7c32b071d)) (q (w 0x5e413341e382ee 0x9960bc826484cf 0x14d2131c17904c5 0xcb41f9453589ae) (w 0xfbe19683ee87e7 0x77a1f8c32d07e1 0x5d40cd41df82ee 0x6660ba81988337)))))))) (q (q (q (q (q (q (q (w 0xd421a9c32906a5 0x5ec26343518652 0x13160bd84c4898f 0x17ea264c17b0991) (w 0x12bc3f545fb8952 0x18fe05989c28c3f 0x217a331c4a31341 0x5dc47a466982f2)) (q (w 0x19b6195898c8cd7 0x266a33bc4a31371 0x128c4d14685865a 0x16962d280008d63) (w 0x22d3c5a70001 0x167c000459d8b3a 0x62d080008b3f 0x5fa2d0c5e102fd))) (q (q (w 0x17940bf45e18bc6 0x5fe2f4817e8bc7 0xce22f2c6390671 0x1b542cb43398c7a) (w 0x171633c85c48b2f 0x171a2e8c6790ba1 0x18d42e945c78c6a 0x17a635d867c8ba7)) (q (w 0x17b231ac6bb0c85 0x1aec2f945ed8d76 0x167635e859c8be7 0x17922f0c6bd0bc1) (w 0x1ab433f45e58d7a 0x167e356859e8c73 0x18ea2f1c6ad0bc5 0x1a7c329463b8d5a)))) (q (q (q (w 0x634f80008c7b 0x173219cc69f0671 0x19bc32c45cd8cde 0x169633785a48c87) (w 0x17e2329c66f13dd 0x18a430745f98c52 0x169e31485a68c1f 0x1312263c32f098d)) (q (w 0xcbc26444c5865e 0x131e26984c68993 0x1322262c4d30989 0x136c26844c989a6) (w 0xb9e0e282e689a3 0x26ea314c4b30ccd 0x137c4da46598966 0x19be0d782708ccf))) (q (q (w 0xada33cc36707f9 0xbfc191467d801a 0x1404281881c8cff 0xbcc10381ee8d3f) (w 0x203c31546ad85ee 0x1ad62d2860c8d67 0x20da35dc05f11ad 0x10544be46bd8726)) (q (w 0x157c20b85628d83 0xf1c2ed812c882f 0x1b0e09687328bb7 0x169a362c39f0791) (w 0x16a2364c12f0146 0xd2c47846cb861e 0x1b3e02f88b48d9b 0x158a36ac6b3064d))))) (q (q (q (q (w 0xf7c2b047eb8982 0x20a604a813c8feb 0x1fae12983df0fd5 0x20ba42fc25312d9) (w 0x3e43b1482f84a6 0x264c19187190602 0x21ae07b873290cf 0x22c606c83df08f1)) (q (w 0x4aa47ac3670881 0xc8a493c80b0b5e 0x1acc19149498c66 0xc4443d859292db) (w 0x213243dc5670916 0x194c34d484d84a6 0x25f6100869b8a6a 0x261e2f0868d0a09))) (q (q (w 0x1cca4c6c39908f5 0xac404a80af124e 0x18ac43382b9122e 0x20da433c0d9101e) (w 0x2ec0a1499988ea 0x268605c81429337 0x50a4d1c8e90285 0x19141a949b1812a)) (q (w 0xf7c21e46458b4e 0x26e61a784ea936b 0x26ee06c825305e5 0x6324e1c00f0881) (w 0x57c45449d58ede 0x276e4a683f093af 0x26224f6c4cd0ab9 0xefc23449898712)))) (q (q (q (w 0x26fc44b88b3085a 0x63c27c49ef910a 0x27f60df850493f7 0x10f24ffc8110afe) (w 0xe0c2344a018162 0x1dc26583df0a4a 0x28160b183229407 0x14d2503c5671391)) (q (w 0xf4c4be4a098d32 0x1db42b3858f0b26 0x114c4df88a70eca 0x141c27b4a0b889e) (w 0x3a42d34a0d86b6 0x1d2c3b28a010e66 0xf7c1f683d30c82 0x282c1c4898908da))) (q (q (w 0x114c22784570dfa 0x1d943b684431192 0x164a505c80b080e 0x282c4cec567133a) (w 0x26fc43a87f3114e 0x282e243880b110a 0x1ccc072865707e1 0xf4c500846d0672)) (q (w 0x26244df83df1166 0x283e3b2876d0712 0xfc2508c4cb1419 0x262c3318a13810a) (w 0x1a0426484eb077e 0xf4c19c86530cae 0x22cc453858f0aee 0x285644289bf12aa)))))) (q (q (q (q (q (w 0x5fa50bc0b1087d 0x28440614a19861e 0x287616882b09437 0x284e3318a1308d1) (w 0x14b450d8a150ee1 0x1dcc3ba87650eda 0x113c22b86fd141e 0x285622184530892)) (q (w 0x15f42a48237064d 0x15f61df84eb09fe 0x25544598a030ee2 0x22144df898b0c66) (w 0x280e03b83df0b2e 0x280a3f1c3670fc5 0xe8432986810992 0x1dbc03b83f7068e))) (q (q (w 0x1dcc3ba87650eda 0x113c22b86fd141e 0x285422184530892 0x195c2be8a129407) (w 0x255445983d30672 0x165c44289bf0c66 0x284424f87710982 0x1dcc50a8a030676)) (q (w 0xef43b2876d141e 0x114c221877508ca 0x115c37e844f0892 0x15f650588c913ea) (w 0x132c4f84a0393ee 0x11b401283c6941f 0xf4c2f3866d0b32 0x26fc40588b30c9e)))) (q (q (q (w 0xd3c4f783e107d2 0xda450787711423 0x1db43b780c3067a 0x282c3ba874b0eca) (w 0x280c3b489ef07be 0xf4c3424a138afa 0x11b428c802b07aa 0xe244df88b30d2a)) (q (w 0x1db42968a130ee6 0x280c3b489ef0e96 0x132c3b84a138afa 0xcec1b4849f1422) (w 0x1d2c3b2876d00ee 0xf7c3ba8465077a 0xd3c2634a1193de 0x9401583c70a3a))) (q (q (w 0x194c2f386810b32 0x193c23683d507a6 0x26fc40588b30d2a 0x284c50887730712) (w 0x1da44f783e907c2 0x1d2c3b2876d1406 0x14922bec57d1416 0x121c2be49ef8996)) (q (w 0x280e05b843e8afb 0xce2505c35b09f5 0x28463b2876d07aa 0x140413f86531431) (w 0x26142bf8591037e 0x284432b83f30ace 0x1d943b6852d0922 0x26fc45387f30e96))))) (q (q (q (q (w 0x10b42188081080a 0x284e1a78885112e 0x8dc1648a190649 0x140432984bb0a92) (w 0x26142bf81bf09fe 0x284432b83f30ace 0x10140408a13074e 0x225c3f9842d0862)) (q (w 0xd3c2cb88850c66 0x15f43a587650eda 0xfca508c8c90ed2 0x284e21684310102) (w 0x30e06185070ff9 0xefc06185150ee5 0x19542638a130692 0xf5432985e70d02))) (q (q (w 0x14b43b887650eda 0xf543294a158eea 0xb34164830f02fe 0x28542b389850b22) (w 0x1db42968491091a 0x1da42be874b0eca 0x221444b8a111192 0x28564df88a70d2a)) (q (w 0x10ac23c880d10d5 0x1fcc4ff486b87be 0x9ac4ea49ff910a 0x5fc158850903e6) (w 0x6e415c89170a92 0x162c1928323046e 0x10bc04a89ff0ae2 0x1db425d83c310d6)))) (q (q (q (w 0x165c31984810e96 0x1c643b88885112e 0x1a3432a8a13092a 0x1db42f286530bce) (w 0x225c1ea876b0eea 0x21ae1d38765110a 0x245e2f2868d13fd 0x21ac248856707aa)) (q (w 0x1da42be87650eda 0x123450a8a111192 0x27564a68a1290d7 0x195c03b83690671) (w 0x1db42168a1307be 0x1da1b4c7750eca 0x28463b7834707f2 0x27f62bf89fd0b05))) (q (q (w 0xfba2f2c5e50d1a 0x1a362a8854f010e 0x285629b83970a49 0xc3c2c881ff0649) (w 0x1db425d82c902fe 0x140c28086530e96 0x1db44c285670afe 0x1fcc2cb86330eca)) (q (w 0x12444df88a7110a 0xed40364a19891a 0x1bf40b688031437 0x169c22080970012) (w 0x4ac01e8047012a 0xf5425d8641025a 0x1d2c3b2876d0ede 0x125438c848d0922))))))) (q (q (q (q (q (q (w 0x1ccc4f283d70dbe 0x11dc23c80d901ee 0x125438c848107f6 0xf5450c8916943f) (w 0x123424887650eda 0x1dac50f87750ace 0x165c2ef886b0afa 0x23d605f88f490d7)) (q (w 0x2792435c4b710d5 0x21d44ce491787f6 0x26fc40587f3114e 0x287e4358a19910a) (w 0x2842258c4b10ee1 0x30c28389ef072e 0x15bc1b440c38ffa 0x132c06184b10692))) (q (q (w 0x1dc43ba87690ed6 0x14c413f85a88187 0x164c2bf81bf0d22 0x1fcc40889ff0b1e) (w 0xda64df88a7110a 0xb342c281bd0641 0x14542c4853102fe 0x19542638a13077e)) (q (w 0x15bc32985e70d02 0x30c3b983690ae2 0x15f43a587650eda 0x165c3198a1f0ed2) (w 0x1a5444287f3112e 0x21ac1e983d5137e 0x204418d85928187 0x27521b4c9bf114e)))) (q (q (q (w 0x30c1a783690ade 0x1da42be87650eda 0x221444b8817143e 0x30e43583d307aa) (w 0x30e061886b13ed 0x164c258c871097d 0xc8c43b84be93ab 0x27fe22189e493ef)) (q (w 0x94c43382f313a5 0x1bf44ff83df0aa6 0x2214353856708ae 0x229c2c984bd05f2) (w 0x1dd42b3876b137e 0x274e4a6868c90cf 0x110c435891710cd 0x30c2be876b1192))) (q (q (w 0x15f600f81cc8187 0x219e0d7835f09f9 0x1b1a435c9c5097d 0xbfc4eb49c58842) (w 0x27fe14c843893af 0x132c4f783b1093d 0x28461b3843e893f 0xbdc17a828d04e5)) (q (w 0x28863158326943f 0x1642511c9c70b25 0x3644494a258602 0x1fa2513c4790ac2) (w 0xd3c2164a298602 0x28b62bd85929457 0x26d2101c48b0405 0xe7423d4a2f812a))))) (q (q (q (q (w 0x28ce24886409463 0xd1a51ac2b90645 0x78251bc499092e 0x28420f0c5e30bea) (w 0x2ec21f45f58176 0x153c2c385149473 0x11e423d83df0706 0x28ee24a871901ee)) (q (w 0xadc15a828b04e9 0x28fe05c81af147b 0x29061f580a30865 0x2842521c5370a49) (w 0xc041914a45817e 0x29261808324948f 0x153a525c03b00dd 0x2802526c8850d4e))) (q (q (w 0x7c06b4a4f87be 0x294618088a8803f 0x4fa515c3e71455 0x1b4c5154a5381b2) (w 0x9bc0f482f08da7 0x29560b18a509457 0x295e1db83b308ed 0x132252cc26f05e5)) (q (w 0xd40354a5b8c6e 0x297e13786c694bb 0x298626485e90b41 0x2772531c3950791) (w 0x11ac04a812701b2 0x51c4ec8407085e 0x27761b084f6824f 0x205a532c4131055)))) (q (q (q (w 0x20c2093c80b024e 0x17c3614a678726 0xf9c09346c3807a 0x29a610581ec824f) (w 0x1812535c1b31039 0xf322f0c2430bc2 0x1fe43b3460580aa 0x54c4674a6d8186)) (q (w 0x4b406e86c882a7 0x29c651b847a94df 0x29921a9c3530859 0xd5c1e44a658836) (w 0x29ce1cc883086af 0x115c21f80b50df9 0x1fec25f4a758886 0x21d4061876713ea))) (q (q (w 0xe5452149f59016 0x20ac4cc847a872b 0x21c42c94a438732 0x1abc35f899c90e3) (w 0x173c3b5499d8ce2 0x27d43b488c9024e 0x49e3ba80c30ece 0x20924fac5670b25)) (q (w 0x54c40b482586c2 0x12fa53bc0c30ece 0x232453b4807900e 0x13440618767104a) (w 0x2d421e4a77824e 0x1bf42b3854f07be 0x1a9c50c844308ae 0x23244ce4a19910a)))))) (q (q (q (q (q (w 0x1dc4261880f1432 0x1dd4093877314ee 0x140c0ca84ec824f 0x2866053812e933b) (w 0xf3a53bc2790cd1 0x17c0a24a7986b2 0x29f64b7876294f7 0x256a53fc03d079d)) (q (w 0x1544674a818762 0x1de20980769507 0x20c23f6c7ed0cf5 0xd0422e4a85873e) (w 0x14b42a44a878676 0x2a2e22188169513 0x1172546c37f08b9 0xdec4b9407780ee))) (q (q (w 0x107420989ec92e7 0x54c4b9845d00ee 0x49c06187671516 0xd54362407793f2) (w 0x269c39941278676 0x5940aa86fd0dbe 0x30c3b3881702c6 0x1de03b8a6d1192)) (q (w 0x98a0a9c3b112c9 0x73c28e46c58c16 0x232612985548dbf 0x29d24b2c2530abd) (w 0x1204521497386c2 0x1dc243876b134f 0x1da4f6c0c30ece 0x269e0618767134e)))) (q (q (q (w 0x15fc34683731299 0x26fc35786a50ace 0x20943b884c3101e 0x124424687650eda) (w 0x1da43b98077090e 0x274a4a6c0c30ece 0x26fc352856708a6 0x25344b987710986)) (q (w 0x12343b2876d0ed2 0x1d9c03b84870922 0x17924a6c7730186 0x1abc2f2c57f06e6) (w 0x30c4f5876692e7 0x179a4e9c9ed09a2 0x9c275859906e6 0x364493812d0856))) (q (q (w 0x153c04383df08f2 0x147428a85870aa2 0x1a944aa88370706 0x26fc44285af0d2a) (w 0x274c3b884c31016 0x12043a587650eda 0x121c3b58491091a 0x1dcc061876700ee)) (q (w 0x1dd44f684d1129a 0x7760ee851c8b0f 0xfd41a3805f116d 0x11ec1c984790ede) (w 0x1c642c3873301ee 0x30c3b38481092a 0x22de03b84870ed6 0x226c217809514f5))))) (q (q (q (q (w 0x1db4271856712e6 0xf7c45b87690eca 0x1dac24080f708f2 0x161c39980c30ece) (w 0x124424a87190eea 0x22de03b8487091a 0x26fc34a86a51475 0x11ec1cc87730986)) (q (w 0x120424a871901ee 0x1d9c03b84870ed6 0x12dc45b47738186 0x161c39987730ee2) (w 0x20d22c3c0770eea 0x161c061876707f6 0x1dce03b84870ed6 0x13ea41ac1af13cd))) (q (q (w 0xd1c1b285071046 0x11ec23c839307f2 0x162c51348b78ede 0x175444189730aca) (w 0xf3c4cc86c30bae 0x36427187650eda 0x22dc1b280f90ec6 0x1c642c3848d0922)) (q (w 0x1204243876b092a 0x22de061876700ee 0x1b243b080e714f9 0x1b0c0068733014e) (w 0xf3c320803d00be 0x10b404a8349069a 0x1d2c3b2876d085e 0x94c01382e88edb)))) (q (q (q (w 0xd1c32b84170002 0xd241ac80811426 0x1ccc1e7812b025a 0x3e407b86c30ec6) (w 0x1db41ef847901b2 0x16bc4ec88370726 0x1dc44d384cd1016 0x1d2c3b2876f116e)) (q (w 0x1da42a58491091a 0x30c3b385870ee6 0x121c3b584950e32 0x1dc25b80770902) (w 0x161e20984008187 0x29e2361c05511ad 0x12ec061474b80aa 0xf9c217407780ee))) (q (q (w 0x1d8e4018a168187 0x26523b6c3e70859 0x2204172476f8ace 0x1dce12982ae8ee3) (w 0xaa2440c09b1321 0x5744ea48b78c36 0x2bc0a1415d892a 0x8cc0d684cc929b)) (q (w 0x2ec0a2497383d6 0x26661eb877a9323 0x22a24d3c363087d 0xd8c3be88a5094a) (w 0x1b844cc8495079e 0x129425f49d382d6 0xf3c1b1877d114a 0x18c443a89eb892a))))))))) (q (q (q (q (q (q (q (q (w 0x5a424a871a93db 0x29424fcc3d70dc2 0x102c1404a17890e 0x41c0dc81fd0756) (w 0x2b40a142818212 0x1b8439a86ff00a2 0x51c0b2815502c6 0x1dec1eb86e08757)) (q (w 0x28ee02f80510817 0x19da521c2ff0fd1 0x12543444a518756 0xc4424a88a88d13) (w 0x18cc167899294db 0x1c6c24a84bf0cf6 0x29d60b581690dfe 0x1d8453ec0110465))) (q (q (w 0x21a2547c237047a 0x26b438d4a918d66 0x1dfc4548a93892a 0x58c2258a170602) (w 0x1df40998a3b094a 0x285e05686ff0176 0x112c24483111151 0x1dfc44681570efa)) (q (w 0x1ddc07a80fb0e36 0x2b437f80bb142e 0x22a61e7877a911b 0x223411b800500e5) (w 0x4ce3708a3b0266 0xc8a446c1cf0461 0x1bfc0a38633059e 0x1c6c3bb82ff02d6)))) (q (q (q (w 0x28ec099814302d2 0x27b43bd4a178dc2 0xb3c25f832313f2 0x51c0b586ff08ae) (w 0x5a438d877705fe 0x1b8451d81330286 0x27b607d8a170cf6 0x257c1b1847507a1)) (q (w 0x27b448d84a50efa 0x29d24f6ca3b0266 0x5ac37f814708ae 0x50c3bf84a313f3) (w 0x27b43708a3b0266 0x129446b877c8267 0x1dea4f6ca3b1236 0x22924f5c3d713d6))) (q (q (w 0x28ec1eb877b11ae 0x9f43344a178266 0x164c171823f0482 0xfa41f3830114aa) (w 0x59c3bb86ff0d62 0x4cc06c878101ea 0x19cc453867b0b62 0x19ce4f68a17097e)) (q (w 0xa242cc85bb0115 0x1ac41f483e102ba 0x174c0848031020e 0x30418884bf0cf6) (w 0x1df4339871b02e6 0x19406c874d0ef2 0xc650b89ed0266 0x28ec01888d71331))))) (q (q (q (q (w 0x27aa018c4870266 0x8c40e782e51032 0x274c11b823d0ec2 0x1ddc38d817305fe) (w 0xc43bf80fb01ee 0x4cc03280d91476 0x1c6c4eb87768063 0x50c54789ad01f6)) (q (w 0x2662083ca3b0266 0x1dfc236838307a2 0x12fc338887d020e 0x1294009813301b2) (w 0x1bfc05d877d0896 0x28ec0188143015a 0x1dfa0aec487020f 0xc4083815d1526))) (q (q (w 0x2b437f40319476 0xc40a3814302c2 0x22a2018ca3b0266 0xc40a2801307ae) (w 0x12944fc41079476 0x1b840a280bb0efa 0x28ec0188141020e 0x41e22b88168063)) (q (w 0x1522099c0830cd1 0xb3c4fb415d8a7e 0x39c2d3428988ae 0xc2c19145d381c6) (w 0xa0c2c946738592 0x168240cc30b0646 0x2922454c2390476 0x266618089139226)))) (q (q (q (w 0x274e07280e90b49 0x275e11c823b02fd 0xa3617a828d05ed 0x15724f5c5670a9d) (w 0x8ca20ec41d0826 0xc044fa49ed80a6 0x27e60f582f493ef 0xff250bc4cb0839)) (q (w 0xb3c2c14a3b8826 0x8cc486823494ab 0x21c62b38870921b 0x11a253ac063079d) (w 0xe6a43fc4bf10fe 0x2a3e29585270766 0x117e22f833d08c1 0xd1a230c7830319))) (q (q (w 0x132c50b89d106fe 0x50c007843e942f 0x24d441888be9527 0x2a5e1838714952b) (w 0xf2e1b180550795 0x8dc54cc4ff0a91 0xd1c20d84789537 0x2a7e05f88be953b)) (q (w 0x2a8649a8363117d 0xd8c49a8801117d 0x1542400c935117e 0x1abc52a4aa384ba) (w 0x153c49f84430d46 0xe4c2b3897b0ff2 0x215445f88c50792 0x1d241ef8aa1126a)))))) (q (q (q (q (q (w 0x215440083fb1186 0x2a844c04801917e 0x20064008855126a 0xd1a461c5e30c91) (w 0x24dc1c984d1141a 0x24d44008745118a 0x215445f83f507f6 0x2956008843e941b)) (q (w 0x250435c82c5116d 0x24fc04a8a9f0afe 0x2834401899f0ace 0x13fc0c78a550886) (w 0x1d2426884f709fa 0x20043a28361118a 0x21541c98937117e 0x1fdc4cf48b7926a))) (q (q (w 0xd8442a88b707f6 0x22fc49a88010e8a 0x20064008745152a 0x13f427f818f1215) (w 0x24042a744f789ee 0x22de10d851690ab 0x244a400c4a91001 0x8d411b81cf05fe)) (q (w 0x23b245fc1470466 0x2482462c147046e 0x223612e88c5111a 0x2432476c587087d) (w 0x4c00889691262 0x9c2480c8010176 0x242e2b1855d0522 0x2002489c5310b21)))) (q (q (q (w 0x200402e892f1336 0x24d61fd85629243 0xfec2ae82910ac5 0x24fe0fb88f2926f) (w 0xfec49b82710ac5 0x18842d588629283 0xfec48c888d04ba 0x248445f818f12b2)) (q (w 0x1c8407d878d01b2 0x1eac05d814501ee 0x200448f805d094a 0xebc54e488d894e) (w 0x233616088cc941b 0x1e3439081a9117d 0x36407d80f7026a 0x248448f84a71002))) (q (q (w 0x2182490c88d1236 0x223448d892100ba 0x129425387ab1002 0x24860d582b4911b) (w 0x223440080631211 0x158c35087c2952b 0x73c0f8818704e2 0x1f0a0f8c7c10efa)) (q (w 0x2314129825d0ac6 0x11d426681f10462 0x25a43df83830732 0x6a400a81ad0efa) (w 0x12944558723117e 0x24040a180f701b2 0x22340318a9501f6 0x11d44b441f19002))))) (q (q (q (q (w 0x24040f8836312be 0x22340318a9501f6 0x18c46b41f19002 0x200444684a50f72) (w 0x50a0f8c4a303e2 0x214440080bb0aea 0x257c209843e8aeb 0x17c4d046a186c6)) (q (w 0x22fe02f89a2911b 0xb944eb81d70b49 0x95431985b10642 0x13c42d6868b04b6) (w 0xadc48d45ad832e 0x892345c25304ba 0x29a429248c5921e 0x243e26089018a56))) (q (q (w 0x14ac267854109f5 0x73c0ec89750a52 0x25a625381f10ece 0xc44b4823d1189) (w 0x11d41fd8919147a 0x3400786e70882 0x3ec09c878d00a2 0xf42ba880101b2)) (q (w 0x7c43b384a50f56 0x4fc4004139894e 0x13f209cc00b0272 0x17c09c476786c2) (w 0x16b44a541399002 0x1104260834906ce 0x24f448c83fb1282 0x20022d6c2ff1236)))) (q (q (q (w 0x2452462c1390286 0x3ec45581d905fe 0x50448ac80101b2 0x5640f887691002) (w 0x15d41e883990f82 0x56609c84a5125e 0x1c8a313c4a50c4d 0x1c1c3138159135a)) (q (w 0x15d440080ad0026 0x2e43be84a50272 0x2ec46284a51002 0x14aa09cc801118a) (w 0x64c47941598732 0x189e35285528aeb 0xa92462c6030445 0x27743e8493d84ba))) (q (q (w 0xf3a4b4c4db09ba 0x134c4794435886a 0xd8427d4a69865e 0x2a7625387b0952b) (w 0x2a7e1bf837d087d 0x24ea2d6c2c10b59 0xadc15a82530572 0x1b9a49dc139028e)) (q (w 0x8dc033802f00de 0x174411182290212 0x23443118625110e 0x25d40ec8495060e) (w 0x11d41fd84cf1202 0x63c00381af12b2 0x25dc09c81471276 0x3ec3c680d903e2))))))) (q (q (q (q (q (q (w 0x51407b84a70e42 0xbe40088d7123e 0x247c09c81470b59 0x1ebc48d81f112ee) (w 0x1c843c687530f3a 0x3ec07b802f094e 0x20040a280d9123e 0xbe40080bb11ae)) (q (w 0x188435385670aa1 0x7c44bb81d905c2 0x3434540678602 0x4e4017813700ce) (w 0x19e4a584c31002 0x1a9428e88d50aa9 0x130c49185fd0d2a 0x4240e78a1e8213))) (q (q (w 0xbc09a803d1236 0x7c44bb88010272 0xad2084c91f1232 0xbd417c800d146a) (w 0x251c0848135028e 0x1554355863300ce 0x200409b89c307be 0x252c261802f0272)) (q (w 0x51c19143079232 0x160a253c2b90272 0xae422184a70b12 0x63c00782b5087e) (w 0xc1c0e782290a2e 0x18cc30186970d5e 0x155435586a90d46 0x7c44bb803d0212)))) (q (q (q (w 0x200409b89c307be 0x252c261802f0272 0x42648c8067128e 0x251c08482530d59) (w 0x4d40f8891900ce 0x143c4008139005e 0x17fc3f988cc80cf 0x246c22181099246)) (q (w 0x3400782b7087e 0xf412982f7039e 0x252c0f88977026a 0x4dc4e183fb1232) (w 0x247c01781391002 0xf4084891a860f 0x24644a581f112ee 0x200409b89c307f6))) (q (q (w 0x110c48f802f0272 0xad415c89628213 0x3c21f84430212 0x24641ef81cf001a) (w 0x200409b89c307f6 0xc1c48f802f0272 0x1afc30b85908213 0xf7c2b385530d46)) (q (w 0xbe418384cf1232 0x19c4ba810905ea 0x247c09b89c307f6 0x200409c802f026a) (w 0x974160892c80cf 0x4260f88977032e 0x422183c00d1479 0x251c183891b0ace))))) (q (q (q (q (w 0x24641ef894b00ce 0x200409b89c307f6 0x19e48f802f0272 0x426006800f09f9) (w 0xf7c253c253120d 0x10f41ad8a0c8b5b 0x21542bf45fd8882 0x13ec22184c109fe)) (q (w 0x340078a110212 0xf7c1fd89190ace 0x2a7409b81350bfa 0x4e4017891f00ce) (w 0x8f452440679002 0xbc02f8066826f 0x7c4444402f9002 0x4c27e4067805e))) (q (q (w 0x24bc49883cc83e3 0x2e40a245ff805e 0xb840c787728c2f 0x188630185b10446) (w 0xffa311c0b90569 0xf3c4974625882a 0x20040a28013005e 0xbc497880100be)) (q (w 0x4e409a85fe8d17 0x250c4cc41359002 0x4d43e081d9122a 0x3ec07b88ab0e46) (w 0x4e40a3880101b2 0xbc252885100ce 0xc0c170402f8d16 0x241e7406784aa)))) (q (q (q (w 0x8d417782b6826b 0x149c1d9852a8273 0x10c02586da8607 0x1cec01f86e68bff) (w 0x12c40645ff8bfe 0x1aa6053842e8d17 0x12fa355c03700e9 0x14e42934801892a)) (q (w 0x21564a2859690a3 0x16942fb48898602 0x1f640c648ab83be 0x234607d82f6919b) (w 0x2b446ac05d0285 0x8c4006822e922b 0x1e341eb86e29233 0x247e0f289189237))) (q (q (w 0xada491c7430319 0x1082496c1a90166 0x50a210c55f082e 0x160a497ca01019a) (w 0xd9400b4807900e 0x24ee26584fc9263 0xbc24a1c4cb09f1 0x70c11749458526)) (q (w 0x5ac32f4947838e 0x258e1a484fc9297 0x25124bac05d0289 0x140452d49458516) (w 0x24be057892e92ef 0x1c224ccc4570ded 0x2a7c2864a0188ae 0x16a434184c6941b)))))) (q (q (q (q (q (w 0x256400a88ec946b 0x11fc1d7839c94b7 0x2a8605d8974953b 0x2a82552c1a9056d) (w 0x2f446a4aa781ea 0x2aa624386b091ab 0x23b600788ed1385 0xbca555c00f0289)) (q (w 0x2ec5554aad84e6 0x2abe1eb86f29557 0x2ac63d683d70dd5 0x1c92556c8eb1559) (w 0x1eb2559c487092a 0x159c3db4ab587ae 0x2ae62b386f4956f 0x1e1255dc34f0ef5))) (q (q (w 0xe143424abd8986 0x7ac5474abf8716 0x1fd62b287f4951f 0x424560c1ad0465) (w 0x2b160cf89ec9587 0x214253ec00b14f9 0x8406841e783ce 0x29ae1d18a6a958f)) (q (w 0x1b6a564c02f1059 0xe242364acb87ae 0x2b3e07c8478959b 0x18340cd817d04c9) (w 0xb9404185a50be2 0x201430e822305c2 0x5f60ec83210c56 0x1874112802505c9)))) (q (q (q (w 0xc840be862b100a 0x121c39f417d83b2 0xdfc1bd87fc900b 0x2b4e0c7886295a3) (w 0x27c256ac1cb0569 0x1d0c1cd83410cf2 0x2a5a33cc4cb06ca 0x220c06c82e10242)) (q (w 0x82410389bf05d2 0x108c1388ad51246 0x1b041fc855d0ae6 0x222c33c8397068e) (w 0xd7c00a801313a2 0x132c3a1873706ce 0x48612981cf06ca 0x9b40f481a71245))) (q (q (w 0xff2090c4cb0242 0xd9c1af8347072e 0x1d0c0908563082e 0x214433341218996) (w 0x149c1fc855d0ae6 0x484181835f068e 0xc0c1cd84cb0e86 0x4861b284cb0242)) (q (w 0x69e26583fd13e1 0x150c136823303d9 0x14ac4f7820b0cce 0x69c26584170212) (w 0x1d0c1b389d109e6 0x199a0d3c1210996 0x108e1fc855d0ae6 0x1d0c2118a15068d))))) (q (q (q (q (w 0x48429589ef0416 0x1ba090c1a70996 0x8a411185ff046e 0x4861af8120834f) (w 0x108e29b8507068d 0x157c13681ad03d9 0x13cc2b9842289e7 0x7143a1820b1246)) (q (w 0x4843fe84cb09fa 0x108e30485a08417 0x1cec0d384ad0c01 0x141c1a38395076a) (w 0xbcc23a873f0e86 0x1ccc0f68109000e 0x27bc0e7818f0ffa 0x15cc4f882990416))) (q (q (w 0x61c27982910e86 0x6b4265812109fa 0x69e09084cb09fa 0x82e2af84170871) (w 0x69c49181e90cde 0x1ff426584fd038a 0x15043fe41a78242 0x132c0d385270242)) (q (w 0x58c15f86d48243 0x130c41086d0834f 0xa6622686fe8523 0xe5622484570e0d) (w 0x13ce382844b0f55 0x1cf22a0c3d70e75 0x2d406b45438892 0x4843a44667803a)))) (q (q (q (w 0x120423c8ab28cdf 0x504005813e8cf3 0x5540b286da8e67 0x121c1b486769043) (w 0x222e025877a86d3 0x107e20f808f08c5 0x1aa221bc4371475 0x12ac06146a98966)) (q (w 0x252e056894a8187 0x10251dc0bf1549 0x12bc4294041896a 0x214e2598a40895f) (w 0x202a50cc4b31431 0x5ec5344a418952 0x27c646389f094d3 0x1b4a4edc32d13b5))) (q (q (w 0x5dc45546d3895a 0x29b60af8a6c9157 0x15d254bc00b1385 0x135434f457582ea) (w 0x1b2625986c88d3f 0x2622255c4ab0ed9 0x58c144476d895a 0x167c2dc804e8513)) (q (w 0x16e60d48a3c809f 0x273a4c4c48108f1 0x13b24e7c7fd0996 0xf5c3904aa58986) (w 0xad256bc6d915ab 0x2bc09f4ad98016 0x2b760f6852695b7 0x23a256fc1a90c45)))))))) (q (q (q (q (q (q (q (w 0x159c3e14ae180c2 0x2b961c4851c95c7 0xf3a1ddc3bb0075 0x1b6a173c23305ce) (w 0x2dc1584ae78a82 0x2bae137842095d3 0x1f622a7c3e70a9d 0x2bbe0c68aed8ace)) (q (w 0x632578c4db0319 0xa643be4af384d2 0x8b611683cc8533 0x157257ac1eb1231) (w 0x36c2d34af787f6 0x3e423d40db81ba 0x2bee126823095f3 0xbdc17a831515e5))) (q (q (w 0x2bfe029823495fb 0xad2019c0330215 0x2bcc1584b018026 0x8d2581c0110346) (w 0x16a45194b0580c2 0x11041bd895a9467 0xd9c27d495b887a 0x2b660068ad8960f)) (q (w 0x2622157c1ab055d 0x694579498987be 0x27d2584c2b1056a 0x1fd42c94b0b938e) (w 0x101c35f87f588d6 0x12fa586c80b101e 0x2fc15a487190e2 0x2c461a7873a961f)))) (q (q (q (w 0x4863a481210e8d 0x251e4a2894715e1 0xf1a4f4c9e91351 0x632589c80b0c9e) (w 0x26c3834b158f62 0x41c3804b17814e 0x2743be4107805e 0x1c3a58bcb170dfe)) (q (w 0x63258cc1970136 0x23142cb4b1b8fa2 0xebc4ad8478918b 0xdfc3f04b1d87f6) (w 0x2a0448b437d86fa 0xfec23c895306fa 0xdfe25a85da86fb 0x24fa2edc0a70551))) (q (q (w 0x2c7e1138223004e 0x218c276856510bd 0x1fcc2d589550b02 0x18161cc860490bf) (w 0x2c8617a81cf0445 0x149a591c3970a51 0x2c0c15a45458a8a 0x6d4141817e9607)) (q (w 0xdc24d428389b2 0x1b5208cc11d0232 0x9bc2b046d58582 0x25860c38960964b) (w 0x8ca593c77108d9 0xfc39e419f833e 0x2cae017880e9653 0xa4105827714d1))))) (q (q (q (q (w 0x1fc129823b0472 0xaa443182230452 0x13043be88a1032e 0x2cbe21086c6965b) (w 0x94c13788890f1d 0x180c30d8b2d165e 0x144c260802f0b2e 0x218a596c4c30f86)) (q (w 0x14b44e44b318c36 0x19ca599c02f0a92 0x124425c869f0d66 0x1e7c2bb8b33089e) (w 0x2cce27f802f0eaa 0x2cd62c4857b12d9 0x281a597c26f165d 0x17a432984c90752))) (q (q (w 0x18cc33985a102fe 0x281e229844f0b2e 0x2cde0aa894b0e79 0x2cdc3398a33140d) (w 0x1e7c2278453072a 0x165c31987550f76 0x2cdc3834a33805e 0xbc40b882d1673)) (q (w 0x15fc2b384c89677 0x2cf62d0869f0bd2 0x2cf416485711021 0x28cc59d8491091a) (w 0x8f437488850fe6 0x1eec3cf823b0472 0x1522519c02f0eaa 0x8c41e682e70a42)))) (q (q (q (w 0x26a43c742e780b6 0x1604180856515c6 0x221431987f30646 0x554290c02f0b2e) (w 0x2cee1688adf0e7a 0x94c2b2855f15c5 0x186c3f988630b02 0x2cfe0178597110a)) (q (w 0x63459f8b3b0ef9 0x6c428181b3059a 0x29820f3c1e70f7a 0x1e3a530c5670ae2) (w 0x194a57ac30115ea 0x298259dc17f07b2 0x2d062c9859503fe 0x5fc2bd81ff0b21))) (q (q (w 0x12e432986730646 0x18cc4538b410922 0x114c2278597137e 0x1d543dd879f03ce) (w 0x28cc3b48af5005e 0xe5426087c1046e 0x1ae43198a049687 0xb340f385850e0e)) (q (w 0x79e11b8af50a06 0x28125a2c48d0ca5 0x26144bb4a05859e 0xf5431b49778b0a) (w 0xb9c2b387ab0992 0x8fc0ff86e90b22 0x12344bb82c9167a 0x229c3f98b410922)))))) (q (q (q (q (q (w 0x1e7c0f389bf110a 0x2bd401787550f76 0x1f0411b8a330ed2 0x16520f3cb430982) (w 0x1a0432984910a66 0x113c2b38a610992 0x12e42c942e788a6 0x28a2173c32505ce)) (q (w 0x7ac374878f02ca 0x1cf2299c545049a 0xae4450815515be 0x165c3198321064a) (w 0x1304299802f15ea 0x14ce0f3802f0f82 0x73c17c884715c5 0x1e3c11183210b02))) (q (q (w 0x221c31987f30efa 0x165c4428b3f1522 0x140c166802f0da2 0x1da40f384c10326) (w 0x2ccc2c041938a66 0x194c2488a070636 0xc2c1878a6102fe 0x18cc45387f305ce)) (q (w 0x1e7c2cb89bf110a 0x79c01787550f76 0x18de229844f0326 0x281a365c30b0d95) (w 0x194c2c084910636 0x88c530817f09ca 0xb9c0e7830b061e 0x113c22986370a8a)))) (q (q (q (w 0x13043aa87bb0f3e 0x221c0c981e70f82 0x229c2cb86330da2 0xbc44287f3137e) (w 0x1ba2173c5330ed2 0x15160b28707166e 0x2c8231bc325140a 0x15fc3dc84e501f2)) (q (w 0xc3c3c78a6106d2 0x1c8c31b82f90602 0x18cc3f982e714da 0x1b442cb8885110e) (w 0x1eec29987690326 0x64e0f3802f0eaa 0x51c0aa89150e79 0x1ba20f3c1630e0e))) (q (q (w 0x5540b2873d1296 0xda605982b485cf 0x1cca299c5890b01 0x184415a497781ea) (w 0x281e2b789da8c23 0x28ce2b289a915c5 0xf3a530ca5f0f1d 0x146249cc0551272)) (q (w 0xa943be4a91839e 0x1cf44bb87229643 0x2cce0a3815502be 0x297c4504b3d864e) (w 0x2cf43c74b418572 0xc0431b4b3d90d2 0xae44508a610c6f 0x15141914b43967a))))) (q (q (q (q (w 0x2cfa2a2c301140a 0x2cd43be851914d6 0x1604290844f08a6 0x1d543dd879f0b0a) (w 0x22143f986d10d2e 0x18cc19181fb0ce6 0x1a7a290c02f0b2e 0x20dc3d54a6b8922)) (q (w 0x2a2428c838307ae 0x140c2f186070486 0x24640e7852109fe 0x79c339832303f6) (w 0x1a5c3aa87bb0432 0x165c31982370da2 0x65c59f4521805e 0x1fcc2c08a330efa))) (q (q (w 0xc8a59ac02f110a 0x94c5904b3f9666 0x14640e782f1108e 0x2cfc17c8a89165a) (w 0x1da459a84ff09ca 0x1a5c2a2878f0a42 0x2d0c11b861b0da2 0x1f0c01785970c66)) (q (w 0x148626081930986 0x7fc444813305c9 0x6a411741338a22 0x7641ed82428a8b) (w 0x178c0bf86070ca6 0x157c129888903ea 0x16542b2856f0922 0x16c426081330b22)))) (q (q (q (w 0xb044df88a70b2e 0x29841648319059a 0x2d0c29082b91142 0x1e7c01785970c66) (w 0x130c3e187550f76 0xbc35941338326 0x124424686408327 0x14862b289648487)) (q (w 0x2d12303c4870f71 0x64c31b49658922 0x64443146378f1e 0xda60d7836894c3) (w 0xaf4165877d0e0e 0xc94185830f0b52 0x1d543dd8b3d0572 0x1efc31b81931666))) (q (q (w 0xaf609984c50d06 0x2c862c084530a09 0x7c60d581f11241 0x79c19182b91142) (w 0xc043df84c10ed2 0x2ce2596c1330326 0x22a43748673140a 0x1eec1808b2d047a)) (q (w 0x4cc26285e90eaa 0x2282596c193057a 0x2bd411783230356 0x19cc454876903d6) (w 0x64c596878f1666 0x1f043df87550f76 0x8dc09984c50bd2 0x3c11942bd857a))))))) (q (q (q (q (q (q (w 0x1efc26081ab09fa 0x15c451a4b2d8266 0x6b44f34a358ace 0xb9e1738a4893cf) (w 0x79c59688a10645 0x131c2f488a90ed2 0x1d543dd85670ae2 0x2282596c2370266)) (q (w 0x79c19182b9055e 0x2ce61b9857e966b 0x275c59fc96508a6 0x1d543dd879f04b2) (w 0x1a0c13b85a89687 0x2d0c3e184c70416 0x94c59a87690476 0x7fc40788890d5e))) (q (q (w 0x1eec2c885930a22 0x4cc3df84c10eaa 0xb9c596802f057a 0x1e3c1808a050e0e) (w 0xb9e01789c70326 0x24824e3c1af09f1 0x2cfc2c94b3594fa 0x275c40786af0d7e)) (q (w 0xae44508b350ed2 0x19cc1918237165a 0x1e7c0178b33064a 0x4cc3df87550f76) (w 0x7c2596c2e70326 0x2cfe09987bf0982 0x181a5a1c19b0445 0x144417a89c901f2)))) (q (q (q (w 0x165c3018b43039e 0x16842f68b3f0ed2 0x228416082cd1466 0x1eec0178b3d0572) (w 0xc4439184c10eaa 0x2cb417c830b061e 0x4cc15e819305ce 0x1efc2608ac2857b)) (q (w 0x1a4459042e78266 0x28d42d486af1022 0xb9c3b4823b101e 0xaf411b8319005e) (w 0x1eec596830b061e 0x99a099c1330eaa 0x2144ed42bd80fe 0x144607c898c85cf))) (q (q (w 0x2d0a303c03d1255 0x1c8a4c6c5a10bda 0x121c24a87b90a22 0x108c13145118902) (w 0x2b0e15c8a5e9467 0x502590c2b906d1 0x1a5c28b4b2d80ae 0x2d162d38242967f)) (q (w 0xb3418780871465 0x2cf419286730aa2 0x26fc36a862b0d4a 0x1d543dd8a4d101e) (w 0x2432519c02f0266 0x2b0c59e4b4780c2 0x203c36a862b0efa 0x2b0e31b8b33005e))))) (q (q (q (q (w 0x18dc59982d91465 0x18de5618ae30f86 0x1dce0d582b90ee5 0x28ce24385cf0f71) (w 0x184561c1a90465 0x2b0e56c8ac2967b 0x18ac19182b91142 0x18dc11b802f101e)) (q (w 0x79e0f3878f0602 0x203c35f8a2d102d 0x13ac19983509143 0x18d434e84ff0a6a) (w 0x14b445485a90a92 0x28cc2c985950ae2 0x4cc3aa87bb0f7e 0x1f0411c823b046e))) (q (q (w 0x1ba41808a83077a 0x203c35f8769047a 0x18dc0f386d1103e 0x2282199c78f005e) (w 0xc8c1ea85a90486 0xb41c743518ce6 0xccc0ec851d05ca 0x1eac32384870922)) (q (w 0xc8c1a888a91142 0x16c434b8b370ce6 0x281438385970da2 0x1d543dd879f0326) (w 0x1e3c180802f0266 0x8f437482390476 0x79e31b81e70ed2 0x203c3158b410645)))) (q (q (q (w 0xcce0f38b33005e 0xd46407862b06a1 0xe54004816d00e5 0x144402a8817079e) (w 0xc443918b33005e 0x1da411e86e903ce 0x18dc199823715ea 0x194c22788168a23)) (q (w 0x1eac1ea83d312ca 0x2ccc017879f0a22 0x2bd43b489d703ce 0x1eec31b82370f82) (w 0x1446199830b0eaa 0x1abc2c488f71511 0xa92323c02f101e 0x1da43be82530436))) (q (q (w 0x73c48c884705e2 0x186c34b86470a2e 0xc6428885970da2 0xbc099833305f2) (w 0xcce0f38637046e 0xf7c3dc8acf0e45 0x2c2c2408487092a 0x79c0178133149a)) (q (w 0x4ce19987c315c6 0x25942c081bd02fd 0x191c22986af1392 0xc3c18c8811101e) (w 0xccc57181330616 0x1eec3cf8637046e 0x1512099c02f0eaa 0x17430b41e78496)))))) (q (q (w 0x144607385988667 0x25b22a2c5e31411 0x2c8a254c4a902aa 0x105c1fe45e38a6e) (w 0x22cc3fa43fd8ac6 0xf41194417914e 0x1a7601e82308c6f 0x14423aac4c91339)) (q (w 0x2842cc451181c6 0x1df60ec88548ed3 0xc823e0c03d1051 0x15ac2a847f58c56) (w 0x20a6340817f098a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(15,65288783422205408773849233),(17,954875282531164297),(23,95),(24,12215115830),(25,386605299826214757733571640212996262854666),(32,10551893412126692425745),(39,193138595101796551330933891082),(51,1414162722278776874),(59,11677712430),(97,12618090910408166268950),(109,15089733908563597959195),(130,109413689344150),(131,837753099749113888),(132,15503999119),(140,539805937133561809179447034001),(144,1040418382992457758),(147,1053962174002225353),(153,1753174),(154,13892698249),(155,1441184319505956881),(156,56524034363536096271450254),(169,1026942225236975816),(172,1058470171944542378),(174,1053969869845168300),(190,155186539809360768382819225098628385595426),(191,14905419600110310195234),(192,423388948615282714),(201,321),(204,1324114368627277863),(205,1324114369164148775),(207,96768768680078),(211,51680737886233),(238,13355924648406880313355),(239,10994520702001000833034),(240,2150183021712667094620374800023562),(241,10994736881380184383498),(243,100617059385513),(248,1040455771086053551),(257,1020092818874275429120720756765),(261,133605830852786),(278,932356185419800747),(289,1837523629790265410),(305,11289668611578937106450),(306,11289920813158069854226),(307,11289920815357093109778),(320,25942769225122153478127861994331950864809295323162),(321,14905496164052754554914),(324,51683221012505),(326,102816485294234),(328,4243233078744483151910),(332,963870386016690230),(343,1040432681274720431),(350,11289920815357093109783),(371,282280555275775397087943393307),(372,423370803921633306),(385,129207784546474),(387,1089973376687194255),(409,100617059295386),(412,14794739153262386675778),(424,2028473716971272871733231607889952),(425,6937391252185562137352696987500616),(427,127007486197961),(436,127005942538393),(446,8966167083895043580058),(447,23879015370781403396653070),(455,12175256455500821782538),(456,12175328519691929477130),(458,14362542169),(469,12214255649),(471,120410617782426),(477,130303671894157),(485,118211393175697),(503,12470404365078758055954),(504,12470512451469814947858),(505,12470512453668838203410),(510,1094498968896454834),(515,3514715),(517,113261912653878),(523,1032515441575013017177448480794),(526,133605831155925),(527,977391082450165909),(528,133605830893746),(529,11326751249810657181730),(530,207261968826400),(538,977399330801049742),(539,119861331779735),(540,16443408564),(541,972895731106103367),(559,14564376728),(560,819754099772031030),(590,14832844956),(591,73450951463264434129682638),(595,203421664567378),(596,4026990623),(597,12618090910408166268998),(599,10551947470165694996494),(600,1715923141249400864),(610,194620672491619),(611,194621209362531),(612,194621209395299),(614,15705358563),(615,16242229475),(616,16242262243),(633,963883580156223566),(635,69823804902827260046139414),(642,1621353597059530792),(646,128108541313192),(648,14351864159359312584731),(656,133605830336563),(665,1693413390254841912),(666,1639370194860736556),(671,130307833036972),(672,113260301107217),(673,117658348101662),(674,269902968788123804504984715298),(679,13651113095330339184727),(684,423371354281492506),(698,2089335797133173826439968242941962),(702,70124486732194071539032209),(707,133055538471123),(715,3539038),(716,1751936541212688394),(717,13892903054),(718,1769950939722170378),(719,1787965338231652362),(720,14315123789751604543522),(721,2312442300355490579888528234397714),(722,1823994135250616330),(723,1842008533760098314),(724,15089887040847405711394),(725,3449143),(726,203423812575347),(727,3514655),(728,3547451),(729,750248187656471689896833310734),(732,1089973376687399062),(738,3514649),(739,3547417),(742,3318043),(743,15772377295),(744,3514653),(745,15089733922307694649371),(746,3383583),(749,11437373169657520111647),(750,963869287847886934),(751,3547423),(752,247603725700719154157431570448),(753,129207314784426),(754,930965972154960990353842864194),(755,14315123807345938333762),(756,3187043),(757,133606032556210),(758,3186983),(761,3186987),(762,127008090284191),(764,3350827),(765,1288059732078305294),(766,69823878784448976383066262),(767,927828394320977935),(768,2482270),(769,3547439),(770,129207314800785),(771,129207314800655),(772,3186995),(775,3350835),(776,828762947488833686),(777,3039543),(778,2548015),(779,100615985512590),(781,3547447),(782,3383611),(783,10551947470165694996502),(784,1072111691360620170398830813226),(785,101167352037535),(786,133055739773139),(787,1878064824006098994),(788,10551929453568162258970),(793,3547457),(794,3187015),(795,96768768655375),(796,3252579),(797,14647165200672710262850),(798,3285329),(799,12282306713),(800,15052993570294320398402),(801,3318099),(802,252563344724350999822212415498),(803,96764338610232),(806,3481935),(807,3514703),(809,14942313105852063088706),(810,3187027),(812,396364600662482975),(814,11437373169657520209951),(815,87971601760401),(816,121510465020114),(817,190221619118106),(819,7969961814928823419033),(820,282280554095039643588122443794),(821,264949393987766175309473579026),(822,247615514018881117783834509330),(823,1058472916629209118),(825,21475270688),(827,6107627552),(828,115459191160925),(830,100617260548239),(831,1441184320109936669),(834,247615514129579597174357114890),(835,11585073225236054728730),(836,423386747242807325),(837,3468343696068628963350),(838,916177787583101432530488442964),(841,3383659),(842,3416427),(843,3481963),(845,269902968788159846498022473772),(846,96768768688143),(847,259998541189180248672323338274),(848,118211795869846),(849,3383667),(850,3416435),(851,3449203),(852,12617969311018801094687),(853,7563957791726800871560),(854,1053945129088696474),(856,3394610785512663023642),(857,2629726),(858,1382641371768307722),(861,14430101663),(862,14698537165),(864,133605831188693),(865,14430101649),(866,14757656497436332810258),(867,12349530290),(868,8296213655892576140887563882840074),(869,1842027227269890082),(870,16617114724944771795730637837180223498),(871,127008023109791),(872,3473502),(873,4243215057748501389391),(874,51680737886240),(879,1630397080533745738),(921,10738720922),(933,13893181585),(938,108211921663782136047919145),(945,8412683683694915084441),(947,1040455773166624934),(948,117570471175457090184601610),(950,481935743771099215),(951,517962339686219808),(952,1562782060006162458),(953,1040432130981044275),(958,3948026603128125538351),(992,720663361888641039),(1008,1094495120471548102),(1009,127008090284185),(1010,2629919),(1011,8486484121853924925523),(1012,51681073430560),(1013,133597307232307),(1014,194067560792096),(1015,28411823012470417455759374),(1016,2629947),(1017,3449209),(1018,226503422312496),(1019,13893157015),(1020,14497276111),(1021,14430101593),(1022,1094503917638443206),(1023,118761685827727),(1024,1585318751786762269),(1025,1026940026482163865),(1026,119857371389982),(1027,4280068014049029718048),(1028,2892063),(1029,3506270),(1030,423355959239426062),(1031,3383390),(1032,63777983365176),(1033,3088695),(1034,423371354281426970),(1035,51683221241888),(1036,1711543786435682336),(1037,16309330098),(1038,2028448957264014187371642338213922),(1039,3481959),(1040,10604380193),(1041,13893157031),(1042,127008761372879),(1043,2213825487468602064910),(1044,67133518563449852033142546417290903586),(1045,1058466873409683663),(1046,51683221241881),(1047,100615380738099),(1048,127008023109834),(1049,1094495670428688586),(1050,127008761307319),(1051,1695946),(1052,129206509478030),(1053,13893157009),(1054,1058448728514674830),(1055,1058459724436398255),(1056,11142297321521979711530),(1057,101167352111254),(1058,101167352111257),(1059,1094478076094898346),(1060,13892698183),(1061,7637789803462384893968),(1062,101167351095319),(1063,108205613165563492789141574),(1064,129207784284330),(1065,12618090908207934595091),(1067,11142315338119512449038),(1068,747772004608634805139475251214),(1069,747772005199160331514836926478),(1070,127558852591791),(1071,127248408100490533333819430),(1072,968374535870169230),(1073,170427993702438),(1074,1094498968695120022),(1075,127008761258167),(1076,175925820325936),(1077,28413151358217949630693398),(1078,265743167696224287),(1079,1044962122311065775),(1080,4243174525901610647584),(1081,55314591967526261657600136),(1082,3514721),(1083,2892097),(1084,3121473),(1085,517963988148158493),(1086,3383643),(1087,28413151371729298268962848),(1088,232749654376493142173167067150),(1089,3416379),(1090,3440734),(1091,3481903),(1092,51681006338090),(1093,7600878243190485016591),(1094,113811735707807),(1095,3383607),(1096,176479401607224),(1097,1414228693312036890),(1098,199018786103370),(1099,3449175),(1100,2810143),(1101,3383639),(1102,2547999),(1103,423364756406321166),(1105,1040432131183337622),(1106,117659958714422),(1107,3416445),(1108,14315123789751940145186),(1109,19949416053143706691321866),(1110,1062978718233223343),(1111,932341340804694166),(1112,120960976576539),(1113,3416411),(1114,127008023109774),(1115,109411771653782901061181479),(1116,127006881996969),(1117,51680267993117),(1118,972895729294393494),(1119,13892845727),(1120,8633787858466026315806),(1121,12212194965348715659298),(1122,423364756406353958),(1123,16309330130),(1124,1666430276136091730),(1125,1040450274668888200),(1126,1089970077414260850),(1127,15503843470),(1128,986391134678106271),(1129,1441182670238515217),(1130,968374536943960223),(1131,14430101646),(1132,13893157039),(1133,14430101679),(1134,716158662750707862),(1135,968361341596418201),(1136,12416630957),(1137,522468138336845856),(1138,7969898772231695442056),(1139,226506375364664),(1140,13892771982),(1141,102816753819802),(1142,1089990971020722319),(1143,2213875032012842336282),(1144,247613398103517356855681761290),(1145,247607957051759260403119570954),(1146,127008023134391),(1148,1693416687716180024),(1149,6862832853051513225232),(1150,206715971100697),(1151,102816283836477),(1152,1058470170803519662),(1153,11142315338119445266446),(1154,828762947891413043),(1155,203417369329714),(1156,113810125045902),(1157,1094498968359354550),(1158,1053944579131490446),(1159,1058456975590146147),(1160,113811198918798),(1161,1711431637256339501),(1162,96218006151321),(1163,133605361385687),(1164,11812593834),(1165,113262181089338),(1166,990912328639144095),(1167,102816149790893),(1168,1040432681274695830),(1169,810742502202261534),(1170,13208332681418425950255),(1171,423355959239458838),(1172,1058466322848465038),(1173,129207314800782),(1174,100617260753049),(1175,64987511270063823201181838),(1176,8523328098446211137672),(1177,175925551824928),(1178,1094498968963571890),(1179,1094498968963571893),(1180,113811266068625),(1181,1094503917571063974),(1182,11437499272096421175334),(1183,2028404386888390116774549011972106),(1184,8966135553749580988598),(1185,1094503917638443174),(1186,102816753819818),(1187,8375664084311025746090),(1188,238048294404128),(1189,10671562897),(1190,824246703410585742),(1191,1058466323049865370),(1192,972895730905194646),(1193,1094495120404332698),(1194,3449191),(1195,118211594215574),(1196,14430126247),(1197,8412710711340798935190),(1198,118761685573782),(1199,118211594543254),(1200,12416557208),(1201,127008760971335),(1202,1824012830908153922),(1203,6789122479188201341073),(1204,125908511481958),(1205,2028404386284037923462673126932490),(1206,51681073496096),(1207,1094477526070509718),(1208,1094477526070542490),(1209,8375664079363223412878),(1210,96217939001494),(1211,102815075917981),(1212,1094495120471548054),(1213,1026938926232289433),(1214,269902968788159846498022473789),(1215,1094498968963555482),(1216,129207314800838),(1217,2842911),(1218,63228227551288),(1219,259998239548003133278107533346),(1220,120406858768467),(1221,6107578442),(1222,411078048925814595148352666896638757109794),(1223,8634067138824709456076),(1224,118208171557006),(1225,175925618802717),(1226,522465939313590304),(1227,986391685037965471),(1228,85772108242972),(1229,118208238706830),(1230,1612345298024587305),(1231,1040449725517127830),(1232,100616052662414),(1233,113810192195726),(1234,716156463458951310),(1235,118761685901462),(1236,1099011914909311159),(1237,932347937874485393),(1238,986376289995956366),(1239,824256049930616982),(1240,87971601694743),(1241,1292563883072307222),(1242,118761685434451),(1243,1585318752055197721),(1244,13208337187768711700559),(1245,103366642786331),(1246,1873549128207368224),(1247,3407966),(1248,51682952347677),(1249,118211594076303),(1250,134704402981042),(1251,127558852821175),(1252,63778922938460),(1253,1585318751988547616),(1254,109413689344166),(1255,133606435258599),(1256,15571149026),(1257,14942272563556993196059),(1258,4280068014049029750816),(1259,14905419600110645796898),(1260,3514711),(1261,282280555275775397087943393298),(1262,1044962122311327951),(1263,423369154989801494),(1264,423386197420032025),(1265,1693480468651868248),(1266,14497276114),(1267,127008761307311),(1268,73450582312183786861117594),(1269,203417369460818),(1270,96768768655505),(1271,1094504467595583690),(1272,133605831114962),(1273,118208238706833),(1274,208914927550524),(1275,208914927550523),(1276,1058449279075868826),(1277,127558852821031),(1278,13873572903073956429896),(1279,16443408573),(1280,119856968712281),(1281,972895730301067417),(1282,21475328025),(1283,289712427268374171202571796498),(1285,1044962121573015718),(1286,1049465171444301974),(1287,8966176092744169717970),(1288,127008090284182),(1289,6937420966373282454330931436748870),(1290,129207784661197),(1291,8966176092744169758924),(1292,10551929453568162258958),(1293,7564079388915934544008),(1294,824258249557745814),(1295,1089973926376063130),(1296,226503153811488),(1297,63777983397948),(1298,208914994790459),(1299,777500098112323837167787278395),(1300,51681006321696),(1301,8966176069101918019757),(1302,1711418441908846649),(1303,118761684885527),(1304,8634067138824441004186),(1306,35364843809933331624427554),(1307,1026942225773822109),(1308,118761685827743),(1309,118209782366383),(1310,1089973376687325334),(1311,1089998115900416159),(1312,3506207),(1313,423370803787333661),(1314,127008090284215),(1315,175925820325920),(1316,175925820260384),(1317,61661710828964941218824328),(1318,522480785271013458),(1319,972895727683575891),(1320,100061665755190),(1321,87971601760283),(1322,118761685827751),(1323,130306826453197),(1324,1094478076094898330),(1325,1089990971020861590),(1326,53199119357155448965939336),(1327,133603213639863),(1328,1396146124410445865),(1329,129206509478086),(1330,1058466323519676623),(1331,1040451924875927757),(1332,3652689537967054798858),(1333,259998541521257670796114231330),(1334,51682952478749),(1335,67962582286409492337299852447543697422),(1336,8412701696994047139994),(1337,1058472920723677391),(1338,113812742463647),(1339,282280554205729115229634494482),(1340,13893181582),(1341,113810125045910),(1342,11812593815),(1343,13893156879),(1344,1026942225639629000),(1345,15503843473),(1346,8634116677871190270156),(1347,14564376781),(1349,119303320600608),(1350,128107669012692),(1351,8670987648019868377263),(1352,1630397080600928330),(1353,972895727750733974),(1354,1044962121573064870),(1355,14430126223),(1356,15839133801),(1357,15838552113),(1358,1053962723422486682),(1359,128107534688406),(1360,118209245339802),(1361,13651113095330338922551),(1362,13208386729564038815782),(1363,968376735967207581),(1364,409875950105526298),(1365,118210855952538),(1366,8929070911222122463386),(1367,128652524994639),(1368,119860593033306),(1369,14631010397),(1370,119860592590865),(1371,133054732345422),(1372,133050571595792),(1373,7600878270131204579382),(1374,8486321992267675230262),(1375,247615514129579598823826194466),(1376,127005405601934),(1377,101167352119471),(1378,96768768680081),(1379,65289410570967669760229521),(1380,6174736409),(1381,86871082917918),(1382,104576031423286146071388186),(1383,990912328639144093),(1384,1094503917571219657),(1385,170435509936178),(1386,113260166873105),(1387,113260167823388),(1388,12349530255),(1389,824246703410593945),(1390,8707921672960638042284),(1391,101167352111263),(1392,13892968599),(1394,13355924648408021327914),(1395,113260302041118),(1396,968375087236792473),(1397,1094498966815842487),(1398,16242221173),(1399,1089970077414260853),(1400,124806650757288),(1401,8412557571359201657000),(1403,1099011914909573335),(1404,990912328102273181),(1405,96218677125262),(1406,68915671624569631903293594),(1407,96218677297297),(1408,109413756493990),(1409,8412557571909225906326),(1410,113811198918822),(1411,127558852731046),(1412,69823878640316744065187990),(1413,63228227584060),(1414,73448811005867911578877978),(1415,118209849516198),(1416,7600770183740147687454),(1417,423381800648753166),(1418,927840490828922958),(1419,963870386016215063),(1420,69518842685763405895426071),(1421,1035926881885814886),(1422,8966144560948835467414),(1423,411077715929231053555777641852316439298066),(1424,127005875183673),(1426,1099011913835569335),(1427,232760536037143348928926007322),(1428,7895918079570966880271),(1429,413),(1430,788217906391629969),(1431,133605830910135),(1432,238047958810662),(1434,1040432681274704047),(1436,206715971371081),(1437,2028448956054866943773335550705681),(1438,113811735838895),(1439,1914089222441812010),(1441,747804643539490373091471999016),(1442,30226576909058898680496138),(1443,1053956124741853350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf242ac0450b49 0x3ac20b48a1962e 0x10841584417890e 0x3ac44984168843) (w 0x8141088528882f 0x224e0ec82e08423 0xb94170808314ed 0x2826261855491ef)) (q (w 0x1472519c8f70645 0x29de26189bf0d2a 0x275a544c04b095d 0x159c3974ae390aa) (w 0x2c8e160871a95eb 0x160a599c6b504cd 0x1abc1918b378b16 0x24ca5a4c62b1683))) (q (q (w 0x112425f4933847a 0x167c2e480f29697 0x1726030823281e7 0x2d36194832d0865) (w 0x63c10f823300ed 0x2cca5a7c237007a 0x2b02599c1790106 0x9041934b5180c2)) (q (w 0x29c4d9862896a7 0x2d5624385929367 0x1c8229dc53b0a51 0xd3c4924b578622) (w 0x2d6e02380f296b3 0x2bfa5aec4fd0e55 0x7a429d4aff83d6 0x2d7e24a8ad68a77)))) (q (q (q (w 0xf5c37a4b4b9696 0x121c55a4b618f6e 0x121c5114ab5897e 0x79412282309447) (w 0x91644587348463 0x222e16082cf0dfd 0x1be2079c75701e5 0x2d8e2138b17013e)) (q (w 0x8ca5b2c04b025d 0x11aa0cec249033a 0x227a5b3c4070852 0x9440c6489f832e) (w 0x2d9c4934b69849e 0x10ba5b3c8171016 0x205c49389d908ce 0x231c3ec44679016))) (q (q (w 0x8f416086e096d7 0x1baa5b6c3250646 0xf043314b6f890e 0x124c247864096e3) (w 0x1e843b687a6891f 0x18544314493865a 0xb3436546158452 0x11a4042859896e7)) (q (w 0xf0602483c108da 0x21425b3c0eb16cd 0x94c2ac4b75839e 0x16bc10e84ae96ef) (w 0xc044058a29102a 0x13542bf4b7981d6 0xae415a4b7b89b2 0x2df61138327031e))))) (q (q (q (q (w 0x25b639a82c112d9 0x163c2c983a912f9 0x22cc1d1846c8b1f 0x1b24bec485137e) (w 0x6bc4984b7f806a 0x24c600c80b300aa 0x1dda5c0c2f9042d 0x23c0674b8381d6)) (q (w 0x18ec32883dc970b 0x7e169801e8c77 0x2ba2055c5bf0155 0x90a2dfc2d104d6) (w 0x17b40cd465187aa 0x14e410b4b879152 0x156210bc03503d2 0x59436c4b8984ba))) (q (q (w 0x6bc2664b8b82be 0xb042248584971b 0x2e461a784f0971f 0x248a09dc0510275) (w 0x1dea5c9c3150626 0xb042304b958582 0x290e0af8a4288c3 0x1f143ab87a11039)) (q (w 0x2e6601e8070972f 0x6325cdc3e311e1 0x65c5524b9d840a 0x2abe55787b4954b) (w 0x1cda23ec38308f9 0xfc25cfc78d0096 0x19dc3bf43f18caa 0x5540b186f89743)))) (q (q (q (w 0x112c04e84669747 0x2e9622b870488cf 0x2e941eb84570dad 0x115c3804ba7897e) (w 0x2eae24a87209753 0x25ba5d6c487174d 0x255c15a4baf8016 0x2ec620e89f092af)) (q (w 0x2eb45b78a011569 0x13d42204ab5974e 0x2ece1a08462975b 0x239a5dac0151479) (w 0xdec23148e7901e 0x2baa5dbc43d0882 0x6325dcca2b099a 0x12544cc4bbb8e52))) (q (q (w 0x2efe05c8610977b 0x197a311c1af0c45 0x2f40a1465f8172 0xfec54b4bc180a2) (w 0x85610a83ba9787 0xa0a1bec4dd06f9 0xa745b1428382ea 0x27a613489e88777)) (q (w 0x1a6a10bc24f042d 0x5ec51a469b89ae 0x151626b8544946b 0x25aa079c7a101e5) (w 0x12d4345496b82f2 0x1a2e2568b12896b 0x2d2a259c4b314dd 0x12b41e044a5894a)))))) (q (q (q (q (q (w 0x105e25184168783 0x85a537c4cb0ab9 0x12b45664217862a 0x28d626c8a34895b) (w 0x1a22251c4a31445 0xd04518468982be 0x288e54e83ff082a 0x28c605e80fb14b5)) (q (w 0x184252dc20503dd 0x2c443a24611817a 0x1e3e224878e959b 0x26d2362c0010d89) (w 0x216c3a34b118886 0x2c4e22485dc90b7 0x1d25a5c1e50319 0x58c3804b63806a))) (q (q (w 0x2f1e4f4820a978b 0x2d524d2c0571349 0x209a258c4870962 0x12a2413c1cf05f2) (w 0x12044354bc985f2 0x21ae23f847b07be 0x110c224843d0265 0x57c0aa87149797)) (q (w 0x2f3e0aa873a979b 0x11aa5e8c1550e89 0x202c20388171622 0x2b6a588c927012a) (w 0x1acc4694adb82ce 0x5e40bd855497a7 0x28261f38a0897ab 0xbdc0f584cd178d)))) (q (q (q (w 0xb345a94bc784de 0x1fa45b9832696a7 0xe1c320865313ae 0x203c31586731316) (w 0x15ec4eb8326870f 0x262c1d1858f0ca6 0x1afc31584870ce6 0x2dce229844f101e)) (q (w 0x275c2bd89650b25 0xc0451486730646 0x114c40786bf0c56 0x142c011838097af) (w 0xe060fa86688047 0x142e0b281630dad 0x2f663a384ad0e75 0x2b925edc73f100a))) (q (q (w 0x1b0424d4bdd8986 0x2f86286854897bf 0x2e6a5f1c1550e85 0xc0420b4b9b87d6) (w 0x6a45a344179106 0x8d40e38b4a968f 0x10044af4be58466 0x106406846a18d42)) (q (w 0x2f9e1ef89068833 0x2a121ddc3bb1141 0x2692450c8310762 0x3dc39949a58162) (w 0x242602f8908950b 0x1b4039820f0075 0x83e05d8a928077 0x34406b82950125))))) (q (q (q (q (w 0x25b6017896c8127 0x1b623ffc00f0ffd 0x1d1a5f4c1510292 0x2fae39f873b0eda) (w 0x2fb601780eb08d5 0x1c445f7c3010511 0x1ffc4304bf1805e 0xbc5f786f897e7)) (q (w 0x2fde180896c97eb 0x2fbe0178bef0e11 0x1baa5fcc1650dcd 0x5943794bfb82ca) (w 0x2ffe0aa873e97fb 0x276a600c1550e8d 0x53437b4c0381ca 0x301e0b18710980b))) (q (q (w 0x2f140b2894b0dc5 0xbc5bb8b0c9813 0xb043198a46961b 0x2dde017877f0b2e) (w 0x126a514c02f1451 0x2a4a605c33b067a 0x303e0b38c0d8162 0x120418082890e0a)) (q (w 0x11a2144c02f093a 0x764449851d0fd6 0x1a4c43e861d0712 0xf7c3b64469805e) (w 0x222c3598a468fd7 0x43c55046b3805e 0x245446a86b290fb 0x245243ec49d10fa)))) (q (q (q (w 0xd42449c49d02ce 0xc0436e86ed0dca 0x2c44454351805e 0x18ac06c8a47027e) (w 0xe240ec8469164e 0x2fc2234c02f0602 0x5a45e084691296 0x8f411d823906a2)) (q (w 0x120443e80771452 0xa260178289093a 0x224c40b8bd700ed 0x1e843e2875717de) (w 0xa2601784810512 0x142a1a8c0571335 0x1cca234c147181a 0x252c5f746dd828e))) (q (q (w 0x11a436e80d9161a 0xa2624083010512 0xec4292855b0209 0x10fc20a849b076e) (w 0x1aca082c0bd087a 0xa24082849d181e 0x4140a3820e820b 0x83e4c184ac820b)) (q (w 0x205c25488a71459 0x8a2144c02f137e 0x11a601781970c02 0x18061ea852f13b5) (w 0x127c26583b717bd 0x2dc4da898a893f 0x1d1c5fa8bf70712 0x3ac58646b38e76))))))) (q (q (q (q (q (q (w 0x1ace18086b310fb 0x3b42b786010b29 0x2fac58684a3114e 0x1d1c3a0854b137e) (w 0xc042138601805e 0x21f424086b3179e 0x2fb2359c4810602 0x19b23b8c0eb0ee2)) (q (w 0x262c076856f07aa 0x1cc439d8b0d0946 0x19b618087710e82 0xedc1d88529039e) (w 0x27941ef84150936 0x1ace08284810d66 0x1cfc5ff83010511 0x41608284810d66))) (q (q (w 0x3ac359c3011619 0xb8c29085928ee3 0x21f60878a928a43 0x235616181950551) (w 0x2fca3b8c7710e75 0x301243ec0bd10fa 0xc0430041498292 0x4fc06c86b28c03)) (q (w 0xa224cdc1670162 0xc044cd873b179e 0x342ad82b6936b 0x1802516ca970212) (w 0x266c300c6b301d6 0x127424089b5084e 0x302c20d8463093e 0x2fec5bb499b820a)))) (q (q (q (w 0x2c40a18a2d00a2 0x2ffc14449b582ce 0x266c18089b50e7e 0x302c24e848108c6) (w 0x294a4cdc1050836 0x1dc4359c6b302ce 0x1acc30047718f5a 0x148406c813a8c03)) (q (w 0x229c0a38bff17f6 0xc044df88171106 0x27c421b87710c02 0x118c2218427099a) (w 0x294c586413b805e 0x59c05883010902 0x2f3c20b89bc886f 0xbc24084370e76))) (q (q (w 0x33c15b88e0882f 0x174001800d03da 0x50c08889c30ab6 0x59c2928529027e) (w 0x10dc23140b18162 0x276c33641118836 0x3b426c856f07aa 0xc042a58b0d0946)) (q (w 0x44429481cf084e 0xe842218481082e 0x106c23183b1076e 0x2c45ff881681db) (w 0x1204231813b01da 0x302c24e844305b2 0x106c24d83b1076e 0x2c6017899b020a))))) (q (q (q (q (w 0x2f4430810f0285 0x4161ae897a81db 0x1db443a89b70e21 0x205a088c02f1016) (w 0x274209dc02f1402 0x4420f6c4db09ba 0x280441644178902 0x301a21bc02f0e12)) (q (w 0x120421b84170eda 0x14861268232882f 0x1c12300c2c90b41 0x1fac3ea466d9592) (w 0x2712359c7b1118e 0x1c523b8c9a904de 0x5260a486f902ae 0x4b23f5c0b71179))) (q (q (w 0x25744b7482d9732 0x1bc40cb86e0917b 0x302c20d8462918f 0x238624e81670bea) (w 0x5c24cdc26d1695 0x29f450841718fc6 0x23840b8824d136b 0x26f65d2866c936f)) (q (w 0x4420b8c8e102e1 0x5b44f289bd07be 0x12740a3848102e2 0x5b45e986ea82e3) (w 0x29643bf813b0582 0x26dc03b81710f22 0x45c0a380b10902 0x2a2c017849d021e)))) (q (q (q (w 0x43e01781470902 0x4ee1eb83510dc5 0xf4c4ed80e50959 0x1db42278453080e) (w 0x1cdc0b8c6771482 0x1204213813b06a3 0x4ee3cc87930a96 0x59439b89a50dc5)) (q (w 0x1e3409d8bc502aa 0x2cea09dc0b1021e 0xc3c120844f08a6 0xa2436a86770616) (w 0x1d4c39d877b0dce 0x238601787af0f3a 0xf5c37986ed02e1 0x5c621388e11596))) (q (q (w 0x238617a899b05e5 0x25dc2a5848102e1 0x266e24e810f0276 0x4ec4cd826f1475) (w 0x269656288e09337 0x2f6c173c44f05cd 0x20b24dbc74117d6 0x45601780d9022a)) (q (w 0x4544d282f90511 0xf5445985af136e 0x26fc40586b307a6 0xbc240854b0cee) (w 0x9340d689ec822b 0x2082416c99b0d67 0x4ec4bb882d0d66 0x2ac209dc49d021e)))))) (q (q (q (q (q (w 0x293a09dc13b0d66 0x41c40b876d0886 0x20b6017878d0f32 0x83e017820f0259) (w 0x1204213882d06a1 0x1e343cc87930a96 0x3941f843518162 0xc2c58883871152)) (q (w 0x12a436a844f08a6 0x1cec5ca877b102e 0x1ebc3ce87530f6a 0xbc03b854b084e) (w 0x26fc45989b6870f 0xbc1e983d5102e 0xf1c1ef843a87e3 0x10ee01783890eda))) (q (q (w 0x2dcc416c44f13b5 0x39421d875d0fa6 0x19342d78095025a 0x124c221837107a6) (w 0x205c368880b096a 0xbc025854b084e 0x109c1c383f10877 0x43c4bb80770a96)) (q (w 0x120424e813b06a2 0x2fc4b743f1805e 0xd441f88493835e 0x18ac40c8b9686a3) (w 0x113c22983d3114e 0x26fc407823b0472 0xbc3bf86d5102e 0x1eb43b587910926)))) (q (q (q (w 0x4ec058848106a2 0x55460487368277 0xfc64bb8bce86a3 0x266e24e810f12ed) (w 0x200c40883a1140d 0xf5404289e50886 0x1db445983df095a 0x1d0439a82c1137e)) (q (w 0x2e8c21381550e8e 0x12040f6899b005e 0x2c41a883f10a96 0x124c24e810f0276) (w 0x7b6058813b06a2 0x7b43c8897717fd 0x1274058810f0276 0x1e343b68798821f))) (q (q (w 0x67a0f6c4810277 0x45c470805d0496 0x2b121f8c0f512ee 0x23840b8826d16d2) (w 0x36417c8bc705e6 0x152c39d8b110512 0x93408a4493805e 0x109c0b8811102da)) (q (w 0x7b41f884930a96 0x2c424e849b0686 0x133436089f107be 0x7b45978481021e) (w 0x1b0405889f107be 0x2faa08ac10f099a 0xd441f8817182aa 0x120424d8343022a))))) (q (q (q (q (w 0x27c41ef849d0162 0x45608784cd0d82 0x3d446f81111379 0x2fac21d83868223) (w 0x1dc26689f107be 0x27c41ef8111005e 0x26f2088c4cd0ee2 0xf7c24088df082e)) (q (w 0x11ac06c811102e2 0x45409d89bf1166 0x2c424089f107be 0x43c26686c1093a) (w 0x14c0384111805e 0xf5c375816d049a 0x120424d84370772 0x140c1008422822b))) (q (q (w 0x16044e4859304ce 0x157c105856504ee 0x218c154825300fe 0x65c45386af0b56) (w 0x26fc40788850582 0x4543b587710efe 0x1f14360854b0902 0xbc3e487910eae)) (q (w 0x4ee07a88de822b 0x133408881150f59 0x43e24e80b1021e 0x2642088c36710b9) (w 0x224c083411581ea 0x5c605884811812 0x19042f487550d95 0x205c1e9844f0bce)))) (q (q (q (w 0x5c439b81550952 0xb04442895507aa 0x143c2a584810eee 0x1e2c3c9878d0e9e) (w 0x2c4087849f0f2e 0x1740764171805e 0x13240d984ec81db 0x15ec2f486cb064e)) (q (w 0x1a7c2c785e70c82 0x19cc1e9830f089e 0x25541ea8289102e 0x22140aa88a70c56) (w 0x3b439b89bf101e 0x120424f879702e2 0x43c287849d0a96 0x1e2c3c9878d0e9e))) (q (q (w 0x13c2076c02f0162 0x10fc0a98349121e 0xd4433b415393ca 0x302c3ca81530886) (w 0x65c154809512aa 0x22142d582c10f2e 0x2c403b810f093e 0x2c43bb802f01da)) (q (w 0x110c60489ca82a7 0x2dca0b8c02f10fa 0x2c441e9844f1806 0x5c439b8155102e) (w 0x1e2c3c9874f084e 0x1dc405887507aa 0x54c017878d0902 0x43c287849d0a96)))))))) (q (q (q (q (q (q (q (w 0x1982076c0ed0162 0x8dc48c4153882a 0xedc1d888ac82e3 0x7b40a9849a83db) (w 0x217a1a8c0ed021e 0x1c441043878582 0xfc61908323046e 0xfc415c86671115)) (q (w 0xbe4189811715e2 0x3643ff82f3022a 0x27941ef855b08d6 0x18ac4df88b30902) (w 0x2f4208bc02f101e 0x8dc46286d5032e 0xb0447384ff0a92 0x118c09d8a51005e))) (q (q (w 0x45e0a981170886 0x8a430a82530b65 0x14940e7811687e3 0xee41d8853b0a52) (w 0x12740a9849b076e 0xd4403b8c0b01da 0x45e017810f093e 0xd460cb8b190e89)) (q (w 0x118c0d185bf15e1 0x14ec05f88bd12de 0x54c24d87710762 0x45c1dcc10f1816) (w 0x118c3ff40ed81da 0x4560a9813b022a 0x1cfc5ff804b07e1 0x1dac0e78197022a)))) (q (q (q (w 0xedc1d881ed0a52 0x127c3e481530936 0x43c24e82c11816 0x1dfc05887910f5a) (w 0x1e441dc802f01da 0x1b6a058c0ed0162 0xc9a076c71502b6 0x18e434c410f82e2)) (q (w 0x45e0178180822b 0x5c601787ef0e75 0x201a076cbe901d9 0x94c4774181805e) (w 0x6ac49082b70572 0x4ae017812a83db 0x10b2097c02f025d 0xbc25f43b7805e))) (q (q (w 0x4b6017812c8773 0x11b2098c02f0261 0xbc21843f1805e 0x105e0178432882b) (w 0x11ba211c02f085d 0xbc1e3442d805e 0x10be017880c878f 0x22ea218c02f0fdd)) (q (w 0xbc40b4433805e 0x10ee0178984886f 0x2782235c02f13bd 0xbc408446d805e) (w 0x124e017859688df 0x26fa24dc02f1109 0xbc405449d805e 0x12fe01786d0893f))))) (q (q (q (q (w 0x284a174c02f05d1 0xbc49344c9805e 0x1de01780768a4b 0x22221a9c02f06a5) (w 0xbc536453b805e 0xa4601782908b2f 0x69a2d9c02f1499 0xbc4e441a7805e)) (q (w 0x18560178b0a8bd3 0x1b522acc02f0ab1 0xbc3be4639805e 0x199e01787e88cc3) (w 0x231234cc02f14ed 0xbc5b346d1805e 0x1d56017889e8dab 0x2d3a344c02f0d11))) (q (q (w 0xbc4be476b805e 0x1df601788148ee3 0x2e9a3f4c02f1699 0xbc52147ef805e) (w 0x202e0178b78900f 0x2202233c02f08cd 0xbc5c4480d805e 0x20060178800901f)) (q (w 0x239a408c02f1569 0xbc4e04815805e 0x217e0178870902f 0x12c2438c02f17a5) (w 0xbc4ea44b1805e 0x22060178b6490fb 0x21fa435c02f10d5 0x101c24f402f805e)))) (q (q (q (w 0x22164ec841490ff 0xeee58b83bb0e69 0xf3c444c0151601 0x226420b489395b2) (w 0x22b659486e8913f 0x190245dc00b11d9 0x269a228c45108aa 0x37c0964455817e)) (q (w 0x22f607c8afc81bf 0x2316202808511e1 0x23c2111c1b50445 0x24fa207c40f00f2) (w 0x89403e802b036a 0x180c097812d044e 0x15f2473c27f0bbe 0x15f60d2850905a6))) (q (q (w 0x23b607a8169027d 0xc92111c2231319 0x239e319832711ce 0x25c06280790255) (w 0x18cc3018b7c80f3 0xaec17d8320921f 0x7440eb85a502fe 0x180c11382250322)) (q (w 0x252c37a49278c66 0x1d240b1871302ca 0xf243db493f82aa 0x26162d7849e92fb) (w 0x229c24e49918262 0x46c06480749337 0x2cac3fa411b806e 0x26960ec82e88feb)))))) (q (q (q (q (q (w 0x1b2a4d3c37b1301 0x26de19383230366 0x13f24dec8b30859 0x28c415a44fd8356) (w 0x45a4dfc0bb14be 0x276425549c187ce 0x27261f3842c938b 0x1ba4c1c9830859)) (q (w 0x8b40f74215842a 0xb92102c205073e 0x12ba116c20103f2 0x28824c1c0eb1306) (w 0xfc09649cb9656 0x276e0b0887093ab 0x126a48fc247123d 0x7ac08749df8d4e))) (q (q (w 0x281e4ec841693c3 0x193c098842b078d 0x189e313849c8857 0x284e0bb817b0a39) (w 0x10b409883c5082d 0xf164a484928263 0x7600e80b310e5 0x4b2439c4870771)) (q (w 0x1a5c25f49498096 0x28b603f85a29443 0x2c12518c27b0b45 0x6f44c34a43835a) (w 0x29361298ad2930f 0x293e18a83130319 0xf9c528c3890859 0x294e3bf877b0f0e)))) (q (q (q (w 0xe3a2cac99b0b29 0x7544794a6d8746 0x16bc09682e5004e 0xb9624e8883093e) (w 0x111622284470c81 0x56e0ad82ff0ccd 0xd3c442c885093d 0x7ec14288f294ef)) (q (w 0xc9c03c80c50376 0xc042ca4079818e 0xa162b385e88377 0x2a022cac685076d) (w 0xdee1e683cf06f6 0x127a03cc0790645 0x23ce1db85e993b2 0x286228eca210a39))) (q (q (w 0x28863c48749127e 0xba2545c3ad0a89 0x14543d342e984ba 0x1f0a549c32b065e) (w 0xbec5194ab5916a 0x8e411d85111152 0x18ac0ec8857025a 0x16c42ef86031656)) (q (w 0x29c55a4a338926 0x2b1e0b68ac6956b 0x10c615f809b0861 0x2b2615f814d1019) (w 0xf1a404c8090255 0x9a41584acb8096 0x91c0c64ad385a2 0x9a40f3822f15fb))))) (q (q (q (q (w 0xc9443c8b549603 0x2c2e22586d690f3 0x225c21b89890845 0x8240f74b0d8936) (w 0x2da40374b1180de 0x2c661b08132962f 0x149a593c3110db1 0x26142574b2983d6)) (q (w 0x1b5624386d49677 0x2d2e0e188eb0319 0x208a30bc05f0c2d 0x21342ac4823802a) (w 0xc545dc484d8a4a 0x1a2457881af0e42 0x2cc15c82d1056e 0x9bc597863f14be))) (q (q (w 0x2d3e3d58449169b 0x21aa5aac3df076d 0x1eb407c89710a46 0x13ec39d84cd08ce) (w 0x25bc04a80130172 0x297c0b181a30396 0xf7c55487ac88cf 0x23ac59280d901f2)) (q (w 0x2cbc23382d7052e 0xb3c344872114be 0x11245a7870502c6 0x121c33644678f56) (w 0xfec22187ad169a 0xadc00a895914aa 0x119e233826f017e 0x19b600a801312dd)))) (q (q (q (w 0x208c15b47f78fee 0x119c3fbc26f0fee 0x21ae0068bae88cf 0x17aa554c81f097d) (w 0x25c41038b4b15e2 0x296414981c304de 0x81e13782b1056e 0xee22f5c2ed1231)) (q (w 0xd3c5aa4a598892 0xcce07d83329697 0x24d41fd8bad0999 0x21460f48850969b) (w 0x4122bec2510af9 0x53421841058676 0x7860bb81e08863 0x8a4c3c4d5130d))) (q (q (w 0xcb44624023867a 0x46e0b6811a918b 0x26da5a7c32d1735 0xcfc08249b782ea) (w 0xcfe030819e820b 0x23724bac0ad12e9 0x25421148dd81ee 0x2d96224818096ab)) (q (w 0x1cd246cc36511b1 0x8e44c34b678582 0x21de43b8a5896e7 0x18da5bcc76b0bb5) (w 0xf446b4637846e 0x2e2601e88b496fb 0x10da182c3051225 0x26c3bf491396be))))))) (q (q (q (q (q (q (w 0xb3c3804b5f8e12 0x1eb4075878c9733 0x3ac5284b9b8e76 0x7060e089ae94a3) (w 0x1dda4d7c2791665 0x21d424f4ba78582 0x2ebe1608a46975b 0x2ee618083110e39)) (q (w 0x261a5e0c4870f59 0x92c57e4bc78d3e 0x2f4e1a783b695fb 0x11fa5ebc1690cbd) (w 0x11a223fc47b0c4a 0x5441e4625807a 0x1e14053874497b7 0x108c1db86a91576))) (q (q (w 0xee255dc3b7159a 0x7d40f046518ca2 0xb8c170802b03c3 0x2f7e16786f8959b) (w 0xae41588ae9017a 0xa061b8828095d3 0x16a404581fd0215 0x22e19c86410b7a)) (q (w 0x1882085c1ef108d 0x7f611c81d105fa 0x1ca310ca350a2d 0x8cc0298147000e) (w 0x124a5f4c24d00a6 0x6b411a4bed8c36 0x2fc604a846a97df 0x12b252ec01914b9)))) (q (q (q (w 0xa540684bf390fe 0x16bc215429581ae 0x1dec02086e08857 0x149424f80a70b5e) (w 0x2fd60ec877c8083 0x26f25c1cb830efd 0xe2424e849f0856 0x824423442b8096)) (q (w 0x254c05842098426 0x2b5c2448ab08427 0xb3c37b4489886e 0xe8c1d48514937b) (w 0x6fc0da84ec97f7 0xfdc22c843c837f 0x18ac14f886888b3 0x76459586610da2))) (q (q (w 0x57c37b429f8602 0x1e6426187968def 0x2af655e87869807 0xd1a488c0631221) (w 0x103a4d3ca65134e 0x193c1e34a6586ea 0x302632684be980b 0x4b22fbc5f703c5)) (q (w 0xac4784c0b930a 0xdac1f683e515ca 0x130c25683c717f6 0x1a5c32683890eda) (w 0xfb624f8407097e 0x2e8a256caf3056d 0x10b2326c147111a 0x277c2aa48f181d6))))) (q (q (q (q (w 0x3e407689ca93bf 0x8dc15c8be511d6 0x4c1564c0d8466 0x119c23f83d105de) (w 0x6a45828061077a 0x7945708b0287a3 0xccc60681a9160a 0xf42606c0610352)) (q (w 0x5441c189cb0572 0x1f443ea87430d32 0x73c19986ef0fb2 0x6a41198237160a) (w 0x20fc268883500c2 0xcce60683bd08ce 0xe9410088c3071d 0xc34395420189ae))) (q (q (w 0x145c26984c30446 0xa40ba81b50402 0x124c30182250da2 0x6d613f84bf0d2e) (w 0xfac2d3864b14d9 0x76c17882530aaa 0x6d40bb81cf0a26 0xbe44e5849d0d4a)) (q (w 0x239a0dac32b0cce 0x1d2437a8201807e 0x6d43eb875f061b 0x6d607684930656) (w 0x2322186c7a90619 0x73c33582f107d6 0x207c2618699037e 0x6fe24e86a5097e)))) (q (q (q (w 0x124c0df82010e89 0x199c17c89cb04fe 0xe3e25f86971426 0xe3e1c789d50e71) (w 0xe3c37281bf0de1 0x9fc0998493061a 0x284c33382f91396 0x6d444a84bf0d2e)) (q (w 0x3e407d813301da 0x12fc34b846501b2 0x88c0df830c836b 0x7cc45684d7065e) (w 0x7bc11285190a3a 0x9fc17c82f5039e 0x1dc14e89cb0cce 0x1a5c50984930c06))) (q (q (w 0x185c1c18821097e 0x16bc14e81b508fe 0x1dc2688835093e 0x6d61de84670666) (w 0x86c2968a9909d9 0x20dc1c186990a2a 0x8f437a86f10986 0x1a5c40f81b5046e)) (q (w 0x1dc2688835097e 0x6d61de84670666 0x185a0dfc23d0401 0x5440df420181f6) (w 0x1f4c3ae86f30e8e 0x80424981b50f4e 0x6d62e7833300ee 0x1ab4039826916d1)))))) (q (q (q (q (q (w 0x2e8c07c801917d2 0x8040a38be3179a 0x88e0da860500aa 0x2c4209ac0550269) (w 0xbe411982f514b6 0xae44e583c5046e 0x540048013056a 0x181407c8055079e)) (q (w 0x152213fc223036a 0x14344e58237042a 0x5bc15a863f0572 0xf3c01d80150026) (w 0x154100874b0d7a 0x119c09a84d1106a 0xc44395403b877a 0x80615c8888826b))) (q (q (w 0x1814111827f0075 0x153c3dd403b836a 0x136426987c50fae 0x85622483b6836b) (w 0x2bb40b2848716c9 0x2732111c6ef0f8e 0x6a45f283cf04d2 0x112433b427f80c2)) (q (w 0x51c4468820861b 0xc3443886ea8667 0x88c13f80770666 0x224c15c83bd08ce) (w 0x23a2111c03b0266 0x72c579427f8016 0x72e26e82b5056e 0xd341d384830c75)))) (q (q (q (w 0x19341ca84ab086e 0x1c0c389849f13b2 0x1c24383870b0e1e 0xec1118065077a) (w 0x17a442484aa871f 0x7ec143869e874b 0x11bc40a84850906 0x1f7421b83c51396)) (q (w 0xb3c1d2875f0f52 0x8ec2b58b96874b 0x10341b983a703f6 0xf144e5846f102a) (w 0x4ca1e8c7cd086e 0x19341ca83d1074a 0xb3c01d822300aa 0xe3e3fb8077071e))) (q (q (w 0x1124255893f10e5 0xd2424f89d910ea 0xe961118055079e 0x2ffc224820107a1) (w 0x252c02a83cf074a 0x1dc099803b0446 0x154467838f0fee 0xd0c25642018446)) (q (w 0x2bfc582820515c2 0x8c40d48233033a 0x804111803b00aa 0x2bcc16882ac833b) (w 0x8dc3684201973a 0x6fc2494205839e 0x291c3f2861e8447 0xc8c11b8b808463))))) (q (q (q (q (w 0x286c1e5438f864e 0x6402a836312f6 0xe960a3865f17c6 0x11721e5c2d11709) (w 0x7c00b809106b2 0x2dfc0c681a3003a 0x22345e68be30796 0xccc02a8019074a)) (q (w 0x257a00fc0b3028e 0x7c32641a3817e 0xcce13783fc803f 0x8ba1acc95d0569) (w 0xe960d481e5048e 0x58c5c5894b0ded 0x1c5222ecbcd07a3 0x2ee41e244ad8c52))) (q (q (w 0x10dc2bd84a28a27 0xbd45dc4515878a 0x2794099454f85f2 0x185e2a384f88c0b) (w 0x18ee0d681090466 0x2d945dc83331645 0x11743928ab30962 0x90a258c449084e)) (q (w 0xedc431836b136e 0x19e417983df04a6 0x192e224871f0e4e 0x192c06c80fb0959) (w 0x18cc2ef861b1136 0x265435c86af05f2 0x1c6c5918b650b06 0x12c4224845d165e)))) (q (q (q (w 0x14ec5ba872c895b 0x1dc5dd84b18cc2 0x10840d4825304d6 0x2c8c05982b50c7e) (w 0x2ee44ca82b9137a 0x112422e84ad0e3a 0x6a425880768843 0x2cc31f82b51776)) (q (w 0x1c745dc82b9137a 0xdac03e8b44895b 0xedc2118a590056 0x226c43a82e305c2) (w 0x112431586310c3a 0x2c8c13584ac8963 0x1c745dc84b1148e 0x117438f87170e4e))) (q (q (w 0x15741ef855f04a6 0x2d72256c4210aca 0x2e3c0c784e70692 0x226c3f98863076e) (w 0x1124315862f111e 0x139c1b789868963 0x1fcc43183b7171e 0x19c433a861b1136)) (q (w 0xc3c2c583b90cf6 0x2c8c2588323064e 0xf7c2568b2f0e36 0x15c42af855d04a6) (w 0x1c5c22484210aca 0xb42cc442188ba 0x2acc358802f00fa 0x21944f883fb0e4a))))))))) (q (q (q (q (q (q (q (q (w 0xa9c0d980950b42 0x1c7c38b872710c6 0xc2c210813308ba 0x2cbc591871b061e) (w 0x2cdc1dc44ad9772 0x186444788750d5e 0x2cbc591845d095a 0x26dc1c344ad9772)) (q (w 0xe8434f86410936 0x116450883470e56 0x114c22780b5020a 0x1c9c39484431332) (w 0x2792258c71f0e2e 0x1fb443944e79762 0x1c941ef845d095a 0x108409984e707f6))) (q (q (w 0x12b65dc8b2f1646 0x2cca0c9c1930961 0x1ac401784ad005a 0x2cbc38d8b230326) (w 0xc041858bb9061e 0xf7c22e854b0e3e 0x139c1fd87251566 0x2acc28a84210266)) (q (w 0x139c1fd872508ba 0x1c920c9c4210266 0x110422183fb0cee 0x24002845d087e) (w 0xae415a8b228843 0x12c64b78512895b 0x142aec4ad08ba 0xf3c489461d800e)))) (q (q (q (w 0x192e39184490a42 0x24a43908aa916b1 0x192c38c86770e4a 0x138c266861d0e36) (w 0x1c8c22480030012 0x64c260842108ba 0x13fc40a461d800e 0x1874325c72b09f6)) (q (w 0x1c0028449095a 0x1621087230012 0x186c1938b791431 0x2c8a210c6330bbe) (w 0x187615c89bd06d2 0x117430e81af0961 0x156406c86788963 0x2f2c38e8bb9086e))) (q (q (w 0x64c129855b04de 0x113c2c7461d88ba 0x13b432882430aee 0x255411d86cb07aa) (w 0x272c1e288750d7e 0x1c9c24f8b2b0936 0x143c260871f0e2e 0x119c0c78193099a)) (q (w 0x187415882b90a26 0x1cac2ae81a90e32 0x1c82258c45d0962 0x25422e84b504fe) (w 0x29f411b89ca8abb 0x26f438a855d0e32 0x117425880b30172 0x73c28d872c8963))))) (q (q (q (q (w 0x11dc17883830a46 0x2acc2c682f90d26 0x6044ca86af0902 0x2c8c0c984c10b06) (w 0x146e2b085650962 0x157622184490c09 0x15744ca851b1771 0x12c459185610aca)) (q (w 0x12c459185128c0b 0x108433286a88c3b 0x1c9455986b08c9b 0x1c5432687228d27) (w 0x1c6c34980fb07f6 0xf7c06c84b11646 0x1c9455981168c9b 0x1934224813307f6))) (q (q (w 0x36430283df0c3a 0x23fc289460588ba 0x11742588b23078a 0x19e421b46058c0a) (w 0x18142ad8bcb08ba 0x2ee4477461d8326 0x10dc55980fb0e3a 0x187406c89b30e2a)) (q (w 0x11742588b230e36 0x18142ad8bcb04a6 0x2da4039461d8326 0x9b407d8ad702de) (w 0x13341cb85131006 0x11dc54b895f06ce 0x1ca42408ab30cf2 0x11742588b23000a)))) (q (q (q (w 0x18740998441087a 0x10dc0c986050ab6 0x1174302855b1796 0x2d2421b40058326) (w 0x94c153845d111e 0x2542588b230e36 0x18cc5a0416f800a 0x146a0c9c6651136)) (q (w 0xbe45dc82f30c9a 0x108c391447782de 0x254559819307f6 0x15942b083df000a) (w 0x12c45918477132a 0x18c443a83b902de 0x12c459184770646 0x266405a813282df))) (q (q (w 0x1422e816f0892 0x16045358284800b 0xc2c11b86af0c8e 0xf144e58b2b061e) (w 0x543958af5095a 0x4cc05a843f1422 0x1c5c2248999089e 0x110c002872f0e3e)) (q (w 0x4e40a2416f88ba 0x2e409cc05d0352 0x2e453d8ad48327 0x8f40a389ca88ef) (w 0x192a258c2b90db2 0x3439087230da6 0x50c446800f1176 0x5bc39782b90962)))))) (q (q (q (q (q (w 0x1b6423b80fb0e4a 0x64c38c80b91296 0x1b4c39044b1800a 0x188c391819d0e56) (w 0x3ec39284b1137e 0x1cbc4a586d908ee 0x1cba23bc16f000a 0x12c60b780050876)) (q (w 0x16e223bc477137a 0x146e00284770172 0x144c302c2b915b1 0x2e40a2813f028e) (w 0x1cb44948ad68c3b 0x26944a5800d1112 0x12b415882530202 0x1c7405c82b9137a))) (q (q (w 0x146c38c861d01b2 0x117428944ad88ee 0x11e223bc477095a 0x265c07d86a30b5a) (w 0x2ee435784811566 0x1dbc2c1818105f2 0x14397845d15ea 0x117623b8b2302de)) (q (w 0x2c8a23bc0b30b71 0x12c415c89bd108a 0x12c64878492895b 0x208c28889490e41) (w 0x124c2d781fd0b42 0x1c740598a3d093e 0x1438f87170e4e 0xae438c845d0e2a)))) (q (q (q (w 0x2c8c16682c9137a 0x208c328872083fb 0x5bc38f849f10ea 0x2c0c0f985a9056a) (w 0x7f439489bd0166 0xb3459182b9095a 0x10ec16487170e4e 0x2f340b780050e5e)) (q (w 0x2c641e7400588ba 0x1e043bc82e482df 0x9e40bb807f0542 0x1df42ac85250482) (w 0x7ce1808a29078a 0x1fe44508ad11501 0x7f605883610792 0x28fa22ec0631169))) (q (q (w 0x12b627e80130272 0xadc0e0828b1739 0x1d72115c22b15be 0x144e0bb817b15ca) (w 0x2f1a28dc4491001 0xa1c0fd840d06e6 0xf144e5846f102a 0x1d7c5d683b9074e)) (q (w 0x115c16781630f52 0xb2c4e545ad8e26 0x20421642cb8476 0x127c20380e50a4a) (w 0x192e22487c28c3b 0x1e6a326c3630f85 0x12cc519872f159e 0x196c3ef8001008a))))) (q (q (q (q (w 0x1f341f9892b0cae 0x1dd43eb87a90ebe 0x101424383df127e 0x196420a83b70146) (w 0xf3c1a489d90b5e 0x127c43a83b90902 0xfce1e7864d127e 0xfcc1e783630c95)) (q (w 0x12ce17c83c487e7 0x2a321f9c05507e5 0x7416981cd0122 0x1d41e58035119a) (w 0x16b40b68019001a 0x16b40b680c900e6 0x194c2018346803b 0xb2406789d70042))) (q (q (w 0x47417c84a90572 0x200c3e18a21003a 0x25409287d90236 0x1ea44738237096a) (w 0x3643eb875f0926 0x16bc3ba804b025a 0xf541e985ad02da 0xee424083f30f6e)) (q (w 0x7649f849f10ea 0x34c08e82b90965 0xd401188cc8043 0x1cc03a8347001e) (w 0x5b43ec80190d56 0x84011c091011e 0x21d41dc8481003a 0x239c11b84b5012a)))) (q (q (q (w 0x1f5c3af84930f52 0x1edc025812d01b2 0x16bc49f877507e6 0x762d6816d093e) (w 0x1b2c08c84030c81 0xf141ea82f907a6 0x34c01082b9146e 0x742218023158e)) (q (w 0x2542d687d902da 0x239c11d8237096a 0x1f5c3af84930f52 0x1edc025812d01b2) (w 0x16bc49f877507e6 0xc24019401d893e 0x123c4eb85b50112 0x36c2d285990c82))) (q (q (w 0x8e4565836b07a6 0x22a010c0dd00fa 0x206418885930812 0x120421b83d507a6) (w 0x1f34010838308f6 0x1f400e872f01c2 0x239c096823b01b2 0xfcc3db804b096a)) (q (w 0x16bc32788a70c56 0x127459584930ba2 0x1f5c3d4875f093e 0x16b449f80c10eea) (w 0x261c2c0401d80ca 0x1ea43af82228043 0x1bd449f87750fae 0x252c2d6401d803a))))))) (q (q (q (q (q (q (w 0x4fa011c01d0e92 0x1cbc07a8167015a 0x16b418083110f36 0x24fc333801d0e92) (w 0x1dd401186f5047a 0xf142e88280803b 0x8e24a849f102e 0x74570824d16c1)) (q (w 0x20f2019c01d14fa 0xf12005c0110016 0xb141544073857e 0x99c02386b48113) (w 0x2ad415287b704f6 0x4b4050803d0ed6 0x177c3d4875f0a4a 0x4c2045c4930c36))) (q (q (w 0x228a064c3e90146 0x291c3cd40cf8516 0xb0449f801d13c2 0x36e16083c481a7) (w 0xd643c440dd8d96 0x110c22486390f86 0x24fc01989cb0572 0xbd454887de8233)) (q (w 0x2be407c838313f2 0x10dc3e684810b1a 0x1cbc3cd81190cee 0x18ac00e83111492) (w 0xbe425f86971656 0x261a08cc93f0cce 0xefc4be411b86e6 0x207208ec3830692)))) (q (q (q (w 0x7ec1b8844f050e 0x1fcc19188150b02 0x4c6595862b0936 0x10da0e6c0530039) (w 0x5fc4b28653089e 0x2d4c11f83db07b2 0xa06595862b0ce6 0x13bc4dd808b0fb9)) (q (w 0x23b42f08749037a 0x1e6c17c81fb012a 0x291c19182a90e5e 0x1e2416088631326) (w 0x734119818f0352 0x126c4aa85ab0432 0x18ac339801d046e 0x46414086f51656))) (q (q (w 0x1d7c3d487d7127e 0x4b401388aa8117 0x2842c489bb0a32 0x1d242c088630552) (w 0x178447681bd0366 0x1e6c17c81fb0066 0x264c52383230e5e 0x1d7c06982c10fbe)) (q (w 0x7410c87d70f52 0x1a5c24d85ab0fe6 0x19cc24f85af097e 0x1bd4595862b127e) (w 0x1e240d489ec8067 0x1bd4045811d0066 0x1f5c3d4875f0502 0x46411b893f003a))))) (q (q (q (q (w 0x2cd41358afc803b 0x11344424033855e 0x15941fd8a268117 0x291c237843b127e) (w 0xc0424985b10c66 0x46605e813881a7 0x7208ec2b91669 0x12f453b41399276)) (q (w 0x120c24285e6839b 0xf0455f83c68613 0xf541e984bb0bce 0xd3c1f0849f080e) (w 0x50c04a81cc86b3 0x51c2858ba300ae 0x127c3278358839b 0x1c0c37d81cd0dfa))) (q (q (w 0x51c4f941cd8e16 0x2e8c0e6870706b3 0x27cc5d141cd8a16 0x1df21b8c1470a16) (w 0x75c0778927063a 0x25dc5e240ef8092 0x1c2c38186fb01de 0x2432077cba3028e)) (q (w 0x3d40a180111276 0x3bc37e8b2d00ae 0xd241a583d30d0a 0x2e8c0a3870b0df6) (w 0x3be1f3801d07d2 0xf1c25d802507e1 0x12f42ca434b8716 0x3bc1a583d507a6)))) (q (q (q (w 0x127c32789d9080e 0x1c2c37d86ff0926 0x734387850b0dee 0x108a077c3710e0e) (w 0x25424f89d9097a 0x51c4f9813f0e0e 0x2d5438341cd9746 0x276425c89f30286)) (q (w 0x51c5d1849f022e 0x2e8c0e680d900a2 0x142c5d1865f01de 0x1644d140ef828e) (w 0x142c5d180ef0e0a 0x86c1704059828e 0x6ea077c25d127a 0x2a1438441cd8a5a))) (q (q (w 0x2e8c37b814700b2 0xd2e49a801c80b3 0x97417488b10c4d 0xf0650b891685d3) (w 0x105c1f3844d0e11 0x158c00e43db882a 0xfa64b582e087c3 0x302a1f9cbcb0771)) (q (w 0x202c3c644038096 0x6ea204c4030f5a 0x21a439b41bb8976 0x12e60ff85448907) (w 0x53636d814d0dad 0x5340b081510df1 0x5462b385b2829b 0xc04171416187ce)))))) (q (q (q (q (q (w 0xe2c21644bd81d6 0x394064438b81d2 0x14661898af08193 0x14b6507857314dd) (w 0x60655b8bc10301 0x9d21fdc3fb0039 0x9ac00e42758a96 0x9b6136801c84d7)) (q (w 0x722afc55f0039 0x132c00e45618ac2 0x13462a584d08997 0x722adc55b0039) (w 0x152c13945578aae 0x10062a5840084e7 0x721fbc3f70039 0x152c1ff43f987f2))) (q (q (w 0x9be137801c87ff 0x133a2b1c9530039 0x25fc00e44cf8a96 0x16364f8801c8ae7) (w 0x722d6c96f0039 0x1b0400e45b58ffa 0x192e4f7801c8ba3 0x28fa326c7e10039)) (q (w 0x297c00e465b8a96 0x107620e801c8cf3 0x72342c9410039 0x152c51e4693926e) (w 0xc1e2a583068d33 0x2ab2354ca170039 0x152c55c46ab8a96 0x82e105801c8d6b)))) (q (q (q (w 0x7235cc9cf0039 0x2bdc00e46c1922e 0x1bd62a58aee8daf 0x7237bc9a90039) (w 0x2c9400e46fd908e 0x1c4e485801c8e0f 0x7238bc9e90039 0x25e400e47199456)) (q (w 0xdf61be801c8e47 0x72393cb1d0039 0xff400e472b95d6 0x16fe2df801c87fb) (w 0x2ed2397ca6f0039 0x152c45d47498a96 0x1a862a586a08e97 0x723afcb2f0039))) (q (q (w 0x20cc00e40b18162 0x1dd6470801c8ed7 0x2ada1c3c3870039 0x25c400e47898a96) (w 0x1ea62a58a228f37 0x723dbc9430039 0x81c00e446788ce 0x1eee2a58a1e840f)) (q (w 0x722c3c54b0b0d 0x21ac00e47c3969a 0x1f5e40d801c8f9b 0x11fa336c66d0039) (w 0x84c00e447f8a96 0x42e085801c8427 0x72104c2090039 0x152c0da41fd83fa))))) (q (q (q (q (w 0x16e62a585b8836b 0x11da256c54b0959 0x116400e44778a96 0x139e273801c88b3) (w 0x72199c3330039 0xcc00e47d99786 0xf061e0801c8067 0x60200ec52d0039)) (q (w 0x51c21b41818a96 0x17405d81430886 0x2a9c559801514aa 0x1572296caa101f6) (w 0x8dc31c454b87be 0xc429682330fbb 0x17405d8143028e 0x122c5f941198232))) (q (q (w 0x14b61fd8a9c8917 0x272a3efc2c11029 0x130c59f47e19116 0x2cc424947ed897e) (w 0x1ff612e846a8fef 0x52e0a580310e69 0x2eca40dc3611075 0x52c40b481d8676)) (q (w 0x10ea0a5c71b0886 0x17a406148239116 0x208e22188228187 0x5543338a9b0afd) (w 0x47c35782f90ace 0x29c41d983b51656 0x1e0c401845b0932 0x208c0a580f90886)))) (q (q (q (w 0x2b3c20983fe88b7 0x52c22184370902 0x27221ffc45b02aa 0x3a409684138052) (w 0x10dc1b583090b32 0x101c2d780c30146 0x55433b445b893e 0xffc3bf87350886)) (q (w 0x7fc2d443ff8e6a 0xc0451482430b22 0x1e0416482cd0af2 0x1afc3bb87790e9a) (w 0xdcc22184371656 0x15e42b3857e8af3 0x1abc3158777148e 0x1cd40aa84431656))) (q (q (w 0xa4c16a43ff87fe 0xb5612985608527 0xf122bcc88b00f1 0x1ddc1d588338602) (w 0xe7e1cf88369077 0x160241bc15f0e39 0xa92212c2c1084a 0x93c5b141998332)) (q (w 0x20fe0b18058849f 0x3d4422c94b1715 0x1b82423c147027e 0x21263c183d7162e) (w 0x36439a88091001 0x2b3c23c891d0e36 0xfec22080950756 0x1936342864d0886)))))))) (q (q (q (q (q (q (q (w 0x17462e883fb0b19 0xd1c3bd83b51091 0xd741b18009083a 0x1dac32687d90d82) (w 0x10763c186930ba2 0xd9c22080b508c5 0xcec1a08397099a 0xfec360876b083a)) (q (w 0x132c467898e8ba3 0x175433888008c9b 0x2c3bd87611102 0x25432684cd0732) (w 0x1f643b5841d0756 0x1cd4567871b0886 0x1b042e883fb123a 0x1d84122837e8c9b))) (q (q (w 0xd243bd898f107a 0x1744326844112be 0xe0c1d5891d0e6a 0x1f6423c80d90ed6) (w 0x34a1bfc3fb12b2 0x13341cb88031116 0xfec3c1844106ce 0x1b04221876b083a)) (q (w 0x1cd2069c37f0eee 0x2541d580bb0a4a 0xfec23c80d901a6 0xb562b282d481a7) (w 0x4ac09780250af1 0x1c9c40180950dfe 0x1d343c084730762 0x171c2ef86330ef2)))) (q (q (q (w 0xeac3c183b90cf6 0x1cd406984810886 0x14843b0437f8062 0x1f644ac86e1048a) (w 0x84c06c83d7025a 0x1dec018873506fe 0xee433d85df07f6 0x34c24084430756)) (q (w 0x1e0c3ec837a8427 0x34e360821301a6 0x11c26488990259 0x179c2e985a70caa) (w 0x1234109c0a30c82 0x1e0452c83d5074e 0x11941d587790e9a 0x1ae21bdc0d30266))) (q (q (w 0x1cbc2b2857f09fe 0x226c3f983b707be 0x22941bd86710cea 0x84a1bdc0d30266) (w 0x1e0445283d507a6 0x11941d587790e9a 0x2f4a109c0d30266 0x22941098a59080a)) (q (w 0x276406981330756 0x291a109c49f10ea 0x84c3c2437f8572 0x1c4a109c77706f6) (w 0x2854283834707f2 0xd3c3c284cb0b6a 0x4cc3c182130692 0x1a3c4fe421381a6))))) (q (q (q (q (w 0x12343f985e486f7 0x159c21b849b074e 0xeac3bc878109c6 0x10342d943b18886) (w 0xd3427543e387c6 0xc14131440d86e6 0x15fc13c83eb0d3e 0x10ec30685b30aa2)) (q (w 0xf8c20686530ace 0x1d343c08785157a 0xeac21b83a70ef2 0x1a9c4aa87f30886) (w 0x1e1c24e88a70936 0x12342b385e487c7 0xe9c22187790f02 0xd4e1f38352881b))) (q (q (w 0x1e044b2856706f5 0x110c5d0437b8ef2 0x200c411441d8756 0x269c1f144738f06) (w 0xf5c3bd83e38762 0x117c1ff816d0dc2 0x52c3c184730266 0x1e0c1f143ff883a)) (q (w 0x2d2c23c43e3883a 0xf8c3bd83b10f0a 0x12043c188030266 0x225c1d58443086e) (w 0xffc0a580f70936 0x10320a5c823083a 0xce432b868d0986 0x1e043f9857f06e6)))) (q (q (q (w 0x126c35387790742 0x19dc2b38437091a 0x2a1c21383ab0886 0x28543c343b18296) (w 0x195c34684c10762 0x1a9c2bf83730672 0x126c3bf848d0fe6 0x159c2138677086e)) (q (w 0x1de43c08443150e 0x52e0a583a10756 0x189a162c2c50875 0x30c2b3843b0542) (w 0xe8637f870907ce 0x13421d8c1eb09a1 0x1745f743e3907a 0x56e11e815a87ff))) (q (q (w 0xffa206c095121d 0xb04191441d83d6 0x11ce503849e88bf 0xec652183b113cd) (w 0x199c44580ad108d 0xbe456082370fea 0x131408a85348af3 0x14d64b18884822b)) (q (w 0x94c4cb896307b5 0x222c29a829908d6 0x2b4099849b112e 0x294a056c41d09a2) (w 0x36407d81470c72 0x127445981450286 0xf6c04a80ac87b7 0x8cc11b841d0266)))))) (q (q (q (q (q (w 0x1741d88579035a 0x6ac1f184ac815b 0x2b603b805d015a 0x117a1d4c3a90d3d) (w 0x140c2c043b190ee 0xf8e129855e87b7 0x136c02589fb044d 0x65c3fb441d89ba)) (q (w 0x136c03b89d11636 0x6240c5818509ba 0x237438644ad8f06 0x197404a809f0e86) (w 0x1a243948bed054e 0x1f5c12984611626 0x62c0c486d70bba 0x138437b8783030a))) (q (q (w 0xc6c30a453589b6 0x1574240843b086e 0x1f5429382ef08f2 0x241c2a883df0986) (w 0x137c26d849b0d4e 0x6140c4818b0dea 0x271c3e8455d84a6 0x14d426e84db0aba)) (q (w 0x2dc20a85dc8abb 0xb3c158870d012a 0x62c0c2843b0572 0x15e624d88970312) (w 0x2c4c22b87eb0e19 0x6140c585790886 0x10fc58945798312 0xb5c21d80b30886)))) (q (q (q (w 0x15e41a486c70572 0x15740c481850316 0x191c3f6455d8a6a 0x73c1878237130e) (w 0x43c19186731396 0x114c2c0811917c6 0x10ec3f9862b1626 0x6143ac849b1656)) (q (w 0x1f5429a81890316 0x1bd426f84db1652 0x6140c584610a6a 0x15222bcc1890aba) (w 0xa443ea8527040a 0xaa404a843f0692 0x65c2d584431626 0x274458d849b0876))) (q (q (w 0x136c230857900ee 0x15743c184df09ba 0x62c0c481850a6a 0x1bbc0b289ca840b) (w 0x13742a48237049a 0x61414e846109be 0x1ef229ac1890316 0xae40b081a9161e)) (q (w 0x10ec2a585b28abb 0x62c0c281890dea 0x21bc58d84c30aba 0x2ca43ea85350f06) (w 0x61426f84dd09b6 0x8143e3818b0312 0x261c20e89228a6b 0x1ca42c087b10276))))) (q (q (q (q (w 0xc2c3f9870d12d2 0x2c4c2298311061e 0x185424d860308ae 0x6143ac84930876) (w 0x1f4424381890316 0xea42c0441d80ee 0x113c187830b0fe6 0x10ec30a82850936)) (q (w 0x1e8c3ac86f5083a 0x61410287c7090e 0xea629a818b0312 0x2cc18d887507e5) (w 0x10042438615093e 0xd1423082cf0e1a 0x1f1c0c4818b030a 0x1ec21a2c2050752))) (q (q (w 0x2ca43ea876d073e 0x1bdc12983df095a 0x121c1a287d716d6 0x138426d82050f8e) (w 0x2922102c4df0686 0x8d411b805d17c6 0x14ec31581cf045e 0x6a410287951656)) (q (w 0x62c3eb825304e2 0x24b43c14271840a 0x120429d82e904a6 0x1c3425187c70c2a) (w 0xc04595862b140a 0x263c5a3878285d3 0x16cc2a883df04ba 0x73c29387d50986)))) (q (q (q (w 0x120435387c705d2 0x1bd430a849b0946 0x137c1a184db04e2 0x61410287950602) (w 0x11f2138c18b0312 0x16cc28e87c707be 0x185426184a30902 0x94c06c855f0dea)) (q (w 0x1f5433081d917ea 0x136c138807715ba 0x1e5418084df09c2 0x62c0c48185040a) (w 0x6144e887d0830b 0x16e20c2c4db09ba 0x10040584189817e 0x62e2b385808163))) (q (q (w 0x2c61a084990161 0xe8416283ab1741 0x9c60c28346840b 0x25ea174c1851005) (w 0x6140c64341830a 0xd0e0c28762831b 0x1aa21a2c1850bf9 0x6145794347830a)) (q (w 0xe860c2895a873f 0x1c9a1d4c1851611 0x61453843f3830a 0x10760c287748803) (w 0x22f2230c18516d1 0x614527447d830a 0x136e0c28b9c895b 0x2bf226ec1851601))))))) (q (q (q (q (w 0x6140fe44df830a 0x8ae0c2822a83fb 0xf02100c1850401 0x61400e43c1830a) (w 0xce0c28032803b 0x31a044c09f0111 0x6161d380c514ca 0x22d2151c2a31395)) (q (w 0xcbc4f544e18fb2 0x76428e4527865a 0x1e2c197832b00ee 0x73c34e83c68a6b) (w 0xca424f851d0c9e 0x18e22a5c32f0656 0x127c32783c700d2 0x934372832b0652))) (q (q (w 0x26c2034c54b046e 0xb0431c82a9028e 0x1ce401e821d0442 0x193c30d8acb078e) (w 0xca424f84930a3a 0x1a403b832f0656 0x8543cf40698f3a 0x186c431818f152a)) (q (w 0xca424f849313b2 0x137c5a84221865a 0x13fc29983208a97 0x2a4c16082210436) (w 0x1abc30d869510c6 0x124c24e851d0c56 0x143c197832b1656 0x1e7a110c07700d2)))) (q (q (q (w 0x152c11043218ff2 0x886034825304da 0x1ce41608bc905e1 0xcac197851d039e) (w 0x152e4c587a08a67 0x14740e7853311a2 0x884196832f0656 0x110c22483208443)) (q (w 0x149c35186af0b06 0x88403482c10ace 0x143c0d6890c8443 0x1a4110853500c6) (w 0x18a416d83228643 0x186c160865d02aa 0x1fa433286330bbe 0x1e2c1908739014e))) (q (q (w 0x260c3d042db8442 0xf3c0aa8a67007a 0xd84196832b05d2 0x1fcc2c243218ff2) (w 0x95411f85d9130e 0x2b2421885fb0dca 0xcc43a8803d00b6 0x1fe4221853509c6)) (q (w 0x1e7c1908703057e 0x1a4110878b05b6 0xb6c3cf8361079e 0x117439c405b80d2) (w 0x14d416d879f00b6 0x1b9202dc0690442 0x3024565406987ae 0x443))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134346),(2,1277980),(5,129205167054999),(14,1058472920119418994),(15,13893034017),(16,7626473243892407271177770934566946),(17,247607957346929680281940238362),(23,3394610785512663367712),(24,12215115830),(25,1040432681274695794),(29,986405980031377591),(32,62266394973562410019053594),(39,193138595101796551330933891082),(44,10200817688),(45,127000774205495),(51,1414162722278776874),(52,9664323651),(57,32989040082969),(59,1425454),(60,29233222134314316329596796922178171858345584148490),(68,1396163716931960857),(69,47833453633558),(73,65289816399338940839149704),(85,14462634693044667080722),(86,8523359635189078581294),(88,8154429270511809306781),(97,517963990832963606),(100,856757880895007686586643243027),(103,8523229028602338467990),(105,986406528108871734),(109,4026982432),(110,15089887042496404668448),(111,10551803340134145040398),(118,86871888756769),(119,6369444173129812637842476311650351),(121,65889777844154731103141898),(130,14430052505),(131,837753099749113888),(132,15503999119),(133,70729097265501268822294642),(135,1441248099434954784),(136,127558852731055),(138,4021867645710920941612),(139,50583642456090),(140,118210050777247),(141,3874275651231588646946),(142,1040432131049119801),(144,1040418382992457758),(147,1053962174002225353),(149,1288047087694594070),(150,1288047087694594062),(151,1288047087694561294),(152,2109618209759656595269697791082528),(153,1753174),(154,126454307012669),(155,1441184319505956881),(156,1058472919313989746),(157,968376734893449369),(164,86871888822305),(165,119309226369078),(166,86871620321313),(168,7718322258),(169,14832820437),(172,1058470171944542378),(173,32438747373585),(174,1053969869845168300),(176,63228496011351),(183,127007485706326),(184,510079051633395754579089604622),(190,155186539809360768382819225098628385595426),(191,14905419600110310195234),(192,65894057745517999250931744),(194,3122240456195116081670165679185335892534542346),(196,968376186748395635),(197,206715904393272),(198,12081004712),(201,102816619552927),(204,767611684168065468537604784168),(205,1324114369164148775),(206,117661637238967),(207,96768768680078),(209,118211594543287),(211,3691380761),(218,1666451723256750181),(221,7248240673),(223,1072086299601811589398001868817),(224,100617193595030),(229,8597025012095827361942),(230,15905554491),(238,13355924648406880313355),(239,10994520702001000833034),(240,262473513392673069347169959946),(241,10994736881380184383498),(243,100617059385513),(246,571983612963129055019895357466),(248,1040455771086053551),(249,55010072661427373574668305),(254,1040453024588947570),(256,3793263735438554786575352534868118),(257,1020092818874275429120720756765),(258,8043600154840147886167),(259,842273745968218226),(260,842273747243212914),(261,124256894992498),(263,264946977058585738679398121486),(264,129206173704365),(265,4766908530817115286564888622915607),(266,188022327492678),(267,1058448728380383377),(272,355825057190502431),(273,30225580672271335360290833),(277,6752305564330484818070),(278,1414190210337841178),(280,3357573164581626568726),(289,1837523629790265410),(290,7600878300365559554063),(295,779210707002597512),(305,11289668611578937106450),(306,11289920813158069854226),(307,11289920815357093109778),(309,100617462112370),(310,102816485367922),(311,102816619585650),(312,14228750536),(313,100067639189619),(314,102266662445171),(319,1695895),(320,3689646079257633619985),(321,1819518574713471015),(322,7718404188),(324,50581561671711),(326,102816485294234),(328,517972787932479526),(329,103916265455784),(330,7969808679346279465096),(332,963870386016690230),(335,481917599413043247),(337,247724370401951767),(343,1040432681274720431),(350,11289920815357093109783),(354,63227824627737),(357,25841274978329),(362,115456573587507),(370,1193225992035504769351963476334033625973735442),(371,282280555386464868729455443995),(372,119311441690777),(385,129207784546474),(386,1711431637256331309),(387,837770146072354931),(388,14315123812294747291714),(390,6107619360),(409,8338910223695779127410),(412,14794739153262386675778),(415,113811266068649),(416,118211191816345),(417,968386083359547545),(418,8523382168583801094294),(419,1058472920589369458),(421,1017933926738837618),(424,69519064483545852848431127),(425,6937391256114866212516770131591240),(427,127007486197961),(428,118208171483169),(436,127005942538393),(440,14429650977),(445,930985919910608987599976071222),(446,1049459124130234482),(447,175934276067360),(448,2312442299146564760276648040136722),(451,15532671977602480005158),(453,12765556771658379026443),(455,96722773211589328304013344),(456,12175328519691929477130),(458,14362542169),(463,842273747646120104),(464,995413729243398294),(466,102816619552941),(468,8523238036351483216022),(469,12214255649),(471,120410617782426),(472,414378998500876320),(475,1540279456911474758),(476,193520221224992),(477,963870386419859479),(480,8671010166568365162610),(482,4026990624),(483,1504245711217672206),(485,55315034689386229911437448),(488,10671587361),(493,1693417238478389289),(496,124258908258418),(497,134155586125875),(500,52174227238944534428444760434744295434),(502,19109822912281631034617071769791774734),(503,12470404365078758055954),(504,1558296054712582170),(505,986406526230118514),(507,118211795902578),(508,120410819158130),(509,120410953375858),(510,1017933376915914866),(511,127005338452127),(512,986399382491603098),(513,355810211233259546),(515,3514715),(516,65894058065251029718655002),(517,113261912653878),(518,130872971697813208642543630),(519,2028471240184721324206693776793610),(521,104576326557677773400432651),(522,1540279456911376406),(523,1540278906820018198),(524,65289853522512868277403784),(526,6936818041063652671602),(527,977391082450165909),(528,15975272211790069760031),(529,1540279456911474710),(530,522474735406604320),(533,32342123373969347006685210),(534,1558295504352788506),(535,17594266599438),(537,3221487645),(538,977399330801049742),(539,6174736416),(540,16443408564),(541,7718240312),(546,15052993573043837698114),(552,15052993573043099418649),(554,118761685901495),(556,968391028141899890),(557,19109680905700217568058613775313666079),(559,175925887426592),(560,12081045649),(563,102816619053134),(564,463901001343385614),(565,30790016974870),(566,47832447205401),(567,7785349176),(569,47834259308566),(571,837770147750158451),(574,8080516178031825715357),(575,986405979695562867),(577,11806753963569981030430),(580,8043708243432174190624),(581,481935193209544730),(583,15052993575241854238749),(585,432),(589,420),(590,416),(591,428),(593,7785373756),(594,12987435655186334015520),(595,203421664567378),(596,4026990623),(597,12618090910408166268998),(598,103916399558813),(599,10551947470165694996494),(600,6752183897313234911246),(601,12684034080),(602,355810211233259542),(604,32947139636544433706827810),(606,1414180314733232159),(607,424),(610,194620672491619),(611,194621209362531),(612,846853145309220565352855535686),(613,129208120270962),(614,15705358563),(615,15436898419),(616,15705333875),(621,98967926169768),(622,6899906540717217235110),(623,12081045679),(624,1040451924875927666),(627,124259244064882),(633,963883580156223566),(635,69823804902827260046139414),(638,1040455772025577647),(642,1621353597059530792),(645,10201727009),(646,128108541313192),(648,14351864159359312584731),(649,1630431714076123171),(650,50583642275872),(652,8375673092609590755485),(653,193519885221917),(654,58830449360938),(656,96218408689806),(658,17594266632214),(662,8634062633025789968498),(669,3959832618),(671,130307833036972),(672,113260301107217),(673,117658348101662),(674,32947139636544433371283490),(677,119852270960707),(679,93468958605373),(683,134705409843314),(684,32989308665882),(685,124808731189362),(687,134155586650226),(688,134154512908402),(689,986406529451376754),(697,1017933926604423282),(698,2089335797133173826439968242941962),(702,1040432130579177617),(707,119861331779699),(710,124259042738290),(711,940869492616817987341735493698),(714,56826525286097205461726660409856114698),(715,5905973277),(716,1751936541212688394),(717,13892903054),(718,1769950939722170378),(719,1787965338231652362),(720,14315123789751604543522),(721,2312442300355490579888528234397714),(722,1823994135250616330),(723,1842008533760098314),(724,15089887040847405711394),(725,3449143),(726,842273746773524594),(727,3514655),(728,3547451),(729,63779392733266),(730,1058473471284658290),(735,968374537346556018),(738,3514649),(739,3547417),(740,113811266068646),(742,3318043),(743,15772377295),(745,15089733922307694649371),(746,3383583),(749,11437373169657520111647),(751,3547423),(752,247603725700719154157431570448),(753,129207314784426),(755,14315123807345938333762),(756,343),(757,851283145722814619),(758,3186983),(761,3186987),(762,127008090284191),(763,14905446625006609326090),(764,3350827),(767,927828394320977935),(768,14315123792500383612962),(769,3547439),(770,12282093625),(771,129207314800655),(772,3186995),(775,3350835),(776,968375087236645023),(777,3039543),(778,7718273084),(779,127008761061542),(781,3547447),(782,409868250168680467),(783,10551947470165694996502),(784,896303953507817708089764036648),(785,127005942538399),(786,644071375254183978),(787,63779392602162),(788,10551929453568162258970),(793,3547457),(794,3187015),(795,96218407903247),(796,3691380768),(797,15503999151),(798,3285329),(799,12282306713),(800,15052993570294320398402),(801,3318099),(802,252563344724350999822212415498),(805,1062978720179503218),(807,3514703),(808,123323420558928413895180320),(810,3187027),(812,396364600662482975),(813,1040433780786192499),(814,11437373169657520209951),(815,100616052662417),(816,481918149437308975),(817,190221619118106),(819,4026925088),(820,282280554095039643588122443794),(821,264949393987766175309473579026),(822,109413957820530),(823,1058472916629209118),(825,21475270688),(827,6107627552),(828,102816686727282),(830,100617260548239),(831,1441184320109936669),(834,8338914727845095194738),(835,11585073225236054728730),(836,5906038813),(837,409871001766641678),(838,916177787583101432530488442964),(841,1017933926738862194),(842,3416427),(843,3481963),(844,837770147146154099),(845,32947139672586426409041964),(847,259998541189180248672323338274),(848,981902930159517811),(849,3383667),(850,3416435),(851,3449203),(853,6936818046562150334579),(854,1053945129088696474),(856,3394610785512663023642),(857,15503581329),(858,79172689879056),(860,129208187412594),(861,14430101663),(862,14698537165),(864,120411020517490),(865,14430101649),(866,163425616602537183590800834570),(868,8296213655892576140887563882840074),(869,1842027227269890082),(870,16617114724944771795730637837180223498),(871,127008023109791),(872,26391433527334),(873,4243215057748501389391),(874,409875398806208543),(878,10671570977),(879,1630397080533745738),(894,846779546565165170),(899,1098993770350174322),(905,1017928976990388338),(907,8338770595064497520754),(908,8670816494190054449266),(913,986407080079573106),(917,1017916332539568242),(921,10738720922),(932,896318592710262899),(933,119861197004915),(938,463901001410535438),(943,124257364795506),(947,1040455773166624934),(948,117570471175457090184601610),(949,990912328974811250),(950,481935743771099215),(951,517962339686219808),(952,6107537434),(953,1040432130981044275),(958,32989308600346),(964,113257550340174),(967,117660227149882),(973,842273747041992818),(980,8634062632476034154611),(987,1058473471284396146),(989,842273197286178931),(992,720663361888641039),(993,70730241089731879131857010),(998,102816619290738),(1004,120410952818802),(1006,11878719520),(1007,6980042807),(1008,100065759068192),(1009,127008090284185),(1010,2629919),(1011,8486484121853924925523),(1014,517973337956999210),(1015,12987435652987310800928),(1016,2629947),(1017,3449209),(1018,4026990640),(1020,14497276111),(1021,14430101593),(1022,517946396499173398),(1023,14497276047),(1026,119857371389982),(1027,3959816221),(1029,409860004838113311),(1030,16926990841650492131713038),(1031,517946946456313882),(1032,12987489725870190493728),(1033,3088695),(1034,6980042808),(1035,5905842205),(1036,1711543786435682336),(1037,127008023109777),(1038,14564303000),(1039,3481959),(1040,10604380193),(1042,127008761372879),(1043,6973639401789924311054),(1044,67133518563449852033142546417290903586),(1045,1058466873409683663),(1046,282280555386464868729455443986),(1047,100615380738099),(1048,127008023109834),(1049,3959881760),(1050,127008761307319),(1051,102265050841121),(1052,129206509478030),(1053,102266795655222),(1055,1245217),(1056,11142297321521979711530),(1057,101167352111254),(1058,87421644644385),(1061,7637789803462384893968),(1062,55617339480852335115362330),(1063,108205613165563492789141574),(1064,129207784399021),(1065,12618090908207934595091),(1066,122406174417886809864421391),(1067,11142315338119512449038),(1068,747772004608634805139475251214),(1069,747786512751789650465547075598),(1070,127558852591791),(1071,517964540588556320),(1072,968374535870169230),(1073,170427993702438),(1075,127008761258167),(1076,175925820325936),(1078,265743167696224287),(1080,30789479956497),(1081,193520154116128),(1082,3514721),(1084,522467588580966432),(1085,517963988148158493),(1086,522468140215926816),(1087,347),(1088,10551893420373096783894),(1089,3416379),(1090,48384350666774),(1091,3481903),(1092,13356171447),(1093,12215058489),(1096,176479401607224),(1099,3449175),(1101,3383639),(1102,2547999),(1103,1292580927314640918),(1105,1040432131183337622),(1106,117659958714422),(1107,3416445),(1108,14315123789751940145186),(1111,932341340804694166),(1113,3416411),(1114,127008023109774),(1115,109411771653782901061181479),(1116,127006881996969),(1119,13892845727),(1120,8633787858466026315806),(1122,247616118444883924500303011850),(1123,8486322008206566809616),(1125,1040450274668888200),(1128,986391134678106271),(1129,1441182670238515217),(1130,1396172513025007638),(1131,14430101646),(1132,15503843503),(1133,14430101679),(1134,986375740105891990),(1135,968361341596418201),(1137,522468138336845856),(1138,7969898772231695442056),(1139,8782530966338077492384473463119886),(1141,102816753819802),(1144,12765556771658043711519),(1145,48384350765126),(1146,127008023134391),(1147,52174511276858908223245567086349860904),(1148,1693416687716180024),(1149,6862832853051513225232),(1150,206715971100697),(1152,1058470170803519662),(1153,11142315338119445266446),(1154,828762947891413043),(1155,203417369329714),(1156,13892837530),(1158,1053944579131490446),(1159,130872972157180921396854798),(1160,113811198918815),(1161,927827294809686048),(1162,96218006151321),(1164,11812593834),(1165,113262181089338),(1167,12550791341),(1168,1040432681274695830),(1169,810742502202261534),(1170,13208332681418425950255),(1173,129207314800782),(1175,64987511270063823201181838),(1176,1040445325658235025),(1177,1441182120482701329),(1180,113811266068625),(1182,11437499272096421175334),(1186,102816753819818),(1187,8375664084311025746090),(1189,10671562897),(1190,824246703410585742),(1191,1058466323049865370),(1192,972895730905194646),(1194,3449191),(1195,968389380955103382),(1196,14430126247),(1200,12416557208),(1202,1824012830908153922),(1203,6789122479188201341073),(1205,247607957310063223078939590666),(1206,819741997626818590),(1209,8375664079363223412878),(1210,96217939001497),(1211,102815075917981),(1216,129207314800838),(1218,287),(1219,31738066224962816346259490),(1220,120406858768467),(1221,6107578442),(1222,411078048925814595148352666896638757109794),(1224,17044175241230),(1225,175925618802717),(1228,85772108242972),(1229,381),(1230,1612345298024587305),(1231,1040449725517127830),(1232,100616052662414),(1234,481917599077490714),(1237,932347937874485393),(1238,986376289995956366),(1239,34456821090474779031592970),(1242,1040450275608232111),(1244,13208337187768711700559),(1246,85772107980828),(1247,7932942225992777457819),(1248,517964540790104090),(1249,118211594076303),(1250,15827824379233628250182),(1253,3758489632),(1256,15571149026),(1257,14942272563556993196059),(1258,10551749296938616569873),(1259,14905419600110645796898),(1260,3514711),(1261,30789479899153),(1262,1044962122311327951),(1263,63228495937586),(1264,11806974655902626807840),(1265,1693480468651868248),(1266,14497276114),(1269,203417369460818),(1273,118208238706833),(1274,208914927550524),(1275,208914927550523),(1278,13873572903073956429896),(1279,16443408573),(1280,119856968712281),(1281,972895730301067417),(1284,111829881547431942942285874),(1285,1044962121573015718),(1286,1049465171444301974),(1288,127008090284182),(1290,129207784661197),(1292,10551929453568162258958),(1293,7564079388915934544008),(1294,824258249557745814),(1298,208914994790459),(1300,3959816224),(1302,2312442300355490579888528234397719),(1303,118761684885527),(1304,2312442301262406305528384630046738),(1306,526977238139502632),(1308,118761685827743),(1309,118209782366383),(1312,3506207),(1314,127008090284215),(1315,175925820325920),(1316,175925820260384),(1317,61661710828964941218824328),(1318,170436316160055),(1320,104576031409769848825667615),(1322,118761685827751),(1323,130306826453197),(1324,193520221216800),(1325,128654740144299),(1326,53199119357155449502834830),(1328,1396146124410445865),(1329,129206509478086),(1331,1040451924875927757),(1332,3652689537967054798858),(1337,1058472920723677391),(1338,113812742463647),(1339,463919145969901590),(1340,13893181582),(1341,113810125045910),(1342,11812593815),(1343,13893156879),(1345,15503843473),(1346,120407261962397),(1347,14564376781),(1348,86441553765684210439553055),(1349,32947139713105627036581922),(1351,8670987648019868377263),(1355,14430126223),(1358,1053962723422486682),(1359,128107534688406),(1361,13651113095330338922551),(1362,108203104088588605979025455),(1365,118210855952538),(1367,128656686055530),(1368,119860593033306),(1369,14631010397),(1373,846820507706706249576388157522),(1374,8634112154473641828406),(1377,101167352119471),(1378,96768768680081),(1381,12322780866295170981919),(1382,52174349017582079009859655311515041832),(1383,990912328639144093),(1385,842273747780182166),(1387,113260167823388),(1388,12349530255),(1389,824246153520562329),(1392,13892968599),(1393,2028404384168196360188290884845583),(1394,13355924648408021327914),(1395,113260302041118),(1396,968374537144442910),(1400,124806650757288),(1405,96218677125262),(1410,113811198918822),(1411,127558852731046),(1413,684626314170916880),(1414,8080367507011749019670),(1418,927840490828922958),(1421,1035926881885814886),(1423,411077715929231053555777641852316439298066),(1424,127005875183673),(1427,85771571142672),(1429,413),(1430,788217906391629969),(1433,34456821090472030252523530),(1434,1040432681274704047),(1436,206715971371081),(1437,409860003831472142),(1438,113811735838895),(1441,747804643539490373091471999016),(1443,1053956124741918895),(1447,284756435391235138336973930506),(1449,175924612169745),(1451,113260167282749),(1452,108202661326189092844003375),(1453,14955417426364607916704153666395979791),(1455,8043600154838469697559),(1458,522468140148785184),(1459,100066161795102),(1462,11806735941475158581280),(1463,119856431865872),(1464,1558295504151068687),(1465,31738066224962816346284066),(1467,981884780365176864),(1469,25233760344),(1470,14430101519),(1473,8043618185727237677083),(1475,2069053383902744706180982057000994),(1476,127008023109647),(1477,10470162465),(1478,128658095661223),(1479,206715166056503),(1480,13208332681419566997542),(1481,6973711525362110013470),(1482,113261912113209),(1483,539769061058762446553242501160),(1484,102264782405689),(1485,8043708259925788049435),(1487,7600896314764337471503),(1489,10604445729),(1490,113259898937422),(1491,102266795671609),(1492,102264782659642),(1493,113260167405646),(1495,175925820317728),(1499,968390482211307670),(1500,12483526717),(1502,85772108275801),(1503,101167351988383),(1504,119860592615502),(1506,102264782405665),(1509,14094090329),(1510,10604478497),(1511,113260301500449),(1512,126454441230369),(1513,12618036865563303231567),(1514,203417369329699),(1515,100615985537169),(1516,856725236946700783730016108570),(1517,1058455326389821582),(1518,109412029908202684592807978),(1519,86871619608606),(1520,1062975969319846056),(1523,203423812050994),(1524,11745239073),(1525,70730204155700334916419614),(1526,311),(1528,83016886444082),(1530,481918149437284378),(1531,819741997559709726),(1532,113259361976353),(1533,199018786078797),(1534,128652524994593),(1535,119857371365409),(1536,128653464518689),(1537,8634112156672665083962),(1538,1932087675817869326),(1539,128653061865505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fe196832b11e1 0x9562658a150781 0x88619583290441 0x1e72017c487005d) (w 0x29342af42db8442 0x160c27f85650f6e 0x226c30d86af171e 0xb0422483b70cca)) (q (w 0x1e9c265832d0652 0x152a190c79f00b6 0xcb4195832104aa 0xcbc0a8805b0f4e) (w 0xcbc0a8405b865a 0x1b043d04151865a 0xcb419584431316 0x152423080688643))) (q (q (w 0x148c28f879d051a 0xdf42b1894f0b1a 0xfec56780f9092e 0x3dc46f87028663) (w 0x12a41e2873902c6 0x1e84198878b0602 0x1c7c196832b1316 0x139a0b1c3210d12)) (q (w 0x262c3d0832187f6 0xcb41958163099a 0x1e7c22488f28663 0xca416081510662) (w 0x209202dc05b065a 0xca410a41518996 0x21fc11f4215865a 0xcc61fd88f4847f)))) (q (q (q (w 0xdf6196832911e5 0xba438182cf02c5 0x58e3b586c1072e 0xed4372846100dd) (w 0xe7434983d70012 0x68c26684410f3a 0x1de43ec88f5017e 0x58c1fd876b00b6)) (q (w 0xe8424c80fc80df 0x256405f83f30b5a 0x1bc1fd805b0ef2 0x1c7c15c868880df) (w 0x110407b84431112 0x1bc05e83f30e46 0x1be02d877907f6 0x1e7c07ec5e90429))) (q (q (w 0x92c119406f80de 0xcb4195898a82c7 0x1a2037c06f0f42 0x1de405e813f02d2) (w 0x161c21f406980b6 0x85634c8959002a 0x2f403780f701ea 0x1a41cec05b0ef2)) (q (w 0x1d9411e84b080d3 0xf4034879d00c6 0x5a4372814710c2 0x1de405e839d027e) (w 0xdf43cf406980b6 0x1a43cf844900d2 0xcb419789de80d3 0xe76129837d80de))))) (q (q (q (q (w 0xac415c83110789 0x3f43cf80bd073a 0x1de4034871f02be 0x2fc3cf406980b6) (w 0x3f6196832908e6 0x57e04a805b0ef2 0x126c1298955109d 0xca43d2815f06fa)) (q (w 0xcb602d8779065e 0x8fe034823f0e71 0x1c7c06c83570801 0x16bc30380df025a) (w 0x1a439c81551482 0x8fc3d08399065a 0x1a439c82db0f16 0x1a4110873881bf))) (q (q (w 0x1de4418803a8443 0x8843ce839900b6 0x1ba01dc0df065a 0x12c34542218d42) (w 0x1a439c832b0652 0x1de211fc03b0f42 0x1e74110805b033a 0x57c06f803b047e)) (q (w 0x16c41a87788077 0x1bc01d84d1065a 0xee034873905b6 0x177c1938637025d) (w 0xe7445140698c66 0x1de4196803b0eca 0x25407e403b80b6 0xee02d87790076)))) (q (q (q (w 0x16e02380e90259 0x1072037c1a102c5 0x5341e240df8a32 0xb4c0e381c900d6) (w 0x1f3433c818d0572 0x4340898313062a 0x1ae07a86fd05f2 0x3f611c823b0b51)) (q (w 0x4361fa815308f1 0x2ec089c0510289 0x54e23883a0829b 0x2eda0afc3990ac5) (w 0x108a0b1c43d0836 0x944d741a1918a 0x18a450c82ab0bb6 0x72601d85df0c36))) (q (q (w 0x19fa110c3c30829 0x1f7c3bf415782ae 0x50c410402f805e 0xe0c01781471436) (w 0x16d427f85370c96 0x6bc00383df07f6 0x110c1a381390882 0x132c50883670212)) (q (w 0xa8c3c088e6800f 0x12d4025822702ea 0xec25f88870926 0x8fe53182e8805f) (w 0x124c4e5821f0391 0x19120e4c0a7085e 0x11cc223802501ca 0xf9c061842f0a4a)))))) (q (q (q (q (q (w 0xdb42bf42db8076 0x1292194c50109d6 0x15942af432b82ce 0x2e443ad432d84a6) (w 0x2c2a197c17502f6 0xc221abc91307ae 0x16bc1ea805b0ed2 0xdb601d849f086e)) (q (w 0x4aa1bec03b0d99 0x282a1ccc2a7113a 0xd9c09c439d953e 0x262a008c0070022) (w 0x6e447b43a18712 0x18cc2d883250646 0xf063488504876b 0x197415585a50505))) (q (q (w 0x1b421e1c03b014e 0x12fc443890315c6 0x65c044441b8076 0x117c3f28a188113) (w 0x111e22186588863 0x117601d822300ed 0x18a42ea867110e5 0x11c601d866a88c3)) (q (w 0x167a101c03b0405 0xec00044978076 0x12c601d85a48003 0x1b22273c03b0b4d) (w 0xec19c44eb8076 0x140601d85e68673 0x166228cc03b0c81 0xec2ce451f8076)))) (q (q (q (w 0x14ce01d89d28a4f 0x15d229ac03b0ba5 0xec34f45378076 0x5f601d817c8a97) (w 0x25922aec03b0d35 0xec58f45638076 0x90e01d82428aeb 0x1da22bcc03b10a9)) (q (w 0xec4b545998076 0x144601d85108b3b 0x163a247c03b091d 0xec599458f8076) (w 0x169601d8b5a8b3f 0x11422d3c03b11cd 0xec20744518076 0xb9601d82e4881f))) (q (q (w 0x111203cc03b00f1 0xec02744458076 0x16e601d8650809f 0xfb2111c03b0445) (w 0xec0df43ed8076 0x174601d86c4837f 0x4c2011c03b0045 0xec14041318076)) (q (w 0xfa601d83e88503 0x116a184c03b0611 0xec0c2445b8076 0x61615e82a88077) (w 0x1da035c06b0f35 0x110c33b42bd91b6 0x11bc16a846a8ba7 0x177640c89d685ab))))) (q (q (q (q (w 0xb7619282dd0449 0x16bc3198603025a 0x216a192c49f0926 0x179603b86db047a) (w 0x179e053889f0c51 0x17ee3c38baf0f31 0x261a2fec25f0555 0x272c1ea828703f6)) (q (w 0x55423788150952 0x181e1fd8478850f 0x23e412f851f0a01 0x243403b4637854e) (w 0x8f402182248c83 0x191e2d384928c8b 0xdac325c3a71189 0x160c2a682a68c9b))) (q (q (w 0xb342d046518582 0x19cc33389cb061e 0x1482329cb2b0c56 0xae4482452180a6) (w 0x108a32cc32305c6 0xe340ee466b8bd2 0xb8401582e283bb 0x15641508524871b)) (q (w 0x108c4c483b88543 0x18ac318889b10ea 0xdd4242840e8c63 0x21d406380c50772) (w 0xe6401286190b8a 0x26c0a7880d054e 0xee4074803a86eb 0x17142d788750256)))) (q (q (q (w 0x1ac201dc09b029e 0x99c07484850a9a 0x16f4304851f0672 0x1ec208808d0b76) (w 0x53c06380c506f2 0x18dc2cf407b84fa 0xee4074848506e6 0x171c2ea867b0256)) (q (w 0x161413e807b0b86 0xec35b861911fa 0x115c0a7809b06ea 0x1ee28f85a08077) (w 0x1cda046c4cb0e25 0x8c33340c582aa 0x301424f40238622 0x13942a840c7869e))) (q (q (w 0x33e0678920829f 0xdd634387f108bd 0x8dc4eb8b3500ed 0x2ae29380aa86f3) (w 0x14021ccc05b0c3e 0x16c2cc836d089e 0x17821b6c49f0b5e 0x218c17d82fd0366)) (q (w 0xa52207c45f0c72 0x158214ac0b50032 0x1da145c2970516 0x75c2ce429791b2) (w 0x16c4171877d03a2 0x7e42a241d18926 0x104605a896683f3 0x24e04984190879))))))) (q (q (q (q (q (q (w 0x1c8a1adc35b04e1 0x295c174441985d2 0x1522242c72307f6 0x4240918a0d041a) (w 0x156c06580390a7a 0xf2c15b82b5031a 0x3400181470c7e 0x1d2c54b8b8b0682)) (q (w 0x7443714003801e 0xe611e823b063a 0xe43aa88690f2d 0xb0440a84ff09f6) (w 0x2cac31586af16f6 0x237409d80030756 0x2a5c5c584430162 0x4fc06c8a390682))) (q (q (w 0x51c48a80770176 0x3c0068051007a 0x161c220400380be 0x5943784039887e) (w 0x51c001814280a3 0xd6428540038176 0xd7447240038006 0xdc01a8271031a)) (q (w 0x643ff806c806b 0x2e8c0018821028e 0x24401a40cb8006 0x6414a80d701a2) (w 0x32c1b880b51042 0x24a01ac003028e 0x52407680b50032 0xd60018147006a)))) (q (q (q (w 0xf2c20882930245 0x93c128818d011e 0x51c00c8075016a 0x20845e682e9006e) (w 0x2a5c0588003006a 0x51c00c806d00aa 0x20845e682e9006e 0xc5d18003006a)) (q (w 0x8d40e384da8007 0xc6c3fe40358466 0x159c512406d901e 0x23e2d4851880eb) (w 0x1852048c24d00ed 0x5a44f940938902 0xc0424385148163 0x10fc21a84408197))) (q (q (w 0x35e0ce8b4681a3 0x3004603894b17f9 0x1494517811681db 0x125c3248390822f) (w 0x52606c8b0c8247 0x14720e3c0e50a49 0xaaa128c02b005a 0x14cc4eb429384ba)) (q (w 0x91e1238076852b 0x1da0f2c1e500ed 0xae41e24341874a 0x11bc2c583c486b3) (w 0x1da1aec2cf086e 0x2764110410f821e 0x1072110c49f085e 0x108a06fc0df062a))))) (q (q (q (q (w 0x1fcc2d588970ca2 0x290422d89c4862b 0x941d381a086e3 0x10bc21b89d906d6) (w 0x1f1424f88850a4a 0x1932061c0c30eae 0x88421b87af0ea6 0x108c292842f004a)) (q (w 0x276420a849f13b2 0x278403b41a1893e 0xe960c782a88723 0xdac1a986350611) (w 0x127c21b89d90956 0x1cec369873e86a7 0x1402208c73d0e8a 0x12341ea84c90caa))) (q (q (w 0x126c21b8897074e 0x4b401680c6886b 0xf545e98b4f008e 0x10dc2ef8897074e) (w 0x17c21d3c4930936 0x204c49e445b8962 0xa4a24bc4ff0b0a 0x1e3c33b4293814e)) (q (w 0x112443944ab8f22 0x1d3c3c783a689b7 0x4cc39b878d0f26 0x111405184e6874f) (w 0xd4e1a982db0ee2 0x11160bb81750451 0x2e0c1a984131675 0x2f5424f84070eee)))) (q (q (q (w 0xd4e1f3849d0d4a 0x2f541a980a705b5 0xf9c24e86a5036a 0xd449042db8266) (w 0x1444dc8bf886a7 0x272c16087868827 0x29c29245018a3a 0x29c109877a8a7b)) (q (w 0x68622481a08427 0x22a21dac2390769 0x33c1a9454d8ce6 0xb3c0ab40cf8356) (w 0x25401e80ce82af 0x127c2d78525025a 0x41c05b869886a7 0x6ac07584ab090e))) (q (q (w 0x8dc08e455b86a6 0x156c3c88a29148e 0xdb208ec4930c66 0xf4c3c9877707aa) (w 0x8618780208ab7 0x159c33989cb07aa 0x2e0c3a78ba708be 0x1abc249863301d6)) (q (w 0x2dc4096459d9656 0x16742ddc49f0b5e 0x47424e88b309c6 0x9741eb840e8b3b) (w 0x1d5c3e287910efe 0x186c319811d0b3a 0x45208ec2190926 0xe1403a8161045a)))))) (q (q (q (q (q (w 0xf9c0758a51085a 0xc0998bff018a 0x22cc44184e3023a 0x1d6092849d114e) (w 0x1b2c08ac44f0a31 0x8ec24386770a2a 0x1e4c1e983d50b4e 0x111424f85af095e)) (q (w 0x180c03a80770096 0x13140b0411d8926 0x29441c584e70d06 0x4cc06283e70192) (w 0x22cc271811d0006 0x27642d78125093a 0x1dc0258445093e 0x326249860300ea))) (q (q (w 0x15a417d84250335 0x146445485ef0a0a 0x139c28f85270d22 0x12c4414411d8476) (w 0x240c0b0c22905be 0x38c11d8239023a 0xf4c20182dd01ce 0x1f145ff879107aa)) (q (w 0x1dc02584450192 0x1a94319860300ea 0x138c092849d0926 0x326265863a80eb) (w 0x20b43b6422d80ea 0x1e4c3cc8a5907aa 0x3941e9848710e6 0x8b42dd838581d6)))) (q (q (q (w 0x21d424e88b300ea 0x1c3c7422d893e 0x2a241c280950cee 0x8b403b8403096a) (w 0x1d424f85af10ea 0x29c5b88990800f 0x127445980eb0756 0x1df2116c0030266)) (q (w 0x6ac1178301039e 0x3ac410824d045a 0x94c1fe422d824a 0x10ac60084cb097a) (w 0x1274441822d00ee 0xc09980c501d6 0x1e03a8125000e 0x1dfc03ac56306f1))) (q (q (w 0xa241ea86730572 0xc0431984a908be 0x2ffc3c884931452 0x49400387570f8a) (w 0x7863c081e0800f 0x12f20f6c09503d9 0x175c44182310ee6 0xc041ba422d8c3e)) (q (w 0xc040f6822c8463 0xb3c3b741ed81d6 0x11dc116c7091402 0x1da1bac7910602) (w 0x4945cd83530812 0x1fec0994379800e 0x21d426d8487086e 0x1dea1bcc379093e))))) (q (q (q (q (w 0x10ea1c2c78d175e 0x2e2459d438b974e 0x1fe4221838b0813 0x124c319838505b6) (w 0xb6e00384e306f2 0x7b640581ed00ed 0xc040f68b950789 0x20d20f6c0070f1a)) (q (w 0x1e3c439440f8996 0xf241d985488857 0x1614174823709fe 0x18cc3f98701064e) (w 0x1a2433d86750076 0x1d3c3c9844310e6 0x168a01dc777174e 0xc9c32e8b8f037a))) (q (q (w 0x18cc30d87f3061e 0x19d41d880e50ae2 0x121c2308b650cf6 0x1e4c099878f0856) (w 0xb6c3bb8ba70e9e 0x102401d42db86f2 0xde40f687f906c2 0x4cc36a82da8077)) (q (w 0x8fc116403b8076 0x1dba0f6c7f906c2 0x112411683011642 0x1e4418081ed0266) (w 0x8b628888a883db 0x19845148bf504b2 0xdd403b81ed0f96 0x1e4418087c50eae)))) (q (q (q (w 0x7b42078b4683db 0xed4514423f8f5a 0x8fc03b81d90926 0xc040f6840f0f96) (w 0x1c3d687c5053a 0x125a0f6c03b0f22 0x1d9c4ee8443031e 0xb04419423f8ff2)) (q (w 0x1e440f68b7684b3 0x4945e7403b8076 0xb6e541882083db 0xec00381ed024a) (w 0xee1268938800f 0x7b6201835300ed 0xd4e22187f90f1d 0x1832067c0cf00ed))) (q (q (w 0xde613283758962 0x1a621d8c4c107f9 0x222442e43b38356 0xf415c82330a8e) (w 0xecc04a842f00d2 0x582034c4930356 0x111407380e3023a 0x8e411d84930c06)) (q (w 0x1bb41ea83d30806 0x17fc192823d0dce 0x1a9448d806900ee 0x143c2718125093a) (w 0x58622885b880d3 0xb1e1e982c70b52 0x19cc19380210645 0x93459a82b90ace)))))))) (q (q (q (q (q (q (q (w 0x1852126c74f09c6 0xece38e8bb9092a 0x275c2a285630509 0xf4c11d82390ce6) (w 0x93403b8b9f0b4e 0x1e4c3a7878d07aa 0x124c319850f024a 0x1482126cb2b0d5e)) (q (w 0x8743be43b58356 0x18545458590843b 0x8e418085670ce6 0x18cc22282dd0476) (w 0x2cac35f84930c06 0x14442a68a288793 0xf2402587af0ea6 0x28a21e4c4930c66))) (q (q (w 0xf240968301043a 0x177c12683b500ee 0x1a628780690926 0x2a2a10ec4c50d19) (w 0x18ac2c885930ce6 0x9362eb85d5114e 0x17c441486130331 0xed6034840a8333)) (q (w 0x5dc0fa85630331 0x238c26a81bd06ee 0xb04212886d0ede 0xc042b383b504ba) (w 0x143c48d8a2909c6 0xed61e484028333 0x1ebc3a982230dcd 0x143c48d8199076a)))) (q (q (q (w 0x114c18580208333 0x2cac1c583c50d5e 0x18e42b38ba70e9e 0x1a427180218eee) (w 0x1a0432b821c8793 0xdec2b183390892 0x27d41e983d5091a 0x18bc35188a70fe6)) (q (w 0x159c3c0862b0c5a 0x7fc4cd8590843b 0x292452381b90bc2 0xc042b3821d0ce6) (w 0x119427187810e9a 0x139c121421d8a1e 0x38c0bb845309aa 0x1dbc21288e301ce))) (q (q (w 0xc042b3823110da 0xed410e825d0582 0x66403283c90a1e 0x192a0ccc00700d2) (w 0x238c073890708a6 0xc0411886a30ede 0x2e543c4862b04ba 0x1ebc3a983850ef6)) (q (w 0x1a603483c90332 0x169c15c82c900e9 0x124c143843707aa 0xac114407589c6) (w 0x219c13841998336 0x8762658a150ae6 0x87610e80d903d9 0x111414385110c01))))) (q (q (q (q (w 0x8e4357860316f6 0xc9459584930476 0x8c6224804b0806 0x876034821d000d) (w 0x87410984490441 0x1a400382550266 0x144416488a88427 0x12c2018325078a)) (q (w 0x3260648076843b 0x19542b1836b0991 0x276424688a913ae 0x290451482890592) (w 0xa1e22483010952 0x119419cc7af0ea6 0x1c12a81330192 0x1a603482130f1a))) (q (q (w 0x1a603485cf000d 0x232064c0a70629 0x554034408d87f2 0x9c41af88ca80d3) (w 0x2cac3388a588427 0xc563c7838a84ab 0x29121afc4fd00ed 0x102621b83c98886)) (q (w 0x158c34783c913f9 0x159c3c984e30812 0x278a204cb2b0d5e 0x1abc1ea84090f1e) (w 0x13443c685671656 0x6cc22d819a8813 0x39c0718857088a 0xed40f6804b1206)))) (q (q (q (w 0x124c301829d09c6 0x19cc116877c876b 0x1ed40ec83011452 0x18ac1da87af0ea6) (w 0xae40f843b59656 0x13fc1da818b00ee 0x134459586af13a2 0x17820c5c0690812)) (q (w 0xc143c0874d059a 0x159c5d78a470ce6 0x134c19b868c83e3 0x408e865709b2) (w 0x11141e980e701c6 0x7c402589030806 0x1afc31583d507ae 0x180c24d86a71656))) (q (q (w 0x8451484270926 0x119427183850bf6 0x62c595862b000e 0xf5c0f8411d80d2) (w 0x2cac35f862b0462 0xe142fd83151452 0x2cac315811d0266 0x47603484e30316)) (q (w 0x62e24681ff0ab9 0x16e208ec1550239 0xf4c1ea8519089e 0xc56268883483e3) (w 0x15e42ba85f10335 0x106a192c3250cce 0xb341648325170e 0x5e429d432583b2)))))) (q (q (q (q (q (w 0xc5408e4337864a 0x15ac08d431580d2 0x117c237881503f6 0xd4c3bb8ba70c72) (w 0x8fa1a9c4e30e9e 0x8fe3fc814b0582 0x159c1bdcb3906f5 0x138c52c84490192)) (q (w 0x2cac35786710936 0xd4c268823f0266 0x1a42498633062a 0xb6c08e40c9823a) (w 0xba2064c0c9024a 0x2fc4cf411d94ce 0x1d403b423f87f6 0x7b411086b30252))) (q (q (w 0xcc4099878f1236 0x1d3c3c980070192 0xcc400340758f1a 0xc0425441ed8192) (w 0xcc601982b9062b 0xcc403b82310671 0x324003846509c6 0x5540f6813300ea)) (q (w 0x183c0c2886280eb 0x16ac2f081f10366 0xf5c18581fb10ea 0x18e42548a410936) (w 0x1ddc3c6874f0f26 0x8640648075174e 0x34c1608314830b 0xb3429a82e48367)))) (q (q (q (w 0x291c33982430e9a 0xf5405380a30602 0xe142fd8b7b0442 0x954595862b0d5e) (w 0x1a4099844900ea 0x1c0c281b38366 0x4ca0c2c0750192 0x25406c81ed87e6)) (q (w 0x2e9c25a84030392 0x1dc0d9878d0eee 0x1d40648007030a 0x1174371407582aa) (w 0xd74380893101ae 0x1e4c11f81330892 0x52429240d78e9e 0x6163ae82868293))) (q (q (w 0x1dc0c281d9066d 0xa7427182b90066 0x28c52384930c06 0x18ac3578b7b0292) (w 0x35c22484651656 0x1c11f813300d2 0x1d400f80c900ea 0x267c04a82d48067)) (q (w 0x34c1fd84430582 0xec37040d78ff2 0x28a4192828100ee 0x28c3bb874d1076) (w 0x11240a48b7b014e 0x180c2fd80d70266 0x2cac249862b0d5e 0x1c064806909c6))))) (q (q (q (q (w 0x522003c03300ea 0x1a605380338892 0x49403a82db000d 0xb74222822c800f) (w 0x10842494075825a 0x35e11b86668193 0x163a0a4c18900ed 0x121c33b83d5089e)) (q (w 0x1e4c3c8878d0ace 0x7e20c2cb2b0d7e 0x164429a877d059a 0x7c41808a470ce6) (w 0x1d5c3e2856707a6 0x1afc338862b0196 0x2f044fb40cb9656 0x2cac35f81850196))) (q (q (w 0x11e41318be68197 0x12d420180d900fa 0x2fc03b890102a6 0x54e267829d0312) (w 0x1ddc5d383db01b9 0x7c4339860f02a6 0x1e5c3c683a70ace 0x18ac09287930e9e)) (q (w 0x1a9c59586af0ce2 0x16420a9c0070936 0x62c2c841858972 0xf4c1808a290b26) (w 0x1afc28783d50ace 0x124425c41899656 0x19cc2c98591059a 0x1e241808a471452)))) (q (q (q (w 0x18ac28781890ea6 0x28540a98b2b0d7e 0x1c267850f0196 0x54e229858e8197) (w 0x1afc2438677089e 0x173c3c841899656 0x143c3c985670312 0x7fc3ab85448317)) (q (w 0x164425182cd0922 0x28a452386730512 0x1afc31585670602 0x143c0c585cf1656) (w 0xa041ee40cb8196 0x7c432982850a5e 0x183c304863d0ac6 0x152a0c5c60b0c1a))) (q (q (w 0x1604187844f17f6 0xa74160845f0716 0x1544043818b04c6 0x1a9c34a86730652) (w 0x18cc43a86af12aa 0x16cc595849b093a 0x300c2498567093e 0x1e4c3a787990f2e)) (q (w 0x75429885168317 0xb2416681848367 0xa241e286bf0922 0x6161808b2b1452) (w 0x6120fccb4700ed 0x5e403d41fb8eba 0x2fd433080e701c6 0x7fc0fd8ac300ee))))))) (q (q (q (q (q (q (w 0xb24166859109ae 0xf1435f82370572 0x7fe1808b2b1452 0x1e043a68329011d) (w 0xb341828abd0f0a 0x124424682c10592 0x7ec35786bf12aa 0x2cac24d8289078a)) (q (w 0x159c0ff85670602 0x23e00380cb0316 0x218a065c1530771 0x2fc1f94153832a) (w 0x210c05987048317 0x7b20fdc2b9059e 0xd20f6c095014e 0x6a451d82b504d6))) (q (q (w 0x20e413841ff817e 0x210c0d480348443 0x8b615c884c806b 0x6a401a826b056d) (w 0x16bc5be812c806b 0x9ac50e4231893e 0x9561fd81a2847f 0x7c20ffc1ff00ed)) (q (w 0xb56338826b89ce 0x1e4459580e901ca 0xb5216dc7930e9e 0x38c3ab87c51656) (w 0xb6c16ac0eb01ce 0x1e442e9845485b7 0xb7609282db1736 0x235c01e80ab025d)))) (q (q (q (w 0x16bc167829d084e 0x38c3ab849f078a 0xb7418080eb01ce 0xb6e09282db1736) (w 0x1dc096803d0069 0x149420185af012a 0x14c03b4035893e 0x8b611683c480a7)) (q (w 0xb6c01a42dd8602 0x8c43c64035811e 0xb6c01a82dd05b6 0x23542bb8130806b) (w 0x156c33b818907a6 0xb0431c849b0b56 0x2ebc3c8874f0f26 0x143c595862b1706))) (q (q (w 0x18ac5c18baf0f2e 0x1fec33b42319656 0x2ebc1188b9b0f22 0x2cac31581251706) (w 0x1d3c2ad87908463 0x1df416681e085b7 0xc045148a47175e 0x143c201804705b6)) (q (w 0x1494595862b0ce6 0x127c2d78231025a 0x8820f0c007006a 0x1ddc04d870108b2) (w 0x88604a80d106aa 0x1d3403f80270155 0x2ebc2ac877d059e 0xe141108301148e))))) (q (q (q (q (w 0x1494096803d03c2 0x127c31585af0462 0x1c21380351656 0x10ac3c840ab811e) (w 0x8741bc8acc83c3 0x28a452387c5059a 0xc0407580e701c6 0x23c287832f0956)) (q (w 0x16c424d89550266 0x2cac31586730926 0x87614e80070156 0x1da110c30f0ccd) (w 0x8dc1438231967a 0x1d5c3e282db9452 0x8745cd84ab01d6 0x23c0558133024a))) (q (q (w 0x87416e84aa843b 0x3a42cf421d8156 0x1ddc5d386290cba 0xe0216ec08f0f22) (w 0x14942ac877d0146 0x2ebc1668b830f02 0xb741808a29148e 0x16bc2d58673043a)) (q (w 0x2cac24f849b0c56 0x2ae04780ab0266 0x1f1416a82db1735 0x8b409280eb0eae) (w 0xd409984ab0602 0x28c41534035811e 0x54c2d040eb91aa 0x39407585990b3e)))) (q (q (q (w 0x110c08b40eb81d2 0x3ac08bc4870cee 0x2e9c339845f061e 0x1d3c3cb87910eee) (w 0x18ac24d85ab0f26 0x23c01a80071656 0x54e5d78b8281d7 0x9c02783990efd)) (q (w 0x2fd4150817900fe 0x14942ac877d025a 0x222c060815303e6 0x109c0758301148e) (w 0x18ac2fd849f0b5e 0x9e01a80ab1656 0x1dfa027c67305b9 0x13c0a986290daa))) (q (q (w 0x16bc2d580270266 0x2cac24f849b0c56 0x275c2d34027806a 0x26042b18b4700ee) (w 0x2f4c1a4834d0f1a 0x4a423c83df076e 0x1e3c52c8b0d0902 0x124c3cb874f0f26)) (q (w 0x19cc24f89d90ce2 0x4cc06c8b2b0c56 0x23c01380d90316 0x2e7c0ff4035800e) (w 0x9aa027c03d04aa 0x173c3c68047808e 0x2cac338874f0f26 0x4b402781330146)))))) (q (q (q (q (q (w 0x1494092849f0b5e 0x147c4eb86528157 0x18ac33980450af2 0x2d1c3c640eb9656) (w 0x1dc3a78793008e 0x4cc05180ab01d6 0xd4292812d009e 0x2cac24f86710b5e)) (q (w 0x1e4c0928027011e 0xb409140358e9e 0x62a023c3c70746 0x13640c2404f81b2) (w 0x99429d81f502fe 0xcbc00084b10c16 0x126c4aa8a290372 0x2ae18083c50592))) (q (q (w 0x1d4c14381fb00ed 0xa7405581238f5e 0x173c055c301078a 0x38c07384650a1e) (w 0x1984421807682a7 0x254000860b04ca 0x255414e832f0342 0xf1416482b90936)) (q (w 0xf1409180ab0602 0x112421140ab8602 0x1da091c49f13b2 0x11245a38b7b00ea) (w 0xf7c05581230252 0x54c26685730b1a 0x38c07380d908ca 0x2cac357862b0266)))) (q (q (q (w 0x124c301849f0b5e 0xc0402783c50592 0x136426b8590809f 0x23c003804e80eb) (w 0x19a2027c035004e 0xb2403f81f500ea 0x15643be81b90d7e 0x28a459583c50a4a)) (q (w 0xd40278301053a 0x20c2d24035811e 0x40c027c46b085e 0x2543bb874f0942) (w 0x13340af810d0f1a 0x1a141f98607075e 0x9c232800707f6 0x36401a8ba7011e))) (q (q (w 0x20c46a8a308157 0xf1423585ab061e 0x2ac09980a70936 0x1e5c3a78793011e) (w 0xd45d38777000e 0x1c72071c5250157 0xe5c344876b0932 0x1c8c380844305d2)) (q (w 0x133407180950136 0x9c04780070d0a 0x1e01a8ba70eee 0x2ac003853d0265) (w 0xfca003c0350eee 0x34c15080d9016a 0xeda055c301078a 0x13ac1ef824306d6))))) (q (q (q (q (w 0x2c34240812908f2 0x2ebc3a688a514b2 0x19c431580d901ce 0x1d424f89d90b5e) (w 0x2ac0998b2b0d7e 0x1c18083c51116 0x9e0478027006a 0x1494164807f0701)) (q (w 0x9c15085590efa 0xf140dc86bf00ea 0x1c1808a291656 0x25441384007811e) (w 0x554003402785d2 0x180c22285a6800f 0x23e0d78b06806b 0x1492055c4b70b1d))) (q (q (w 0xfd41ad404f809e 0x38e174843d087e 0x9c2086ca87068d 0x236265808d142a) (w 0x48e26a84d309d9 0x167a0a9c1170f91 0x65c15582a904f2 0x12c42fb415f804a)) (q (w 0x11a43aa802b03ea 0x9a0c2c0a10252 0x57c097402784fe 0x57e2ef861b0256) (w 0x16da0c5c5e30831 0x622026c04d0a4e 0x229421b41a18ace 0x32e22780ca8373)))) (q (q (q (w 0x14720f9cbc114b1 0xefc1a78681098e 0x112452c84350ac6 0x7d624f887507aa) (w 0x1fba0fdc6770869 0x13ca0ffc913177a 0x205a10ec91306ae 0xe52116c71d1752)) (q (w 0x159c55142558ff6 0x99639b87451182 0x1da0f5c1eb00ed 0x18403b41a98352) (w 0x6b60d6807680c3 0x1da13cc85d00ed 0x8bc03b405d80ba 0x8ce1198076845f))) (q (q (w 0x7ba125c24b00ed 0x8d403b41ef8432 0x6ae0d58076846b 0x1da02bc05700ed) (w 0x92403b406380c6 0xa1e45c80768493 0x2402150c97300ed 0x29d403b42a78432)) (q (w 0xb5648a80768557 0x1da16dc91900ed 0x28ec03b42dd951e 0xc16457807685cb) (w 0x1da18acafb00ed 0x2b8403b432594fa 0x67e0cf80768663 0x1da19bc94700ed))))))))) (q (q (q (q (q (q (q (q (w 0x2c1403b43399586 0x79e0f38076868f 0x1ab21a9c41d00ed 0x26d403b43558432) (w 0x446088807686af 0x296a1adcb2d00ed 0x17ac03b435d8432 0xabe157807686d7)) (q (w 0x1da1bcc4dd00ed 0xcfc03b438192ea 0xe165f48076867f 0x1da085c2190215) (w 0x2b1403b439989be 0xe9e5ed80768747 0x1da1d7c91100ed 0x64c03b422b8456))) (q (q (w 0xed631d80768327 0x1da1dcc5c900ed 0x247c03b400b8016 0xf1e1ff8076877f) (w 0x1da08cc11900ed 0x37c03b406f80de 0x86610c85e481bf 0x1da1edc52100ed)) (q (w 0xc099403b8076 0xb1622582c480ef 0x13fc25d81cd0a91 0x1abc03b8237171e) (w 0xc0459583c50fea 0x1c14e873716ce 0x51c16a8bc4839b 0x51c16a883e87bb)))) (q (q (q (w 0x16616a805887ff 0xaaa013c459004d 0x18e411b8233002a 0x782204c1cd00c6) (w 0x19c45dc892b0162 0x1b8c47d8b2b078a 0x20cc1de800710e2 0x102616081cd0812)) (q (w 0x1b8c40a80b10f1d 0x7c406e82410a06 0x2cac1e286711772 0x1e4c3cb878d0c72) (w 0x1bc2120c2c10e9e 0x964120440f8162 0x4f2120c1cd0812 0x4f606c82df0c4a))) (q (q (w 0xb7e18782390fe9 0x218c154807f0b46 0x11bc30d85030ae2 0x65c24988150876) (w 0xb043a787930f2e 0x25409e81d08813 0x186c0cb88630552 0xb043fa823b0926)) (q (w 0x4f43ad811a827b 0x1fd426a85710472 0xb04224881508de 0x51c204811b8602) (w 0x9041ff80770892 0x59c16a413d839a 0x74619682a4839b 0x90626c84d30aa1))))) (q (q (q (q (w 0x502196c0b10dc5 0x54119441980ba 0x5ae0b582d48837 0x29407880010b95) (w 0x16c42358559071a 0x2d643c642d58926 0x112421d438d8f2e 0x16c40778868883b)) (q (w 0x3be18086330c36 0x4f4271829d0041 0x3dc200402184b2 0x109624088e28847) (w 0x8403b82c10839 0x3be07784928043 0x132c046850713a1 0xf1418081e0811b))) (q (q (w 0x4459582c10ce2 0xa7409e8021011a 0x11bc30d81d0811b 0x13fc3db41d18926) (w 0x132c0e88815031e 0x70e0e1818c83a3 0xb0403b844903a1 0x8609e8021011a)) (q (w 0x11ca046c3dd0189 0x39c036413d8692 0x29c14981750786 0x97403b84930c36) (w 0x36404a806c81cf 0x1b60a381430282 0x50612e81d90a75 0x1b61ee805d00d9)))) (q (q (q (w 0x50c04a83a50c81 0x7460a3802100ba 0x594492884b0719 0x1b42149c7971806) (w 0x1fc2d184710472 0x140c43182a904fa 0x1e3c5c7819708de 0xb043a787930f2e)) (q (w 0x124c30d8b2b0d5e 0x74c11c8840871b 0x2ea40e683b2874b 0x99412c829d0716) (w 0x8424d86a7000e 0x1e3c19683b28787 0x50414e838b1266 0x1c2fd82650786))) (q (q (w 0x1a9c595862b053a 0x312132c0210936 0x99403b808d0526 0xa4e010849b12aa) (w 0x203c14185cd01e1 0xc0407382d50522 0xfac19781dd069e 0x6cc2a88555179e)) (q (w 0x130c50481030076 0x1b45e88bcd1042 0x255413280ed00ee 0x127434a849b0d4e) (w 0x504149825d0042 0x8413280ed0526 0x41c2c5846e80db 0x117c5dc81cd1752)))))) (q (q (q (q (q (w 0x2cac315829d174e 0x2ee2073c0070e6e 0x117c3c786e30162 0x28b2078c4091266) (w 0xa94154830b0476 0x2cac31583231396 0x1cda081c4930c36 0x2cac315800701e2)) (q (w 0x1c5fb40f181ce 0x9640784107853a 0x1b41c6808c81e3 0x8407680770006) (w 0x14c40dd406d81e2 0x6f423785710bc2 0x1945c7844910d2 0x20845b387310e82))) (q (q (w 0x2cac357862b053a 0x742032c0ed00ee 0x186c03281418582 0x1c07880210926) (w 0x9428f406580da 0x11a45fa825b1152 0xc0414f853b00ce 0x16c45e887310e82)) (q (w 0x19408d81d90926 0x1dc0a3800700da 0x96078802101da 0x19600381070e6d) (w 0x26b2036c25901cd 0x5a40f881e111f6 0x8ec37180dd0162 0x117c31c89331772)))) (q (q (q (w 0x18ac003874f0f26 0x1940368b2b0ce2 0x13041f1406584b2 0x17840ea81b30a76) (w 0x10ec2c185650ae2 0x5945c78449037a 0x127434a8b2b0d5e 0x1cc43a0848300ee)) (q (w 0xa740468b670e8e 0x84595862b000e 0x186c0a0406d80ca 0x1b6036849300ca) (w 0x64440a81bd0da1 0xdbc264408d8586 0x8e44eb89870c86 0x3c636583c081cf))) (q (q (w 0x64415487c1044d 0x39c3fa837301e2 0x186c301846501ee 0x2e3c24f89d90926) (w 0xb042c1856f0ae2 0x132073cb2b0d5e 0x2945fd859506fa 0xaa411381db0982)) (q (w 0x3c40c8808d13a2 0x1e441b98b730fea 0x13fc2b8856f01ce 0x5945c7838b0b06) (w 0x1e4c06288370f1e 0x94271829d0e9e 0x180c59586af000e 0x127c4ec84930c36))))) (q (q (q (q (w 0xc0a3849d0d2a 0x84076806d00ee 0xfa2026c2c100ca 0x16a434184c704a2) (w 0x8ec5fa807502f2 0xc0429d80670472 0x1340ec80ef053e 0x1afc01284e30582)) (q (w 0x1b424985b11656 0x86032802101da 0x1c01081f90e69 0x8c41158346804b) (w 0xc2026c0b90352 0x1744d040658042 0x84003873480cf 0x1cfa036c0210062))) (q (q (w 0x18422486771256 0x9400382bd0266 0xeaa012c06d009a 0x84012804d803e) (w 0x44c5eb8100804b 0x2bc48740a58172 0x29642e78804818b 0x127c43a88d70266)) (q (w 0x4dc36d40e7800e 0x18ac39b80e700aa 0x39e00380251656 0xf3c00a837f0569) (w 0x1cd4595862b04fe 0x3be00387370042 0x3bc01e80550431 0x94249860301ce)))) (q (q (q (w 0x39e0328025800e 0x78407b80230009 0x17c3a7879311ae 0x9405c8a7b01b2) (w 0x3be073849f10ea 0xf3c00a83010cb1 0x17c05c8a7b01b2 0x16c4595862b004a)) (q (w 0x13407780e70926 0x17406740258042 0x17e05e8214809b 0x6415983cb04e9) (w 0xeac0a381af0166 0x6a41ed40cf8042 0x3be2b189d681cf 0x28a4339830113ea))) (q (q (w 0x93c31f8922820f 0x1cd400c80b30796 0x20ca08dc021000e 0x1cdc08d813797be) (w 0x5b409b411b800e 0x46e00387370236 0x4de36d80250a81 0x4da08dc0070236)) (q (w 0x1c010873501ce 0x10dc1e98114826f 0x8e42d483d5091e 0xf1433382c9059a) (w 0x1cdc17f87410e62 0x1c5401280070e76 0x45600381370236 0x1df208dc5a9091d))))))) (q (q (q (q (q (q (w 0x894063831d005a 0x170400081d70092 0x180c5e980810152 0x127c2498a7713b2) (w 0x1cdc22480770042 0x1dc012873b0e62 0x1c3a28137022a 0x608a8ba30182)) (q (w 0x1dc20e82b9019d 0x19a2054c821179a 0x9f404182390476 0x3063308bf502fa) (w 0xc744c681b70da1 0x205406082fd05f6 0x764249860308de 0x17c404184b08183))) (q (q (w 0x2d0c3308bf50092 0xc7c18d82cd10b2 0x2a409081d90182 0x1cc439b80210892) (w 0x180c27180770e82 0x94003873b0926 0x2e8c0008137022a 0xf4c0b04001822a)) (q (w 0x8cc0d48064800f 0x15e00080570122 0x19601280210815 0x2a659586710949) (w 0x52409940c1804a 0x33e03281cd0182 0x2c3404a805d0289 0xe5410e80f7022b)))) (q (q (q (w 0x19401281490266 0x19c44084065819e 0x5065958137804a 0x402b80cf00ca) (w 0x1afc1ea810680af 0x1e043bd8b2b0c56 0x9401087770e9a 0x9841358baa80cb)) (q (w 0x2dec21b817703ae 0x3645e5877d05c6 0x44c5dc822d08ea 0x21d405c8bd7054e) (w 0x16c459586af093e 0x252c01284cf0926 0x4cc3a48342819f 0x285405788dd0182))) (q (q (w 0x15c03284cf019e 0xc1c0a240c18002 0x7fc07b80b9020f 0x127c43a80cf0182) (w 0x402b8065004a 0x1cb40ab87108183 0x8b406c8bf50f32 0x2e45eb81131772)) (q (w 0x33e4a58b2b0c56 0x1cb20a4c0251235 0x1c820abc6f302b6 0xb820adc6e702b6) (w 0x1b6417f867f105e 0x55c0ec815b0c8a 0x16c43018b2b0c56 0x41a0abc0250926))))) (q (q (q (q (w 0x2e40a4815701ee 0x15c03280c1019e 0x2f5c55940c18002 0x21d402f813314b2) (w 0x2532067c065093e 0x2bc0b38107860e 0x17c0998137094a 0x127c43a8b2b00ca)) (q (w 0x15c06080cf004a 0x4036865b0002 0x1b8c5cc88d280af 0x10c11e80c480bf) (w 0x943c686e300be 0x8403383aa8087 0x2a1202fc1470002 0x2bc0834065828e))) (q (q (w 0x19e01083ab028e 0x19c0a3865f0a15 0x8402b83ab0002 0x19e40b872080af) (w 0x8ec11c82c90235 0xbfc40383c5086e 0x31605e83f28183 0x5a448d86051065)) (q (w 0x2c3404a813f028a 0x15c07b80c50266 0x3141ca8001004a 0x1b407b8adb00ae) (w 0x70452540c58002 0xb5c0b9881d12c2 0xa2c0048143125e 0xfec4ab84411386)))) (q (q (q (w 0x403680bd0e46 0x26f2067c0c500ae 0xae419c40c18182 0x1b433383c5046e) (w 0x30207bc0c51772 0x19c5bd83d5065e 0x12944a583951732 0x1abc3388133004a)) (q (w 0xf1425f881f1656 0x31400080f71772 0xae441940c1819e 0x7340b380430c22) (w 0x2cac3158493026e 0x1b400080c10162 0x10fc0808aaa8087 0x9405284890886))) (q (q (w 0x1b40608043017a 0xae45df40438002 0x29409b81671066 0x2cac33880c103c2) (w 0x33e021800100da 0x30406780a50949 0x40368b2b0ce2 0x10e0218133004a)) (q (w 0x19da060c0a50001 0xd6431140cf914a 0x1b402180c51772 0xe5458640c58002) (w 0x134057814081ef 0x31406080430002 0x20cc371404d80da 0x13431182b910e2)))))) (q (q (q (q (q (w 0x10c00080c50182 0x194000404380da 0x10c00083d10086 0x152427f8412809b) (w 0xe0c15382110982 0x4e429c8051018e 0x2fe425f881f00ee 0x5943714025804a)) (q (w 0x94c01280ed134a 0x340c6800f056e 0x253406c803d0c7e 0x142c0578adb047e) (w 0x402681470182 0x17c01083ab00ae 0x2945c540258086 0xeac000804d004a))) (q (q (w 0xb64000c0210086 0x963dd80008043 0x2021c2690001 0xc4c000404d84da) (w 0x15e0f4800080a3 0x202fc1eb0001 0x3ec000406581f2 0x296177800080db)) (q (w 0x2060c0f50001 0xbd400040c585e2 0x3e6179800081eb 0x78a07dc2f70001) (w 0x8413341018042 0x46e0108262820f 0x209bc02103bd 0x794000414184de)))) (q (q (q (w 0x52617580008287 0x20abc2ed0001 0x19e4000415b8b5a 0x5a6150800082cb) (w 0x20b9c6ab0001 0x2b3c000417785ba 0x6ce475800082fb 0x20dbc9450001)) (q (w 0x1c1c00041bb873e 0x7461d48000839b 0x20eac7170001 0x1cac00041d78e32) (w 0x77619b800083b3 0x2079c02101e5 0x2e4c00041df842e 0x78e3af800083c3))) (q (q (w 0x20f2c3530001 0x4ec00041e992ee 0x7ae1aa80008277 0x20fcc79b0001) (w 0x26fc000421188fa 0x85e2568000842b 0x210cc3910001 0xdac000421d88ce)) (q (w 0x8b61bc80008457 0x168a103c2070001 0x214400042318042 0x9665698000849f) (w 0x212dc7cd0001 0x42c000425d8cda 0x82610480008217 0x2130c3a70001))))) (q (q (q (q (w 0x842e841cb8396 0x806100800084c7 0x20c9c1930001 0x67400042658666) (w 0x99e1a08000833b 0x2005c00b0001 0x23440004269851a 0x9be1df800084db)) (q (w 0x213ac9ab0001 0x2b400041198232 0x37e06f8000815b 0x722000c06b0001) (w 0x84027406b8042 0x6160108184809f 0x57a0e4c0211461 0x84081415f8042))) (q (q (w 0x20455e85548043 0x1c6a081c0a100fe 0x294296427d8a36 0x9241d142838696) (w 0x1e04011871a8493 0xaf40ce428b8e9a 0xa46125833e851b 0x18ac338845f04f9)) (q (w 0x63402881331656 0x9bc03088d70522 0x2aea13ec0f905f2 0x27aa149c1330892) (w 0xbe422f429f957a 0x1a9c14f8b2b0c56 0x9f454e83df0936 0x8a13ec05f01f2)))) (q (q (q (w 0x14150c7310e82 0x106c21f42a78c52 0xc9440b84430ffe 0x4cc31482a08567) (w 0xa2c3ee80050566 0x36403284930bbe 0x1af4138427d84fa 0xa4a138c06114f2)) (q (w 0xfe413882938bd2 0x9f41a583e107be 0x2af2138c05f099a 0x140406a8b67088e) (w 0xd2400487e1064e 0xcc42a483cf046e 0x17c0e78b2b0c56 0x5cc46b813300c2))) (q (q (w 0xe0c0c1850d051e 0x9cc0a48a790a7e 0x1841e6839300be 0x261378271014a) (w 0xf7c06ac5670c4d 0x94c02f8009153a 0xa4a004c271014a 0xa4454e828307be)) (q (w 0x2940a4800903ca 0x2602f84cd04e2 0x19416d87dd0515 0x5ce004802501b2) (w 0x3ec17c80d70455 0xe6416d422b818a 0x240b9822b009a 0x208402983148013)))))))) (q (q (q (q (q (q (w 0x5ce1c2882080a7 0xa9c14540098012 0xab2115c4930bbe 0xc5c0db800b0352) (w 0xb6c12381bb018a 0x2e02f81e70422 0xb920dbc28d0011 0xf7c24d86a7094e)) (q (w 0x2c3d4800b153a 0x5040ea820a83cf 0x6dc00584cd03ce 0xc9415b400b8012) (w 0x2c16d80a50352 0x2cc10041b78012 0x756595867103fe 0x35c0ea82f90189))) (q (q (w 0x91c048824b0376 0xa340328bcd036e 0x26004800b0352 0x2e030859b0771) (w 0x5452a858712b1 0x3e200ac74b0466 0x8dc005406184a6 0x2f743bd400b8c72)) (q (w 0x1cd2048c7850efe 0xe0c33140c58c72 0x6a602f802481af 0x8620dbc4cf02ed) (w 0x75624982c10c66 0x624319857b021d 0x1e043bf84930cee 0x2402f850f03aa)))) (q (q (q (w 0x18e2029c05f00a6 0x1d5c3e286eb0502 0x18cc5a986ca821f 0x114c22782890a32) (w 0x19dc24383d90926 0x1e0439a877f0dc2 0x2401d800b0e9a 0x1b2a005c03b1042)) (q (w 0x117c26181f1133a 0x1d5c3e287c90f96 0x124c319877f0f5a 0x12fc40f8b2b0ce2) (w 0x108400a813283cf 0x124c1608639046e 0x7dc2fc813683ff 0x24402d81f10946))) (q (q (w 0x1e043c3877b0ace 0x124c2ef81e703fe 0x12fc34b8b2b0ce2 0x7c44ce80dc8123) (w 0x1d043a2873b1182 0x19c404887350e62 0x2425f881f1656 0x218a048c0530016)) (q (w 0x183c0508195020e 0x19cc4c9804f0d96 0x1f24160845f03e2 0x18cc3d687570f8a) (w 0x2cac33884930c36 0x1ffc0cf81e4809f 0x1124099811701b2 0x8dc17c86770886))))) (q (q (q (q (w 0x124c319863908be 0x1124416404f809e 0xf5433b861d1316 0x1dfc3bd838907a6) (w 0x13e02787810f0e 0x29641ea83d305cd 0x1cec5f58bd9086e 0x13c3a0873f100a)) (q (w 0x127c33884070122 0x14c00580091656 0x13e146800b82e6 0x14e00484cf02ee) (w 0x14c0fc800101fd 0x14e005800900be 0x1d4c3d5844906e1 0xc241f2876c8123))) (q (q (w 0x1874273851f0a32 0x144c1e9805b07aa 0x2abc55880910712 0x1a5c24985df036a) (w 0x24624d86a7097e 0xb9400a824b0375 0x150c208401584ce 0x208407380150122)) (q (w 0x14c005800901ce 0xb941324015809e 0x14c26680150282 0x6a2004c00b0012) (w 0x9fc182400b80da 0x1ea4004806d002b 0x2408c800b00da 0x18c13082aa8017)))) (q (q (q (w 0x2704087404f836e 0xc4099803b1566 0x4c18280c101b2 0x2408c800b0556) (w 0xf9c1d081a08077 0x19c409981f303ce 0x126c35381b51656 0x2c01d8119009e)) (q (w 0xb1402c400b8012 0x4640a381330756 0xe52005c0090016 0x45403681190702) (w 0x2403681190266 0xec0a384188077 0xc201dc00900da 0xff2027c00903aa))) (q (q (w 0x4c18284cd014a 0x13c1d782ab0232 0x2e004800b0076 0x2fc412984b301f1) (w 0x1741c081451116 0xe5421b404f8012 0x3042528ab31296 0x19c40998031009e)) (q (w 0x464005803b1656 0x2e00483ff0012 0x2600581930011 0x2e0a489ff0abd) (w 0xee5b389930e29 0x632027c0651799 0x22029c1430492 0x6b41174059852e)))))) (q (q (q (q (q (w 0x1c6c070848a80bb 0x1cd43c3877b0efe 0x2426883b480c7 0x376012809180be) (w 0x5a42a3813d04f1 0x39e0538431007a 0x1407388a5102d 0x3e417c896d01be)) (q (w 0x3c14340df8266 0x2c06f806f80de 0x2a7429683df07f2 0x3e402f80590012) (w 0x1bc0c6400b81ba 0x18e06d806281bf 0x2c031805101bd 0x17c00480f905f2))) (q (q (w 0x792005c0590286 0x18e004814900de 0x2f34410805100a5 0x37403180f90016) (w 0x9a41cc805c8017 0x5a2005c0090016 0xed43ec81110a8e 0x14c115813280a7)) (q (w 0x24400580d900ca 0xae440a40538012 0x107c54b85570536 0x151c1ab81690886) (w 0x4440c684ff0a0e 0x55c0a183b500de 0x24048800b014a 0x14e029800b01fe)))) (q (q (q (w 0x6b41ed804115cd 0x2402c800b01b2 0x2b92020c0530266 0x3b45ff8bcf0762) (w 0x16425f86970006 0x2c02780a5039e 0x2e02f80910082 0x3c020c54704f1)) (q (w 0x2416d81ad046a 0x4c0e5400b8016 0x50c26884f906be 0x2400581ab00be) (w 0xabc0ee86168027 0x4c117822d048e 0x4e004800b0356 0x56c12e80410649))) (q (q (w 0x2400581ab0026 0x51c1ad8b8a8017 0x46405680088027 0x50c06f40418016) (w 0x2400583c70012 0x222c0b584a4809f 0x127c43a82f9078a 0x60c0f28051002a)) (q (w 0x10402781190266 0x79402880130016 0x13c0c1800b0082 0xf6c5c580a88027) (w 0x4c06081ad052e 0x2c08c80090266 0x11aa004c00b0326 0x126c2d582a506a2))))) (q (q (q (w 0x10bc0c2812c8017 0x95c15d82a48027 0x16bc2228012802b 0x4e25f8887093e) (w 0x13c426a817b01d5 0x284068834909de 0x65c25f881f012a 0x4c16082a9007a)) (q (w 0x126c2d581970a1e 0x166415440418012 0x1d4c00a86391152 0x126c2d58b950f5e) (w 0x176a027c0450096 0x13c02081330582 0x4c0cb849b0b56 0x3c2020c0090a1e))) (q (w 0x10ec2c0805386ee 0x159c160845f0362 0x1043ad87cf1636 0x93c595862b0d5e) (w 0x14c2c14041899e 0x18ac357845f0b02 0x538582 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,100616723734642),(1,1761313),(2,1277980),(3,15054128486196711784473),(4,46),(5,69519064483546403141206063),(8,129208120172658),(9,32040334496790677473714190),(10,1396179110094872614),(14,1058472920119418994),(15,13893034017),(16,2312442299751138332531257260654624),(17,450378656582443034),(18,100066967896179),(19,7933032308978427805810),(23,6714970653592272502815),(24,12215115830),(25,986336149297684502),(26,130869909538296972857040910),(28,981902929555538035),(29,11806735949178182303774),(32,581901338414182124368947314719),(33,12282405043),(35,6774587278111732264380130509602830),(38,12148170866),(39,4178627023285190653211969224695823),(40,12685058205),(41,1020097654983508352001684815904),(43,15772000427),(45,10551947481160811274251),(48,12617728051),(50,14698127515),(51,927827291051507744),(52,986336150841196575),(53,34457595844717575797997599),(54,14698143899),(57,32989040082969),(58,25502195772),(59,704545),(60,3568508561317665567574710873074544053856681994),(61,30225064149929771279728650),(68,11437445244293988343833),(69,47833453633558),(70,396347006932828201),(71,127558852731063),(73,14832001084),(82,12013887643),(85,114852232985451414269100104),(88,118208171581585),(96,10671595675),(97,65890700316498841330507798),(98,819741996821512222),(99,463918595677175822),(100,391843957598060575),(101,940940819609137157933581934624),(103,963870381922762784),(105,986406528108871734),(106,7718191154),(107,190229135450138),(113,8523382168583398432918),(117,30224879637448639662669839),(119,30226576909051203105972258),(120,31738066351074601834184738),(121,8043185755498802724874),(122,12617859226),(123,66196584524002406340755478),(124,12617924762),(125,11946770586),(126,15089887040847741313058),(128,1342130966025822218),(129,916146359717950851494646571027),(130,14430052505),(131,1378164161628233746),(132,15503999119),(133,8633923003842873409583),(134,1058472920589451378),(137,87421510402193),(139,968323949811458074),(141,1378131176279400466),(142,8523382169683648700569),(144,1040418382992457758),(145,196819494412326),(147,1053962174002225353),(149,1288047087694594070),(150,1288047087694594062),(151,1288047087694561294),(152,257521754121006790632089600032),(153,1753174),(154,126454307012669),(156,1058472919313989746),(157,118208171581593),(160,12282388594),(165,119309226369078),(166,118208171557009),(167,111829918476949987696984103),(168,1058472920455176306),(169,69521278376587312035520538),(172,1058470171944542378),(173,100616455241842),(174,1053969869845168300),(175,1072090532207275337998464704534),(176,123323420558923465891250201),(177,995413729242972310),(178,12349530226),(183,127007485706326),(184,510079051633395754579089604622),(190,120960977617053),(191,14905419600110310195234),(192,65894057745517999250931744),(194,262474420197709230964178378775),(196,522475837602881568),(197,71032472544631137439498354),(198,12081004712),(204,6126015639875505131857889691025419),(205,1324114369164148775),(206,14362992823),(208,517972237975511072),(209,118211594543287),(211,3691380761),(217,12416622746),(218,1666451723256750181),(220,963870381989871648),(221,100617327837352),(223,130869909533786226404089873),(224,100617193595030),(225,101716906573991),(227,409845160357314579),(228,282280554353289553171869614098),(229,1049439330035351702),(230,134154512949362),(232,1040432681274671254),(235,1058449278807416946),(236,124257230577778),(239,129204227383441),(240,851272699154243614),(241,15168102514),(244,10738720925),(245,128654807089199),(246,8080367521303252688919),(247,128654404575279),(248,1837662168725184544),(250,282282671412495580549855133728),(253,34458075604196274656034848),(254,1040453024588947570),(257,124523049178988697696329757),(258,8043600154840147886167),(259,100615649935474),(260,100616924930162),(261,124256894992498),(263,264946977058585738679398121486),(264,986388935117963421),(265,1040450275407134856),(266,968375087236636827),(267,12684951709),(270,12281856078),(272,3221594144),(273,3689560502618242146321),(280,282280554021248159845097685010),(287,824258247879999602),(288,203417369485362),(289,224307083714632),(290,7600878300365559554063),(294,710612645309557085834171400224),(295,15772434605),(296,58830448975883),(298,13892780121),(300,100617461899414),(301,12282093682),(302,13356163186),(305,1992482575181083197450),(306,1017933376915955826),(308,12148097178),(309,106389161830705173692039178),(310,120408470012063),(313,100067639189619),(314,113810125070481),(322,7718404188),(324,50581561671711),(330,247615512838154373681889140763),(332,963870386016690230),(335,111834272426507672302010422),(337,247724370401951767),(355,7139655792371633129678117485674521),(357,25841274978329),(367,3758481453),(372,119311441690777),(385,129207784546474),(390,6107619360),(400,124259512541298),(404,13873563895874768879689),(405,871572053277185615129012264992),(418,8523382168583801094294),(430,128654740119599),(436,127005942538393),(438,16617195842202879167547792129278599191),(442,168777316712458),(445,930985919947561027490688991286),(451,15532671977602480005158),(455,96722773211589328304013344),(458,14362542169),(462,1040449724912812182),(466,11142315362309238022189),(469,12214255649),(475,1540279456911474758),(477,963870386419859479),(482,4026990624),(484,127008022913113),(488,10671587361),(502,2332742054721878788405404268511246),(503,12470404365078758055954),(504,1558296054712582170),(505,986406526230118514),(507,118211795902578),(508,120410819158130),(509,120410953375858),(510,1017933376915914866),(512,986399382491603098),(513,355810211233259546),(515,3514715),(518,130872971697813208642543630),(519,8486470635247989735440),(520,569518312424578215683681878046),(522,1540279456911376406),(523,1540278906820018198),(526,7718232120),(528,15975272211790069760031),(529,986399382491619485),(530,995359293350281248),(535,17594266599438),(537,3221487645),(539,6174736416),(540,16443408564),(541,7718240312),(546,166029410197518),(556,968391028141899890),(559,175925887426592),(564,463901001343385614),(565,30790016974870),(566,47832447205401),(567,7785349176),(568,32342455257719094366240786),(575,986405979695562867),(578,8744743097464490475634),(585,432),(589,420),(590,416),(591,428),(593,7785373756),(594,12987435655186334015520),(600,222653386473482),(601,12684034080),(602,355810211233259542),(607,424),(613,129208120270962),(614,15705358563),(615,15436898419),(616,15705333875),(624,1040451924875927666),(627,224852409729034),(635,69823804902827260046139414),(646,128108541313192),(653,193519885221917),(654,58830449360938),(655,213857293451274),(658,17594266632214),(662,8634062633025789968498),(665,1824007879146070043),(667,255045873156951779398740230154),(674,32947139636544433371283490),(679,93468958605373),(688,134154512908402),(689,222657816272968),(700,14942074387581001416719),(702,1040432130579177617),(715,5905973277),(723,1072086298937728802744458010638),(724,15089887040847405711394),(725,3449143),(727,3514655),(729,63779392733266),(730,1058473471284658290),(735,968374537346556018),(743,15772377295),(746,3383583),(750,8195034411022887072626795648139296),(751,3547423),(755,26297162157928485549760538),(758,3186983),(761,3186987),(762,127008090284191),(766,11437499269896189689875),(767,927828394320977935),(769,3547439),(772,3186995),(778,7718273084),(781,3547447),(782,409868250168680467),(784,896303953507817708089764036648),(787,63779392602162),(788,10551929453568162258970),(792,97024377391581003019190294),(793,3547457),(796,3691380768),(799,12282306713),(801,3318099),(803,30224916589484681816432654),(807,3514703),(819,4026925088),(821,48384350765078),(823,1058472916629209118),(825,21475270688),(827,6107627552),(830,100617260548239),(836,5906038813),(842,3416427),(843,3481963),(848,981902930159517811),(849,3383667),(851,3449203),(858,79172689879056),(860,129208187412594),(861,14430101663),(865,14430101649),(869,1842027227269890082),(871,127008023109791),(872,26391433527334),(878,10671570977),(879,1630397080533745738),(913,986407080079573106),(921,10738720922),(951,517962339686219808),(964,113257550340174),(980,8634062632476034154611),(993,70730241089731879131857010),(1009,127008090284185),(1011,8486484121853924925523),(1014,517973337956999210),(1017,3449209),(1018,4026990640),(1020,14497276111),(1023,14497276047),(1026,119857371389982),(1032,12987489725870190493728),(1034,6980042808),(1035,5905842205),(1037,127008023109777),(1038,14564303000),(1039,3481959),(1040,10604380193),(1042,127008761372879),(1043,6973639401789924311054),(1045,1058466873409683663),(1055,1245217),(1058,87421644644385),(1065,12618090908207934595091),(1071,517964540588556320),(1072,968374535870169230),(1073,170427993702438),(1080,30789479956497),(1081,193520154116128),(1082,3514721),(1084,522467588580966432),(1085,517963988148158493),(1086,522468140215926816),(1088,10551893420373096783894),(1091,3481903),(1093,12215058489),(1096,176479401607224),(1106,117659958714422),(1107,3416445),(1108,14315123789751940145186),(1114,127008023109774),(1115,109411771653782901061181479),(1119,13892845727),(1120,8633787858466026315806),(1122,247616118444883924500303011850),(1123,8486322008206566809616),(1131,14430101646),(1137,522468138336845856),(1155,203417369329714),(1156,13892837530),(1161,927827294809686048),(1170,13208332681418425950255),(1173,129207314800782),(1177,1441182120482701329),(1189,10671562897),(1190,824246703410585742),(1191,1058466323049865370),(1194,3449191),(1200,12416557208),(1206,819741997626818590),(1218,287),(1225,175925618802717),(1228,85772108242972),(1230,1612345298024587305),(1231,1040449725517127830),(1248,517964540790104090),(1253,3758489632),(1258,10551749296938616569873),(1259,14905419600110645796898),(1260,3514711),(1261,30789479899153),(1266,14497276114),(1274,208914927550524),(1279,16443408573),(1281,972895730301067417),(1290,129207784661197),(1306,526977238139502632),(1314,127008090284215),(1322,118761685827751),(1324,193520221216800),(1326,53199119357155449502834830),(1328,1396146124410445865),(1329,129206509478086),(1332,3652689537967054798858),(1337,1058472920723677391),(1343,13893156879),(1345,15503843473),(1355,14430126223),(1358,1053962723422486682),(1359,128107534688406),(1362,108203104088588605979025455),(1365,118210855952538),(1367,128656686055530),(1369,14631010397),(1374,8634112154473641828406),(1381,12322780866295170981919),(1387,113260167823388),(1388,12349530255),(1389,824246153520562329),(1396,968374537144442910),(1400,124806650757288),(1418,927840490828922958),(1427,85771571142672),(1429,413),(1451,113260167282749),(1455,8043600154838469697559),(1459,100066161795102),(1462,11806735941475158581280),(1463,119856431865872),(1465,31738066224962816346284066),(1477,10470162465),(1478,128658095661223),(1482,113261912113209),(1483,539769061058762446553242501160),(1489,10604445729),(1490,113259898937422),(1493,113260167405646),(1504,119860592615502),(1510,10604478497),(1512,126454441230369),(1513,12618036865563303231567),(1520,1062975969319846056),(1526,311),(1536,128653464518689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xbe42d5806110c5 0x2d9c0cb83c50936 0x10600480410e8a 0x1dfc565894f1729) (w 0x13a4299802d0b02 0x1e043a6853709ca 0x8a40158100805b 0x189c2a883df005a)) (q (w 0x22a42f986090236 0xd403e823913ae 0x1d34287842f025a 0x193c2d784930f02) (w 0x221c59586af093e 0xb624d86a7097e 0x1dfc1e683830c39 0xf412280eb1256))) (q (q (w 0x2cac3158673005a 0x1e043c287350ace 0x10600480410e9a 0x12c44ce84d502fd) (w 0x76c0e984c3154a 0x111423480130206 0x12fc40f8887085e 0x16ac0cb80150d4e)) (q (w 0x13542c040598936 0x40c16080eb00bb 0x126c3538b2b0d5e 0xa940bc80590ace) (w 0x126c2d582c10552 0x8ec0294059832e 0x1d6c3e785670c72 0x1660048b2b00b2)))) (q (q (q (w 0x1474298802900f5 0x97c23884690fda 0x65c4ce8551002a 0x1d142b387471182) (w 0x207c02c87310e82 0x126c35385ab097e 0x231202cc0090053 0x9ec30a8591075a)) (q (w 0x4b4128808704c6 0x154435f849f0b5e 0x207c194849b0d4e 0x17e59586af097e) (w 0x139c13d82430c29 0x21c02f804504c6 0x159c3c385510652 0x1e1439a829f157a))) (q (q (w 0x1a9c02c874d0f02 0x12fc24d86af103e 0x10600480411656 0x29c0cb82c10551) (w 0x126c2d580770756 0x18e0208bd10012 0x18c03b8b670839 0x73c13440418082)) (q (w 0x1be0cb86d080c7 0x1ee25f88870449 0x18e411d8b2b00a5 0x1f3c3ad80090ace) (w 0x2a605085fc8123 0x13c41a48a7f009d 0x8ec11c80a914d2 0x9dc00980450c72))))) (q (q (q (q (w 0x207c0cb850f0082 0x24424d85ab097e 0x18c03740a98012 0x218c028806080c7) (w 0x65c02080a90076 0x126c2d58b2b0c56 0x1dfa028c0090122 0xf412281a11256)) (q (w 0x1e042878277005a 0x1042b380090e6a 0x164016c0510f0a 0xe0c36f826880a3) (w 0x1a5c01e8245079a 0x17a02cc787097e 0x1a9c02c829f0ace 0x1e143c0874d0936))) (q (q (w 0x1443c38abd0e6a 0xb60208009005a 0xeac004806317a1 0x1072020c041005a) (w 0x1040168077063e 0x121c0658872805b 0x175433885d7114e 0x14c0de83268083)) (q (w 0x18ac2b382c10b02 0x4b42ec85d50fe6 0xb406c87cf0eb6 0x1663f385e680a3) (w 0xd2402c86c30265 0xfc378892b079e 0x100c3d98051007a 0xfe01680d90012)))) (q (q (q (w 0x3aa028c56700a5 0x3aa02cc7af0ea6 0xd24492817b09a6 0x143c009803d079e) (w 0x149405084bf103e 0x149405080590012 0x24201803f0026 0x4e287802d01b2)) (q (w 0xe0c39f880507e1 0x3642958159007f 0xf3202cc4cf005a 0x11a401e892b007e) (w 0x3640048059039e 0xea01fc745005a 0xc0c295839b00ca 0x133c0168469039e))) (q (q (w 0x101c01f8b2b0c56 0x4c0048745093e 0xa9412f84b08077 0x1240628b6713ae) (w 0x5401f873b0076 0x127c24d84070b56 0x1cc43a08745032e 0x1dfa009c0090026)) (q (w 0xf449583cd01ae 0x1dec2d78407025a 0x4c39a8403093e 0x4e01680d90012) (w 0x3aa00ac0090052 0x4b408187810e9a 0x1a9c00a87350a4a 0x364249849b0bbe)))))) (q (q (q (q (q (w 0x4e004802d0026 0x124c2ef862902dd 0x13c10f8638802b 0xb610f82a88053) (w 0xb201dc2a3044d 0x174028403f8c36 0x8ec35782c10ace 0x2cac301803b088a)) (q (w 0x138c004842f0926 0x12611d80508077 0x100423d8b570849 0x13e071833b072e) (w 0x31201dc03b0025 0x2cac3a087310092 0x138c004803b0093 0xa4004403b8026))) (q (q (w 0x138c00480490076 0xaec4c940298026 0x11c4114403b9152 0x4c45a802880a3) (w 0x11240614059807a 0x29cc350405d8266 0x10bc04a80a70266 0x10ca030c0130052)) (q (w 0x1d5c079851f0076 0x4cc429841707ce 0x24ac02c8349036a 0x18cc353812914fe) (w 0x124c24d801513b2 0xf40098029093e 0x560048061008a 0x134441280690265)))) (q (q (q (w 0x4cc053805c8077 0x5426888250076 0x2402480130052 0x3f200ac01309c6) (w 0x124c319802f0ce6 0x1d3401dc1f10053 0x127c43a87350f02 0x12600a80090ef6)) (q (w 0x4cc452837b14b1 0x2cac33886af0ace 0x540a580490ff2 0x1c12009c01309c6) (w 0x5615c82cf06d2 0x12c249840d0969 0x69402b818c8093 0xac415b80fb0366))) (q (q (w 0x176339829480b3 0x7c2030c6cb02c1 0x17c2d9406381fa 0xb1c03083c480bf) (w 0x18624f887507a6 0x8ec16386cb0645 0x19c4003c0070472 0x66c028406f8c56)) (q (w 0x14611d88a90bda 0x94c48383df0689 0x17b40cc405980b2 0x8ec4eb88a90962) (w 0x1d40774091888a 0x2dcc2c083190c2a 0x2cac35f86af07aa 0x159c24986330ce6))))) (q (q (q (q (w 0x124c30184450092 0x24025801309c6 0x2b608082288153 0x93a048c07d0121) (w 0x10fc0e882b509ea 0x21f447184430572 0x142061c56d0616 0x12c2498603088a)) (q (w 0x114c22780aa8197 0x229c3f983190b06 0x2ae2eb85d9049a 0x21404186a7120d) (w 0x4bc09580eb0936 0x34611c823b0156 0x2e9206bc01502e1 0x1fcc02c8583016e))) (q (q (w 0xc9c315862f0d46 0xc9a06dc567002a 0x112431880dd802a 0x5a06fc0db0f56) (w 0x6bc1b380bf0036 0x77c07c8043031a 0x21e4099800505f2 0x37c3d6830d01c2)) (q (w 0x159c28780d101b2 0x5e00487af0ea6 0x4ac2ea862b01b9 0x35c01e85ff002e) (w 0x1d4c3d7800901a2 0x4c28780a90ace 0x160c0278ba4802f 0x27d40ef8baa8037)))) (q (q (q (w 0x6c15c831903a2 0x16435186af0d7e 0x2411e86e70ace 0x153c5d5885e8037) (w 0x96458a805703be 0x27422487050afa 0x30c14a404f812a 0x4cc00d8bc10f5a)) (q (w 0x1d4c3d780d9009e 0x2411e86e7012a 0x1fc04089068037 0x4b424d80eb0d4e) (w 0x8e411d80ab0036 0x159c3a987af0012 0x2244193401b8a1e 0x13e3d58449002a))) (q (q (w 0x36400d856701b6 0x6bc0e5808e80b3 0x4cc17c80f500ae 0x1643d6830d10f2) (w 0x6c04a856701b2 0x2d5c221876e80b3 0x36c0328a45002a 0x60200ac567009e)) (q (w 0x77c0e882b90792 0x4cc4ea80050dce 0x1eb4186804110f6 0x25400d8059002a) (w 0x1ebc004850f002e 0x5600980a90ace 0x3ac0428083120d 0x126c3538525085e))))))) (q (q (q (q (q (q (w 0x4a403e8050802f 0x1fc04086268037 0x6c2bc812c8083 0x6e00b804113ae) (w 0x10400d80eb0c8d 0x180c2ef8673002e 0x543da84930c66 0x1ebc271829d0012)) (q (w 0x4c05485670ea6 0x169c3398090802b 0x180c22286330f9e 0x1f41a780468037) (w 0x10142a28284808f 0x46c48383ef066a 0x275c45486430c12 0x11142d382390476))) (q (q (w 0x13e31986730c06 0x1d42c083190091 0xa74023804f09aa 0x1afc357849f0c9e) (w 0x111424d86a71656 0x1f424986030096 0x11e2b384b50806 0x22a429b85f30159)) (q (w 0x180c22285a70472 0x12413182408093 0x6c339804700b6 0x12d4201844500fa) (w 0x127c2d7829d0096 0x1a9c24986030c66 0x6e28780090936 0x154421484e50afd)))) (q (q (q (w 0x13c114811b120e 0x22a4074802b0c12 0x16bc09685a70092 0x2cac3578603093e) (w 0x18cc339849b0d4e 0xae00b80410926 0x1e2400b804101d6 0x6c3d987af0ea6)) (q (w 0x6e004829d0a1e 0x1f3c3ed80cb0b4d 0x124c301804b088a 0x11e25a840300fa) (w 0x111401584c300bd 0xae2b384930c06 0x1f4c120825104c5 0x19cc023802b09a6))) (q (q (w 0x12d4201844500fa 0x124c30186330096 0x3aa023c49b0d4e 0x1e2401580170082) (w 0x11c3d987af0ea6 0xa7400480150036 0x16a40f840158026 0x1d043988062802f)) (q (w 0xc3c16680168037 0x19cc00d86671396 0x127c24988750c66 0x2439d87410e62) (w 0x21c435a4015802a 0x2b6412982b90aa6 0x2fc46b83df0cfa 0x1a9c00486c30346))))) (q (q (q (q (w 0x67400980150936 0x554009c0150026 0x6ec02b87a8802b 0x15f410b821101f2) (w 0xc5e68ba300ca 0x1cfc2b384a2802f 0x10ec5b3831b002e 0x5454180770892)) (q (w 0x5f200bc0131042 0x2f4c18d83df0126 0x1cec224843b0822 0x127c4ec8bcd0006) (w 0x1dc00a80170e8a 0x2d9c21d40178026 0x1dc00b8449003e 0x3e2009c0150026))) (q (q (w 0x7ba00ac26d104e 0x7ac0128273030e 0x7e36e8012802f 0x7e00f80c107a1) (w 0x2662015c31115ad 0x2c455984371326 0x127c43a888b1022 0x244a020c4930c66)) (q (w 0x42422185230846 0x3405d85f5073a 0x11c11e88c6808f 0x124c03d86030452) (w 0x2ec0a68145007a 0x4c01281cf0012 0x252c04a80f6804b 0x10ea023c1330226)))) (q (q (q (w 0x12940b3888b072a 0x11c399849f10ea 0x9600980250266 0x11e05d8aab0071) (w 0x13e09983950409 0x13c4a5832b0e65 0x127c43a80470266 0x2400b8013004a)) (q (w 0xf7c12980d4802f 0x21840068a97056e 0x9600b8013017a 0x148c28482110949) (w 0x3c08484fb0266 0x31c373400d801a 0x15fa023c6e90de2 0x1eac1298449029e))) (q (q (w 0x89c00a87890f66 0x34023823d07ae 0x21d430186af0d4e 0x127c2498b2b0936) (w 0x11fc0a28383007a 0x2401280b90226 0x1292006c0170026 0x1ee200ac81115b6)) (q (w 0x1a9c0da80150342 0xe424f849b10ea 0x2e40898145001e 0x5c009850f001a) (w 0x2a7c0e0815c801b 0x207423182d712c2 0xfd40218ad9019a 0x7ac0a2813f0ffe)))))) (q (q (q (q (q (w 0x2405c8a9d0f52 0x9600680170026 0x1ee43df8ab307d9 0x545578adb0f56) (w 0x111424f88751022 0x1a9c0da84930c06 0x3c01c81090936 0x2e40898145007a)) (q (w 0x5c00684d1004a 0x4a006c0130012 0x1852006c00d1212 0x2acc020894b0056) (w 0x4c006806d0182 0x1d5c0118724801f 0x1a9c0da8ab31382 0x3c00ac1330936))) (q (q (w 0x3403680c101b2 0x264c002400f8026 0x18cc06082150572 0x129409940178926) (w 0x21d400b83951296 0x304559849f086e 0x3c009800d00da 0x3c35d8012801f)) (q (w 0x30406c8014801f 0x3c009800d00da 0x3400f8012801b 0x21c459383c4801b) (w 0x25406c8206801f 0x8740048881025a 0x874004804b001a 0xafc3bd4013801a)))) (q (q (q (w 0x142435c40158e0a 0x132c127801d031a 0x1e0400386fe802f 0x760af8492800f) (w 0x78a00fc2390041 0x2011c00d0996 0x340b24025839e 0xe601780088057)) (q (w 0xe438281a70ef5 0x3a4385826a8073 0xfcc0038b5f0136 0x36403e8095088a) (w 0x12d443a86330c06 0x12c24f84930806 0x10ba003c00d0012 0x1dec04d8021043e))) (q (q (w 0x1c3d787530e0a 0x3401c82391116 0x1aa003cba30012 0x3425a877b002a) (w 0x1c09983bb0012 0x1bc0d340079746 0x1cd43a087311656 0x2e8c00386f90e76)) (q (w 0x88403040078012 0x1d0437c82cb00de 0x2cac2d780130e62 0x3410e8009093e) (w 0x4a003cba3000e 0x340084015930a 0xe620781348023 0x2640bc81230391))))) (q (q (q (q (w 0xe40cb82a9054a 0x276c16580730472 0x3400482bf034e 0x2554249861b0006) (w 0x65c01040398936 0x1c2c37d870f061e 0xe601c8041878a 0xc400180090022)) (q (w 0x1b42964043801a 0x13e1888004808f 0x19c400188110162 0x341e280471656) (w 0x1c44580430006 0x11bc2c58a588007 0x20fc5958671078a 0xc1ca81331116))) (q (q (w 0x10e07887f48007 0x1452a84430d11 0x56c10380c104ba 0x50409280bd15d2) (w 0x1a240024047801a 0x81c15880c10572 0x50402383950172 0xe0018007001a)) (q (w 0x1382003cb8d02b5 0x173c0014047801a 0x1c3c0c2811680b3 0xa02dc09b0df6) (w 0xdbc0784047808e 0x2054165808b078a 0x1d343c086ff0532 0x11c09983bb0192)))) (q (q (q (w 0xef410e888b0012 0x11e271800d0006 0x267c09383f708c5 0xd8453f842f012a) (w 0x17e00681510ff2 0x4e402681c50319 0x1361b283fd0b6a 0x170c2ef804500f1)) (q (w 0x1e0437f82990c56 0x2cac249842f0e9a 0x17c09983bb00d6 0x8744458009008e) (w 0x1160068003077a 0x842c48a35116d 0x127411c80530d2a 0x3144b682cb1656))) (q (q (w 0x1d0437c87350242 0x2427180450e62 0xc1de821d1116 0xfc2174021801a) (w 0xfe00484931396 0x1dfc21781c701d5 0x16401f874d0f02 0xef410e888b0012)) (q (w 0x20aa022c00d0006 0x11e04a83fb02c6 0xc2c09680e90091 0x3ac24983c50bbe) (w 0x1e0437f8785012e 0x11c5af805b0e9a 0x222c004850f008a 0xc1de821d0042)))))))) (q (q (q (q (q (q (w 0x115c33b4045801a 0xaa437f877f008f 0x244e5842f043e 0xef410e84930c36) (w 0x1bec0e44059801a 0x26c050800b0e16 0x1bfa005c00d0012 0x1645af800b008e)) (q (w 0x272c1e282390476 0x2402284cd0642 0xef410e80211116 0x3aa005c00d0006) (w 0x10bc292866b010a 0x3243a687810532 0x2400581330776 0xc1de821d1116))) (q (q (w 0x7c062400b801a 0x3400487410e62 0x1d140cb801f8e6a 0x840058735008b) (w 0xef410e80091116 0x222005c00d0006 0x2e8c005402197da 0x304541800e8017)) (q (w 0xf1417c800901f2 0x14c2c58436801f 0x27c0ba870b04aa 0x3c129846b054a) (w 0xf144e5861b0476 0x1b3c0998b2b0926 0xc444584e30012 0x2c00683bd043a)))) (q (q (q (w 0x222c01c400f8006 0xef410e800b001e 0xc60018009001a 0x1d6c33580870391) (w 0x27c226846d0f9e 0x10400680090042 0x8e411d80310266 0x87444583c51396)) (q (w 0x240068003077a 0x9d438d400f801e 0x21c41e286e10622 0x874004888b001e) (w 0x2c0068003077a 0x57c3d94003907e 0x240068493096a 0x3400e80088017))) (q (q (w 0x760df86e0801f 0x8609980a70015 0x10841a486650829 0x29c160844909ee) (w 0x34337800d0996 0x84a018c0110266 0x1b8400b801907f2 0x2854018877b07ae)) (q (w 0x342658011021a 0x8dc2cb40178006 0x10e40c1850d0a92 0x19405280050ac2) (w 0x1164242818b0886 0x2d44f2810507e6 0x66001800d07f6 0x1e14452834f03f5))))) (q (q (q (q (w 0x4cc01087810ef6 0x6600b800d0032 0x6439a8b670089 0x5e2e78009002e) (w 0x7344ff833d17c1 0x75c294820d08ea 0x81c57880570a72 0x2cc31f81e305a2)) (q (w 0x3400b802302ca 0x33c3bf40178006 0x12d418687ac8033 0x240088133014e) (w 0x8ec0984011802e 0xbc1e9857b0aee 0x1dfc3bd81890cee 0x24008874d0f02))) (q (q (w 0x132008c0170a1e 0x132c1278011104a 0x1eca008c017001a 0x863e7875b0076) (w 0x218c26a81790391 0x84011c197070e 0x16ac05082390476 0x2c31c83c510ea)) (q (w 0x24160849f0936 0x21d40f8400b801a 0x1e043bd849f0052 0x2400580218e9a) (w 0xd8c531400b8022 0xb0401f8095004e 0x122014c00d0006 0x15c407480e501d6)))) (q (q (q (w 0x1e140c481170926 0xa43a687810efe 0x4400b850f0012 0xc343e4400b8016) (w 0x64007c0a7001e 0x5c008800b0266 0x2d9c33780448017 0x34004800b0e6a)) (q (w 0x15c29c838e8017 0xb440ec8af10412 0x18ac01582b905a6 0x3400180130baa) (w 0x6c19340118016 0x18ac33885710af6 0x1cfc5958189086e 0x8740088741100a))) (q (q (w 0x3400480170016 0x460aa800b8a1e 0xaa403f82df0461 0x16ac281857110c6) (w 0x112424d881508de 0x19bc3a2819716ce 0xeac00887310e82 0x2c03b800d0012)) (q (w 0x4e05980028023 0x56c158823f0385 0x50400080570026 0x2f340088003001a) (w 0xb431c400b8016 0x16ac25a842f172a 0x100c03340118936 0x1c8c06c80650886)))))) (q (q (q (q (q (w 0x34008809503da 0x4743fc40178012 0x1aa00bc003002e 0x5c09980198582) (w 0xd200bc00d0012 0x28c33980eb00a2 0x124c019862b110e 0x34c0998b2b097e)) (q (w 0x5c3a687810f0e 0x138c005800d0012 0x13641b68b96802f 0x2dcc40a8581089e) (w 0x18ac1e983d50ce6 0x8e41608b2b0d5e 0x221c22286390476 0x14cc2ee401b897e))) (q (q (w 0x6c3d68bc10f5e 0x2cac3158445025a 0x6e31c84bf110e 0x12c09481170f59) (w 0x229c2d780110036 0x138c004849d093e 0x24cc5b74011802e 0x1b0c59584370c56)) (q (w 0x2400887f90886 0x640044011802e 0x460088133001a 0x47c01b82e90fc5) (w 0x83c37080d902da 0x24122877b07ae 0x19ea00cc4870006 0x110c439881b003a)))) (q (q (q (w 0x340fe80190ff2 0x243bf87810e9a 0xbe4188871b0372 0x1e1c3bf84870512) (w 0x4600580170022 0x275c1db834d0ac5 0x3ac0be803507be 0x28c240871b0ce6)) (q (w 0x10dc40b89d90c56 0x127c59580330926 0x1d343c08785114a 0x34190813300d2) (w 0x440058009099a 0x66016842e802f 0x1d6c3e4805d02a5 0x6e595862b0f9e))) (q (q (w 0x16ac00680230011 0x8ec00c80a10036 0xb0431c845f0472 0x2cac315800f0266) (w 0x2400b849b0b56 0xdc013400f8022 0x10bc11b809500e2 0x3940b680eb006a)) (q (w 0x80c02a81170e36 0x19dc37088a508a6 0x1e043bf80210446 0x2cac249800f0e9a) (w 0xc0068009002e 0x14c2c48620801f 0x65c10d82390d2a 0x25b424e8b2b0322))))) (q (q (q (q (w 0x1d04398801f018a 0x1d1c5b387350012 0x56a007c00f0016 0x50400180b70f86) (w 0x1c1054011801a 0x50400185bf016e 0x540074007801a 0x7d40128714802b)) (q (w 0x1cf459586710a36 0x3410e84650022 0x1cf2008c7470e82 0x1cfc33b8449000e) (w 0x2c00780150022 0xdd2007c155000f 0xaa403f810703b6 0x240c88a61011a))) (q (q (w 0x4624d85ab001a 0x1d041b98b730085 0x11bc2b88011102a 0x3c3988b670892) (w 0x2c60080090756 0x8c200ac00700ee 0xe9443182a900fe 0x15c40088015032e)) (q (w 0x12fc23785ab110e 0x1d045b384490936 0x341d5800f0e62 0x240038c0100ee) (w 0x4c0ad400f8016 0x340048229031e 0x4625f8887039e 0x24085835d14b9)))) (q (q (q (w 0x4e00680010006 0x56007863f0005 0xf402581e10025 0x87400080150022) (w 0x51c5e68821001e 0x2c0068009000e 0x1e4a580028003 0x2db2005c16703d1)) (q (w 0x2cac315894b0622 0x4ec00280030012 0x2c25240058006 0xc5958671000e) (w 0x59c027400b8266 0x2cac3158b6d117e 0x2c00380030012 0x2112002c001000a))) (q (q (w 0xc002814703d2 0x12cc0eb40058002 0x3345018265099a 0x252c0d7894d1716) (w 0xb4c0c6825b04ba 0x8fc03680c10572 0x2bc0ad82070562 0x3400080050282)) (w 0x6 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h31 h32 h40 h48 h55 h56 h59 h60 h61 h62 h67 h95 h96 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u112 := (R u48 Z2435 48)
  have u124 := (R u60 Z3071 60)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u120 := (R u128 (R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R u18 Z1094 18),(R (R Z2115 u73 73) u97 97),Z3540⟩,⟨(R u1 Z421 1),(R u18 Z1302 18),Z2329,Z3773⟩,⟨(R (R Z669 u69 69) u73 73),(R u62 (R u32 Z1504 32) 62),(R u60 Z2655 60),Z3924⟩,⟨(R u82 Z906 82),(R Z1850 u104 104),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4042⟩⟩,⟨⟨Z185,Z1141,(R u98 Z2160 98),Z3593⟩,⟨Z524,Z1344,(R (R Z2381 u112 112) u126 126),Z3830⟩,⟨Z722,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2736,Z3949⟩,⟨Z950,Z1905,Z3323,Z4083⟩⟩,⟨⟨Z309,(R u32 Z1199 32),(R (R Z2222 u111 111) u123 123),Z3641⟩,⟨Z565,(R u60 (R u32 Z1401 32) 60),Z2488,Z3874⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1739 98),(R u128 (R u120 Z2896 120) 128),Z3973⟩,⟨(R u82 Z997 82),(R u40 Z1962 40),Z3427,Z4119⟩⟩,⟨⟨(R u67 Z345 67),Z1254,(R (R Z2274 u112 112) u124 124),Z3719⟩,⟨Z622,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3901⟩,⟨(R u32 Z794 32),Z1789,(R (R Z2961 u123 123) u125 125),Z4017⟩,⟨Z1046,Z2065,Z3488,Z1046⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u82 Z1108 82),(R u34 Z2131 34),Z3553⟩,⟨Z478,(R u18 Z1308 18),(R u48 Z2333 48),Z3791⟩,⟨Z695,(R u32 Z1512 32),(R u120 Z2680 120),Z3930⟩,⟨(R u82 Z912 82),Z1866,(R u62 Z3195 62),Z4047⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1155 u31 31) u55 55),Z2174,Z3613⟩,⟨(R Z533 u3 3),(R (R Z1366 u31 31) u59 59),(R u63 (R u48 Z2392 48) 63),Z3839⟩,⟨Z735,(R u34 (R u1 Z1663 1) 34),(R (R Z2750 u119 119) u125 125),Z3954⟩,⟨(R u67 Z960 67),(R u40 (R u34 Z1917 34) 40),Z3328,Z4097⟩⟩,⟨⟨Z316,Z1214,(R u60 (R u48 Z2229 48) 60),Z3665⟩,⟨Z606,(R u60 (R u32 Z1407 32) 60),Z2513,Z3880⟩,⟨(R u32 Z780 32),Z1746,(R u120 (R (R Z2908 u104 104) u119 119) 120),Z3978⟩,⟨(R u82 Z1010 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3445,Z4127⟩⟩,⟨⟨(R u40 Z362 40),Z1262,(R Z2297 u61 61),Z3735⟩,⟨Z633,(R (R Z1473 u31 31) u61 61),Z2610,Z3907⟩,⟨Z805,Z1799,(R u60 Z2968 60),Z4023⟩,⟨Z1058,Z2077,Z3495,Z1058⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u82 Z1115 82),(R u34 Z2137 34),Z3572⟩,⟨Z498,(R u82 Z1323 82),(R u62 (R u48 Z2343 48) 62),Z3800⟩,⟨Z704,(R u62 (R u32 Z1516 32) 62),Z2707,Z3935⟩,⟨Z922,Z1877,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4055⟩⟩,⟨⟨Z249,(R (R Z1179 u95 95) u119 119),(R Z2195 u59 59),Z3618⟩,⟨Z545,(R (R Z1390 u95 95) u123 123),(R u63 Z2399 63),Z3859⟩,⟨(R Z750 u31 31),(R u34 Z1714 34),(R u62 Z2762 62),Z3961⟩,⟨Z970,(R u98 Z1936 98),Z3339,Z4107⟩⟩,⟨⟨(R u67 Z331 67),(R u120 Z1227 120),(R u48 Z2236 48),Z3691⟩,⟨Z613,Z1423,(R (R Z2539 u81 81) u97 97),Z3884⟩,⟨(R u32 Z785 32),(R Z1768 u3 3),(R (R Z2934 u59 59) u61 61),Z3989⟩,⟨Z1025,(R (R Z2010 u111 111) u119 119),Z3456,Z4142⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z1282 u73 73) u81 81),Z2307,Z3758⟩,⟨Z640,(R (R Z1495 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3912⟩,⟨(R (R Z828 u96 96) u112 112),(R u40 (R u34 Z1810 34) 40),(R u62 (R u60 Z2978 60) 62),Z4028⟩,⟨(R (R Z1074 u69 69) u81 81),Z2088,Z3505,(R (R Z1074 u69 69) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1129,(R u98 Z2152 98),Z3578⟩,⟨Z515,(R u82 Z1332 82),Z2364,Z3813⟩,⟨Z718,(R u32 Z1617 32),(R (R Z2724 u55 55) u61 61),Z3943⟩,⟨(R Z940 u3 3),Z1892,Z3317,Z4060⟩⟩,⟨⟨Z293,(R u32 Z1184 32),(R (R Z2217 u111 111) u123 123),Z3633⟩,⟨(R u67 Z555 67),Z1394,(R u48 Z2448 48),Z3864⟩,⟨Z761,(R u34 (R Z1729 u2 2) 34),(R u120 Z2783 120),Z3967⟩,⟨(R u18 Z981 18),(R u98 Z1949 98),Z3385,Z4114⟩⟩,⟨⟨Z335,Z1242,Z2253,Z3704⟩,⟨Z618,Z1447,(R u34 (R u18 Z2561 18) 34),Z3896⟩,⟨(R u48 Z790 48),(R u67 Z1779 67),Z2947,Z4002⟩,⟨Z1038,(R u48 (R u40 Z2026 40) 48),Z3463,Z4148⟩⟩,⟨⟨(R u1 Z411 1),(R u18 Z1290 18),(R (R Z2325 u111 111) u125 125),Z3763⟩,⟨Z654,Z1500,(R (R Z2642 u119 119) u123 123),Z3919⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1815 34),(R u60 Z3086 60),Z4036⟩,⟨(R u18 Z1083 18),Z2096,Z3525,(R u18 Z1083 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u18 Z1095 18),Z2117,Z3543⟩,⟨(R u1 Z423 1),(R u18 Z1303 18),(R u48 Z2330 48),Z3774⟩,⟨Z671,(R u62 Z1507 62),(R u60 Z2656 60),Z3926⟩,⟨(R u82 Z907 82),Z1852,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4043⟩⟩,⟨⟨Z186,(R (R Z1151 u31 31) u55 55),(R u98 Z2163 98),Z3594⟩,⟨Z525,Z1349,(R u63 (R u48 Z2385 48) 63),Z3833⟩,⟨Z723,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2745,Z3950⟩,⟨(R u67 Z951 67),(R u40 (R u34 Z1906 34) 40),Z3324,Z4088⟩⟩,⟨⟨Z310,(R Z1205 u56 56),Z2223,Z3642⟩,⟨Z571,(R u60 Z1403 60),Z2499,Z3875⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1740 98),(R u120 Z2898 120),Z3974⟩,⟨(R u82 Z998 82),(R u40 Z1965 40),Z3432,Z4121⟩⟩,⟨⟨Z346,Z1256,(R (R Z2275 u112 112) u124 124),Z3722⟩,⟨Z630,(R (R Z1470 u31 31) u61 61),Z2594,Z3902⟩,⟨(R u48 (R u32 Z796 32) 48),(R u67 Z1790 67),(R (R Z2964 u123 123) u125 125),Z4018⟩,⟨Z1048,Z2067,Z3489,Z1048⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u82 Z1109 82),(R u34 Z2132 34),Z3559⟩,⟨(R Z483 u2 2),(R u82 Z1316 82),(R u62 Z2339 62),Z3792⟩,⟨Z697,(R u62 (R u32 Z1513 32) 62),(R u120 Z2692 120),Z3932⟩,⟨(R u82 Z914 82),Z1867,(R u62 Z3196 62),Z4051⟩⟩,⟨⟨(R u1 Z211 1),Z1156,Z2185,Z3614⟩,⟨(R Z536 u3 3),(R (R Z1367 u31 31) u59 59),(R u63 Z2394 63),Z3841⟩,⟨(R Z747 u31 31),(R u34 (R u1 Z1666 1) 34),(R (R Z2752 u119 119) u125 125),Z3955⟩,⟨Z961,(R u40 (R u34 Z1918 34) 40),Z3333,Z4103⟩⟩,⟨⟨Z320,(R u120 Z1215 120),(R u48 Z2230 48),Z3670⟩,⟨Z607,(R u32 Z1411 32),Z2525,Z3881⟩,⟨(R u48 Z781 48),Z1751,Z2912,Z3981⟩,⟨(R u82 Z1011 82),(R (R Z2006 u104 104) u111 111),Z3446,Z4128⟩⟩,⟨⟨Z400,Z1265,(R Z2299 u61 61),Z3737⟩,⟨Z634,Z1478,(R (R Z2615 u55 55) u59 59),Z3908⟩,⟨Z808,(R u40 (R u34 Z1800 34) 40),(R u60 Z2969 60),Z4024⟩,⟨Z1064,Z2080,Z3496,Z1064⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u82 Z1119 82),(R u98 Z2145 98),Z3574⟩,⟨(R (R Z510 u66 66) u73 73),(R u82 Z1325 82),(R u48 Z2344 48),Z3801⟩,⟨Z705,Z1532,Z2719,Z3937⟩,⟨Z924,Z1880,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4057⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1180 u95 95) u119 119),(R Z2196 u59 59),Z3619⟩,⟨(R u67 Z546 67),(R Z1391 u123 123),(R u63 Z2401 63),Z3860⟩,⟨Z751,(R u34 Z1719 34),(R u62 Z2773 62),Z3963⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),Z3341,Z4108⟩⟩,⟨⟨(R u67 Z332 67),Z1235,(R u60 (R u48 Z2240 48) 60),Z3692⟩,⟨Z614,Z1428,(R u34 (R u18 Z2551 18) 34),Z3885⟩,⟨(R u48 Z786 48),(R Z1769 u3 3),(R (R Z2935 u59 59) u61 61),Z3993⟩,⟨Z1027,(R u48 (R u40 Z2013 40) 48),Z3458,Z4143⟩⟩,⟨⟨(R Z404 u104 104),(R (R Z1285 u73 73) u81 81),Z2311,Z3759⟩,⟨Z643,(R (R Z1496 u95 95) u125 125),Z2630,Z3913⟩,⟨(R (R Z829 u96 96) u112 112),(R u40 (R u34 Z1811 34) 40),Z3001,Z4029⟩,⟨Z1076,Z2089,Z3517,Z1076⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z1130,(R u98 Z2154 98),Z3579⟩,⟨Z518,Z1337,(R (R Z2376 u112 112) u126 126),Z3816⟩,⟨Z719,(R u32 Z1618 32),(R Z2725 u61 61),Z3944⟩,⟨(R Z941 u3 3),(R (R Z1900 u69 69) u97 97),Z3318,Z4062⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u32 Z1187 32),(R Z2218 u111 111),Z3635⟩,⟨(R u67 Z556 67),(R u32 Z1395 32),(R u48 (R u40 Z2450 40) 48),Z3866⟩,⟨(R Z771 u95 95),(R u98 Z1735 98),Z2789,Z3969⟩,⟨(R u18 Z982 18),(R u98 Z1950 98),Z3412,Z4116⟩⟩,⟨⟨Z336,Z1247,Z2258,Z3706⟩,⟨Z619,Z1453,(R u98 (R u82 Z2577 82) 98),Z3897⟩,⟨(R u32 Z791 32),Z1780,Z2958,Z4005⟩,⟨Z1039,(R u48 (R u40 Z2029 40) 48),Z3464,Z4153⟩⟩,⟨⟨(R u1 Z414 1),(R u18 Z1293 18),(R (R Z2326 u111 111) u125 125),Z3764⟩,⟨Z660,(R u32 Z1501 32),(R (R Z2645 u119 119) u123 123),Z3920⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),(R u60 Z3087 60),Z4038⟩,⟨(R u18 Z1087 18),Z2102,Z3536,(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u82 Z1103 82),(R u34 Z2122 34),Z3546⟩,⟨(R u1 Z424 1),(R u18 Z1305 18),(R u48 Z2331 48),Z3787⟩,⟨Z674,(R u62 Z1509 62),(R Z2670 u56 56),Z3928⟩,⟨(R u82 Z909 82),Z1854,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z4044⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1153 u31 31) u55 55),Z2166,Z3595⟩,⟨Z528,(R (R Z1363 u31 31) u59 59),(R u63 (R u48 Z2388 48) 63),Z3835⟩,⟨Z724,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2747 u119 119) u125 125),Z3951⟩,⟨Z952,(R u34 Z1911 34),Z3325,Z4091⟩⟩,⟨⟨Z314,Z1211,(R u48 Z2224 48),Z3651⟩,⟨Z588,(R u60 Z1404 60),Z2511,Z3876⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1742 98),(R u128 (R u120 Z2900 120) 128),Z3975⟩,⟨(R u82 Z1000 82),Z1971,Z3437,Z4125⟩⟩,⟨⟨Z353,Z1259,Z2276,Z3724⟩,⟨Z631,(R (R Z1471 u31 31) u61 61),Z2598,Z3904⟩,⟨(R u48 (R u32 Z797 32) 48),(R u67 Z1791 67),Z2965,Z4020⟩,⟨Z1051,Z2070,Z3491,Z1051⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u82 Z1113 82),(R u34 Z2134 34),Z3560⟩,⟨(R Z484 u2 2),(R u82 Z1319 82),(R u62 (R u48 Z2341 48) 62),Z3794⟩,⟨Z700,(R u32 Z1514 32),(R Z2697 u124 124),Z3933⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1868,(R u62 Z3197 62),Z4053⟩⟩,⟨⟨(R u1 Z212 1),Z1158,(R Z2191 u59 59),Z3615⟩,⟨(R u67 Z543 67),(R Z1388 u95 95),(R u63 Z2396 63),Z3854⟩,⟨(R Z748 u31 31),(R u34 (R u1 Z1668 1) 34),Z2753,Z3956⟩,⟨(R u67 Z962 67),(R u34 Z1922 34),Z3335,Z4104⟩⟩,⟨⟨(R Z322 u3 3),(R u120 Z1218 120),(R u60 Z2233 60),Z3684⟩,⟨Z610,(R u60 (R u32 Z1412 32) 60),(R (R Z2537 u81 81) u97 97),Z3882⟩,⟨(R u32 Z783 32),Z1754,Z2922,Z3983⟩,⟨Z1021,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3447,Z4130⟩⟩,⟨⟨(R Z401 u104 104),Z1268,(R Z2300 u61 61),Z3739⟩,⟨Z637,Z1481,(R (R Z2616 u55 55) u59 59),Z3910⟩,⟨Z814,(R u34 Z1801 34),(R u62 Z2972 62),Z4026⟩,⟨(R (R Z1070 u69 69) u81 81),Z2083,Z3498,(R (R Z1070 u69 69) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u82 Z1121 82),(R u98 Z2148 98),Z3575⟩,⟨Z512,(R u82 Z1328 82),(R u62 (R u48 Z2345 48) 62),Z3803⟩,⟨Z706,Z1534,(R (R Z2721 u55 55) u61 61),Z3940⟩,⟨Z926,Z1881,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4058⟩⟩,⟨⟨Z287,(R (R Z1181 u95 95) u119 119),Z2198,Z3620⟩,⟨(R u67 Z547 67),(R (R Z1392 u95 95) u123 123),(R u63 Z2402 63),Z3861⟩,⟨Z752,(R u34 Z1723 34),(R Z2776 u56 56),Z3964⟩,⟨(R u18 Z972 18),(R u98 Z1938 98),Z3372,Z4109⟩⟩,⟨⟨(R u67 Z333 67),Z1236,(R u48 Z2241 48),Z3697⟩,⟨Z615,(R (R Z1442 u96 96) u124 124),(R u34 (R u18 Z2557 18) 34),Z3886⟩,⟨(R u48 (R u32 Z787 32) 48),Z1777,(R (R Z2938 u59 59) u61 61),Z3995⟩,⟨Z1032,(R u48 (R u40 Z2016 40) 48),Z3460,Z4144⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z1286 u73 73) u81 81),Z2320,Z3760⟩,⟨Z647,(R (R Z1497 u95 95) u125 125),Z2636,Z3915⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u34 Z1812 34) 40),(R (R Z3017 u124 124) u126 126),Z4031⟩,⟨(R u18 Z1077 18),Z2091,Z3521,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z1132,(R u98 Z2157 98),Z3589⟩,⟨Z519,Z1341,(R (R Z2378 u112 112) u126 126),Z3817⟩,⟨Z720,(R u32 Z1620 32),(R (R Z2726 u55 55) u61 61),Z3945⟩,⟨Z948,(R (R Z1901 u69 69) u97 97),Z3319,Z4079⟩⟩,⟨⟨Z300,(R u32 Z1190 32),(R (R Z2219 u111 111) u123 123),Z3637⟩,⟨Z557,(R u32 Z1399 32),(R u48 (R u40 Z2453 40) 48),Z3868⟩,⟨(R Z772 u111 111),(R u98 Z1736 98),(R u120 Z2795 120),Z3970⟩,⟨(R u18 Z983 18),Z1958,Z3417,Z4117⟩⟩,⟨⟨(R u67 Z343 67),Z1248,(R (R Z2270 u112 112) u124 124),Z3716⟩,⟨Z620,Z1455,(R u98 (R u82 Z2583 82) 98),Z3898⟩,⟨(R u48 Z792 48),(R u67 Z1781 67),(R (R Z2959 u123 123) u125 125),Z4007⟩,⟨Z1043,(R (R u40 Z2034 40) u56 56),Z3465,Z4155⟩⟩,⟨⟨(R u1 Z417 1),(R u18 Z1297 18),(R Z2327 u125 125),Z3765⟩,⟨(R (R Z665 u69 69) u73 73),(R u32 Z1502 32),(R (R Z2646 u119 119) u123 123),Z3922⟩,⟨(R u18 Z891 18),(R u98 Z1828 98),(R u60 Z3091 60),Z4039⟩,⟨(R u18 Z1088 18),(R (R Z2112 u73 73) u97 97),Z3538,(R u18 Z1088 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u82 Z1107 82),(R u34 Z2126 34),Z3547⟩,⟨(R u1 Z426 1),(R u18 Z1306 18),(R u62 (R u48 Z2332 48) 62),Z3789⟩,⟨Z694,(R u62 Z1510 62),(R u120 Z2679 120),Z3929⟩,⟨(R u82 Z910 82),Z1860,(R u62 Z3194 62),Z4045⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1154 u31 31) u55 55),Z2170,Z3596⟩,⟨Z531,(R (R Z1364 u31 31) u59 59),(R u63 (R u48 Z2390 48) 63),Z3837⟩,⟨Z725,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2748 u119 119) u125 125),Z3953⟩,⟨(R u67 Z953 67),(R u40 (R u34 Z1916 34) 40),Z3327,Z4093⟩⟩,⟨⟨Z315,(R u120 Z1212 120),(R u48 Z2228 48),Z3661⟩,⟨Z590,(R u32 Z1406 32),Z2512,Z3878⟩,⟨Z777,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 (R u120 Z2903 120) 128),Z3976⟩,⟨(R u82 Z1007 82),(R Z1984 u55 55),Z3439,Z4126⟩⟩,⟨⟨Z356,Z1260,Z2283,Z3733⟩,⟨Z632,(R Z1472 u61 61),Z2604,Z3906⟩,⟨Z804,(R u67 Z1792 67),(R u62 (R u60 Z2966 60) 62),Z4022⟩,⟨Z1053,Z2076,Z3493,Z1053⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u82 Z1114 82),(R u34 Z2135 34),Z3561⟩,⟨Z497,(R u82 Z1322 82),(R u48 Z2342 48),Z3799⟩,⟨Z701,(R u62 (R u32 Z1515 32) 62),Z2700,Z3934⟩,⟨Z917,Z1874,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4054⟩⟩,⟨⟨Z247,(R (R Z1177 u95 95) u119 119),(R Z2193 u59 59),Z3616⟩,⟨Z544,(R (R Z1389 u95 95) u123 123),(R u63 Z2398 63),Z3858⟩,⟨(R Z749 u31 31),(R u34 (R u1 Z1669 1) 34),(R u62 Z2761 62),Z3958⟩,⟨(R u67 Z963 67),(R u34 Z1924 34),Z3337,Z4106⟩⟩,⟨⟨(R Z323 u3 3),(R u120 Z1224 120),(R u60 (R u48 Z2235 48) 60),Z3686⟩,⟨Z612,(R u60 (R u32 Z1413 32) 60),(R (R Z2538 u81 81) u97 97),Z3883⟩,⟨(R u48 Z784 48),Z1763,(R (R Z2933 u59 59) u61 61),Z3985⟩,⟨Z1023,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3451,Z4141⟩⟩,⟨⟨(R Z402 u104 104),Z1274,(R Z2302 u61 61),Z3756⟩,⟨Z638,Z1490,(R (R Z2619 u55 55) u59 59),Z3911⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 Z1802 34),(R u62 (R u60 Z2977 60) 62),Z4027⟩,⟨(R (R Z1072 u69 69) u81 81),Z2086,Z3500,(R (R Z1072 u69 69) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1126,(R u98 Z2151 98),Z3577⟩,⟨Z513,(R u82 Z1329 82),Z2362,Z3806⟩,⟨Z713,(R (R Z1552 u96 96) u126 126),(R (R Z2722 u55 55) u61 61),Z3941⟩,⟨Z935,Z1886,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4059⟩⟩,⟨⟨Z288,Z1182,Z2200,Z3632⟩,⟨Z548,(R (R Z1393 u95 95) u123 123),(R u48 (R u40 Z2446 40) 48),Z3863⟩,⟨Z755,(R u34 Z1726 34),(R u120 Z2782 120),Z3965⟩,⟨(R u18 Z974 18),(R u98 Z1948 98),Z3384,Z4111⟩⟩,⟨⟨Z334,Z1239,(R u60 (R u48 Z2242 48) 60),Z3703⟩,⟨Z616,(R (R Z1446 u96 96) u124 124),(R u34 (R u18 Z2560 18) 34),Z3895⟩,⟨(R u32 Z789 32),Z1778,Z2946,Z3997⟩,⟨Z1037,(R u48 (R u40 Z2020 40) 48),Z3462,Z4147⟩⟩,⟨⟨(R u1 Z408 1),Z1288,(R (R Z2323 u111 111) u125 125),Z3762⟩,⟨Z648,(R (R Z1499 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3918⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),(R u60 Z3085 60),Z4034⟩,⟨(R u18 Z1081 18),Z2093,Z3524,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨Z184,Z1135,(R u98 Z2158 98),Z3591⟩,⟨Z522,Z1343,(R (R Z2379 u112 112) u126 126),Z3823⟩,⟨Z721,(R u32 Z1623 32),Z2732,Z3947⟩,⟨(R u67 Z949 67),(R (R Z1903 u69 69) u97 97),Z3321,Z4081⟩⟩,⟨⟨Z308,(R u32 Z1196 32),(R (R Z2221 u111 111) u123 123),Z3639⟩,⟨(R u67 Z558 67),(R u32 Z1400 32),(R (R u48 Z2458 48) u64 64),Z3873⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1737 98),(R Z2804 u126 126),Z3971⟩,⟨(R u18 Z985 18),(R u40 Z1959 40),Z3424,Z4118⟩⟩,⟨⟨(R u67 Z344 67),Z1251,(R (R Z2272 u112 112) u124 124),Z3718⟩,⟨Z621,Z1464,(R u98 (R u82 Z2586 82) 98),Z3900⟩,⟨(R u48 (R u32 Z793 32) 48),(R u67 Z1782 67),(R (R Z2960 u123 123) u125 125),Z4011⟩,⟨Z1044,Z2064,Z3467,Z4159⟩⟩,⟨⟨(R u1 Z420 1),(R u18 Z1299 18),(R (R Z2328 u111 111) u125 125),Z3769⟩,⟨(R (R Z666 u69 69) u73 73),(R u32 Z1503 32),Z2647,Z3923⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4040⟩,⟨(R u18 Z1089 18),(R (R Z2114 u73 73) u97 97),Z3539,(R u18 Z1089 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
