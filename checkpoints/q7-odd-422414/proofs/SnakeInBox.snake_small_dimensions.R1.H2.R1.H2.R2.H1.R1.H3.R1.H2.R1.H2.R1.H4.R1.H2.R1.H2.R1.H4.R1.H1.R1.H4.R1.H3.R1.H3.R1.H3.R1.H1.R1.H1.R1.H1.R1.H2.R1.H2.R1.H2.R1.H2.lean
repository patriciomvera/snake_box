import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2521636 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 113260167282716) (lf 548875) (lf 548875)) (lf 7046897705) (lf 113263389532298) (lf 1892527)) (node (node (lf 1171471) (lf 117660227125306) (lf 1171471) (lf 1171471)) (lf 401453) (lf 118211795902611) (lf 139104597409980)) (node (lf 47832446984211) (lf 3825541145) (lf 119311441666201) (lf 3522881)) (node (lf 10403111055) (lf 614467) (lf 123709823844560) (lf 3424627))) (node (node (node (lf 9597689991) (lf 548899) (lf 9597689991) (lf 9597689991)) (lf 90068884478223274941366282) (lf 14832738445) (lf 203417436438578)) (node (node (lf 13892968591) (lf 15704342595) (lf 13892968591) (lf 13892968591)) (lf 102816619602099) (lf 14295916693) (lf 3383707)) (node (lf 14429905047) (lf 1531963) (lf 12765570287955625001034) (lf 3457359)) (node (lf 6509830161) (lf 56630687899719) (lf 57731273252903) (lf 3416479))) (node (node (node (lf 110511187435657) (lf 15704809578) (lf 110511187435657) (lf 110511187435657)) (lf 7315267629) (lf 936862535504150670) (lf 1135041811574325428)) (node (node (lf 1812127763) (lf 126458199326806) (lf 1812127763) (lf 1812127763)) (lf 12685090997) (lf 119311441649815) (lf 3309861)) (node (lf 972861642219094152) (lf 1548349) (lf 53332555702301) (lf 3490139)) (node (lf 1876137) (lf 1035941177416278150) (lf 136904835915977) (lf 113259361976336))) (node (node (node (lf 11476885643) (lf 136351119769646) (lf 11476885643) (lf 11476885643)) (lf 26941189349415) (lf 114912858316945) (lf 136905573990584)) (node (node (lf 15944596496403) (lf 138553498501216) (lf 15944596496403) (lf 15944596496403)) (lf 100617327796375) (lf 48934106505241) (lf 3424567)) (node (lf 837755303000948874) (lf 139100906021021) (lf 6376087639) (lf 3391851)) (node (lf 100617059377319) (lf 14027399305) (lf 7315742797) (lf 113259898847256)))) (node (node (node (node (lf 1335431) (lf 10469810204) (lf 1335431) (lf 1335431)) (lf 11879653513) (lf 6241755211) (lf 7315726385)) (node (node (lf 43433863536651) (lf 15369453626) (lf 43433863536651) (lf 43433863536651)) (lf 97318524526737) (lf 14228807826) (lf 1139544861982818492)) (node (lf 10268893331) (lf 101717107974297) (lf 136903762026649) (lf 3227973)) (node (lf 1261710) (lf 630857) (lf 128658163130530) (lf 3309941))) (node (node (node (lf 11208351879) (lf 14362001443) (lf 11208351879) (lf 11208351879)) (lf 102815948431499) (lf 44535523139655) (lf 8121131093)) (node (node (lf 82209907429036952849072140) (lf 13825163342) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 837768498751226002) (lf 16443482325) (lf 3375377)) (node (lf 31337759301653) (lf 32439015923739) (lf 1810525) (lf 3293523)) (node (lf 417827) (lf 56630687883271) (lf 1612345298024710182) (lf 3383707))) (node (node (node (lf 1138699) (lf 16912769148) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 53331750412361) (lf 66528305946681)) (node (node (lf 5570256915) (lf 15033172058) (lf 5570256915) (lf 5570256915)) (lf 16443220149) (lf 118761685926038) (lf 3309863)) (node (lf 1269787) (lf 8389107771) (lf 123709890928797) (lf 3473761)) (node (lf 1026919682631073954) (lf 5973286983) (lf 1117020815994978472) (lf 15369109520))) (node (node (node (lf 24740957921293) (lf 113261912113206) (lf 24740957921293) (lf 24740957921293)) (lf 1360112928808026126) (lf 123709085556881) (lf 2072701)) (node (node (lf 86321931657363) (lf 15705350250) (lf 86321931657363) (lf 86321931657363)) (lf 828762948696850582) (lf 66526963769417) (lf 3326265)) (node (lf 51131384602653) (lf 1135011022429913260) (lf 53332555800657) (lf 3244397)) (node (lf 100617059360903) (lf 50033081294923) (lf 7315497005) (lf 10201374744)))) (node (node (node (node (lf 89070240874630) (lf 136349911810076) (lf 89070240874630) (lf 89070240874630)) (lf 32438747504683) (lf 100344827939109294114947084) (lf 202317388120112)) (node (node (lf 113809185431691) (lf 138550948364346) (lf 113809185431691) (lf 113809185431691)) (lf 32439284441139) (lf 6241820755) (lf 3195139)) (node (lf 14429659287) (lf 136901614297241) (lf 136903761928345) (lf 3162439)) (node (lf 2214830105) (lf 1876169) (lf 893029) (lf 3408249))) (node (node (node (lf 13356032135) (lf 15033172003) (lf 13356032135) (lf 13356032135)) (lf 129205167022219) (lf 12322848423588720623630) (lf 7852433461)) (node (node (lf 114910844559501) (lf 126457662455886) (lf 114910844559501) (lf 114910844559501)) (lf 4094107701) (lf 48934106587159) (lf 3293463)) (node (lf 84628054252200188107210772) (lf 1414162721943142426) (lf 53332555816989) (lf 3424599)) (node (lf 1466531) (lf 118211393167559) (lf 1044962122311188646) (lf 3506559))) (node (node (node (lf 2885902347) (lf 113261375242286) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 5436465169) (lf 1693419988130136120)) (node (node (lf 12013707411) (lf 15704342618) (lf 12013707411) (lf 12013707411)) (lf 30239992635415) (lf 1777753) (lf 3359023)) (node (lf 50031738707979) (lf 4094009373) (lf 139103053717661) (lf 3162467)) (node (lf 56628540153895) (lf 7047159881) (lf 58830516477995) (lf 138548129792016))) (node (node (node (lf 112709673787531) (lf 12214640694) (lf 112709673787531) (lf 112709673787531)) (lf 792729753094504590) (lf 50033618231379) (lf 68726792364093)) (node (node (lf 954862087250813074) (lf 128658296356966) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825655861) (lf 103972048137830297449857048) (lf 3522875)) (node (lf 103914386186381) (lf 4094042145) (lf 12986944728738600517664) (lf 3408241)) (node (lf 8486285992611741450374) (lf 50033081278475) (lf 139104127393965) (lf 136349643374616)))) (node (node (node (node (lf 4764852231) (lf 12214255651) (lf 4764852231) (lf 4764852231)) (lf 58827831894059) (lf 14832771277) (lf 7852548147)) (node (node (lf 11745222795) (lf 15033172035) (lf 11745222795) (lf 11745222795)) (lf 32439284424723) (lf 7852499029) (lf 3416479)) (node (lf 14429642899) (lf 1116994424628740264) (lf 51133398278219) (lf 3342667)) (node (lf 6509830173) (lf 125358554317000) (lf 1941733) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 1876131) (lf 40133852274697) (lf 40133852274697)) (lf 3288703019) (lf 14027448519) (lf 112434676557187076642734132)) (node (node (lf 936845489248256140) (lf 14362034262) (lf 936845489248256140) (lf 936845489248256140)) (lf 12416622771) (lf 12617996333166656897046) (lf 3178789)) (node (lf 119309428007063) (lf 103366643826858) (lf 68725718605853) (lf 3211609)) (node (lf 1417379) (lf 127008023109831) (lf 7047274537) (lf 10939924496))) (node (node (node (lf 10403029131) (lf 11677769774) (lf 10403029131) (lf 10403029131)) (lf 15906349229) (lf 53331750363153) (lf 136905641107641)) (node (node (lf 14161207443) (lf 15369764960) (lf 14161207443) (lf 14161207443)) (lf 1396146124410372118) (lf 53332287348809) (lf 3522863)) (node (lf 102814874558611) (lf 103916399665309) (lf 1135028616360984732) (lf 3424615)) (node (lf 56628540137479) (lf 15638012103) (lf 1630361895557480490) (lf 95667712540696))) (node (node (node (lf 112711552868493) (lf 136351656640566) (lf 112711552868493) (lf 112711552868493)) (lf 3288719401) (lf 50033618214931) (lf 1711436585126035516)) (node (node (lf 47830433718291) (lf 138554169589866) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136297) (lf 123709622509769) (lf 3408193)) (node (lf 990895282651873428) (lf 175925887369248) (lf 123709823844560) (lf 3506545)) (node (lf 3825541159) (lf 99740291233316286277107722) (lf 1925351) (lf 95667980976156))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 117658213859356) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416524455) (lf 128656552321162) (lf 1695919)) (node (node (lf 43431850270731) (lf 12482986042) (lf 43431850270731) (lf 43431850270731)) (lf 3288670225) (lf 14363033811) (lf 139104597278908)) (node (lf 47832446984199) (lf 8120639529) (lf 136903762043033) (lf 3547567)) (node (lf 10335993998) (lf 680003) (lf 7181492323) (lf 3506547))) (node (node (node (lf 10134560903) (lf 1335363) (lf 10134560903) (lf 10134560903)) (lf 90068884532266470469812234) (lf 15906480269) (lf 203416228479026)) (node (node (lf 7600842263877932630150) (lf 16643981379) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 100617462112403) (lf 14832836821) (lf 3293453)) (node (lf 118209782145159) (lf 33539064487979) (lf 12765570287955625000986) (lf 3490127)) (node (lf 1335331) (lf 56630687948871) (lf 1612345848116297798) (lf 3473789))) (node (node (node (lf 110512261243017) (lf 16643981347) (lf 110512261243017) (lf 110512261243017)) (lf 4094009357) (lf 1712209) (lf 2039929)) (node (node (lf 3422740499) (lf 128657222615126) (lf 3422740499) (lf 3422740499)) (lf 12416622741) (lf 118211661586583) (lf 3326245)) (node (lf 972878684850667668) (lf 4094124085) (lf 68725987057693) (lf 3244381)) (node (lf 1482925) (lf 1035945575462789254) (lf 136904835915945) (lf 117657408552976))) (node (node (node (lf 13624369291) (lf 138550143057966) (lf 13624369291) (lf 13624369291)) (lf 1360113478899417126) (lf 123709085573321) (lf 1121530463204868280)) (node (node (lf 46732801122323) (lf 15435874405) (lf 46732801122323) (lf 46732801122323)) (lf 828762948696850582) (lf 66526426882073) (lf 3473719)) (node (lf 1286173) (lf 139100905971869) (lf 6376087631) (lf 3457387)) (node (lf 96218610196615) (lf 15638143177) (lf 7315742765) (lf 117657945423896)))) (node (node (node (node (lf 1204363) (lf 15369207836) (lf 1204363) (lf 1204363)) (lf 15637815465) (lf 6241787981) (lf 7315529777)) (node (node (lf 43433863536647) (lf 126456320278586) (lf 43433863536647) (lf 43433863536647)) (lf 97318524493969) (lf 14363025554) (lf 3129438)) (node (lf 100615582834835) (lf 136901614297269) (lf 136904298930377) (lf 3260741)) (node (lf 1228942) (lf 11953940565911115726914) (lf 1876069) (lf 3342709))) (node (node (node (lf 13355835527) (lf 14362632278) (lf 13355835527) (lf 13355835527)) (lf 129205167038635) (lf 44535523139599) (lf 8121131061)) (node (node (lf 82209907429036952849072136) (lf 123159127523406) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3825639475) (lf 14832803989) (lf 3490065)) (node (lf 48930482233367) (lf 1414163272303001642) (lf 53332555817045) (lf 3342675)) (node (lf 811043) (lf 98530627489893313900199942) (lf 15638257863) (lf 3408255))) (node (node (node (lf 1812062219) (lf 100067235512366) (lf 1812062219) (lf 1812062219)) (lf 12684992683) (lf 5436465225) (lf 66527500640313)) (node (node (lf 5570453523) (lf 827482) (lf 5570453523) (lf 5570453523)) (lf 16443154581) (lf 972895731106496662) (lf 3162411)) (node (lf 50029725442067) (lf 68723570860061) (lf 139103322218701) (lf 3490145)) (node (lf 1368103) (lf 7047028807) (lf 1925227) (lf 126453501706256))) (node (node (node (lf 42333143965709) (lf 117659958689846) (lf 42333143965709) (lf 42333143965709)) (lf 11879702695) (lf 123709085524113) (lf 68727329366109)) (node (node (lf 99516339626131) (lf 16643981413) (lf 99516339626131) (lf 99516339626131)) (lf 101167352037526) (lf 53332287234073) (lf 3359035)) (node (lf 85835946946058649289785356) (lf 1135011022027194524) (lf 53332555800609) (lf 3342701)) (node (lf 127005875364007) (lf 58829174317131) (lf 110016824868412175078228012) (lf 15369175064)))) (node (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 58827026571307) (lf 14027432139) (lf 202317387923504)) (node (node (lf 9731956871) (lf 13825065027) (lf 9731956871) (lf 9731956871)) (lf 3691421747) (lf 7852433491) (lf 3293443)) (node (lf 100615582834823) (lf 136901614280857) (lf 8265118743802991411352) (lf 3211591)) (node (lf 53328528777241) (lf 1745101) (lf 958565) (lf 3424633))) (node (node (node (lf 1122313) (lf 15033720928) (lf 1122313) (lf 1122313)) (lf 8633913991695816810658) (lf 12322848423588720590862) (lf 68727597867093)) (node (node (lf 792713258540826760) (lf 128656685744206) (lf 792713258540826760) (lf 792713258540826760)) (lf 7852204085) (lf 48934106488855) (lf 3424537)) (node (lf 84628054252200188107210760) (lf 103916399648923) (lf 68725718605909) (lf 3473751)) (node (lf 1859747) (lf 113812943986823) (lf 1908841) (lf 3539327))) (node (node (node (lf 5033385995) (lf 117659421818926) (lf 5033385995) (lf 5033385995)) (lf 11879686285) (lf 6510223437) (lf 1693419987324829752)) (node (node (lf 14161191059) (lf 16643981402) (lf 14161191059) (lf 14161191059)) (lf 1396146674501828646) (lf 53332287348821) (lf 3440943)) (node (lf 10537361555) (lf 8389107757) (lf 139103053652125) (lf 3309923)) (node (lf 30239724199943) (lf 7047028745) (lf 1630362445917470794) (lf 85772107743256))) (node (node (node (lf 112710479093899) (lf 15369420854) (lf 112710479093899) (lf 112710479093899)) (lf 1450033) (lf 5839167571) (lf 1711436585663037532)) (node (node (lf 954862087519248530) (lf 136354877866086) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825655849) (lf 123709622509781) (lf 3277117)) (node (lf 121506572230797) (lf 3825606689) (lf 12986944728738600452128) (lf 3441009)) (node (lf 8486322021408760414342) (lf 58829174300683) (lf 1135037413930598604) (lf 138548666662936)))) (node (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (lf 58827026554891) (lf 15906513101) (lf 7852417075)) (node (node (lf 13892706443) (lf 827459) (lf 13892706443) (lf 13892706443)) (lf 3959873587) (lf 14564368595) (lf 3449251)) (node (lf 118209782145171) (lf 1116994424628740248) (lf 51133398212635) (lf 3391821)) (node (lf 2214797329) (lf 1630279) (lf 2007269) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 15435874339) (lf 84122371432583) (lf 84122371432583)) (lf 4094009387) (lf 114912858267791) (lf 139104933028053)) (node (node (lf 936845489248256136) (lf 123159664394326) (lf 936845489248256136) (lf 936845489248256136)) (lf 12685058227) (lf 12617996333166656798742) (lf 3195173)) (node (lf 119309428007061) (lf 103366643826842) (lf 68725987057749) (lf 3359067)) (node (lf 1482915) (lf 118211393151111) (lf 8121032777) (lf 95667175669776))) (node (node (node (lf 10403045515) (lf 15369355310) (lf 10403045515) (lf 10403045515)) (lf 15906218125) (lf 5436416017) (lf 136904835801273)) (node (node (lf 12013756563) (lf 126458870415456) (lf 12013756563) (lf 12013756563)) (lf 101717107957927) (lf 66526963769431) (lf 3391797)) (node (lf 102814874558603) (lf 139100906021045) (lf 6510338139) (lf 3457383)) (node (lf 88858040197222780681601030) (lf 13490512009) (lf 1062978719843958954) (lf 100065759117336))) (node (node (node (lf 918820095555379338) (lf 138550679928886) (lf 918820095555379338) (lf 918820095555379338)) (lf 3288719377) (lf 5839151123) (lf 139104664527069)) (node (node (lf 30238247673863) (lf 138555109113976) (lf 30238247673863) (lf 30238247673863)) (lf 66524279136281) (lf 136904298930391) (lf 3440961)) (node (lf 990895282651873420) (lf 175925618933792) (lf 15101296856) (lf 3539313)) (node (lf 3825606697) (lf 129206509478091) (lf 1925327) (lf 100066027552796))))) (node (node (node (node (node (lf 1138823) (lf 10469720092) (lf 1138823) (lf 1138823)) (lf 15637749927) (lf 1679437) (lf 128658297176238)) (node (node (lf 25839664226311) (lf 123157785346106) (lf 25839664226311) (lf 25839664226311)) (lf 401449) (lf 117661972979858) (lf 139104060407996)) (node (lf 10256632912558071889926) (lf 8120639513) (lf 136904298930389) (lf 3178821)) (node (lf 10335993998) (lf 811075) (lf 106993846205060452603936802) (lf 3539315))) (node (node (node (lf 13355786375) (lf 13825064995) (lf 13355786375) (lf 13355786375)) (lf 102816082665643) (lf 8707854109071898132620) (lf 2007157)) (node (node (lf 1187857) (lf 16912449603) (lf 1187857) (lf 1187857)) (lf 102816619585683) (lf 16443449557) (lf 3211535)) (node (lf 7896026202252887867526) (lf 33539064487963) (lf 12765570287955624935450) (lf 3539279)) (node (lf 319523) (lf 47834057990151) (lf 1612345848116297766) (lf 3539325))) (node (node (node (lf 900812294115631238) (lf 16644333688) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315365933) (lf 53331750412365) (lf 66528306077785)) (node (node (lf 5570224147) (lf 136353804124246) (lf 5570224147) (lf 5570224147)) (lf 16443187381) (lf 118761685926086) (lf 3162407)) (node (lf 972878684850667656) (lf 4094124077) (lf 105181121517887267174711324) (lf 3318163)) (node (lf 1876141) (lf 1646665) (lf 136904835670185) (lf 9664413712))) (node (node (node (lf 7453250302387237781643) (lf 102266795671606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360113478899417102) (lf 114912858284177) (lf 136904768684216)) (node (node (lf 29139004497941) (lf 15436914790) (lf 29139004497941) (lf 29139004497941)) (lf 101167352135846) (lf 66526963769429) (lf 3522871)) (node (lf 33537319477275) (lf 139100905906333) (lf 6376054863) (lf 3539307)) (node (lf 100616656707719) (lf 14564270217) (lf 8389501005) (lf 10201284632)))) (node (node (node (node (lf 1335435) (lf 126454307012636) (lf 1335435) (lf 1335435)) (lf 15637881001) (lf 7315529805) (lf 7047094321)) (node (node (lf 9961593089371192508422) (lf 128655343566906) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 97318457409704) (lf 1744981) (lf 3162371)) (node (lf 10268893319) (lf 101717107875993) (lf 123709622395033) (lf 3293509)) (node (lf 10335993998) (lf 1679561) (lf 827491) (lf 3252619))) (node (node (node (lf 11208417415) (lf 737315) (lf 11208417415) (lf 11208417415)) (lf 102816082649227) (lf 43435743043599) (lf 8389566549)) (node (node (lf 114908697059469) (lf 13825253454) (lf 114908697059469) (lf 114908697059469)) (lf 4094074931) (lf 16443416725) (lf 3522833)) (node (lf 31337759301641) (lf 1414163272303001626) (lf 53332555817037) (lf 3359063)) (node (lf 1368227) (lf 98531217785703672605851654) (lf 15638257831) (lf 3441023))) (node (node (node (lf 2885804043) (lf 102266258800686) (lf 2885804043) (lf 2885804043)) (lf 11611234445) (lf 6510223439) (lf 1693419988130267224)) (node (node (lf 10134659219) (lf 1876058) (lf 10134659219) (lf 10134659219)) (lf 1499191) (lf 118761685827734) (lf 3244331)) (node (lf 50031738724379) (lf 4094074909) (lf 123709890863261) (lf 3514795)) (node (lf 30239724216359) (lf 5973352521) (lf 59930565173291) (lf 128652524994576))) (node (node (node (lf 9887797121271134789642) (lf 12214550582) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 96218744414351) (lf 941365585509941392) (lf 68727329366077)) (node (node (lf 99516339658901) (lf 16644874360) (lf 99516339658901) (lf 99516339658901)) (lf 100617260679318) (lf 66526963769369) (lf 3391803)) (node (lf 86322065875085) (lf 4094107697) (lf 53332287299617) (lf 3285391)) (node (lf 127005875298439) (lf 58829979623499) (lf 139104127639757) (lf 126454038577176)))) (node (node (node (node (lf 1543626759) (lf 11677319203) (lf 1543626759) (lf 1543626759)) (lf 58827831877675) (lf 14832738507) (lf 202317119488048)) (node (node (lf 11745239183) (lf 14362001475) (lf 11745239183) (lf 11745239183)) (lf 32439150206995) (lf 6241853525) (lf 3326211)) (node (lf 118209782161559) (lf 136901614182553) (lf 9150562459341049888920) (lf 3342663)) (node (lf 2214830097) (lf 1876173) (lf 1876195) (lf 3449251))) (node (node (node (lf 13745036271623) (lf 1876003) (lf 13745036271623) (lf 13745036271623)) (lf 8633859947400709554314) (lf 12322848423038629232654) (lf 68727597867061)) (node (node (lf 936828446616682632) (lf 136353267253326) (lf 936828446616682632) (lf 936828446616682632)) (lf 7852236853) (lf 47834326425623) (lf 3490073)) (node (lf 119307280507029) (lf 103916399583387) (lf 51133398294557) (lf 3490135)) (node (lf 10773348927599370633250) (lf 127008023060679) (lf 8121032807) (lf 83572547584016))) (node (node (node (lf 5033517067) (lf 11677679662) (lf 5033517067) (lf 5033517067)) (lf 15906250925) (lf 5436448785) (lf 136905641238745)) (node (node (lf 10403111059) (lf 16912449626) (lf 10403111059) (lf 10403111059)) (lf 1396146674501828630) (lf 66526426882133) (lf 3457327)) (node (lf 10537361547) (lf 8389107741) (lf 1135030266232471756) (lf 3342691)) (node (lf 56628540203047) (lf 14027399367) (lf 1630362445917470762) (lf 10200834072))) (node (node (node (lf 95118293082253) (lf 126456051843126) (lf 95118293082253) (lf 95118293082253)) (lf 3288719405) (lf 6107603027) (lf 1711436585663037500)) (node (node (lf 1237015) (lf 138553901154406) (lf 1237015) (lf 1237015)) (lf 3825655833) (lf 136903762043093) (lf 3350935)) (node (lf 846763051944411276) (lf 175925887434800) (lf 12986944728738332016672) (lf 3457393)) (node (lf 1384489) (lf 58829979607051) (lf 1067481769849749676) (lf 10469269532)))) (node (node (node (node (lf 4764917767) (lf 12482723875) (lf 4764917767) (lf 4764917767)) (lf 58827831861259) (lf 14027432077) (lf 203417436569682)) (node (node (lf 11745222791) (lf 1876035) (lf 11745222791) (lf 11745222791)) (lf 3691405331) (lf 14832804051) (lf 3482023)) (node (lf 12282159239) (lf 1116994424628641944) (lf 52232909905947) (lf 3359055)) (node (lf 53328528744465) (lf 47834058006599) (lf 1892455) (lf 3375485))) (node (node (node (lf 110511187370119) (lf 15436374118) (lf 110511187370119) (lf 110511187370119)) (lf 7315234859) (lf 14027448463) (lf 139104933028021)) (node (node (lf 936845489248239752) (lf 14362124374) (lf 936845489248239752) (lf 936845489248239752)) (lf 12148170901) (lf 12617996332616565440534) (lf 3227941)) (node (lf 119309428007049) (lf 103366643761306) (lf 53332555767837) (lf 3391835)) (node (lf 1417385) (lf 127008023044231) (lf 8121032745) (lf 100065222246416))) (node (node (node (lf 11476787339) (lf 126455514972206) (lf 11476787339) (lf 11476787339)) (lf 8707709976289488486540) (lf 6510223377) (lf 136905574121688)) (node (node (lf 14161240211) (lf 128657893703776) (lf 14161240211) (lf 14161240211)) (lf 101717107957911) (lf 53332287348761) (lf 3359031)) (node (lf 12550627475) (lf 103916399599773) (lf 6510338135) (lf 3309929)) (node (lf 88859811084653856798556166) (lf 14564335817) (lf 1941613) (lf 102264782405656))) (node (node (node (lf 918828891648401546) (lf 12482797626) (lf 918828891648401546) (lf 918828891648401546)) (lf 401455) (lf 6107586579) (lf 139104664395965)) (node (lf 47830433718279) (lf 3825639449) (lf 123709622509721) (lf 3473729)) (node (lf 8117414155484147122316) (lf 1441184869865881632) (lf 15101296848) (lf 3359091)) (node (lf 7046832169) (lf 113813212455051) (lf 1925295) (lf 102265050841116))))) (node (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (lf 12416589993) (lf 5436448843) (lf 7315726417)) (node (node (lf 43433863553039) (lf 12483076154) (lf 43433863553039) (lf 43433863553039)) (lf 401425) (lf 117661972979858) (lf 1139544861982818492)) (node (lf 10256777027746147745798) (lf 94300641405253634983526424) (lf 123709622493337) (lf 3195205)) (node (lf 1261718) (lf 696387) (lf 126459139874978) (lf 3277173))) (node (node (node (lf 10134610055) (lf 13825761358) (lf 10134610055) (lf 10134610055)) (lf 96218878664843) (lf 1695823) (lf 8389599349)) (node (node (lf 82208726765350394861289480) (lf 117661569302606) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 819754100241744018) (lf 14564368533) (lf 3293455)) (node (lf 1253401) (lf 33539064422427) (lf 12765570287405265141786) (lf 3162451)) (node (lf 352291) (lf 56630151012359) (lf 1612345848116068390) (lf 3359103))) (node (node (node (lf 900812294652502150) (lf 16912449571) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234829) (lf 5436465229) (lf 66528306077753)) (node (node (lf 3422773267) (lf 138552827412566) (lf 3422773267) (lf 3422773267)) (lf 12685058197) (lf 972895731106496662) (lf 3211559)) (node (lf 972878684850651272) (lf 4094124061) (lf 139103322218709) (lf 3375457)) (node (lf 1876149) (lf 5436416071) (lf 1049465172316979368) (lf 123154966773776))) (node (node (node (lf 15944059559947) (lf 12214362166) (lf 15944059559947) (lf 15944059559947)) (lf 1360113478899384334) (lf 123709085573265) (lf 1121530463204868280)) (node (node (lf 46731190542357) (lf 15704342629) (lf 46731190542357) (lf 46731190542357)) (lf 101167352135830) (lf 53332287332377) (lf 3211577)) (node (lf 51129505521691) (lf 851282596235411612) (lf 1843297) (lf 3178861)) (node (lf 127005875314855) (lf 1663051) (lf 8389500973) (lf 123155503644696)))) (node (node (node (node (lf 1335443) (lf 128653330300956) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 7315628109) (lf 202317388120144)) (node (node (lf 9731956875) (lf 136351925076026) (lf 9731956875) (lf 9731956875)) (lf 1466419) (lf 5973385299) (lf 3187075)) (node (lf 12282175639) (lf 136901614297257) (lf 136904298930329) (lf 3342661)) (node (lf 18143888220177) (lf 1745097) (lf 860261) (lf 3375481))) (node (node (node (lf 13355901063) (lf 1335386) (lf 13355901063) (lf 13355901063)) (lf 129205167055019) (lf 12322848423588720623686) (lf 8389566517)) (node (node (lf 114908697059465) (lf 15369617486) (lf 114908697059465) (lf 114908697059465)) (lf 7852171315) (lf 1761367) (lf 3277079)) (node (lf 48932092846103) (lf 1414163272302936090) (lf 68725987057755) (lf 3408215)) (node (lf 1400995) (lf 98531217821732469624815622) (lf 15503777959) (lf 3473791))) (node (node (node (lf 5033287691) (lf 11677491246) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 53331750412305) (lf 1693419988130267192)) (node (node (lf 10403094675) (lf 15435874394) (lf 10403094675) (lf 10403094675)) (lf 31339772796967) (lf 118211594469526) (lf 3309867)) (node (lf 50031738707987) (lf 8389107765) (lf 139103322218653) (lf 3539297)) (node (lf 56628003282983) (lf 7047094345) (lf 59930564976683) (lf 136349106503696))) (node (node (node (lf 86321394720907) (lf 123157516910646) (lf 86321394720907) (lf 86321394720907)) (lf 11745419407) (lf 1728595) (lf 68727329235005)) (node (node (lf 117108525703317) (lf 16913309820) (lf 117108525703317) (lf 117108525703317)) (lf 1515577) (lf 103972048106303450790821912) (lf 3440955)) (node (lf 121506572230805) (lf 4094107681) (lf 12986944728738600517712) (lf 3375473)) (node (lf 6715398561535624495238) (lf 58829979639883) (lf 139104127639725) (lf 128653061865496)))) (node (node (node (node (lf 2617368583) (lf 11678277678) (lf 2617368583) (lf 2617368583)) (lf 32438747488267) (lf 13758980237) (lf 7852548179)) (node (node (lf 13892722831) (lf 737347) (lf 13892722831) (lf 13892722831)) (lf 3959857203) (lf 7852466261) (lf 3350935)) (node (lf 12282159251) (lf 833265998702641304) (lf 9150593986187708924056) (lf 3162443)) (node (lf 53328528777233) (lf 1876181) (lf 1908965) (lf 3539321))) (node (node (node (lf 22541666230281) (lf 1335397) (lf 22541666230281) (lf 22541666230281)) (lf 1417261) (lf 14027448523) (lf 66528305913909)) (node (node (lf 7674638247921714299016) (lf 138552290541646) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 93091568025198314593337364) (lf 12617996333166656897094) (lf 3375389)) (node (lf 101715094462601) (lf 846779546229620890) (lf 68725718605901) (lf 3178841)) (node (lf 1384611) (lf 127007083520135) (lf 7047274569) (lf 85771570872336))) (node (node (node (lf 9597722763) (lf 123156980039726) (lf 9597722763) (lf 9597722763)) (lf 12684992653) (lf 6510223433) (lf 136905641238713)) (node (node (lf 12013723795) (lf 15033213024) (lf 12013723795) (lf 12013723795)) (lf 1396146674501730326) (lf 48934106603545) (lf 3506479)) (node (lf 12550643867) (lf 95509714816837451367415836) (lf 1008927826794610844) (lf 3359079)) (node (lf 56628003266567) (lf 14564270279) (lf 1630362445917274154) (lf 10939990040))) (node (node (node (lf 112710479126669) (lf 128655075131446) (lf 112710479126669) (lf 112710479126669)) (lf 3288719401) (lf 6107619411) (lf 1711436585662906428)) (node (node (lf 30238247673875) (lf 136355146301546) (lf 30238247673875) (lf 30238247673875)) (lf 8120639543) (lf 119311441764505) (lf 3375425)) (node (lf 990878240020267148) (lf 175925887434784) (lf 123709890961617) (lf 3482023)) (node (lf 3288670247) (lf 99739700883462732043010058) (lf 1135037413527748780) (lf 10940022812)))) (node (node (node (node (lf 4765048839) (lf 12483584058) (lf 4765048839) (lf 4765048839)) (lf 90067113590792198824411146) (lf 15906611405) (lf 203417436569650)) (node (node (lf 13892706439) (lf 15435874371) (lf 13892706439) (lf 13892706439)) (lf 3959840787) (lf 16443416787) (lf 3547567)) (node (lf 14429642887) (lf 1116994424494424216) (lf 50033349713947) (lf 3408207)) (node (lf 6509830169) (lf 56630151028807) (lf 57731273482279) (lf 3391869))) (node (node (node (lf 92919001391241) (lf 15704342563) (lf 92919001391241) (lf 92919001391241)) (lf 4094042157) (lf 13893197967) (lf 1117027413064843444)) (node (node (lf 1204243) (lf 15369683030) (lf 1204243) (lf 1204243)) (lf 16443154611) (lf 119311441748119) (lf 3260709)) (node (lf 828746454143238280) (lf 102816283967642) (lf 68725987057741) (lf 3440987)) (node (lf 1482921) (lf 963883583378350214) (lf 108807751456828358694338600) (lf 102264245534736))) (node (node (node (lf 13624270987) (lf 128654538260526) (lf 13624270987) (lf 13624270987)) (lf 1433647) (lf 123709085573325) (lf 136905574121656)) (node (node (lf 14161436819) (lf 136354475212896) (lf 14161436819) (lf 14161436819)) (lf 101717107859607) (lf 66526426882121) (lf 3408183)) (node (lf 12550627467) (lf 139100906021037) (lf 6510338127) (lf 3342697)) (node (lf 88859811120682653817520134) (lf 15638077641) (lf 8389501035) (lf 10201096216))) (node (node (node (lf 918828892453707914) (lf 113262180548666) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288719377) (lf 102157552558725185994768402) (lf 139104597410012)) (node (lf 47832447000599) (lf 8120639541) (lf 136903762043081) (lf 3506497)) (node (lf 990895282651824268) (lf 581699) (lf 15101264080) (lf 3391859)) (node (lf 3825541129) (lf 128656686547147) (lf 1892559) (lf 10469531676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f63e3827f10ad 0x1eea47fc5910bd5 0x10ba480c28704fa 0x168a481c44d0abe) (w 0x1692482c37f070a 0xe62483c1a50356 0x240430a490987ba 0x1d5e3d487569217)) (q (w 0x237a486c7950da5 0x1fb2487c8db0b6a 0x1ea437b491189da 0x1c0634f87009227) (w 0x2446479891111b5 0x1e4a48ac1490675 0x246637d89178f2a 0x1dce3c987950ee5))) (q (q (w 0xe623c9c28706f5 0x1ea4368491b8a02 0x247e2da864c923b 0x248635087a70d15) (w 0x1e9a491c7a90e8d 0x1a2c3a389258f52 0x1e3a494c575124f 0x1ea437547578eae)) (q (w 0x24b634e875a9257 0x24943c7492f8b52 0x1b42498c68b124b 0xbbc17346d19226) (w 0x24d620989089267 0x1e9c49bc7a90edd 0x24ee34586151273 0x118623084650731)))) (q (q (q (w 0x1af4232c78d0ed1 0x1194384493d8bd6 0x1aaa232c38b0bd6 0x75413145eb8e9a) (w 0x24fe48e876e8d57 0x1a2a4a0c27d06f5 0x1a7c3d949438f62 0x72c17649458d16)) (q (w 0x2526086818a928f 0x252e22e819d0ae9 0x25362ad855d1171 0x253445d85611191) (w 0x242e2da890a929b 0x18524a7c21904c9 0xdec2ba89518c96 0x254e37b87470ede))) (q (q (w 0xb4a4aac1210319 0xd241ba495785ee 0x9e42de861092b3 0xf541ee84cc84f3) (w 0x194c3b9861092b7 0x24523b9c5df0b6a 0x93c34049158682 0x24ac37b495d8496)) (q (w 0x2586281866492bf 0x61a4b1c50d0afd 0x4440c549658222 0x25a64b2885292cf) (w 0x61c087811110d5 0x25b6050818892d7 0x2644b7c82b0021 0x212c050886892e3))))) (q (q (q (q (w 0x25d6350879c92e7 0x25de08885010281 0x1bfc4bcc74d0e95 0x1c863bb872092f7) (w 0x1c8a4bec50f0ccd 0x25fe36b87238e9a 0x1be24c0c69b0dc1 0xde437cc79f0f42)) (q (w 0x1cee3d4873a9307 0x1e8437649858e8e 0x20be41780108ddb 0x1e724c3c9651299) (w 0x1584463473b8e76 0x2124008498991aa 0x20ce41980109317 0x55440fc81f0021))) (q (q (w 0x1a5c387498d82a6 0xe624c7c6c30716 0x15fc2a5854708c6 0x1a2a4c9c57b1323) (w 0x117c2be47ad8f5a 0x141c1cc854b132b 0x1b924cbc9930a1a 0x151c1cc4945928a)) (q (w 0x13dc48d49998a96 0x215405088a89237 0x158c2b288b89337 0x267e4cb88a6933b) (w 0x15842b189a1917e 0x20bc04d88a89347 0x269e34e86d4934b 0x22aa4d4c6fd04ce)))) (q (q (q (w 0xe624d5c8330136 0x158443649ad88be 0x158446649af90d6 0x20e400849b1917e) (w 0x1ea436e48398732 0x26d648c86509367 0x26de16b89b30ded 0x26e62cc859b0cfd)) (q (w 0x1cb2398c7950e61 0x206c008472d8f52 0x26f63bb87ae9377 0x99c36ac68b0daa) (w 0x1b6634f86d8937f 0x270643582f71189 0xb624e1c1eb05d9 0x136c43c49c58536))) (q (q (w 0x1e7a4e3c86f10d6 0xbdc46f49c98f42 0x1e6c35d49cb90de 0x622373c1b50dce) (w 0x273e0af89cd8136 0x424e8c15f0021 0x206e40d8869139e 0x274e45f882b0391)) (q (w 0x1a024eac7050715 0x7224ebc5990b36 0x1b0a424c8ef1092 0x188234bc1b50d2e) (w 0x62234cc6990efe 0x4240c346c38132 0x27424edc15d13b3 0x25ec1bc482b9056)))))) (q (q (q (q (q (w 0x6b40d882ec93a3 0x57c0ae882e93bb 0x278604c818c93bf 0x6d24f1c0a10319) (w 0x1bb436f493d927a 0xa6c19649e5865a 0x27a64ba871c93cf 0x1d1c4f5c7a90e39)) (q (w 0x1cf63d0873c93db 0x1982486c90d0dc1 0x10542be49ef85de 0x27ce23b88ce93e3) (w 0x27d61a483471025 0x1a2c1bc89130f4d 0x20324fbc3551227 0x218a4fcc88b068e))) (q (q (w 0x23e24fdc7f906aa 0x169a4fec80f06aa 0x1b9c18349ff8b6a 0x205c00846e791d6) (w 0x27764ee80109403 0x33c255816f01e5 0x209e41380109407 0x3ca502c58311b9)) (q (w 0x120426442bd857a 0x7c60d681f0940f 0x1ec2504c2bf0551 0x166c32f47b18e9a) (w 0xa941734a0b8b2e 0x1a743ba4a0d8216 0x214c26d8860941f 0x238429c88c89423)))) (q (q (q (w 0x106c2fb4a13900e 0x1bac1974a158b32 0x6fc18d46eb8d42 0x9ec1bd431b863a) (w 0x9ec4d4837a863b 0x1e063ca8780942f 0xc623d4c7a90ef9 0x19da50cc1bd0386)) (q (w 0x1c0b04a1b8c4e 0x75450b87c4943b 0x156c454899b012e 0xdda4cdc0810abe) (w 0x233a50bc6770df2 0x1b7a50fc86d03aa 0x1df2510c77f0f42 0x156c4d2477d92ea))) (q (q (w 0x288e0a9818692eb 0x22a2512c78f0ca5 0x42513c55f0ab6 0x1e42514c11f0232) (w 0x193c33987919392 0xddc4af832c9457 0x22ac2b188c892bf 0x28be3cc868c945b)) (q (w 0x28c60da80030d72 0x1efa519c2130436 0x220a51ac87f012e 0x1e843bf4a378ab6) (w 0x187c51082d48eff 0x28e61f280449443 0xde251dc2f711ed 0xb8a368c2650da2))))) (q (q (q (q (w 0xa51ec1cb051e 0x1dc2346c68f0d1a 0x189c310468f9392 0x28fe14d832a8ee3) (w 0x1fc2520c29b05a9 0x2182521c2f505ee 0x212a522c88f0432 0x289c5164a4785ee)) (q (w 0x1a7e34f86f0944f 0x632378c11f0315 0x7542d44a2d81ea 0x6cc2ca85869493) (w 0x292e04f818a8b0f 0xdea2cfc59f05a5 0x24dc38e4a4d85ee 0x24de34e86fc8e3b))) (q (q (w 0x1dd24afc34712bd 0x24de1bd8775926e 0x293e31283410d05 0x188a4afc29b12bd) (w 0x1740c44a518536 0x2956252863e94a7 0x18fa3b1c7770ec5 0x1dde342867f0592)) (q (w 0x1d8252bc2190bad 0x177434247618f42 0x296e34f832a94b3 0x233a49fc93f04c9) (w 0x61a52ec8db0ab6 0x25d44d54a5f8232 0x25d65138427013e 0x26ae0ae8a371109)))) (q (q (q (w 0x1c5a393c7990e4d 0x189c45b47178f32 0x29861f280bc946f 0x1dba531c5df0cf1) (w 0xf5c1e04a658e5a 0x29a626784c914cf 0x1d62535c5df0c25 0x4840c347598f2a)) (q (w 0x7c410182e694db 0xb401884ce94df 0x29ce251839894e3 0x29d620c895b0992) (w 0x184253bc49d0af5 0x173613185a50b9a 0x15ea53cc4a50731 0x18c2014a7b894a))) (q (q (w 0x13cc27c839894fb 0x2436486826294ff 0x142c1cc4a8185ae 0x2a1653f857e9507) (w 0x2a1e33c868f0c21 0x161a544c28f05d9 0x1332545c5db0bf2 0x1d5c2d24a8d94fe)) (q (w 0x199416286408eaf 0x36c0c34a8f8cba 0x1942549c2ed1523 0x62a54ac62709c6) (w 0x26cc3b7443b8876 0x2a662d98664952f 0x1d6c2e64a9b85de 0x1a6c34e876f0da6))))))) (q (q (q (q (q (q (w 0x1b7437086e30d42 0x75417d85b505ae 0x1a6e24e84888b9b 0x1974330820d0b8d) (w 0x1a863b185d68d3b 0x1102369c4631359 0x25ba36ec467012e 0x7c2370c82f0ac2)) (q (w 0x29bc17649ad8406 0x61c54ec0db14df 0x1f5c0084a9f822e 0x15fc21c84c48faf) (w 0x22bc2b188cc9543 0x2a9602380b49547 0xe2c0018a2f0e09 0x38401c80350e0b))) (q (q (w 0x63c098813301ce 0x22d42b188d28073 0x28be53b84c881cf 0x12220dbc1b70021) (w 0x158c4134aa781ba 0x166c5474aa9905e 0x23c0c44aab8cba 0x21b42b18868955b)) (q (w 0x1f842b187e4955f 0x2ace24d84889563 0x2ade2678ab5899a 0x47c0c58ab98056) (w 0x10642bd4abb800e 0xe4c28a8abd8afe 0x15844534abf871a 0x27c2560c99d1152)))) (q (q (q (w 0x10de2fd8403086e 0x11024f8c2ef05c9 0x10dc2204ac38786 0x2b162d9865e886f) (w 0x2b1e45f8565115d 0x15ea4c7c98f0369 0x19fa564c57d07ba 0x126c2434acb894a)) (q (w 0x21442b28852959b 0x22042b08882959f 0x22e40a6880295a3 0x23042b088ce95a7) (w 0x214c2b0885495ab 0x1f8c2b087e495af 0x177c29c867895b3 0x21442af885695b7))) (q (q (w 0xefe1eb83be95bb 0x15d24e8c9d10ae1 0x1d343bc4adf88ba 0x1974106866095c3) (w 0x133c1eb84c895c7 0x2b9e341886295cb 0x15f2574c2a305cd 0x24943284aeb88d2)) (q (w 0x2bb631389258d16 0x1eaa577c9270ae1 0x1a2c2908af18e7a 0xfa41f8870495e7) (w 0x2bde27d84c895eb 0xdda57cc35506ed 0xca431149b5936a 0x177c2e943298bb2))))) (q (q (q (q (w 0x941ed804695f7 0x11e4238870487b7 0x1434283839888e3 0x2a0e2828a8288f3) (w 0x2f405c8021008d 0x2bfe1dc84ce95fb 0x261629189850ae1 0x1d2a580c0970315)) (q (w 0x115c307474b95c2 0x23c0c14ae18b6e 0x2c1619d884c9607 0x1fe2583c44d0c1d) (w 0x15d2584c19302aa 0x1ec439a4b0b8892 0x1eac34547b18d16 0x2c3e2a18aee961b))) (q (q (w 0x14c443183610ff1 0x14bc5738b118a5e 0x2c4e2978aee95cf 0x1eaa573c52915cd) (w 0x1a2c3cfc79f0f42 0xe2a58ac6730f57 0x50c3ec470f8e1e 0x2c6612d817e962f)) (q (w 0x1d6a58dc79d0ce9 0x16d42d1868b137a 0x26f608a87d88eb7 0x1e9e3d389230add) (w 0x19e239ac74d0e69 0x10ba3cfc68b0f3e 0x1a7c3d949238886 0x2c7e3458331163b)))) (q (q (q (w 0x1ecc372c7030dc9 0x1322590c68b05aa 0x2bba591c4c5005e 0xd2c1964b25833e) (w 0x2ca6221857c964f 0x2cae59183c10989 0x184a596c0970f75 0x13ec34e4b2f889a)) (q (w 0x2cce27d85789663 0x7c2498c931123d 0x2cd617282e7005a 0x168a49cc9390d15) (w 0x3641734b378b6a 0x1c26384838a9673 0x2cee307868f0ce5 0x171a59ec8171451))) (q (q (w 0x189433b4b3f840a 0x2d0e22185809683 0x131426781150a2d 0x1c36386838a968b) (w 0x2caa232c24108c9 0x6845964b4789f6 0x1e9e3d3868a965b 0x62c0a980930021)) (q (w 0x1fe43dd81551452 0x205c0cc81a112d2 0x1d343a04817895e 0x28a658e868a8e83) (w 0x21723adc75b10b9 0x13cc5954b1d9262 0xcb2567cadd159e 0xc144de4a299452)))))) (q (q (q (q (q (w 0x19fc43149bd948e 0x2d26294852f15bb 0x2bc63458af10a45 0x15f45a5c4a30afd) (w 0x2d3e1d1842e969b 0x13125a8c3a31205 0x16c0c54b538772 0xe6c2194b55830e)) (q (w 0x2d6617a837a96af 0x2d6e22184671215 0xaa215ec0d10579 0x6b40f742a98362) (w 0x18fe2cd863e83df 0x1622320c59b0c81 0x6c415345898366 0x8ce0d78232854f))) (q (q (w 0x7ca11ac1af0469 0x16642fa41f3835a 0x171e2cb85c68beb 0x17da2e4c5970b91) (w 0x16642f945f78b32 0x28260d88a088be7 0x88252ac59b14a9 0xdfc1d74221834e)) (q (w 0xfe61c083f8875f 0x88a1fbc38107ed 0x163c2df4223834e 0x18e62c986388b7f) (w 0x11fa0edc1a503b5 0x69c10f447f8706 0x77e0d281de843f 0xeb20eec1a503b9)))) (q (q (q (w 0xdfc1d543ad86fe 0x16160d585848757 0x15ea373c8430dcd 0x69c5194b5d8a92) (w 0x2bd61c08af49467 0x11c2589c55b1625 0x156c4c244718706 0x1a4e3498002930b)) (q (w 0xa34ac6950005 0x1ae40da40038d22 0x1ae635d81b48d23 0x6d235dc6bd0369) (w 0x1b040da46bd8d7e 0xade36d82b6836b 0xe2a35fc7070715 0x1c6c208438b8e16))) (q (q (w 0x1b063d9868a8823 0xada345c7af0d15 0x1e8420842b78f42 0x1ace3ca86b28823) (w 0x1ab235ac74d0d69 0x1e643a846ad8e06 0x1c0e3cc87108db7 0x1b2a362c7990d89)) (q (w 0x1e6c00146cb8f32 0x1ae63cd86b88007 0x1aea35fc79b0d7d 0x1e3438446bb8f1a) (w 0x1af63b686bc8e0f 0x1a8a1c5c76d0715 0x1d1435346a38e8a 0x1ac63a286b08d4f))))) (q (q (q (q (w 0x1a4a384c7450e51 0x1d1438646938e8a 0x1ba637a86e88e17 0x4234ac6f50d29) (w 0x6ec00841ad835a 0x6ce0d980108377 0x420d1c1a30021 0x6c400841af835e)) (q (w 0x6e60dc80108363 0x4237ac8230021 0x20f4008470d906e 0x1c6e3fb80108e23) (w 0x42394c8450021 0x1ee400847459082 0x2600481c88023 0x722006c00d0391))) (q (q (w 0xe142c2400f801e 0x16542c441c98b1a 0x137c26a870a8b0b 0xba6174884a8b13) (w 0x165622184691215 0x2c9a3a6c3ef169d 0xdb43274751829a 0x27243c786110cea)) (q (w 0x1a2c5868921141e 0x3400481b08edb 0x1e561a383768f1b 0x21423ccc3cd131d) (w 0x1e6e22f8b1d0ac6 0x8d23d0c0270249 0x26b417647af80c2 0x1c06c8a6e8f67)))) (q (q (q (w 0xcec12582348f73 0x2c06e87f7867e 0x20de49086f69047 0x20f633b89150a45) (w 0x2484586879d0e7a 0x211649c86129083 0x2142485c1490311 0x1d8c345491596a6)) (q (w 0x17d2593c85f15f6 0xcea5a7c68304b2 0x24043094b5f82ae 0x1a5a5b0c44308ce) (w 0x1cec2924b6386a6 0xd2c29c814d0cf2 0x62402b817696cb 0x20dc1bd4b6782aa))) (q (q (w 0x33416380f096d3 0x2dae0c3817702f6 0x2baa5b6c6950ea9 0x17411a4b6f8a9a) (w 0x2dce0fe869696e3 0x194a5bac6f706f1 0x280248cc37b1232 0x2dde006800f0012)) (q (w 0x149c25c81491459 0x64041839d08e2 0x1cd4218842f0102 0x250c1f7873d0e46) (w 0x117c3dd8851161a 0x205442c844308d2 0x20e268885f080a 0x1e7a10ac215131d)))))))) (q (q (q (q (q (q (q (w 0x24ca3cfc85f0bbe 0x177c4224933851e 0x2d6c5678920908b 0x19dc3ce87a3141e) (w 0x12742a4852913f6 0xe642a388630c4e 0x2bd23d1c85d10b6 0x1e8c43049fb88fa)) (q (w 0x216c5a583988f47 0x2b3e39d8522945b 0x14823d1c7a31459 0x177c1f786730e76) (w 0x17e42ff885f10a2 0x19cc4f4842e8e77 0x217a4f4c5df07de 0xe6c4f48a2d8bf2))) (q (q (w 0x214c5a984c510a2 0x218c294873b08ee 0x1eac33b473b8886 0x1274251873a93d3) (w 0x218c430862710aa 0x1e8c42d83990a8e 0x216c1cc84a30afe 0x2b5c2b189148e77)) (q (w 0x1e8c39d891590aa 0x216c1cc849d0946 0xce40ae82a68e77 0x128c34e47a3867a) (w 0x1cec42d83990952 0x14843a087789697 0x21442ef83ef0c1e 0x14a42fc85ff10be)))) (q (q (q (w 0x1de643184770886 0x1de442985ab0989 0x2d2c32e857f0b66 0x12a424e85470946) (w 0x1cec42d839910aa 0x2b5c48a8b308b57 0x12a424e84a30b56 0x16ae39d885b0732)) (q (w 0x19da39dc83706ed 0x1de61a5814d159e 0xdf63d2870106f9 0x19dc3a8861b0a45) (w 0x1e96221857e8ea3 0x188248ac61b0ced 0x2c34420877f051e 0x2b3e1b086829083))) (q (q (w 0xbbc4de8305162d 0x2c5e2d5857a937b 0x149a5a5c30515d9 0x1a345adc4310096) (w 0x3e407e869115ea 0xa0414285bb10a2 0xdd43078b610972 0x1cf439187350c56)) (q (w 0x250c49286f70ede 0x213c42c8921161a 0xc142218477102a 0x1a0c33f83410bba) (w 0x12342be8b4b10c6 0x1f6425284d10b56 0xe6427988530a0e 0x3f658b886110b6))))) (q (q (q (q (w 0x2bd25b0c0f50315 0x189430e4b79873a 0x2df6385875c96f7 0x62a5b6cb6d0391) (w 0x3545004b7f8126 0x2152591c4c91646 0x4740c540fd81fa 0x15ec2798ad69703)) (q (w 0x16ac42d839901fa 0x16ae29c877881fb 0x1de62f385e5131d 0x5245c1c0f5030d) (w 0x183a5c3c4b9170b 0x177c3074b899272 0x3f42828b169717 0x19fa07ec85b0732))) (q (q (w 0x2d3e31d8b17969e 0x1d425c6c3491225 0x18523a8c539029a 0x2e3e1bd87758eea) (w 0x2e46428856310a9 0x260e1aa898315b5 0x2b723bac77506f1 0x3f256dc6250c4e)) (q (w 0x37c3dc4add957a 0xb26164863e8f73 0x2e4e0a4828f0675 0x5da39fc7810e7d) (w 0x3c25cac187026a 0x2e5e0bf817b019e 0x21325cac1571729 0x14a431385ab1082)))) (q (q (q (w 0x1f62420c54d0ff2 0x214c5a5c4fd1696 0x2106268884108ee 0x1e6c42985f90105) (w 0x15f45a580fd09a2 0x3f4420862709a2 0xfbc579408390c2 0x19fc16486848f37)) (q (w 0x152c20d857c8593 0xe4c42d877701fa 0x20c43180fd0a96 0x2dda041cadd10aa) (w 0x2c44342484190b6 0xb9c5234af38a52 0x249431082ef051e 0x12e407a878115b6))) (q (q (w 0x291e42987ad0e62 0x149c02880c10d29 0x1a52588c3ef0bae 0x188c0618af516b6) (w 0x291c2ee8b110392 0x14ac385870f0ea6 0xe741d285290a5a 0x12dc25c856f0746)) (q (w 0x1cf43b0872312f2 0x2c344a187310f02 0x213c42c844d0f5a 0x214c23b8851102a) (w 0x1484214856e948f 0x1cc439e8979096e 0x10a63d68b0d1286 0x2c464308a4710ad)))))) (q (q (q (q (q (w 0x10c44818019075d 0x8e419743af889a 0x1a0c0da884d0682 0x2164312862b15ce) (w 0x1872573c529102a 0x7245738b4b8a32 0x1d4c1d783ef0a36 0x16ec35f870b0e26)) (q (w 0x183c30985b50b7a 0x14ac296884f10b2 0x1e04360869f089a 0x1dbc4a187230f5a) (w 0x26f44924ae79242 0x2d241648adb095a 0x12bc4308ae70bba 0x2c4442888570a52))) (q (q (w 0x2c4622687a695b7 0x218c428885715b6 0x10a623b842895b7 0xdda56dcadb10a9) (w 0x1a142568341137a 0x14a44308b490592 0x12b42ee8ae6895b 0x15ac43086c10e02)) (q (w 0x12b643084db1422 0x12c00c86950e29 0x240c21883af08fa 0xebe22685210a4a) (w 0xe6238ac1110991 0x6122a8c5510aa6 0x10cc0a489bd8102 0x1334237839b0a46)))) (q (q (q (w 0x1f6422681110e2a 0x1c8c586873d09da 0x214425688511286 0x2b6c4308a1110aa) (w 0x1e9a256c86310ae 0x1e9e42b844d09a2 0x134457384af148d 0x291e428886110ae)) (q (w 0x17745a484a50591 0x1e9c2948857148e 0x2b2a3d3c86310a2 0x5345824a478946) (w 0x291c1644acb8292 0x21543d384ac948f 0x1e9e1948526895b 0x11dc56dcb870a4d))) (q (q (w 0x2c160cf837695cf 0x16f430a81fb0c9d 0x193c2da81c89693 0x6d415682b10c3e) (w 0x179438587531692 0x139433986770bce 0x245c4e48a0f09d2 0x2c343458b110f02)) (q (w 0x2d2622686270f5a 0x2d245adc5df0ce5 0x2c344e4852f0c4e 0x205e40b87d89693) (w 0x2d242b384270959 0x2164427881510c2 0x2d2623784c4895b 0x240c2908b778736))))) (q (q (q (q (w 0x2e6606c8488970f 0x205a5cdc4cd098a 0x4442664817833e 0x2e7e08a84cc973b) (w 0x2e862058409085d 0x10bc02780150d29 0xc0c0da4ba38866 0x2e9e1b18840974b)) (q (w 0x151638387430a89 0x187c30e80cb08fd 0x2ea63a981c88e87 0x10cc217804f07f1) (w 0x12b6256885487f3 0x183c30a840f08c9 0x13325d5c5b508cb 0x10242e94bad8736))) (q (q (w 0x1a5c3af4baf881e 0x2ec63138b5a8ebf 0x2ece19f835f0469 0xa9a5dac3bd0999) (w 0x2ee619e8bb78576 0x1bdc1bd4bbb867e 0x8c40ad833c977b 0x2f0606d82e6977f)) (q (w 0x2f0e256808310ad 0x2f1625688571592 0x188429183250ced 0x2c343c0873d1392) (w 0x11dc5e285290f5a 0x218c313885310aa 0x2562192c84d10c2 0x12da5e2c2850606)))) (q (q (q (w 0x37c4114bc78746 0x2b24294883c9047 0x215423b8621051e 0x214c25688571786) (w 0x1cf43d68781064a 0x218c3138b0d1392 0xa040da432590c2 0x111c2f2860e907b)) (q (w 0xe3c1ea8b9a9793 0xe3c1da8b9a9797 0x2f3e5e5857e979b 0x2f3a5e8c46f0c41) (w 0xc945e18bd389f2 0x20a192c4ad10ae 0xe9457a40839592 0x12e425e84d51787))) (q (q (w 0x5240a5818701ea 0x1cc439e85230a42 0x216423b87ad161a 0x52e1e28861102a) (w 0x21540a58bd310a5 0x14a44cc854f0ff2 0x215c192885b0106 0x3340794083895a)) (q (w 0x1e2a0a5c145028e 0x1b3411043258d2e 0x47c5da44ad8d76 0x249e493857297a7) (w 0x1f64047819d0f75 0x61c4b48189167a 0x1c5c4ea496990a6 0x2df42df471787f2))))))) (q (q (q (q (q (q (w 0x2f56040843296fb 0xaa25ebc0810311 0xae617682eb0572 0x2f525ecc11d03da) (w 0x2f564b481890746 0x2bbc17784d10cc1 0x2045ab4bdb86ee 0xe625abc18d099a)) (q (w 0x2ed227ac4ff09ea 0x134c2b74bb58246 0x14241cc4bdd8a76 0x12a454745098a22) (w 0x128c20c89088a23 0x18f418a88409213 0x11942d9865d0cca 0x125426e84d90fb2))) (q (q (w 0x213c42c85730aea 0xd241bb4bdf8cd2 0x7f60fe8b7c97c3 0x7ba5bec34906f1) (w 0x16c4016820305be 0xc2c32f41ef899a 0x1a4c36442df8c7a 0x124438746c983b6)) (q (w 0xed40f7866497c7 0x17bc1af8684876b 0x18f41ad868297cb 0xe3c1ef8a8e97cf) (w 0x1a44365821e97d3 0x1eb43c0861c97d7 0xe8c5c184bc97db 0x148c0a485f910ba)))) (q (q (q (w 0x11dc4a187350e82 0x215c43188550a5e 0x2c8c58487d897df 0x524291846f0e2a) (w 0x2174226857317aa 0x1d1c39187410bf2 0x215429789211286 0x2fbc429886310ae)) (q (w 0x2f5615282ec9647 0xd943424bef8236 0x2b8c5d34bf18bde 0xc3c4204ba78d06) (w 0x183c2d9866505be 0x19925f9c5dd0bde 0x2fde2e18bf5861e 0x30c3108625174d))) (q (q (w 0x15a426c870f1746 0x11dc1d184b7097a 0x14a440a884f10b2 0x14c43fc852b0a5a) (w 0xab42cf861e97f3 0x67c1408377036a 0x199417783150fb2 0x183c425870b0b66)) (q (w 0x17745f98ae10c26 0x7d440a884f10b2 0x1b2c110832e8b3f 0x240c3b383f10a36) (w 0x1194307839f11fe 0xbbc14086650b66 0x213c42c837706f2 0x886226852b0a5a))))) (q (q (q (q (w 0x44418a803f0289 0x67c0d087d90f76 0x1a1442683410442 0x2104226859f15e6) (w 0x214c5d386250c7a 0x14c43fc8bf117f2 0x172c294852d0a56 0x2c8c041866910ae)) (q (w 0x1c8c490876f0dee 0x1e044c089430e6a 0x215458686ed0f5a 0x2e8a110c5f910ba) (w 0x3041f4870f089a 0x148425e84d909a6 0x11dc1d184290a46 0x1c8c40a884f10b2))) (q (q (w 0x21544a187410e6a 0x1d1c40b85728853 0x8842148853089a 0x215c2fc885d1242) (w 0xe3c1c980fc8443 0x12f40618ba28853 0x1d4c3aa870b073a 0xb441f886c888cb)) (q (w 0x10bc06181f70036 0x7241d184bd0b4e 0x19ac30e862108ca 0x14cc5a186150c1e) (w 0x205442788590a52 0x10ca232cbc908ee 0x3d40a487a5137a 0x17e442e83a3097a)))) (q (q (q (w 0x1d643c084650a46 0x1dbc39187350e82 0x16cc49089430f5a 0x20c2e5885b151e) (w 0x11dc43182210852 0xf6456e446590aa 0x10a45cd885b151e 0x884041846510a6)) (q (w 0x171c0df864088cb 0x1f6407f884a8a37 0x1984189830b0b3f 0x171442046c98c7a) (w 0x3f62f685ef01fa 0x188414782d105d1 0x72c07a86250cae 0x17161f385da85d3))) (q (q (w 0x14a4420852112ba 0x3f4174867f15c6 0x16cc2d384770d92 0xc3c18a859e81fb) (w 0x5341f3852685d3 0x92c3fc884d0bb6 0x17bc3428bf117ca 0x148c56587f88497)) (q (w 0x92c294854f0cfa 0x188414782e91082 0x1b2432e86650c4a 0x1e0425e80fd08ee) (w 0x1eb439a87410eb2 0x21742c383a31286 0x88442a84770bf2 0x2b7207ec4650106)))))) (q (q (q (q (q (w 0x88407e8853179e 0x177c30b8b3a81fb 0x1e6c1f78b27089a 0x16cc42f88550a5e) (w 0x19743128b5a8443 0x217c04189210f3a 0x218c11088550a5e 0x2102110c0fd10ae)) (q (w 0x1fe4342836306ca 0xeba125c5290a62 0x1e6c58884770792 0x240c30785dd0496) (w 0x213c2ce85c3089a 0x215c1f78083102a 0x24843b785b30442 0x217c4a187410e46))) (q (q (w 0x1a52174c85501fa 0x21343d3821d08fa 0x14b42958af30e1e 0x176440a884f10b2) (w 0x1e6a1d7c5d30bba 0xe7c42983af1692 0x168c1cd83a3074e 0x1d84174885d0b06)) (q (w 0x2c343a087590f02 0x217c1f789430f5a 0x88442b885501fa 0xf2c0fe42e98b66) (w 0x113448186130c1e 0x190c42788590bba 0x80c2d841fd8b3a 0x7f4481839b0496)))) (q (q (q (w 0x7f6295852d0cca 0x212c1888b050fb1 0xbbc30f83230536 0x213432e86650c4a) (w 0x174c2ec85dd15e6 0x1d840fe885d0b06 0x1bdc3b787230f02 0x24844a187ad161a)) (q (w 0x3f442f83ef0b0a 0x20c110885710aa 0x2e1c42941fd85d2 0x1e6c391874108ee) (w 0x3f442f83ef1286 0x7f60fe885710aa 0x19ca110c5291685 0x183c110879b0c2e))) (q (q (w 0x2484593876f0f3a 0x177c0fe885507de 0x2a3c2d980fd10be 0x7f4214808310b6) (w 0x2e6c429422190c6 0x15ea125c39b0746 0x216c11082e99332 0x119604185c103fa)) (q (w 0x1e6c2cfc5290af5 0x217c42a81fd08ee 0x248c599461781fa 0x2f340f789990736) (w 0x250c391861710a6 0x217c1f7858510b6 0x1994110885501fa 0x7be04181fd08ca))))) (q (q (q (q (w 0x10bc2d186070ba5 0x2c3439187590ec2 0x160c12589430f5a 0x7f421481ef10ba) (w 0x215407e885f07de 0x7be23a89fa81fb 0x14a42988bf10ff1 0x8860a4818683fb)) (q (w 0x3f42688ae710a5 0x21544a187410e6a 0x11340cf85748497 0x92c28187d908cb) (w 0x3f426889210e8e 0xfbc516424b8106 0xefa125c8550496 0x92c42b4617805e))) (q (q (w 0x195e0cf85708497 0x215a364c477178d 0x1f64490874708ca 0x1cd436488530a06) (w 0x1344125885d1286 0x92e07e808310aa 0x24843a3865710ad 0x1b22232c5030fb2)) (q (w 0x17e442e46578f62 0x92c27d88530cae 0x20c42a80fd09a2 0x1cd43a08ada8d93) (w 0x1b2442f83ef1286 0x92c27d885308ee 0x20c42a80fd09a2 0x3f612c86828107)))) (q (q (q (w 0x1d42125c44d1715 0x25c0c446c98696 0x12e45c285228ea3 0x197a3b3c7350e82) (w 0x2cf40c547a58c4a 0x25a43dd8b09012e 0x11923d3c4af033a 0x1d9c4a1446589a2)) (q (w 0x1194429876788ee 0x288a232c85509a2 0x7dc4c747b18232 0x8ec316862f1083) (w 0x1844570860f080e 0x2c9c2d285d50ce6 0x21743cf85830bbe 0x1d842fd85ff10be))) (q (q (w 0x2c343b7879d0eb2 0x213c42c89210f5a 0x16cc0418851102a 0x177c42f484d90c6) (w 0x24843ce86730bf6 0x1894431808310a2 0x1a72426c84d0cba 0x2bba481c38f0c76)) (q (w 0x7644254817902e 0x25a6306837a9247 0x205c27787a70ae6 0xbbc23a86bf0e72) (w 0x101431286650c3a 0xe6434e85b30b6e 0x2e6c1cd83b10b46 0x217c42e85831206))))))))) (q (q (q (q (q (q (q (q (w 0x1d643c085fb0bfe 0x24843d686f70e8e 0x2144427885910b6 0x213425786430106) (w 0x168a1d8c85708ca 0x197434685b30752 0x18743118625018e 0xabc31c47a78b06)) (q (w 0x275240bc61d0c46 0x217c42e83ed0f4e 0x148c02985fb0bfe 0x1d043ac87810a42) (w 0x250c3d684d909a6 0x205442788590ece 0x1e9e23b808310a2 0x5d2426c5ef0d01))) (q (q (w 0x1e9c42949bd80ea 0xec623288570762 0x1972232cb4f0731 0x21523d3c67b07be) (w 0xbbc33143b18762 0x189433349fb8c4a 0x12dc00e83ac9447 0x17ec42843ad8972)) (q (w 0x17b41644a2d8106 0x17fc42842c98732 0x1d9c42a4acb8106 0xeaa3b3ca1110a6) (w 0x169435f801f0e26 0x16d422b84530c52 0x213c42c875b163a 0x1eb43ac885d0106)))) (q (q (q (w 0x24843a385830ade 0x2b6e257886110ba 0x160c3ad839b1739 0x13b43ec84d110ba) (w 0x175256dc86115b6 0x6d42f186110472 0x194c2d2870b03f2 0x115c22986290c56)) (q (w 0x213c42c8b1d0b6a 0x1e3c3b78583102a 0x1d843d687591242 0x1d9a56ec85d161a) (w 0x1c4a3b3c85f15b6 0x2b2c3b347138d7e 0xec61d88857145a 0x1d9e14082850d2d))) (q (q (w 0x62256dc41514e5 0x43c1734ae380c6 0x2bce385878895cf 0x183c3a5c74b0ae9) (w 0x2c261e785a2960b 0x215258ec21d0bb1 0x215c1d888630a5e 0x37406a8afe9647)) (q (w 0x169400f85a295ff 0x14642e983af0c0e 0x19a42c18add102e 0x1d844a1874110ba) (w 0x1eb43ac8b0d0efe 0x216422b870b0f12 0x215c296852b109e 0x28b442f4add8762))))) (q (q (q (q (w 0x24843a3857515ba 0x215456588571646 0xebc090892295bb 0x187423785190992) (w 0x16cc1e8865d0c4a 0x1d6c2d185a910c2 0x134459183b110ae 0x1d844a187410b06)) (q (w 0x1eb43ac8b0d0efe 0x2d2440b43af90ba 0xeac00f85a50b6a 0x275438587030f12) (w 0x21641d7839b0792 0x14b45918669109e 0x214c42b83b10a56 0x1dfc2c184d10106))) (q (q (w 0x21743d68759161a 0x2b74516885f0bfe 0xebe42a808310a2 0x1e0a3adc78f0c99) (w 0xc5433247838e6a 0x1dbc5ef49238b86 0x172c0fe89210e8e 0x7f61d888571646)) (q (w 0x160c586877f102d 0x2b2c42e81fd10be 0x284426c870b0f12 0x2b74268856909b6) (w 0x14ac1d784af08ee 0x213c42c88550a5a 0x2c8c33483b110ae 0xebe579881683fb)))) (q (q (q (w 0x17d21d8c2ff0d2d 0x25a43294a118726 0x25e448b86f70aea 0x25a64a187ad1242) (w 0x1eea516c4770971 0x54c0c24acb8342 0x2bce23b84b695bb 0x5545008b2d1291)) (q (w 0x67c3ec875102a6 0x7f456581990ff2 0x7f6041885110ae 0x61a4a4c6271369) (w 0x3e43824a01822e 0x12e400e83a10c5a 0x1f6423b8af30c3a 0x134427d850f10a6))) (q (q (w 0x2b2e40a884f10b2 0x8ec31683c71081 0x168c2d28611056a 0x16cc3cf86730c1e) (w 0x2b2c2bc8aab0a52 0x283c1fa83ed0baa 0x1d643c087611392 0x2c343458b270e6a)) (q (w 0x21642c189430f5a 0x10a43698815109e 0x17fc42e885b03fa 0x21442fd885f0bbe) (w 0xfb642a88630106 0x189c5d88b4b164d 0x1eb43c088550b06 0xfb44308b0d1392)))))) (q (q (q (q (q (w 0x17ec42f85ff10ba 0xfb6431808310a2 0x142c3cfc9990af9 0x214421486d3102b) (w 0x7f41f6885b0106 0xb264cc82c89083 0x10a4369879f07d9 0x7f4041885110b6)) (q (w 0x212c14782e487db 0x1f6423b82fb0c46 0xfb427c850d10a6 0x169432981cb05de) (w 0x1e0448b85830b6a 0x1eb442f885d0eb2 0x210443085fb0bfe 0x21540fe808310a2))) (q (q (w 0x10a4369857f09a2 0x7f442d808310a2 0x7f631e86608107 0x15fa1f6c4a90731) (w 0x1a7c1974429902a 0x2a0c4cc8994865f 0x117c54148158a16 0x216625286409083)) (q (w 0xb9417581170551 0x10460358410932b 0x148a565c10f0315 0x272c3274b23829a) (w 0x2cb61dd84cc964f 0x2cf634886cb0445 0x14c443d83610ff5 0x8b419e4b438a5e)))) (q (q (q (w 0x2d2e0a989ba9693 0x21e25a7c4fd0999 0x20dc4ac4b5b860a 0x2e2e1aa887a970f) (w 0x2e762dd85bd0ef1 0xcfa5a5c1551695 0x189c43c4ba78462 0xbfc1a78376978f)) (q (w 0x9d413b869097bf 0x15342a4839897e3 0xd0c17e837697e7 0xcf415d833e97f3) (w 0x24841a38b7497f7 0x3c00689ba96eb 0x2e2c3fd4bfd90e6 0x18725c5c54d0a96))) (q (q (w 0x113c3de4bff8c4e 0x300e18186969803 0xcf25fec00917f9 0xaec341422f845e) (w 0x30160ab81888577 0x26ea603cac90a29 0x2ff2604c15f02ba 0x119c2be4bfd90e6)) (q (w 0x30360ac81789817 0x2d405c820907b5 0x30360758c0c87b7 0x246613e85b51231) (w 0x303e0bd80cf02fd 0x304619e80db0671 0x212c4b980951801 0x5e412b807c92e7))))) (q (q (q (q (w 0x140c3f34c0182ee 0x1972609c2f51396 0xa6c30f45118a22 0x2a3c28d869c982b) (w 0x2a3e15f82a68a37 0x305e06b80270361 0x24fa60cc6d904c9 0x238249fca6b0432)) (q (w 0xb8419f4c1b95f6 0x307e4db837a983b 0x2534610c11f1065 0x62c0c489ab02be) (w 0x35c0d84c23910a 0xbd44db8376984b 0x9cc13849b7868e 0x30a611d8a30984f))) (q (q (w 0x2eea615c603144d 0xbd460f4c2d845a 0x47c08c882e983f 0x30c62ff8a26985f) (w 0x20ba619c29b05a5 0x1c540c280dd02aa 0x1f9440280970222 0x6840cf81990f8a)) (q (w 0x30de06e8974986b 0x261c281818b0992 0xbdc3f288d30222 0x20124c3c94d05ea) (w 0x1f940aa8883136e 0x3d40888c2f13be 0x266e4cd818b0312 0x30d43e284c11601)))) (q (q (q (w 0xeee1dd899b0342 0x266c61ac19f0fc9 0x133a4cdc11f0222 0x266c0c58187186e) (w 0x289c0ea89870776 0x30ac42a88c9129a 0x2a721ddcc3114ba 0x62c0c38975013e)) (q (w 0x25345138c2b0242 0x17ec46849879862 0x864131499b8432 0x261c1dd886c953b) (w 0x201c0c889b68777 0x1f9c437815503aa 0x47c08881211066 0x62c0c48c2301ea))) (q (q (w 0x156c42b894d12ea 0x30c452e8c2b0776 0x754176886e92eb 0x1bdc48e82670396) (w 0x9ec0ca834706f2 0x54c06d87c7100e 0x61c04080971356 0x29744ba81190316)) (q (w 0x215c4a68a271862 0xeee61583bb0ab6 0x25361a3819506f1 0x1e4a4bacc1310dd) (w 0x107c2fb49878336 0x1f8c08c87d69357 0x80c15482e6936f 0x289e15c81f1037e))))))) (q (q (q (q (q (q (w 0x29760eb81cf1461 0x1882609c27f0f7d 0x282c4764c238536 0xdfc38983aa9857) (w 0x30c636c82628e27 0x2d6261bc5ff11c9 0x16345184b5984fa 0xf642664c39870a)) (q (w 0x26cc1694c3b87c6 0x21c1334c3d8dee 0x13240158a66987f 0xa415c4a67899e) (w 0x13445d64c41944e 0x310e313864e975b 0x311608e811712dd 0xcea623c20f00c9))) (q (q (w 0x2c0924bb39766 0x31140c64c49800a 0xb9408e8c249897 0x75446d4c4d85d6) (w 0x31460e58262989f 0x66c629c0ff183d 0x15fc2a486d298ab 0xeec2878c578af6)) (q (w 0x424086882e98b3 0x3bc369857e98b7 0x317662d83bb0286 0x11e4369854d0af9) (w 0x31761dd8c5d0a0e 0x99c62fc0810315 0xd541bc86f7123a 0x316c62e8805032a)))) (q (q (q (w 0x31543f2899711aa 0x158456089b10776 0x25c62d818a98bb 0x30144cd8ad098c3) (w 0x2a040c888051582 0x2b6407f82f518a6 0x31743e2809718c2 0x266e13e85611582)) (q (w 0x75456a85ff1581 0x33c0c3499b9336 0x314e56d857c9503 0x31760ea85ff15a9) (w 0x2a4608b8a9105cd 0x62a2f8c5f10d09 0x2a44417809f005a 0x2b044cd886d189a))) (q (q (w 0x20544c9499b8ac2 0x1b82631c3bb102b 0x1eca632c11d022e 0x61c06d899b04be) (w 0x27c2b0899d134a 0x1ece5608c650316 0x1eca633c62711a9 0x257a3d9cac10bfe)) (q (w 0x54c5688805032a 0x27c4d2814913be 0x2b044ce818b030e 0x2b6462e8c54934b) (w 0x2b0413d89a518b6 0x26bc4cd82ef0ac2 0xf6c22049a58f66 0xc6c54184150842))))) (q (q (q (q (w 0x119c630857f0afa 0xeec4d287c5012e 0x266c2b08ac11362 0x21042be431b8f66) (w 0x2a223d9c3bb0af6 0x17a4348499b8396 0x39407086130d1a 0x4cc0988455006a)) (q (w 0xff456140358072 0x26c41dd8a830a16 0xe6560809b000a 0x185425485b30cb9) (w 0x1ecc2bf84430da6 0xeec26884e311a6 0x38656085611362 0xd435a86ff0f25))) (q (q (w 0x225c41688cb01c2 0xc6c04d8b610092 0x9fc0c785611582 0x21042548660806b) (w 0x1dec380879281cb 0x1b4a01ac18f006a 0xe42bf40e581ca 0x1ecc2ff80e50776)) (q (w 0xe656089b10776 0xbbc01c830511a5 0xd618d8561006a 0x1acc50780e10265) (w 0x253418086fb0dfa 0x6244ef8ad116c2 0xdc13f818f000a 0x158418d809b006a)))) (q (q (q (w 0xf6c36e40359582 0x16401a87c508ce 0xeec093818900c6 0x2b0418d809b0ac2) (w 0xde1eb83c2806b 0x2b8a070c5ff0afe 0x4c656080e58136 0x286c177803911a5)) (q (w 0x24ac4c0879d05aa 0xd2c14d832d0dde 0x5244ef89af15a2 0x62c0c480f5021e) (w 0x2354002857b0a52 0x117c23c809b132e 0xe64d88ac10776 0x4c401c80e10881))) (q (q (w 0x15841dd80350fca 0x2b0418d809b000a 0xe60aa8188806b 0xc6c04d8035100a) (w 0x2b5a01ac5611582 0xd656080350c06 0x1a603380691461 0x10ca070c5830c3d)) (q (w 0x114430a41318746 0xc6e2268b048267 0x201a1fecc4f10dd 0x55c0c3445586aa) (w 0x1ace22684308bd3 0x1b0235ac27d0c21 0x1bee1a486ef94b6 0x1e4e10f86930d9d)))))) (q (q (q (q (q (w 0x253600789db1111 0x22240068009103d 0x296e04e818a934b 0x18040f94a89821a) (w 0x14c443641f384e2 0x269600789a49587 0x6ba568c2a7066d 0x57c19e4b05845a)) (q (w 0x14e41be8a62989f 0x18fa1bec355032a 0x315634286810952 0x316e084815d0319) (w 0x280262ec10f030d 0xd7c3d14c6181b6 0x1a0420f85f498d3 0x31b64ae8c6b8d06))) (q (q (w 0x1a14637c24f0be9 0x31b663683930952 0x31c62d885f90b09 0xe3c2444c738b66) (w 0x9c263ac4cd0782 0x204a101c2070406 0x20ca63bc52f0a62 0x31e6442815f02ba)) (q (w 0x62a63dc1e90571 0x2acc63a4c7d8242 0x234c27687e498eb 0x32061f7842e98ff) (w 0x5fa641c3ef0861 0x32162a6857d083a 0x297a0f9c20303e5 0x264008420382ba)))) (q (q (q (w 0x2ad252fc09d012a 0x632538ca710062 0x4844ee4ab5813a 0x32260af8186990f) (w 0x484047809313b9 0x20142a188d49917 0x189c3e84c8d98ee 0x62402e833c991f)) (q (w 0x2af42ac4c9182be 0x305c19d4c938af6 0x35c5684c178312 0x160c43a4c95866e) (w 0x305e6488c16992f 0x32661f883e908e1 0x62264dc35b0671 0x108403e4c9d82be))) (q (q (w 0x32860928186993f 0x328e1c6838f0ab1 0x2b22509cc8d1425 0x13442bd4ca59946) (w 0x30f41ba4ca78a52 0x11a42358398987b 0x19841f18b3e9953 0x2cfc3324cab8cbe)) (q (w 0x32ac32084a5071e 0xac42058798967f 0x19cc307823f03f6 0x15ca3ccc6110cea) (w 0x16d43084cad889a 0x502658c27d195f 0x1c8c2184cb38082 0x32d62b183ef1286))))) (q (q (q (q (w 0x32de31e835b0d01 0x1cea65cc7810c45 0xfbc292473b833e 0x2e6c00383c09977) (w 0x177c5c44cbd8912 0x32fe1f185c89713 0x99a106c65b041a 0x14a4342465b92fe)) (q (w 0x330e2e083989983 0x33160cf82f516d1 0x24be2c1892f0d15 0x331e44784e30fb9) (w 0x332643c84e30fb5 0x1ca22e4c3df0b91 0x3132665c7d709c6 0x138c3f34ccd835a))) (q (q (w 0x137446f4ccf89b6 0x1f8a667cccf0fe2 0x2a4a668c8bb09da 0xf7c1f64cd3822e) (w 0xfb62bf8abd0af6 0x33560df81e11329 0x335e1c7839308d9 0x33466678cd11189)) (q (w 0x229a66cc3ef11f1 0x282266dc7e109ba 0x19d2504c2e701b6 0xf64595477d8efa) (w 0x13743f74cdd898a 0x127c2444cdf91ba 0x151c2fa868899c3 0xf840224ce38726)))) (q (q (q (w 0x28b43c1862299cb 0x5744ee478388ee 0x4844aa815f19cf 0x13141ec866499d3) (w 0x12ec1d189f287b3 0x199466844c58972 0x8b46124ceb89a2 0x184a676c33b067a)) (q (w 0x33be2948a5994b2 0x11344344cf18ede 0x33d6076814699e7 0x33de084810d1375) (w 0x1a6a01ac4af0069 0x4846224cf981ba 0x33de0878cf6988b 0x30324d1c9a30775))) (q (q (w 0x3c3c64c0d86b2 0x28b62b08a2c8f1b 0x1d3267dc10d16fd 0x15745ee474d8ac6) (w 0x2f2e1ee8bca97bb 0x312a18dc55f0635 0x6ac61c4c4b92aa 0xf6627f83d89873)) (q (w 0x2f62481c3971205 0x158c32b4bd9800e 0x1e4e0d387928caf 0x32aa1f6c59707d9) (w 0x16443bc4cab9416 0x2e762c78b9c8ef3 0x2bca52ec1a514b9 0x157c3594af38ac2)))))))) (q (q (q (q (q (q (q (w 0x32b62af8cac8d67 0x2c42616c00b1859 0x158c3cd4b118abe 0xdf6143837c8f37) (w 0xe8c22780870865 0x22244d2455d8aba 0x33f61aa8a16934b 0x58267fc62710f5)) (q (w 0x9144c74d019892 0x34162c185a49a07 0x28760c680051439 0x15fa683c01f03b5) (w 0xe8c2d34d099506 0x343620984009a17 0x343e154800703e1 0x344645b83a311e9))) (q (q (w 0x632689c1531401 0x45c0d74a099412 0x23d42da88fa9a2b 0x346604c80389a2f) (w 0x15e268dc0950315 0xe3c1c9849d08da 0x347e0f389949a3b 0x2d23afc75f0b7d)) (q (w 0x11c2690caad00b2 0x7a40d643a18742 0x11444554471989a 0x1cb45164d238f8e) (w 0x3c394472d8e8e 0x34964768009001a 0x2f02693c11d0571 0x45c0c64bc1822e)))) (q (q (q (w 0x232451688ba9a53 0x34b631388c69a57 0xb8a697c3ef0bb1 0x35419d4d3183c2) (w 0x34d608a82e69a67 0x29fa69bc4770c39 0x189c4774d398a9a 0x189c4c54d3b91da)) (q (w 0x24006800f0e52 0xb6c19c4d3d9a76 0xa843c64d3f84e2 0x350e00781ac9a83) (w 0x199a379c6bd0de5 0x33244354d458b66 0x351e2c18b369993 0x193a6a4c4a90a35))) (q (q (w 0x1a3c5354d4b8b6a 0x283c535468f94c6 0xcf41ae8d409a9b 0xa8419b435d867e) (w 0xf9c5454d4f86b2 0x7946a082e69aa3 0x1d9c387402d805a 0x133c1eb8a729aa7)) (q (w 0xd0419c43d78992 0x3154508863e94e7 0x9c1754a1198d6 0xf743324d558052) (w 0xa843204d5787be 0x353e0ad8d4e8c83 0x35026acc11b05cd 0x356e17382eb03ce))))) (q (q (q (q (w 0x19923d5c7ab1435 0x187a42cc65f10b2 0x1df61a4829b0efa 0x2a1a6aec35b0675) (w 0x16d42ef835504fa 0x1fb43ec85fb0fde 0x15342ff86030fa6 0x1fac5588ad914fe)) (q (w 0x13ec2bf4a878a52 0x358656c83bb1abf 0x15fa6b1c57f0775 0x35841dd87f1150e) (w 0x266427c8992950f 0x1fac56c8a870fe6 0xa1c3ba4a878776 0x2b623bac19506aa))) (q (q (w 0x1b4c484849d1542 0x2ac41dd87eb150e 0x12bc08f89b6950f 0x45c08e87d6936f) (w 0x26a64d483749543 0x1fac006800f0fad 0x1d126b0c7eb0012 0x23a4007800d0012)) (q (w 0x3c00481ae9acb 0x3400488269acf 0x21a26b4c8af001e 0x1e926b5c8b103aa) (w 0x160c4674d6d8b66 0x22ac1f788c89adf 0x219410c88769ae3 0x20cc298882e9ae7)))) (q (q (q (w 0x244194d758e36 0x426bbc00d001e 0x246bcc71b032e 0x1ed26bdc00d001e) (w 0x30ca6bec1970326 0x320c4344945928a 0x340084c8390ee 0x35de46c8d769aff)) (q (w 0x3400780090e21 0x7546194d8191ca 0x9944bf84309b07 0x30c661886c092ff) (w 0x361643c81d511e5 0x99c131804d1851 0x9f449b8cb09853 0x361e13e8378926f))) (q (q (w 0x3046c4c29905b1 0x363614d86fa9b17 0x1992611c4771845 0x363e287866107da) (w 0x1161f080af0089 0x2be2cd85970cb9 0x10c41d183ef11e1 0x256447c4d918866)) (q (w 0xa36103828c9b27 0x22fc401854d08f1 0xbdc5b44d9589fa 0x27c1d9843696d3) (w 0x31140c343b38da6 0x19241208674886f 0x1c2c5ef8377036a 0x272450d853f0ad6)))))) (q (q (q (q (q (w 0x13943608b0d0e02 0x14ec385424189d2 0x189c2b586769b2f 0xd3e1a78b629b33) (w 0x25ba5b1c6271261 0x36765448d9b82aa 0x61a6cfcd9b0311 0x36860ab8c17982e)) (q (w 0x178427284e90e15 0x1a2c507860f1252 0x14fc29d870e9b47 0x2c2e2748b0a9b4b) (w 0x77a6cbc53f1b2d 0x77e1318265002e 0x7726d3c0951809 0xd0c601401b8036))) (q (q (w 0x9f41bc8941068a 0x300e0ab875083bb 0x36a630886470ce9 0x19b6327866d0c21) (w 0x77a6d5c15313b1 0x247a6d6c6910d8a 0x1b1457781df0932 0x1c3c34886d909ca)) (q (w 0x8640ee83450d82 0x250418182ff06f2 0x77e6968c1483bb 0x169260ac0950311) (w 0x341e2da8b371a0e 0x30ca696c7630ba9 0x33ec4b74daf85de 0x36ce0aa8aac9b63)))) (q (q (q (w 0x25ba573cae70fc5 0x143c3304db5813a 0x177c696868a9b6f 0xcbe19786c09b73) (w 0x15fa6ddc52f1171 0x15246544dbd88ce 0x15fc6e0c57b1b7f 0x37165b784791b87)) (q (w 0xcb407a814913c5 0xa6c4d9892b1482 0x372614381329b8f 0x6543f18dab1005) (w 0x2643e1896f0336 0x2b726e5c095013a 0x371c5604dcd8212 0xd241bb86f71242))) (q (q (w 0xc6c45d4dc790d6 0x197c268850f0b66 0x160c3be86250cc2 0x17f445388c30bbe) (w 0x270417a87e30c06 0x22044358dc705de 0x2674514431b9182 0x372c45381890292)) (q (w 0xa6c1a4831b0c06 0x290218dc88110d6 0x62407a814913ca 0xc6e300831a8efb) (w 0x6543f18d9d1005 0x62c0c480d50336 0x72c13849e59b96 0x2b026e3c0811b3b))))) (q (q (q (q (w 0x2b4c5144dcf8c06 0x374e29c88b89ba3 0x3756453899d1ba1 0x33026ebc45f08f1) (w 0x25e430985730bba 0x330637e86ff141e 0x354a6ecc4790af5 0x14c45914ddb88a6)) (q (w 0x377e24986389bbb 0x2302362c6c50d21 0x22026f0c5830c02 0x2f426f1c86b0536) (w 0x4244b84bd18c4a 0x4c4b8c1870312 0xbc411c86910d1a 0x53c1bb832b05e6))) (q (q (w 0x1c0434f814902a2 0x268c36089131452 0x20a445e88951172 0xc6c463886b1102) (w 0x2e141964de59bc6 0x24ac4d98de31482 0x1f8c17a83770dee 0x3796440886b1bca)) (q (w 0x367e6e68a891b3d 0x1f8c17a877d1a35 0x1f0c04a829b1b3e 0x21ac4408de513ca) (w 0x2640a9896e8efb 0x367e5448d9f12e2 0x36d2603cc070af5 0x36d60c3818b02a6)))) (q (q (q (w 0x36d26f2c151163d 0x7dc348868d0092 0x3d407b80fb1866 0x1b045908cc50dca) (w 0x22f444a83bb1176 0x3ee14d82f51052 0x36d40a980cd02f1 0x33604e809912de)) (q (w 0x3d43018ac11641 0xbd414d80cd0316 0xd044358d9f0fc6 0x5fa066c8810efa) (w 0x1174309477d894e 0x15f42838ca89b6b 0x37a645d8de78af6 0x267a6e8c29b1ba1))) (q (q (w 0x52451483bb133a 0x25c645f8a8912e2 0x1f8c56982f512bd 0x231c435829b12e2) (w 0x33440183470636 0x37a43f149719102 0x27940c881990f86 0x33440188bf12e2)) (q (w 0x25c614d8a28819b 0x62406a89631a01 0x22fc4cc8d1b08d6 0x254066831b118e) (w 0x1cee17a873a933b 0x1cec1a1834501f5 0x367c3f188bb0776 0x231c43588810a9e))))))) (q (q (q (q (q (q (w 0x229a066c0cd0636 0x2b0449040fb8c06 0xeec1a38dd08637 0x2204066886b1006) (w 0x2b041438b748e77 0x26743e181950c06 0x220406688030e76 0x1cee2988926819b)) (q (w 0x2e324cecac50c29 0x54c6cd499f84fa 0x1f8c3e1875119f6 0x6640cf81a11006) (w 0x22541208aec958b 0x22ec1a48829117a 0x9061dd88c7170e 0x2b4e46182191b19))) (q (q (w 0x231c5c382770481 0x214c46289c10776 0x28a2120c881019a 0x1a3445c8299029e) (w 0x85c108808b0d22 0x98c13382f305e2 0x20a445e8895170e 0x1b0436c81d50692)) (q (w 0x34041b98d829a03 0x229c4cf86c10dca 0x98a680c8c10bf6 0x230c10c8d8d84fa) (w 0x1b0436c81d51a02 0x1c045ed4d019182 0x362c5144bdb8d82 0xa6636086e50532)))) (q (q (q (w 0x85c108808b1461 0x98c13382f305e2 0xa6436086d9170e 0x231a518c34903aa) (w 0x14bc1fc4d8b933e 0x134438c83cb0ade 0x179433286970ebe 0x185430985b30bce)) (q (w 0xbbc17982f1089a 0x190c41488bd170e 0x250c4bc87230b3a 0x9f42e589210ede) (w 0x34046c58ac5114e 0xb3c13143f9918e 0x1bec36086d9170e 0x231c1fc8ad2958b))) (q (q (w 0x22041dd88bb0482 0x906066885310d6 0x7541a4829b1879 0x1d5410b869487f3) (w 0x72419581d30182 0xa6c6198a4113ce 0x1ea4414889503be 0xfe437b89b31256)) (q (w 0x21ac2e5827d12b2 0x334463834910a6 0x77e4e088c51102 0x256437b892b147d) (w 0x9f4569c2190692 0x21ac4e081df1186 0x220406688c710a6 0x1a4c04287c283bf))))) (q (q (q (q (w 0x229c13381b51b7a 0x28c436c82170422 0x22543608299158a 0x7541a48829117a) (w 0x12a46a28774810b 0x316436987c31006 0x110c28788bf1b7a 0x15fc2bd80851582)) (q (w 0xbc417a87e30a1e 0x231c1fc82ef05e6 0x28fc435408584fa 0x256437b892b0692) (w 0x724317861e87f3 0x1a543498755036a 0x29040e981cd0182 0x8444f3829b1866))) (q (q (w 0x24ac3d483f9042e 0x22544ac86f71366 0xd244358829117a 0x363c3f143f98b96) (w 0xfe4317c2ef05ea 0x231c435827d010a 0x9f43178ad2810b 0x9040ef80851186)) (q (w 0x231c066885310d6 0x73416940859102 0x36ec3d541df85f2 0xbe610c86ee8483) (w 0x34221fcc08104cd 0x18be2a4854d0da6 0x153454146ef8f66 0x22e23bac57d0afe)))) (q (q (q (w 0x1b946c147b3829e 0x9f41334a318d82 0x6d43498015147f 0xcac16c82170422) (w 0x360c17982f10536 0xa6437686d90dca 0x22f444a8b0d0d82 0x21ac0ea83bb1052)) (q (w 0xa6606688531102 0xeec43589451101 0x2b161308374928b 0x1b0437687010656) (w 0x22044a2829b161a 0xeec066885310d6 0x1bdc1ba49459382 0x187c6ef862295a7))) (q (q (w 0x1b6c3c581c9170f 0xbc462cc6910d2e 0x2b141694d0185e6 0x1b9419582111a02) (w 0x1b04376877f0e02 0x22f414d82f9161a 0x214c43588811052 0xeec0428669019a)) (q (w 0xa6614c89450c86 0x11fc34982171bc9 0x187c3118629018a 0x1c263848b0d0efe) (w 0x304083819f16b1 0x1c240e48219163e 0x6d434886b10db6 0x1b9461981df03a6)))))) (q (q (q (q (q (w 0xa6c3608b210e02 0x20a445e88951462 0xeec066885310d6 0xa641a183451176) (w 0x1c264e088c51102 0x7546588a9712ad 0x24364868956928b 0x22e424b84991309)) (q (w 0x1a4c06286210c72 0x1e2c10b8327002a 0x6d434b826304ce 0xb64179836f06da) (w 0x1b64372829b1866 0x75458686c10efe 0x19a441488bd112a 0xd0c1a288bb0776))) (q (q (w 0x2a7468046398c86 0xa6c1a282d306da 0x28c60a888b8930b 0x2c7c51887b30d25) (w 0x1e2c5c381c90432 0x6d434886970db6 0x1b944c281d3039a 0x2c34360877f0db2)) (q (w 0x22f444a86390536 0xd141dd86691052 0xa6438486430686 0x334429886b1102) (w 0x18ac30f4299810a 0x18e63a981b50392 0x30f2384c21104c5 0x75414d87b384fa)))) (q (q (q (w 0x1a142ee8944930b 0xd1c401854f0536 0x18e24a2c9850682 0x30410b82110d26) (w 0x1ea416a832d0656 0xdd437b89b31256 0x20a445e889504fa 0x1ecc0e681d3128a)) (q (w 0x261613e83748f67 0x864195892b0dee 0x23144e08de30f66 0x33442980850532) (w 0x41a3d9c88110d6 0xcc4328812b0182 0x1a7c3c78a2106f6 0x187c3c287a90e02))) (q (q (w 0x1a4435886db0392 0x24340e981cd036a 0x41e3128829117a 0x1b8c5078b290c25) (w 0x3dc6ec87e28d63 0xb540e981b50d26 0x85c358895703be 0x1a0c2ee85ed020e)) (q (w 0x2254461827d0d0a 0x251441488bf117a 0x29542bd40f78a9e 0x1ac62a78684820f) (w 0x14542538b190be9 0x2b242bd841b08f2 0x172c45f86b10afa 0x200c6f180f70a9e))))) (q (q (q (q (w 0xd041a283470686 0x21ac44089c10f66 0xa6404280cd10a6 0x147423f40f7918a) (w 0x72430f86230c62 0x1a5462c87530e56 0x86410b82110d26 0x29044f3832b0182)) (q (w 0x26cc49587a91242 0x1bdc0ea81d3039a 0x30614d8375187a 0x303c344863d01e1) (w 0x1414642841d0836 0x1dd42bd8a830a1e 0xd041a388030a9e 0x2254060451d917e))) (q (q (w 0x190c3348829117a 0x1474435885304fa 0x15ec2a78dd48183 0xbd43f1850f132e) (w 0x22fc14d851d0182 0x214066886b1102 0x15ea042c0f70532 0xeec12040c18cb2)) (q (w 0x220446388bb0692 0x1ce427740cd918a 0x86419540f78d7e 0x36ec5a08bda8483) (w 0x22ec1dd89210f3a 0x33444088c70692 0x32ac15f8b3e8533 0x2d545488db089df)))) (q (q (q (w 0x1f8c3e18311021e 0x33414c819f0342 0x188a066c8bb010a 0x14c445c42998b06) (w 0x1a5649089528c63 0x341a36dc10b12dd 0xa1414083430d8a 0x1d641bd83770b06)) (q (w 0x230449087ad0dee 0x2141668829117a 0x1982371c881118a 0xb7c31e85c707c6) (w 0x2bbc2298be28e73 0xa5c26886971252 0x8dc30f8bed0cca 0x18942d985b70b72))) (q (w 0x78465585a513a6 0x22f444a89950396 0x2c343bf80851052 0x220446087ad0eb2) (w 0xf0b 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,10847144907794660253719),(22,68915671629080378624761991),(26,778327),(27,1035947225669755014),(28,10537255051),(34,941344690694856838),(52,16616688715103144019930474951534026758),(65,11677712430),(66,117660227911766),(87,16711983320),(96,1121531012490952889),(102,1135030265762496598),(112,1666395640982986802),(114,13893197963),(115,136353267253343),(123,2434136767347830231678982132613144),(125,117659488927822),(126,1139544862049927341),(131,1117027412863582388),(152,100949106390486919353589774),(153,1657381842778980369),(165,65289816507438526236926088),(209,80273610948643),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(228,194620672491619),(237,10846928735012546469894),(238,18883483704888168418649806375890655960712719568919479428857888),(239,11437526291494759424041),(247,247615513981987629636415406086),(248,1035923583082487942),(249,55919534564749182701256838),(254,1139547609419415733),(257,14429937811),(262,15638143161),(266,145657470096019569166547312004427082432546),(271,10994520702001000833034),(272,1228827),(273,10994736881380184383498),(279,1058449279075868826),(281,1053944579064430763),(282,1053937981860438154),(288,11585037196439035723823),(293,13577366647034503503951),(316,1657391190573965353),(326,101716705263788),(332,1666390692912054322),(339,100067639189650),(340,102266662445202),(347,126034796609696959604080660),(348,837770147146154130),(349,1139544860908757171),(350,116560246309013),(356,76473708734157127096631496),(367,1139547610493149365),(372,1139536065151566024),(380,3948026603128125538351),(397,27717714126),(398,1441182670238515217),(402,13761721467540317995042),(404,916185040805901156987932467227),(407,423371354281426970),(423,15089999657227509891106),(430,68915671624569631903293594),(446,4612167953619053944849),(453,14794739153262386675778),(464,17115838912022541379696567684838801414),(469,12027664488512367419398),(470,6937391252185562137352696987500616),(471,61479310120979048118855463603131711554),(472,123617129618052972596756514),(473,68917073707743966202511495),(474,616564265785070719723181252782),(477,1835103),(479,977398780709625990),(491,8412710711340798935190),(492,1121514518809747640),(493,7674741834561635860620),(502,134705812611288),(507,12175256455500821782538),(508,1360165705768886310),(510,8486511180284925698087),(520,1032474637155697984122497769489),(532,1139547610225058000),(539,100615649837142),(541,114912858267798),(554,1008892086827352125),(560,1026937277300465809),(562,76473745623141674552754376),(568,828762948495360138),(572,1026944424662892697),(575,12470404365078758055954),(598,2150183021712667094620374800023562),(610,103371643502711450154688534),(631,76171514150223616333471911),(634,1121521666105204940),(644,1121521666105114777),(648,9298280537015480721624),(653,76171514150223618481225928),(654,76473745582601572331266107),(674,2515266406971510306941989988876316),(680,1139536064882999453),(686,100949106403997718168330257),(706,1917155),(707,1884387),(708,122408203798455938494070850),(714,111229477380744087111409767),(719,15101263965),(725,37783211930970660580843549),(735,13282196222757367775272),(738,1062978719843696715),(739,128108541313192),(740,136355079921832),(742,299613832073013721411117850646),(756,12550643862),(757,3514641),(760,1139531665762648237),(761,138554371817676),(762,130307833036972),(763,138554371571884),(779,977398780709626007),(791,9187505493132288057501),(792,963823652813062173),(796,67133518578305132504567109716080394274),(799,136355885252788),(800,9298262511619103187123),(811,463920795304517711),(813,1508732266602610702),(822,931042135330241523769212862512),(837,3473502),(838,14351864145614343323654),(839,4612167954170420625456),(840,14315123789751604543522),(841,14942159955973048975366),(842,4464548966683982037024),(843,15089887040847405711394),(844,229255959691314),(845,14832787602),(846,9187577553475574890696),(847,3547451),(848,1914089222441615402),(849,3318029),(851,3318031),(853,11142297321521979711530),(854,3547409),(856,1139540463197847709),(857,1504255607157899278),(858,202317388120111),(860,14499591230488700059682),(861,14647165183078376472610),(862,14794739135668052885538),(863,14499591248083033849922),(864,3539038),(865,11745312907),(866,10884029392041627942946),(868,940939013525403954273120116765),(869,3186987),(872,2213825487468602064910),(873,1026944424327389391),(874,2482270),(876,3547439),(877,64684283546847403920375894),(878,1013423729169449105),(880,963850593868234847),(881,41210733353435787756996982071510810656),(882,3547447),(883,614054529363309102598229131288),(884,3350841),(885,1860019635412615194),(886,3416379),(887,9187505493131348123743),(888,14429569159),(889,11695686131284848214050),(890,80273610948675),(892,3121473),(893,563001634427650090),(896,3547457),(897,3187015),(898,2028448957264014187361744988487686),(899,14647165200672710262850),(900,11142099159290017587238),(901,14942313105852063088706),(902,80273610948709),(903,15052993570294320398402),(904,1035908187906162790),(905,247614002861602096447494873094),(906,118761685926041),(907,3724368744495445259213762556098501381221564482),(909,702641815480746012),(910,3023183),(912,3481935),(913,3514703),(915,3187027),(916,1116972981198831736),(918,1589820702147141654),(920,3449175),(922,3514711),(924,76473745605103084304244904),(925,3579091738697773875229),(926,3416411),(927,3039579),(928,3514715),(929,111838108835818465202454612),(930,1053922586415644778),(933,13614134027244456771616),(934,100949254004974105169363023),(936,13892796561),(939,1697914241036337190),(940,3449191),(941,1855549574715605080),(943,2434149150677748454006948261855266),(944,3416427),(945,3481963),(947,1842027226665984034),(950,4612231017761222754398),(952,1666400589724663858),(953,37783396456964790304571440),(954,1121521666642018461),(955,9335169523762295701716),(956,309517956149306867213540851746),(958,8117544790661948219532),(959,3416435),(960,3449203),(961,29622150978320222617223190),(962,2776755872555251715556704616163682655675269152),(966,1026919683100868776),(968,3121529),(969,163425616307353245215308726278),(970,1441184320109936669),(972,4237642504136466479389822913818292476390613026),(973,481935743771099215),(975,1139536065151500488),(976,7896026202252887867535),(977,846779546498138282),(978,136904768422005),(979,76473745636648624875774153),(981,563016480183779388),(982,3440734),(983,1053937981860438171),(984,14429692051),(988,1035943925054292115),(1003,684627416971264024),(1019,8633918497494601515146),(1034,1139547610225057999),(1035,112443752373287389384835154),(1037,6899902018972895789110),(1039,837749804301860922),(1041,1053958323832209555),(1043,927821796849270862),(1045,7896048721899956518998),(1047,80273610948698),(1049,1008886590141939808),(1051,2629726),(1052,7822338331537795268742),(1054,14905419600110645739554),(1056,9187505493132019638479),(1058,563008783602286640),(1060,1135006073687965820),(1062,1139544861915447469),(1068,1135044010865787060),(1150,1008901983707070513),(1151,13429788191944845393964),(1152,11678122033),(1153,1139547610359202005),(1154,196819561537603),(1155,196819561537571),(1156,125359158403281),(1157,1163291),(1159,1117019166458323040),(1160,9150621011629736509529),(1161,51681073430560),(1162,14020088496555785945139),(1163,3449209),(1164,4464575984981600755744),(1165,1026940026482163865),(1166,3383599),(1167,1693419988130259032),(1168,3383390),(1169,1121523315305160857),(1170,544999332895195192),(1171,436900847076114464),(1172,436900846807679008),(1174,3481959),(1175,481941791286280230),(1176,544999333499224152),(1177,100615380738099),(1178,1026940026280878283),(1179,4464598511226074816544),(1180,3022942),(1181,57180913532976),(1182,2515288693821595256373964144181282),(1183,37782879826509344557883406),(1184,175925618925600),(1185,3506270),(1187,100617260548135),(1188,4612231002364838346784),(1189,12986944728738331566097),(1190,6641602578040591900730),(1191,11142315338119512449038),(1192,13577348622738778431536),(1193,124523823969273488976773152),(1194,118209782169742),(1195,1396182408629731366),(1196,1441220604195176496),(1197,118211527385238),(1198,139104596893867),(1199,2176968032515577323546),(1200,1121523864993988761),(1201,123709018415257),(1202,14429667481),(1203,14429659278),(1204,4464548966684518973472),(1205,84672663699510),(1206,13892968602),(1207,963850593868234838),(1208,423371354281533466),(1209,6715258910908740976686),(1210,8265118744350733107257),(1211,968384431072116872),(1212,3514721),(1213,2892097),(1214,9187577554574884929689),(1215,232756908816962640674497576974),(1216,3449143),(1217,4612167953618517098525),(1218,175925887434799),(1219,175925618745361),(1220,138552827412575),(1221,1134987379708313724),(1222,837755852756664378),(1223,2028448957264014187371642338213922),(1224,9335079445721964544207),(1225,1139536065151566031),(1226,837770698043064486),(1227,1139536065151492249),(1228,1139536065151606984),(1229,100615380688935),(1230,13577925168710212517936),(1231,563001634427625504),(1232,9335065928871204012110),(1233,1139528363737342043),(1234,837768498281513018),(1235,3481903),(1236,2213861516815712436238),(1237,138554371711148),(1238,1035929630799093894),(1239,117659958763574),(1240,15369683039),(1242,4464634531777025081376),(1243,968357492902936600),(1244,16980418780),(1245,819735405792378934),(1246,6936754980772325261457),(1247,423364756406321166),(1248,1117010367546572857),(1249,1040432131183337622),(1250,1396148323769171990),(1251,9150593984536427307062),(1252,3416445),(1253,1117015865104793657),(1254,13892796555),(1255,13893066891),(1256,29319919527920163138961440),(1257,963869287847886934),(1258,14315123807345938333762),(1259,16980418748),(1260,10336018579),(1261,12550611091),(1262,824241204979908742),(1263,102814740168794),(1264,96217603424395),(1265,113811198787734),(1266,963866533296349201),(1267,1414163272303042586),(1268,563013731404709948),(1269,3383631),(1270,2892111),(1271,136905573990457),(1272,100617260679225),(1273,126450683011155),(1274,138548934582331),(1275,563001633689305117),(1276,1035930179346415677),(1277,1121523865060548665),(1278,1135035759427665981),(1279,1612355193964904486),(1280,12282183827),(1281,121508115734677),(1282,1053965465020031072),(1283,972895731307430035),(1284,9039742366815723110542),(1285,16711983288),(1286,842274297670213779),(1287,3481969),(1288,9335169522660099391660),(1289,138553498763357),(1290,138554371612844),(1291,4612208486565724749856),(1292,136351858475181),(1293,1711436585998450748),(1294,837755302665371783),(1295,1035927975893524519),(1297,1121523865061097589),(1298,1855549573910167608),(1299,69520097640890996886749318),(1300,423371354281492506),(1301,37783396497499936804012088),(1302,1540281106246066198),(1303,1013428677844312214),(1305,2170465435547780508135207559380998),(1306,837748151007264784),(1307,1135020363916157006),(1308,977373487780929670),(1309,1117021357562339383),(1310,828762946816860199),(1311,166029410222094),(1312,1396148323836420118),(1313,136349642858551),(1314,9150422825756194070571),(1315,1139547061006074073),(1316,13208332681418425950255),(1317,13892763783),(1318,1441218404903419936),(1319,139102985822269),(1320,1666385743700254775),(1321,11476877451),(1322,136355885293748),(1323,13355929156954310008879),(1324,13577943169914850902064),(1325,11745280135),(1326,2089335797133173826439968242941962),(1327,96217066496016),(1328,8006823787225169404044),(1329,1711436585058926652),(1330,3023191),(1331,8486470663288824971407),(1332,8486470663288824971398),(1333,1657393389530382384),(1334,14429905050),(1335,8486326530506415587462),(1336,968365739173101703),(1337,102816283967549),(1338,8412710711340798976150),(1339,123709555384531),(1340,1103507267595632840),(1341,134705275699413),(1342,128656552321179),(1343,1026944424662982860),(1344,10067550355),(1345,1121521666642092236),(1346,1026944424528707788),(1347,121506236194840),(1348,11745304711),(1349,129758144315562),(1350,8412728725738905714838),(1351,134702389682322),(1352,12349530259),(1353,100616455241875),(1354,13872514559909296537625),(1356,136903694680169),(1357,136903694032953),(1359,1035928531287302278),(1360,824242304827080728),(1361,15369617503),(1362,515043508832489561450664263814),(1363,14228807835),(1364,927821796849270879),(1365,1135044010866049236),(1366,10335953035),(1367,113261912252470),(1368,113259898986520),(1369,14564352146),(1370,96217603424391),(1371,118210788769938),(1372,968356393055805575),(1373,1761415),(1374,15101264077),(1375,1117016417008984216),(1376,14362984543),(1377,819708464736944157),(1379,125908444364895),(1380,15101296841),(1381,12282175630),(1382,119311374639250),(1383,1139544860908806301),(1384,56826413423925238221193362),(1385,226503422312496),(1386,126458199326815),(1387,117659421892654),(1388,117657945497624),(1389,1026942225639629000),(1390,86321730314382),(1391,12986944728738331623441),(1392,1657384043413250121),(1393,13624262795),(1394,118211594494102),(1395,7896035226496384286744),(1396,828762948898046099),(1397,123709823754385),(1398,563016480183746616),(1399,436900847076180000),(1400,423388948615282714),(1401,1540281106246066246),(1402,2028466290842674116885172300431366),(1403,1121520016703504534),(1404,1441220603993653277),(1405,1630371791766306890),(1406,62871522110316104501043340),(1407,1040449725315375251),(1408,13892763793),(1409,84672462856331),(1410,842269349062525062),(1411,1657384043480358991),(1412,13208332681419164295238),(1413,106389936675054051289276448),(1414,3407966),(1415,4612122919274195189789),(1416,53332488683599),(1417,563003285842886688),(1418,563013732344250460),(1419,1139544861848600780),(1421,1855551773738893372),(1422,13355924648406880313355),(1423,423370803921633306),(1424,423369154989801494),(1425,104575551798932480008347677),(1426,436900847076179993),(1427,931005871208383140415272714336),(1428,15101296721),(1429,8486475169637500305608),(1430,972895730904776839),(1431,1657384043010449456),(1432,75264635318071910108684488),(1433,1121520017039089872),(1434,8486331036855090659496),(1435,1612355193965133894),(1436,950360688727310483),(1437,4612208495364770857040),(1438,2150183023526277184971203076702218),(1439,76171514150223616333480103),(1441,57128644878783260614418486),(1442,614085967264501865862003212471),(1443,75264118786712700272099528),(1444,846779546028163211),(1445,819741454247182390),(1446,15101239504),(1447,1013428126947156118),(1448,12322888965331752706122),(1449,1040450275608510671),(1450,1228939),(1451,827009236169686802115452338255),(1452,1441182120482701337),(1453,1116992766971658265),(1454,123709555384477),(1455,103366643826845),(1456,1163287),(1457,563016480787775576),(1458,37782916783065480691146781),(1459,120956816359563),(1460,544987235649716256),(1461,8117522241875204046988),(1462,262474119589653374185372729350),(1463,123708816728209),(1464,1053937981860438159),(1465,123616539322239865447612450),(1466,423370803787333661),(1467,118761684885575),(1468,16617195862012337906097615151594356742),(1469,203426093613138),(1470,1441220604195110944),(1471,10067517575),(1472,12282085511),(1473,1261591),(1474,221207),(1475,112443752373287389384572978),(1476,563008784273490000),(1477,8302030241399103266870),(1478,563001634427633696),(1479,468418345470132256),(1480,113261375381550),(1481,103366642786331),(1482,8117544776366216650892),(1483,66498742345067553988214924),(1484,14228807831),(1485,118761685942470),(1486,309521583849251543470790049826),(1487,972895730301067417),(1488,12322848430735546228806),(1489,67963555842068352477073370509482319890),(1490,122105972343534686665277474),(1491,1058448728715903115),(1492,222108463186019),(1493,500916249595990120877827675837286534676546),(1494,118207567044679),(1495,1630361895557636173),(1496,1711436585998573660),(1497,76473192009122789901680778),(1498,1040450275608289415),(1499,103916064104594),(1500,6899902037117254189202),(1501,842273197286178962),(1502,226503153811488),(1503,1058449279075721355),(1504,101167351947411),(1505,16617195862012337906097615703833329682),(1506,1441220608355950633),(1507,1116992771535577142),(1508,1657393389329047629),(1509,14430118089),(1510,127008090284233),(1511,123709555400905),(1512,203426094538802),(1513,127008090284167),(1514,842273746773524627),(1515,1261583),(1516,127006076756103),(1518,12987070831177098764368),(1519,1441220608355901472),(1520,1441220604195176480),(1522,1139539913106481325),(1523,1139547609687875765),(1524,9298280534815652061385),(1525,2028384577127457100133599765872650),(1526,63778251849810),(1527,968376736504135827),(1528,14315123789751940145186),(1529,1026944424931295389),(1530,1121523865061089449),(1531,1121523315305275561),(1532,1441184319908610073),(1533,102816485294234),(1534,819754099772031030),(1535,1666400589724794962),(1536,66498447057536491931697290),(1537,113812004118673),(1538,12550643854),(1539,9150598491436738052248),(1540,842273196279382070),(1541,123709823770769),(1542,990894734506696851),(1544,103366643761299),(1545,837748699420827695),(1546,11745312913),(1547,12617998490),(1548,1950085030084952078),(1549,109417084843002236905455690),(1550,6899906535768877908119),(1551,2029358041783033077782),(1552,8265109701964690702432),(1553,13651113082135461191735),(1554,98416425255046),(1555,788223404419432497),(1556,3367548648892260790728930442054176270729756678),(1557,15369437304),(1558,842273197621723275),(1559,118207634554970),(1560,423364756406353958),(1561,1396148323836420134),(1562,83569394008097),(1563,15369625702),(1564,29922832695026112912244742),(1565,128107534688406),(1567,11142189231282564939793),(1568,69520097640890996886749327),(1569,1693422187489067064),(1570,100615448510550),(1571,7453178238195995861035),(1572,963870386017198219),(1573,824243403734728790),(1574,101167352037514),(1575,103366643761291),(1576,1360178899908419626),(1577,8412728726838685819080),(1578,1139547061005811892),(1579,1026944424595808413),(1580,503638508511075218679651362702857299361826),(1581,102814606057614),(1582,12282183833),(1583,1228815),(1584,12282388627),(1585,1139547610224910431),(1586,963870935705796703),(1587,138546586230874),(1588,9334894774494990540970),(1589,1139544861848338604),(1590,1139539362880913579),(1591,130307833036971),(1592,127558852591782),(1593,127006881923177),(1594,69521167678165653793161350),(1595,1134992874514653275),(1596,1008891537675518010),(1597,6863013050369096958087),(1598,14429905038),(1599,1116976276981891161),(1600,100949253964441708053258310),(1601,6774904225824438227951665614864398),(1602,1013422628717961364),(1603,968374534997622918),(1604,12550586507),(1605,968374534997680271),(1606,138548934877277),(1607,1134986279055695888),(1608,12617998475),(1609,1135030815652741276),(1610,56826413423925238221193367),(1611,1035927977034801206),(1612,2028466291749516073564784185065478),(1613,1139513522210095274),(1614,12550520971),(1615,995390085313699978),(1616,7896026203352466604166),(1617,138553297805468),(1618,138553566240924),(1619,15100256345),(1620,1026944424327389329),(1621,1121530463070388391),(1622,1585320401323024416),(1623,1657391190574424112),(1624,1657391190574424111),(1625,7969898747490334834833),(1626,481935193277063182),(1627,1139547610761617589),(1628,231453774987314),(1629,104576031423286146071388186),(1630,69521204589671502350762184),(1631,136355079987368),(1632,794833976715717434341599871008),(1633,9187528014429429596364),(1634,436900844592824345),(1635,9150422813659485626426),(1636,9150548930945954291766),(1637,74959009283906837427200087),(1638,828762946549137542),(1639,1117015863091470423),(1640,1117015867252736089),(1641,12282282131),(1642,837770698043023529),(1643,117112015798416),(1644,9298212923638247186507),(1645,7896134288640320413774),(1646,8597218685024632193230),(1647,8634085116382599127127),(1648,16443400338),(1649,76473561155699287719903404),(1650,941344690761965702),(1651,6899906527521399718022),(1652,968376736503939206),(1653,8560298174177856389209),(1654,6936818041062713122950),(1655,13577943152316289515568),(1656,15201256630802730057776),(1657,927841585306673206),(1658,7969822201690302128264),(1659,84122774093878),(1660,14832787611),(1661,10268844167),(1662,4612208486565456117789),(1663,1135007169776623670),(1665,18112759891526742782501747786997104674),(1666,1612347497450889254),(1668,1121521666642018508),(1669,13208337187767973437478),(1670,114912791191690),(1671,69520097627382948394500263),(1672,9298194954321929101383),(1673,12282208403),(1674,824252750187544710),(1675,1135043460975263849),(1676,11745337483),(1677,11745280145),(1678,8302007727800960270480),(1679,8523233532751855911081),(1680,936828446616674440),(1681,1008919575893114961),(1682,1116991675178483832),(1683,837770147146121351),(1684,100615649910926),(1685,12618581870388051640342),(1686,1914089222441812010),(1687,13355924648408021327914),(1688,6789226075725204103318),(1689,846779546229465235),(1690,968375087236792473),(1691,1666395640378908759),(1692,8412728729038313152669),(1693,138555109974133),(1694,9298276004824792498293),(1695,465521978879489530049099808910),(1696,8412557571359201657000),(1697,68915413320611904489603206),(1698,1121530462130864233),(1699,1612355194233610310),(1700,623997044472043218606417969352),(1701,1693419988130259000),(1702,1914098568290500656),(1703,6899906541816393212043),(1704,129758144053323),(1705,247613398103517356856889974818),(1706,101167351849095),(1707,136903225057464),(1708,968375087236792467),(1709,69823878640316744065187990),(1710,1139513522210095258),(1711,136904298914000),(1712,810742502202212376),(1713,14497218655),(1714,1053941280395296874),(1715,8412526040113959207050),(1716,927840490828922958),(1717,8486430115490425069607),(1718,136901546647657),(1719,126451018653786),(1720,1008919573410086987),(1721,8633913996085943459883),(1722,8264843986837359870045),(1723,1008905284121591904),(1724,47153494062834282639663137),(1725,564555065922452715531917860897),(1726,684626314707345437),(1727,564555065922452710034360025104),(1728,1035926881885814886),(1730,9150620988537844391975),(1731,175925887361056),(1732,11437247068317056942099),(1734,166029410254886),(1735,136904298659993),(1736,6774904233074746505169469876854798),(1737,96723363782084074471358512),(1738,8302030247994227081244),(1739,122408351372412926619615298),(1740,114852565094397086183948321),(1742,792729753094307879),(1743,963866538062061654),(1744,12617998493),(1745,67294621723124012086043604819234013216),(1746,123315045737123898500644930),(1747,102816082534545),(1748,940945655644524568167362011184),(1749,10537345171),(1750,411078048925814595148352666896638757109794),(1751,1396217593270296614),(1753,10537279627),(1754,1657384043010195473),(1755,1121530462734844057),(1756,563008783870836778),(1758,123709555335313),(1759,8412728729037775806609),(1760,8412728726288996737169),(1761,1026944424595398801),(1762,1026944420635943057),(1763,792729753093464079),(1764,202317119479825),(1765,963866537121988641),(1766,86321931640974),(1767,14362730591),(1769,963839045975851037),(1771,8412728726838752960665),(1773,2028481146123219314910669719347234),(1774,104575662488404121520398365),(1776,963866534706176086),(1779,1026944424863801489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521636,get4 s2521636 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521636 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7723d4c8371281 0x7764a9845308ae 0x7723d9c27d1225 0x9f449086f70f1e) (w 0x20de1f3844083bb 0x2e1a486c3411225 0x297434b829f0f16 0x253c13181f9009e)) (q (w 0x1dfc4d3837b0bb2 0x2c3434586f70ec2 0x22f444a85831242 0xd141a182191052) (w 0x190c33488c11226 0x24ea495c8c304fa 0x317c4a7493b8b6a 0x33ec02d896e928b))) (q (q (w 0xb34689896b0316 0x1b644a249b3821e 0x2c343b085d8928b 0x33c44934a218b06) (w 0x113448983411242 0x17ec42988a704fa 0x368c41e4a318bfa 0x16d4489830305fe)) (q (w 0x230445386e3089a 0x225442986010c06 0x20f64628829117a 0x20a445e889503b9) (w 0x23140eec085059a 0x254a41ec83d1102 0x1b8c226892106da 0x214c3008603114e)))) (q (q (q (w 0x1f0a371c83d118a 0x21c41ec7e31366 0x22041bd894f060a 0xeec0ee49b3810a) (w 0x1b8c44088c51176 0xeec45d8a311186 0x1e1431e899c83bb 0xbbc4908de10ede)) (q (w 0x11344868cc106f6 0x378431e87848dc7 0xddc17786610f0b 0x248449486f709a2) (w 0xd0422686011186 0x28c40ee8603114e 0x243645d80cd0776 0xddc34182ef0f09))) (q (q (w 0x248449386f70a52 0x1774570870e8f0b 0xd0c5d786850ece 0x1dbc3b08529092a) (w 0x2c3449389290f0a 0x22f444a89211bc2 0x243446088811052 0x180c453844d0dc6)) (q (w 0x22ec51888c30c02 0x1b8e06681dd0776 0xeec37187b310a5 0x24ac44047858682) (w 0x24ae6288994921b 0x9f4341863d0daa 0xb7c36c892a8dab 0x154465685c10e9e))))) (q (q (q (q (w 0xbbc40186d50a52 0x33041bc8941068e 0x17fc453827d089a 0x214c10c8785121a) (w 0x28c446181dd0dc6 0xeec0428881117e 0x200a066c0cd1176 0x6640cf81a1107a)) (q (w 0x33604288bb019a 0x5244858099086d 0x17b423641dd810a 0x265c2be8ac91b8a) (w 0x200c3f1854f0d0a 0xdec1a08347060a 0x2b9a16fc8bf06f2 0xcb41778305051e))) (q (q (w 0x10de042888106ee 0x295a16fc27d05bd 0x29ec34446d587de 0xd1c401854f180e) (w 0x242c37546e38682 0x1b441bc80810dee 0x265c3f146d18432 0x1bae45f8937060a)) (q (w 0x180c3c2c99f10a5 0x1a7c0ee8436907b 0x267c36086f710a6 0x22041a4883d0636) (w 0x9f436841dd918a 0x180c2fd88531186 0xd240ee84379582 0x37020eec8c71102)))) (q (q (q (w 0x20f65b787751506 0x200c5c682870f86 0x230c1f785df16ca 0x22fc30185fd114e) (w 0x2436541857a9217 0x242c3c2492b88d2 0x220446380cd1172 0x24ac2be41dd83ba)) (q (w 0x7741a484368f0b 0x1ac20eec881118e 0x10de1a088030bba 0x244c3b78b750c22) (w 0x180c460831b0b6a 0x1bda358c8c50c02 0x23142fd82df0636 0x244c5ba843685bf))) (q (q (w 0x23142ff88c10dd6 0x1c0436c89b28637 0x1a142ee86d50eca 0xd041a388030a9e) (w 0x230c18d88a70f66 0x2314358885305be 0x220445c81dd019a 0xc6e235899885bf)) (q (w 0x220416f851d1225 0x214a16fc1dd019a 0x371c2d2443784fa 0x174c30586090862) (w 0x1c8c3b08759041e 0x250c58687ad1442 0x229c46183ef1bc2 0x180430185fd1182)))))) (q (q (q (q (q (w 0xb7c21b82731172 0x23142ee86ea85bf 0x230c368851d0dc6 0x17fc2fd88531182) (w 0x22e456089a30c06 0xb7c0ee80cd1102 0x9f46e7885283bb 0x23120eec2df03ba)) (q (w 0x66c3f142df8f56 0x5540c88802886f 0x6246f38c450fc6 0x27946e587c30316) (w 0x10dc3e1451d917e 0x15ec45f87850a1e 0x1b466a686fc8d63 0x200a36ac46b12c5))) (q (q (w 0x1f0c68986e3832a 0x292c02d809712de 0xb34087896b0316 0xd0451446eb9582) (w 0xbb409d828f190a 0x28c40180291aaa 0x62c0a4845f032a 0x25ac23c87c316aa)) (q (w 0x220445f8de7021e 0x14742bd857d059a 0x147604280cd03ba 0x344c6228b7f12dd) (w 0x129c3e1880316ce 0x1f8c28a819b0322 0x2b242bd86b10a3a 0x14760ee80cd010a)))) (q (q (q (w 0x15fc1cc83e10281 0x36542a4854d02de 0x26a2358c8bf1006 0x334c17781cb04fa) (w 0x58c1a381611782 0x2046e588530d62 0x43c4b58b550316 0x77404282cd1102)) (q (w 0x1dd416f46b1819a 0x15244638ca90692 0x6443e188030a9e 0x14a435887e30336) (w 0x33444088bf0a3a 0x55463240cd83ba 0x1f0c4018b010ea2 0x1f8c560819b0322))) (q (q (w 0x2140ee80cd0dd6 0x7763138812819b 0x1fea16fc08704c9 0x2c4c436451d85ee) (w 0x56e0ad835c8d63 0x1bae1bf83830979 0xd5a141c28306f5 0xd5440043578de6)) (q (w 0x117422687c08de7 0x1d9626d88d28dfb 0xc72485c2731225 0x144a495c9210dee) (w 0x198432f84a307c6 0x267629789e8926f 0x268e5218b5b0fb5 0x19824d4c00d1acd))))) (q (q (q (q (w 0x26fa4d9c63d0626 0x113449449bf83aa 0x1f3c17b87bc93d3 0xde41bb827b1463) (w 0x295e13e8b2e9487 0x1f1253dc1c3054d 0x250254bc7d10a5e 0x1a3a4bdccad12f6)) (q (w 0x14f43874a9d84fa 0x196c098453d8a82 0x163c326454183aa 0xec41bb465b8b26) (w 0xbbc17543b18a7a 0x2b16133837b0396 0x2b86177828f1a69 0x1492573c0f30285))) (q (q (w 0x2c34493873d080e 0x1d40bd4b198a5a 0x346a08d5c965f 0x2d6e1a78da49683) (w 0x2f6e004800f1afd 0x2cba5f1c63b0cc1 0xd8c0bc4b2f86ca 0x14b44c740ed81da)) (q (w 0x291652288f6980f 0x19d2607c27d16d1 0x19043304c3d8566 0x314622688448c83) (w 0x1eda660c19913ed 0x342a678c1990342 0x136c3294d0183aa 0x12ac0a04d0785ee)))) (q (q (q (w 0xe8c2d44d0b8946 0x359e04981829a9b 0x177c4594d7f821a 0x362e48481769b07) (w 0x22d228ec51d1021 0x34926cdc86905ee 0x1c6a6d1cbfd05ee 0x36c60068009001e)) (q (w 0xd8e1b283631349 0x2dd21b2c1551605 0x11244944b758332 0x6644004dbb89b2) (w 0xa6c23b86229b8f 0x20b444b898e9b97 0x54434948979196 0x11cc3824dcf829e))) (q (q (w 0x12e41d084ba9ba3 0x2cee2ef8b3a8743 0x23da6eac1d51a09 0x223a6ecc8f11a96) (w 0x23da6efc88b1a96 0x1a0a6f1c88f0432 0x379631e8937926e 0x37a63f084ed1169)) (q (w 0x7f26f5c4ed111d 0x1f245ed41fd8616 0x1f4c0ce87b697b7 0x1cd45164d7d9afa) (w 0x1fcc27688fa9bdb 0x37ae6f587dc9bdf 0x37c63f984dd118d 0x15c42b9844d1bd1))))))) (q (q (q (q (q (q (w 0x37d626e87ec9be7 0x37de45480870f89 0xcf26fccd83116d 0x360c33c4dfb82ae) (w 0x12ac0784d83916e 0x19326fec17502f6 0x1eb448b8b150c0e 0x133c0188a689bff)) (q (w 0xe4c28b4e0185d6 0x77448f880c8a2f 0x115c273870e83bb 0xc45134e0388a6) (w 0x132426687b90572 0x347e0df8d1e9c0b 0x350a703c3b90999 0x28926a1c00d0012))) (q (q (w 0x14c44004a259242 0x16d45124e099152 0x25e46ff856e9c17 0x1f94313852f1286) (w 0x2ba26ffc7f30fe2 0x24e40994ae98216 0xc40f8493984fe 0x2cd468789949c1b)) (q (w 0x343e22e8a6a966b 0x36c2707c5df1629 0x36d43e74db19016 0x384666f88c29b6b) (w 0x3332709c1551399 0x7b46264e159aaa 0x23c5714c4d999a 0x385e08e8b7e95c7)))) (q (q (q (w 0x385270ccc8b18f9 0x61c0c5805b1522 0xf4e1e987049c2b 0x16c0518aff13b9) (w 0x2e41f080468e0b 0x382c3944aff8166 0x5540c34e1b8e22 0x61c382818a9c3b)) (q (w 0x21c45a47058242 0x26c0c64e1f8f9e 0x29f620a8a7c9c43 0x26da022c0210089) (w 0x43c55049b78222 0xd8e1b083629543 0x3202098c5650261 0x156c6ee45658ac6))) (q (q (w 0x34ce06b8d329903 0x2fa22afc55f1615 0x163c3af4b0b8722 0x2fa624d8d1c8ebf) (w 0x36425f5c1a717d5 0x282c59f4d1d8ac2 0xece1c783b2967f 0xe82277ca0b09dd)) (q (w 0x158c65d43a18ac2 0x2c2e1ee8b0a9977 0x26722b0c5610f05 0x141d9455b8ab6) (w 0x1e0e08e8d148767 0x26764588a37123d 0x34563e285310f6d 0x253a6c8c1cb05c5))))) (q (q (q (q (w 0x92411a4bd797ae 0x299c50e8a689bbb 0x38560908e14943b 0x4c2711c5df11b9) (w 0x1f32712c6150e3a 0x3132713c21904fe 0x36cc4194e299522 0x15862c185609c57)) (q (w 0x17ec5458c910801 0x15fc5a685149923 0x38b655f846d0a2b 0x2202717c11d1495) (w 0x14e43fe4cc7998e 0x332c70d4e319106 0x28945768d169997 0x15243be857a9c67))) (q (q (w 0x1df622881308a93 0x1f3c4798e1f116a 0x38d6228893e9c3f 0x2bf2375c6eb1129) (w 0x6c2530c57f14c2 0x136c4424afd854a 0x138c3f648819102 0x180c4ce4e379182)) (q (w 0x15fc6728146933b 0x238426d88c699cb 0x169400f87129c73 0x1c4e5f48488803f) (w 0x34f432785b51b01 0x38ee09082e697d3 0x1e6271ec6031169 0x9fc71a4e3f8ef2)))) (q (q (q (w 0x39062d784ce9c6b 0x11a46548a7f145d 0x349426d8d76945f 0x22044474d2593a6) (w 0x390e29888d29103 0x39161cd81cb13fd 0xe6c311899b0b51 0x266e26484cd08de)) (q (w 0x36d2723c2a51ab1 0x36d647d88f70bbe 0x222a4cdc5831335 0x310a724c89116c6) (w 0x24446f7878f0b6a 0x4c2621ce331242 0xc1448c4e4b889a 0x37fc1828e329c9b))) (q (q (w 0x393e2b38cd11bff 0x2802728c3050fad 0x68452f4e5382ba 0x57c0cf87d69cab) (w 0x394e7298e550312 0x332a72bc19f0fb9 0x46c5374ccb9ca2 0x177c3cc4e59854a)) (q (w 0x241448387e90fde 0x13b427289111bde 0x1e743ac864b0c92 0x1eb46218dff0ede) (w 0x27723ccc5671242 0x17f472c812116aa 0x156a3ccce4f0f32 0x37bc63f83490c4e)))))) (q (q (q (q (q (w 0x382a621cdff1bd6 0x31fe46787e5060a 0x62a3ccc7991885 0x262a621c10f1caa) (w 0x2f525b1c71116c6 0x2d8a4d6ca0d135a 0x1e6408789ad1912 0x263e452898e941b)) (q (w 0x2672085c10b1359 0x283449089e90f1e 0x26b64ed8c42933b 0x26765068799133a) (w 0x283641f88a10ef1 0x28342fd8bbf1001 0x263a506ccc11c1e 0x16441228a0d108e))) (q (q (w 0x192c32483030c22 0xac42b4844d08a6 0x1ecc4a989410682 0x20c27484e504fa) (w 0x15a6490876f0dee 0x25bc4c7c11513b9 0x42e26d810b0ad2 0x20ec44f834f0e1d)) (q (w 0x345c2de85e50f56 0x1854309858f0b6a 0x42c2b5856d04fa 0x1dbc04184e909ca) (w 0x42e4ce87991242 0x230c2da85df0ed9 0x36945d845699182 0xbbc1bd8dd90ece)))) (q (q (q (w 0xe142c6828f1a6a 0x11bc30e86210356 0x189c2b481150992 0x13a426d84d117be) (w 0x24843ce878f0dee 0x266a2b4cb0d0efe 0x23d471c88f9022a 0x13442b385fd0ad2)) (q (w 0x1eb43ac8b0d0efe 0x1e644ce810b135a 0x62c02d8b628217 0x7740878d13030e) (w 0x1e64724827d16ea 0x42c490878f0106 0x33408a8e048ad3 0x1e642b484d109b6))) (q (q (w 0x182c33a45698216 0x23d41a48b8d0c4e 0x1d9c1a289129337 0x1264385870f036a) (w 0x16d448289071262 0x114c22b865b1336 0x1e743ac830305fe 0x38cc4948aef0f1e)) (q (w 0x310a4cdc9210f5a 0x1e3c0cc81dd1a26 0x15a472489211336 0x18820eec7990216) (w 0x225a2b4cddf15c2 0xa042ad86770a7e 0x15a45c68bc50692 0x13a42728bdf0c4e))))) (q (q (q (q (w 0x45426884c908de 0x1e3c37b84db019a 0x2c343bf89210f3a 0xbb406f82b88ab7) (w 0x156c1a48d988ad3 0x1d644ff88f51116 0xe6c49087ad0f3a 0x13242b481cb099a)) (q (w 0x136c066811509a2 0x42e08581dd0f32 0x1f2c54f8db30e21 0x6640d0893b101a) (w 0x2d020eec27d0ada 0x394a2adc33d06be 0x8a45a04799935a 0x1774343455b8ab6))) (q (q (w 0x189429483411962 0x24c457789130ede 0x1ea2343c27d1242 0x20c34387ed060a) (w 0x48466846878216 0x39643eb8c890ace 0x159c34384ed19a2 0x1ea61b08da08d0f)) (q (w 0x1a1c0cc819f0fa6 0xa940d746878216 0x1a1a4cdc33d0676 0x26b60af899d98ba) (w 0x26744d6810f19cd 0x45436d46878d0e 0x5740ab871a8db7 0x31fa4d6c15f133b)))) (q (q (q (w 0x3344506c9431bda 0x1a1c2b38121019a 0x1a52570c10f01ea 0x23c04d86fd1202) (w 0x1d2c30a4695831a 0xbfc2c88d028e97 0x114c48289070606 0x254c3ac89411962)) (q (w 0x1eb43d986f70ede 0x2d062da827d1242 0x1ed234acae10d29 0x6840cf8c5d155a) (w 0x18a449846958d2a 0x24ec22b8b4109ca 0x2d060418ae184fa 0x1a545a08a010e21))) (q (q (w 0x2d8e62e87d69683 0x1a545a0819f1402 0x2d0608a8a268d2b 0x134426d84c90199) (w 0x1c2c5d28940978b 0xd141a1852b08ae 0x2bbc4948b190dee 0x233c5d2c9210f66)) (q (w 0x238c44f883b0292 0x20c34a8ae11116 0x2d040664c7f8d0e 0x2b8463f84db1222) (w 0x2c34380830ace 0x227c41d8ba49683 0x20c570888b11c6 0x35406e8bc5119e)))))))) (q (q (q (q (q (q (q (w 0x1a540a48ae10e22 0x2b865a080830d0e 0x2d0606a86db0fad 0x2e960aa810f0fa5) (w 0x2b840cf81990316 0x20a63fc69500b6 0x43c3eb41dd83ba 0x28f41964c8981aa)) (q (w 0x1b6434f8a3504ce 0x1b04177836f089a 0x68413e8e0b1276 0x54c4064a358102) (w 0x5240c58a350e22 0x31fc0cf8c890332 0x1a54570808303ba 0x242c13841dd8d0e))) (q (q (w 0x33b419f834105c2 0x28340664687845a 0x3d40878cd10d0e 0x159c04c818d12aa) (w 0x3824577468783ba 0x14c4656469593d2 0x242e45388b91006 0x32ba34ac6030d29)) (q (w 0x1d9c34b8913048a 0xc0c17f84990e1e 0x24144838e0b1262 0x1eb43ac876f0b6a) (w 0x2836490878f0cb6 0x1a5426d8c7d0199 0x1a5602d815f02aa 0x2bbc22984571419)))) (q (q (q (w 0x1a540ee4a0d9252 0xbbc69846878d0e 0xd041af8377001e 0xa944cd86db1aba) (w 0x1a564b787e3117e 0xddc1778e471999 0x13b434a899b0682 0x248437b8a0d09b6)) (q (w 0xa0422b83b08d2b 0x244c4948aef0dee 0xc3469a43b19242 0xec426d89111182) (w 0xd7c4d4880d03ea 0xcfc6ae834106c2 0x239438882a51336 0x1a5441d889f11c6))) (q (q (w 0x39142b443b18ace 0x1a5608d8bc5099a 0x1a5436dc98f0fad 0x134426d84ed019a) (w 0x1a563d68759141a 0x263e4f486031161 0xa1c1a089bd0f95 0xdec1bb8d81101a)) (q (w 0x1d0417783091902 0x7846ac88cf0dee 0x34c06f89211286 0x4545e2856908de) (w 0x263c26d8911019a 0xec434a87111116 0x1a1c0ee810b0ace 0x6ec093831e8217))))) (q (q (q (q (w 0xec636d8ccd036e 0x136c2768b4113b9 0x57436dc711141a 0x263a488c10b0d0e) (w 0x1b6c06e80d5178a 0x1a1c48886950216 0x67c5b1410b83ba 0x42c0ee8a010d86)) (q (w 0x6640cf87d28d0f 0x1a560058c4302aa 0x1b6e0ee8c431995 0x35f40a18a39027d) (w 0xb8c0c581e1012a 0x36c06a80cf1a26 0x136c70582ef0db6 0x77408586870d2a))) (q (q (w 0x344c0508a1c819f 0x31141d8818b01ba 0x344c40641e1819a 0x78406787110332) (w 0x42c34386950f32 0xf9c62340cf83ba 0x22d457d85d50122 0x1bc2ef8c510b06)) (q (w 0x20445df8db511ee 0x33043b787610682 0x23ec4908b0d0f66 0xc92048c27d11e6) (w 0x160c2ea8b870bc6 0xa3c107823111ee 0x250419d833d0562 0x1bdc3b0877f0682)))) (q (q (q (w 0x210c4908b0d0f66 0x19a42ad81f511d6 0x218447988ed0122 0x1ecc1a0899a8123) (w 0x301a048c8610122 0x249c24a85b90b6e 0x1d1c22e8adf0c2a 0x1f3a0eec9210ede)) (q (w 0x210c46981dd155a 0xd0c1a288eb1146 0x218413e888f0f66 0x246067809111e6) (w 0x33c0488a010e51 0x354a0eec6c30123 0x28a422b848f0556 0x32041bb8aef1632))) (q (q (w 0x14c45ba814d0e76 0x1d0449086f7068e 0x30f41bb41e19286 0xec61a28696864b) (w 0x244247c11713c5 0x1a1e06781dd0e52 0x146457a80150979 0x4c45a88cad09a6)) (q (w 0x11344f48dbb0746 0x210c4698687116a 0x77439480bf11d6 0x1c8c4908747118a) (w 0x33c47989430e6a 0x27a42688b568d0f 0x1c8c24788b5089a 0x1ca4343811b1286)))))) (q (q (q (q (q (w 0x246067809103ba 0x55440841dd82be 0x228c42188d303c2 0x2440ee888f11d6) (w 0x57439441dd819e 0x123e04880cf03ba 0x210c0f081531021 0x234c44788eb1146)) (q (w 0x123c04881dd0e52 0x57c3944091819e 0x36cc39441dd82ba 0x68440887cf1a26) (w 0x24606780910332 0x33e0d481ab0c45 0x29a214cc4770531 0xc0c141448f98ea))) (q (q (w 0x1a1e5a4899a8507 0x2ce234ac1b11765 0xafc15d46db81be 0x6840cf87b48577) (w 0x57c0cc899c8e77 0x24462c18d2e8f33 0x37424c7c2ef1b21 0x3194525499d88f6)) (q (w 0x3824decac1000a 0x48c0c549e3946e 0x1c55c4a0d937a 0x26f40918a0d143b) (w 0x28362b187c4937b 0x28d651b856318cd 0x28de2da8305171d 0x1dca152c2a51765)))) (q (q (q (w 0x43c18f477384fa 0x6b40d88ccd05da 0x33218fc1bb036e 0x28e601a809b193a) (w 0x2ae60c580a1153d 0x31144de896f137a 0x277251cc0351472 0x28e409089bd1572)) (q (w 0x146e24f851a9573 0x48455c809b0315 0x3745004a399472 0x2b040908a69091e) (w 0xeea51cc9bd1472 0x158c4414ab98afa 0x158c45b4ae190fe 0x17fc51c4b3991aa))) (q (q (w 0x6d25a4cac11683 0x1f025abc70b0426 0x16bc6694a0d941a 0x33e402d84cf13ba) (w 0x4844de81870316 0x133e55c8a391692 0x2d2606e805b1551 0x20125b1c1870316)) (q (w 0x26d25bac8010ac6 0x291a4dac355146a 0x2f1627d8a7f0836 0x334c5544c078af6) (w 0x62c382805b03d6 0xeec2798ca9030e 0x28e409084cf137a 0x26f45b147059546))))) (q (q (q (q (w 0x1c1609087050992 0x117c61b83b91519 0x16741dd81210e0a 0x2d0456084cf1472) (w 0x133e1078a8a8773 0xe62382c2ef1a89 0x26f627d84f911da 0x23a45f487911761)) (q (w 0x7040e288ef11da 0x16d459d4791838e 0x23b469d88e511d2 0x352434e4a3991de) (w 0x2cee0438e34951b 0x1ed24dac9b51671 0x47c5bf4b41832a 0x26d60c889b496c7))) (q (q (w 0x23425bfc3b9155d 0x26d45ba45638ac6 0x2a8c4cc8a7f0a9a 0x2a1c07382fb09a2) (w 0x2ae45bf83bb09fa 0x158e2b188b2936b 0x15fa55cc1111a35 0x1f824dac3bb136a)) (q (w 0x26d45604b7f89c6 0x6440cd87b6936b 0x177c2da8a2a97d3 0x285c1aa880f101a) (w 0x25c1ed4a2b8c4e 0x28aa1edc3bb0dba 0x156421083db17d2 0x246236eca870a52)))) (q (q (q (w 0x204c47a88630322 0x2a1c1dc89a30dba 0x17fc56d8bf30c06 0x2d342be84d109fa) (w 0x1b764da83bb0afe 0x1f3c0c7827f1305 0x180c40883db10c2 0x2b6c5438bf30842)) (q (w 0x15fc2be84fd14fe 0x1b7446988fb11ee 0x1e4236ec9b50776 0x13f42948a8705f6) (w 0x21cc2ff857f0afa 0xee41dd86dd11da 0x1e7c1dd46dd936a 0x1d5c32946dd8dba))) (q (q (w 0x2a1c42d82fb03aa 0x15f426884fd0c06 0x23942c185b50afe 0x23b443988e90bfe) (w 0x26d41dc83bb0dba 0x1d5e5a087d28dbb 0x323c3e88cfd0f6d 0x26d42fd86dc8f23)) (q (w 0x230c4e087728dbb 0x2b5c2ff85fb15aa 0x358c26889b50c06 0x1b7401a88c50772) (w 0x1dcc3cf89888ee7 0x1b7636e83bb1362 0x15fa3b9c10d1495 0x1b74560879f89f2))))))) (q (q (q (q (q (q (w 0x1e7c1dd485b8776 0x574370479f8dba 0x3d41d9818716aa 0x230c56b827d0b9a) (w 0x2144628ad915aa 0x180c4b1879f135e 0xd442d85ff0bf6 0x1b741c883b90776)) (q (w 0x1736143868e8767 0x28da36ec7910f9d 0x94c03f46e1850e 0x298a03fc0b50176) (w 0x66c008425386aa 0x70418b8a0a8f23 0x37243e64317838e 0x21a46e487bc8f3f))) (q (q (w 0x230c12988c690b7 0x24044c142539006 0x1f0c0c780351172 0x200c301842107b6) (w 0x18bc56d8a831312 0x2b044d888c318c6 0x2a1c28584fb006a 0xeec2bf850f0afa)) (q (w 0x17ec56043db8766 0xeec1d9857f09f6 0x2a745c843b387b6 0x12741aa8b2b0c02) (w 0x2fcc1cc8b3916ea 0x2a8c56084431332 0x10641dd85770a52 0x158c5608bcb0766)))) (q (q (q (w 0x110c37043db8766 0x1b444c3450b8766 0x18be1d98443050e 0x2832368c57b0775) (w 0x1b442798ca90c5e 0x2b041d983bb05f6 0x1b861dc8aaf1546 0x259c0c38a1d1691)) (q (w 0x218627e81110e2a 0xeec59c86e11562 0x158c1ed80e71582 0x1b8660383b28ac7) (w 0x158c1ed8aa31582 0x13f42bd45638776 0x47c55448e58776 0x15ea48ccac10232))) (q (q (w 0xeec2b1898789f6 0x23da1edc3db1582 0x2e3c68b862f1456 0x268c5f486dd050e) (w 0xf6c23384430772 0x2fcc09383b30776 0x118c22185ff1472 0xf6c1d983bb0a52)) (q (w 0x44421d8b4e8ac7 0xecc1dd8563150e 0x10e45cd443b87b6 0xeec2bb843b0a8e) (w 0x142a21cc3db0766 0x30dc3e487eb0336 0x15ec2798a7f137a 0xf6c1d9846708be))))) (q (q (q (q (w 0x10e621c83bb11ca 0x2b64401847916b9 0x26c41dd862f06fa 0x264a1bec0351172) (w 0x231c2a38b17094a 0x26bc22f82f706fa 0x119c3e188c30772 0xeec1ed89b10da6)) (q (w 0x10e446283b3006a 0x2fcc2bd437d806a 0x12a45a98b308873 0x15ec27d80af093a) (w 0xecc23180af0da6 0xeec1be84fb07b6 0x129637783ba8877 0x22e414381951305))) (q (q (w 0xeec23387c31186 0x26c425288030766 0x10ec01a83db06fa 0x231c4cc8464894b) (w 0xdf421d89b1094a 0xd41ed845f08c6 0x173201ac3b30776 0x36fc506437d86aa)) (q (w 0x285c0c8819b16ea 0xecc1dd8349146a 0x2b845518b390a52 0x39c1dc8aaf05f6) (w 0x52419643db950e 0x23c36f81890dda 0x3d448c846d05aa 0x2dd424e834b14ea)))) (q (q (q (w 0xfb45f9839913de 0x2b842888bcb0536 0x2ce45608aa3155e 0x10641dd85770772) (w 0x28321a5c3db0766 0x13cc4a48ca90336 0x2b041d983bb09a2 0xee455782fb1546)) (q (w 0x2ce41dd83490af6 0x2b841a58ab101ce 0xd2c1dd8ac1130e 0x2b1c4de865c8697) (w 0x166c1ca83970b2e 0x2ab21edc3bb0c86 0x1274595443b82be 0xd45e583990bf2))) (q (q (w 0xeec2bb8aa31582 0x317a22fc3b30832 0x1b6413f82651232 0x28345c8820f0462) (w 0x106c2fe8a8b0f2e 0x29fc49a86511952 0xecc1dd84d109e6 0x28d45518ac1006a)) (q (w 0x39c17d845f0da2 0xd2c1dc8ab1155e 0x1a7428d8b4681cf 0xecc56084fb1616) (w 0xd41dd85f907b6 0x27c0c640e781ce 0xece08f8a4a8697 0x39e01a85fb01cd)))))) (q (q (q (q (q (w 0x39c1dd88611581 0x51416180f281cf 0x17ec01a43b98282 0xe145b640e781ce) (w 0x39c37083ba87b7 0x17ec5518ac108be 0x2fa43ab4035806a 0x1f740c887fc81cf)) (q (w 0x117e01a89208777 0x23e445b8cbb11a9 0x142e0ca87d2894b 0x144601580270999) (w 0x146e45581a10f81 0x20122b1c1a10f99 0x1fba2e6c7e50322 0xe3c2aa462f833e))) (q (q (w 0x158c46e46d1871a 0x1f9c0cd87c68ac7 0x67c41946dd8e76 0x1b8604788388dbf) (w 0x1a72377cdb30e89 0x344c70c469d815e 0x1d5e22688a88e77 0x37223cbc3ef15f5)) (q (w 0x11ac2bf48618b6a 0x18be31788dc91cb 0x201248cc1950f89 0x13e44cc49218332) (w 0x2bbc5888dc6926b 0x268c1bd4949806a 0x1f5c21d87b49307 0x2fa24c3c191032a)))) (q (q (q (w 0x1f4c38d815f155a 0x24c0734987930e 0x80c4c3811f0316 0x1bce37988b6930f) (w 0x361a4c4c45106f9 0x1be46c3499386aa 0x1f2c0ea87bc8df3 0x26c60ab8964935f)) (q (w 0x1f5a4dac4fd0afd 0x388c47049ef9b66 0x1be637c8a62941b 0x285e24e84a31655) (w 0x2bc2515cdc71155 0x285c65e4a35806a 0xd425b4a179656 0x15d601a8574896f))) (q (q (w 0x252a2b8c0350ae1 0xd4292494b806a 0x148e01a85228a4b 0x15ca290c0350a41) (w 0xd42b74573806a 0x12ee01a84ba8adf 0x12e225ec0350979 0xd429344b9806a)) (q (w 0x254e01a89528a4f 0x10ca218c0350861 0xd42174433806a 0x10d601a8434885f) (w 0x2bba4fbc03513ed 0xd44e84a37806a 0x28e601a8ade93a3 0x2c8253ac03515d9))))) (q (q (q (q (w 0xd42d54a87806a 0x249601a89248b57 0x1b023b6c0350ed9 0xd43d646c1806a) (w 0x2a7601a8b0c8f5b 0x1a2a4a1c0351285 0xd45d1468b806a 0x2aa601a8b1e9547)) (q (w 0x2d92364c0350d91 0xd45d04aaf806a 0x1c5e01a87169563 0xeb2041c0350105) (w 0xd45c643ad806a 0x24a601a89289583 0x2c8a37dc0350df5 0xd45c44ac7806a))) (q (q (w 0x24be01a892e95ab 0x2c9256bc03517d9 0xd46624ad9806a 0x249e01a892695b7) (w 0x320a498c0351261 0xd44bf4adf806a 0x2b8601a8b1492ff 0x28a23d5c0350f55)) (q (w 0xd45b44a29806a 0x2bbe01a8db895db 0x211217cc03505f1 0xd44cf4845806a) (w 0x244e01a8912933f 0x30c2510c0351441 0xd44df4af1806a 0x150601a8540937f)))) (q (q (q (w 0xcba586c0351631 0xd46f9432f806a 0x2c6601a8c0e962b 0x25c23d9c0350f65) (w 0xd47194971806a 0x2c8601a8e0a963f 0x24e2591c0351c1d 0xd42624939806a)) (q (w 0x2c9601a8e1a898b 0x2c3a512c0351449 0xd43754b0f806a 0x1d2e01a874a8dd7) (w 0x24aa048c0350121 0xd4085492b806a 0x27a601a89e88217 0x24ea4b4c03512d1))) (q (q (w 0xd40f0493b806a 0x7863a08942806b 0x2cc61f78d1d1185 0x4c646781311171) (w 0x185430982450ebd 0x28760138a1c9673 0x139e27384eb0e1d 0x25fa5a0c6010105)) (q (w 0x38a25a3c3ef0432 0xefc2d84b4980b6 0x35621dfc5c317ee 0x46c50342a38546) (w 0x15cc2078612969f 0x2d5622987470ede 0x15ca596c1231659 0x171a222c4450a5a))))))))) (q (q (q (q (q (q (q (q (w 0x7e41314b5d9876 0x1a5c1a7832484c7 0x1ee453443259b4a 0x2df447f47b9800e) (w 0x8043af4b658432 0x98e1318dac96d3 0x2b1638086d91589 0x6d4178834306e9)) (q (w 0x74c10882170d26 0x1b641338265039a 0x24240a34b6d8e02 0x242405e4b7582ee) (w 0x5cc05a4b898282 0x2c6058817e82e7 0x5fe2bd8a030281 0x2a2a501c15f174d))) (q (q (w 0x272454e4b8d8836 0x2b4e22f8ad29723 0x5da5d0c7010d81 0x2aa25d1c06f02aa) (w 0x8fc34b4ba78432 0xddc0fb834e97db 0x14e43474bf786f6 0x1c7638e84308d1f)) (q (w 0x17ec53e4c0794d6 0x11dc51a4a7d8882 0x30c623b8526981f 0x30de12882570179) (w 0x20a20ac4150801 0x1cfc5634c3b84ce 0xd7c19e4c3d9846 0xc4e18986669887)))) (q (q (q (w 0x15f2333c54b0af9 0x17f40414c479952 0x318e2a7857a98a3 0xba2632c4770979) (w 0x21c4bf42e991ca 0x3ce079814092ff 0x120a633ccdd0cb9 0x12c3464483997a)) (q (w 0x188439f852298eb 0x63239fc28f0292 0x1c0518a6f01b6 0x2ef263fc1170016) (w 0x57c2ad4bbd88be 0x320e23b85229903 0x349a644cba106ed 0x66c4954c8f800e))) (q (q (w 0x32c622f876e993b 0x9f45c74cbd8c2a 0xeb623b83ac971f 0x2542660c2870c25) (w 0x25463458bbd141e 0x17c2662c7350979 0x9f45de45f186be 0x2cc659884309997)) (q (w 0x11dc34cc6991539 0x301e1f78c0699cf 0x10c4676c7210d15 0x14d423e83d299fb) (w 0x149c099806700d6 0x1dbc05480ab0a4a 0x1c7c4f586ad0e7a 0x230c1f784310e4a))))) (q (q (q (q (w 0x200c4b780130bfa 0x27940ab815d02be 0x33444a8829117a 0x20c11784510292) (w 0x1a44365822304ca 0xd04158824303fe 0xde41bd80a90156 0x22f438086d90d5a)) (q (w 0x33422883211052 0x19e1f788c307e2 0x1da4036899311fd 0xac40da86bb0d46) (w 0x992035c24706f6 0x1ac054406d899e 0xde41bd85eb0402 0x1b436b891d0dee))) (q (q (w 0x184c2ee85fd10a6 0x22f4033877b0266 0xfa41f384511052 0x19e1f788c307e2) (w 0x4344b78bb71405 0x276c6d08c5d030e 0x66c40187e302ae 0xfbc4618067032a)) (q (w 0x185c3324067819a 0x114467e406b85d6 0x2a613e8c5080db 0x2a41ba87050c29) (w 0x283c380879d04a6 0x1a2c360845f118a 0x231c40183550f56 0xe642548bf30a52)))) (q (q (q (w 0xe4c1c788bf1332 0x200a054c4430946 0x276c4b741ff9b4e 0x25ba117ccfb1b66) (w 0x90e4ed8cfb0876 0x22ec0cf822f0fc5 0xf4e53a88c6848f 0x3340c882430fc5)) (q (w 0x13441b083d28487 0x25bc69988c51346 0x370c0498c451506 0x301455685e916de) (w 0x200c06688bf1b8a 0x1a8434543d38486 0x3340ab83d28877 0x200c12382431006))) (q (q (w 0x332121c0cd0486 0x4340c3824782ae 0x10dc12187c30dc6 0x2daa1e9c2430f86) (w 0x19c036443799ae 0x229c13d88b900cf 0x25bc040809b10a6 0x200c4ed8c0513ca)) (q (w 0x3340cd81950fc6 0x1b612187c307a6 0x229c043827f00cd 0x15ec5f984631172) (w 0x1f0c6cf88530afe 0x332033c8bf1b8a 0x36542be841d172a 0x58c45f806708f2)))))) (q (q (q (q (q (w 0x90e62e808480cf 0x5d413d834113a1 0x134409a8b670a52 0x19c45d885300da) (w 0x15c6cf822f0f86 0x276c0c3810d12de 0x2b421e9c2430312 0xbbc1a0803319ea)) (q (w 0x1ab418e83790156 0x231a019c27b0e02 0x5ec1b088b90a5e 0xcc3a740ab8a52) (w 0xf4c055806d0ae6 0x15c02e88a7089e 0x434040896f0136 0x31740c381890f86))) (q (q (w 0x214c12189db045e 0x91c03388bb1b3e 0x19e29785708067 0x2ae32c82c50631) (w 0x362a117cca90175 0x3a40bb4243815a 0xc760368926848f 0x3ce1c783dd01e5)) (q (w 0x2c6a1e9c7630d15 0x307a1eec5df08be 0x1b4254c7e316c2 0x622267c27d0102) (w 0x14d662d8cfb1056 0x117445c85310639 0xcc40185350f86 0x214c43581d5099e)))) (q (q (q (w 0x1d1a18ec0850102 0x1b45de44cf88be 0x185e70185728bd7 0x1b446383550f65) (w 0xbd464e46a19006 0x229c35089970fc6 0x22fc3e18087180a 0x14d425446a18102)) (q (w 0x22ec13e86a100da 0x7540428081063a 0x26fa18ec85310d6 0x214c43584a984fa) (w 0x270453a431d863a 0x264c4014535918a 0x15fc26885350eea 0x1c0442988bf00da))) (q (q (w 0x17ec46145358d82 0x119c3e1827f108a 0x83c6a846a18886 0x99421885dd1186) (w 0x9fc0438613108a 0x1c8450786c10db2 0x379c3f146a38d16 0x1f0c6548b590152)) (q (w 0x110c35088a70d46 0x22fc435806d0a6a 0x2a642986c10e02 0x1b429ac3410f65) (w 0x15f42218a588d43 0x26646ab84288d47 0x9f458c86a3118a 0x231c3458a0f0d42))))) (q (q (q (q (w 0x22fc435806d0152 0x17fc48540a990a6 0x117c35087471b42 0x21442988c100da) (w 0x2a605488bb063a 0x15ca18ec0df054d 0x1b544cc46a188ba 0x1b466546a39bce)) (q (w 0x2a417786ad90a6 0x1b2e22685748153 0x184236bc5fd0151 0x189433a836d1532) (w 0x1b5c46185df0cc2 0x1e743b789c105de 0x22e236bc8c708be 0x134428788bb00ce))) (q (q (w 0x270403688c70dae 0x1d1c43582f50fc6 0x18c4401406788be 0x143c45d85710066) (w 0x3ea36bc06d09a2 0x1b445d8631195a 0x200c22f87470152 0x18c654c8dc881f7)) (q (w 0x199445385b31b91 0x18c44d046e38c06 0x22fc07d86a30f86 0x19c36b876f05de) (w 0xbd43f1845f0e8e 0x1f8c01989c110d6 0x346a033c86b05ea 0x1eb44c082d701ea)))) (q (q (q (w 0x1bdc1bd82870f86 0x21ac054806700da 0x374c129406788be 0x22fc35188c701f7) (w 0x150c12946319006 0x2e1a129c803118e 0x274c49188c10b06 0x19a41af835b0dae)) (q (w 0xcc31888bb04a6 0x1d9c3f187c30f16 0xbdc17882cf050e 0xddc1bc89c105ea) (w 0x20a445e80850682 0x172c033886b00da 0x1e043ce87470dee 0x189407047058f5a))) (q (q (w 0x6f44918c6b1182 0x182c2b9471f8b96 0x1a141678529177a 0x17544e985dd0e3e) (w 0x1b43d1820f044a 0x1d8c03380a910d6 0x2143d687810d16 0x18f4635471f8dae)) (q (w 0x378438f463d8386 0x1c7e2e5863d0152 0x1c2c29e8453124d 0x13a41a681b50d2e) (w 0xddc142828109ca 0x23144e08aed12d2 0x1b444a8829117a 0x185c56c477b90d6))))))) (q (q (q (q (q (q (w 0x115c27585748c2f 0x1a5c30b853d09d7 0xddc1428281069a 0x1c7c3f182f515b6) (w 0x225441488bd0ef6 0x1d1c37b886b00da 0x2540c1434d8e0a 0xab454380f502ae)) (q (w 0xddc142828106ae 0xcc3f182f515b6 0x20a445e834d1006 0x2a4190886b00da) (w 0x60e33486f7010a 0xa1c22e8cef0d41 0x1d1c03681830f86 0x343a0c1c7050ede))) (q (q (w 0x13ac192434d850e 0x2fdc14282810c2e 0xcc3f182f515b6 0x60c46382530bbe) (w 0x1b444a8829117a 0x1bdc2e5806710d6 0x7fa0c1c79d0e8e 0x1b43f182f515f2)) (q (w 0x216054808510d6 0x231c01980fb1005 0x1e7437b85cb010a 0x1dd44014085918e) (w 0x29ac4e083550886 0x1f0c143837b06f2 0x22fc03688c7010a 0x60c45d876f0dee)))) (q (q (q (w 0x1f8c36b86e2810b 0xdec17789c105ea 0x2a4435806d050e 0x3ee3b787470dee) (w 0xbd43f180330c61 0x22fc351403390d6 0x8c636822e83ff 0x62413880d5024a)) (q (w 0x2a445f80951a36 0x7fc13980670396 0x3ec3e18033177a 0x1c140c188bb010a) (w 0x117c3ce85cb00da 0x8c2fe88c28047 0xbec49240238152 0x19e22f878e8067))) (q (q (w 0xce2042c3ef0875 0x149a054c33b0f5e 0x21a443b847707de 0x2e4433c40d590da) (w 0x9a47138c1281f7 0x1364387412584ce 0x33b43a6418389a6 0x112c223870e83ff)) (q (w 0x94e516886c845f 0x9a626e872d0ae9 0x244a192c543124d 0xd1c489443b850e) (w 0x16aa29ec19509d7 0xa1c56045438c4e 0x185e5a581868b57 0x1bc2318ccf7030d))))) (q (q (q (q (w 0xd2407d46d7813a 0x1b8e3138ae081f7 0x1bc647c8539101d 0x223a1e9c3d30bb1) (w 0x8c45dc470585ee 0x1b946d7471f9406 0x1d3614d8aa88e5b 0xe041c285d31141)) (q (w 0x1c7638e86128ef7 0xb223c5c3611bf5 0x2d7a3d7c5070a1a 0x8c4627482b86c2) (w 0x238435988b690d7 0xe3c1f186408d67 0x180415088590b8e 0x113442243e385ba))) (q (q (w 0x22c414c88a68c83 0x236a485c8a91166 0x9f453549a1940a 0x27461d18c649383) (w 0x2de05b824d0469 0x244cc85f108c9 0x93663885c30b82 0x2e322e1c54b0be1)) (q (w 0x47457e45f18826 0x38607088d093cb 0x37c4502ca0d0d69 0x29ae4e789e494b3) (w 0x384452c824b1409 0x20c6588a0519b6 0x32c44a48a048497 0x9a24a4ca130b66)))) (q (q (q (w 0x215442b844d033e 0x252442887d910a6 0x8a42d9815b0496 0xefc640878d10b2) (w 0x48400280f50c0a 0x27945358585021e 0x1b0c15082dd05c2 0x198a0adc9e502be)) (q (w 0x166c1cb85970a26 0x48416e815b0722 0x29946e4415b821e 0x233c45887cb145a) (w 0x168c2c187cc8497 0x1ccc507892d1b92 0x22ca134c4c50746 0x92c13488a90ac2))) (q (q (w 0x9a62f18bea8497 0x386310847701c1 0x158651684c51151 0x1b0c30249498e6a) (w 0x1ae0af806b18e2 0x9c41058c8107c5 0x282c4f282e1045a 0x19541f6420b85ba)) (q (w 0x484535815b00d6 0x56e16e82e113ca 0x56c33084d10495 0xb84090806b0b66) (w 0x29ac4f2815f155a 0x56e14780f505ba 0x2fa43b781330f69 0x1a3a099c7b308be)))))) (q (q (q (q (q (w 0x215443187f908a2 0x240409987bb10be 0x92e48089128267 0x1f843e0819b0f65) (w 0xcf41a0813310a2 0x32043c6822906ba 0x140ad83bf0c02 0x16cc0af8aad0b0a)) (q (w 0x43c5358a0b00d6 0xb7417089e50242 0x82c42941338542 0x27ac2188081010e) (w 0xfbc6e484510ede 0x230c45388b90f86 0x2ab403585b30266 0x48417082dd14d6))) (q (q (w 0x1882035c9e502be 0x283c3bf86151ada 0xe8c25e87330e5e 0x1eec22885f910ba) (w 0x2ab442884771202 0x57c42988550bf6 0x110c21488588267 0x177430886130b66)) (q (w 0x282c0c4805f1516 0x1ecc22f86dd0ede 0xd04118815f04fa 0x57c0998aad10d6) (w 0xa84147806b0bfa 0x43c09082dd01ea 0x14c4493406b93ca 0x56e114825c8267)))) (q (q (q (w 0x82e5598ce10cc1 0x348a16ec50517c5 0xd543db435d8dfa 0xf8e2288432877f) (w 0x19921f6c3cf16d1 0x183a282c3110a1e 0x209a310c3c70796 0x195604e826f17aa)) (q (w 0xbaa01bc4c1006d 0x6445de44c180d6 0x1bf60e18c688d1f 0x17d2397c4db123d) (w 0x8d22facc6f0dfa 0x136c2b8473394f6 0xb9626082e48ae3 0x44c0f2830d05c5))) (q (q (w 0x79418782e48227 0x1306699818c861b 0x2ba23ddc4f31379 0x1c72c43098612) (w 0x21465d28aa08ff3 0xa92429c54f0af9 0x1c54f42a58016 0x12b60d384ac90b3)) (q (w 0x1eba079c3e101e5 0x17d42f947af8a1e 0x17d61c1899c8be7 0x195238fc00b0e3d) (w 0x2bc54646558c06 0x217e11e8b6490bb 0x36f201ac1990069 0x62c2ff802f006e))))) (q (q (q (q (w 0x218e23380970882 0x24201bc02f006d 0xc2c39c491f8c86 0x1ee608d87b88e73) (w 0x42a32ac0990ca9 0x15dc5e2410b8c86 0x26763218b1e8aef 0x9c24dec10d1569)) (q (w 0x20a0f1c09d03c6 0x28164a089e58c06 0x4c252cc0f50971 0x15c6fe41319662) (w 0x1f143be88ce94cb 0x1cf45634a6b9172 0x29ee54e84770a52 0x13be17384ef05d5))) (q (q (w 0x2a363e388fd187d 0x1df254cc1bf167d 0x104c1ff477d99da 0x1dfc07089f287ff) (w 0x14bc3f240e18d32 0x15d42b984dd1be2 0x395c4424413895e 0x1f74182888e953f)) (q (w 0x3f607e867e9543 0x1acc33fccd911a9 0x243c59346b3916e 0x1c144324aa991be) (w 0x133e2678b148e0b 0x3932559c2f717c1 0x22c43f088b51bd2 0x2b1e29788b6956b)))) (q (q (q (w 0x27d43fe83551121 0x2b4657688fa93eb 0x12da563cac71151 0x314c6de4ad98746) (w 0x2b86652846710c6 0x12e443a80ff0fd9 0x6543e34ae995b2 0x50258accf1100e)) (q (w 0xe0438b4b1b8076 0x21e2204c42f0812 0x12b238bc875195e 0xcb419580510472) (w 0x2c7e1778e3a895b 0xf72255c4ab028d 0x3d45434b278c4e 0x318c5648a789663))) (q (q (w 0x29fc6e04a798a9e 0x36da59fcb6f150a 0x16d47124b5f8622 0x21c13f854096c3) (w 0x30606086888a83 0x23da2e3c3df0b8d 0x1a12526c877149a 0x330a5b2c25104aa)) (q (w 0x2d942a58547038a 0x2d9c2e3857e96cf 0xcf444645c7837a 0x30f25b3c149029a) (w 0x21fc400886908ee 0xbbc5694b8d9152 0xd1c2e382730cca 0x11dc14d8698972b)))))))) (q (q (q (q (q (q (q (w 0x153c5ca88050ff6 0x954340862516ca 0x2fa45de4b9584a2 0x71413987d305d2) (w 0xbbc2828b650a9e 0x2e962e38b950cca 0x29ec347c68f0fc9 0x141433282ef174a)) (q (w 0x2d942e38273172a 0x1414139868e94f7 0x1a3e2e3866505de 0xf9c1f78a8b16cd) (w 0x28125b3c5230a42 0x2d9c19e887f0776 0x28d4380873d0292 0x1a3c23b86c1153a))) (q (q (w 0x2d942a785290492 0xbbc282825104aa 0x1cfa282c5c70cca 0x201419e833908ee) (w 0x14a412485050ffa 0x2d9434086250a9e 0x1ff2282c25104aa 0x92437e468f8dfa)) (q (w 0x2d9c40a8b8c8e7f 0x14a40e28a9d0e7a 0x11dc39f86810c4a 0x2d942a782550d1e) (w 0x1a3e28282510492 0x141434786fd1105 0x17aa124c24914f6 0x9cc124866505de)))) (q (q (q (w 0xf542bf42498b8e 0x7141248b9b1332 0x2662124cb650a8e 0x14165b281c5179e) (w 0x10c20f0c1e11975 0xe8c6a345c787de 0x51416181408bd7 0x153c40589988587)) (q (w 0x1cf61a388008d1f 0x2cda39fc2191165 0x281646788d30746 0x31c253dc219065d) (w 0x293c6114b658396 0x293e3bf86ed13ce 0x1f925b3c1c915ad 0x33b40984b8d85ea))) (q (q (w 0x2e6e06c848a972b 0x23425d2c5eb0e21 0x281645c8a051ade 0x2ede4538ce71151) (w 0x24325dcc4511981 0x184a486c5c3038a 0x24340834bc584fa 0x1c4207ec0fd0386)) (q (w 0x1d14417896f0532 0x7140de8c811c5e 0xa3c2ff87ad0f02 0x93c1af8c110672) (w 0x41c09083d6820f 0x151c24485c3038a 0x3f4127835f1822 0x24360e28a82820f))))) (q (q (q (q (w 0x24340e2899101f9 0xd7c0e1810718aa 0x3242083c5fb0b86 0xd7c2e185ef0456) (w 0x2a0c124815a921b 0xd7c2e181c500b2 0x9ac32c82e482b7 0x346c03d825d0492)) (q (w 0xce419e806b02b6 0x31543408605044a 0x153c1af85c30386 0x9ae083890d01fa) (w 0x195452f84511729 0xf5c2388d3f0102 0x60413843d7838a 0x304430283d705c2))) (q (q (w 0x1224640833d0672 0x9ac12a824f1822 0xd7c2e181c5037a 0x41c48680fd0a8e) (w 0xf5e53f8bcc84d7 0x25741478625176d 0x303c0a4833d0676 0x22a44cc83d7114e)) (q (w 0x14a41af85c3038a 0x303c5c986988cab 0x1894294835f08ee 0x199417786ad01fa) (w 0x70c31f8a830b82 0x9ac30085470b86 0x1ab607e81c51332 0x52460781e11185)))) (q (q (q (w 0xd7c356895d067a 0x243413586550a52 0x3152356c0fd020e 0x93c0f683b7049a) (w 0xcf42ad82a50d2a 0x24341af81bd0386 0x7144cc826b0c02 0x2a0c174455b81fa)) (q (w 0x93c1328c551bee 0x170c0e281c3041e 0xedc12648c386be 0x56c33281b105b6) (w 0x70c62a8a830b82 0x9ac486835f0b86 0x156c07e81c51332 0x110c3518a6082b7))) (q (q (w 0x96c5dc86130f8a 0x30440ad85dd04aa 0x283c4d388c30672 0x1ab442a827d0d16) (w 0x18041af81c5037a 0x3f4083826b0caa 0x41c1eb8998820f 0x3f42e181c504d6)) (q (w 0x32fc2e4857e81fb 0x7e00f85a2820f 0x56e45a89e911bd 0x1fc43e786a311bd) (w 0x23b40c881950332 0x237c0d087ce837b 0x95618287d2849b 0xbcc5f887090d21)))))) (q (q (q (q (q (w 0x4046c4425b85e2 0x101c20685d284d7 0x8040fc85a4876f 0x1f4c0cc87e687af) (w 0x67c0c88806880f 0x160c445455b880e 0x325c43b45c9911a 0x1ab626d89288cab)) (q (w 0x5ea384c2190d55 0x2c03780f1058e 0x215624d814082f7 0x230e46e89a11835) (w 0x22f205bcddd016d 0x164c2c688cb1a6e 0x3860708a9c917b 0x232e3e582990f99))) (q (q (w 0xda2486c9011779 0x267c4704369986e 0x1cd425c4991910a 0x2e4e0038c7a94c3) (w 0x21525cac2870a79 0x9f43a548558942 0x2bc517857e8e97 0x379c2108478945f)) (q (w 0x182c07d44218afe 0x21425dbcac1124e 0x25444944bcd833e 0x1254339495184fa) (w 0xd3c3878633124a 0x117c3ce86f706ea 0x117c3b786110b76 0xc0c3258e3e8ce7)))) (q (q (q (w 0x47438d464b85fe 0x181c3714bcf822e 0x2f5622f87470ade 0x2024303834f0ce9) (w 0x2fb25f1c2010fea 0x2fa633a86130562 0x179c5ce82ab0c71 0x365c5f18be90bbe)) (q (w 0x193410085bb1b4a 0x1ffc3fa88091262 0x1e3c3b7853b0c4e 0x1eb43c0845f0f3a) (w 0xaac274864a8557 0x202422f876f0f3a 0x14ec31387ff0fea 0x2f8e53a88108557))) (q (q (w 0x1d0c0e4834f07b9 0x352c2de87ad0f02 0x1c9c22f878f0c9e 0x36946cb89d50ea6) (w 0xaac5f184db09d2 0x202463b853b0a7e 0x189c33487ff0fea 0x18e2155c8071022)) (q (w 0x352c2de8b9d055a 0x192c2f386270c9e 0x1e743c085e50e16 0x1eb43d586e30ede) (w 0x1ffc3fa880908be 0x1e3c29dc6271646 0x204427284e908be 0x1d6a29fc2ab100e))))) (q (q (q (q (w 0xaac29f845f17aa 0xaae4088627100e 0x72456b84751009 0x179c5ce86970eaa) (w 0x20243d586e30562 0x189c59187ff0fea 0x24c4328864d0402 0x19e40880670c4e)) (q (w 0xf34327836d0c29 0x1234649453f8b76 0x1dbc3c7853f0a76 0x19c268845f0f56) (w 0xaac40886270cd2 0x14cc29b870e80cf 0x16ec2de834f100a 0x1fd440486710eda))) (q (q (w 0x14cc5ce45378ffe 0x29d432682ff100a 0x14dc33a857b09a2 0x1e3c29487ff0fea) (w 0xaac033845f0f3a 0x1f4a033c8110c4e 0x15ea155c255152a 0x1ca229bc57d1bae)) (q (w 0x171a29dc15502a6 0xa1c3e6453f810e 0x26dc0ce80108b8f 0x262a0cec119023e) (w 0x18b45b34675933e 0xfbc3498af50ea6 0x37d446d43f187e2 0x1d6e04e8b808ea7)))) (q (q (q (w 0x177c2ea86190df5 0xd241ee868b0ec6 0x18641e782148c33 0x211430882f30816) (w 0x1c043458a0f12b2 0xd241ee84990d82 0x22d210ac5df01f6 0x1c8c2e8842f0bfe)) (q (w 0x10cc00a84ba9647 0x3241fb847f0d26 0x2c8c3118afb0a32 0xf2c1e885b711e6) (w 0x23ac45188430e1e 0x1d8c4a187350e46 0x126454e877f0d16 0x177c07d834907ba))) (q (q (w 0x1cac38c888f043a 0x2ebc2c1875e843b 0x1d8c306821d0712 0x177c3b380fb0d16) (w 0x210c14081b5111e 0x38f210ec8eb050a 0x279c10e8ad5045e 0x18643b380830536)) (q (w 0x228c421821504fa 0x1264360869f11d6 0x177c07d834907ba 0x28a207dc88f11ee) (w 0xbc414882d5170a 0xd2436086e501f6 0x30543e740fb911e 0x1fc210aca450292))))))) (q (q (q (q (q (w 0x244c0c3819b0212 0x62404e80990e52 0x5245228215050e 0x338a10ac88f064e) (w 0x32a453c854900ea 0x1d62a7857d16de 0x1c3a10ec39b16c9 0x28dc494852b0892)) (q (w 0x250c4bc844509ce 0x9dc1808bbc8523 0xc9e206893c84ef 0x1bf21c4c31105cd) (w 0x10ba1e5c22501fa 0x66409943f78a32 0xf741598c888267 0x3222159c767069e))) (q (q (w 0x29940c4434f8c8e 0x11fe13e894e8893 0x24b4682860915e1 0x59450d44e78d16) (w 0x17743bb416582ce 0x7c59b89990c42 0x18a43b7892d0fe6 0x24c422f868b0c4e)) (q (w 0x134425787e90b6a 0x1fac53f840509f2 0x160c27d87f109e6 0x1f842ff87ef0fda) (w 0x24c20b3c7e10bf6 0x1fac16487f30c4e 0x13cc27c84d10fe2 0xb262fc84fb0fda)))) (q (q (q (w 0xd041b0850b06f1 0x177439286850e02 0x1144043871d0862 0x311c3da450b84fa) (w 0x1f943f583ef0a16 0x1f643f784f31332 0x1fac0b382c90c02 0x112c5ab450b89f2)) (q (w 0x21417f83030a66 0x9f453a86e3108a 0x142c3f987e50bbe 0x1f7c3ea86010fb2) (w 0x13ec3f884d10fd2 0x59c3f58a7f080a 0x2d1a285c2c90fde 0x1f64043845104fe))) (q (q (w 0xb243f781670c02 0x1ed43f2850b0fba 0x1fac4cc8a7f15d6 0x2cec5a0454989f2) (w 0x2abc3e98b3f0f6a 0xfbc2a487f30bbe 0x1fac28587dd0fca 0x59e0b382c90fde)) (q (w 0x1fcc4cc85770af9 0x13e426889310c4e 0x1fb427d87f10fd6 0x33b42b2416782ce) (w 0x142e3c488168593 0x59c26486030e25 0x80c3ed81211a36 0x30540af89b68a93))))) (q (q (w 0x57c61645779a36 0x18364db81868c13 0x18662a482cd0c12 0xbbc4d1820b15ed) (w 0x5744c3820b977a 0x18244db861902ae 0xb342bb87b5050e 0x9f410545498a92)) (w 0x15de1778cca8417 0x15243ec820b1c2a 0x26dc0ab898702ba 0x105c9b7030e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,10847144907794660253719),(15,59485062437019639940397353020015870024),(17,14362787926),(22,68915671629080378624761991),(25,544999332492271641),(26,30226724568579882954801181),(27,126458401448087),(28,10537255051),(34,114910240563337),(51,136349911851036),(52,16616688715103144019930474951534026758),(53,1121499123834839191),(54,14362001441),(58,76473192193796214086672529),(63,62871669594184056575180936),(65,1425454),(66,486447589735653418),(72,1117019163707097185),(84,8633923006042299809964),(85,1103501218134016168),(87,16711983320),(88,66498631664601462463430801),(91,579418808948415062281202778248),(96,76473745632147224539922617),(102,14362820694),(103,24830951459),(106,104580717400733504317603866),(112,1053968764427231282),(114,13893197963),(115,85772108693537),(118,9335043392731394293913),(121,63173790476715710720688274),(123,2434136767347830231678982132613144),(125,9150639005135713271863),(126,1139534413333717165),(131,136355080052904),(133,8486326506313602572320),(137,824256599686324359),(146,91282533294879697443012622),(152,100953940049993599566864398),(153,53332421509149),(165,65289816507438526236926088),(173,9150593980134220038176),(178,14020088512495348850715),(179,1013429227599626264),(185,66800826086393288456257672),(189,544757696146978173362172469387),(191,68010047157495888950247560),(193,123314123386405015691821122),(206,7932780074412939157537),(209,80273610948643),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(222,1139547053219913757),(228,194620672491619),(237,10846928735012546469894),(238,1116995522328051832),(239,11437526291494759424041),(240,481935743771074586),(241,792729753094529159),(247,247615513981987629636415406086),(248,1035923583082487942),(249,55919534564749182701256838),(254,1139547609419407541),(255,3948067152569081397327),(257,14429937811),(261,8302003209903721758744),(262,15638143161),(266,9150639005135377096731),(270,127558851551271),(271,10994520702001000833034),(272,1228827),(273,10994736881380184383498),(279,15052993570294656000066),(281,1053944579064430763),(282,1053937981860438154),(288,11585037196439035723823),(289,564566249851293671611146838159),(291,8117274542246364078220),(292,9335174021313803460781),(293,95667175784480),(294,1117015862554853409),(297,12618392649933865271318),(298,702645112874147868),(301,7870322672225898957079418149060642),(305,411078048925822023393198867443441444667426),(308,2211047596191724694479830755115018),(309,11437373171306787553299),(315,25841274978329),(316,1657391190573965353),(321,1441218403963764753),(326,101716705263788),(328,1010189298781438891347935494169),(332,13651072556336153288754),(337,968375087236817043),(338,76473192009125538680750227),(339,100067639189650),(340,102266662445202),(341,113644783112542010760421404),(345,1012672735015357640706493792288),(347,126034796609696959604080660),(348,837770147146154130),(349,139102986346675),(350,116560246309013),(353,972877035583225992),(356,481935193277063238),(366,1139547610023633080),(367,11142189231282564972561),(370,1121499123901980838),(372,1139536065151565969),(380,481918149437308975),(388,100617461899411),(390,1121499123834757255),(393,9187577554574280925337),(395,136904567079064),(397,9335079445721964486801),(398,116010692018355),(399,1116993322700849286),(402,563003285104230429),(403,2515288693821595278891962281033762),(404,916185040805901156987932467227),(407,32989308600346),(421,113809789468807),(422,1657393389530521617),(423,544999883388977184),(427,2515266397298923014271456770277404),(430,123159127916625),(433,1139514620849135674),(434,86321730297995),(436,76170001332538897415151752),(446,4612167954170420371473),(452,1121496924475826326),(453,14794739153262386675778),(464,465523393786755840861655188370248951742470),(469,12027664488512367419398),(470,846849518089044367295929499720),(471,61479310120979048118855463603131711554),(472,123616354679162591376637986),(473,14430101639),(474,616564265785070719723181252782),(475,1630361895557537869),(476,65289816381322892860866696),(477,837755302798901281),(479,702640715096104976),(485,1139534413333651629),(489,58830449360938),(491,1612345298024603689),(492,1121514518809747640),(493,32040297801453765893636102),(494,68727262240828),(497,1504245710948802574),(502,297137347494756763937762803746),(504,1393935426731063538870501657262182734351187974),(507,100948737442092447257190470),(508,1360165705768886310),(510,8486511180284925698087),(511,128656887890123),(515,1008892088638775320),(516,55497419007054343473973257905663180870),(520,1032474637155697984122497769489),(521,106394769969700992501547040),(522,121509860958346),(528,8412728721887192031373),(532,1139547610225058000),(535,1504246261309063238),(536,1504246261309063182),(537,1504246261309030414),(538,1504245711217672206),(539,544756791260407893512422555788),(540,1026944424595751069),(541,4026794001),(546,12986944727088460570656),(548,56826155056903920744022155),(554,1008892086827352125),(559,413),(560,1026937277300465809),(562,76473745623141674552754376),(568,828762948495360138),(572,1026944424662892697),(575,1360145915297783822),(577,8486475167988299972808),(583,8486470661086043586694),(594,104581381609634144050708506),(596,56628540203022),(597,8154433775209471484040),(598,52174349017582079009859655311515041832),(603,1540279456911474758),(604,1540279456911474710),(605,1540279456911376406),(606,1540278906820018198),(608,846779544618819726),(610,12618608822715979259926),(615,9150512885652569948192),(627,4021872149856814186534),(629,32438814507037),(631,9298280535913015992470),(634,1121521666105204940),(642,9335065929974877135021),(644,1121521666105114777),(645,122115158930204422782484562),(648,118761685377159),(650,9150598488137800417432),(651,9150593986187239162008),(653,1008919575892967457),(654,1116992773615460380),(656,1558296054712647754),(657,1558296054712647706),(658,1558296054712582170),(659,1558295504352788506),(666,12683960352),(667,1026944424864243865),(669,1116979029653635192),(670,32438814482449),(671,100949253950924861789822993),(672,31133049948876931300974609),(673,4612231004015582208029),(674,2515266406971510306941989988876316),(680,1139536064882999453),(685,123155772538913),(686,100949106403997718168330257),(687,12987052816778052313120),(688,12618608887587232473110),(689,1053965467771551777),(690,12322906976431257542726),(692,950361788238839958),(695,1585320401323098192),(696,12987052816778924843040),(697,1585320401323032608),(698,1585320401054597152),(699,12415524896),(706,1917155),(707,1884387),(708,122408203798455938494070850),(714,111229477380744087111409767),(719,15101263965),(725,68723436421137),(735,13282196222757367775272),(737,1139534414541709485),(738,1062978719843696715),(739,128652524994609),(740,1053968769124950074),(742,85772108251169),(756,12550643862),(757,13208413751161735798863),(760,129206643695786),(761,1067481768238997686),(762,247614305056154502556540813318),(763,138554371571884),(774,118207835881496),(779,819741453911638070),(791,1053965468308422689),(792,84672664125494),(796,67133518578305132504567109716080394274),(798,1139547610627408053),(799,136355885252788),(800,563008783803605040),(805,4237642504136567911243672469065987765041569826),(810,1053968768856514614),(811,463920795304517711),(813,206716307021912),(819,139103322112205),(822,931042135330241523769212862512),(825,20771641873126626801578155610669908002),(826,76167713706561581011558432),(831,1135035757279961163),(835,6936818045462168944774),(837,424),(838,14351864145614343323654),(839,1139534415615557660),(840,14315123789751604543522),(841,14942159955973048975366),(842,626468388938715869480406302854),(843,15089887040847405711394),(844,7785300018),(845,14832787602),(846,1121530463070650568),(847,3547451),(848,1585320401322639377),(849,1139536065151049873),(851,3318031),(853,11142297321521979711530),(854,544988887064903712),(856,6715177846115918069792),(857,100954604150800157634428942),(858,202317388120111),(860,14499591230488700059682),(861,14647165183078376472610),(862,14794739135668052885538),(863,14499591248083033849922),(864,432),(865,11745312907),(866,10884029392041627942946),(868,114860719424487787185266717),(869,1585320401054588960),(872,138553499295945),(873,1026944424327389391),(874,123708548259985),(875,14429839495),(876,3547439),(877,116010826260627),(878,123155504037921),(879,8264798946442770391065),(880,64080595611957619311370374),(882,3547447),(883,614054529363309102598229131288),(884,3350841),(885,188030850195478),(886,3416379),(887,8633783371911648034922),(888,9298212941231439978587),(889,1135020366264647741),(890,80273610948675),(892,4612167954169078341664),(893,68723436568618),(894,1139513522277163178),(896,3547457),(897,3187015),(898,1116994974383554617),(899,14647165200672710262850),(900,91277847448039477437923375),(901,14942313105852063088706),(902,80273610948709),(903,15052993570294320398402),(904,1035908187906162790),(906,118761685926041),(907,111230326025534421112111152),(909,702641815480746012),(911,1058448728984338571),(912,3481935),(913,3514703),(915,3187027),(916,1116972981198831736),(918,1950160347436867622),(919,13872496542763082063959),(920,3449175),(921,70728875868538639284846730),(922,3514711),(924,9335174024060367970472),(925,118209782194321),(926,927827290380279867),(927,8634004010904221769771),(928,3514715),(929,111838108835818465202454612),(930,1053922586415644778),(933,3837359664879322390560),(934,32439284351002),(936,13892796561),(937,8486511163792654278743),(939,113256207958097),(940,3449191),(941,12282355847),(944,3416427),(945,3481963),(946,1116946039942357079),(947,1842027226665984034),(950,563016481660305512),(952,1666400589724663858),(953,13892788359),(954,1121521666642018461),(956,309517956149306867213540851746),(957,199027308986435),(958,463918595676708878),(960,3449203),(961,100616790794378),(962,1121521666642116753),(965,139100771664029),(966,1026919683100868776),(968,5387097863744825597977),(969,163425616307353245215308726278),(970,1441184320109936669),(971,13356005718149586182223),(972,842258351462817825),(973,481935743771099215),(975,13577857559734986276943),(976,7896026202252887867535),(977,846779546498138282),(978,136904768422005),(979,76473745636648624875774153),(980,16980074653),(981,68727597662268),(982,420),(983,9335110972568892022937),(984,14429692051),(985,4026916896),(988,8486470661088258408595),(989,1013429227600052344),(1003,684627416971264024),(1019,8633918497494601515146),(1020,8486470650642897944723),(1034,1139547610225057999),(1035,112443752373287389384835154),(1037,6899902018972895789110),(1039,837749804301860922),(1041,1053958323832209555),(1043,927821796849270862),(1045,139100771729565),(1047,80273610948698),(1049,1008886590141939808),(1051,936862535235256395),(1052,7822338331537795268742),(1054,1121521666641600657),(1056,9187505493132019638479),(1060,1135006073687965820),(1062,1139544861915447469),(1064,824243954093621272),(1065,139103322112157),(1066,959382729375531144),(1068,126456119541907),(1069,13577731479838690967606),(1070,9298280535915499290824),(1071,7383589410300383433029353218596896),(1072,1657391190238683153),(1073,123708951314577),(1077,129205234262155),(1088,9150593984536695742522),(1099,27203930336646697224339496),(1118,24832032869),(1121,109417084888105861599985738),(1125,916146359717779701518425276432),(1138,123709555286161),(1150,1008901983707070513),(1151,13429788191944845393964),(1152,11678122033),(1153,1139547610359202005),(1154,196819561537603),(1155,196819561537571),(1156,125359158403281),(1157,111834272426525270594928690),(1158,95667175751712),(1159,1117019166458323040),(1160,13355924651156800397354),(1161,4026925088),(1162,14020088496555785945139),(1163,3449209),(1164,79170877267997),(1165,1026940026482163865),(1166,3383599),(1167,1035928528602734689),(1168,85768417263649),(1169,1121523315305160857),(1170,66528238829624),(1171,53332488618016),(1172,53332220182560),(1173,30789479956497),(1174,3481959),(1175,58830784872486),(1176,66528238952536),(1177,100615380738099),(1178,9335079445721964552407),(1179,626472924513693461712236642456),(1180,57179906629649),(1181,66527366348848),(1183,37782879826509344557883406),(1184,175925618925600),(1185,428),(1186,15975555966604409176111),(1187,100617260548135),(1188,15828342356412694454294),(1189,1585320401054146577),(1190,6641602578040591900730),(1191,11142315338119512449038),(1192,544988886594871328),(1193,15200662105623265411104),(1194,118209782169742),(1195,1396182408629731366),(1196,1441220604195176496),(1197,118211527385238),(1198,139104596893867),(1199,2176968032515577323546),(1200,1121523864993988761),(1201,123709018415257),(1202,14429667481),(1203,14429659278),(1204,544988887131815968),(1205,84672663699510),(1206,13892968602),(1207,963850593868234838),(1208,32989308706842),(1209,6715258910908740976686),(1210,8265118744350733107257),(1211,968384431072116872),(1212,3514721),(1213,3579082724899838877728),(1214,9187577554574884929689),(1215,24181431311148993462222865),(1216,3449143),(1217,11807033199947459985440),(1218,175925887434799),(1219,968376734692081697),(1220,4612167954170353262609),(1221,1134987379708313724),(1222,837755852756664378),(1223,824256598410469415),(1224,9298167921727169224736),(1225,1441220603389673501),(1226,837770698043064486),(1227,1139536065151492249),(1228,1139536065151606984),(1229,6936818045460759527558),(1230,1135033558055452728),(1231,68723436544032),(1232,1053968771675086944),(1233,136351656902713),(1234,837768498281513018),(1235,3481903),(1236,1026919682631098536),(1237,138554371711148),(1238,102814740168732),(1239,8486322008206566809616),(1240,118210050629785),(1241,1139547609419391129),(1242,123709488234649),(1243,118207634554904),(1244,16980418780),(1245,819735405792378934),(1246,96217603448967),(1247,463901001410535438),(1248,1657393389530382383),(1249,1040432131183337622),(1250,1396148323769171990),(1251,9150593984536427307062),(1252,3416445),(1253,1117015865104793657),(1254,13892796555),(1255,13893066891),(1256,12618036867212570648598),(1257,963869287847886934),(1258,14315123807345938333762),(1259,16980418748),(1260,10336018579),(1261,12550611091),(1262,824241204979908742),(1263,102814740168794),(1264,96217603424395),(1265,916151798998420677817390448690),(1266,1695790),(1268,53332220174368),(1269,3383631),(1270,2892111),(1271,5792962266562240233496),(1272,100617260679225),(1273,126450683011155),(1274,138550948626493),(1275,68722698223645),(1276,1035930179346415677),(1277,1121523865060548665),(1278,1135035759427665981),(1279,1612355193964904486),(1280,12282183827),(1281,129205167079563),(1282,108208011494538642077728847),(1283,972895731307430035),(1284,9039742366815723110542),(1285,16711983288),(1286,1135035763991093344),(1287,3481969),(1288,9335169522660099391660),(1289,138553498763357),(1290,138554371612844),(1291,8486497688185728516296),(1292,136351858475181),(1293,1711436585998450748),(1294,14429577351),(1295,1035927975893524519),(1296,58830784905258),(1297,1121523865061097589),(1298,66527433523256),(1299,69520097640890996886749318),(1300,32989308665882),(1301,1008919576698273825),(1302,1540281106246066198),(1303,9187491977385200500881),(1304,1116992772810154000),(1305,2170465435547780508135207559380998),(1306,50583642456090),(1307,53332488683552),(1308,1585320401054203921),(1309,1117021357562339383),(1310,828762946816860199),(1311,166029410222094),(1312,1396148323836420118),(1313,96723215973965194959642656),(1315,1139547061006074073),(1316,13208332681418425950255),(1317,13892763783),(1318,96723216208173269390852128),(1319,1032518465439075042392178876442),(1320,1666385743700254775),(1321,11476877451),(1322,136355885293748),(1323,1657384043010449455),(1324,1540314091594899538),(1325,11745280135),(1326,2089335797133173826439968242941962),(1327,96217066496016),(1328,1932092624492707862),(1329,1711436585058926652),(1331,8486470663288824971407),(1332,8486470663288824971398),(1333,100953792403944933616640014),(1334,14429905050),(1335,8486326530506415587462),(1336,968365739173101703),(1337,102816283967549),(1338,68727597629496),(1339,123709555384531),(1341,481918149437284378),(1342,8154397743114857177230),(1343,1026944424662982860),(1344,10067550355),(1345,1121521666642092236),(1346,1026944424528707788),(1347,30790016974870),(1348,11745304711),(1349,129758144315562),(1350,747783489994383614051980009510),(1351,134702389682322),(1352,12349530259),(1353,100616455241875),(1354,13872514559909296537625),(1355,1134986277444886544),(1356,9298280535913015877799),(1357,136903694032953),(1358,416),(1359,1008908581313396769),(1360,1116994972370288697),(1361,8296332496021207130562548075782162),(1362,515043508832489561450664263814),(1363,14228807835),(1364,113648177664786774172270688),(1365,1135044010866049236),(1366,10335953035),(1368,1504253408134668358),(1369,11806479223651947700256),(1370,614087780320919616370755624992),(1371,118210788769938),(1372,118209245290641),(1373,1761415),(1374,15101264077),(1375,1117016417008984216),(1376,68723436552224),(1377,819708464736944157),(1378,130872972157180921396854798),(1379,1135020362305347662),(1380,15101296841),(1381,12282175630),(1382,119311374639250),(1383,1139544860908806301),(1384,9298275974030614200352),(1385,4026990640),(1386,68726658236496),(1387,7785431122),(1388,12618036865563303231567),(1389,53330005327897),(1390,86321730314382),(1391,827014676003959742973000204302),(1392,9298185957573605425297),(1393,13624287371),(1394,118211594494102),(1395,534854176828936406932898627730),(1396,846820506821127387566534443087),(1397,123709823754385),(1398,66524144861216),(1399,68726658187306),(1400,26391433527334),(1401,1540281106246066246),(1402,2028466290842674116885172300431366),(1403,1121520016703504534),(1404,1441220603993653277),(1405,1630371791766306890),(1406,842273747645841542),(1407,53198934853679317580349574),(1408,13892763793),(1409,84672462856331),(1410,842269349062525062),(1411,1657384043480358991),(1412,13208332681419164295238),(1413,138555176919241),(1414,436899196801646618),(1415,563003285641101341),(1416,53332488683599),(1417,563003285842886688),(1418,123155772473377),(1419,1139544861848600780),(1420,66524144853024),(1421,7969682573058819367047),(1422,13355924648406880313355),(1423,118209782366265),(1424,66527366414392),(1426,74961886975982336117243960),(1427,68727597785148),(1428,15101296721),(1429,8486475169637500305608),(1430,972895730905047175),(1431,9335043388333347782801),(1432,83016886444082),(1433,1121520017039089872),(1434,69520097645399546329940136),(1435,1612355193965133894),(1436,61146921947822517541241761887934545954),(1438,2150183023526277184971203076702218),(1439,1026944424528289937),(1440,1892398),(1441,57128644878783260614418486),(1442,614085967264501865862003212471),(1443,264946674421302480245042307086),(1444,1040432681274531983),(1445,819741454247182390),(1446,15101239504),(1447,972895731307700371),(1448,12322888965331752706122),(1449,1040450275608510671),(1450,1855536377958367264),(1452,1441182120482701337),(1453,2535548817784198423396314847182882),(1454,1049465171444301974),(1455,1121530462734835865),(1456,36573806464478870050832398),(1457,14429593735),(1460,297137347494716231541116469282),(1461,8117522241875204046988),(1462,71946493676244855658828510660783128590),(1464,1053937981860438159),(1465,123616539322239865447612450),(1466,4624906904185382819165433150668936),(1467,118761684885575),(1468,16617195862012337906097615151594356742),(1469,203426093613138),(1470,1441220604195110944),(1471,7600743172038122463310),(1473,1261591),(1474,221207),(1475,112443752373287389384572978),(1476,4624936612328326437093035213947016),(1477,8302030241399103266870),(1478,83568923975735),(1479,468418345470124064),(1480,381),(1481,837770147750133895),(1482,3959660561),(1483,66498742345067553988214924),(1484,14228807831),(1485,14363025559),(1487,972895730301067417),(1488,321),(1489,990878239617589387),(1490,7261672134656253607546755973046351),(1491,481917599077490714),(1492,222108463186019),(1493,500916249595990120877827675837286534676546),(1494,118207567044679),(1495,1630361895557636173),(1496,1711436585998573660),(1497,76473192009122789901680778),(1498,1040450275608289415),(1499,563003285909757984),(1500,202317387915281),(1501,842273197286178962),(1502,3758489632),(1503,1058449279075721355),(1504,101167351947411),(1505,16617195862012337906097615703833329682),(1506,202317387923503),(1507,1116992771535577142),(1508,1657393389329047629),(1509,14430118089),(1510,6752206471939576045596),(1511,824244503850336284),(1512,203426094538802),(1513,127008090284167),(1515,11142527033691016134703),(1516,127006076756103),(1517,810742502202146832),(1518,12987070831177098764368),(1519,1441220608355901472),(1520,1441220604195176480),(1522,1139539913106481325),(1523,1139547609687875765),(1525,247605539200129040543652315146),(1527,968376736504135827),(1529,1026944424931295389),(1530,1121523865061089449),(1532,1441184319908610073),(1533,102816485294234),(1534,819754099772031030),(1535,1666400589724794962),(1536,66498447057536491931697290),(1537,113812004118673),(1538,12550643854),(1539,37782879876060487411433486),(1540,842273196279382070),(1541,123709823770769),(1542,990894734506696851),(1543,50583642497050),(1544,103366643761299),(1545,837748699420827695),(1546,11745312913),(1547,12617998490),(1548,1950085030084952078),(1550,6899906535768877908119),(1552,8265109701964690702432),(1553,13651113082135461191735),(1554,98416425255046),(1555,788223404419432497),(1556,3367548648892260790728930442054176270729756678),(1557,15369437304),(1558,842273197621723275),(1559,118207634554970),(1560,1558295504688332826),(1561,1396148323836420134),(1562,83569394008097),(1564,29922832695026112912244742),(1565,1360182748199043086),(1568,69520097640890996886749327),(1569,1139513521673158810),(1570,100615448510550),(1571,1026944424864284817),(1572,963870386017198219),(1573,824243403734728790),(1574,1040432681274458250),(1576,1925166),(1579,1026944424595808413),(1580,503638508511075218679651362702857299361826),(1582,12282183833),(1583,1228815),(1584,12282388627),(1585,139103322177693),(1587,75264635318065312367788238),(1589,1139544861848338604),(1592,127558852591782),(1593,127006881923177),(1594,117570471080877648846643206),(1596,1008891537675518010),(1598,14429905038),(1599,8486430116046624153744),(1600,9335079424828693086347),(1601,1558296054712688666),(1602,1013422628717961364),(1603,968374534997622918),(1604,4026990624),(1605,968374534997680271),(1606,138548934877277),(1607,102266863665287),(1609,1135030815652741276),(1610,56826413423925238221193367),(1612,2028466291749516073564784185065478),(1613,1139513522210095274),(1614,30789479899153),(1615,995390085313699978),(1616,7896026203352466604166),(1617,138553297805468),(1618,138553566240924),(1619,15100256345),(1620,1026944424327389329),(1621,1121530463070388391),(1622,1585320401323024416),(1623,1657391190574424112),(1625,7969898747490334834833),(1626,481935193277063182),(1627,1139547610761617589),(1628,231453774987314),(1629,12765628834750780792858),(1630,6979977264),(1634,1932092074401251350),(1635,9150548933144977547322),(1636,9150548930945954291766),(1637,3758481440),(1638,828762946549137542),(1639,1117015863091470423),(1640,1117015867252736089),(1641,12282282131),(1642,837770698043023529),(1643,117112015798416),(1645,7896134288640320413774),(1646,8597218685024632193230),(1647,8634085116382599127127),(1648,16443400338),(1650,557138306461838821665126088838),(1652,968376736503939206),(1653,8560298174177856389209),(1654,335),(1657,927841585306673206),(1659,84122774093878),(1660,14832787611),(1661,10268844167),(1663,1135007169776623670),(1664,108202698242195238399959087),(1666,1612347497450889254),(1667,13872496536165609562167),(1668,1121521666642018508),(1669,995412625906122888),(1670,114912791191690),(1672,9298194954321929101383),(1673,12282208403),(1674,702640713217318928),(1676,11745337483),(1677,11745280145),(1679,1040433780853498025),(1680,936828446616674440),(1682,74961665921321318558793817),(1683,837770147146121351),(1684,100615649910926),(1685,12618581870388051640342),(1686,1914089222441812010),(1689,103366643605651),(1692,8412728729038313152669),(1694,9298276004824792498293),(1695,465521978879489530049099808910),(1696,8412557571359201657000),(1697,1026919682631073959),(1701,1693419988130259000),(1702,13208332681419566997542),(1703,6899906541816393212043),(1706,101167351849095),(1707,136903225057464),(1709,69823878640316744065187990),(1711,136904298914000),(1712,810742502202212376),(1714,1053941280395296874),(1715,84672462856327),(1716,927840490828922958),(1717,8486430115490425069607),(1719,126451018653786),(1720,1008919573410086987),(1721,8633913996085943459883),(1722,8264843986837359870045),(1723,1008905284121591904),(1724,47153494062834282639663137),(1725,564555065922452715531917860897),(1727,84672664182919),(1728,1035926881885814886),(1729,114857251076358489888112700),(1730,9150620988537844391975),(1731,175925887361056),(1734,166029410254886),(1735,136904298659993),(1737,96723363782084074471358512),(1741,1117005969499996217),(1742,792729753094307879),(1745,9150404814659709632569),(1746,123315045737123898500644930),(1748,940945655644524568167362011184),(1749,10537345171),(1750,411078048925814595148352666896638757109794),(1752,810742502202245148),(1753,10537279627),(1758,123709555335313),(1761,1026944424595398801),(1763,927827291655487521),(1764,202317119479825),(1765,13651032017342168522807),(1766,86321931640974),(1767,122407096840672632358789126),(1770,13208350699117684908079),(1773,2028481146123219314910669719347234),(1775,113648177664765879021682744),(1777,9150639005135377129515),(1778,626472923775778648473661251736),(1779,1026944424863801489),(1781,9150422813660022513722),(1784,9298122867041077305433),(1787,927820694115704847),(1788,1135035762783133774),(1792,69521167673662056447795350),(1795,1040450275608486038),(1798,1035937327380496551),(1800,8634085150470546735193),(1801,13892821131),(1802,14429913271),(1803,12282110087),(1804,118209782104209),(1806,10537320587),(1807,827018908129880225243969806383),(1808,113809789468811),(1812,127005942538378),(1813,8264848490437457002592),(1814,74961702814823761507975312),(1815,13893034119),(1816,837755300987248698),(1819,8486466127797655748697),(1824,1040449725516800150),(1825,1116958684795871261),(1829,12322888965331752706062),(1832,5608467799828595679289),(1834,788210208736026657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521636 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61c02e81211775 0x57c00585498312 0xd1c4b8420b8416 0x6240a481550fa6) (w 0x31f410587dd0fb6 0x2d1c2fc87ee8c13 0x1f6c4df87ed0fca 0x1f64480845114da)) (q (w 0x26402d87b50fc2 0x1824040808f0136 0x1834105c20b0fba 0x1f5c06e84c88c13) (w 0x82c4db818a8c1b 0x1864288860c8c33 0x59c10589b70c12 0x144614387b48417))) (q (q (w 0x2bc2304c5830f2d 0x10ca197c32f06e2 0x148457a808b074a 0x13642b684d30ad6) (w 0x14ac29689d48adb 0xfde1fb856e8c1b 0x2d8c6d987b10fad 0x101c23b87e30adf)) (q (w 0x5ec5d146198dba 0x385c68989ee82f7 0x1d042b684b88c43 0x250c05f87230e6a) (w 0x1f8c07a80930fae 0x1f542b781870312 0x36cc60a87d90fd2 0x62c52c87e28adb)))) (q (q (q (w 0x28d439a856b0ade 0x54c3eb80931286 0x18642b6814902aa 0x15b636e87e7080e) (w 0x1f643f6827d0e11 0x17ec30185ff0fde 0x1b643a88157153e 0x1f6c2b687e10d82)) (q (w 0x101e36e84070c42 0xa6c61982610655 0x15b61b8837304c3 0x25fa30cc4070fc9) (w 0x1f1c45588fd1ae2 0x1886041835d11ba 0x22aa371c10d01e5 0x236c43787c70a82))) (q (q (w 0x31aa2a0c35d10ae 0xafe0548a11057e 0x11dc3f284e311a5 0x63225dc4bb097a) (w 0xe6c41b471394ce 0x1c7651688d28e33 0xc6e214831b0f09 0x293a392ca170af5)) (q (w 0x28b4011472b8a52 0x15623afc4d109f6 0x2b846058395072e 0x23dc65a88d28ab3) (w 0x1e6c3358ad68eef 0xfbc34587630ba6 0x1c1c58482c88cd7 0x87c3c986cd074e))))) (q (q (q (q (w 0x1eb43ac83ef07a6 0x2042288776843f 0x1f3c2fe80a1116a 0x327c60640a1812a) (w 0x5641ac80eb02ea 0x1e7448a40eb8386 0x56622f8a29146a 0x112c30a83731449)) (q (w 0xd6622f876f0b76 0xbfc18187791b51 0xe9e387876706ea 0x2244446864110fd) (w 0x11dc3138ad68d9b 0xa6c17884ac8e0f 0x21c6b541fb83f6 0x240461d44ad935e))) (q (q (w 0x16fc11e86aa8eef 0xf44385875d036a 0x269c5e28615081e 0x23ac4518843141e) (w 0x16b4332423d84fa 0x35c0688142881f 0xb6e0fe82a905b6 0xbaa2d6c90f1b91)) (q (w 0x264419811704de 0x45c0c5426f813a 0x1d761438bbc8b7f 0xc4436e82ef0f8e) (w 0x9be2df809504de 0x61c04b81531629 0x390c46f45bf8316 0x1e166b888c28eff)))) (q (q (q (w 0x7823c9c52f124d 0x64464441e18a72 0x4844db8c0905ea 0xd0430189ad091e) (w 0x180436b815d02be 0x57458281b10672 0x2eea3cbc15f0dae 0x1b5c1668797035e)) (q (w 0xbd464447d98406 0x211664389ba906f 0x1f6636b87d90406 0x1e5e3ec87970d85) (w 0x3614582890019 0x2ef2144c15513c1 0xa6c543428b9346 0x1a2c2c18d2c8fb3))) (q (q (w 0x230e45888b310af 0x1d8c0428d6f0ba9 0x1d9446440858d16 0x1d9636c86c08bab) (w 0x23f6407892f1019 0x2456446892f1115 0xa5c12082b50d31 0x3412120c6c10d3e)) (q (w 0xfb430842b58b6a 0x6fc39c43ed8c26 0x222c6ea88648e73 0x115c6ed493d911a) (w 0x26be2948a3692ff 0x35dc203c19f080d 0x279e5b1883293c3 0x2e1a4f7cb631c55)))))) (q (q (q (q (q (w 0x27a443f4a178f0e 0xa6c5d34a45910a 0x185e67b8616949f 0x28da265ccf90995) (w 0x268c53a4a598326 0xda532c87910f6 0xde0c08a7d0bfe 0x13ec3ed8a5910dd)) (q (w 0x1fec26885290a06 0x21bc26889ae94b3 0x21bc0cc8873126a 0x1eaa4d7c873126a) (w 0x26bc43d8a6786aa 0x1fec2948a5910f2 0x268c27e886e935f 0x1fec2688a75161e))) (q (q (w 0x2b0c51b4a5990f2 0x2abe3fd8a7989a2 0x1ef45b18c0912c9 0x2abc0c981970fb6) (w 0x2bac3de4aaf8ff6 0x32d443b4ac3831e 0x110c4dd881b0e3e 0x15f4101808110da)) (q (w 0x21bc55d8c090312 0x29e240dc9af155e 0x32224d7c7fb0332 0x13f410589a31586) (w 0x26bc43784fb0a96 0x206c43287fb068e 0x6646444a7990f6 0x13d448d886f1346)))) (q (q (q (w 0x1fec1a3887314fe 0x2c3a40dc81b10ca 0x29e43fd84d10332 0x64452c4aaf9036) (w 0x21bc27d84fd0416 0x1fec40d8a79155e 0x145e1c685169037 0x1f6c52cc6a30f79)) (q (w 0x29e64398191032a 0x2ee4557c5ff10d1 0x291c2ee82870e2e 0x143435189990f7a) (w 0x117c3b788730a1e 0x2b864d7886f1587 0x117c37b82871305 0xfb451088769613))) (q (q (w 0x17742f6820f009e 0x29c34287a30d26 0xd041a88069036a 0x2ef448982fd025a) (w 0x2f9c5fe81f5050e 0x190c541854b0b86 0x219c40c88711612 0x117c3b786a910e6)) (q (w 0x21bc579801d14f2 0x1f6c07c87fb135e 0x250c39a8a2d15c2 0x206c01184d110da) (w 0x4a4034816a814f 0x5343ca8bf90602 0x21c40538865068e 0x1adc37b88671032))))) (q (q (q (q (w 0x2bcc00e8a7908be 0x3e43fd89af10de 0x1cd45168ae10fb6 0x8c268886d1286) (w 0xd1c3d940699036 0x61c0498c08814f 0x20c05388650316 0x3d403487bd1a36)) (q (w 0x250c39a8a2d14f2 0x21bc436802309a2 0x1a63fd881b135e 0x250c39a84d104a5) (w 0x303a094c81b0046 0x21b429c812d8442 0x21ec3fd812901ea 0x4a640d802300d2))) (q (q (w 0x1abc29085330715 0x74061810507e2 0x11dc5168af30ee2 0x49c433881910e2) (w 0x11e420284fd0046 0x1e044a187410e6a 0x2fcc29b88690f5a 0x19342dd89310a1a)) (q (w 0x1e3c561887b178e 0x21cc09484d108be 0x416436850f10f2 0x49e1cc841d16d5) (w 0x95c02b80ad00f9 0x1f60bb8179030a 0x30c45bc8a4b10d1 0x3e403e81491696)))) (q (q (q (w 0x12dc25c801d01ea 0x250c23b87350e82 0x123427984a70046 0x134440c88710726) (w 0x15f4082886d0fb6 0x1cc43d6401d8252 0x8c0b5ca2d00fb 0x21d20bbc0f5023e)) (q (w 0x8c32b8cbd18e6 0xac041827f143a 0x110c0c5809d0052 0x1b4c4348c470f7a) (w 0x2d2c0bb857d003a 0x1344094887310da 0x2b242be801d024e 0x76082812910e6))) (q (q (w 0x24242a7877514c9 0x13444398105003a 0xec41bc401d8252 0xae22b897f0e1e) (w 0x1c3c1a28b731779 0x18a4315834f0c8e 0x131c06983b8820b 0x151c1ea83e112ee)) (q (w 0x4444848c631332 0xf54265896a81a7 0x4444398909095e 0x1fec0c9886e824f) (w 0x5de43985511332 0x63c3de806911c9 0x67c437854f0ff6 0x21ba0bbc7db02ee))))))) (q (q (q (q (q (q (w 0x21cc0cc819514b2 0x21ba0c7c17702f3 0x63c3fd854f0342 0x32cc07489ba84a7) (w 0x36cc67b425786ca 0x21cc2a8825704ff 0x4340b78cb284af 0x21cc2a882571afe)) (q (w 0x35fc049817284af 0x2d40378cf682e7 0x23c31842fd830a 0x24240b98b4b05fa) (w 0x21cc2a8804104ae 0x63c3fd82530f7a 0x91c4dd404182ee 0x2b404780931696))) (q (q (w 0x33ec5a540ad8312 0x2aa056c0ad02e7 0x2c6c09f8683040e 0x2d2c0b6817119ee) (w 0x2ec05a82fd00de 0x24c30b40ab815a 0x2ff2055c0ab011e 0xfc5a58b2f01da)) (q (w 0x104055c0ab0076 0x2b40bc87fa815b 0x21bc03482e8815b 0x1f6c43987fb0326) (w 0x7463140bb815a 0x1f6c0cf816d90de 0x5b2056c0bb015a 0x2ee05687bd0342)))) (q (q (q (w 0x65c43780690af5 0x2b43de80bb0ff6 0x9cc1ba40418082 0x108422f8b890dee) (w 0x242409c813b027a 0x1a617788731bce 0xd54177827315a5 0x2b63fd804110f6)) (q (w 0x23c05980591559 0x324c6f38d0b19ee 0x6443ed887300d2 0x1ef4020887b06aa) (w 0x1fec0cc886f032a 0x52460740ad815a 0x1c540c280230177 0x2b401f8045026e))) (q (q (w 0x1a42bf8c93093a 0x21b46f3852906aa 0x1040c887db10f6 0x66443781950f7a) (w 0x622034c8730ff6 0x1c5402280230176 0x14a4251849d169a 0x664437886d1bce)) (q (w 0x6543de803f10e6 0x2b63fd81910fb6 0x21bc056801d1925 0x2b602087fb0332) (w 0x33dc4dd8a81027d 0x6443ed808f0126 0x1a43fd81950f7a 0x12ac6544137815a))))) (q (q (q (q (w 0x108405a416d9212 0x1a4056813702da 0x21bc3ed87bd1bce 0x1fec0cc8191032a) (w 0x33dc09f406990e6 0x1a40b98188815b 0x23c04989ba826f 0x4dc0b8c0e902db)) (q (w 0x4dc04780ac82e7 0x2b6034813702e2 0xda20b8c28d0165 0x6140ba82430582) (w 0x4ec09c85e902a6 0x2b4034804110e6 0x242412880b082eb 0x5b405980b502e2))) (q (q (w 0x1a443981751a36 0x2c6056813b0272 0x21e4492804119fd 0x21cc05880770a12) (w 0x2b426882ef00d2 0x2c613f8068815b 0x2b405881730281 0x2d2c4ec40ad80d2)) (q (w 0x2b401d806902da 0x2b616083188077 0x15ea01dc03b026d 0x2c60d0886f003a) (w 0x2efa09bc03b0f7a 0x25641ba88650682 0x301c43b845f0dee 0xbbc68c884b010e)))) (q (q (q (w 0x110c434814719ee 0xf8443682870282 0x2fcc286896308c6 0x21ec43981a110de) (w 0xec3de80690082 0x27344dd4137826e 0x2c209cc7731696 0x1ef467b818702de)) (q (w 0x2c603481370076 0x117c2ee876f1771 0x21dc02e805f1516 0x15fc221886d180e) (w 0x21ec0d0827b10de 0xec3de80870082 0x61c09a8d191096 0x1a40aa8189026e))) (q (q (w 0x3a409c88690162 0x10e201dc069026e 0x66c3de40b19616 0x1f6c03488731b86) (w 0x5aa034c01d0076 0x21ba074c0231992 0xec3ed8069033e 0x21cc00e8dc28077)) (q (w 0x2d2c08f80e880d3 0x2040c5818901ea 0x3e41f840e990da 0xe943be8c990972) (w 0x206443880231992 0x10c439a87db10ce 0x2f2c4a187230866 0xf1422180690f7a)))))) (q (q (q (q (q (w 0x21a4631887b10da 0x21cc2bd8bf308c6 0x26ea074c0e90afe 0x2a2468c80f99b9a) (w 0x4d604080871096 0x303c3b880c707e1 0x10cc3be83a508ee 0x49c01181350862)) (q (w 0x1eb407487230f02 0x118c43688691286 0x14a45f98443078a 0x318c2bd857f10f6) (w 0x21cc433881910e2 0x7443c80690f7a 0x7463180b080d3 0x1a643980690eea))) (q (q (w 0x2c63ba884118ad 0xcaa063c20116b5 0x21c4df40e9842a 0x4d60de8810824f) (w 0x4209bc54b0731 0x1a3c3444139832a 0x1ff40cc88848277 0x1ab43bf8810828f)) (q (w 0x5344af416d924e 0x5be468880f111a 0xb4a0b8c3411911 0x2c8200dc2d50036) (w 0x252c3e2417389b6 0x1cd44bc8d2b145a 0x5de0cf8d2a82eb 0x53c3a88bc31155)))) (q (q (q (w 0x12f429185210292 0x235c41887350e82 0x232423b86dd1286 0x186426e84e109ae) (w 0x5e62a7852900da 0x18640bc807d02ed 0x17e431741778a9e 0x22ac32b879b11b6)) (q (w 0x232423b86dd1602 0x5dc07a812b033e 0x14a40368619153e 0xd920bbc7a90a9e) (w 0x46461041799662 0x5e43d889e6831f 0x5e60cf82f50536 0x2a7c0bc873b0075))) (q (q (w 0x5dc30c86dd0f52 0x2bd43f041778a9e 0x163c31485210faa 0x1d04080810301fe) (w 0x250c0b58a25124a 0x1640c2417988ee 0x64e03f80b51892 0xb340c9809702f1)) (q (w 0x13443218515078a 0x64440541798afe 0xf940bc41938fd6 0x15fc68489a3026a) (w 0x1b40c980e70ab6 0x2f3c0964179859a 0x348403f412d811e 0x1f5c05d8a0080ff))))) (q (q (q (q (w 0x1fc047812d0322 0x1b40bc803b1c2e 0x64c17483e51952 0xba453f80e70ab6) (w 0x39c0c989990b9a 0x14a42ad85470a96 0x13f438a407f82ee 0x2eec5b881888177)) (q (w 0x4b60af8c2d1406 0x4dc4b186e3036d 0x36c20bbc5470382 0x4b20bccbdb032a) (w 0x5dc0af8c5d054e 0x5e458a807f13b6 0x117c3b7861282ef 0x17f42ee808304fa))) (q (q (w 0x110c0cbcc6b0d02 0x5fc0c341bd86ce 0x18fc0de42158212 0x10c0a58177062a) (w 0x70409b850d12c6 0x2c542a3807f02f2 0x6fc05681968087 0x33941638196815b)) (q (w 0x3392056c1bf015a 0x5de0df82c50596 0x5dc08784430159 0x258c1f082c3021a) (w 0x151c0e381370a1a 0xc4c03f8b150086 0xf84161810d02ee 0x4dc286896307be)))) (q (q (q (w 0x2c540218547038e 0x8540dc404380fe 0x1c37140ad8386 0x73459c898482ef) (w 0xb5c37588bd14ba 0x1e040d48293053a 0x1c04372876f0e6a 0x117c4a187ad150e)) (q (w 0x7ca0bcc27d0d82 0x5e40418099044e 0x10450c86430492 0x12407980f5021e) (w 0xbbc0bb80ad0016 0x110c06983e10296 0x4dc1e2850d12c6 0x10c0e181c5046e))) (q (q (w 0x10658a854700fe 0x10e46d81991019 0x2b63e781951021 0x21bc268803b0d61) (w 0x113443740d3803a 0x24a455780f3803a 0xec268801d10de 0x3cc2fd8868826f)) (q (w 0x134400e886f1252 0x126456b41778076 0x11dc285417988e6 0x19540bc85450e16) (w 0x219c438845702ee 0x28dc205812902c6 0x21bc268803b1252 0x190c3d68781003a)))))))) (q (q (q (q (q (q (q (w 0x34c43984f50046 0xaec52a4177826e 0x4a45a1882b0d06 0x65e294801d10de) (w 0x21c418182ff0055 0x14ac49488671032 0x21e422f86f70a5a 0x2c4c43d819710ca)) (q (w 0x744378a3702ee 0xae436803b09a2 0x289449283cf0209 0x219c40c88710056) (w 0x219443c852d1252 0x5dc589887b032e 0x134400e886f146e 0xd5a015c86d0076))) (q (q (w 0x1d2c12282010562 0x113452b89411b0e 0x1d24507874f0e02 0x154c05541058d96) (w 0xac00e85170252 0x2ac22e87bc8157 0x21bc01d84d11252 0x14641d740ab803a)) (q (w 0xf4c22c852b0f02 0x19544948a370f5a 0x21dc01d886710e2 0x15d44f68ade82ef) (w 0x17fc434844f010e 0x212c01d8d7302ee 0x1bfc4bc8a3882ef 0x1a141a0827b06f2)))) (q (q (q (w 0x5dc2a9803b0bda 0x190c43d884b080a 0x4dc32a83d282ef 0xf9c1fd88771ae6) (w 0x215a09bc84b0056 0x17742f688771ae6 0x4dc2ff842510ea 0x1dc22180f310d2)) (q (w 0x2ac26881770f7a 0x21ec094855310da 0x74437802b1096 0x21bc01d84d11252) (w 0x21c408240ab803a 0x3ce190803b1032 0x1d8456b85190ba5 0xec4368a37153a))) (q (q (w 0x195443b85dd0c4a 0x2b3c07988690bfe 0x58c00e886f1096 0xd8434285ed09a2) (w 0x21ec09485530156 0x1b5c055c0d30056 0x34643d8884481a7 0x34e055812901a6)) (q (w 0x3464544897301f1 0x134406985131252 0x7443781290076 0x97c0158393071a) (w 0x3954419401d8156 0x21ba015c099013a 0x2ae01d886913d2 0x235446982fb14e9))))) (q (q (q (q (w 0x1eb2069c0ff02d6 0x68441940f38f02 0xd1462c40f98022 0x4de66d88aa820b) (w 0x347a0bbc3051255 0x209a0cbc1e705ca 0x6f6618874507de 0x250a0f9c2f706ed)) (q (w 0x14e46414215998a 0x303c3378698844f 0x90e14d847712e2 0x5fa124cb9114c5) (w 0x5ac4664045808a 0x137c3258d4a82ff 0x1e6c457425189aa 0x23a44dc86030a52))) (q (q (w 0x180c45742538bfa 0x11dc12988490cd6 0x23a44e98d810b06 0x71c2fe87970c02) (w 0x94e46681c50382 0x134453780f502fd 0x23b44578aab1c5e 0xa64383866b051e)) (q (w 0x165c1cb8d810b06 0x1e0446684771092 0x71c0e289d30f5a 0x2ca44e042578382) (w 0x17fc457879b0a52 0x20c22f876f04ae 0x233423b884904a6 0x7040e381c513a6)))) (q (q (q (w 0x23b469e825084af 0x272450784d11556 0x2a743458657122e 0x17e44578d810f5a) (w 0xe5c12b88e90bf6 0x227441a85970b16 0x7144e98849119a 0x3852128c1c1038e)) (q (w 0x2aaa12bc98505de 0xe5c1ca88ed0f76 0x14e41aa87ab0b2e 0x94409085e91016) (w 0x7140e381c11092 0x1c0412b4251919a 0x94c04182578d82 0x16642cd86810682))) (q (q (w 0xc14615425384a2 0x1fac03f8c8905de 0x274c607814918ba 0x1a04294834104a6) (w 0x16642cd82511372 0x23340e281c70382 0x2f6c04986e084a3 0x64c0cd818b1a26)) (q (w 0xe440bf8c8901ea 0x71c0e08397072a 0x7144e987eb038a 0x166c5af81c1038e) (w 0x282c17780af09a2 0xd1c09d88ee82ff 0x166c1c883410692 0x22240bf813b8b32)))))) (q (q (q (q (q (w 0x153c1b3417f84a2 0x166c0e386811372 0x21220c9c599038a 0x71409d8193164e) (w 0x5fc47681c70382 0x26120bfc2511112 0x2cd437b819385de 0x17f42fc845f0106)) (q (w 0x23a4129c1c70382 0x944444813b02fe 0x344c144847082ff 0x14f4569880b05de) (w 0x20c68d87c9050e 0x2224090813b04ae 0x23a20bfc25102fe 0x282c6d1425198a2))) (q (q (w 0x7040e382ef04af 0x143c057427f838a 0x2e145204289862e 0x1b9413f813b12e2) (w 0xa360bf88730d82 0x20e408685e915cd 0x1fac147894d025a 0x29d454a877109a2)) (q (w 0x7140e08391038e 0x4b61908397072a 0x52415dcc150105 0x303c13e80410583) (w 0xd8c2948ad31912 0x23bc4eb89b90682 0xc6413f8321025a 0x23b43d68781122e)))) (q (q (q (w 0x274c23b817f0512 0x23340e081c7038a 0x18ac11c8c38825b 0x5440fb832b0206) (w 0x308c6e58ad3029e 0x25c4619829b1482 0x274c09688890276 0x71c0e0827f119a)) (q (w 0x1b0434f86e5038a 0xa2447687ad0f02 0x2222096c17f10e6 0x287441c413b851a) (w 0x55c6028bdb155a 0x2ec3f589870336 0x9f457682030912 0xe4409d87970106))) (q (q (w 0x71c0e08397072a 0xa244768873038a 0x1faa096c12d02fe 0x5240cf887318ba) (w 0xbe453d89130536 0x4ee041812d11b2 0x53e17b84db12d1 0x2f6a091c1231725)) (q (w 0x7040d089e11572 0x4b446c81c5038e 0xbbc129825682a3 0x9f409d8ad311d2) (w 0x7140e381c10106 0x4ee4eb83411112 0x249c0ff8151117d 0x23a44578d81089a))))) (q (q (q (q (w 0x4ec2fe86030c02 0x71c4dc8529119a 0x4b446c81c50382 0x5244b289e08277) (w 0x23642978159176e 0x4ec4248349025a 0x71c0e081c51112 0x14bc4664151919a)) (q (w 0x4b446c8bb702ff 0x70409d88491112 0x305211cc1c7038a 0x233429781590292) (w 0x2f6c09d88490692 0x236444482390342 0x71c0e281c1025a 0x30ac69e872e82b3))) (q (q (w 0x20c4c282ef1416 0x1e3c0a889d302b2 0x23646c0845f0dee 0x4ec4248349025a) (w 0x22240e281c70382 0x5fc12441518bf2 0x22241a4815111d2 0x4ec424812d11b2)) (q (w 0x4ee0e381c50382 0x6643f589b11015 0x4ec09688d9033e 0x5663cb813a82a3) (w 0x23b46d18b2d0215 0x134445786630bfe 0x165c2cd8a37195a 0x332c177812d11b2)))) (q (q (q (w 0x5440e281c70382 0x564041845f0e8e 0x184422b80c68217 0x20d42c58671178a) (w 0x9f409688d9113a 0x1dbc0a88ccb0f66 0x42c0ac808308be 0x31c34488ee818f)) (q (w 0x1ecc1a0810b0a52 0x166c0a881590106 0x5fc42440c78b32 0x4b446c85291372) (w 0x42e0e081c7038a 0x2c4426880af1a49 0x31c09688d9115e 0x42c0e081c7038a))) (q (q (w 0x9243d98250815f 0x6644dc884906aa 0xe5c1ca880b0aae 0x23640e281c70382) (w 0x249a063c10b025a 0x300c3e481a108ba 0x4ec08580af018e 0x1a8c057c12d11b2)) (q (w 0x42e2618b9a818f 0x1fda096c90106f1 0x300209dcbbb0e66 0x32e20a8c393093a) (w 0x207c2c187ad0536 0x26ec0acc7450e22 0x70634d857882ff 0x2bc369849b14ed))))))) (q (q (q (q (q (q (w 0x364566857e838b 0x36425f81c0838f 0x7060e281c7038a 0x12120e2c1211735) (w 0x39420141c78726 0x3962fd8b990726 0x26c49380391425 0x8e45068bc48473)) (q (w 0x8e6041845f0ede 0x63c61787931315 0x47c30181c10472 0x33842fd8b170916) (w 0x364244849d0726 0x26c09d817e8473 0x8e422184410302 0x71423785ff0bf6))) (q (q (w 0x47c072810b0c06 0x542072c0d90916 0x6746bd84870942 0x20cc07280970302) (w 0x6ec0db81b90382 0x2a92085c0af01b2 0x47c0c7819d036e 0xe3420b81c70222)) (q (w 0x10fc0c480630806 0x17ec07281c101b2 0xf0c1c7848480c7 0xbe06c84c3005e) (w 0x110404d80270215 0xbe2ff8063005e 0x3940e081110ab5 0x5540ab815880c7)))) (q (q (q (w 0x624245811f00c6 0x17fc2fd802f087a 0x3640e280e50076 0x2bc59f402f88de) (w 0x1b042568c1880c7 0x2bc1cc40d995e2 0x42e057899681cb 0x246a09dc0af1331)) (q (w 0x2bc53f4151815e 0x5fe0578a8282b3 0x22007c0af001d 0x2bc2324009815e) (w 0x63e05784288303 0x15420cec0af0a11 0x2bc3c641c1815e 0x71e0578ca8838b))) (q (q (w 0xb211cc0af1a81 0x2bc6ad402d815e 0x9460578de68493 0x26a2129c0af0ee9) (w 0x2bc49a4257815e 0xa260578d3884ff 0x2dd2146c0af17e5 0x2bc17442c3815e)) (q (w 0xb1e0578dc2858b 0x2a12174c0af1901 0x2bc23042fd815e 0xc4e0578d428603) (w 0x1eba18ac0af1029 0x2bc41e4317815e 0x1d60578074869f 0x3218dc0af0635))))) (q (q (q (q (w 0x2bc058400d815e 0xc2c01682e4815f 0xe145ff402d8386 0x2c63d687810706) (w 0xe04041821907a5 0x381a1a8c87d070a 0x2df2017cb53005e 0x7ee1a48be103f6)) (q (w 0x3cc1c1838514a1 0x24b4345436390fa 0xdfc52443678b52 0xbcc5694369870a) (w 0x1a043c383410d7a 0x208444d8643102e 0x2b5c312827d070e 0x1eb43c086230526))) (q (q (w 0xe1e4528383070a 0x228c17b8a7315a5 0x2bec14785dd070e 0x83c10986230ba6) (w 0x1a2c1e987810ec6 0xe0c1c283810f5a 0x17e444f421384fa 0x22843d6875906d2)) (q (w 0x2cf2109c84f0426 0x4ac3ef43698476 0x84e10983628257 0x22843bd826907a5) (w 0x188c2dc82930bf6 0x1d643c087630b46 0xdfc19087ad0d16 0x444d83850702)))) (q (q (q (w 0xd8c109825f0706 0x17f43bd4001913e 0x1d8c2d1842f0c0e 0x1eb434587590e42) (w 0x84c1c2838106fe 0x60008893113e 0xa3c079c0f30c45 0x84c300800084d3)) (q (w 0xae453886f48003 0x4840ab815502a6 0x4840c3800110ce 0x12da109c00110ce) (w 0xd8e1c1837f00fa 0xe221c3c213112a 0x228c3ef810f04d2 0xe141c384db09ba))) (q (q (w 0x225400088670706 0x3ca109c8990426 0xa3c079c383070a 0x1f7c087838904d3) (w 0xd8c26d84dd1146 0xd9a1b1c00110ce 0x213a1b3c38506fe 0xd9c44f89c31996)) (q (w 0xb9c17682ef0396 0xd8c44a812104d2 0x219c10987ff0332 0x852109c8990002) (w 0x10d2134c38306fe 0xd8e1c0837f19da 0x3d409082691129 0x219c1b180810316)))))) (q (q (q (q (q (w 0x2d7c3ef43638002 0x332c324812f1146 0x2b5c39a8625096e 0xe141bf82691286) (w 0x443382130706 0x1f7c1828cca825f 0xbc27d84fd1146 0xd8c449812f112a)) (q (w 0x72c1fc402f8426 0x48413e82ed0316 0xa3c36c800110ce 0x64a097c0f30d82) (w 0x3d415f82490682 0xd44134870101fa 0x22942fc88a10d82 0x219c10986430162))) (q (q (w 0x213c09788950002 0x12dc5af812a8163 0x2b5c13487350c4a 0xdfc05888a31286) (w 0x219c1098383070a 0x4bc44a802f0002 0x4844a3402f909e 0x1eb414787590b52)) (q (w 0x227c1c2837f01e6 0x2c60008867005e 0x19142d9865d1145 0x1d6425b890509a2) (w 0x2b5c3d687350c4a 0xe0c1c2837f1286 0x2c444a802f113e 0x1eb43ac8b36805f)))) (q (q (q (w 0x228c44f838506fe 0x4ae300802e8163 0xbe01786010161 0x197407a84fb0dd5) (w 0x24140e585b305da 0xa3c31287590b52 0x3cc56b87ad0e6a 0xdfc095889f1286)) (q (w 0xbc1098383070a 0x95a000c00110ce 0x15e2017c02d061a 0xc3400440b18cf6) (w 0x9d4156869681e7 0xa445438c8904ee 0x40cf82f515b6 0x4be57581588257))) (q (q (w 0x1d5a0c9c1910f29 0x84e51b89290a62 0x392124cd9b1995 0x9a636a82511716) (w 0x113442d848d07fa 0x1a5c49d85b5045e 0x8ec576887110ea 0x9940d281f91b0a)) (q (w 0x1a2c4d38a0f04ce 0x92413e87b30562 0x7e60008ccb1346 0x1c2c437848d04d1) (w 0x6d4223844d0896 0x21d412283031276 0x2064438871710f2 0xac413e868b141e))))) (q (q (q (q (w 0x1472134c0011346 0x267c4c9888f180a 0x9d64d180c711f6 0x113465684950479) (w 0xbcc13a89cb02b6 0x21c51882691632 0x332c15881f90102 0x1bdc4a189790d16)) (q (w 0x7e612487b308be 0x404580890d19 0x22e1878cd48113 0x194a016c02d01e5) (w 0x31d439b40f38b6a 0x2bd427884350a4e 0x353441d423d8002 0x2302134c1a50356))) (q (q (w 0x1ab445a42758ea6 0xafe26e8574855b 0x2600482391935 0xc3649782d10979) (w 0x2f21a8c765129d 0x28a205ec44304e6 0x199c17e43639266 0xdfe0008a3286cf)) (q (w 0x1a4a1c0c0010b11 0x45d543838002 0xe1e000838a870b 0x27521c5c0010e15) (w 0x4387438f8002 0xe5600086be8723 0xa1cbc0010d19 0x455140038002)))) (q (q (q (w 0xe9600087788733 0x30a21d7c00114b9 0x46d243b18002 0xf3e0008dce8787) (w 0x2db201ac0010069 0x407b43df8002 0x60e000818281ef 0x25fa117c001045d)) (q (w 0x414843e58002 0xfc600086728523 0x183210fc001043d 0x41d343f98002) (w 0x1b0437282d68003 0xfee2b38406874f 0x1122075c00b01d5 0xa7c5d344038016))) (q (q (w 0xddc1438a30880b 0xdde36087011226 0x101e43786a10f79 0x21dc4468ab311ed) (w 0x33b4359441791f2 0x2c845d689fe8843 0xb7e13d82de884b 0x10bc04185fd0cfd)) (q (w 0xe8c2278ced0aba 0x2ac40c14429918e 0x10be08084b30732 0x1dbc10083431671) (w 0x117c65e8bbd1226 0x250c30d8a60886b 0xbec07f8033150e 0x194430d82d48067))))))))) (q (q (q (q (q (q (q (q (w 0x5544fa42d585ee 0x25c443d443982be 0x72c497443d9122 0x10fc6138912887f) (w 0x1fcc46381911a22 0x23d421e8acb0242 0x180c2fe860111f2 0x57c21c80610292)) (q (w 0x2640c581551026 0xd24336888e80c3 0x117c569876f0f1e 0x1fcc18288fa8873) (w 0x10fe1f98b1c887b 0x18dc0718295056d 0xe5435c834305fe 0x38e0ed86c70006))) (q (q (w 0x76e19580510659 0xa5645a82fb0fc1 0x186215bc3970d21 0xdbc19542fb8ace) (w 0x1b044c0869f1482 0x215a196c29b0f5a 0xbbc5de439589ce 0xac41e88b68888f)) (q (w 0x1d1c1bc837b0d96 0x1d9c1c843d18dee 0x184c12283d08893 0x72c133444b8c2a) (w 0x11662fc8744889f 0x20ca230c7b113dd 0xc841018c79155a 0x9fc097446396c6)))) (q (q (q (w 0xa245b5412f858a 0x2f2c146427f89e6 0x19e033881288cb 0xd4646e83511109) (w 0x11ce3e581a111b5 0x255a23cca1d0315 0x167431c838303a6 0x4d432d8a6903be)) (q (w 0x1e3c55d84d10a06 0x1e0436086e508be 0x85c4fa80830f5a 0x293c4b881a70422) (w 0x524088874d0536 0x20c0b080dd017e 0x10cc05e826683bf 0x250c36087230db2))) (q (q (w 0x4f41cd831300f2 0x21645a281cb03ce 0xec1848cd31522 0x346c041814703be) (w 0x140c51580810222 0x1c54280815109ee 0x2c540b080dd012e 0x156c088818b0ab6)) (q (w 0x2f6312892480f3 0x156c0888079030d 0x1e4047818a80f3 0x1e62ad8b150222) (w 0x293c041413d88c2 0x5244c6802b0e8a 0x2aec0c3818b0f62 0x54603c873b0076))))) (q (q (q (q (w 0x77e08883fb185d 0x117c2d9876f0d69 0x176c18c85dd0cba 0x127c0d981af0376) (w 0x20c38a803f0902 0x13dc07781410286 0x100439d8abb1a36 0x30d20a0c1df0726)) (q (w 0x5440a081e787f6 0x36cc09e807903be 0x4440f3414180f2 0x1cb40a14151827a) (w 0xfec36084f701de 0x2634417808303aa 0x61456e86030e22 0x25c0a883650bfe))) (q (q (w 0xec55d813d0282 0x77a09ec0790e76 0x11a0a0cb011b66 0x11e05a80b90412) (w 0x11a05cc15502f5 0x1fc2aa86d10832 0x77c047806f0172 0x91a037cabb0222)) (q (w 0x293c22c40b982a6 0x207c39d803b091e 0x2aec1b280770172 0x88468d80830282) (w 0xd2417c874482a3 0x207c4c585db0536 0x107c3d881b3035e 0x20c0a884150aa6)))) (q (q (q (w 0xec55d81e71a36 0x50403783650e76 0x2a7a0a0c079027a 0x3920a8c81f0172) (w 0x1bc3d8848915ca 0x11840a08079027a 0x1ec407c406f80f2 0x1b740888e1d1576)) (q (w 0x15ea037c07900de 0x39203cc15908ca 0x44405d895b093a 0x5642bd807901ce) (w 0x4f60cd87be80f3 0x13f40aa807304fd 0x160427e81670f22 0x1ce55d854d0f62))) (q (q (w 0x5062bf84fd01cd 0x1ce0a0807305f9 0x13f44b2804512cd 0x6dc0cd820b136e) (w 0x1ec455d80110376 0x5064b28436808b 0x15c0a0854d00f1 0x1140aa8e130072)) (q (w 0x37405d404580e6 0x259c0c3805b02c2 0x1bc02280e70222 0x38640dd8318808b) (w 0x21542408143007e 0x2aec0e387150942 0x15fc08884fd145e 0x1eac409407389fa)))))) (q (q (q (q (q (w 0xa244fa81911022 0x13ec1b3857d0a52 0x1e6039820b0afe 0x6dc0c882c71b61) (w 0x2ee55d81bb0372 0x2ee05d81190315 0x35920a0c119140d 0x9f450a893f0bb6)) (q (w 0x6ec0dc81b71316 0x5040d981af103e 0x2ec04080950106 0x110c55d81c7058a) (w 0x11a468681590416 0x1bc039807908ce 0x18043924079808a 0x2ee234815908d6))) (q (q (w 0xec17a827d15a5 0x38646d989f50416 0x11a40ac82c50016 0x11403c80bb0106) (w 0x29dc38a40bb80de 0x11a40e381590176 0x11a05dc04500de 0x15fc27c815900e2)) (q (w 0x11e0478abb136a 0x1e402384670175 0x23ea022c06f008a 0xdbc3ec404781f6) (w 0x9c4041406f92e2 0x1a5c1c8407184e6 0xc0407782c280f3 0x2d405983ff040e)))) (q (q (q (w 0x259c6b0403f807e 0x6ec0db81b90336 0x80c3cb80110146 0x261a059cabb008a) (w 0x2cc022807300c6 0x18c0af854880c7 0x26da031c0450406 0x273c2f48c030f22)) (q (w 0x2aec022820300c6 0x1c6c03981388167 0x18c4e780b3130e 0x18e02282031576) (w 0x4442318799030d 0x11455d855b162a 0x67c230407380c6 0x1cc4d886190dba))) (q (q (w 0x20ba022c04500c6 0x1e5c04180638256 0x3d410181a30e1a 0x1cec4dd89b10ade) (w 0x47c1018c03104e 0x1ce2318db30bd2 0x26dc0ea82f5074d 0x20c0c5871101ea)) (q (w 0x26ec30180970bfe 0x18c4db40b396c6 0x68c386818b01ea 0x12a438840638f62) (w 0x2d40408062816b 0x209a05ac7b1104e 0x1cec4dd80b300c6 0x18e5b18db30f62))))) (q (q (q (q (w 0x27a421a83c90865 0x1c8c58c827d089a 0x167403180811286 0x26ec0228083016a) (w 0x2cc41381a3103e 0x1cec5b187b11b66 0xb5c1398d9c80c7 0xbd456d80f50dca)) (q (w 0x2542b7818b0d82 0x26ec0d780631572 0x2d8c3d884611b66 0x1f82031c0730e76) (w 0x2584268897513d2 0x1ce17780450cca 0x47c059c3bd156d 0x61c08486ee816b))) (q (q (w 0x5540a987448177 0xcaa05dccfb0176 0x1a4412d8211059e 0xbc41b783df0112) (w 0x22636c837305e6 0x189433e867711f1 0x203a077c3410a52 0x18bc2b181990176)) (q (w 0x6449740bb8ace 0x14c1e940fb802e 0x894041405180a2 0x21b432b887480a7) (w 0xd14131412b90d2 0x5061a283788273 0x260439882d50971 0x1c0c1fc4143922e)))) (q (q (q (w 0x1cd457983c7075a 0x54e4a18a371252 0x1eb407f87310ac1 0x50c38e412b8256) (w 0x27a445841598e62 0x5ee22b892882cf 0x1bb422f86f703f5 0x68e4cf8185953a)) (q (w 0x2aa0b2c165044d 0x11dc2a141b3938e 0x79e2fa821483bf 0x23cc47b844d03fd) (w 0xfda0fdc8b511a6 0x23cc2268ad90746 0x22d2103c8b511a6 0x15c445a42098f36))) (q (q (w 0x1b1400d4221995a 0x249c21585248037 0x89e1828192844b 0x91e143845d12a5) (w 0x1852138c54f1815 0x159213fc44d07a2 0x1644308428996ee 0x86413142c38b1e)) (q (w 0xb561c186ce858f 0x6a13fc76f04fd 0xbf61a28343050a 0x50637b814104fd) (w 0xddc64482511345 0x94603487fb068e 0xc262c78591160d 0x363217ec2fd03e5))))))) (q (q (q (q (q (q (w 0x267c45b4313834a 0x11e17b80468633 0xd964648d711861 0x1092042c0851185) (w 0x15a436d81cb05de 0xd9e0918a69091e 0x1dbc27284e90709 0x157c272838486ef)) (q (w 0xc2422689e9195a 0x238c41d82c68707 0x2c6417e42c791e2 0x21d414d8aed05ee) (w 0x117c37b88e31076 0xc9a17ec7ad1302 0xdb46578615048a 0xbfe2da82ff0606))) (q (q (w 0xc143f487d50fda 0xe1618b8c62864f 0x202417f43a7901a 0xe9c1c283ad8fea) (w 0x24c21d3c5cb064e 0x178434483810c4a 0x3340da854f0bba 0x1f543f68255195e)) (q (w 0x9563f7820b0fd2 0xede1db85e10c1d 0x1dc21e3c3c90721 0xe6c23789ff147a) (w 0x33408a8b9f0992 0x17942f381b50702 0xbbc3828aa10606 0x1e04327876d17be)))) (q (q (q (w 0x134437b878f0eb2 0x24c422f87ad0b6a 0x189c443881d1116 0x1ecc17f8cca822b) (w 0x1d0429882248703 0x31c3e542259286 0x249a1e8c8db0fda 0xdde22f89e906ee)) (q (w 0xf4e47989d111a5 0x11403684df06b1 0x1f74063889086b3 0xdcc30a43df8f7e) (w 0x15f426884431642 0xdce2da854f18c6 0xdea1fbc63b01c9 0x113443f437b850a))) (q (q (w 0xdee179837a87f3 0x27ea151c30b0545 0x2b541ee8be10b66 0x13fc1da43dd8692) (w 0x239c0c288f8876b 0xfee37d88f4830b 0x117c3b7844b1225 0x1a742378b7a87ff)) (q (w 0x16cc03944019656 0x20ec61985a505ea 0x1d644c081a50356 0x2bbc42344198f5a) (w 0x6ae0d381ab107e 0x22d220fc219101d 0x2ec1a8442596fe 0x189434c4351929e))))) (q (q (q (q (w 0x10de01987dc8857 0x112e2be8ac908d9 0x5ea05dc0bb11b9 0xea41bf417b89d2) (w 0x16e414e8293072a 0x75449e82d9122a 0x2234432888b110e 0xe563d687591302)) (q (w 0x22d414a842501e5 0x274443f40f39162 0x1f603e888b1106 0xe04680030d49) (w 0xf6c6e54295802a 0xf3c5d443db8206 0x147c19844599b96 0x1b0434f82970482))) (q (q (w 0xebc1e784048483 0x178c1fa8241036a 0x21c432a88570bb2 0x73c54e87611032) (w 0xd72120c87503ae 0xcc626789271572 0x32b41d183090811 0x101626c84d3089a)) (q (w 0x14b4295817b003d 0x22a445a85830b6a 0x1eb43ac88b1115a 0x22c44f188b4803f) (w 0x16cc56a881682f7 0x190c633865d08de 0x2b5c14487428813 0x1c9c3c384090c4a)))) (q (q (q (w 0x10041e2838f070e 0x32b42688495175e 0x221c2e48a4507f2 0x1e044a189790e46) (w 0x12bc54e87610f5a 0xfcc07d81e68513 0x32b426c842f1562 0xfe41d18b511c96)) (q (w 0x1c8c443888b148a 0x1d64134894312f2 0x323465641e78f5a 0x188a1c7c94312f2) (w 0xaac40843f38392 0xce27180328557 0x3402204c72b181d 0x222c447887f0b6a))) (q (q (w 0x23ec36488d2885f 0x11441644461911e 0x1f4445b8d1111aa 0x1efc609812688cb) (w 0x17742e2412790fe 0x331c21b888e88d3 0x43401e83b8886f 0xee621b80cc807b)) (q (w 0x20a0f4c1e90105 0x97c051409d813a 0x8ce12f82328147 0x20a11ac25f0469) (w 0x7ac041422d845a 0x26604c808283d7 0x20a04ac0950105 0x97c302426d84da)))))) (q (q (q (q (q (w 0x7c612f81f088d7 0x208a240c25f0b29 0x97c513448584be 0x122612f8a6e890f) (w 0x3102245c25f1765 0x2a24041448d84be 0x126e52f80828933 0x20a238c4710105)) (q (w 0x97c59a449d9a36 0x128669f8082893f 0x2162251c25f0ff1 0x1b0c04144a784be) (w 0x12ae34380828953 0x1fda256c25f0d29 0x97c70644b384be 0x12f612f87b8896f))) (q (q (w 0xa9225fc25f18fd 0x25b404142a584be 0x2a612f80a88987 0x20a263cab90105) (w 0x97c54641e383c6 0x133e4de80828997 0x2432125c25f0495 0x346404144d384be)) (q (w 0x2de12f80b689ab 0x18821e5c3cb0105 0x97c2a044df84be 0x286050808289cb) (w 0x20a273c25f0eed 0x97c09644e9960a 0x360068082825b 0x20a137c26f0105)))) (q (q (q (w 0xac04144f18f2e 0x18603080828057 0x20a279ca5b0105 0x97c1da44f58eb6) (w 0xcc6198808284bf 0x20a045c08b0105 0x48c041436786ce 0x1b6022806c8107)) (q (w 0x1982091cdab0e21 0x34a1dac5c107ee 0x1e840c440d389ba 0xa521fbc045030e) (w 0x114429f4295809e 0x13e66538a7489ef 0x21b227ec50f1579 0x1b41bb44ff83fe))) (q (q (w 0x5cc445437782e6 0xddc43f4173910a 0x221c442888b07f2 0x7e4628437785ee) (w 0x5242044501859a 0x1b46288187143e 0x1b9407a89570a02 0xa6c3608a9d150e)) (q (w 0x172c16682f706ee 0xe621bbc5fb0cd2 0xf4c1f481830202 0x2d441d188d3040e) (w 0x1c8c39a850100da 0x117c22689430e8e 0x210c47588b511e6 0x81e2fd837711be))))) (q (q (q (q (w 0x37ac58c84c70f7d 0x2c840368023048e 0x222c442817308be 0x5ce1668705111e) (w 0x23d21bbc3411225 0x1dbc47088b70706 0x322422f83490e8e 0x172c2fd82f702e6)) (q (w 0x136c4ce4399840e 0x30ca204c2f700da 0x1b944f2840907fa 0x5cc17b82cd0d82) (w 0xe62280c399040e 0x2204c2070812 0x2f241a486330c6a 0x243c4708aa906b2))) (q (q (w 0x102441888d71156 0x1bdc3b7878f0f3a 0xe64166817308be 0x68a000c501040e) (w 0xd6647d88eb0b96 0x7544c2826b0111 0x1b42fd88b518a2 0x1bdc372869f06b2)) (q (w 0x23cc22f86c10692 0x223c42188eb11f6 0x2c52000c2070002 0x2c6462840899b56) (w 0x6540c883d0840f 0xee4085842e86b3 0xb4c3d687590536 0x81c036804503aa)))) (q (q (q (w 0x314417b86c10dca 0x134405e43998002 0xd04631854f0d06 0xe641ac8985101a) (w 0x159c22f86f705ee 0x2f66288001040e 0xd6644886271bbd 0x754258877111e9)) (q (w 0xd64619829b1482 0x1b9422f878f133a 0xbdc3d687810d82 0x81c03680bd18a2) (w 0x7e40858982817b 0x2f142ee8a46840f 0x318c429854f0886 0x314413e8207026a))) (q (q (w 0x1dbc37b8001059a 0x2712000c0bd08be 0x96c13583970206 0x267c4c2821700da) (w 0xd246288d851b1a 0x1b64372800111f6 0xb3422f86c10dee 0x2f44758843111e)) (q (w 0x19845e88cdc8003 0x40c1d840bd8cca 0x1aac16c826b034e 0x1341b4413583aa) (w 0x207444589bf0d56 0x4d441d8c58840f 0xac4103829b068a 0x9f43d9837b1996)))))))) (q (q (q (q (q (q (w 0x1b9436c845f0dee 0x4d63d687810d82 0x85e2c9858d0c3d 0x81c3b484190d75) (w 0x1644122840d11fe 0x1cc2d98cbd0c22 0x117c3b78669059a 0xac413e86c10db2)) (q (w 0x238c68088ac80e7 0x1cc01181350b1e 0x2d643d9837b1996 0x1bdc3348643059a) (w 0x1ce3d6875908be 0x1ca1acc103072d 0x462885cb0bf6 0x88c06182d480e7))) (q (q (w 0x13400a81a70476 0x1aac61982d305ae 0x3162061c1d5137e 0xd146198343039a) (w 0x30c445883b0536 0x3162111c27d130a 0x2612169c32b0422 0x2d42061c27d0186)) (q (w 0x221443f8a5708d2 0xb641ac869085ab 0xa6c1358211042e 0x30c17982f105aa) (w 0x1aac02681a7041e 0x161c2e581d5137e 0xbc416942d584fa 0xa6c111836f05e6)))) (q (q (q (w 0xb54445883b11c6 0x19a400086430b96 0x117c3b786f700da 0x1b0434f86e50db2) (w 0x1eb43c089430e46 0x1ce2fd807318a2 0x1ecc1bd82f1040d 0x1bdc4438ccb04fa)) (q (w 0x81e36086d908be 0x8c169c4fb0179 0xb34665813505de 0x1eb43c082170c86) (w 0x172c2fd82070536 0x462880730cd2 0x71c17782dc85ab 0xc540c780c3024e))) (q (q (w 0x1bdc03985cb1116 0x1b0437286d908be 0xe5a039c00118a2 0x26fc13582d9002a) (w 0x84462c869103aa 0xbc40ed832b034e 0x9f4111836f05e6 0x5614d821700da)) (q (w 0x190c2e582d500e6 0x1b6422f86f70cd2 0x1e04360869f0dca 0x1ce0008c510f5a) (w 0x169c34c85b31445 0x1334264839b08de 0x1b0437282d901ea 0x8c28187ad0eb2))))) (q (q (q (q (w 0x4d43f981d5024f 0x267c5ac82ef11ea 0x1bdc32182cd1996 0x1eb43c0821708be) (w 0x314410382d58536 0x81e03980010b96 0x12643df898d0575 0x221454f81470342)) (q (w 0x2f742db83a48657 0x21fc1fc8d0114ae 0x30c17982f10bf6 0x2074442888b1122) (w 0x81c03680730b96 0x117c3b787470dee 0x1d6436086e50db2 0x521accc510f5a))) (q (q (w 0x1b9436c845f0dee 0x1eb43c086c10d3e 0x1d5423d83f286d3 0x74c34b8691072e) (w 0xb6417982f103aa 0x8440a48b83150e 0x1bec4b881db034e 0xa6c10b83690692)) (q (w 0x1b9434f878106b2 0x1b462886c10f5a 0x432185cb040e 0x15ec585885c86b3) (w 0xe5a1ccc4fb1abe 0xb64135810303b6 0x16dc03c41db84b6 0x18542f385e50c5a)))) (q (q (q (w 0x14a422186790cee 0x1f74287857b0afe 0xbd41b782f305e2 0x222c44880c304fa) (w 0x1dbc37b881d110e 0x1b9436c845f0f3a 0xf3c50f40798d82 0xbc412dc1d3036a)) (q (w 0x2e0c54382d905e6 0x25c40d382110292 0x85c1b483490df6 0x1e0410380790536) (w 0x314436087ad0dca 0x190c2e582cd06b2 0x1efa000c0730002 0x1ff428781951b7a))) (q (q (w 0x74434b40738776 0x20dc5fc8c33068a 0x117c37b829105ea 0x1e0410b86c10dca) (w 0x48a03cc29b0f5a 0x136c0a941238932 0x62fc800082a7 0xd0c0fb81a50035)) (q (w 0x32245de8c33068a 0x1e0410b86c10dca 0x15ea00dc29b0f5a 0x74618b80c70082) (w 0x135424c8dab1315 0x204c0ca87d083ef 0x84648c8804840f 0x25620e8c38503a1)))))) (q (q (q (q (w 0x1c04372869f04c2 0x74c16c42618692 0x6744d9426b8206 0x6741da86648523) (w 0xbbc3d28ad685b3 0xbce4418ccb08ee 0x21fc1fc827d07fd 0xbc40824359903a)) (q (w 0x41666587b306f6 0x1ba039c0af00e5 0xa2401143698292 0x2234166887f03ce) (w 0x5cc4f288850002 0x22cc1c188f082e7 0x1dbc3a388dd11ee 0x88401141e788be))) (q (q (w 0xbf447942218662 0xa041a182b68513 0x32240d281d9018a 0x1b946198a41177a) (w 0x1e0414d82170d82 0x117c37b837b0f5a 0x3dc1cf82c8818b 0x31432482f511a6)) (q (w 0x7c365844d087e 0x124c10b845f0e8e 0x1eb43c0861f0c46 0x2a743b08baf0536) (w 0x7e16682890b06 0x88400f814f03f5 0x7e166845f0e8e 0x22ac0d2c43f0189)))) (q (q (q (w 0x160c311801f1396 0x1e0416681e70512 0xa6c54e87610f5a 0x12646d58744803f) (w 0xd43f7880f09aa 0x22cc47888d100f2 0xa6c10b88dd107e 0xd720f3c7ad0f02)) (q (w 0x1344400892900c6 0x20944548c67006a 0x1eb43c082171216 0x13641c58788806b) (w 0x319c1788023170e 0x10fc2688baf018a 0x189401a86cb195a 0x188c30f846f0926))) (w 0x117c3a382cd0b06 0xa6c10b8a9d0ec2 0xd632187ad0f02 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15772106807),(1,23575307942155871548686342),(4,76471457997162163891142791),(6,810745249437671470),(7,98967590600851),(8,657604719695413264),(10,276896103710351863370182180962819162804752978960310305),(13,3763401534204780331040),(14,14564114486),(15,41210814522699772068687605374285889568),(17,14362787926),(21,1008886590476763169),(22,1121499123834781831),(23,9187320822454533054599),(25,66526292402201),(26,2776761319732349228159324797788576938480558112),(27,8154438276061863305367),(28,10537255051),(29,12214255649),(30,65289816583986525561307271),(31,4746586501993349593590958262435980),(32,1139532212229767201),(33,1035951070067343393),(34,1761313),(35,9298276034512545062967),(40,58830448975883),(41,102815948431406),(48,1134992327577665582),(51,138555109376028),(52,123707273224246),(53,1121499123834839191),(54,704545),(55,265742616799428630),(56,765703205647949870),(57,9187491972435451265057),(58,9335106467317513691281),(60,2089328377049720664978974012866585),(62,8486430117690052395030),(63,139103053217825),(65,968376186748067886),(66,8634112167667311665194),(68,1008890439036698657),(69,1121498574078943278),(72,1117019163707097185),(74,9731956782),(76,9597706286),(78,9597673518),(80,136349039394862),(81,7600707155339020124207),(83,32438747398173),(84,8633923006042299793455),(85,1008919578443186230),(86,1116978479159509025),(87,136904298848413),(88,9335156013512968044752),(89,1040449721490096263),(90,127008022610055),(91,579418808837617502599097942063),(92,990878239953150092),(93,128657893703713),(94,916150893189927583728709074994),(96,76473745632147224539922617),(97,792375328035974368406157058095),(98,31132902280336105065938954),(99,139103321661585),(102,14362820694),(103,24830951459),(105,9298275959189354766361),(106,104580717400733504317603866),(108,69520835506133846121111594),(112,1053968764427231282),(113,312047499297970129331802322202770304161591971738107910),(114,14228750536),(115,85772108693537),(116,6369290704535133238451958136061979),(117,842272646657892496),(118,9335043392731394293913),(119,14020629006585658056810),(121,931005871429852172731328086071),(123,297135835857889432578000748568),(124,8264798949741574537249),(125,58830784421895),(126,1139534413333717165),(130,33800793651308889446073097067828767365831237845024),(131,136355080052904),(133,139103322103961),(137,824256599686324359),(138,74961887156119173513822240),(145,8486209423169792294958),(146,91282533294879697443012622),(147,5050775608255492915574255330410534),(148,119309226704950),(149,8486430115491096485913),(150,1441231049622675488),(151,139103322169489),(152,100953940049993599566864398),(153,53332421509149),(154,38219077714048011985206205643632271392),(155,8265105228602035347534),(156,3367551376800415157656411500290138221190660130),(157,139103322218696),(158,837748699420696601),(160,8356649893145104130272396304465952),(161,15532703494002704834582),(163,1008908581581832225),(165,65289816507438526236926088),(167,544988887064698912),(168,4543804501056103262584364453019681),(169,299612320805247913508926504992),(172,15533275451155380887574),(173,9150593980134220038176),(178,940939006552516678362864033821),(179,8486430071511235362848),(181,50033685356566),(182,74961665660066904733777952),(183,70729023338871046418128928),(184,12684034080),(185,69521499606887619644211232),(186,1062220261448609725375611871254),(187,544961395582771217),(188,53882311598165),(189,916151800548438126794470178866),(191,136904298930380),(192,9335174026261874442440),(193,15052993577442018517068),(194,76170960189362133862301728),(199,139104932864208),(201,1441184320109912089),(203,1121523313157791913),(206,136903761952921),(209,4612163454967430438944),(210,60149737282140303815516859923272491040),(213,16913350691),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,9150593984538038681654),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(222,7018293141066930305647749385347098),(224,139103053611165),(226,98968060395688),(227,123709286916241),(228,194620672491619),(232,1139539913441746977),(237,28685426659202458371493434346725726504663029956642),(238,1116995522328051832),(239,4612231004015917752349),(240,4612167953620597448730),(241,792727004248072238),(243,4746653367380008588521712302538784),(244,100616522227758),(245,127005875298350),(247,247615513981987629636415406086),(248,1035920284480225327),(249,1441218405239021600),(251,1134993428028817454),(252,9150621001736144674848),(253,74962034928274676948672599),(254,1139547609419407541),(255,3948067152569081397327),(257,14429937811),(259,1134992877669023777),(260,74961001415156162498355282),(261,123709487775768),(262,15638143161),(264,85771571380257),(265,927794855458111517),(266,47834259308566),(267,24831107122),(270,127558851551271),(271,9774940824157369249809953751065154881345405730826),(273,33800793904509212887382192755900763537167381618735),(274,29319808788878137319702543),(275,1441218405171699737),(278,102815813951534),(279,1837523629186359375),(281,1053944578930204719),(282,1053936882281431087),(284,842273747646120104),(286,17377065107396725235215872413134773559489896203139951542550534),(288,38884584281560145589760139257822134311),(289,4612095893826194300954),(291,1855549573439946769),(292,9150512902143968927776),(293,79168864116768),(294,1117015862554853409),(296,74961702841832155669512224),(297,136904298856605),(298,18481338569586344208724429344964873454502370144638411557011480),(299,98967590625448),(301,2564833440010686850145194889160316765102948379),(303,75264192600716640523984943),(304,15975443350225244577839),(305,411078048925822023393198867443441444667426),(308,1612415116274950179),(309,11437373169107428827143),(310,94019452526638),(311,9187487455639067426862),(312,1139534414675681425),(314,8486511197880870289497),(315,25841274978329),(316,1657391190573965353),(319,8356649893145104130266348722077728),(321,1441218403963764753),(324,9150620988536636530720),(325,1116992773346951200),(326,123709890822301),(328,1139547608614084761),(330,23576820647231358261919759),(332,13651072556336153288754),(337,1121514516997644435),(338,76473192009125537338515503),(339,100067639189650),(340,102266662445202),(341,113648177331480815502811164),(342,74961001311562375147143200),(345,1012672735015357640706493792288),(346,1612355194233610278),(347,247603725516224686323537100806),(348,837770147146154130),(349,10335952942),(350,116560246309013),(351,12986944724889504055321),(352,9731162139),(353,24696889392),(354,139103322177681),(355,411099983824577139094696388581190034382892),(356,481935193277063238),(361,916150893189968116125355409458),(362,5111783783779882360262204372410400),(364,9335174024611533095065),(365,626472923480504639755627323545),(366,1139547610023633080),(367,1360130521329647633),(370,1121499123901980838),(372,1139513522344231051),(377,616564264124287221407980838944),(380,481918149437308975),(381,83569393541144),(383,7464233779847474707332663710523426),(384,116562259992721),(388,202316918300751),(390,846783329437295936797848035379),(393,166029410254883),(394,139104932864207),(395,1139539913442271385),(396,9298086797557765627936),(397,139104932864145),(398,116010692018355),(399,1116993322700849286),(402,563003285104230429),(403,911193387757036434792366186553),(404,916185040805901156987932467227),(405,1008908575005065249),(406,265742617403465750),(407,2176927492972508094490),(421,113809789468807),(422,1657393389530521617),(423,136904298438801),(424,6125867123947898378954145863573518),(427,2515266397298923014271456770277404),(428,510087515663866751697553842208),(430,123159127916625),(433,6752183903911110189082),(434,104580348465810799044780058),(435,59487618297960308632079582047717089326),(436,698090381526704150),(441,111230510470443417048244257),(443,12683968544),(445,175925551767584),(446,4612167954170420371473),(447,264949393471234821048244518918),(448,7464233779847474707332662770810912),(451,1805998431794724936),(452,1121496924475826326),(453,1824012830304206920),(455,1134992874514538528),(456,1837523629186318408),(458,579425458483194308215118880790),(459,1751918947952836614),(460,1135044010731905239),(464,465523393786755840861655188370248951742470),(467,61149619837637194026542299855244959772),(469,12027664488512367419398),(470,7464313008917236752215888571605020),(471,255045873156951779398740230154),(473,14430101639),(475,13578434000146190319693),(476,9150548933144977293367),(477,837755302798901281),(479,702640715096104976),(481,15053106169082507141192),(483,15052993573043636371527),(485,1139534413333635118),(487,14942272559708702466054),(489,103372308198005245206978582),(491,1612345298024603689),(492,1121514518809747640),(493,503635517382964187017044257030771962953738),(494,792356888744470835226753851424),(495,8301872570873602572304),(497,1504245710948802574),(498,30226724537062931430776866),(502,7464223872398003729398358012690466),(504,2535600814590652685734022853492770),(507,819739804778512417),(508,927843784329928762),(509,9298194897142962077738),(510,8486511180284925698087),(511,297136440615920120723518275616),(512,916150893189927583728709206114),(513,6936786505969716887691),(514,500954136914023236557900540666777157885984),(515,106393737087166692446355488),(519,1121523315305283751),(520,1032474637155697984122497769489),(521,106394769969700992501547040),(522,121509860958346),(523,792357796619918102712984354848),(527,8633778820476687441948),(528,9298212978621546463246),(530,9150512885652033036366),(532,76170222400688170847559697),(533,16442343474),(536,1504246261309063182),(537,1504246261309030414),(538,297136439988694782425258278944),(539,74961296860323655933444151),(540,9150422798817085030448),(541,4026794001),(542,1135043455740772409),(543,13355924648407215857675),(546,12986944727088460570656),(547,12415533088),(548,30226244885683270161145890),(549,1013430876263514256),(551,1360178899908419598),(554,1008892086827352125),(556,61478944993037620485479035282076688390),(559,413),(560,940939013525975996094567350301),(561,1008924526581522528),(562,76170813065816240798130263),(565,128658297176111),(568,828762946549137454),(569,1035951069262037025),(572,14429634695),(575,1360145915297783822),(576,111229477380744083554492463),(577,8486475167988299972808),(578,1053958323831988271),(579,69520097640877802478682159),(580,8486326530504804843567),(581,76473192009122788559372335),(582,69520097640877802478755887),(583,8486470661086043586694),(588,10268762158),(589,80273945772048),(590,10067517486),(591,69520097645399546329890863),(592,465521978879489530048764035118),(593,8486470650642897723439),(594,104581381609634144050708506),(595,126456119320623),(596,10335903790),(597,6936818045460759494702),(598,626468388938625793089275478063),(601,8633918497493259206703),(603,1035937326977835055),(604,1540279456911474710),(605,12618689922693643943958),(606,8486470661088258187311),(607,8486430116044812189743),(608,846779544618819726),(609,13892796462),(610,12618608822715979259926),(611,118207768829998),(613,91282164170820652770910246),(615,84672664100910),(617,79168595681312),(618,10537230382),(623,70730425516621523117793322),(626,569520125518051638359177748527),(627,1360166255457517582),(628,842267148361449518),(629,32438814507037),(631,9298280535913015992470),(632,14429937710),(633,10067435566),(634,12282028078),(635,12322906976431190171665),(636,1013378643756032056),(638,136904298832025),(639,55010072859615997037502518),(642,9335065929974877135021),(648,83572547788824),(653,1008919575892967457),(654,1116992773615460380),(658,1558296054712582170),(659,1558295504352788506),(666,12683960352),(669,1116979029653635192),(684,1135030815048302737),(685,123155772538913),(692,950361788238839958),(694,94912114086816708009779233),(697,1585320401323032608),(699,12415524896),(706,1917155),(719,15101263965),(725,68723436421137),(726,111230326025557510051192849),(735,1008920126051999777),(737,1139534414541709485),(739,128652524994609),(740,1053968769124950074),(742,85772108251169),(746,1117015858930720855),(756,12550643862),(757,13208413751161735798863),(760,129206643695786),(761,1067481768238997686),(763,138554371571884),(772,13356005718149921726543),(780,123155503128600),(798,1139547610627408053),(800,563008783803605040),(810,1053968768856514614),(811,463920795304517711),(826,76167713706561581011558432),(837,424),(840,14315123789751604543522),(843,15089887040847405711394),(844,7785300018),(847,3547451),(851,3318031),(858,202317388120111),(862,14794739135668052885538),(864,432),(868,114860719424487787185266717),(869,1585320401054588960),(870,76170960639791918406385712),(876,3547439),(877,116010826260627),(878,123155504037921),(879,8264798946442770391065),(882,3547447),(883,614054529363309102598229131288),(884,3350841),(886,3416379),(888,9298212941231439978587),(889,1135020366264647741),(892,4612167954169078341664),(893,68723436568618),(894,1139513522277163178),(896,3547457),(897,3187015),(898,1116994974383554617),(900,91277847448039477437923375),(902,80273610948709),(904,1035908187906162790),(905,8486470663288825004182),(908,936862531476611143),(909,702641815480746012),(911,1058448728984338571),(912,3481935),(913,3514703),(916,1116972981198831736),(920,3449175),(922,3514711),(924,1139547610358931637),(925,118209782194321),(926,927827290380279867),(927,8634004010904221769771),(928,3514715),(930,1053922586415644778),(934,32439284351002),(936,13892796561),(937,8486511163792654278743),(940,3449191),(942,3758358545),(943,103372345069028727178616854),(944,3416427),(945,3481963),(947,1842027226665984034),(952,1666400589724663858),(953,13892788359),(958,463918595676708878),(959,1117015860944019485),(960,3449203),(961,100616790794378),(962,896344759403363218234465411168),(965,139100771664029),(969,563003285842821152),(970,1441184320109936669),(973,481935743771099215),(975,13577857559734986276943),(977,846779546498138282),(979,76473745636648624875774153),(980,16980074653),(981,68727597662268),(982,420),(985,4026916896),(1003,684627416971264024),(1035,112443752373287389384835154),(1039,837749804301860922),(1043,927821796849270862),(1045,139100771729565),(1047,80273610948698),(1049,1008886590141939808),(1051,32989040082969),(1062,1139544861915447469),(1064,824243954093621272),(1065,139103322112157),(1069,13577731479838690967606),(1070,9298280535915499290824),(1071,7383589410300383433029353218596896),(1072,1657391190238683153),(1073,123708951314577),(1077,129205234262155),(1088,9150593984536695742522),(1099,27203930336646697224339496),(1118,24832032869),(1121,8634112167667311427626),(1125,916146359717779701518425276432),(1150,8634112140176970268700),(1153,1139547610359202005),(1155,196819561537571),(1157,111834272426525270594928690),(1159,1117019166458323040),(1160,13355924651156800397354),(1161,4026925088),(1162,8634112156669644849190),(1163,3449209),(1166,3383599),(1167,1035928528602734689),(1168,85768417263649),(1169,1121523315305160857),(1171,53332488618016),(1172,53332220182560),(1173,30789479956497),(1174,3481959),(1175,58830784872486),(1179,626472924513693461712236642456),(1180,57179906629649),(1181,66527366348848),(1182,886435798775119776134115835951),(1184,175925618925600),(1185,428),(1186,15975555966604409176111),(1188,15828342356412694454294),(1191,11142315338119512449038),(1192,544988886594871328),(1194,118209782169742),(1196,1441220604195176496),(1198,139104596893867),(1207,963850593868234838),(1208,32989308706842),(1210,8265118744350733107257),(1212,3514721),(1213,3579082724899838877728),(1214,9187577554574884929689),(1217,11807033199947459985440),(1218,175925887434799),(1220,4612167954170353262609),(1221,1134987379708313724),(1222,837755852756664378),(1223,824256598410469415),(1224,9298167921727169224736),(1225,1441220603389673501),(1226,837770698043064486),(1229,6936818045460759527558),(1231,68723436544032),(1232,1053968771675086944),(1233,136351656902713),(1234,837768498281513018),(1235,3481903),(1237,138554371711148),(1238,102814740168732),(1248,1657393389530382383),(1252,3416445),(1253,1117015865104793657),(1255,13893066891),(1256,12618036867212570648598),(1261,12550611091),(1262,824241204979908742),(1263,102814740168794),(1266,1695790),(1268,53332220174368),(1269,3383631),(1272,100617260679225),(1273,126450683011155),(1274,138550948626493),(1275,68722698223645),(1276,1035930179346415677),(1278,1135035759427665981),(1280,12282183827),(1281,129205167079563),(1282,108208011494538642077728847),(1284,9039742366815723110542),(1287,3481969),(1288,9335169522660099391660),(1289,138553498763357),(1291,120906233110589793607516210),(1293,1711436585998450748),(1295,1035927975893524519),(1296,58830784905258),(1302,1540281106246066198),(1304,1116992772810154000),(1306,50583642456090),(1307,53332488683552),(1308,1585320401054203921),(1309,1117021357562339383),(1311,166029410222094),(1313,96723215973965194959642656),(1315,1139547061006074073),(1316,13208332681418425950255),(1318,96723216208173269390852128),(1319,481917599413035034),(1321,11476877451),(1323,1657384043010449455),(1331,68727597662237),(1332,8486470663288824971398),(1333,100953792403944933616640014),(1334,14429905050),(1341,481918149437284378),(1342,8154397743114857177230),(1347,30790016974870),(1349,129758144315562),(1351,134702389682322),(1352,12349530259),(1353,100616455241875),(1355,1134986277444886544),(1356,9298280535913015877799),(1357,136903694032953),(1358,416),(1359,1008908581313396769),(1360,1116994972370288697),(1363,14228807835),(1365,1135044010866049236),(1366,10335953035),(1368,1504253408134668358),(1370,614087780320919616370755624992),(1371,118210788769938),(1374,15101264077),(1375,1117016417008984216),(1376,68723436552224),(1378,130872972157180921396854798),(1379,1135020362305347662),(1380,15101296841),(1381,12282175630),(1384,9298275974030614200352),(1385,4026990640),(1387,7785431122),(1389,53330005327897),(1393,13624287371),(1396,846820506821127387566534443087),(1400,26391433527334),(1403,1121520016703504534),(1404,1441220603993653277),(1405,1630371791766306890),(1406,842273747645841542),(1407,53198934853679317580349574),(1408,13892763793),(1409,84672462856331),(1414,436899196801646618),(1418,123155772473377),(1420,66524144853024),(1423,118209782366265),(1424,66527366414392),(1426,74961886975982336117243960),(1427,68727597785148),(1428,15101296721),(1431,9335043388333347782801),(1432,83016886444082),(1433,1121520017039089872),(1435,1612355193965133894),(1440,1892398),(1444,1040432681274531983),(1447,972895731307700371),(1450,1855536377958367264),(1452,1441182120482701337),(1454,1049465171444301974),(1456,36573806464478870050832398),(1457,14429593735),(1461,8117522241875204046988),(1474,221207),(1475,112443752373287389384572978),(1478,83568923975735),(1479,468418345470124064),(1482,3959660561),(1483,66498742345067553988214924),(1488,321),(1490,7261672134656253607546755973046351),(1491,481917599077490714),(1495,1630361895557636173),(1496,1711436585998573660),(1498,1040450275608289415),(1499,563003285909757984),(1500,202317387915281),(1501,842273197286178962),(1502,3758489632),(1504,101167351947411),(1506,202317387923503),(1510,6752206471939576045596),(1511,824244503850336284),(1513,127008090284167),(1515,11142527033691016134703),(1516,127006076756103),(1522,1139539913106481325),(1523,1139547609687875765),(1525,247605539200129040543652315146),(1527,968376736504135827),(1530,1121523865061089449),(1532,1441184319908610073),(1533,102816485294234),(1537,113812004118673),(1540,842273196279382070),(1541,123709823770769),(1543,50583642497050),(1544,103366643761299),(1547,12617998490),(1550,6899906535768877908119),(1553,13651113082135461191735),(1554,98416425255046),(1560,1558295504688332826),(1561,1396148323836420134),(1569,1139513521673158810),(1570,100615448510550),(1572,963870386017198219),(1573,824243403734728790),(1574,1040432681274458250),(1576,1925166),(1580,503638508511075218679651362702857299361826),(1582,12282183833),(1583,1228815),(1584,12282388627),(1585,139103322177693),(1587,75264635318065312367788238),(1589,1139544861848338604),(1592,127558852591782),(1596,1008891537675518010),(1601,1558296054712688666),(1602,1013422628717961364),(1603,968374534997622918),(1604,4026990624),(1605,968374534997680271),(1607,102266863665287),(1609,1135030815652741276),(1610,56826413423925238221193367),(1614,30789479899153),(1616,7896026203352466604166),(1617,138553297805468),(1618,138553566240924),(1619,15100256345),(1621,1121530463070388391),(1622,1585320401323024416),(1623,1657391190574424112),(1627,1139547610761617589),(1629,12765628834750780792858),(1630,6979977264),(1635,9150548933144977547322),(1637,3758481440),(1638,828762946549137542),(1639,1117015863091470423),(1640,1117015867252736089),(1641,12282282131),(1643,117112015798416),(1645,7896134288640320413774),(1647,8634085116382599127127),(1652,968376736503939206),(1653,8560298174177856389209),(1657,927841585306673206),(1661,10268844167),(1667,13872496536165609562167),(1669,995412625906122888),(1670,114912791191690),(1672,9298194954321929101383),(1673,12282208403),(1674,702640713217318928),(1679,1040433780853498025),(1683,837770147146121351),(1684,100615649910926),(1685,12618581870388051640342),(1689,103366643605651),(1703,6899906541816393212043),(1706,101167351849095),(1707,136903225057464),(1712,810742502202212376),(1715,84672462856327),(1716,927840490828922958),(1717,8486430115490425069607),(1721,8633913996085943459883),(1722,8264843986837359870045),(1724,47153494062834282639663137),(1727,84672664182919),(1729,114857251076358489888112700),(1731,175925887361056),(1734,166029410254886),(1735,136904298659993),(1737,96723363782084074471358512),(1750,411078048925814595148352666896638757109794),(1753,10537279627),(1758,123709555335313),(1763,927827291655487521),(1764,202317119479825),(1765,13651032017342168522807),(1777,9150639005135377129515),(1778,626472923775778648473661251736),(1784,9298122867041077305433),(1787,927820694115704847),(1788,1135035762783133774),(1792,69521167673662056447795350),(1800,8634085150470546735193),(1801,13892821131),(1802,14429913271),(1803,12282110087),(1807,827018908129880225243969806383),(1808,113809789468811),(1812,127005942538378),(1814,74961702814823761507975312),(1815,13893034119),(1816,837755300987248698),(1819,8486466127797655748697),(1824,1040449725516800150),(1832,5608467799828595679289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521636 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1114164852b078d 0xbc42268cad0ece 0x59c4588141119e 0x1d1c01a883b0036) (w 0x1e0414d821708be 0xd60f386430f5a 0x1894062897518cd 0x187c21f802308de)) (q (w 0x23244d082990c46 0x79c01a88db1156 0xb3433489e5003e 0x2a743b087ad0f02) (w 0x7e0b9829b0002 0xe3c03c81f70fe5 0xd647a88b711aa 0x2edc54b82c112e1))) (q (q (w 0x6ac01a834d0692 0x27940c2845f0ede 0x1e140b98001003e 0x5cc00f89e5030a) (w 0x7e0008a9d0ec2 0x62c0c480f506d1 0x2541ae8130806b 0x1c8c48580350102)) (q (w 0x1143d687811286 0x7c19589e50536 0x16ac3e5401f8002 0x11c0d2406391ea) (w 0x188c54e876102f6 0x43d687810b06 0xddc34440798536 0x32ec21885290c16)))) (q (q (q (w 0x189410f8051009a 0x188c30f849308fa 0x1e044a187410e46 0x178c2ee89110f5a) (w 0x1d841f785d30bc2 0x12441174141953a 0x13465d85270862 0xa4c5f5869700a2)) (q (w 0xfbc2e985e30282 0x1c8c4f2887f1222 0x2a743b089430e82 0x17244458887103a) (w 0x1bdc1bd8883111a 0x21fa026c00108be 0x134448860913ca 0x1d84445888d1106))) (q (q (w 0x319a026c001153a 0xd0403a405189f6 0x2934644816f0b8e 0x117c37b82cd1476) (w 0xbbc0b741418002 0x427d80bd18c6 0x15ec1e2813a817b 0x40c2688497047a)) (q (w 0x308c32b80ff0202 0x8c1d189d108ee 0x23440a08643017a 0xb3441f88b311e2) (w 0x250c3a087350e46 0x1e0414d82170ace 0xeaa05ec0010f5a 0x3140ec83c9087e))))) (q (q (q (q (w 0xbdc15a8b371642 0x1af43818787170e 0x2a743b087590d22 0x117c37b837b042e) (w 0x1eb43c085830c46 0x5061a283430536 0x69c41689111049 0x7cc074897082df)) (q (w 0x1b0434f845f0dee 0x242a074c29b0002 0x5042578299140a 0xb34144816f01d2) (w 0x1d843d687810eb2 0x3a614d8001153a 0xbbc5c685b312f9 0x10fc1d180c50b46))) (q (q (w 0x144011890b0532 0x188c30f846f0c4a 0x1e043ac82cd0b06 0xa6c54e87610f5a) (w 0x27cc294879a80a3 0x1fb4011850f0af6 0x233c17782f505a6 0x3a4028801b1162)) (q (w 0x1eb43c082cd017a 0x1344f286690536 0xa2200dc001003e 0x90a03cc2cd00f2) (w 0x23d446780630582 0x1e41cc80510046 0x27940c2801f059a 0x6e02680010036)))) (q (q (q (w 0x114039810b086d 0xb4448a401f80da 0x1f443f83a30532 0x4445888d1106) (w 0x29ac22888ca809b 0x20404a80518262 0x13414d890b006a 0x1e044a1872313ca)) (q (w 0x1b402280010f5a 0x1df43e6401b8036 0x285a01ac8b311e2 0x3ec1bf86bd053a) (w 0xbc451f8d8d0476 0x7542da85b91b0e 0x172449e888d1996 0xb3440e88871116))) (q (q (w 0x1b0436c845f0dee 0x43d687810eb2 0xbbc093404d8036 0x88c3f7813503aa) (w 0x117c37b82cd11e2 0x1e0414d82170dca 0x1b643d6801b009a 0x23dc32180010d82)) (q (w 0x117c37b8b1916b2 0x30ca03cc0010036 0xbe40ea870906da 0x96c6c640bd8536) (w 0xc4c1a1834506f6 0x1e410c8a4f05f2 0xb34026829b042e 0x1b0436c845f0dee)))))) (q (q (q (q (q (w 0x19a400d87ad0f02 0x188c1578ad6809b 0x4046c684b506fe 0x75452485b90206) (w 0x172449e888d072a 0x1b6416688871116 0x1eb43c087590d82 0x30a03cc01b0002)) (q (w 0x1bdc478801505ee 0x1a7c37286d908be 0x43d687810d82 0x1b403c86690036) (w 0x2e141964015809a 0x54061c219149e 0x6c026806d00f2 0x204220887e802b))) (q (q (w 0xe6c1f3842d0886 0x292457d89c1147e 0x1724446889103aa 0x1b6422f876f1116) (w 0x1d843d687590d82 0x5400d8001153a 0xb3416a8416809b 0x6c000845f0dee)) (q (w 0xfea03cc04d002a 0x2f614d8219017a 0xd240ea81db00d9 0x23e4478807904c2) (w 0xa6c10b80bd107e 0x1e0400d8015009a 0x1eb436c86e50d3e 0x2d0400ac0010d82)))) (q (q (q (w 0xac04486dc8037 0x17441ed402b812a 0x1bc61880550202 0x372c4a187410e9a) (w 0x1e040368477019e 0x69c189404d8f5a 0x16742ff835880ab 0x1bc27e888480df)) (q (w 0x250438282ef05b2 0xfb2037c45f0dee 0x224403cc5df06a6 0x2d6417887dd00de) (w 0x9f44a087b31632 0x1674166881d111a 0x117c3b786f7002a 0x2932037c0010036))) (q (q (w 0x9f45eb408984fa 0x293c0a486c10db2 0x117c37b82cd0112 0x117c37b8104817b) (w 0x1eb43c0829b042e 0x31636086d900aa 0xe5c064842b0d01 0xfb40e9804b0bba)) (q (w 0x25046c6894f0d22 0x1dbc37b827d06f6 0x1eb43c0821708be 0x86436086d900aa) (w 0xd141a18341149e 0x190c062829b05f2 0x54334859d017a 0x2f603780010036))))) (q (q (q (q (w 0xa6c10b81a311f1 0x2352062c7ad0f02 0x36340da81d3079e 0x1bec1a1834506f6) (w 0x31410c8a4f05f2 0xa6c10b80bd00aa 0x1b6422f86f700de 0x6c3d687810d82)) (q (w 0x295c14a406f8002 0xdfc2f182650bae 0x18ac081810106ae 0x261432881430b7a) (w 0x223c38288811a0e 0x1dbc37b87ad059a 0x1b0436c845f0f1e 0x22344438a9d0ec2))) (q (q (w 0x2f6442827d0002 0x8cc047803f00c9 0x3b45978151134a 0x35fc0a3855300ee) (w 0x33ec4c6403f953e 0x1e6c2ff887e80cb 0x2cbc441852908ee 0xa440ce8923134a)) (q (w 0x1efc05e8065007e 0x2a7c0a381990342 0x19a40368045110a 0xee201fc001111a) (w 0x31c07f857b0ebe 0x1e6c3df83df0a52 0x220c43f84f708ee 0xb34446803f003e)))) (q (q (q (w 0x250c39a8723002a 0x19a4037806d008a 0x436086d900aa 0x73415b401f8036) (w 0x36341a183450202 0xbe401fc04b065a 0x2ec1a88219149e 0x1eb43c082170db2)) (q (w 0x1b04372829b04d6 0x12e13e806d0002 0x1e0446884590099 0x253a026c06d0f5a) (w 0x86452782f9007e 0x85c36c827d009a 0xa6c13587ad0f02 0x1b400086c10dca))) (q (q (w 0x542ce8055003e 0x1bc00d86c10db2 0x22142ff86cc803f 0x6c00f827d002a) (w 0x143c2bf40158002 0xfc201fc2530776 0x1c145d882790816 0x110c00a803f111e)) (q (w 0x224413e89c10bbe 0x1dbc1668887111a 0x7c037845f0f3a 0x436086d900aa) (w 0x12c03740158036 0x6c36086d900aa 0x363c3f7403f802a 0x364c177804705ea))))))) (q (q (q (q (q (q (w 0x7c000845f0dee 0x1bc061803f002a 0x542b6801b002a 0x1b04372869f00de) (w 0x173c21840018036 0xb7c5dc808708a2 0x6e05c8728802b 0x1f4200fc99f11f1)) (q (w 0x6a01fc8f9002a 0x112c091841d06e6 0x12642a7885309aa 0x1f340ca880e8037) (w 0x1f2c0ff87c0808f 0x20040ff880c8097 0x12e036804b032a 0x39c716854f1591))) (q (q (w 0x66c3f9404d808a 0x7dc10340658fa2 0x1de09e87dc80df 0x19205cc4d50245) (w 0x12c108406f80de 0x2f671887aa8097 0x30e3e6819b0fdd 0x250c3a083291861)) (q (w 0x2a743b087ad0f02 0x2a843ae40c588ee 0x267c1c040c98f7e 0x122406d848681d3) (w 0xeba076c12112aa 0x13c51040fb817e 0x1a9c4378247011a 0x1b640da810b129e)))) (q (q (q (w 0xd0c1a2887b1346 0x117c36081d7039e 0x267c13e8ccb15e2 0x21e443a88770f66) (w 0x2064438803b1ae6 0x2794213800110ca 0x110c38c404f8bf6 0x24ec59b82191442)) (q (w 0x236c4d088dd04fa 0x1d642fd888511be 0x23c2046c9e50f5a 0x1dbc473888d01d2) (w 0x1b0436c805508be 0x4165508cca81d3 0xc0c18282550fe5 0x13ac1a08343068a))) (q (q (w 0x9f43d98ccb133e 0x43c082845f0ede 0x24404685fb0316 0x622046c9e5009e) (w 0x9f427588110a76 0x2364f2808d111e 0x221c44580fb103d 0xac411d894f0436)) (q (w 0x378c269824b01d2 0x26c092827d04ca 0x17ec0468081012e 0x2364f286c10db2) (w 0x3a6665898f1b19 0x2360468e2f009d 0x12240a4828f174d 0x416090895501f7))))) (q (q (q (q (w 0x11fa07dc0fb0319 0x2b8c43141238102 0x45c0618745024b 0x1d12093c18b1596) (w 0x25c04d80471a26 0xeea093c8dd024e 0x36cc4034135931a 0x2c9209ec6dd1066)) (q (w 0x62429d803909c6 0x39c0928bce8283 0xd1c428813d0282 0x52409a8a7b06de) (w 0x62c5658189022e 0x2794048812700da 0x4962fd804f011a 0x207c0ca8d130ff9))) (q (q (w 0x25c04d81230f7e 0x1b640488127024a 0x17ec027808d0d82 0x13e0278e2f13ca) (w 0x38bc41981170b7d 0x32f4206885e811b 0x72430f86470d6a 0x1a5c19187550ed6)) (q (w 0x1dbc36c87811b5a 0xd0c1a283030dee 0x332c22f86c10f5a 0x4e204bc27d0f66) (w 0x1ecc66586d90686 0x1fc204dc27d0d82 0x86404d412584ee 0x446b883111ba)))) (q (q (q (w 0x1f940ef87d2826b 0x43c58041398fe6 0x22420a0cb150ab6 0x13a05ec9f5017a) (w 0x29c3fd404f8bfe 0xac403c40a780d2 0x28e4065800280f3 0x86c00c861d0c3e)) (q (w 0x28fc2d4862509a2 0x8146558bf51b1a 0x1ce44ca849f0396 0x1b644a18979084e) (w 0x1eb43c087590d82 0x1efa00cc9e5009e 0x27d41a6898d0ea2 0x22342e480191122))) (q (q (w 0x117c489876f0bf6 0x332c717827d05de 0x2074432888b110a 0x19d200cc9e50002) (w 0x21b2065cdb31a26 0x21dc13e8af10482 0x50e4f280011ae6 0x20407080ed0199)) (q (w 0x363451f86250646 0xbbc4ca81cb1956 0x1ce47178ccb0f66 0x279436086d90286) (w 0x64076c5fb009e 0x37c40eb83a0828f 0x363404d845311aa 0x1b0436c8735133e)))))) (q (q (q (q (q (w 0x22f44a189790826 0x45c08786750092 0x41407d80cd01ea 0x15400f81230432) (w 0x1eb44c886d90f02 0x38bc4f280010d82 0x51c00c85fb0286 0x7e2bb8c4c8033)) (q (w 0xbbc0408bc11a51 0x6207dcccb158a 0x3ec36040198bfe 0x219207dc27d022e) (w 0x4162fd80010286 0x81409082f30199 0x3ec4ca849f090e 0x279466585c905de))) (q (q (w 0x13c0828e2f0bf6 0x13c082873901da 0x27d42ac812c81db 0x279422f86f7015e) (w 0x66076804f0032 0x29e00080a710c9 0x2be1a3841f0135 0x1d4200cc5ff0031)) (q (w 0x3e40468b01179a 0x5040b18d131c26 0xc446c7408d9c5e 0x1c6c138801081db) (w 0x66c00180491316 0xa7c4a78851002e 0xcbc1b88349068e 0x45c0a48a7b174e)))) (q (q (q (w 0x864091818b0312 0x1b0436c812700aa 0x17ec2b38e2f084e 0x401d808d00e6) (w 0xe4f2804f0032 0x5e133821d0865 0x1f6a00cc5c104bd 0x91c27687bd098e)) (q (w 0x21e40d9845f0156 0x349a024c0030002 0x244027c00703d2 0xf62024c0491682) (w 0x205c5de846f05de 0xe1c5fc87870ece 0x10041e280f70722 0x20643218655175e))) (q (q (w 0x12bc43b801d10e2 0x219422f86f7092a 0x2a743b087ad0f02 0xf745a080030002) (w 0x2ac22f89270dee 0x21dc00e88650092 0x40018cf318a2 0x2d0427f887480e7)) (q (w 0x314443b8073019a 0xc000886919e6 0x43c24e87d080e7 0x23647a87f30852) (w 0x101440680b90ea5 0x2b1c0468793064a 0x1d1c4948927057e 0x250c391845f0ede))))) (q (q (q (q (w 0x22dc5638bb68157 0x416001844d07f2 0xe4439d8ab10f81 0xd1c143876711fa) (w 0x24541e2858d052e 0x2b5c34c8c89177a 0x1894177839b0782 0x33c32e8665099a)) (q (w 0x1c8c3c084d1092a 0x250c3d68929124e 0x4840018a6908de 0x3744aa809506ba) (w 0x2d742b481cb091e 0x3144024808b14d2 0x1cc09080830006 0xb6c4ca40cf9682))) (q (q (w 0x48e188810f0712 0x134466d8ac703fa 0x49e0018929124e 0x6d2096c10f0939) (w 0xf941c58bbd07ae 0x1f8451b8bf902f2 0x35a411b812d026e 0x115c22981050e72)) (q (w 0x22c42c1812706ba 0x21fc4598825115a 0x1bdc0398b410116 0x3343d6875908be) (w 0x1240018c51019e 0x9d40ff87e4820b 0x2d0439c81231c22 0x48e268844d019a)))) (q (q (q (w 0x19041e182850565 0x136409180ab011a 0x27a46568309057e 0x1d64082844d04d2) (w 0x117c3d687470ede 0x314406780cd1682 0x12603980490006 0x48415c81eb091d)) (q (w 0x236a039c0030106 0x4437800306ce 0x237c3d687591682 0x21bc090807304de) (w 0xc14329408d8002 0x1f1c0968ccf0fce 0x2ae46f85ad121e 0x22ac000886f1682))) (q (q (w 0x33422f878f0ede 0x33e0248003011a 0xae407a89d11191 0x236c1d1892f0396) (w 0x250c39a80031156 0x2d0446e800110de 0x334067826f18a2 0x4024886f011a)) (q (w 0x332c54d8cbc8093 0x21e400e808d84fa 0xc0248cf312a2 0xad417f40cf8002) (w 0x13440ad81670ee2 0x380425b846f099a 0x1eb43c087590f66 0x1dbc1618b1f051e)))))))) (q (q (q (q (q (q (q (w 0x1b6402a827d08be 0xbbc17581cb0d82 0x2ada082c1211996 0xaa40df81050b5e) (w 0xbac04089551782 0x1b041778b1f158a 0x33c09080031996 0x2ada082c04904fa)) (q (w 0x48e0df8121096e 0xd6413f81550e79 0x8ec091859d189a 0x72c06d8d8d0552) (w 0x20417582e712aa 0x1ecc562805505de 0x1b0436c827d1996 0x484001804908be))) (q (q (w 0x36e0828643019e 0x416001873f10fd 0xab455a8cfb06b9 0x36c06680030092) (w 0x1b9a091c0cf0122 0xac444084dd068a 0x27a44a88cbd0402 0x48c2268ccb0f66)) (q (w 0x9f406d80cd0002 0x86404b41238092 0x22d441288ad0136 0x49e001800110fe) (w 0x9f44a8884307fd 0x16740938141889a 0x1f82091c0490246 0x43c6d98ceb02ea)))) (q (q (q (w 0x8140f281ad01ea 0xaa424f899505ce 0xc6439e87391a26 0xbbc001894310fe) (w 0x33402487b31996 0x16e43748306824f 0x32f415f83ff0306 0xac45aa844d13d2)) (q (w 0x1dbc1618ccb0f66 0x98a0a1c27d08be 0xd142ce85f9020a 0x1540a1887f024e) (w 0x1dbc36c82b10586 0x1b0466587b312f2 0x48c321894308be 0x406d80cd04fa))) (q (q (w 0x33e06780030092 0x36e040827d1589 0xbfc04b41238242 0xc143f3810f128a) (w 0x9f441888d710de 0x1dbc66586c1133e 0x132a093c7b308be 0x7940db81cb1b66)) (q (w 0x22ac39c849f132a 0x443780031a26 0x16742fc81348287 0x201c09388df0286) (w 0x1ecc36c82ef068e 0x22144c886c11996 0x1260008049019e 0x21fc00081050135))))) (q (q (q (q (w 0x33e00188ad104a 0x131c40382270fcd 0x2ac3e380cd0e76 0x283c380878f0b5a) (w 0x237c34586c108be 0x22ac442800110de 0xb1443d40ab8006 0x14a41a3885b1436)) (q (w 0x1fec2da876f0f3a 0x21d443c845f04a2 0x44328069003a 0x1eda082c0030092) (w 0x3245de8193050e 0x344c1778c5d0416 0x127424786db01ba 0x124041812114d2))) (q (q (w 0xc3608701020a 0x222c43087be8107 0x326001888f10fe 0x116c1fa83a901c5) (w 0x31459b83b7048a 0xad465789130c2a 0x22a414382830b06 0xc00087c11166)) (q (w 0x1c043b18a0f153a 0x24b42da89070d82 0x17ac3cf40c58d16 0x283c2da8c51018a) (w 0x1df2062c68b125a 0x22d43e780e398be 0x31624e8003018a 0xc144fc80b90fd9)))) (q (q (q (w 0x1f2c1438bbd1226 0x127406480c511e6 0x28b205cc68b141e 0x1312062c8a9084a) (w 0x3141d183d31c6e 0x3d408781278976 0x20c06688bd0172 0x250c3d687350f02)) (q (w 0x62a041c1050006 0x27e448940998132 0xb143de40b9850e 0x1b24489887b050e) (w 0x7443687fb068e 0x1e74000886500d2 0x1d04360869f08be 0x274441341059286))) (q (q (w 0x1ce40304135905e 0x2bfc139800d1582 0x33403e813500b2 0x3d408e81170242) (w 0x127415d8095025a 0x22c00189430e6a 0x3bc12e41438106 0x2c4497826d00f6)) (q (w 0x72c4aa838d1666 0xe6c1ea8c510a0a 0x15a406e84830cba 0x2bdc5ae84cd1556) (w 0x344c151800f169e 0x13ec03981210016 0x22c001845f0f3a 0x134454d8bbc801f)))))) (q (q (q (q (q (w 0x1efc32b82871b92 0x1dbc001887f1106 0x3d4071407b88be 0x135409a88270022) (w 0x1cf421d408b9a26 0x1e52058c0030f82 0x1edc1a3814d06c6 0x282432f40dd8f8a)) (q (w 0x2ef404085b305de 0x374143877d1b92 0x2c422f876f0dee 0x2e543e240e380f6) (w 0x38c07a89d1100a 0x1ec027808b0162 0x4140a1800f019a 0x20c00189430e6a))) (q (q (w 0x2e406e400f8092 0x1cc0908d13093a 0x1c04445800110ea 0xfa4224404f8d82) (w 0x2fe426b84e11226 0x1fb44fc84b90a4e 0x4b41a780f50292 0x443a849d0576)) (q (w 0x22c4471883b1116 0x1cd436087010006 0xb22039c9430e82 0x314421a88f1073a) (w 0x1cc3e5828708a2 0x190c02780cd13e6 0xc458883b1116 0x20c024800f119e)))) (q (q (q (w 0x135427a831e801f 0x2a84329404f9a26 0x12740968121198e 0x223c44580c90b6a) (w 0x1c440ff80cc80e7 0x1d14643882f104e 0x1354129844309ea 0x12203dc0031a26)) (q (w 0x22e0078083814e 0x1d2053c5eb0759 0x1cf44cf8347074e 0x283c43f88b50632) (w 0xd0466580030d16 0x1d6024800f0f66 0x223c08a830507bd 0x31c72840b98092))) (q (q (w 0x344c6d980cb0e52 0x29c4fc40cb9c2e 0x267c1a380cb1022 0x385406680750172) (w 0x22c3d98ccb05de 0x283c02480a5001e 0xae203ac68b125a 0x12f455b848f0062)) (q (w 0xbfa018c0030242 0x1a2c507806308ca 0x112c24082c680c7 0x18c2a78853074e) (w 0xb0c66582b10002 0x269c02a827d141e 0xd1c4cf80030d16 0xc406687b3068a))))) (q (q (q (q (w 0x18e024800f0116 0xeb405884f71009 0x387c03187b713f2 0x267c1a38031019a) (w 0x332c50787210192 0x3c001868b0f66 0x71a018c0750116 0x27d4177818f05ba)) (q (w 0x18e1a787b31996 0x1d6018800f0092 0x99a045c5a11271 0x372404383e30b42) (w 0xc43f888b0f7e 0x2e5c165865e814b 0xa342d98c85083a 0x335c6ab8cbd01ca))) (q (q (w 0x29e1298d8f0886 0xf8c133808b13f1 0x29c3db80b1010e 0x283c02480a5068e) (w 0xd0426982ef04fa 0x1a2c4d387210496 0xc007803100ea 0x20c018cb41001f)) (q (w 0x31745a48aca80eb 0x25c0928c588107 0x1eb43c08ccb0562 0xc8c10c8345133e) (w 0x1a2c50782c30136 0x20c55087b304fa 0x1a2c17789a700aa 0x3c2ce80011996)))) (q (q (q (w 0x1eca03ac03100ea 0x283c13e82c3015e 0x54446408b8d16 0x33c04580978f7e) (w 0xbbc03180a70bf2 0x1543d98ccb0682 0x3c2ce800104fa 0x283c4a187230092)) (q (w 0xc403a868b134e 0x25c43f400f8006 0x43c25d40318006 0x1b4253848701ea) (w 0x1cd4024c0010076 0x22ac46d83a31286 0x244055806d0006 0x4007803b1c2e))) (q (q (w 0xac13e8b6080c7 0x11cc1ae8acb0102 0xc28d86dd049a 0x4007803b00da) (w 0x1314062402b80c6 0x18e03682c509a2 0x19c2e686c900c1 0x1bb44e4806300e6)) (q (w 0x283c39a8741122e 0x1a2c4a187ad153a 0x13c07a812d0006 0xaec08b8e17063e) (w 0x4007803b093a 0x110c5e2404f8056 0x1fc523857d0bba 0xc7a030c2c5018e))))))) (q (q (q (q (q (q (w 0x3174565805b094e 0x1b242e640639c2e 0x3d46d982ab00fa 0x124243831f1a22) (w 0x27240308063094e 0x1cd43a089170dda 0x250c3d68a9d141e 0x385c001806d0d16)) (q (w 0xac000800f0076 0x7440264049809e 0x12c0208b28809f 0x283c026801b008e) (w 0x14ec056401b8d16 0x2b2c0408035164e 0x1ca2023c06d18ba 0x39c5938d1309aa))) (q (q (w 0x1bc1a480470186 0x1a2c50780c90036 0x3c01d84f50006 0x1240158c510002) (w 0x28c0e58c8e8037 0x2b2c040805b09ce 0x3c01d800318ba 0x16d449c40478002)) (q (w 0xc143f687b50fc2 0x387c023806512b2 0x269c39086f70192 0x13c345845f141e) (w 0x9f4007800300da 0x11e015801b0092 0x2b2c4a280810069 0xd245934035821e)))) (q (q (q (w 0xd4061804d00ca 0x269c39080311c3e 0x1b434586c1141e 0x3c00180010076) (w 0x12400d804704fa 0x72c51f401b8056 0x20402d831f19a6 0x401d8c5d1596)) (q (w 0xae007868b134e 0xc66898db3063d 0xc45a0802b0ab5 0x3c01d801b1c2e) (w 0xbbc041402b8002 0x11844c280bd0272 0x18403389f50322 0x1d0437689c90dee))) (q (q (w 0x250c54e845f141e 0x385c018806d0d16 0xec00d802b1682 0x3e2015c001001e) (w 0x344c62e815517b2 0x3c01d8b150dba 0xc6015801b0002 0x2b2c02d8bd90145)) (q (w 0x6c5a0800318ba 0xac00780010076 0xbbc68f8106806b 0xe6c63885b30872) (w 0x1b44a187350976 0x72c000800f0076 0x61c04080f509ce 0x19418f81550072))))) (q (q (q (q (w 0x269c073804d1a26 0x9f40018bd90d16 0xec00d80311682 0xd4015800f0002) (w 0x2a4402d8ccc8037 0xae1888c5d1596 0x58c689819f0279 0x385c01586190ab6)) (q (w 0x11c4714848c8063 0x554188810f1596 0x2c5436e8d1318ba 0xd6000803b0062) (w 0xe60b58ca7181d 0x62c0a480f50b9a 0x2a44666808f155a 0xac01a834f00da))) (q (q (w 0x401d801b1c2e 0x27444fc4047801e 0x3d41dd85cd0e7a 0xc2538487130a) (w 0x1cd4000803b1c2e 0x1b422f86f71286 0x1640068afe8093 0xaec04a811702c2)) (q (w 0xc3c1858049093a 0xd41a7804705de 0xec00d8e170056 0xe2006c00f0002) (w 0x2ab40c5814901ea 0x17341778e29011e 0x1b422f86f7130a 0xec5a08e170056)))) (q (q (q (w 0xd3c18d89f50002 0x3c00d800d006a 0x4746aa818a801b 0x10745b58155199a) (w 0x3b46ab846d051a 0xe61298cd71a26 0x401d8c5100f5 0x1fc2254047806a)) (q (w 0xd041a48c8500ca 0xbbc13e8375014a 0x344c01c830b01e2 0x335c000803b01da) (w 0x283c006803504a6 0x1bdc3458721134e 0xc00d800f08be 0x11e00d800f008e))) (q (q (w 0xd04032807f0181 0x184c2ee8ad312b2 0x9f422f86f70ede 0x110c07680771682) (w 0x3401c82ef04a6 0x401d801b006a 0x39c0238003001e 0x6c01a800d01da)) (q (w 0x6000800f0076 0x1b7a001c91f1065 0x1b7430c8e171b66 0x13141d18e36801b) (w 0x1fb2007c0c50976 0x6e3f087e513a2 0x201ac9491285 0xa8400040478642)))))) (q (q (q (q (q (w 0x12e1ad80008093 0x202cc22b0001 0x57c000405b8462 0x18e199800080c3) (w 0x2032c1570001 0xce4000406f82ba 0x1d619e800080e7 0x203bc33b0001)) (q (w 0xcfc000407b86c2 0x20e19b800080fb 0x2029c0530001 0x8a4000408b845a) (w 0x25e1af8000812b 0x204dc3350001 0x277c00040a593b6 0x2ae2428000814f))) (q (q (w 0x2057cbe50001 0x302400040b197ce 0x2f660880008173 0x2060c48b0001) (w 0x11c63c40c5982e 0x32e64a80008193 0x2066ccb70001 0x8e400040cf8406)) (q (w 0x38e674800081bb 0xd5a072cd4f0001 0x12840004047808e 0x3be251800081db) (w 0x2078c4ab0001 0x266c00040f9895a 0x41e0ee8000820b 0x208ac9ad0001)))) (q (q (q (w 0x2fbc00041258966 0x4e62f48000825b 0x209ec7a30001 0xa9400041439406) (w 0x5361748000828f 0x20a8c78b0001 0x34cc00040a98152 0x55e38f800082ab)) (q (w 0x20adc5f30001 0x21ac000415d8b86 0x586172800082bf 0x2035c06b0001) (w 0x2eec00041638982 0x5be415800082cf 0x20b9c6fd0001 0xf2c00040fd81fa))) (q (q (w 0x3ae075800082eb 0x20bdcbfb0001 0x13a400041838f52 0x64e6018000830b) (w 0x20cac4f10001 0x2bf40004199939e 0xbe01780008337 0x2016c02d0001)) (q (w 0x310c000419d983a 0x2600480008343 0x1ef2000c4630001 0x115447041a38876) (w 0xe0018728834b 0x21a20d3ca8f18d5 0x6ae43a886d1222 0x2f605e81a700e5))))) (q (q (q (q (w 0x20020d3ca051151 0x2a9a0dac21313d2 0x230a0dbc4c91206 0xa3c03b41bf9bf2) (w 0x14c0178184838f 0x73e2988c0e8393 0x8c0fd814f0365 0xc320a7c19518a2)) (q (w 0x22ac1d1829908ee 0x236c46488dd0367 0x1cc43c0814f10de 0x314401189e50f5a) (w 0x136c32b414f832a 0x7ec0218dc71242 0x1946bc40438306 0x12640528099030e))) (q (q (w 0xd417d80f5093a 0x2794011803b01a6 0x11dc10440d3832a 0x34c2ea84db0ad6) (w 0x279405d80230086 0x10e0ca8c51029e 0x10c46d81b31191 0x27943d687310f02)) (q (w 0x31440a780bb0076 0x32ea021c1950046 0x78441340bb8a62 0x1840a48115014e) (w 0x2740c640d380de 0x6ce048814f823a 0x73e45481cf1001 0x18403784f50005)))) (q (q (q (w 0x191456b40038366 0x24b423b86570b46 0x232446e868b0b06 0x314445d88db0746) (w 0x279400188df1156 0x156a001c043032a 0x1374095400d801a 0x4ae09a87108087)) (q (w 0x6c084818502cd 0x8c021818701ea 0x27940ca89430e6a 0x4d6021801a8213) (w 0x274267818d01ea 0x27944a181090e6a 0x320a084c1950046 0x1940a480a71aea))) (q (q (w 0x23420d9c06f00c2 0x14a42ee8c0f010a 0x4d2042c0b1019a 0x4f2066c0f5021a) (w 0x3454058828706ee 0x2c61ae89270a52 0x6cc39a80cd09e5 0x4244f289430e82)) (q (w 0x8f2084c1950046 0x3fc08083cd02f2 0x1e6c39187410206 0x250c4d082150592) (w 0x314423b865711ba 0x232441888d710de 0x279446d88ab0746 0x8c00186430212))))))))) (q (q (q (q (q (q (q (q (w 0x6740c640ff832a 0x2a440b0849b0392 0x322448982ef050e 0x3c4029802e8203) (w 0xc080834100ea 0x2a44238402f81fe 0x2740d9896e80a7 0x1d041a0827301da)) (q (w 0x6544a18c89177a 0x724177806f00c2 0xbc030806f00a6 0x1b72017c00301fe) (w 0xbc01884f50056 0xde2001c00301fe 0x1a43fd887b06aa 0xbe0d588768057))) (q (q (w 0x71a076cba10055 0x29441340f18682 0x28404e8131001e 0x62422180f50102) (w 0x654254857f030e 0x1cd439189e50046 0xc0ca8c511286 0x5242cf8c0e801f)) (q (w 0x69c0118003001e 0x3144345892d13ca 0x2ba4079400f832a 0x1d145d2882681e7) (w 0x29424c80a101ff 0x3d404c80f30316 0x3c268801d02b2 0x1e3c49681a708ee)))) (q (q (q (w 0x117c34587ad0e6a 0x31444f280231286 0x2043be400f832a 0x62424d88270e22) (w 0x7605284990952 0x26626181950046 0x1442050c0f5024d 0x2cc2079c379106e)) (q (w 0x6c17a883701e2 0xbc04e818d01ea 0x8c0b3820f030a 0x1a2c3b189430e6a) (w 0x3c662889e5032a 0xd0400d88370345 0x1cd40c6816301ea 0x3cc01741019286))) (q (q (w 0x1f403b820f0682 0x1a2c3b186c10e02 0xa3c028890a805f 0x3c40808081005e) (w 0x1e044a187230576 0x2794628801d0f5a 0x1f8200ec1950046 0x29a017c6f3106e)) (q (w 0x15ec24c8529181e 0x1042028c1490a1e 0x22a43e283eb0bc2 0x303c023889711a2) (w 0x15ec5de8529047e 0x138426b883705ea 0x3d401a801b09a2 0x63c18d818b0886))))) (q (q (q (q (w 0x19a44a18735153a 0x7d407081a90526 0x21463582570c4a 0x1d0406a820f0136) (w 0x1e0445e81491286 0x31444f280510f5a 0x654011800f003a 0x78a00dc00302ea)) (q (w 0xde46b087d704e6 0x2f41a0804b106e 0x6a023c6c10e02 0x5d40238185013a) (w 0x1d0406a806f00c2 0x279402881491286 0x8c007801d18a2 0x1bc200dc003032a))) (q (q (w 0x11e6078c3107de 0x23544028b8d15f1 0x250c3a0802f008e 0x14400d86c10e02) (w 0x524001802301aa 0x27944a1874100ca 0x6540078c51003a 0xd0410780ca8037)) (q (w 0x328c6c181bf01d6 0x11b4294807f0262 0x15fc55e857b0886 0x1c8c011803509a2) (w 0x3d422f879d1286 0x61c0c483f70102 0xc0ca82bb0132 0x7662889e50036)))) (q (q (q (w 0x14a407a875f0af5 0x17340738c0f093a 0x5240ca802300a2 0x6c001801d00ca) (w 0xe00789430e6a 0x7ba007c1e90359 0x28d41e288a71052 0x14a409d8c830a4a)) (q (w 0x284200dc9430e82 0x2a4a00ec04900c6 0x1e0c0c2818d04da 0x1f4001814f0116) (w 0xbc254819a805f 0x25ba017c003029e 0x1bc030810701fe 0x1a2c49689e509ea))) (q (q (w 0xc017819518a2 0x29c0de896e80a3 0x4740958c4480ff 0x274038408581ea) (w 0xbb4073819b177a 0x250c39a8085093a 0x72400782ef0622 0x18403789e500a6)) (q (w 0xc028802f00ca 0x5cc0bd81c48007 0x2d04001400f80fa 0xbe2d986108007) (w 0x14634589a704c9 0x27ac00b40538102 0x2e3c37b85b3123a 0x65a00bc27d1282)))))) (q (q (q (q (q (w 0x10545454071861e 0xb402c80af0bde 0x22e02c81a0810b 0x1344177840f02c1) (w 0x26622686cb002e 0x46c0558e410259 0x2a40248a10813b 0x7b41de8c708093)) (q (w 0x1b6422781608157 0x26400b874f05de 0x12c31e401784fa 0x163c2c886b48097) (w 0x58454c81f08133 0x2be0018ccb05de 0x1dbc46d838111bd 0x55407440bd88be))) (q (q (w 0xd04039820f035e 0x32e0cd80030f66 0x59a024c0fd0091 0x9c05140e9835e) (w 0x3e2075c189030e 0x3c60018189011e 0x454413844d0265 0x2d8c0788061014e)) (q (w 0x1f9a000c0cf0002 0x4a4079c1b516b2 0x309418e84c909a2 0x1b0438080030182) (w 0x40629a807681ff 0xc07f800b054e 0x359a07fc5f90096 0x40114103823e)))) (q (q (q (w 0x2cc64340018bf2 0x2f0462640b3813a 0x25ec04082ef1896 0x200c2268531002e) (w 0x2cc45388b91176 0xc038814d188a 0x402000c0010bf2 0x2ce08c871301be)) (q (w 0x55c059810301d1 0x2d643eb40df8006 0x40603780610172 0x3ce360870101e5) (w 0x47c0db84d10252 0x40e36087010202 0x40c67d8111091d 0x8c23580df00de))) (q (q (w 0x37e0c180010006 0xb432c80971099 0x25540718e15036e 0x25e07781211916) (w 0x2364f484d10119 0x25c45388bb089a 0x60c00080df08d6 0x17400740018006)) (q (w 0x140c0c689230146 0x400180ff0222 0xa9c060400f8046 0x3c04bc005000e) (w 0x3e2fc804b0006 0x32405381330229 0x2d603780b501bf 0x5f40c084230d09))))) (q (q (q (q (w 0x1ec0e082a701a2 0x6405a800f02de 0x41ae80030046 0x3e2fc804b0b0a) (w 0x53400cc0eb0005 0x21c00b407b80e2 0xd7445388bb0f86 0x2ed41068c4c802f)) (q (w 0x5c04e8c870156 0x17e40078071029a 0x59a007c0010006 0x140c0db40178166) (w 0x5c06f8103023e 0x8c06c820f02a2 0x22ea00bc35d04fa 0x321a043c8a7011a))) (q (q (w 0x484536806108f2 0x3c00b84bf010e 0x6001800106ba 0x1441a0820f0279) (w 0x634040827d0f66 0x3c400580c1184a 0x3e00180970006 0x337c3e980bb0fcd)) (q (w 0x3cc5ac8b8d026e 0x3540d98cfb1996 0xc0c1800f0292 0x1c044a18741095e) (w 0xd04125400f8d82 0x21e1538077002f 0xc0518c250319 0x2c0608007011b)))) (q (q (q (w 0x73a04bc003010e 0x4f410784df07fe 0x524032824b0682 0x3c13e835d012e) (w 0xc36086d900aa 0x3e40358d66813b 0x2ae00181470182 0x3134059c2ef1281)) (q (w 0x17e400180ab00de 0x3132055c071029a 0x9f403d806f088e 0x274038814d0156) (w 0x17e402586c10e02 0x432180030b3a 0x3341fe8d8c80f7 0x59c074820f1ace))) (q (q (w 0x1b644a187350006 0x83c029409d8d82 0x14e1a0807502c6 0x1c0404e827d1b0e) (w 0x400181570d82 0x12c007409d80f6 0x8943e9400f8002 0xff46b58a1f0086)) (q (w 0x1b0436c8d8d00a2 0x379409e404384fa 0xd041778043041e 0x6cc67d8d871996) (w 0x250c36087410e02 0x60c007809d0292 0x1ec00084af0006 0x59c10780d8801f))))))) (q (q (q (q (q (q (w 0x2760ab80188087 0x27404bc04b012d 0x83c058409d801e 0x139404e806501b2) (w 0x4001800f04fa 0x1ac0c6400f80f6 0x32a047c143011e 0x359a04ec6c10db2)) (q (w 0x11ac047809d023a 0x23e001807b001e 0x250c3a080850365 0x5c0af408580c2) (w 0x276001846b013a 0x23c04e808b0059 0x1ec007846b010a 0x1c6a000c0030002))) (q (q (w 0x1be2007c98b1326 0x1e44fe407b86aa 0x9f46c38ccb0842 0x35c09c818d0102) (w 0x1dbc380812501d2 0x1b0436c805508be 0x167400086430006 0x8d203ccaad0bf2)) (q (w 0x59c15380858386 0x1e4003808b824a 0x1e600185f9155a 0x23e001808d0249) (w 0x23c0058a5302cd 0x21a047c5f900f2 0x140038167010a 0xc03c85f9011e)))) (q (q (q (w 0x9f402987b280f3 0x216049818880a7 0xc0298aad01d1 0x2c0464087810a) (w 0x364107816700fa 0xc043827d00f2 0x1c13e8042811b 0xc03c8087011a)) (q (w 0x1bcc65681a48087 0x284c4a189790f66 0x10c043c06500f3 0x2552021c0010006) (w 0x23e360808d8246 0x37200fc01f0005 0xd0403a8077012a 0x1b04380827d06f2))) (q (q (w 0xc0218071003e 0x45c05982e6803f 0x36c0c6409598c2 0x25400f409d823a) (w 0x10c00186c10e02 0x2740008043015e 0x21c02180030d82 0x92a000c0030002)) (q (w 0xa9c03b834101e2 0x400185fb0096 0x1fcc4c987d2803f 0x20a021c94105ea) (w 0x3a03bc1af0362 0x1da007c193155a 0x3c12583410332 0xc00f86c10e02))))) (q (q (q (q (w 0x14c001400f8002 0x622007c00f003f 0x3e000800f013e 0x28dc23a8adb01ed) (w 0x2c3413e8457181e 0x37c3868d75146a 0x52406480b9014e 0x14e037806500c2)) (q (w 0x1a1405b802514f9 0x4f431d824f0602 0xd0417789370152 0xc67d87b31996) (w 0xa9c1d9809f00c2 0x9603785fb0096 0x14a407082cf080d 0x83c342862515e2))) (q (q (w 0x2a409e824f12ba 0x9f412584d30682 0xa9c4a18979004a 0x1bc2fd804b0bfe) (w 0x190c02983b30046 0x96000800f0006 0x1ecc46a83551009 0x8c0128a13181e)) (q (w 0x1940a480010766 0xc321800f00a6 0x36341078082801f 0x58471081cb05c2) (w 0x3ec1a082ef00ee 0x38bc00187b31996 0x3c00086c10db2 0x321c607896e804b)))) (q (q (q (w 0x19403780a71aea 0x38bc012814900c2 0x59a000c001001e 0x20413e8051041e) (w 0xdfc708400f8312 0x236c69580510bf2 0x754149819f04fa 0xb5c54381cd03a6)) (q (w 0x2fc052861905ea 0x1b943c088bd001e 0x250c36087ad0e6a 0x61c07a803b008a) (w 0x3e00181890102 0x1d040d940258002 0x2c542ad894319f6 0x1b72029c06d00ca))) (q (q (w 0x61c012810f0062 0x272a000c00100a6 0x16741248ccb0282 0x96001800103f2) (w 0x1dc13e80a50515 0xc3d983410332 0x332a018c0250002 0xd2c08680879346)) (q (w 0x400180250062 0x41c58c80b8804b 0x15cc4a8877e8063 0x25e466589cb0a3a) (w 0x117451840959286 0x332c14589cb19f6 0x194018809504fa 0x960008003004a)))))) (q (q (q (q (q (w 0x22d44548153114d 0x264048859d0282 0x2c0a04ac45f0ede 0x543f387c7021e) (w 0x22ac46f88dd060a 0xd04082815f012a 0x1ecc39186d90ede 0x250c360845f1996)) (q (w 0x940008003011e 0x1ecc1a08104811f 0x17fc04840958006 0x3d40878cd11a56) (w 0x1cd404680951c42 0x400189430d82 0x1b02046c025011e 0x63413e8081158a))) (q (q (w 0x94001808d023a 0x23e2238e14811b 0xd744a8816d1189 0x2460da8cd119f6) (w 0x24445d83650179 0x19a402a8099189a 0x1d0436c876f05de 0x1b0422f8bbd00f2)) (q (w 0xc13e808f1286 0x184037831f0292 0x40468065004a 0x184037831f1c5e) (w 0x60008025011a 0x3e0008053001d 0x3c5008c5d0019 0x3a2000c00100a6)))) (q (q (q (w 0x9ec1bb400d82ae 0xc0088077001f 0x14e02e8166804b 0x1de002808501d5) (w 0x142029c0530115 0x1e603e820f04fa 0x61c0c48c250102 0x36203ec1570006)) (q (w 0xddc0af408d84fa 0x9f436086d90196 0x25a03ec07d0006 0x1f40438001025e) (w 0x1c0402140918006 0x25613e86c101da 0xa03dc53900f5 0x1f4204ac001012a))) (q (q (w 0x25e4958c89077e 0x24404a409d85de 0x1a417a8cca8123 0xc000820b0122) (w 0x9f4021802a80d3 0x1a60348ca08057 0x2c0c380d70249 0x1a603e80690006)) (q (w 0x174645801700e9 0x2554067812113ba 0x27c40b8808280eb 0x1a40cd81af035a) (w 0xc038846a8123 0x5e00b804880e3 0x23143e181770fc5 0x5340388016812b))))) (q (q (q (q (w 0x5e0008aad0006 0x83c0c6806b0105 0x72c1338af10102 0x1b641a082ef02c2) (w 0x9f4360824b177a 0x83c072409f8006 0xd4c03382630806 0xac41a082cd13ee)) (q (w 0xfe01f88b68157 0x19c2ce80a10271 0x26401f89f70156 0x1541258bbd012a) (w 0x1cd43918aad04fa 0x1dbc36086d91286 0x5c04f807508be 0x1f40348091155a))) (q (q (w 0x5e0348a010006 0x5c3a881990049 0x1400c4017803e 0x22c2fd8017010a) (w 0x5c00380050006 0x4741a58076800b 0x160018017000a 0x61c086800d00a5)) (q (w 0xc62e8189014a 0xcc4694005800a 0x492003c86d0fca 0x1e4001400d984a) (w 0x9c5568c250102 0x2daa00bc1870312 0x39c4d585f70726 0x2a2c0358259009e)))) (q (q (q (w 0x50c02b805f18ba 0xc051815700b6 0x61c0c480270002 0x17ec00280c5002e) (w 0x261417780388033 0x1b04380800101ce 0x312403580830682 0x9c051805d008a)) (q (w 0x62400b8003030e 0xbc2d8401f800a 0x13401f81cb0bbe 0x20413e84e70186) (w 0x7c09384bb0736 0x1142c280f50002 0x1c8c0c48017030e 0x1b0436c89430e6a))) (q (q (w 0x64001845f0ede 0x14a002c00500da 0x28c005800518ba 0x61c0c480270006) (w 0x32002c019002e 0x6640c38189004e 0x160018019000a 0x6bc0dd836b00e5)) (q (w 0x19403081b10372 0x15ea005c00500de 0x3d401a84d110ba 0x24c5b1818b0046) (w 0xc6c652800b1c2e 0x400280650bf2 0xc18f8030801b 0x5e002806f00c2)))))))) (q (q (q (q (w 0xb14268816b000d 0x3d470b8b630046 0x6600080930316 0xc00b8e17010d) (w 0x6443eb4017801a 0x7e0378061022a 0x9f4380816906e9 0x1b403386c1181e)) (q (w 0x385c00c89a30b9a 0xc0068017003e 0x5e00280650292 0x6bc008800f00e5) (w 0x1bc03080030362 0x1e9c225400f800a 0x17c4545817f08da 0x184000818f1a1a))) (q (q (w 0xb40464019800a 0xc00c820f00b2 0x39c01540198bf2 0x400fc6c10e02) (w 0x39c00780190006 0x9600b800500ca 0x4740c5809d1aa9 0x39c0078019004a)) (q (w 0xc00b800500ca 0x39c2698002804b 0x268c00b800500ca 0x39c2694027804a) (w 0x252017c9a300ca 0x134c04783271c3e 0x117c391876f0496 0x9c2fc827d1286)))) (q (q (q (w 0x39c2e580030cd2 0x9400b800500ca 0x25c4fb843c804f 0x194073827d00ce) (w 0x5c01280270063 0x8a00bc0050006 0x4040218b6301aa 0x250c36087410e02)) (q (w 0x22da012c14900ca 0x11c64188010a72 0x1d04012806d0b9a 0x9603281491286) (w 0x9e3a280d31315 0xc18d80251c2e 0x1403780610002 0x6c6fb4033802e))) (q (q (w 0x364028868517a6 0x574107824f02fe 0x92c1a080a900e6 0x12c00982a70132) (w 0x1bc0a4827d0202 0x19401980e70002 0x117c3b786c10e02 0xac0018017000a)) (w 0xc00086c10e02 0x14032803301ce 0x27 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,224),(1,46),(2,154),(3,1116992773347295319),(4,9334876754598251790471),(5,2064518),(6,136904969928849),(7,9664774176),(8,657604719695413264),(9,136903023575192),(10,111233499189733038693408785),(11,15772270744),(12,9335174026810690240647),(14,76473708729628785370300571),(15,76170628490295711594840111),(17,14362787926),(18,623992509561157413078748504111),(19,76170960639774879265144966),(22,136901479989383),(23,9150404800914471911471),(24,9298275991079554777135),(25,136903023329425),(27,8154438276061863305367),(29,12214255649),(30,65289816583986525561307271),(32,1139532212229767201),(35,856730678145897709939758587930),(36,76473708729651875718553647),(37,139104932937909),(48,1269899),(49,12685041819),(50,1286299),(51,138555109376028),(54,704545),(55,1269907),(56,1121524963901628585),(61,4612167953618449989661),(63,7018293143486995630733646770520090),(68,96723216208173269390843936),(75,9297861653860079493152),(77,12684976283),(78,9297992264852248584224),(81,7600707155339020124207),(83,10402971738),(86,1116978479159509025),(99,139103321661585),(105,927826744383086699),(110,100617327837352),(115,85772108693537),(118,9298172423124954775584),(126,139103321907373),(131,136349844815992),(133,139103322103961),(137,824256599686324359),(138,10402971676),(151,139103322169489),(157,139103322218696),(165,65289816507438526236926088),(173,130307833036982),(178,940939006552516678362864033821),(199,139104932864208),(214,91819019944070),(216,98416089710726),(232,1139539913441746977),(259,1134992877669023777),(264,85771571380257),(282,1053936882281431087),(292,9150512902143968927776),(350,116560246309013),(354,139103322177681),(394,139104932864207),(395,1139539913442271385),(399,1116993322700849286),(446,4612167954170420371473),(547,12415533088),(549,1013430876263514256),(559,413),(594,104581381609634144050708506),(631,9298280535913015992470),(636,1013378643756032056),(654,1116992773615460380),(684,1135030815048302737),(864,432),(876,3547439),(896,3547457),(913,3514703),(928,3514715),(930,1053922586415644778),(953,13892788359),(1003,684627416971264024),(1043,927821796849270862),(1173,30789479956497),(1185,428),(1217,11807033199947459985440),(1220,4612167954170353262609),(1221,1134987379708313724),(1272,100617260679225),(1304,1116992772810154000),(1313,96723215973965194959642656),(1315,1139547061006074073),(1331,68727597662237),(1374,15101264077),(1375,1117016417008984216),(1381,12282175630),(1384,9298275974030614200352),(1408,13892763793),(1502,3758489632),(1541,123709823770769),(1543,50583642497050),(1574,1040432681274458250),(1609,1135030815652741276),(1614,30789479899153),(1643,117112015798416),(1661,10268844167),(1669,995412625906122888),(1758,123709555335313),(1803,12282110087),(1815,13893034119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521636 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x1f5c00889f11939 0x3f406e802d035a 0x1bc030800100e2 0xcc0018017000a) (w 0x14e44c4401b8026 0x1d1441380111316 0x1bc03080a7022a 0x18462684ee8057)) (q (w 0x47404e800500de 0xc00280650056 0x1bc03080268057 0x4c00d802a804f) (w 0x14032803301ce 0x56c5234013802e 0x8c0038c0f0a52 0x385c03f4007957e))) (q (q (w 0xb144a18741000e 0x1bc0308149025e 0x40098017000a 0x9470b831e8037) (w 0x1bc03080030036 0x6e0098017000a 0x6c009802f0005 0x27c44954023800a)) (q (w 0xc0d881ad0022 0x194073806f00c2 0x741764025800a 0x47400481e501fa) (w 0x8c07e8235004a 0xc00b80610002 0xc4002801b0026 0x1400180130036)))) (q (q (q (w 0x74400c800e8027 0x3600680010026 0x4340c580211a15 0x340058c93002f) (w 0x14032850f0af6 0x11b2006c0010026 0x15fc0078cd7007a 0x31c18b81d1157a)) (q (w 0x4c002806f00ca 0x2b44076400f8002 0x290c28e836d06aa 0x663608701012e) (w 0x84417b84f9181d 0x1b401d80ad040e 0x141c15e401b8032 0x760a2813f05c6))) (q (q (w 0x81c108816500cd 0xbbc04b806d015a 0x117c3a0879d003a 0x84014801b1286) (w 0x2c0868cfb0316 0x524001800d001e 0x4009800500ca 0xf84223814a8017)) (q (w 0x4ec020827d0096 0x143c0c7857b0a8e 0xc005800500ca 0x360008013018e) (w 0x9245de80151461 0x250c391827d0112 0x1dbc36086d90e02 0x106c225400f88be))))) (q (q (q (q (w 0x1042bd857d148e 0x2c0028065001e 0x3400080c70006 0x44c004400f8026) (w 0x2b2c031809b0146 0x34007804901fa 0x140308003018e 0x2600580010026)) (q (w 0x1bc03080d30e89 0x14a43a084a5002e 0x143c2bd8c931286 0x4c00280650292) (w 0x36004800b0002 0x8440b280471001 0x3e03680ad040e 0x1e740138cfb0032))) (q (q (w 0x5244a1845f0e82 0x33ec013401580ca 0x1d043ce800e802f 0xbbc4a1845f012e) (w 0x28c0108029003a 0x540878acb002e 0x4c0058009001a 0x1840a480010006)) (q (w 0x2004c00500ca 0x22005c009062a 0x4bc003400d8bf6 0x2400281491b7a) (w 0x260a003c00d0002 0x1c0400380e704fa 0x2c03280030d82 0xdc5804007800a)))) (q (q (q (w 0x2e6de8c0b08ce 0x1c0058e2f0049 0x1e0008009000a 0x2e0328559003d) (w 0x4543a2807b1315 0x340058e2f014e 0x39c03780610006 0x400480070ab2)) (q (w 0x1d12001c00500ca 0x17ec008844306fa 0x19428785590afe 0x42c037898b0a72) (w 0x1dcc053811500c2 0x1400480010006 0x262c29c8a66800f 0x454030810b00de))) (w 0x1dcc0038107014e 0x1400480010006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h56 h57 h59 h61 h79 h80 h95 h96 h97 h109 h119 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521636 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3949,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z985 18),(R (R Z1900 u97 97) u109 109),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z300,Z4054,Z300,Z300⟩,(R u56 (R u32 Z1197 32) 56),Z2094,(R (R Z3225 u125 125) u128 128)⟩,⟨Z528,(R u32 Z1411 32),Z2258,Z3619⟩,⟨(R u79 Z761 79),(R u34 (R u1 Z1666 1) 34),(R (R Z2487 u80 80) u128 128),Z3837⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3989,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1046,(R u98 Z1949 98),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨(R u79 Z346 79),Z4093,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1262,(R u98 Z2152 98),Z3341⟩,⟨(R u79 Z557 79),Z1447,(R Z2297 u61 61),Z3684⟩,⟨(R u32 Z797 32),Z1754,Z2604,Z3875⟩⟩,⟨⟨⟨Z185,Z4008,Z185,Z185⟩,(R u18 Z1089 18),(R Z2006 u111 111),(R Z3016 u121 121)⟩,⟨⟨(R u1 Z417 1),Z4118,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1325 82),Z2205,Z3495⟩,⟨(R Z613 u80 80),Z1500,Z2344,Z3739⟩,⟨(R u82 Z909 82),(R Z1795 u97 97),Z2681,Z3906⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4032,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1130,Z2041,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z460,Z4140,Z460,Z460⟩,Z1381,Z2232,Z3575⟩,⟨(R Z669 u109 109),Z1536,(R u63 Z2394 63),Z3803⟩,⟨Z948,(R u98 Z1838 98),(R u56 Z2756 56),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3953,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1008 82),(R u34 Z1910 34),(R u56 Z2872 56)⟩,⟨⟨Z316,Z4058,Z316,Z316⟩,Z1211,(R (R (R Z2115 u97 97) u109 109) u121 121),(R Z3229 u128 128)⟩,⟨(R u79 Z539 79),Z1423,Z2265,Z3635⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u34 Z1719 34),(R (R Z2539 u97 97) u121 121),Z3848⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3995,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1057,Z1959,(R u57 Z2968 57)⟩,⟨⟨Z377,(R Z4104 u109 109),Z377,Z377⟩,(R Z1286 u121 121),(R u98 Z2160 98),Z3392⟩,⟨Z568,Z1464,Z2329,Z3704⟩,⟨(R u18 (R u1 Z838 1) 18),Z1766,(R (R Z2620 u55 55) u59 59),Z3881⟩⟩,⟨⟨⟨Z194,Z4016,Z194,Z194⟩,(R u82 Z1103 82),Z2016,Z3087⟩,⟨⟨(R u1 Z424 1),(R Z4124 u109 109),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1332 82),(R (R Z2219 u111 111) u123 123),Z3505⟩,⟨Z618,(R u32 Z1504 32),Z2368,Z3761⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1801 34),(R Z2699 u120 120),Z3911⟩⟩,⟨⟨⟨Z261,Z4038,Z261,Z261⟩,(R (R Z1155 u31 31) u55 55),Z2052,Z3177⟩,⟨⟨Z486,Z4144,Z486,Z486⟩,(R Z1391 u123 123),Z2240,Z3587⟩,⟨Z687,(R Z1548 u96 96),Z2446,Z3813⟩,⟨Z960,Z1854,(R u56 Z2769 56),Z3932⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3959,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1025,Z1929,(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨Z330,Z4064,Z330,Z330⟩,Z1236,(R u34 Z2122 34),Z3319⟩,⟨(R u79 Z545 79),Z1430,Z2269,Z3642⟩,⟨(R u32 Z789 32),(R u98 Z1737 98),(R u34 (R u18 Z2560 18) 34),Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3999,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1069,(R Z1982 u55 55),(R u57 Z2975 57)⟩,⟨⟨Z395,Z4108,Z395,Z395⟩,(R u18 Z1299 18),Z2174,Z3428⟩,⟨Z588,(R (R Z1473 u31 31) u61 61),Z2333,Z3719⟩,⟨(R u82 (R u65 Z864 65) 82),Z1777,(R Z2644 u123 123),Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4022,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),(R u56 Z2021 56),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z4128 u109 109),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1355,Z2223,Z3536⟩,⟨Z638,(R u32 Z1514 32),Z2374,Z3765⟩,⟨Z926,(R u34 Z1813 34),Z2719,Z3917⟩⟩,⟨⟨⟨Z277,Z4042,Z277,Z277⟩,(R Z1176 u95 95),Z2065,Z3197⟩,⟨⟨(R Z509 u66 66),Z4153,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u32 Z1395 32),Z2249,Z3596⟩,⟨Z705,(R u32 Z1620 32),(R Z2458 u64 64),Z3827⟩,⟨Z966,Z1867,Z2799,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3983,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1038,(R u98 Z1942 98),(R u57 Z2921 57)⟩,⟨⟨(R u79 Z340 79),Z4085,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1247,(R u34 Z2134 34),Z3331⟩,⟨(R u79 Z551 79),(R Z1442 u96 96),Z2281,Z3670⟩,⟨(R u32 Z793 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2586 82) 98),Z3866⟩⟩,⟨⟨⟨Z159,Z4004,Z159,Z159⟩,(R u18 Z1077 18),(R u119 Z1990 119),Z2991⟩,⟨⟨(R Z403 u80 80),(R Z4114 u109 109),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u82 Z1316 82),(R Z2193 u59 59),Z3488⟩,⟨Z601,(R (R Z1495 u95 95) u125 125),Z2339,Z3726⟩,⟨(R u82 Z902 82),Z1789,(R u56 Z2654 56),Z3899⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4026,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1120 82),Z2029,Z3113⟩,⟨⟨(R u65 Z447 65),Z4134,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1367 u31 31) u59 59),Z2228,Z3543⟩,⟨Z650,Z1532,(R Z2380 u109 109),Z3787⟩,⟨Z937,(R u98 Z1828 98),(R (R Z2726 u55 55) u61 61),Z3922⟩⟩,⟨⟨⟨Z289,Z4048,Z289,Z289⟩,(R u56 Z1189 56),Z2077,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z516,Z4161,Z516,Z516⟩,Z1403,Z2254,Z3615⟩,⟨(R Z720 u80 80),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2482 u111 111) u128 128),Z3831⟩,⟨(R u18 Z972 18),Z1877,(R u127 (R u119 Z2843 119) 127),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3950,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z998 82),(R (R Z1903 u97 97) u109 109),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z304,(R Z4055 u109 109),Z304,Z304⟩,(R u32 Z1199 32),(R (R (R Z2111 u97 97) u109 109) u121 121),(R (R Z3226 u125 125) u128 128)⟩,⟨Z532,(R u32 Z1412 32),Z2259,Z3620⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u34 (R u1 Z1668 1) 34),(R u57 Z2499 57),Z3840⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3991,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1048,(R u98 Z1950 98),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z349,Z4099,Z349,Z349⟩,Z1264,(R u98 Z2154 98),Z3378⟩,⟨Z558,Z1452,(R Z2299 u61 61),Z3686⟩,⟨Z830,Z1763,(R (R Z2615 u55 55) u59 59),Z3877⟩⟩,⟨⟨⟨Z187,Z4013,Z187,Z187⟩,(R u18 Z1093 18),Z2011,Z3071⟩,⟨⟨(R u1 Z420 1),Z4119,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1328 82),Z2211,Z3496⟩,⟨(R Z614 u80 80),(R u32 Z1501 32),Z2345,Z3745⟩,⟨(R u82 Z910 82),(R Z1796 u97 97),Z2682,Z3907⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4033,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1151 u31 31) u55 55),Z2042,(R Z3121 u123 123)⟩,⟨⟨Z469,Z4141,Z469,Z469⟩,(R Z1388 u95 95),Z2233,Z3577⟩,⟨Z671,Z1545,(R u63 Z2396 63),Z3806⟩,⟨Z949,(R u98 Z1839 98),(R u56 Z2757 56),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3954,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1009 82),(R u34 Z1916 34),(R u56 Z2875 56)⟩,⟨⟨Z319,Z4059,Z319,Z319⟩,Z1214,(R (R (R Z2116 u97 97) u109 109) u121 121),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z541,Z1424,Z2266,Z3637⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2541,Z3849⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3996,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1058,Z1962,(R u57 Z2969 57)⟩,⟨⟨Z378,Z4105,Z378,Z378⟩,(R u18 Z1290 18),(R u98 Z2161 98),Z3397⟩,⟨Z572,(R (R Z1469 u31 31) u61 61),Z2330,Z3706⟩,⟨(R u18 (R u1 Z840 1) 18),Z1768,(R u119 Z2626 119),Z3882⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4017,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1107 82),(R u56 Z2017 56),Z3091⟩,⟨⟨(R u1 Z426 1),(R Z4125 u109 109),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1334 82),(R Z2220 u123 123),Z3517⟩,⟨Z625,Z1510,Z2369,Z3762⟩,⟨Z917,(R u34 Z1802 34),Z2700,Z3912⟩⟩,⟨⟨⟨Z262,Z4039,Z262,Z262⟩,(R u119 Z1162 119),Z2055,Z3194⟩,⟨⟨Z491,Z4149,Z491,Z491⟩,(R (R Z1392 u95 95) u123 123),Z2241,Z3589⟩,⟨Z692,(R Z1552 u96 96),Z2448,Z3817⟩,⟨Z961,Z1855,Z2778,Z3933⟩⟩⟩,⟨⟨⟨⟨Z88,Z3960,Z88,Z88⟩,Z1027,(R u98 Z1932 98),(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨(R u79 Z331 79),Z4079,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u57 Z1239 57),(R u34 Z2125 34),Z3325⟩,⟨Z546,Z1436,Z2271,Z3644⟩,⟨Z790,(R u98 Z1739 98),(R u34 (R u18 Z2561 18) 34),Z3860⟩⟩,⟨⟨⟨Z141,Z4000,Z141,Z141⟩,Z1071,(R Z1983 u55 55),Z2977⟩,⟨⟨(R Z400 u80 80),Z4109,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u18 Z1303 18),Z2179,Z3434⟩,⟨Z590,Z1479,Z2335,Z3721⟩,⟨(R u82 (R u65 Z866 65) 82),Z1779,Z2647,Z3886⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4023,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1114 82),(R u56 Z2025 56),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z441 65),(R Z4131 u109 109),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1363 u31 31) u59 59),Z2224,Z3539⟩,⟨(R u79 Z645 79),(R u32 Z1515 32),Z2375,Z3773⟩,⟨Z934,(R u34 Z1815 34),(R (R Z2721 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨Z282,Z4043,Z282,Z282⟩,Z1182,(R u57 Z2067 57),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z510 u66 66),Z4156,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 Z1399 32),Z2250,Z3602⟩,⟨Z706,(R u32 Z1623 32),(R Z2459 u64 64),Z3828⟩,⟨Z967,Z1868,(R Z2800 u120 120),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3984,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1039,(R u98 Z1943 98),(R u57 Z2922 57)⟩,⟨⟨(R u79 Z341 79),Z4087,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u57 Z1248 57),(R u98 Z2145 98),Z3333⟩,⟨Z554,(R Z1443 u96 96),Z2285,Z3672⟩,⟨(R u32 Z794 32),Z1746,(R u98 (R u82 Z2587 82) 98),Z3868⟩⟩,⟨⟨⟨Z172,Z4005,Z172,Z172⟩,(R u18 Z1081 18),Z1991,Z3003⟩,⟨⟨(R Z404 u80 80),Z4115,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u82 Z1319 82),(R Z2195 u59 59),Z3489⟩,⟨Z607,(R (R Z1496 u95 95) u125 125),Z2341,Z3733⟩,⟨(R u82 Z903 82),Z1790,(R u56 Z2664 56),Z3900⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4027,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1121 82),(R u56 Z2030 56),Z3117⟩,⟨⟨(R u65 Z449 65),Z4135,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1369,Z2229,Z3564⟩,⟨Z652,Z1533,(R u63 Z2385 63),Z3789⟩,⟨Z938,(R u98 Z1829 98),(R Z2751 u125 125),Z3923⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4049,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u32 Z1190 32),(R u57 Z2080 57),Z3220⟩,⟨⟨Z520,Z4167,Z520,Z520⟩,Z1404,Z2255,Z3616⟩,⟨(R Z721 u80 80),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3832⟩,⟨(R u18 Z981 18),Z1881,(R u127 (R u119 Z2846 119) 127),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3951 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1000 82),Z1905,(R (R u119 Z2855 119) u120 120)⟩,⟨⟨Z306,Z4056,Z306,Z306⟩,(R u56 (R u32 Z1200 32) 56),(R (R Z2112 u97 97) u109 109),(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z533 u15 15),(R u32 Z1413 32),Z2261,Z3632⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u34 (R u1 Z1669 1) 34),Z2511,Z3841⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3993,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1051,Z1955,Z2965⟩,⟨⟨Z353,Z4101,Z353,Z353⟩,Z1273,(R u98 Z2157 98),Z3384⟩,⟨Z562,Z1453,(R Z2300 u61 61),Z3688⟩,⟨(R u18 (R u1 Z833 1) 18),Z1764,(R (R Z2616 u55 55) u59 59),Z3879⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4014,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1094 18),Z2013,Z3085⟩,⟨⟨(R u1 Z421 1),Z4122,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1329 82),(R (R Z2217 u111 111) u123 123),Z3498⟩,⟨(R Z616 u80 80),(R u32 Z1502 32),Z2354,Z3756⟩,⟨(R u82 Z912 82),Z1799,Z2693,(R Z3908 u109 109)⟩⟩,⟨⟨⟨Z244,Z4034,Z244,Z244⟩,(R (R Z1153 u31 31) u55 55),Z2044,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z471,Z4142,Z471,Z471⟩,(R (R Z1389 u95 95) u123 123),Z2235,Z3579⟩,⟨Z674,Z1546,(R u63 Z2399 63),Z3809⟩,⟨Z951,(R u98 Z1840 98),(R u56 Z2767 56),(R Z3930 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3955,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1011 82),(R u34 Z1917 34),(R u56 Z2878 56)⟩,⟨⟨(R Z322 u15 15),Z4060,(R Z322 u15 15),(R Z322 u15 15)⟩,(R (R Z1230 u96 96) u120 120),Z2117,Z3317⟩,⟨(R u79 Z543 79),Z1428,Z2267,Z3639⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1735 98),(R u34 (R u18 Z2551 18) 34),Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3997 u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1063,Z1971,(R u57 Z2971 57)⟩,⟨⟨Z383,Z4106,Z383,Z383⟩,(R u18 Z1293 18),(R u98 Z2163 98),Z3399⟩,⟨Z573,(R (R Z1470 u31 31) u61 61),Z2331,Z3716⟩,⟨(R u82 (R u65 Z859 65) 82),Z1769,(R u119 Z2627 119),Z3883⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4018,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1108 82),(R u56 Z2019 56),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4126 u109 109),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1341,(R (R Z2221 u111 111) u123 123),Z3521⟩,⟨Z628,(R u32 Z1512 32),Z2370,Z3763⟩,⟨Z922,(R u34 Z1810 34),Z2707,Z3913⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4040 u109 109),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1167,(R Z2060 u120 120),Z3195⟩,⟨⟨Z497,Z4150,Z497,Z497⟩,(R (R Z1393 u95 95) u123 123),Z2242,Z3591⟩,⟨Z702,(R u32 Z1617 32),Z2453,Z3823⟩,⟨Z963,Z1860,Z2787,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3981,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1032,(R u98 Z1936 98),(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨(R u79 Z334 79),Z4081,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1241,(R u34 Z2128 34),Z3327⟩,⟨Z548,Z1440,Z2273,Z3651⟩,⟨(R u32 Z791 32),(R u98 Z1740 98),(R u98 (R u82 Z2577 82) 98),Z3861⟩⟩,⟨⟨⟨Z146,Z4002,Z146,Z146⟩,Z1072,(R Z1984 u55 55),Z2978⟩,⟨⟨(R Z401 u80 80),Z4112,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u18 Z1306 18),Z2185,Z3437⟩,⟨Z595,Z1481,Z2336,Z3722⟩,⟨(R u18 (R Z900 u2 2) 18),Z1780,(R u56 Z2652 56),Z3895⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4024 u109 109),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1115 82),(R u56 Z2027 56),Z3111⟩,⟨⟨(R u65 Z443 65),(R Z4132 u109 109),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1364 u31 31) u59 59),Z2226,Z3540⟩,⟨(R u79 Z646 79),(R u32 Z1516 32),(R Z2376 u109 109),Z3774⟩,⟨Z935,(R u98 Z1826 98),(R (R Z2722 u55 55) u61 61),Z3920⟩⟩,⟨⟨⟨Z287,Z4044,Z287,Z287⟩,(R u32 Z1184 32),(R u57 Z2070 57),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z512,Z4157,Z512,Z512⟩,(R u32 Z1400 32),Z2252,Z3613⟩,⟨(R Z718 u80 80),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2460 u64 64),Z3829⟩,⟨Z970,Z1872,(R Z2802 u120 120),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3985,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1043,(R u98 Z1944 98),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨(R u79 Z343 79),Z4088,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u57 Z1251 57),(R u98 Z2148 98),Z3335⟩,⟨(R u79 Z555 79),(R Z1445 u96 96),Z2289,Z3680⟩,⟨Z795,Z1751,Z2594,Z3873⟩⟩,⟨⟨⟨Z176,Z4006,Z176,Z176⟩,(R u18 Z1083 18),(R u119 Z1994 119),Z3004⟩,⟨⟨(R Z405 u80 80),Z4116,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u82 Z1322 82),(R Z2196 u59 59),Z3491⟩,⟨Z611,(R (R Z1497 u95 95) u125 125),Z2342,Z3735⟩,⟨(R u82 Z906 82),Z1792,(R u56 Z2665 56),Z3901⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4028,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1126,(R u56 Z2031 56),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4136,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1370,Z2230,Z3572⟩,⟨(R u79 Z656 79),Z1534,(R u63 Z2388 63),Z3799⟩,⟨Z940,(R u98 Z1836 98),Z2753,Z3924⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4051,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u56 (R u32 Z1191 32) 56),(R u57 Z2083 57),Z3222⟩,⟨Z521,(R u32 Z1406 32),Z2256,Z3617⟩,⟨Z722,(R (R u32 Z1632 32) u64 64),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3833⟩,⟨(R u18 Z983 18),Z1882,(R u127 (R u119 Z2847 119) 127),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3952,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1007 82),(R u34 Z1906 34),(R u56 Z2871 56)⟩,⟨⟨Z310,Z4057,Z310,Z310⟩,(R u56 (R u32 Z1202 32) 56),(R (R Z2114 u97 97) u121 121),(R Z3228 u125 125)⟩,⟨(R Z534 u15 15),Z1418,Z2262,Z3633⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u34 Z1716 34),(R (R Z2538 u97 97) u121 121),Z3847⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3994,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1052,Z1958,(R u57 Z2966 57)⟩,⟨⟨Z374,Z4103,Z374,Z374⟩,(R Z1285 u121 121),(R u98 Z2158 98),Z3388⟩,⟨Z565,Z1455,(R Z2302 u61 61),Z3697⟩,⟨(R u18 (R u1 Z836 1) 18),Z1765,(R (R Z2619 u55 55) u59 59),Z3880⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4015,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1095 18),(R u56 Z2014 56),Z3086⟩,⟨⟨(R u1 Z423 1),Z4123,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1331 82),(R Z2218 u111 111),Z3500⟩,⟨(R Z617 u80 80),(R u32 Z1503 32),Z2367,Z3758⟩,⟨(R u82 Z914 82),(R u34 Z1800 34),(R Z2696 u120 120),Z3909⟩⟩,⟨⟨⟨Z249,Z4036,Z249,Z249⟩,(R (R Z1154 u31 31) u55 55),Z2046,(R Z3123 u128 128)⟩,⟨⟨Z472,Z4143,Z472,Z472⟩,(R (R Z1390 u95 95) u123 123),Z2236,Z3582⟩,⟨Z675,(R Z1547 u96 96),Z2435,Z3810⟩,⟨Z952,Z1852,(R u56 Z2768 56),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3956,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,(R u34 Z1922 34),(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨(R u79 Z328 79),Z4063,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1235,(R u34 Z2119 34),Z3318⟩,⟨(R u79 Z544 79),Z1429,Z2268,Z3641⟩,⟨Z788,(R u98 Z1736 98),(R u34 (R u18 Z2557 18) 34),Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3998 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1064,(R Z1979 u55 55),(R u57 Z2972 57)⟩,⟨⟨Z386,Z4107,Z386,Z386⟩,(R u18 Z1297 18),Z2170,Z3427⟩,⟨Z575,(R (R Z1471 u31 31) u61 61),Z2332,Z3718⟩,⟨(R u82 (R u65 Z862 65) 82),Z1770,(R u119 Z2639 119),Z3884⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4020,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),Z2020,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),(R Z4127 u109 109),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1343,(R (R Z2222 u111 111) u123 123),Z3524⟩,⟨Z637,(R u32 Z1513 32),Z2371,Z3764⟩,⟨Z924,(R u34 Z1811 34),Z2710,Z3916⟩⟩,⟨⟨⟨Z275,Z4041,Z275,Z275⟩,(R u119 Z1174 119),Z2064,Z3196⟩,⟨⟨Z498,Z4152,Z498,Z498⟩,Z1394,Z2247,Z3593⟩,⟨Z704,(R u32 Z1618 32),(R Z2456 u64 64),Z3826⟩,⟨Z964,Z1866,Z2788,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3982,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1037,(R u98 Z1938 98),(R u57 Z2920 57)⟩,⟨⟨(R u79 Z335 79),(R Z4083 u109 109),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u57 Z1242 57),(R u34 Z2131 34),Z3328⟩,⟨(R u79 Z550 79),(R Z1441 u96 96),Z2275,Z3661⟩,⟨Z792,(R u98 Z1742 98),(R u98 (R u82 Z2583 82) 98),Z3864⟩⟩,⟨⟨⟨Z158,Z4003,Z158,Z158⟩,Z1076,(R u119 Z1987 119),Z2981⟩,⟨⟨Z402,Z4113,Z402,Z402⟩,Z1311,(R Z2191 u59 59),Z3451⟩,⟨Z599,(R Z1494 u95 95),Z2337,Z3725⟩,⟨(R u82 Z901 82),Z1782,(R u56 Z2653 56),Z3896⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4025,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1119 82),(R u56 Z2028 56),Z3112⟩,⟨⟨(R u65 Z446 65),Z4133,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1366 u31 31) u59 59),Z2227,Z3542⟩,⟨(R u79 Z647 79),Z1525,(R Z2377 u109 109),Z3784⟩,⟨Z936,(R u98 Z1827 98),(R (R Z2724 u55 55) u61 61),Z3921⟩⟩,⟨⟨⟨Z288,Z4045,Z288,Z288⟩,(R u32 Z1187 32),(R u57 Z2076 57),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z515,Z4160,Z515,Z515⟩,(R u32 Z1401 32),Z2253,Z3614⟩,⟨(R Z719 u80 80),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2472,Z3830⟩,⟨(R u18 Z971 18),Z1874,(R Z2805 u120 120),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3986,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1044,(R u98 Z1948 98),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨(R u79 Z344 79),Z4091,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u57 Z1254 57),(R u98 Z2151 98),Z3339⟩,⟨(R u79 Z556 79),(R Z1446 u96 96),Z2294,Z3682⟩,⟨(R u32 Z796 32),Z1752,Z2598,Z3874⟩⟩,⟨⟨⟨Z184,Z4007,Z184,Z184⟩,(R u18 Z1087 18),(R u119 Z2000 119),(R Z3015 u121 121)⟩,⟨⟨Z406,Z4117,Z406,Z406⟩,(R u82 Z1323 82),Z2200,Z3493⟩,⟨(R Z612 u80 80),(R (R Z1499 u95 95) u125 125),Z2343,Z3737⟩,⟨(R u82 Z907 82),(R Z1794 u97 97),Z2671,Z3902⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4029,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1129,Z2039,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4139,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1375,Z2231,Z3574⟩,⟨(R u79 Z658 79),Z1535,(R u63 Z2390 63),Z3800⟩,⟨Z941,(R u98 Z1837 98),(R u56 Z2755 56),Z3926⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4053,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u56 Z1192 56),Z2086,(R (R Z3224 u125 125) u128 128)⟩,⟨Z522,(R u32 Z1407 32),Z2257,Z3618⟩,⟨(R Z723 u80 80),(R u34 (R u1 Z1663 1) 34),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3835⟩,⟨(R u18 Z984 18),(R (R Z1899 u97 97) u109 109),(R u127 (R u119 Z2849 119) 127),Z3947⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
