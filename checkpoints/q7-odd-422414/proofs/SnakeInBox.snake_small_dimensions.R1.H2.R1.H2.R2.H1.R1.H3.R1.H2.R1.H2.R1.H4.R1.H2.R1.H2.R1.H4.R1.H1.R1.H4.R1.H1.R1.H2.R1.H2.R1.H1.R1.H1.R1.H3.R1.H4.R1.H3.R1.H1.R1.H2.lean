import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155659) (lf 3288719377) (lf 119311374647496) (lf 3162439)) (node (lf 7674638247921714299016) (lf 33539064422427) (lf 133056343867619) (lf 3178869)) (node (lf 51131384569883) (lf 14430101703) (lf 7315529777) (lf 133051376877596)) (node (lf 335911) (lf 1712209) (lf 3482023) (lf 827456))) (node (node (lf 13490069641) (lf 63225610002451) (lf 104576584825608357357961242) (lf 3359063)) (node (lf 47832447000599) (lf 103366643826842) (lf 1612345298024710182) (lf 3383707)) (node (lf 10551960965571011592206) (lf 8560262142083443769480) (lf 13651140116928103333938) (lf 12214255651)) (node (lf 90067113590792198824411146) (lf 50033618231379) (lf 3490079) (lf 15369617486))) (node (node (lf 112161729937549) (lf 499765) (lf 6241820701) (lf 3490145)) (node (lf 1253401) (lf 12684992669) (lf 128108541542568) (lf 9664503824)) (node (lf 319523) (lf 128657491853515) (lf 1103514964915290292) (lf 117659421818926)) (node (lf 11879686315) (lf 133055538430163) (lf 3359023) (lf 15436914790))) (node (node (lf 113811198713999) (lf 12282282134) (lf 6376087631) (lf 3457387)) (node (lf 50029859659795) (lf 1876181) (lf 130307900137643) (lf 10201374744)) (node (lf 10846928735012546469922) (lf 14832738445) (lf 16443613405) (lf 128655075131446)) (node (lf 1360112928808026126) (lf 9003002018649834406036) (lf 3522875) (lf 1360112928808026126)))) (node (node (node (lf 1368201) (lf 4362477609) (lf 1794139) (lf 3162443)) (node (lf 1812127763) (lf 67623924949019) (lf 860261) (lf 3375481)) (node (lf 103914386186389) (lf 5436416071) (lf 202317387923504) (lf 102265185058846)) (node (lf 11879653543) (lf 5436465225) (lf 3293449) (lf 16241279040))) (node (node (lf 92919001391241) (lf 92487031319405306755432466) (lf 121510733439131) (lf 3490135)) (node (lf 10256777044238889312274) (lf 1548349) (lf 1044962122311188646) (lf 3506559)) (node (lf 87421577519247) (lf 50033081278475) (lf 133605898215603) (lf 13825064995)) (node (lf 129205167038635) (lf 63228026216531) (lf 3227941) (lf 119861129461846))) (node (node (lf 25840603766799) (lf 16443154611) (lf 121510733455517) (lf 3195235)) (node (lf 7969714099905612644488) (lf 581699) (lf 59930565173323) (lf 133050571571216)) (node (lf 10773348927599370633250) (lf 7315497035) (lf 8255332443) (lf 126455514972206)) (node (lf 12685025453) (lf 7852433491) (lf 3506479) (lf 16242221170))) (node (node (lf 113811198828687) (lf 4362526761) (lf 6375989279) (lf 3342701)) (node (lf 50031738707987) (lf 56630151028807) (lf 129758144315562) (lf 133051108442136)) (node (lf 11745435815) (lf 43435743043599) (lf 3162371) (lf 113262180548666)) (node (lf 792729753094504590) (lf 1540282755446259734) (lf 3375425) (lf 792729753094504590)))) (node (node (node (lf 1630351) (lf 97318457409704) (lf 67626206978123) (lf 3342667)) (node (lf 5570256915) (lf 11585104750433446281242) (lf 1908965) (lf 3539321)) (node (lf 8117414157133615939724) (lf 14027399367) (lf 67627817787475) (lf 117658348077086)) (node (lf 15637749897) (lf 663629) (lf 3457297) (lf 827459))) (node (node (lf 2885902347) (lf 133603213631667) (lf 990912328639266970) (lf 3440987)) (node (lf 12282175639) (lf 35738221977629) (lf 860263) (lf 95667175669776)) (node (lf 87421510402190) (lf 99740291179273090748661770) (lf 133605831098546) (lf 15435874339)) (node (lf 128655344107691) (lf 102158438020455122562727954) (lf 3162407) (lf 128657222615126))) (node (node (lf 43432789794827) (lf 3691307031) (lf 14832803997) (lf 3342691)) (node (lf 972865490711117960) (lf 630857) (lf 67627146567755) (lf 95667712540696)) (node (lf 1482925) (lf 7315628109) (lf 8255135803) (lf 12214337590)) (node (lf 15906349229) (lf 16443416787) (lf 3309875) (lf 15906349229))) (node (node (lf 10035389090457605734408) (lf 450585) (lf 23623090256) (lf 3457393)) (node (lf 120409073885339) (lf 12027736546106405347394) (lf 7315742765) (lf 102265050841116)) (node (lf 15503532199) (lf 12322848423038629232654) (lf 3227907) (lf 15369453626)) (node (lf 96218677297294) (lf 119311441649815) (lf 3522881) (lf 96218677297294)))) (node (node (node (lf 891803995751956616) (lf 1466419) (lf 67626072694811) (lf 3490127)) (node (lf 116560313417877) (lf 103916399648923) (lf 57731273252903) (lf 3277179)) (node (lf 17044242358287) (lf 15638077641) (lf 63228563054643) (lf 126454441230366)) (node (lf 58827026571307) (lf 114912858284177) (lf 3359007) (lf 16241279043))) (node (node (lf 42333143965709) (lf 1482805) (lf 1810525) (lf 3318163)) (node (lf 14429708439) (lf 103916399599773) (lf 860233) (lf 9664225296)) (node (lf 88521223381137) (lf 129207314784459) (lf 13724904574675183108148) (lf 102266258800686)) (node (lf 7315234859) (lf 133605361377491) (lf 3162411) (lf 126458467762266))) (node (node (lf 10671497359) (lf 100617260679318) (lf 778327) (lf 3506535)) (node (lf 32437673631771) (lf 1745097) (lf 13355992207901063921706) (lf 10201096216)) (node (lf 1368103) (lf 13758980237) (lf 2007229) (lf 119858981978166)) (node (lf 25841409253391) (lf 14564368533) (lf 3359035) (lf 25841409253391))) (node (node (lf 114909770817673) (lf 335897) (lf 106994141352965631956762658) (lf 3391859)) (node (lf 119859250954395) (lf 127008023060679) (lf 130307900154029) (lf 117658213859356)) (node (lf 15503646887) (lf 936862535504150670) (lf 3318163) (lf 548928)) (node (lf 35737416622121) (lf 118761685827734) (lf 3227973) (lf 35737416622121))))) (node (node (node (node (lf 1161964990027153418) (lf 35737416605713) (lf 119311374647448) (lf 3211591)) (node (lf 7674638256168252850316) (lf 67624059232299) (lf 133056612303075) (lf 3309941)) (node (lf 103914654638235) (lf 15503843527) (lf 7047094321) (lf 10603487262)) (node (lf 401449) (lf 5436465229) (lf 3514795) (lf 1876032))) (node (node (lf 11342651529) (lf 63225878437907) (lf 104576584825608357357895706) (lf 3408215)) (node (lf 30238650327059) (lf 103366643761306) (lf 127008828350631) (lf 3408255)) (node (lf 88521357615255) (lf 1663051) (lf 134706483716307) (lf 12482723875)) (node (lf 90068884532266470469812234) (lf 63227757764691) (lf 3522847) (lf 126457662455886))) (node (node (lf 112161730035853) (lf 958517) (lf 6241755165) (lf 3514795)) (node (lf 119307280490633) (lf 851282596235411612) (lf 128108407095464) (lf 15369109520)) (node (lf 352291) (lf 1679437) (lf 958569) (lf 119858445107246)) (node (lf 12684992683) (lf 133055538446547) (lf 3408175) (lf 15704342629))) (node (node (lf 11745353871) (lf 100617260679318) (lf 6376087583) (lf 3178861)) (node (lf 32437673615371) (lf 125358554317000) (lf 129207851638955) (lf 15369175064)) (node (lf 10847144907794660253730) (lf 8707854109071898132620) (lf 134156258083004) (lf 133053121708086)) (node (lf 97318524510375) (lf 1761367) (lf 3277117) (lf 97318524510375)))) (node (node (node (lf 1630345) (lf 4362477585) (lf 51133398278219) (lf 3195211)) (node (lf 3422740499) (lf 67623924883483) (lf 893029) (lf 3424633)) (node (lf 121506572230805) (lf 7047028807) (lf 202317119488048) (lf 10603724830)) (node (lf 15637749927) (lf 663631) (lf 3211535) (lf 13825065027))) (node (node (lf 1812062219) (lf 102816619602099) (lf 121510733373595) (lf 3539287)) (node (lf 10671562903) (lf 35738222026805) (lf 127558852591782) (lf 3539327)) (node (lf 87971601793174) (lf 58829174300683) (lf 134156727894226) (lf 14362001443)) (node (lf 129205167055019) (lf 50033618214931) (lf 3260709) (lf 14362124374))) (node (node (lf 43432789811215) (lf 16443220149) (lf 14832853197) (lf 3228003)) (node (lf 972865490711134356) (lf 614467) (lf 67627280851019) (lf 85772107743256)) (node (lf 1417385) (lf 5167996941) (lf 8255332411) (lf 128654538260526)) (node (lf 11879686285) (lf 7852499029) (lf 3522863) (lf 128658296356966))) (node (node (lf 927837191354318991) (lf 4362526745) (lf 193520355475536) (lf 3285391)) (node (lf 50031738707979) (lf 56630687899719) (lf 129207784521898) (lf 86871887822876)) (node (lf 127005338443943) (lf 12322848423588720623686) (lf 3187075) (lf 117660227125306)) (node (lf 96768768688294) (lf 12617996332616565440534) (lf 3440961) (lf 96768768688294)))) (node (node (node (lf 1368215) (lf 97318457409680) (lf 51133398212635) (lf 3359055)) (node (lf 5570453523) (lf 11585104750433446215706) (lf 1941733) (lf 3187075)) (node (lf 8117414155484147122316) (lf 14564270279) (lf 64329148555315) (lf 119857371365406)) (node (lf 1044931881915957384) (lf 663625) (lf 3490065) (lf 1876035))) (node (node (lf 5033385995) (lf 102266796671155) (lf 120960977617050) (lf 3473755)) (node (lf 14429659287) (lf 35738221912093) (lf 7047274569) (lf 100065222246416)) (node (lf 88521357631641) (lf 99740291233316286277107722) (lf 2007157) (lf 15704342563)) (node (lf 1417261) (lf 120410953392339) (lf 3211559) (lf 133055269191766))) (node (node (lf 43433863667727) (lf 30239992635415) (lf 14832738461) (lf 3359079)) (node (lf 1269787) (lf 696397) (lf 58830516477995) (lf 100065759117336)) (node (lf 1876141) (lf 14027432139) (lf 13946292525157864652858) (lf 12214362166)) (node (lf 8707709976289488486540) (lf 14295916693) (lf 3424567) (lf 8707709976289488486540))) (node (node (lf 88520417992845) (lf 532533) (lf 1859683) (lf 3482023)) (node (lf 120409073901723) (lf 118211393167559) (lf 13429720636300764741676) (lf 10469507100)) (node (lf 12282355879) (lf 114912858300615) (lf 3260675) (lf 126456320278586)) (node (lf 1450033) (lf 118211661586583) (lf 3547567) (lf 1450033)))) (node (node (node (lf 1188989886728962057) (lf 32439284441139) (lf 67626072629275) (lf 3539279)) (node (lf 1237015) (lf 103916399583387) (lf 1612345848116297798) (lf 3342715)) (node (lf 1288081172555055126) (lf 15638143177) (lf 13651140117479000129618) (lf 128653464518686)) (node (lf 58827831877675) (lf 114912791199944) (lf 3408159) (lf 117661569302606))) (node (node (lf 95118293082253) (lf 434227) (lf 6241869909) (lf 3375457)) (node (lf 118209782210711) (lf 12685107373) (lf 860201) (lf 113259361976336)) (node (lf 88521290514584) (lf 129207314800843) (lf 16443662549) (lf 11677466670)) (node (lf 4094042157) (lf 1089990970954121427) (lf 3244331) (lf 128657491050586))) (node (node (lf 11745239183) (lf 12282380454) (lf 778319) (lf 3539303)) (node (lf 50029859676187) (lf 1876169) (lf 13355992207901063725098) (lf 113259898847256)) (node (lf 30239724216359) (lf 14832771277) (lf 1941725) (lf 12214640694)) (node (lf 1360113478899417126) (lf 16443482325) (lf 3391803) (lf 1360113478899417126))) (node (node (lf 114910844690577) (lf 1531963) (lf 106994141370980030466244642) (lf 3424627)) (node (lf 1286173) (lf 14430052551) (lf 1067481769849749676) (lf 119857237147676)) (node (lf 1035927981531660455) (lf 114363102478478) (lf 3326211) (lf 13825065024)) (node (lf 3288719401) (lf 118211594469526) (lf 3260741) (lf 3288719401))))) (node (node (node (node (lf 1171593) (lf 4362477613) (lf 119311374549144) (lf 3293511)) (node (lf 7674638256168252850312) (lf 67624059232283) (lf 1876069) (lf 3342709)) (node (lf 121506840682651) (lf 15503909063) (lf 202317388120144) (lf 95668115193886)) (node (lf 335881) (lf 5436465229) (lf 3547567) (lf 15435874368))) (node (node (lf 13490135177) (lf 92484965266054652776169490) (lf 104576584825607806998102042) (lf 3424599)) (node (lf 47830836371475) (lf 846779546229620890) (lf 127558852821190) (lf 3441023)) (node (lf 88521357615247) (lf 50033081294923) (lf 134706483716275) (lf 524323)) (node (lf 102816082665643) (lf 47834460741651) (lf 3178789) (lf 128656685744206))) (node (node (lf 1171471) (lf 12685058227) (lf 12839352759550854397980) (lf 3539297)) (node (lf 119307817394313) (lf 4362575921) (lf 1925227) (lf 126453501706256)) (node (lf 417827) (lf 5436448843) (lf 25233883240) (lf 11677769774)) (node (lf 11611234445) (lf 1744981) (lf 3440943) (lf 15705350250))) (node (node (lf 13892837519) (lf 4362526773) (lf 6376054863) (lf 3244397)) (node (lf 50029859659787) (lf 1630279) (lf 129758144512202) (lf 126454038577176)) (node (lf 10847144912192706764834) (lf 1695823) (lf 1007711) (lf 12482773050)) (node (lf 97318524510351) (lf 1540282755446358086) (lf 3309885) (lf 97318524510351)))) (node (node (node (lf 1237135) (lf 97318524526737) (lf 67626206978131) (lf 3244363)) (node (lf 5570224147) (lf 11584825526706189451290) (lf 958565) (lf 3449251)) (node (lf 103914386186381) (lf 4899528713) (lf 1990771) (lf 10603749406)) (node (lf 11879653513) (lf 5436465169) (lf 3244303) (lf 14362001475))) (node (node (lf 2885804043) (lf 133602945179827) (lf 120410684874907) (lf 3359067)) (node (lf 100615985504407) (lf 35738222026797) (lf 127008761233574) (lf 85771570872336)) (node (lf 87971601793166) (lf 58829979607051) (lf 134156727894194) (lf 14630469667)) (node (lf 102266259734699) (lf 63227757748243) (lf 3309861) (lf 15369683030))) (node (node (lf 43433863553039) (lf 16443154581) (lf 121510733389981) (lf 3260771)) (node (lf 972861642219094152) (lf 680003) (lf 67627280850987) (lf 86871619387416)) (node (lf 1482921) (lf 6241787981) (lf 8255266907) (lf 133052584837166)) (node (lf 15906250925) (lf 14564368595) (lf 3162419) (lf 133056342933606))) (node (node (lf 10035389090457605750796) (lf 532535) (lf 23623090268) (lf 3375473)) (node (lf 102815008792731) (lf 56630687948871) (lf 1941613) (lf 95667980976156)) (node (lf 12282306727) (lf 12322848423588720623630) (lf 3195139) (lf 119859250413626)) (node (lf 96768768688270) (lf 119311441748167) (lf 3473729) (lf 96768768688270)))) (node (node (node (lf 1630359) (lf 97318457376912) (lf 67626206978075) (lf 3440975)) (node (lf 117108525703317) (lf 11585104749883086422042) (lf 2007269) (lf 3219847)) (node (lf 8117414157133615890572) (lf 15638012103) (lf 64329148424243) (lf 10604027934)) (node (lf 1400875) (lf 663569) (lf 3522833) (lf 15435874371))) (node (node (lf 5033517067) (lf 133053122248883) (lf 120960977551514) (lf 3490139)) (node (lf 118209782161559) (lf 11658617006051033448476) (lf 7047274569) (lf 102264245534736)) (node (lf 88521357631633) (lf 120410416455883) (lf 7852679253) (lf 16241279011)) (node (lf 3288703019) (lf 133605092925651) (lf 3309863) (lf 14630559834))) (node (node (lf 9961593097067841052682) (lf 1396146124410372118) (lf 995415378645057692) (lf 3424615)) (node (lf 17044376608787) (lf 11953940565911115726914) (lf 67627146371115) (lf 102264782405656)) (node (lf 1876149) (lf 14832738507) (lf 2007277) (lf 113261912113206)) (node (lf 1433647) (lf 14832836821) (lf 3506487) (lf 1433647))) (node (node (lf 97317584773261) (lf 532521) (lf 63229100089443) (lf 3506545)) (node (lf 102265185861787) (lf 127007486189767) (lf 15906726093) (lf 10469531676)) (node (lf 127005875364007) (lf 113813078204559) (lf 3285391) (lf 128655343566906)) (node (lf 35737416622125) (lf 118761685926086) (lf 3178821) (lf 35737416622125)))) (node (node (node (lf 10268844169) (lf 63225610018867) (lf 104576584825608357357961290) (lf 3277139)) (node (lf 30238650343447) (lf 102816351084699) (lf 1612345848116297766) (lf 3416479)) (node (lf 1288081172555055118) (lf 14564270217) (lf 13651140117479000129586) (lf 133051511095326)) (node (lf 58827831894059) (lf 114912656949392) (lf 3440927) (lf 119860592590926))) (node (node (lf 112710479126669) (lf 4094074931) (lf 6241869901) (lf 3440993)) (node (lf 14429905047) (lf 12685107357) (lf 128108608430249) (lf 117657408552976)) (node (lf 88521290514576) (lf 119860593524939) (lf 16443662517) (lf 11677491246)) (node (lf 7315267629) (lf 119861130461395) (lf 3309867) (lf 133055537627226))) (node (node (lf 13892722831) (lf 12282380438) (lf 778271) (lf 3359083)) (node (lf 50031738724379) (lf 1745101) (lf 13355992207350703931434) (lf 117657945423896)) (node (lf 56628003282983) (lf 15906513101) (lf 1941693) (lf 15369420854)) (node (lf 1360113478899417102) (lf 14832803989) (lf 3473723) (lf 1360113478899417102))) (node (node (lf 6493974569610265067656) (lf 33539064487979) (lf 133606435250403) (lf 3473779)) (node (lf 33537051025421) (lf 15503794375) (lf 7315726417) (lf 126454307012636)) (node (lf 1384489) (lf 114363102445710) (lf 3350935) (lf 14362001472)) (node (lf 35737416622097) (lf 119311441764505) (lf 3293509) (lf 35737416622097))))) (node (node (node (node (lf 1237129) (lf 35737416572945) (lf 119311240331416) (lf 3342663)) (node (lf 7674638256168252833928) (lf 32439015923739) (lf 827491) (lf 3252619)) (node (lf 86322065875085) (lf 1646665) (lf 202317388120112) (lf 100066161770526)) (node (lf 860201) (lf 5436465225) (lf 3383707) (lf 15704342592))) (node (node (lf 13490266249) (lf 92487031301390908245950482) (lf 121510733439179) (lf 3473751)) (node (lf 47832447049751) (lf 102816283967642) (lf 127558852821158) (lf 3473791)) (node (lf 88521357582479) (lf 58829979639883) (lf 134706483585203) (lf 548899)) (node (lf 129204361732267) (lf 63228026200147) (lf 3195173) (lf 133054732320846))) (node (node (lf 17043571204107) (lf 12148170901) (lf 14832853205) (lf 3162467)) (node (lf 720660063086346376) (lf 175926223011888) (lf 67627280851043) (lf 128652524994576)) (node (lf 811043) (lf 6241755211) (lf 8255332459) (lf 15369355310)) (node (lf 15906218155) (lf 6241820755) (lf 3457327) (lf 16241279077))) (node (node (lf 13892968591) (lf 450613) (lf 6376054815) (lf 3309933)) (node (lf 50031738740763) (lf 47834058006599) (lf 129758144512170) (lf 128653061865496)) (node (lf 100617059377319) (lf 44535523106831) (lf 25636585566) (lf 12482797626)) (node (lf 97318524477583) (lf 1540282755446358038) (lf 3350935) (lf 97318524477583)))) (node (node (node (lf 1368207) (lf 97318524493969) (lf 51133398278171) (lf 3293515)) (node (lf 3422773267) (lf 11585104750433446281258) (lf 1876195) (lf 3506553)) (node (lf 8117414157133615939732) (lf 7047094345) (lf 67627817787491) (lf 113260301500446)) (node (lf 15637815465) (lf 5436465169) (lf 3293455) (lf 14630469699))) (node (node (lf 5033287691) (lf 133603213615283) (lf 120960977617098) (lf 3391835)) (node (lf 118208171548823) (lf 35738222026781) (lf 1908841) (lf 86871082516496)) (node (lf 87971601760398) (lf 99739700883462732043010058) (lf 134156727763122) (lf 1876003)) (node (lf 128654538801323) (lf 63228026183699) (lf 3326245) (lf 126458199326806))) (node (node (lf 25840603750411) (lf 1499191) (lf 14832853149) (lf 3309923)) (node (lf 972865490711134344) (lf 811075) (lf 59930564976683) (lf 10200834072)) (node (lf 1876137) (lf 7315529805) (lf 8255266875) (lf 102266795671606)) (node (lf 12684992653) (lf 14832804051) (lf 3277107) (lf 133056611369066))) (node (node (lf 10035389090457605750792) (lf 450601) (lf 193520355475536) (lf 3441009)) (node (lf 120407194837147) (lf 12027664488512367419458) (lf 7315742797) (lf 100066027552796)) (node (lf 127005875314855) (lf 12322848423588720590862) (lf 3219847) (lf 12483076154)) (node (lf 96768768655502) (lf 119311441748119) (lf 3506497) (lf 96768768655502)))) (node (node (node (lf 1630375) (lf 97318323159184) (lf 50033349713947) (lf 3457359)) (node (lf 116560313385109) (lf 103916399648939) (lf 1892455) (lf 3244411)) (node (lf 1302559) (lf 14564335817) (lf 67627683307571) (lf 15369224222)) (node (lf 32438747504683) (lf 114912858316945) (lf 3211543) (lf 15704342595))) (node (node (lf 1155085) (lf 133053390684339) (lf 120410617757850) (lf 3244381)) (node (lf 12282224791) (lf 12685107381) (lf 7047274537) (lf 9664200720)) (node (lf 88521357598865) (lf 129206509478091) (lf 7852679221) (lf 100067235512366)) (node (lf 4094009387) (lf 133605361361107) (lf 3326247) (lf 15369715802))) (node (node (lf 9961593105863934074890) (lf 100617327796375) (lf 778331) (lf 3457383)) (node (lf 17044376608779) (lf 1679561) (lf 13355992207901063921738) (lf 10201071640)) (node (lf 125356406571176) (lf 15906480331) (lf 2007261) (lf 117659958689846)) (node (lf 26941189316623) (lf 16443449557) (lf 3522871) (lf 26941189316623))) (node (node (lf 114909770817677) (lf 532505) (lf 106993846205060452603936802) (lf 3539313)) (node (lf 119857371906203) (lf 13893181639) (lf 15906726061) (lf 113260167282716)) (node (lf 15503581351) (lf 114363102478534) (lf 3293443) (lf 133053390143546)) (node (lf 3288719405) (lf 118761685926038) (lf 3195205) (lf 3288719405)))) (node (node (node (lf 11342585993) (lf 63225878470707) (lf 104575551798932480008470554) (lf 3342675)) (node (lf 47830836387863) (lf 103366643826858) (lf 1612345848116068390) (lf 3359103)) (node (lf 1288081172555022350) (lf 15638012041) (lf 13651140117478999998514) (lf 11677319203)) (node (lf 58827026554891) (lf 1728595) (lf 3473695) (lf 13825253454))) (node (node (lf 112160656195725) (lf 7852171315) (lf 6241869853) (lf 3473761)) (node (lf 963870386419859607) (lf 12685058205) (lf 128108541542600) (lf 119856431841296)) (node (lf 88521156264080) (lf 128656686547147) (lf 16443416757) (lf 113261375242286)) (node (lf 7315365933) (lf 133055269994707) (lf 3326251) (lf 15435874405))) (node (node (lf 113810124972175) (lf 100617260679318) (lf 6376087639) (lf 3391851)) (node (lf 32437673615379) (lf 1876173) (lf 130307900334283) (lf 119856968712216)) (node (lf 56628540203047) (lf 15906611405) (lf 1810621) (lf 126456051843126)) (node (lf 1360113478899384334) (lf 16443416725) (lf 3506491) (lf 1360113478899384334))) (node (node (lf 7674566190327676371080) (lf 33539064487963) (lf 128658297356515) (lf 3506547)) (node (lf 51129237069837) (lf 127008023109831) (lf 7315726385) (lf 128653330300956)) (node (lf 3288670247) (lf 113813011087502) (lf 3449251) (lf 14630469696)) (node (lf 4362477615) (lf 119311441666201) (lf 3342661) (lf 4362477615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ca3e8c3b907e9 0x82c39d47d38916 0x7fc35b47d58402 0x13ca3ebc7d50d62) (w 0x1f66282850b037a 0xe2c3edc45b06d5 0x141424587d88fbb 0x5040a3849c8fb3)) (q (w 0x1f8618b82e28fbf 0x1f8e1bf837d066e 0x1f961bf831106f5 0xfe23f3c2e50935) (w 0xb8c17987e98166 0x1f5c28547eb866e 0x1fbe02481dc8fdb 0x16623f8c6a10ca5))) (q (q (w 0x1fd62f487f38d42 0x17a23fbc68d0b89 0xe5c1bd47f98d42 0x17c62c285f08ff7) (w 0x19ba3fec68d0d15 0x142c3ffc68b0d1a 0x200e18b84069003 0x13941bb852307ea)) (q (w 0x1292402c53b0aaa 0x341fc480788fa 0xc6c405c37d1013 0x2cc1fd480d8632) (w 0x20461ff82e2901f 0x148c27283370fd6 0x14ec2aa8495101e 0x204e35085c08fd7)))) (q (q (q (w 0x12c42a281dd0d12 0x1f5c13b86e50da2 0x1f8c022806700ba 0x18f240ac533092a) (w 0x11c240bc68b0d1a 0x82c285481988ba 0x206438c86af0962 0x1b3240dc63d0cde)) (q (w 0x12c42a2481d84ee 0x1ee40738772903f 0x46c06982a1103e 0x206431d85870b32) (w 0x15fc345881d08ba 0xc841c083991036 0xfe404d80070172 0x15642998527102a))) (q (q (w 0xb8c40684a50676 0x201424a853b066e 0x155427381950fd6 0xfec00687e28fd7) (w 0x12543f587e387ea 0x1fcc31d47eb8a76 0x203640c811f100b 0x142c03081ff0e09)) (q (w 0x18f4337881b1032 0x12c440f868b0afe 0x20862a88566902b 0x208e2c3869f0acd) (w 0x1f8a412c6a10d11 0x14ec24a87eb0a46 0x206c3fe881e8fc7 0x206e350863a8fd7))))) (q (q (q (q (w 0x159c31d86a10d3d 0x1a22414c471104f 0x12c440f849b0fe2 0x176635085d89057) (w 0x1aba416c3950d89 0x18e42d6482f872a 0x20c616a81490bfa 0x195a419c8230d11)) (q (w 0x20d625086578b02 0x1d023f1c3010fc5 0x1d5c119815f0356 0x20e6410876a906f) (w 0x127c41bc8370462 0x161c34f86530962 0x127241dc81f0d12 0x15bc324847b106e))) (q (q (w 0x1a7c41d82ef0c06 0x207c34485870ca6 0x1e34395850d0962 0x3c1be456f8f56) (w 0x12b425283190c93 0x1ebc41dc2f5106f 0x14f41b285330ade 0xcec3d4845709ce)) (q (w 0xcdc17183070fc6 0x125429d855509ca 0x20ce419881e8adf 0x14ec2b783bd0a61) (w 0x15543f184e50676 0x20f63fc85c08adf 0xdfa41fc53b0779 0x210e2718841801a)))) (q (q (q (w 0x98c421829f1071 0x126c24e82e502b2 0x1a242c386530d3e 0x20e62588473103e) (w 0x1d5a421c33b085d 0x1ea422b826d1072 0x148c29287af1086 0x14cc3f1856f08fa)) (q (w 0x20622b7c5590aae 0x2ec1bb871b0702 0x3c1bf47e387e6 0x98c0ac849f05ca) (w 0x11408f48398962 0xfcc05d837f0e36 0x166432988390136 0x18ec3f1825c9073))) (q (q (w 0x130a3f1c8390b0e 0x12941bb816f0632 0x1f8c3e582ff095a 0x62c26147e3892a) (w 0x12941bb83191073 0x1d82422c2ff095a 0x14c43f1884784da 0x1f8e2b784570f62)) (q (w 0x101c05783811029 0xfec1bf8377062e 0x10ec236481587ea 0x198c3ec839305aa) (w 0x11ec323856b0bea 0x194c31e866f0936 0x1a2434585870afe 0xbcc1718343103e)))))) (q (q (q (q (q (w 0x1f8c293881505ca 0x14ec286853308ae 0x12c43e187970e66 0x12543d888450f96) (w 0xee421747d98ade 0x155c3ec87bb0fc7 0x1f823ecc56f0f62 0x20561be87e186a6)) (q (w 0x21161fa83fb001a 0x1ec429d84950602 0x1f2a424c7d90ade 0x1b1c25683950fd6) (w 0xdf402e8065001e 0x1a8433647eb86a6 0x159c285869f1097 0x1fac1a0484d8962))) (q (q (w 0x1f6442483b90602 0x1f662b787b10a66 0x101c057880d0e35 0x1141c0831708ae) (w 0x10bc1bf83770f76 0xfd41fd809b108a 0x1f6423f852305fe 0x155c24a856f0f62)) (q (w 0x77c3a5456f8a76 0x1d84255815902ea 0x15143e5826d095e 0x15fc2e0868b103e) (w 0x11c431d863d0b0e 0xe6417147d98416 0x1b1c406c3970fd7 0xddc02283810fb2)))) (q (q (q (w 0x2116299849506fe 0x16b40ab81b30291 0x17f4130857902de 0x9cc25c82d50ec2) (w 0x26c3e5818704da 0xfa440f85450742 0x15fc310868b07ca 0x11c431d863d0b0e)) (q (w 0xe0418882e30686 0x1e5c3998533092a 0x15e617284590f86 0xdea424c4190acd) (w 0x1eec42285790022 0x14f429d8557085e 0x1f2a2bcc56f08b2 0x214640f884f8606))) (q (q (w 0x213a429c5330d12 0x15ac323847b1056 0xe4c1c882d50bea 0x1e5c399850d0a66) (w 0x2142427c2e50f86 0x11c431e857f0d16 0x18841f283a1109e 0x116429988530b0e)) (q (w 0xb8a427c2e50ade 0x214e19a885185ee 0x1254429884f0f75 0x1f62427c5790a76) (w 0x11402e86c7072a 0x12ac0bc87608fb3 0x1a2c40f87cb04da 0xc64238863d0afe))))) (q (q (q (q (w 0xdf41c0835305c6 0x1f6629984950fb2 0x116429d8579109e 0x1f6442245798ade) (w 0x207c2c1868e8fb3 0xc0c1f287cb0c52 0x116429987d905ca 0x15bc29d8579073e)) (q (w 0x1a3e136875e8af3 0x11cc29282631056 0x54171833709ca 0xb9418182f7002e) (w 0x155429d8533092a 0x21162c285a28fb3 0x1faa427c33b0779 0x1741bf837d066e))) (q (q (w 0x214e34386648fd7 0x21560a484f30b52 0xb5427988530bf1 0x164e321859290a7) (w 0x5cc42bc1ab03e1 0x216e0af81da90b3 0x82c1ca8801103d 0x8c412e48018962)) (q (w 0x217e0b9826090bb 0x14cc40048618162 0x8c4410877290c7 0x9dc37280b104ba) (w 0x11c431d85870d3e 0x1164431882d0d1e 0x10bc29184e4905b 0x155c2aa833b10c7)))) (q (q (q (w 0x200640087b890cb 0x200242cc06710b1 0x1fac4328533105a 0x200624a853b0fb2) (w 0xa8a416c8130cd9 0x1abc0ca811d01a6 0xdf4022806503ba 0x1f5c358850b0702)) (q (w 0x139c292829e90cf 0x154435a88670356 0x1afc2ac85550ace 0x8c414f486790ca) (w 0x1a7c337886690d3 0x161c2bf85990b82 0x12c42a286890d16 0x14cc40086c508b2))) (q (q (w 0x15e42b787d90fd6 0x130a2b7c4950a76 0x1294256818b1076 0x12543ec856f08fa) (w 0x1aa42b3456f8af2 0x159c2c286aa8af3 0x19cc2cf45998b46 0xb941bf45c18b8e)) (q (w 0x2006172837c8fb3 0x10341be82e507c9 0x21ae0ac826290cf 0xe5423844a18942) (w 0x1fac437c6b710db 0x1a2c2bf863d05ee 0x115c2998785103e 0xcdc17188650efe))))))) (q (q (q (q (q (q (w 0x14ec3c3855509ca 0xb8c41d856f092a 0x1e1c2aa84e5066e 0x1fae24a853b0ade) (w 0x138c14f88210ec9 0x208440683769043 0x15fc34f863d10de 0x1a2434582e50b0e)) (q (w 0x14cc24a881f1056 0x14943c2847308ae 0x21943bf87eb08fa 0x14ec2ac856f0f0e) (w 0x15342a7876c8adf 0x115c22c87a88b0f 0x2086073811c8fd7 0x96a40ac81506fd))) (q (q (w 0x12c43f6483b82de 0x115c22e87128fdb 0x21be0ce81dc90cb 0x12aa438c63b08e1) (w 0x1a4c2e6487382ee 0x17360a482270b4a 0xfe243ac0bb0261 0x194a43bc311062e)) (q (w 0x21ee28288799096 0x17a243ec5c10239 0xf343f0487f8bb2 0x220e0ba84a69103) (w 0x221616387f5023d 0x4b2443c2bd0ec9 0x190c320488980d2 0x185a446c5ef1117)))) (q (q (q (w 0x190c30c46178ce6 0x174a447c5c90c33 0x2014237457f8afe 0x18b6350862c9123) (w 0x160c2ef48938c76 0x225634e85da8bbf 0xdda2efc5df0c69 0x1a942b3489785fe)) (q (w 0x112c19a84349133 0x20461fe88109137 0x77c44ec5810b8d 0x11643be489f8bda) (w 0x228e22c87409143 0x135a452c4570f6d 0x1752453c4870916 0x1a3431248a98b06))) (q (q (w 0xfa4455c59d0c4b 0x22be3508620915b 0x161433b48b18d12 0x22a412a48b38a16) (w 0x19cc35348b58b42 0x77c2e3c5670b8e 0x22e62c285ca916f 0x1d5a45dc6250c29)) (q (w 0x98a45ec77d04da 0x112c17148bf82ea 0x230e457863a9183 0x11ba2d0c5830b41) (w 0x7b22c1c5830c82 0x15d42e748c580d2 0x55a2bac5ab0452 0x17d416a48c78f5a))))) (q (q (q (q (w 0x5242be85ae9193 0x16be24a852c8afb 0x223416348cb891e 0x233e0798130919b) (w 0x13a2468c4590ed5 0x1a409848d38356 0x235e23e84e691ab 0x184a44fc89f058d)) (q (w 0x236e31d88d98d42 0x1a7431748dd86de 0x1084311c62311bf 0x238e30b859e91c3) (w 0x1eea2e9c7f70ba5 0x161e2c387750aa2 0x12aa3fbc68d0c29 0x5d40f848e582ea))) (q (q (w 0xb1c3fc869e91cf 0xabc37e47f98ace 0xabc3bb48e98ee6 0x12c424f48eb8e02) (w 0xf74085809891db 0x116422e871087bb 0x23c622e871891df 0x262479c4750e35)) (q (w 0x117438b48f5848e 0x123c24a852a91ef 0x77c2e0811e91f3 0x1c6406c86fc91f7) (w 0x190c35448fd8ee6 0x24062cc811e91ff 0x13a2481c5810ce1 0xe720e8c1c303a2)))) (q (q (q (w 0x1972482c2d905ba 0xc0c1be465d8d42 0x19ee346867a920f 0x4aa484c30106f9) (w 0xd5419f490b8266 0x62486c433086e 0x57c3dc490f8602 0xc041bf49118eb2)) (q (w 0x24561c0837c9227 0x78248bc87f0521 0x1a4c2b445d38ba6 0x52400185a51233) (w 0x6660cc819f1237 0x19e248ec2a90541 0x6740f046798d3a 0x24862f482c6923f))) (q (q (w 0x20f60ee883d058d 0x15a62b585690005 0x6c22b5c01506f9 0x1a742e149238382) (w 0x21fc14945db8bb6 0x1cdc136873a924b 0x24a622d87a6924f 0x10ca495c45b0ea9)) (q (w 0x116c3ce492d81e6 0x87c14a492f88ae 0x16142f049318aca 0x178613586dc8b0b) (w 0x123c24049339142 0x65427684e68903 0x24de19d837e926b 0xcec49cc4590f35)))))) (q (q (q (q (q (w 0x142a49dc45b0fd6 0x184a49ec3950402 0x24fe285884b9096 0x1c3a2c0c5810bd9) (w 0xcec4a0c45b08ba 0x6ac0f6494390ca 0x16062c08670928b 0x1b324a3c3950a15)) (q (w 0x9b4385494988ba 0x253622e87069297 0x10bc460c4471181 0x24e622d8938929f) (w 0x1c124a8c3d70a81 0x19cc330495388ba 0x24c426e85dd0cc3 0x70c0e481ec8bbb))) (q (q (w 0x255e0c481ec92ab 0xefa32fc69d0cbd 0xe6409f495987a2 0x25761cc88c092b7) (w 0x7724afc585051d 0x80449e882d905a 0x258e032892a92c3 0x24ba4b2c0f3054d)) (q (w 0x116c3bd496780ca 0x18224b5c26d12d3 0xcec21b46098d26 0x12a618184a892db) (w 0x4c24b7c8af0cd9 0x25ce03289718026 0x4c24bac2f307f1 0x1a3432a4977885a)))) (q (q (q (w 0x25ee17f837e92f3 0xfea4bec4570efd 0x2606009897f802e 0xfdc4c1c3d505c5) (w 0xdea4c2c35b10ee 0x5c1bc498780d2 0x1943bd4989801e 0x263600b837e9317)) (q (w 0x1c2c22d898b0ef6 0x2094309498f88ba 0x26460a88216904b 0x2604440c88107f1) (w 0x5c4c788a10f06 0x3c00b837d0026 0x11d42ee498f92d2 0x9c413087508bbb))) (q (q (w 0x265618083fa9327 0x25a44be842d1142 0x1174098870a932f 0x8641314997932e) (w 0x11744c5870a9333 0x25a64b4899706ca 0x243c1cb80c5027d 0x10d409782e301de)) (q (w 0x1c2c4c5837910ee 0x116c22e83b30ef6 0x1e0c45083fb07f2 0x3164be8969131e) (w 0xfec43b83cf05c5 0xddc062878306b6 0x228422d89690ef6 0x8540a58212818b))))) (q (q (q (q (w 0x116c180877a8427 0x1c2a062c0c51142 0x316062845d0172 0x8563c284750f0d) (w 0x127e2858879093d 0x1422062c0c51141 0x1a41bf482d905a 0x172e45985ca9143)) (q (w 0x17d2459c66f0a15 0x17d616a80031232 0x96a48cc23104c5 0x176c498496982b2) (w 0x1d0422f87428bb7 0x11fe247847e9263 0x1cfa4bec45b0f49 0x2334236498f88b6))) (q (q (w 0x265e3218674919b 0x266e22583390869 0x14aa3f4c8110fd1 0x26761db843307b6) (w 0x245e1578917058d 0xfda4cfc33b06ed 0x1aca4d0c3fb0626 0x269639b89a38092)) (q (w 0x2022bac5750291 0xf9a1b0c35b06c2 0x269e2b2811b1156 0x46a4d4c80508d9) (w 0x14c24d5c467013e 0x128c24049ad8462 0x1a7634e859a8947 0x1a8a413c82708d9)))) (q (q (q (w 0x26be2b3841d11be 0x26c618c83110955 0x15024d9c33f085d 0xa824dac2490a4e) (w 0xa1c29049b781e6 0x14cc2a2428789ba 0x26e6252852b095e 0xe2c1b688db08d5)) (q (w 0xfa446184709377 0x26fe073811a937b 0x17d2317c69d0c5d 0xa7a34ec3ab0742) (w 0x11c2125c2490496 0xe3408e89c1900a 0xecc19e49c38096 0xbfc1fd49c585c6))) (q (q (w 0x27262b7852e938f 0x11b24abc95703e1 0x1842449c4211126 0xc198857b0bce) (w 0x273611887389397 0x273e2a685511392 0xcdc4e8c4f509c9 0x275602f837c93a7)) (q (w 0x4ba4ebc2770e75 0x276e02f89d9826e 0x1fb44cbc9970c81 0x1fb6358839510da) (w 0x1fea4edc0ab13b5 0x8c429649dd866a 0x11c446d836a93bf 0x22a6454862893c3)))))))) (q (q (q (q (q (q (q (w 0xf9a4f1c2a90545 0x168c310811b1092 0x190c2f986a10d52 0x29c32086450c76) (w 0x1aa64e0811a8b47 0x46a424c38b0a09 0x279605388ad915a 0x14aa4f3c4b10935)) (q (w 0x27ae23e89e98a76 0x126a4f6c38708e1 0x27a24f7c64f08f6 0x23fc31449f189be) (w 0x26fa47fc3e90ace 0x159a4f9c5510b32 0xaf437646a38d46 0x9824fbc43f13eb))) (q (q (w 0x168c23649f982da 0x27ee4cb85048b47 0x46a2ffc5ff05a9 0x2d436849fd81a6) (w 0x21ee43d849a93ff 0x2844de4a018962 0x1a7c40d846a9407 0x12c41c5887a9037)) (q (w 0x18a6321862890f7 0x281627682ed10f5 0x1aaa47fc0a711fd 0x159c14a8a078b0a) (w 0x207c3ff85049413 0x175a3ffc7490962 0x541fb45d78be6 0xe041bb4a0b87ea)))) (q (q (q (w 0xdda507c2e5141b 0x2102508c37b0022 0xfea420c9950602 0x9c41728737017a) (w 0xff439f86d110f6 0x2802509ca0b1082 0xe7402e837f05ca 0xb742768a110702)) (q (w 0x281439f4a018e92 0x284c3a087491402 0x1d2429d852b08e6 0x1ffa4f8c9f109da) (w 0x265c23547ff8716 0xa740d64a018a0a 0x1f744258504940b 0x175c12a4a138716))) (q (q (w 0x27c64f589f0942b 0x97250bc38b0a11 0xb8a50cc25b0026 0x1d1c4f88a1b89ea) (w 0x14144b783e493e3 0x11c24b7c38b05da 0x287633886730c7e 0x28441c08a1f8a0a)) (q (w 0xed43a0896f0e7e 0x1d1c25884f505c6 0x1d244f8839f09da 0x90c29c4a2188ae) (w 0x1a0c172847b1056 0x17431c837d0c9e 0xe4416a86b10bfa 0x1cf41c08393072a))))) (q (q (q (q (w 0x287c3a487450e3e 0x1434258896f0e7e 0x115c1cf84ed098a 0xb8c1da8741078a) (w 0x1d244f8874706ae 0x29c08d4a219442 0x1d0c1db8a1a9447 0x28863a389f11442)) (q (w 0xf9a512c0f30e09 0x10d2513c63d0c4a 0xd7c27c84eb140a 0x11f41db82e306ae) (w 0x17e62fc82d489f3 0x129a502c7471435 0x28ae2528a29802e 0x130c516c3030949))) (q (q (w 0x28c623e8a2c945f 0x62c519c3030959 0x28aa517ca2f1462 0x11f45174a31895e) (w 0x19cc31383e4945f 0x1414256867105ca 0x28ac25784c30316 0x1d04517873f0716)) (q (w 0x13b43a38a05076a 0x288423e89f1073e 0x20e4256467188ae 0x28c42a24839894a) (w 0x13e42968533140b 0x1884350868908fa 0xee43a0845907ca 0x27c41cf86710e86)))) (q (q (q (w 0x288423e883905ca 0x154441344f98e8e 0x27c619c894e8ce3 0x27ba510c0e70529) (w 0x1a742bb84b30c72 0xf9419483ab0006 0x196430986210fba 0x190431d86430d42)) (q (w 0xe2c176845908d6 0xeae07384228653 0xfd41fd80b5080d 0x17f62fe82d48967) (w 0x188629984730a55 0x1a2432a881f0936 0x1a7c35286a10d1a 0xcdc42046418962))) (q (q (w 0x1f7234fc74705c6 0x1854352c46b0822 0x1954350868d0c76 0x194e1c584570ca6) (w 0x13cc34681bd1165 0x15143ff86630d16 0x14ac32385330d26 0x1c7c39e847308f6)) (q (w 0x12c4262850d0e8a 0x159a279c38b0e92 0x12c4320849b0ca6 0x203a320c4570e92) (w 0x101c279864105ca 0xd0c34f873f1416 0x1fb2345c74705c6 0x1d2419b8a11072e)))))) (q (q (q (q (q (w 0xbb427986408d1b 0xd0c3a4868d0e7e 0x27c449887410e86 0x27c43a1868b0e8e) (w 0x214a1a1c74705c6 0x205c2a244f3837a 0x1a3640d85668d17 0x2e434fc059025d)) (q (w 0x36c4fa87388fff 0x2374238481b81ce 0x18d632186349167 0x1d22321ca070acd) (w 0x209440f48dd9066 0x18ec23648258fba 0x1d2417686409263 0x209c4e787368c83))) (q (q (w 0x9dc36845a38b46 0x168c38289db139f 0x1d243f6873b0e82 0x2544eb86d08b47) (w 0x10e421f83e10dda 0x11cc320873f0b46 0x275e3a083430a56 0x275a4f7c33d09c9)) (q (w 0xa424ebc3430a76 0x206c2a882918c86 0x276c4fb87050e72 0x1fb4320873f0b46) (w 0x8642b184050552 0xf54295852f08e6 0x13e43a089d707ae 0x1d222d1c7490686)))) (q (q (q (w 0x9dc4ff464193ce 0x168a321c73b124e 0x20444e747ed9416 0x1d1c2d1873b0fda) (w 0x27822d1c34305ba 0xc8c39f82ed0716 0x1d24223842f1086 0xd0c2d187430e82)) (q (w 0x1f743fb86548fdb 0x1aa438246558c82 0xb941fd809b0172 0x10cc19180d30caa) (w 0x282c1c583d5085e 0x168c3a187ed0e7e 0x1fde29584730686 0xd0c3fb84471085))) (q (q (w 0x282a2d1c5a30e86 0xd0c3f685a307ae 0x1d0c19d88408687 0xd0c4c788a308ae) (w 0x168e17687dc8687 0xfd23f6c4af0a89 0x27ac1a147f785fe 0x1a843448a049037)) (q (w 0x20e417287dd0c26 0x14ac299873f0e8e 0x1d1c40d82e3066e 0xd0c23e84e50646) (w 0x22c41f2434389f2 0x1a86025811c8c27 0x13ea2a0c4950a81 0x124426044fb8926))))) (q (q (q (q (w 0x12fe24884be8983 0x2192261c4910985 0x12544a8481b92ce 0x254624a89b49163) (w 0xcca29cc48d0a71 0xb2c19843338596 0xcbe165832e8663 0x8a20d1c1430345)) (q (w 0x5141134229828a 0x8960a28224844f 0xec20b0c14102c1 0x50c0d043b1859a) (w 0x5960a081648343 0xbc20b1c14102c5 0xb2417742f18592 0x11e60a3847885df))) (q (q (w 0x11ea23bc14708ed 0x258c4a6447b828e 0x259e23189be92c7 0x17324dac0b113f1) (w 0x9dc4c945cd828a 0x26fe16589ca9327 0x6624e5c7eb08e1 0x11644de41998286)) (q (w 0x275e22d89e0937b 0x1a724e1c4691385 0x1174354469d859a 0x224e22b88928d53) (w 0xa4edc45d13f9 0x15ec00145778aee 0x15b62b680028af7 0xa2b8c5710005)))) (q (q (q (w 0x16940a440038ae6 0x16962d381488ae7 0x5222d3c5a90291 0x16b40a445a98b56) (w 0x16ae2fb82d48293 0x154a16ac5fb05a9 0x1a642a945ad8d2e 0x154e34d85528bef)) (q (w 0x159a2fdc6ab0acd 0x19cc2c845678d4e 0x16562f985948b23 0x18022f9c6930c8d) (w 0x1a4c2d846018d26 0x16e634985b88b63 0x15b2305c6950c15 0x1a542d2456d8d2a))) (q (q (w 0x16ae34a85aa8b4b 0x15c2323c6870c95 0x1a1c2d345718d0e 0x17e634385f88b4f) (w 0xa325c66b0c99 0x19ac2d440038cd6 0xb5633582d48b53 0x163a2c4c6390b11)) (q (w 0x18e4302458f8c72 0x183e31c860e8c0b 0x17f22bbc6390aed 0x179c2db45fd8c72) (w 0x16fe2f385be8b6f 0x11e22bdc5e70af5 0xb3c23b4479859e 0x11ee167847a88ef))))))) (q (q (q (q (q (q (w 0x11da23cc48708f1 0x121c23d4477890e 0x120e247848288f7 0x288a2f3c3d112a1) (w 0x116c4dd463988ce 0x19ae23388fe8c9b 0x20a2339c46512dd 0x91c04b468791a2)) (q (w 0x1a5617283768d27 0x6ba309c613103d 0xa9c15081c38386 0x16062c085088d2f) (w 0x284234cc5770ba1 0xf44298469b866a 0x238c08e46a78a5a 0x1c1247fc3710d57))) (q (q (w 0xb9441c4951823a 0x16062c082c692df 0x12c1c786ab06d9 0x26ee1cf83e68d57) (w 0x27c4d589a70b31 0x278618283fa8b33 0x27ae2bc85a10235 0x1d224f8c6350cb1)) (q (w 0x3cc21a49f59072 0x27d24fec70513f3 0x27d63a382e505da 0x4ba4ffc42d1421) (w 0x34c2194a05816e 0x288e0698434940f 0x55a517c01107f5 0xc1441c4a318e8e)))) (q (q (q (w 0x26ba51ac74708fa 0xe2c34649af864e 0x28e605783f6946f 0x1146228845305c5) (w 0xfd251dc5490af1 0x2bc1fc4a3d8782 0x29060bc84ac947f 0x1f72521c47d09c9)) (q (w 0x27bc19182d712de 0x25be1b2847d09ca 0x11c229cc2430a71 0xe2c4144a459116) (w 0x14ec1da852a948f 0x14e629c85449493 0x292e116853d0a59 0x28c4321816f04c1))) (q (q (w 0x12ca526c2c1057e 0xd1c1b54a4f8a46 0xbc2bd4a51869a 0x187c529c36f06d6) (w 0xf941f4808d0762 0x295e1ab833e94ab 0x1d1c17183b70685 0x296e0bc84aa94b3)) (q (w 0x11162fc86370889 0x203a31bc179124d 0xbc199480f860a 0x1fa52ec36f06d6) (w 0x2f44f04a5f86b2 0x298e18283f894c3 0x1414285835109e5 0xb941fc44f38962))))) (q (q (q (q (w 0x299e1dc8a0a94cb 0x109c52182fd09f1 0x474028857a89f3 0x29417388450bfe) (w 0x11c435489d70c8a 0x1bb438284410886 0xc8c06980f101e6 0x1d1421c842f0866)) (q (w 0x62534c71f0e7a 0x26c39b801d02f2 0x12c4ed86390d62 0x3cc3268705008a) (w 0x10bc219832301a6 0x15142578a5a8c9b 0xa8c2718a4094b7 0x5e4131442b8856))) (q (q (w 0x10ac21b84e9053a 0xf9a215c55b0abe 0x296c21585110136 0x151c3a5854b0e72) (w 0x1914422864d124e 0x18f43fe863b115e 0x152c39c8a6908d6 0xbf4460442b8716)) (q (w 0xb943ee8323085e 0x11ac31d88d90856 0x152c39c874714d2 0x130c255442b8716) (w 0xefc16c8179136a 0x10e44fe464d924e 0x1f7423588190646 0x189c31286170c7a)))) (q (q (q (w 0xe7c32682e507ca 0x1ce43a0838b0856 0x273c523874d0a96 0x144440f442b8e76) (w 0x22bc3fe83e50c9b 0x19024e7c63b0c7a 0x184c313850f0cae 0x11ac534839f07ca)) (q (w 0x1d24176838b139e 0x152c39c87410856 0x1502215ca470e9a 0xc8c1b649cf8492) (w 0x3cc0988435008a 0x27f604d80a70e0a 0x10cc07989db0e09 0x22bc4fe83e7073e))) (q (q (w 0x191431d884511b2 0x29a617e84ac93fb 0x29a2535c4af100d 0x29be23e8a6d82f2) (w 0xf9428282e514d5 0x18ec31f88af1206 0x1a440ac8a1494d7 0xbf405389b9095a)) (q (w 0x14c44d682190e6e 0x8ca4dcc47d0686 0x14c4295824914de 0x98250ac47d0686) (w 0x29c60bc8a6f816e 0x22bc1f282e51481 0x29c438288190c76 0x29061cf847d0e82)))))) (q (q (q (q (q (w 0xbf4256800f12e1 0x11f419c842d14b2 0x13ac27b81ac92e3 0x285423e89711486) (w 0x20640538a2692e3 0x290439b89710e0a 0x25c63a08a15073e 0x26e621989b91449)) (q (w 0x25c44dc8a41124d 0x25c621587410716 0x26e623e85570a55 0x13b4257838b1401) (w 0x109c27c8a43100e 0x10ac4b884391372 0x8c40bc825a89f3 0x1cdc4fe847092e3))) (q (q (w 0x1ce43a0838b12e2 0x291c27c874b0a9e 0x26a431c49fd8856 0x26a606980f30e0a) (w 0x1cdc4d4833f086d 0xd942ab852f0462 0x153c39c842b0e82 0x1d2c4fe844b0872)) (q (w 0xa824d4ca4709f2 0x28961188a158abe 0x249a513ca2708d9 0x27f44d48429144a) (w 0x13e43a5854f0e72 0x209227cc42b148e 0x10bc19186550c42 0x13e43a482ed0e92)))) (q (q (q (w 0x207a310c7410856 0x1ff452a83e50792 0x18ec31e88d9115e 0xf26176838b08d6) (w 0x233232ac0f10541 0x10e41e44825855e 0x1c7c39e86211353 0x1d24215850d0812)) (q (w 0x168a310c74109f2 0x29724fec4350646 0x11ec528864f0c1e 0x1cf4320838b0792) (w 0x185c28684090e3e 0xe7c1f286270cae 0x27f21e4c74905da 0x17d24fec6270c2e))) (q (q (w 0x2944220838700a2 0x2942368471023a 0x3cc376870513b6 0x1ce44fe80d301e2) (w 0x1cf43a283c90a9e 0x185c31588450e3e 0xf94312863d0c4e 0x10ac3a482ed073e)) (q (w 0x1d0427c8a470c42 0x143427c87491352 0x1c7c39e84090856 0x15544f743c98e82) (w 0xd0c16b847d0a56 0x11ac40b85388857 0x13e62a4840d0742 0x18f42b189f708d5))))) (q (q (q (q (w 0x19cc312853309da 0x1a0427c83e50c26 0x194c24d847b0be6 0x10ac3a482ed0962) (w 0x154439c83650716 0x15343a585490e9a 0x18f4352442b8e86 0xf9431386250c2e)) (q (w 0x27d416c83bc89f3 0x1d2c2a4874d08fa 0xe7c1c584f90a9a 0x1d041e487430856) (w 0xbb43a44613948e 0xe7c1c584f90c26 0x1d0c3a08a470856 0x1584295442b8792))) (q (q (w 0x168a2b0c47d12de 0x15843a48329064a 0xe2c235863b11b2 0x1c7c39e87450e8e) (w 0x1d2c2a4874d0e82 0x291c1e487430a9a 0x27ba192c42b0872 0xca623e8a4306aa)) (q (w 0x1d2419484ed14d5 0xe2c23584f905da 0x1d041b28325073e 0x15343a585490e9a) (w 0x10e452383c90e86 0x26c1fd43258856 0x1c144eb86a905ca 0x10bc06980f30646)))) (q (q (q (w 0x5e413043c98866 0x582215c927017a 0x15cc24e84f98b62 0x6f4287853704da) (w 0x142c282881f0412 0x18f43f889030ffa 0x1cec238863b0c7e 0x1d1421587490962)) (q (w 0xc943a6838b0e3e 0x91411a4561948e 0xfe2309c2a70546 0x1aa4382462185f6) (w 0xfec04d838b0172 0x153c3a583430626 0xe2c1e4434381a6 0x10cc1a187390772))) (q (q (w 0x291c2b083b914ce 0xb4c29c4343864a 0x15f433486850fa6 0x207c0de81830486) (w 0x18f448187fd0a16 0x12c42358a010c7e 0x1586448811a8793 0x26e43a4838b0791)) (q (w 0x153c3a6874b0772 0x10e438f87450a96 0x19ce32183fa8ca7 0x19043a4850f103d) (w 0x1ff433982e505f2 0x11ac31d863d0fe2 0x10ac24046738716 0x151c3a5855b09ca))))))))) (q (q (q (q (q (q (q (q (w 0x230433984270e9a 0xd0c21c87470e9a 0x1cda215ca47064a 0x1a06118867384e2) (w 0x1a04342c5570a5d 0xbec1fa83ff0da2 0x1ce421583b91182 0x291c3a383430ca6)) (q (w 0x1ff429c4343864a 0x13cc2fe866f0d06 0x12c41e4843d0876 0x104417489d68857) (w 0x1cf43a283c90856 0xe2c2a685490e3e 0x1d2c1928a350e92 0x1d0c2a4874d0a9a))) (q (q (w 0x14b2279ca470686 0x28c4329c53d045e 0x201c4f784bd09ee 0x12f616b847d05f2) (w 0x1d22337c2bd0221 0x13cc18384bd0856 0x1c7c39e87450716 0x154439c832506ca)) (q (w 0x15343a585490e9a 0xc9652383430e86 0x208a1a1c33f0869 0x8c412d442b8a96) (w 0x13ce04c80d0897b 0x1126226844905c5 0x298a28fc2230a3d 0x281c31c4681817a)))) (q (q (q (w 0xefc21746a5873e 0x26a619c89d0902f 0x26f24dcc235053d 0x19ec28d49d1813e) (w 0xe7c51c49db9132 0xa601480ce93eb 0x27de15f82c11461 0x288a4fec35b05c5)) (q (w 0x3cc1514a078872 0x28961de852a9447 0x15ca518c2311431 0x1a5251ac47b0be6) (w 0x4d409646958646 0x1a5420e4a3980be 0x1a56457862d07ca 0x210a520c2ff0949))) (q (q (w 0x1944a84a51879a 0xcd440b4951808a 0x29ce2a4882694d7 0xbc253ac33705c5) (w 0x15ec4df860705a2 0x107421080330112 0x6b2168c3e707ca 0xc044054a77838e)) (q (w 0x232430483309017 0xf6c1e8884294f3 0x29ae16e8a6a87b7 0x33253dc30306fd) (w 0x254253ec0150016 0x265c2844a7f81a6 0x2a0e22484349503 0xb42542c2f107c9))))) (q (q (q (q (w 0xf5452842d18752 0x2a1e2f3856294a3 0x2a263a68a730e85 0x2a2e19d8a7f0869) (w 0x2a2c460800d10ed 0x1d1c2378645108a 0xcec44b838112f6 0x2a3654483250e7e)) (q (w 0x2802547c33b1421 0x13b43a48a018962 0x12042728a8f0702 0x1cfc544833b151a) (w 0x1a544984a89864a 0xc9439f85490752 0x210c4ff84348d2b 0xbd446089318676))) (q (q (w 0x1a543a1833b06ee 0xc9439f874d0e8e 0x152416846958e82 0xf944a887d885a3) (w 0x210c21a839f01a6 0x18dc4d849ff8676 0x1d1c4ff88c10c6f 0xb443a18645108a)) (q (w 0x11ac31d88af0c5a 0x1c7c26284970702 0x1a54192873f0e7a 0x24c2168c7410e9a) (w 0x1a5619d84e50ab6 0x13b434a83811401 0x29cc3a1833b09ca 0x2a2416887490902)))) (q (q (q (w 0xb463a683250e7e 0x10ba324c2ff0c91 0xc6c41c469586e6 0x1d2c2a388269403) (w 0xbba168c74d05a2 0x13622d5c5ab0c06 0x5242788507036a 0x14dc24e85fd0302)) (q (w 0x12c41c983910a6a 0x1c7c39e874511ba 0x25e4411866d08ea 0x1d24351865f1132) (w 0xb6422a48dd8a8e 0x814104857c94e7 0x2a36053811e9513 0x4c2548c32306f5))) (q (q (w 0x106408d4a9380ca 0x15344134a9587ce 0xc6418d880a952f 0x1d1c23e88071072) (w 0x27342974a9985fe 0x12cc382853b12ce 0x271c18b809b0176 0x271a4e6c2ff0fee)) (q (w 0x2a5c3a183b90c86 0x1cfc1688a990e96 0xc0c41c4a9b864a 0x2a7623e874705b2) (w 0x11f454e856f1449 0xc9439f8a9d898a 0x2a5c3a54a9f8812 0xc641bb4a97953e)))))) (q (q (q (q (q (w 0x26a452c82f5100e 0x251a52cc47d0676 0x1ac43eb84ab095e 0x240c1be805d001e) (w 0x2a7e192873f0c7e 0x249a550c4af0955 0x296c4934aa38462 0x1bb252dc52f0a66)) (q (w 0x113c03688cd01fa 0x254421a86b10fae 0xdfc0228a7f00ba 0x18dc17149518e76) (w 0x296c1db895106a6 0x1d1c54f83811546 0x1ff43228595108a 0x208c2a787390c7a))) (q (q (w 0x1cfc52c874b0c76 0xc9439f8303064a 0x254602e89068c6f 0x11ac1c083950d62) (w 0x2a6c54b87430c6e 0x11ae16883250e7e 0x1ce4493864310b9 0x18de31d88230aa2)) (q (w 0x28341e4464388da 0x1904262833b05ca 0x14cc295847308fe 0x18f43f887fd103e) (w 0x143438f87450c76 0xee423686418e92 0xc9439f86430e86 0x272404d89ba8c87)))) (q (q (q (w 0x1ce4493823104ba 0x22bc411854d0aa2 0x26ee192873f0c76 0x2726321874108da) (w 0x12742b9825109f1 0x142c26384f10306 0x1c7c3a283c90a0a 0x17435843c98962)) (q (w 0xe041ca837d09f3 0xf9412182e50792 0x1ff41cf881f07ce 0x22bc3f888231206) (w 0x18ec31f863d0c82 0x1d2428683250e7e 0x1d0c321874108da 0xb46168846b1392))) (q (q (w 0xe641e4c2f706f9 0x1fea320c05d08d7 0x148c5204643866e 0xcdc508471f8fee) (w 0x27261a088968ff7 0x296e16b82dd0801 0xdfa54bc2450465 0x173c1124a9b8646)) (q (w 0x173e10c8520844b 0x2452551c5fd0d05 0x22bc4ff4aa585ca 0x11c4322863b108a) (w 0xb4421c89310702 0x28ca4ffc3250e7e 0xc0c2554aa782f2 0xe643eb4aa982f2))))) (q (q (q (q (w 0x2ab61e683c09557 0x1ac4484c05d1211 0x18ec238886d0702 0x1cfc3a085491046) (w 0x2abe3a1874d064a 0x11c2500ca010949 0x1804542468b8d16 0x1741be4ab19192)) (q (w 0xe0435882e51567 0x18a4238886d07ca 0x1cfc41185790c76 0x2abc1d48549064a) (w 0x2ac2557c7430e9a 0x18ec31484710726 0x1cf43a288230af2 0x27045454ab1864a))) (q (q (w 0x24c419d838106fe 0x1cfc17f82d10872 0x29fc1bf4a8b864a 0xecc17183351136) (w 0x2ad617f87471302 0x2ad255bc01307f1 0x19241c083191382 0x2a2c2418a41095a)) (q (w 0xc9439f8aaf05fe 0x1d044ff8aae8c93 0xe0448349c18c92 0x18ec2d0847114fe) (w 0xe7c21988230af2 0x1cfc55782d10872 0x27043a58547064a 0x14d43f64a7f8e9a)))) (q (q (q (w 0xd341728ab1094a 0x1a24314847107ca 0x29fc41185790c76 0x19243a0849705a2) (w 0x27043a585470906 0x13b44fd44a58e9a 0xcec1c084e508e2 0x237441446499262)) (q (w 0x12c4324874b0a8e 0xb4421c83250e7e 0x12943a48481155e 0xd5c44b44a58e9a) (w 0x20ec4fb856306ba 0xb7441c84b30a52 0x12ce17f874705ae 0x13b41718aab0a11))) (q (q (w 0x29344e68563076a 0x191431f88451206 0x12cc4e4838108e2 0x10fc37684390e8e) (w 0x129454c82d10e86 0x20e2259c3250e7e 0xc6438f4649949e 0x192416b89c9062e)) (q (w 0xbfc3a384b30a76 0xc9439f84a51532 0x13f426b44b3924e 0x17cc34184790a72) (w 0x11c41c988c90bfa 0x102c44587fd0cbe 0x2ac42bc88990d46 0x1d0454e874b0a9a))))))) (q (q (q (q (q (q (w 0x1cf43a284970966 0x129428683250e7e 0xb443a1843b087a 0xdf423d87e68967) (w 0x1fc4411805d0a9a 0x17cc34185390d12 0xe4c35888c90bfa 0x18dc238886d0702)) (q (w 0xc9439f873d0e8a 0x10ec21e84a50a1a 0x1d2425882d10e86 0x17443346378966) (w 0x14e434488af1046 0xe4c35885fd0d06 0x26ec238886d0702 0x1d2425886370e82))) (q (q (w 0x1d0c21e843b0966 0xc9439f873d0e8a 0x12ce252850d05a2 0xdf431bc3810d51) (w 0x26c05c800d0e0a 0x192606982ff138e 0xbcc1fd80bd0ce5 0x192423f8a49080e)) (q (w 0x210c19a88110da2 0x299c1dc842f0866 0x129416884390e8e 0x1926192873f0966) (w 0xdf454f886d09f1 0x13e6192873f0606 0x153c39c8971124d 0xe04238863b1046)))) (q (q (q (w 0x129452c874b09f2 0x13e6192873f0966 0x21b4339c9970a15 0x1ac43eb8683872a) (w 0x277423582e28d63 0x11ae3a383b700ba 0xcd429d864105c5 0x1ac4235842f0a56)) (q (w 0x1d1c4ff847f0962 0x12cc25282d10872 0x13e43a483250e7e 0xf9a168c6490e82) (w 0x204451f43258752 0x12961d483e488d7 0xfd2259c4b10a15 0xa4a27cc3b905e6))) (q (q (w 0x2a0443646418b0a 0x63c2614649872a 0x11f441c46b18636 0x7bc0bb847e8da3) (w 0x2e43ab471f8356 0x1ce64a684590262 0xfe23a1c33b14f5 0x16e40d147458602)) (q (w 0x904159802d0ae6 0x76c0ef84cd055e 0x1cdc0ac8823058e 0x1d7c18188730956) (w 0x142425784bb0962 0x12ee3ad87210a16 0x194428784c708f5 0x1274121857d1046))))) (q (q (q (q (w 0x1d7c258881f0a0a 0x1cdc0f7815902ee 0x7cc0ff82050412 0x1fc448187fd0976) (w 0x18fc31e85f11172 0x1c8423886450c76 0xaf437744bb8eb6 0x15343b044c7887e)) (q (w 0x1d264fa84208e8f 0x5223a5c38b0ea9 0x1fb60df82750482 0x5242c482770035) (w 0x6dc1208181061a 0x7740ef806f06de 0x22e42ca88d9058e 0x11c4322863b0be2))) (q (q (w 0x8041c6875b0e42 0x1d5402c86b30ea2 0x6e022896300ca 0x116c1fd82e51165) (w 0xc360d582a680df 0x6e00d80630e6d 0x154437780ef0eb1 0x1d3c1638823055e)) (q (w 0x1d8c4b787608b13 0x1d744118a3b0a9a 0x1624079875911b2 0x240c28584b10ebe) (w 0x18fc44584ed0be2 0x11c432486450c76 0x4c0f745898ea2 0x219e23e84ea9073)))) (q (q (q (w 0x2ac459c2770da5 0x22ca493c75111bb 0x249c0978751026e 0xdfa498c6b30036) (w 0x258e4ca8301085a 0xc041fc83cd1029 0x11643ab896f932a 0x25c600d875d1256)) (q (w 0x1d524cbc1331165 0x82c1ca84bb0b12 0x265c37789310036 0x4ba25dc12312e2) (w 0x1d4400d84bb11ba 0x12ec49381308977 0x38c2bd401b8036 0x7e42b944bb81be))) (q (q (w 0x15441d5458983ea 0x237627181f08757 0x15da493c177095a 0x522498c0e101ca) (w 0xa9a0fac1f503f2 0x15f20fcc2a3048a 0x3c4151424584ea 0xf5c1e6852a92e3)) (q (w 0x26ee02d81ee932f 0xa8a4e0c16b0955 0x11f44cb49c98356 0x12941d488e0939b) (w 0x27d6461881891c3 0x7c24fbc02f137d 0x143425149fb802e 0x7bc49181f08947)))))) (q (q (q (q (q (w 0x27fe034837c9247 0xf9251fc3530681 0xcf2311c4250c46 0x13ac526c4e706ae) (w 0x296646d836c949f 0x100e20182d90809 0x55a202caa30a71 0x1840f745398eba)) (q (w 0x29fe0b581ea94f7 0x2a0606d84630239 0x2522545c2f505c5 0x23dc19a881104e2) (w 0x2a66432894111de 0xd74274819512c1 0x254c1718483095e 0x21dc25684ab0d5e))) (q (q (w 0x17403383b90766 0x114420800d001e 0x23dc44b82ff06fe 0x1174432894111de) (w 0x57c130894c9083 0x1abc4a9820103be 0x114007805d00ce 0xc0442088f106fe)) (q (w 0x2586477894108ba 0x204c100866d0965 0x254c420896111e2 0xe0402e80670d5e) (w 0x23bc1808a1106fe 0x261434a48f19282 0xecc4a7469587f6 0x23dc477886505c6)))) (q (q (q (w 0x2a6405e894c92a7 0x1a544a9837307ea 0x23dc17183b31282 0xe5c1cc886511de) (w 0x230421946959282 0x253405e88ee92a7 0x1a5448488ee92c3 0x2a644b046959282)) (q (w 0xc0447783f507f6 0x26164bc849c92c3 0x8d2478c00d11e1 0x23c41bf4a998492) (w 0x169c30648f19282 0x250418088f0953b 0x9dc06248f191de 0xb8c17987e91292))) (q (q (w 0x23dc1d988f1066a 0x2a7e432894111de 0x25044778961085d 0xb9424f496190ca) (w 0x2d413083fb02b2 0x9dc1368949129a 0x3141ca84b10416 0x2a7c34a86af11de)) (q (w 0x111c0068814893f 0x23dc4e387f712c2 0x250424f871905fe 0x280234ac86511de) (w 0xbfc47b89430906 0xee44a0849f0e32 0x1c64420886511de 0x29a2420c695093e))))) (q (q (q (q (w 0xcd424182e30026 0x21041fc88f11286 0x23dc34a83b90766 0x127c38c82ff10ca) (w 0x127e22e88ef1282 0x254a2e5c5cb03bd 0x1a561fd83f70626 0xabc420c925058d)) (q (w 0x7c40f98195018a 0x312432c56503de 0x23be2b281f3122e 0x127a478c3b312a5) (w 0x2ab41fc48f78172 0x10d41e789fc922f 0xc461888925886e 0x4c450893b1245))) (q (q (w 0x250624f80b9002a 0x14c429582490465 0x252651f837c9287 0x22041be494d9142) (w 0xc044ca88a11103 0x127c05c812e92c3 0x27f624f80631272 0x14c251fc3b90a61)) (q (w 0x9261dc852b0492 0x14c254fc1b71235 0x9261dc82490466 0x1da437b817310c9) (w 0x34c07980ef024a 0x27f4497845b093e 0x21d2092c96b1256 0x25ac495812500c6)))) (q (q (q (w 0x116422d879b093e 0x27f60ba8260824b 0x1a4551c0b70261 0x1ce2555c49f024a) (w 0x2aac05c80ab1266 0x127c03484590262 0x17743d94739824a 0x6c40a882330a62)) (q (w 0x1ec43ab8565032a 0x87c29887b28363 0x6c40f688ef0432 0xc8c19d842d08fe) (w 0x5dc3ab88a10f5e 0x1be44328173002e 0x3bc069845911a2 0x494034873901e6))) (q (q (w 0x10b445041b1893e 0x25040d88301132a 0x494034873901e6 0x2e44b041b1893e) (w 0x6c43db87a900d2 0x127c22c8457024a 0x2e440d812e824b 0xb1a0d8c7eb093e)) (q (w 0xf341fc45dd855e 0x281239cc301132a 0x194483481b80ca 0x87c131892a90cb) (w 0x176c0ee48ef8432 0x13ac53b84e48bb7 0x12bc481893c9283 0x120429084ab0cfa)))))))) (q (q (q (q (q (q (q (w 0x6744be84eb08e6 0x49439f8565032a 0x31233ec92908b6 0x6c33e85db03fa) (w 0xee449488ef04c2 0x1aec1fd839f085a 0x1da402c800f0022 0x127c06980f30252)) (q (w 0x11643cd80450362 0x4a622d81250e7e 0x34094812b093d 0x6c617f84ac8253) (w 0x4a624f80650251 0x20f4157844f0df1 0x10cc19d87b1033a 0x127a2edc1fd086e))) (q (q (w 0x24ca094c129025e 0x19f624f80ab08b2 0xc461bf831106f5 0x127c05b867d0ead) (w 0xb8a33ec12908b2 0x2e433e473f85f2 0x13aa094c49f0252 0x57448d467d8676)) (q (w 0x48c452896e91df 0x1ad2452c129093e 0x258c45249298402 0x2296094849f0246) (w 0x16aa499c4ed09d1 0xd6c1ce45ab8592 0x258645c81da86b7 0x229424f88f70261)))) (q (q (q (w 0x124452087c0914b 0x22044e348f7891e 0x2052440c2ff12f6 0x246a4b1c3cd07da) (w 0xfe2502c2cf090e 0x210218ac31b062a 0x67406282af03fe 0x4944c7856512fa)) (q (w 0x26041dc84811282 0x116c3b4826102f2 0x26042168125125e 0x1bdc07980d304c2) (w 0x24bc09880ef08b6 0x24aa420c49f114a 0x2e4452884112d6 0x9844954841893e))) (q (q (w 0x127c093800f12d6 0x12b2093c8410252 0xfe2452c00f0022 0x11ac09f492b85f2) (w 0x2104032812688d7 0x4944514127893e 0x93404b4125824e 0x176c2b1811307a2)) (q (w 0x4cc22784ed006e 0x1be426d806d01de 0xaa4157865f0b26 0x77441e85c30b92) (w 0xc8c19d87b1033a 0x113c21a40378aca 0x24cc28445c381de 0x6540ce89030f62))))) (q (q (q (q (w 0xabc2ee883d0bda 0x31401b85c30df2 0x24e4094849f11a2 0x80422c81270fd6) (w 0x22f201bc395024a 0x127c0798131016e 0x12b22edc1270fd6 0x176c01b45dd802a)) (q (w 0x24e424f806508b2 0xe042844037824e 0xdec420c4ed0bb7 0x240c3d8893b09d2) (w 0x20f42f68195033a 0x49c49c82af058e 0xc42451c12503fe 0x1d5a497c9391276))) (q (q (w 0x3cc098826b016e 0x1b7437c88a30ed6 0x17c09b8135018a 0x4a424f80370d7a) (w 0x116409387eb1272 0x228e0798aa2806f 0x1d5c13580ab0db9 0x31407981311146)) (q (w 0x127c01b804508b2 0x312451c1270fd6 0x2104508496b83fe 0x6743d8893b09d2) (w 0x17644818293032a 0xabc16385e90bda 0x159406980ef0df2 0x228c46887eb1272)))) (q (q (q (w 0x127c092845912d6 0x1faa420c0c5024e 0x1b72497c127125e 0x4cc2f0493b84ee) (w 0x2a8c3ab82af0df2 0x86c2788a048bc3 0x13740ad802b011e 0x76c149828f09b6)) (q (w 0x17a440985d90cba 0x2a8c3ab85e1058e 0x24e42b283110646 0x674062872b0fd6) (w 0x114420892f0f62 0x228c46887ad006e 0x4a4092845912d6 0x207a01bc127093e))) (q (q (w 0xf3c1df40c58a66 0x49e0e182a6824b 0x4a617183b712a5 0x70e273835709d5) (w 0x86e02680530d5d 0x86c38780490d75 0x127e1c7850a8437 0x24022b2c38b143d)) (q (w 0x296423845d980a6 0x29c1f345e18716 0x1c3c06c86f68cbb 0xe2c1b646f98ed2) (w 0x21060ff877a8fd7 0x1c2a451c95f0bf5 0x16f2468c77b00a6 0x55a497c1a10aee)))))) (q (q (q (q (q (w 0x1dc40ab49398f92 0x2ac031812e92bf 0x7b400781ea92d7 0x263e38b815692fb) (w 0x1e0c50fc1a502ad 0x29de3c1815694b3 0x4c2555c0b104c5 0xc0c00c4aaf80c6)) (q (w 0x2ad623e84ac9563 0x2ae63c282ed0ef9 0x158a55dc47d094d 0x4dc34f4abd8a82) (w 0x2b063f8849c957f 0x248a561c2bb1371 0x139a562c1f1034e 0x2b260d38ac789ee))) (q (q (w 0x25560d289550545 0x7c2565c17303e1 0x2aba566c263053a 0x2b3e0798aaf8172) (w 0x2aba568c17304c5 0xe2c2374ad381da 0x2b5e176875495ab 0xa7a56cc4750ebd)) (q (w 0x6ac5274adb856e 0x2b760d584ea949f 0x7ba56fc4911455 0x2b8e4528ae182ee) (w 0x7a2572c1691375 0x83c0f4c16900b6 0x20e6006883895cf 0x7fc574c4b10a0d)))) (q (q (q (w 0xf9445d836a95d7 0x25c615e897086d7 0x2bb638e85490e25 0x208a577c037104d) (w 0xc9c2114af18a8e 0x2bd6078843295e7 0x201a57bc19d09b1 0x8ca57cc31b0626)) (q (w 0xb74512853d04c2 0xc1400a8017067a 0x27a2512c47d0606 0x2bf61718afb876e) (w 0x1c5c17e8a250672 0x26741714a2588fa 0x267623e87170672 0x1abc57fc39513ad))) (q (q (w 0xcf41a983590102 0x263c515818f133a 0x6a417e88a50016 0x11f4512822f053a) (w 0xc8c181870f05ca 0xb8c19c83bc933b 0x14c4353830505fa 0x267623e8717133a)) (q (w 0x2bf2512c88f03bd 0x1c5c4ce81c305fa 0x26740e1833d08fa 0x29220e1c30308fa) (w 0x290c38b8a1b08fa 0xe14202499d8386 0x240c34485050712 0xe7c1f28627115e))))) (q (q (q (q (w 0x286c1e2853b0a56 0x26743888a2b095e 0x1c3438b871308c2 0xb9423e850d0e2a) (w 0x290c27683030e1e 0x2bec50d46278386 0x11f40e18a430e2e 0x6b20e1c2fd0c4e)) (q (w 0x14f4296822f02ee 0x70c23e84ad02a2 0x204c33689468c4f 0x204357820103b6) (w 0x130c18c831f114a 0x7040e281a70e0a 0x12bc0ca8627131e 0x11f4256818b02b2))) (q (q (w 0x1b32313c1c3100e 0x4c066870584e2 0x8b41238707095a 0x263c18f853d0a5a) (w 0x1c5c27b84c31402 0x70c40384ad0316 0x70e23e862709ce 0x159a313c33b06f5)) (q (w 0x20d62a38475106a 0x96a4a3c3190985 0x2d4388499d846e 0x70e0e1871c95f7) (w 0x2bf60c7818b03dd 0x2c06096800d0255 0x14c4d283970ea9 0x14c3aa43978e6e)))) (q (q (q (w 0xeae23183aa934b 0xc9232ec4670cb9 0x2ac55f432588be 0x2b4605e8ad0957f) (w 0x2082350c4690d41 0x119c546482188c6 0x2c0e22e8578951b 0x28122b2c45b0ac9)) (q (w 0x153c57b4a05828e 0x116622c8a0295ef 0x24ba501c2cb14f1 0x15344d7492f8286) (w 0x1aae23486aa935f 0x2382311c45f0c45 0x50447748e18a92 0xdae232836a91df))) (q (q (w 0x1662143c54b050d 0x117c252459988ce 0x1fae22d87ea894b 0x178253cc45b15a9) (w 0x116c51b45e188b6 0x26be23089ae95ab 0x253222fc45f11c1 0xabc3fc48e180d2)) (q (w 0x13ea582c54f129b 0x163402b4b07838e 0x34517458d8ae2 0x2c2621c8432945f) (w 0x28a2195c32b0ad1 0x20c2514c80708fa 0x11d424e4b0b837e 0xc4619d8310961b))))))) (q (q (q (q (q (q (w 0x7ba587c3530679 0xc8c3114b1182e6 0x130a311c37b05ca 0x29ba589c4a714d2) (w 0x19c2b54b1582e6 0x2c6625887cc962f 0x137258dc4b10f95 0x6ac4be4b1d864e)) (q (w 0x2c861e883f6963f 0x1b32591c0b504b9 0xea428d4afb95f6 0x2c9e2478156964b) (w 0x178a594c22b02ad 0x3dc15145a98b52 0x2cae1dc852a8bc7 0x2cb606b80d50af5))) (q (q (w 0x1202597c0f10869 0x16c0f84b3191ce 0x2cd619184e89667 0x98259bcb291431) (w 0x2ca412e4b39802a 0x17fa59dc01302da 0xc142554b3d9512 0x3c0068260967f)) (q (w 0x10da5a1c9571683 0x5d412d4b458646 0x2c261cf8b08968f 0x974130816f1651) (w 0x2d2e05e82609693 0x29525a6c2ed0e1d 0x545a44a5585da 0xa825a7c16f095a)))) (q (q (q (w 0x1b8c0ab4b51856e 0x2d563e2815696a7 0x2d5e3d1815f0ea9 0x20845acc0d90df5) (w 0xdc2364b5b823a 0xa4e2a7829296bb 0x1e9a5acc0e716b1 0x151c3ba4b5f809a)) (q (w 0x27436e4b618a96 0x6743b04b63814e 0x39c3754b658e9e 0x27c3b54b6781ba) (w 0x1d5a5b4c6d50e12 0x1b4e5b186d3013e 0x23ea3abc7c102ad 0x1c2404e804902be))) (q (q (w 0x2d8e36a86b50ee6 0x223e0ee888f06d9 0x17ea5b5c32309b5 0xee434a496192c2) (w 0x23fe23488fe8d2b 0x77c0ed802d153d 0x2dbe058826096db 0xb1a563c1a9158d)) (q (w 0x2cec1304b7183fe 0x604121814896e7 0x6341084243891a 0xdba5bac08300fe) (w 0x10e40884b7785da 0x2dee0b481ee96f3 0x1c425becaeb0ef9 0x13943d84b7f8092))))) (q (q (q (q (w 0xc8c23984ed0992 0x14ac1e2884e8993 0x1ecc202879b09ca 0xe4c1c8838b09da) (w 0x142c28385330a1e 0x17b43fe8903103e 0x11cc3d5878d0bd6 0x11ea287c4b10f62)) (q (w 0x17e421d841d074e 0x198c33287a90be6 0x1e6c27287d30676 0xe2c27684c9037e) (w 0x142c28383930722 0x159c2bc89030c6a 0x1ec423987ab0f1a 0xe4458544c9806e))) (q (q (w 0x25c22f5c50b0a0e 0xab451a45f98356 0xdc41146658a96 0x28d616385e9109f) (w 0x28d2585c0ed1601 0xb1a264c4b10992 0x2cda287c4c90a1e 0x139c0d48b81936a)) (q (w 0x13dc5c04b838f5a 0x19943b58b859706 0x22f413b82730dba 0x1eac264850f04ea) (w 0x1ec4239872b0f5a 0xe4c1c885fe8993 0x1ff440f88290a6a 0x194423d80371132)))) (q (q (q (w 0x1eac3c682731512 0x15f2287c4c90e56 0x152c23d865104e6 0x1d042878b1f0ed6) (w 0x7cc0ff82050412 0x1ec439587ab0992 0x6545b544c98efa 0x143e03081ed06f6)) (q (w 0x17ac40f83cb104d 0x1e343fc824104ea 0x22643fe872b0f56 0x240c258850b0726) (w 0xdc3be86658ace 0xe2c287879a96d7 0x1af441483810a02 0x7cc0ff820b0e82))) (q (q (w 0x13242b3866116d6 0x22f2287c77d006e 0x153c3b58b6b9462 0x132423a87b30a1e) (w 0xa8407983bc8993 0x77c01681a28a1f 0x5e45b74b8783b6 0x28ce0bb8a329713)) (q (w 0x5d4589814b169d 0x2e2e41c89fc969f 0x2e2a5c6c16503b5 0x220c0ba8b13031e) (w 0x13243d784731107 0x65c2be4b8f917a 0x9cc1368275171a 0x1dac39587ab1026)))))) (q (q (q (w 0x16dc5c7874103fe 0x248426484770ca2 0x2e465c7874103fe 0x91615682ab0489) (w 0x1eac23b86511722 0x2e463b584c90e56 0x142c1c583030f35 0x56425684a7095e)) (q (w 0x17ec33688b903b6 0x2e442a7819d1046 0x1dac5c7874103fe 0xdc26487af08e6) (w 0x2d3e5a788bc971f 0x13243d784730f5a 0x5640be8b129723 0x2e4e2df8b870afa))) (q (q (w 0x2e4c0d980b11691 0x22f413b82730dba 0x1cac3d687ab1026 0x194413d87af08e6) (w 0x2e443a084c908ee 0x29b41714b91971e 0x17f43cd83c513a6 0xe441c9838b117a)) (q (w 0x1eac3c68b9110e2 0xdc3d784730f5a 0x132423b864f0f62 0x7fc58f874094db) (w 0x2e3c3d88a6d03e6 0x2e465b587b294db 0x2e3c01b88230a8e 0xa6d94da))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134346),(13,12215115830),(20,7969754636150751019153),(27,95),(55,7933045790085596438542),(98,25234940007),(146,133055739773139),(147,8633927509641927180442),(148,8966144560948097646746),(164,14905419600110310195234),(176,1324087980348211239),(177,1324114368627277863),(178,1324114369164148775),(204,264949393987766175309473579026),(208,10994520702001000833034),(209,10994736881380184383498),(216,1040455773166624934),(225,1058472916629209118),(232,129206173802669),(244,792729753094529169),(250,122105197422654854925770786),(252,102816485294234),(265,11879694480),(266,1053968764360220736),(269,927828394320977935),(274,14757656497436332810258),(275,11289920813158069854226),(276,11289920815357093109778),(289,1819518573841014818),(290,15089887047995372298274),(292,8966135553749580988598),(293,134702725243050),(323,7505387856700126030729720984199195),(328,4501428925339412086810),(329,11585037196439035658266),(360,11677712430),(362,14794739153262386675778),(375,1468220762757857351),(376,1468229558850879559),(390,1058448728716075162),(392,8670996655768945770638),(394,128107534688406),(402,1540294300586926102),(404,73450951463264434129682638),(405,117571983916580067761995794),(407,12175256455500821782538),(408,12175328513094859710474),(409,12175328519691929477130),(417,8634067138824441004186),(429,121510062260368),(432,8154384215269987958920),(437,3210102807980673679430),(459,63173938059685388611739663),(469,12765561280205473407007),(472,12470512453668838203410),(484,114363102470286),(493,1103511116020621519),(494,121508115734677),(513,14564376728),(514,930965367765838157134533558338),(533,227056869425211),(546,247616118703174372530829410332),(548,1026942225773822109),(552,125359158263965),(556,391857152744415257),(559,4243165518152533065754),(565,564565645204101074993215144080),(571,194620672491619),(572,194621209362531),(573,194621209395299),(575,15705358563),(576,16242229475),(577,16242262243),(591,1657381842778980369),(592,108205613165563492789141574),(593,124807925784691),(594,1540294300586926150),(596,1044962122311262374),(601,202317052379184),(605,15089733922307694649371),(606,133603213631654),(607,15638249672),(608,15638249640),(609,15638003880),(611,6973711533054328791094),(612,117654657196118),(633,65289816489413132611166344),(636,8966104026902922125513),(637,130307833036972),(647,64685353719232801715667103),(655,111830139842387967987900435),(668,819754099772031030),(672,134706416484532),(681,15053097169580437749818),(688,3468402261005659488278),(690,7248609359),(691,28455157854),(692,1751936541212688394),(693,114363102060686),(694,1769950939722170378),(695,134706483552362),(696,1787965338231652362),(697,14315123789751604543522),(698,2312442300355490579888528234397714),(699,1823994135250616330),(700,28723593310),(701,1842008533760098314),(702,15089887040847405711394),(703,3449143),(704,486432744583692336),(705,235851553144912),(706,3547451),(707,128657491705979),(708,117269494144196338226946082),(710,193138595101796551330933891082),(711,3318031),(712,3481873),(713,3514641),(714,3547409),(716,391858249638559769),(720,3514655),(721,1504258906229694538),(722,14499591230488700059682),(723,14647165183078376472610),(724,11695686131284848214050),(725,30226318708691662164000839),(726,14610375311811408511034),(727,133606032556210),(728,3186983),(731,3350823),(732,3186987),(735,3350827),(736,2482463),(737,120410080534685),(739,20334985310),(741,3837283081693209870350),(742,282280554095039643588122443794),(743,13651396825956295131218),(745,1400645325454360590),(747,3547447),(748,4501428935783967088662),(749,202324166148144),(750,127008760971415),(751,2842939),(752,5302206478),(753,8043627195683057156252),(755,16443400371),(757,500912926100015578179302155941477232214050),(760,3547457),(761,3187043),(762,247613398103517356855681761290),(763,14757949264401084923962),(764,1058466321506099357),(765,28992028766),(766,14942313105852063088706),(767,15052993570294320398402),(768,3187015),(770,3318087),(772,3187019),(773,3219787),(775,3318091),(777,1089973926376063130),(779,3481935),(780,3514703),(784,118761685852310),(785,4219253764885110546248759616618522),(786,3449175),(787,1058466322915647630),(788,3514711),(790,3383643),(791,2842911),(794,3514715),(795,114901045690390),(796,1288077325875011610),(800,15975429839976319500314),(801,1058459725644046478),(803,3252579),(804,59379936526353),(805,3285347),(806,1693421087574777939),(809,133605830910133),(810,986391685037965469),(811,3481959),(814,1540278906819895327),(815,3416427),(816,3481963),(818,64682032818859090414936112),(821,549486987993079839),(823,8117409653533988569228),(824,51683221266491),(825,194070782279728),(828,3416435),(829,3449203),(830,1058470171944542378),(832,127008090284215),(833,57180913270801),(834,133605495554226),(835,963872583026606138),(837,63778654502992),(838,67076518281296),(839,126456051843137),(841,116560246276245),(842,8966144560948835467414),(843,1053945129088696474),(844,1382641371768307722),(845,120410483581133),(846,247615514129579597174357114890),(847,87971601760401),(848,1288072926217846801),(849,27918286942),(850,86446313656174570914635807),(851,133605831123122),(852,43982545698838),(853,355825054573084689),(856,15638143153),(872,8966176092744169619654),(873,963870386016215063),(892,7600896314770914394139),(898,86871619592222),(911,8375664079363223412878),(924,118211795869846),(927,8523422700980582056135),(929,1058472920723611790),(930,118761685901462),(931,1053942376617959478),(932,57493492350534277603197605072603930650),(933,113261912137782),(939,1035926881885814886),(1000,1094495120471548102),(1001,1639370194860736556),(1002,11677343761),(1003,11678122033),(1004,113813010628679),(1005,1504246261309063238),(1006,183623744045126),(1007,196819561537571),(1008,1026940026280878283),(1009,1094495670428688586),(1010,113813011112078),(1011,1612398074985767010),(1012,1026938926232289433),(1013,183623744045070),(1014,14905460158896645054498),(1015,11142049619144025038865),(1016,3383655),(1017,3383583),(1018,2629919),(1019,1040450275608510671),(1020,549490835948273712),(1021,129206576603341),(1022,3449209),(1023,118208238706833),(1024,114363101986887),(1025,119311240405144),(1026,2892063),(1027,1094503917638443206),(1028,118761685827727),(1029,118761685909711),(1030,1026937277300465809),(1031,127008023134361),(1032,1026940026482163865),(1033,3383599),(1034,8412692695292820635790),(1035,8929215044004330766538),(1036,23622975519),(1037,113811735707807),(1038,86871619674142),(1039,25233883239),(1040,1288079525166702606),(1041,27716960350),(1042,3468402252761201508381),(1043,8188051548),(1044,8188051536),(1045,63778587426886),(1046,3984857034282886316046),(1047,86871082934302),(1048,2028448957264014187371642338213922),(1049,67077994766430),(1050,4243233078744483151910),(1051,1040455772629704902),(1052,11812593815),(1053,127005875388585),(1054,2398346971951317467150),(1055,1103515514000031955),(1056,113254932553775),(1057,1058466873409683663),(1058,3547423),(1059,128655075131457),(1060,202317388120143),(1061,3023183),(1062,549495785696919600),(1063,3383418),(1064,1026937277166223559),(1065,269902968788159846498022473772),(1066,269902968788123804504984715298),(1067,1058448728514674830),(1068,1058459724436398255),(1069,11142297321521979711530),(1070,133603213631638),(1071,12282355862),(1072,12282355865),(1073,74055672631994579234283722),(1074,127007553347743),(1075,1094503917571096746),(1076,1094478076094898346),(1077,100617260548135),(1078,23623090193),(1079,11142315338119512449038),(1080,27649622096),(1081,127558852591791),(1082,968374535870169230),(1083,118211527385238),(1084,3023207),(1085,486445391182159942),(1086,1364642366220353550),(1087,2629947),(1088,8523422700980246069390),(1089,127008761110703),(1090,28412155107915735849156622),(1091,103914385440826),(1092,932341340871843994),(1093,3514721),(1094,2892097),(1095,232756908816962640674497576974),(1096,157786227572816),(1097,549489738181656602),(1098,3416379),(1099,1040449725382910154),(1100,28186722398),(1101,120410416455834),(1102,3481903),(1103,2398346971951317434382),(1104,932356186829086879),(1105,4501428925339412086826),(1106,15503999119),(1107,1630370142498889802),(1108,2810167),(1109,2810143),(1110,3468379737509964496918),(1111,3383639),(1112,134706416525492),(1113,100065759207478),(1114,1292563332980850710),(1115,4501428918741536915470),(1116,3547439),(1117,2810191),(1118,14362787926),(1119,1040432131183337622),(1120,125359158419656),(1121,2892119),(1122,932341891634380959),(1123,963869287847886934),(1124,14315123807345938333762),(1125,16309330098),(1126,423388946870272048),(1127,986391133402873998),(1128,927828388952268815),(1129,1062978718233223343),(1130,932341340804694166),(1131,1094504467595583658),(1132,3383631),(1133,2892111),(1134,8670992143371077992590),(1135,3416411),(1136,8634058125027579388063),(1137,2744607),(1138,1044962120432017583),(1139,1040432130981970062),(1140,8486340029205837258813),(1141,8929061886975671803965),(1142,196819494158374),(1143,2089335797133173826439968242941962),(1144,8412701704141745488026),(1145,8633787858466026315806),(1146,116560246309013),(1147,125908511481958),(1148,16309330130),(1149,28411527860064937010446350),(1150,8486340030308973068315),(1151,2914918868503522131982),(1152,549490833666261006),(1153,3481969),(1154,14295900304),(1155,127007553347726),(1156,118211460325521),(1157,716158662750707862),(1158,1053962723422486682),(1159,7933032288087505485960),(1160,8486484158686758821927),(1161,118211393175694),(1162,113812742193233),(1163,8929206034605851328662),(1164,1094477526070509718),(1165,247607957051759260403119570954),(1166,102816283836477),(1167,11142315338119445266446),(1168,226503757889584),(1169,1053944579131490446),(1170,8412701700842472407194),(1171,8671010157771131052174),(1172,837748699420827695),(1173,1040450275608436886),(1174,990912328639144095),(1175,19949416053143706691321866),(1176,14942272563556993196059),(1177,129206173646957),(1178,129207783759915),(1179,1058466322848465038),(1180,1089970077414260850),(1181,117657945423937),(1182,202317119217681),(1183,184175177629744),(1184,1058470170803519662),(1185,1094498968359354550),(1186,1058448728581857422),(1187,15638077608),(1188,8634058125027915120782),(1189,10603651102),(1190,4501428928088191139869),(1191,1026941125658230984),(1192,127007553347729),(1193,1026941125658214554),(1194,842269349196808334),(1195,96218677321870),(1196,134706416500947),(1197,7711671378445182664856),(1198,8412710713539755106449),(1199,837768498281513018),(1200,4501428918741536948262),(1201,8412692696942356586638),(1202,986391134678106271),(1203,1288079525166702614),(1204,12282380327),(1205,96218006151321),(1206,1058466323049865370),(1207,1026938926433222798),(1208,120409073991837),(1209,113810661957786),(1210,972895730905194646),(1211,8080624275417260540046),(1212,3449191),(1213,1040449725315760270),(1214,11812593834),(1215,118211594215574),(1216,14430126247),(1217,1026942225639637192),(1218,1896072624640639014),(1219,936862535503962271),(1220,114363102478503),(1221,87420771614784),(1222,113813010833550),(1223,810742502202261534),(1224,99517681959056),(1225,11141300249),(1226,118211594543254),(1227,133605831155925),(1228,100616455241779),(1229,129207314784410),(1230,1089973376687440038),(1231,1058466322915647686),(1232,118211594494102),(1233,6715263390866586460175),(1234,7600878243190485016591),(1235,4538290900382188257302),(1236,129207784661197),(1237,1288077324264357913),(1238,1094498968359362743),(1239,481935743771099215),(1240,127007620407462),(1241,8634067138824709456076),(1242,12282306713),(1243,986391685037965471),(1244,8929070911221921120426),(1245,96768768655505),(1246,47834125090838),(1247,32039412254177977467813898),(1248,1044962120431952041),(1249,43432789884945),(1250,68916704768358342830153928),(1251,1040449725517127830),(1252,1058449279075868826),(1253,193528677974096),(1254,1094503917571219669),(1255,134706416484531),(1256,391857152744218649),(1257,129207784562893),(1258,936862535235395729),(1259,43985767317574),(1260,716156463458951310),(1261,4501528034770401607762),(1262,986402131606118542),(1263,1099011914909311159),(1264,127008023134358),(1265,102815746965565),(1266,3468379737511575150618),(1267,196819494387782),(1268,133605831123154),(1269,549490833666293782),(1270,193520355369033),(1271,8707921672962785788108),(1272,2941275),(1273,423388396711567382),(1274,23018995743),(1275,32039412254177977467813903),(1276,990912328102273183),(1277,109413152407694),(1278,127005875363990),(1279,936862535235526815),(1280,1040456873416532166),(1281,262473514573395310948597170186),(1282,3652689537967054798858),(1283,120410079993883),(1284,4501428924789052227610),(1285,14497276114),(1286,113813011087441),(1287,113813010128967),(1288,13960339658),(1289,486445939662864454),(1290,121508585685146),(1291,202317387915312),(1292,1499314),(1293,1067482319605629128),(1294,24763940944),(1295,8412557569709665771688),(1296,94905178255162380384550943),(1297,986391685037899935),(1298,1508732266602610702),(1299,423388948346847254),(1300,133606435258599),(1301,15571149026),(1302,127558852821199),(1303,14430126223),(1304,16308986039),(1305,127008761307311),(1306,67074571862064),(1307,67076518281295),(1308,932332544577454225),(1309,235303206633563),(1310,8929206035155875692742),(1311,1094498968963571890),(1312,1044962122311327951),(1313,1094504467595583690),(1314,28790472784),(1315,8188051535),(1316,133605831139541),(1317,133605830877365),(1318,8670987648019868508330),(1319,8670987648019868377263),(1320,1058466323519676623),(1321,8296332500252484433236495423520786),(1322,3813882065134531191873953630735951853125124130),(1323,130307833053387),(1324,6899893027719043416128),(1325,14564376781),(1326,6775141880085588885621298107613254),(1327,62871706699349633019265160),(1328,127008023134391),(1329,127008090284182),(1330,118761685434439),(1331,133605361385687),(1332,127008761258150),(1333,8929215044004330725581),(1334,1860104300492668993),(1335,12282282143),(1336,15503646879),(1337,995415378108162204),(1338,8670996651920655474888),(1339,98967590600768),(1340,23623073871),(1341,932341891634348177),(1342,118760611717268),(1343,1040428282691272873),(1344,1288079523287638030),(1345,8412701696994047139994),(1346,846849518089057877544720253000),(1347,1062970472500002995),(1348,15089887047994768236578),(1349,8523422699330979070151),(1350,1288077325875011598),(1351,129207314809039),(1352,114363101986891),(1353,113810125045910),(1354,846837429605624984548132773910),(1355,103916332564659),(1356,134706416238771),(1357,113812742193227),(1358,12212194965348715659298),(1359,2028404386888390116774549011972106),(1360,127006881923177),(1361,100615985512590),(1362,113808983597127),(1363,127008761307319),(1364,127558852665527),(1365,100617260679321),(1366,133055538471123),(1367,118209245339802),(1368,8523328098446211137672),(1369,114363102445713),(1370,1094503917571063974),(1371,118761685827751),(1372,1035945567341568064),(1373,1094503917638443174),(1374,8929287102147990094004),(1375,10671562897),(1376,1860043827621675046),(1377,8929066404873380405418),(1378,837765749569536142),(1379,129207784399021),(1380,129207784300717),(1381,100617059385486),(1382,56524034363536096271450254),(1383,986406528444915871),(1384,118209782366383),(1385,968376735967207581),(1386,8188035151),(1387,7600878270131204579382),(1388,8486321992267675230262),(1389,102816485359786),(1390,1058470170803527855),(1391,15504023778),(1392,127005405601934),(1393,127008761053359),(1394,96768768680081),(1395,96218677321873),(1396,202317388111920),(1397,1657384043412987951),(1398,1089990967195295774),(1399,999516),(1400,227056869531742),(1401,856691383371008017142481805338),(1402,990912328639144093),(1403,13355929156955920621615),(1404,1094503917571219657),(1405,6752219982737719935000),(1406,128104850071694),(1407,43435675926545),(1408,10738720922),(1409,28723593247),(1410,3948026605876904591389),(1411,130307833036971),(1412,120406858768467),(1413,102815075917981),(1414,13208386729564038815782),(1415,119860794867915),(1416,100617126535310),(1417,127008760987814),(1418,12282355871),(1419,114363102257303),(1420,133056342933609),(1421,128658296356969),(1422,109412288162616967747461162),(1423,129205167063215),(1424,1103500670391722134),(1425,118209782366361),(1426,111830139842387969061904471),(1427,124806650757288),(1428,8412557571359201657000),(1429,1099011914909573335),(1430,15089733908563597959195),(1431,990912328102273181),(1432,8929246549407895470222),(1433,96218677297297),(1434,129758144053323),(1435,1026923531660001448),(1436,13356163238),(1437,1026923531660001447),(1438,2028448957264014187378789700739106),(1439,127558852731046),(1440,1499279),(1441,100617059385513),(1442,120410617364555),(1443,127005875388591),(1444,8523422685585472848022),(1445,14429905062),(1446,7600770183740147687454),(1447,69823878815973622475513942),(1448,102816485359770),(1449,810742502202212376),(1450,1053941280395296874),(1451,8486430115490425069607),(1452,981870484633411611),(1453,86446239585475346231975950),(1454,2883676),(1455,8929151935873978343439),(1456,128655343706227),(1457,38219077798237607465094493431413473327),(1458,8633913996085943459883),(1459,711654509138894875),(1460,7896044219949998620695),(1461,133605025603670),(1462,411077715929231053555777641852316439298066),(1463,12282282137),(1464,175926223011887),(1465,1026923531660001430),(1466,62870562861605474578579596),(1467,100949106390486919353589774),(1468,6936696433977169379421),(1469,96768768680078),(1470,13577767467951028092975),(1471,7895918079570966880271),(1472,1026923531660001433),(1473,584378731273494043669994610774),(1474,581900735574738957519140626518),(1475,747805852612901954708832616486),(1476,15503646873),(1477,127005875372207),(1478,747804643539490373091471999016),(1479,963872581483151425),(1480,117660294463574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ae2f585350a89 0x17ac2578179094d 0x22f413982750f66 0x21c4163839316d6) (w 0x29b42f4866d0d12 0x11cc39587ab0f1a 0x2e3c01b84c90f5e 0x7fc5a7874094db)) (q (w 0x11cc3d68b8f14da 0xb1a264c4c90f5e 0x2c4a122c1ff048a 0x15f2536c4a715fa) (w 0x12b25a7c26f04ce 0x13243be4b8f9672 0x2e4e21787a88993 0xe2c50eca1d0a15))) (q (q (w 0x15443d4833b0f36 0x139c27281ab0ed6 0x2e5601b84b109da 0x56413080b10db9) (w 0x19b43f8849d04ee 0x12c42648b950a0e 0x220c3d780370cca 0x151c5c8876a972b)) (q (w 0x19945ca87b10a9e 0x1df444187af006e 0x2e0c36e4665917a 0x12643d74b8384ee) (w 0xe2c3ee8b8f0a16 0xcec0ed879b02b2 0x139c27281950646 0x231a5c8c8d91026)))) (q (q (q (w 0x1ebc1168b8f02de 0x13dc2aa8b7d0a5a 0x1ea43d98b9109da 0x26b25cac5510a96) (w 0x1ecc41fc9df107e 0x1dac5c887a90a92 0x189a5c8c741172a 0x5643d481df008a)) (q (w 0x1ecc5c7879b0a92 0x277c3d783810716 0x13b42aa8b7d0a12 0x240c5ca876b1722) (w 0x204c3a082c70bda 0x1994411877d117a 0x46c3884555806e 0x98436e809b015a))) (q (q (w 0xa0c0ed815904ee 0x204c3f98037050a 0x9dc5c086dc96fb 0x2df43b58b8309ee) (w 0x155445e87410f5a 0xdc332877d1046 0x1ea421d86708aab 0x91419d8b7d8bfe)) (q (w 0x1eac3c6876b1282 0x1b745c287410e56 0xe4c1c582770f36 0xdc3d688710722) (w 0x1df42aa88bd0bd2 0x24622aac7b10cca 0x76c08d81590136 0x143c06981950e22))))) (q (q (q (q (w 0xedc2ac82a1053e 0x1ea44ef89ad0462 0x151c2a6876b0f66 0x204c3f980370a9e) (w 0x15cc2d88b8c8a1f 0x1d0428788228dbb 0x155433288bd006e 0x2e341e5881e8a1f)) (q (w 0x15cc45c85b1104e 0x91415685fb0bfe 0x9cc163819d0a9e 0xc8c5c9424584ea) (w 0x135c21c839f0816 0x198433c88270a36 0x159c351854309fa 0x2dac3d985470bd6))) (q (q (w 0x1eac3c682450ed6 0xb1c01b84c90e56 0xe4c1c8827504e6 0x19b42f4803710e2) (w 0x1554287826d0d12 0x102e3be86650e82 0xe041c5899f0f35 0x146e03086268a1f)) (q (w 0xe2c1ca879b0d7a 0x2e2449d45558702 0x143c50e46658902 0xb9401b85510f52) (w 0x143c25e876a8a1f 0x12c44f3849d02b2 0x1324332847d0f5e 0xdc41187b10fe2)))) (q (q (q (w 0x143e205877d117a 0x120c2a78a310ed5 0xdc411840b098a 0xdc238450f8a1e) (w 0x143e28788bc88e3 0x1e6c0ba80611245 0x208e1ca86bd0716 0x209a49dc0451521)) (q (w 0x150c2fe89db078e 0xab413a85eb0292 0xb1c1c883930482 0x1eac3c6854b10e2) (w 0x19b42f484c90e56 0xab442a45eb8d12 0xe441398275058e 0x1ebc258850b0a0e))) (q (q (w 0x1eac2f587b308fa 0x17a4205877d0e56 0x1ec401b850f0cda 0x2dac33288bc8bd7) (w 0x102c3be85eb0ed6 0x91441187408bd7 0x9b41c88393117a 0x1eac3c6876b10e2)) (q (w 0x143c34485e90e56 0x17ac20584c508fe 0x120c5b580370efa 0x91620585eb098a) (w 0x102e25881610939 0xba40ac8a7b0f35 0x12c426489e7093a 0x143e1a8885285d3)))))) (q (q (q (q (q (w 0x12742f5c1591375 0x7cc26485670cae 0x7fc3a0820b0d7a 0x1996258877d048a) (w 0x16c42058a450cb1 0x7fc10282730ae6 0x2e2c45e48238412 0x9140ff874103e6)) (q (w 0xe2c17748538efa 0xe4c2aa8b7c935b 0x9cc4118a890722 0x1e3442987af04da) (w 0x1ec4264872b0f56 0x9140ff8741006e 0x2c7c3b545558efa 0x7fc3a081f30aaa))) (q (q (w 0x15563d8877d048a 0x16d430289ad1051 0x195c4f382e90816 0x13242a780370ace) (w 0x82c35e820903e6 0x220c3d7824f0aaa 0x1df412281ff0e82 0x102e01b866485d3)) (q (w 0x1ecc3298ae5118d 0x25f40d2840b0a8e 0x220c3d782e90ed6 0x1af40ff874103e6) (w 0x15543be82450416 0x102e21f868c85d3 0x26ea174c2e91179 0xba423f84c982ee)))) (q (q (q (w 0x1af40ff874103e6 0x13143be82450416 0x198426c42458aaa 0x1556033892285d3) (w 0x2c42302c0671621 0x38c2b446659682 0x190632085fa8e57 0x13a23a0c33709d1)) (q (w 0x82c24f47af8672 0x14c435383bc893f 0x1fcc31d8a78877b 0x1cae06f872a8d4f) (w 0x1a8a411c3911679 0xdc2fd4853806e 0x22f601b82908bf7 0xd6e3f2835b06f5))) (q (q (w 0x102a4d6c54b0f65 0x28c2b4440b8aa2 0x228e0ce88a29377 0x52423b85370a39) (w 0x13c2bb4a458c9e 0x2a46369871094f7 0x13a2588c5c103b9 0x148259ec1c1039a)) (q (w 0x9d442a4b6b88ea 0x292e23e8a4a96fb 0x13721bcc32306f1 0x2e0e23a86a30cbe) (w 0x136a0faca7b03e9 0x9b4377493b9276 0x8a634c8228970b 0x170608f85c103c1))))) (q (q (q (q (w 0xb4234cc06703dd 0x1140ac81d703de 0x23c1144b8d83e6 0x19c5704229828a) (w 0x16a62d482b495c3 0x2cca5c7c40d134d 0x19c0f84b338356 0xe541c586ba9723)) (q (w 0x2e5610681ec9727 0x26943834b97834a 0x2e6613688b2934b 0x2e6e13682710dad) (w 0xf8c36980a10d99 0x2e76029811e8d9b 0x2e7e107816703dd 0x1d023fcc1ff0ff1))) (q (q (w 0x15343e7474189ea 0x29d42724ba18a92 0x2e8e27a84e894eb 0x26fa50dca1b14e9) (w 0x57c45b49bf868e 0x152421f8826916f 0x2b06560863a94eb 0x9d413982b30291)) (q (w 0x15f25d2c1ff058e 0x103c1f34ba78566 0x15e441389eb0c52 0x2eae47c87c89753) (w 0x2eb63d285470f4d 0x1e925d7c1af053d 0x1aca5d8c79d0a9a 0x138452b4bb384da)))) (q (q (q (w 0x285e0ff8a1694af 0x2ed63bd804d0d6d 0x23425dbc5470f89 0x19cc53c4bb983fe) (w 0x15a43314bbb8716 0x6dc0c085a88cc7 0x11042ff4bbd8482 0x28945bb4bbf8886)) (q (w 0x37437b4a2582be 0x5bc4ce4bc18f3a 0x12342448544933b 0x77c0ac82609787) (w 0x2f1e1368706978b 0x2f263d480a70eb1 0x2a525c7c415171d 0x191431d8845115e))) (q (q (w 0x2a545c7846c952b 0x237c1a2842288db 0x2a5621e86a30d1a 0x2e843dd85470f79) (w 0x1740bc8ab0971f 0x442558c01d0162 0x39c3a74ba18076 0x2e861608ba09797)) (q (w 0x782054c5970151 0x16c40b245978b8e 0x174c12a45b18b12 0x174e10f82908b8f) (w 0xdb25e6c5470e39 0x22bc52a4bcf89aa 0xb42bb4a5591b2 0x2f4e136875497a3))))))) (q (q (q (q (q (q (w 0x257a5eac26d0a71 0x20c25ebc2c1057e 0x20c63da872d0f1e 0x28825ecc8870de5) (w 0x10fc3794a21833a 0x394196842497b7 0x152c3b24bdd8a9a 0x2f860e0815697bf)) (q (w 0x2d525f1c15f1619 0x1f3a5f2c95f0a9e 0x2f9e5b087770a9e 0x1ec63d985470f61) (w 0x2fa63b4854f0f49 0x2fae21f88911501 0x2fb638d854f0e11 0x22e446c8bcf03b9))) (q (q (w 0x1d825e7c6450c76 0x1c225f7c74f0a9e 0x174a5f8c76900a6 0x152c38e45d38a96) (w 0x654276882c97e7 0x15242a88776905b 0x1db42a587bc97eb 0x15243744bf597ea)) (q (w 0x15443a74bf78dbe 0x11b45d44bf98eb2 0x2f3438d446d813e 0x2bce2a68af29753) (w 0x55a5e6c7b702ad 0x12c43c246c38d86 0x1e7402686be97f7 0x1ff41e5840497fb)))) (q (q (q (w 0x12c44198393069a 0x209e41488271132 0x267a5ffc00d1231 0x153c3e54c018702) (w 0x25fc1304c038ee6 0x280650083f892ff 0x1782602c2dd080d 0x23dc5004c0780a6)) (q (w 0x251c1be48f785fe 0x30260098b129403 0x267247bc49711ed 0xbfc1fc499d829a) (w 0x1da42a8879c9817 0x22c45908540981b 0x2c860fb81489163 0x1a0a49ec4b11279))) (q (q (w 0x26b43b54c0f8402 0x5bc0c784a68ed7 0x21f643e81dc894f 0x1b224d6c0b70d3d) (w 0x7543eb4b5f96be 0x90e0a082429823 0x2f5a366c24f0d99 0x11945bb4bd7857a)) (q (w 0x118e2318bdc96ef 0x228a22dc45b13d9 0x122c28748a38a9e 0x119e23389e48a1f) (w 0x15824f2c54d1441 0x11a42ec445d88ba 0x158622b8bea88d3 0x2952202cbc30809))))) (q (q (q (q (w 0x115c53a446588ca 0x176623e852a88af 0x2e0a230c46115e5 0xe341b649ed8a8e) (w 0xf3c16e83429443 0x245a1a1c90d077e 0x6ba48bca2f0022 0x2d3438c4a558382)) (q (w 0x2bce172893694eb 0x2d3636485490d7d 0x2e0e364854b0d69 0x1ba45eec54b0da9) (w 0x1b9c2a786d497d7 0x1ad42a886be9827 0x305e30b8b76982b 0x3022001c0030449))) (q (q (w 0x29040d888f70316 0x16942d981648317 0x122c57b41b1828a 0x8f40bf81b1090e) (w 0x279414981e10376 0x197c44e819d10de 0x39c2cd859f112a 0x1dcc2a887b882ff)) (q (w 0x6ee5f987088363 0x8964af854b1271 0x1f3411ec54b0ee5 0x76c5dc81e091ef) (w 0x1f9e3f887e692bf 0x29061538b5114b1 0x158a52cc54d0efd 0xaa44904bb989da)))) (q (q (q (w 0xbcc44d82e29243 0x654154883c97e7 0x306615382a11813 0x1e7260dc2ed13ad) (w 0x1f2260ec7a70a92 0x10e45134bb7976e 0x289e21b8435073e 0x2bea60fc33b1281)) (q (w 0x1e2257dc09b13d6 0x1dfa610c7870a8e 0x1da2611c7650aa2 0x2f6c3bf4c258a96) (w 0x309e227843297b7 0x30a64ab8b3d042d 0x522615c08b0ad1 0x9d40da811d17a2))) (q (q (w 0x253432085a104e6 0x15f2320c2af0af2 0x51c2904bd1855a 0xea45b54c2d828a) (w 0x1d944f9870a96d7 0x30c6022807e985f 0x1dea506c3231419 0x151c3744ab99572)) (q (w 0x151c3e546e78dce 0x24944cf4c338f9a 0xf2417149258676 0x25041818480986b) (w 0x155261bc33b126e 0x3cc43a455582e6 0x30ee05e885e9873 0x52c12f8b49046d)))))) (q (q (q (q (q (w 0x2d2624884c3029a 0x30f639c83c11329 0x30fe16e8357102d 0x2c02366c6cd1521) (w 0x1cfc3e84a9181e6 0x1ad424f87688e7f 0x123c24984e4893f 0x310e5cd87509883)) (q (w 0x21d4404c0111011 0x311e04585cc988b 0x4ba624c39f135d 0x57c2cb48099012) (w 0x22443504597806e 0x2022350c037071a 0x202605d8c45020a 0x1b6a448c38b0f39))) (q (q (w 0x31363bd8c4b84ee 0x3112627c2fb0fd1 0x123c56f4c4581f2 0x314e21c8aee98a3) (w 0x315e13d8c558b0e 0xa4262cc88b16b9 0xabc32089eb0116 0x156c1944291806e)) (q (w 0x2f043a48c4c8c83 0x2bea3a4c0370aa2 0x30bc4f98bc704ee 0x10841cf83f70136) (w 0x9ec1f186a311be 0x108601b8b670aa2 0x11f41af8a4908a9 0x29e43a44afb8652)))) (q (q (q (w 0x1a8c2bc88df1116 0x1a8e01b85510872 0x1d623a4c2d714e5 0x1a8c3bf8a7384da) (w 0xd82351c27b188a 0x21145ad8045003a 0x12c45dd864503e6 0xa4460a86df14f2)) (q (w 0x1c4c5ac86a104ee 0x1e743bf86fb0f72 0x10843c787b50e5a 0x282c1e784550d46) (w 0x315c13d843915f6 0xe2c3bd4291806e 0x10861368bf886c3 0x9ec4048c531846))) (q (q (w 0xdc33846a38522 0x20261c5870e8ce3 0x1cac5acc2730ae5 0xb941fc809b08ba) (w 0x13b44f7847313ce 0x240c10482050a0a 0x18ec31f8bbb0fe2 0x1c4c1c58a790962)) (q (w 0x1cb43ce877f0f72 0x10e4338878f0f6a 0xa44351864108a6 0x2f4310429198ae) (w 0x19060ac80188c43 0x11f417c8ab714d1 0x27be4f387188d47 0x1e8447c8c490f89))))) (q (q (q (q (w 0x2d6e2a88c5291f3 0x9b43ac80b510bd 0x1bec41281ff05a2 0x1d242038b5b0efe) (w 0xdc14883d50872 0x204413b86de8df7 0x114c5ad87b70efe 0x1d42148c2910df6)) (q (w 0x1bee46887850b2e 0xa8c150822f143d 0xee01d81ae8e93 0x20960bc80bd1231) (w 0x12b250fc30510e5 0x2eea5adc30502ee 0x11cc4a04b6783fe 0xd7c1aa88d29783))) (q (q (w 0xf3c1ea8a0a978f 0x30be136876487ab 0x31261488c458e9e 0x1eda351caf90d45) (w 0x2ec457748f991f2 0x1e1c2a68ad49763 0x2ec421c826d0efe 0x153451b4ad58872)) (q (w 0x28de3ac87550ec2 0x2b5601b843915aa 0x30441c7804d0b95 0x2bc4ec4c4d8d6e) (w 0x1d7c2588b6693b3 0x10e45b3cbd304da 0xf5422a8bc705a2 0xdc6248ad515f6)))) (q (q (q (w 0x12742c1865898af 0x1d440af84b10716 0x11cc62b877b0f0a 0xd545e384e505a2) (w 0x10e42ad83d508aa 0xdc56a8afb1892 0xca41368a3687ab 0xca601b855b0872)) (q (w 0x11442c1cc4f1735 0x10e41ea845311f2 0x1d644d787608cb3 0x14ac1cf8bb10cb2) (w 0xca42ab843908fe 0x234c5b382d08cb3 0x10e41948659067a 0x156c1ea8c4908a6))) (q (q (w 0x1e0c2c14329806e 0x19662398ac08b07 0x11443a884530b05 0xca61ea83290f06) (w 0x13921eac7470eb1 0x292422a835506be 0x277c412847e86bf 0x11561948c550aae)) (q (w 0x127424f85eb05a1 0x1fc448181f303fe 0x12c431d863f1776 0x2bec239877314f2) (w 0x1da422a843906be 0xd7e01b82910eca 0x313c22ac2770da9 0x1dc41af845308a2)))))))) (q (q (q (q (q (q (q (w 0x2dc2148c2910eca 0x28c4148435f8fea 0xdc08d42918652 0x47e01b811e8237) (w 0x472194c03707c9 0xdc090411d806e 0xf9601b886c8243 0x107a211c0370845)) (q (w 0xdc20e441f806e 0x114e01b846e883b 0xfaa1f4c03707d1 0xdc1f343eb806e) (w 0x109601b842487cf 0xdb2237c03710e1 0xdc1b7436d806e 0xdc601b837086df))) (q (q (w 0x240224fc0371109 0xdc47d4583806e 0x1d1e01b88cc8bd7 0x15e2412c0371131) (w 0xdc2b34579806e 0x21b601b8a5c8acf 0x2822438c03714a5 0xdc4f54885806e)) (q (w 0x233601b8a3a9133 0xb42215c0370855 0xdc32442d1806e 0x23e601b8a848c93) (w 0x20d2414c0371051 0xdc4ed4835806e 0x1a2e01b868a91f7 0x2c12480c03715e1)))) (q (q (q (w 0xdc34649af806e 0x20ce01b88328d1b 0x2d8a447c037111d 0xdc34149db806e) (w 0x228e01b88a28d07 0x27b2205c0370815 0xdc4b049eb806e 0x22de01b88b692c3)) (q (w 0x2e324f6c0371449 0xdc54a4a09806e 0x253601b894c944b 0x1fe2236c03708d9) (w 0xdc2e947f9806e 0x28de01b8bce8ba7 0x21f2413c037104d 0xdc607487d806e))) (q (q (w 0x170601b85c09477 0x2872510c0371441 0xdc5234a1d806e 0x213601b884c948f) (w 0x27ca456c0371159 0xdc5ce49f3806e 0xde01b8a2694a7 0x95e12b800d03e1)) (q (w 0xb42513c00d1595 0x18a41f44a5d83da 0x1b4c3668706950b 0x1b4e4ed874e8d9b) (w 0x171a4edc0171671 0x22ac1f545c782be 0x2a565bf86bc9157 0x245a560c04b023d))))) (q (q (q (q (w 0xb941b74917801a 0x223644684709597 0x2dc40f98b8b05a1 0x1fd408e4ad5858e) (w 0x114c1a885088feb 0x2bc61c8863b0cda 0xdba3a2c0bd0e89 0x10e42b14afb80a6)) (q (w 0x2ce606c811c960b 0x47a5b1c88b08e1 0xacc36e4b119622 0x2dfe3f9846e96cf) (w 0x2e365298b8b8716 0x17d61e380910be9 0x2a7a5cec18103b5 0x77404480310302))) (q (q (w 0x22e408f811d03be 0x15ea54fc241108a 0x4740ee80890062 0x14c3f9881314a6) (w 0x2f3e46d84529763 0x1b72607c19d0fa5 0x2a7c1634b9d973a 0x22e45e24a9f8be2)) (q (w 0x31263228470978b 0x17ea62ac0e50451 0x316e0908c57908a 0x26c4d583fb0f65) (w 0x168c0bb87cc98bb 0x204400e87b30032 0x211446c8c5d0dd2 0x191431d809b05ca)))) (q (q (q (w 0xb4423886a913ae 0x1784603838b008a 0xcec3d386ab0d92 0x34c0778be70e3a) (w 0x253c6138af50646 0xf3416e82d90f92 0x26c5b987628b47 0x31763e4811b0c72)) (q (w 0x1e9c20289511631 0xe041c583930722 0x18ec1f284710d92 0x1e642ce87f30ffa) (w 0xc1458c856498bf 0x1ecc4b783fb0f4e 0x46c022809b18ba 0x1f240698c5f023a))) (q (q (w 0x14c04d806e98c3 0x100c3d3838b171a 0x138409c874d06f6 0x10403b80730356) (w 0x3184089810f0546 0x13b41ec83c505ba 0xaf45c7856309ee 0xf341eb85a317ea)) (q (w 0x318609a804080ef 0x1c740768b0b0226 0xaf42b184f700ee 0xf5c2d18bf5171e) (w 0x192203bc2dd07b2 0x273c2b143d789da 0x1d340fe83d70b47 0xa8c09a81ab0d92)))))) (q (q (q (q (q (w 0x1e240768b0b0542 0x2b3c1df43d7857a 0x2e3c6138971035e 0xf5e076807707ae) (w 0xa8415181c70b45 0x1dc07683d70572 0x54427b8abc8573 0x4c405586e887af)) (q (w 0x17843c4804504ee 0x44c630810e939f 0x273e19189ce98c3 0x1ba2631c38b1119) (w 0x1f244088c6584ee 0xcec4e787a698cf 0x2fd45f385c301de 0x1a9432e42b98572))) (q (q (w 0x22bc3e688e50ec6 0x191431d82ed108a 0xe2c168847113ae 0xb8c189831b180e) (w 0x2f9c19d83390f4e 0x1a9619187c917ea 0xa8415184e10b45 0xe8421d841e91cb)) (q (w 0x4742cd8c5f11be 0xdf402288e501a6 0xc8c3de8b8f067a 0x1c7435282bd0fc2) (w 0x1dc17183130572 0xefc57a43a18f92 0x107c52d83a0883f 0xae438e80770d4a)))) (q (q (q (w 0x211408f43a18f66 0xce4633459b8c56 0x1a9615e8bf517ce 0x1f861d08c670f11) (w 0x2c8c472c26d0ec5 0xb5c1ab84070b46 0x1dc3c486a50fc2 0x168c15043a18742)) (q (w 0x19dc50b46a589ea 0xddc3d38053153e 0x1f1c15085a309da 0xc4c18b87350f32) (w 0x1d343c481ff05c6 0x1f863e486a51392 0x17a40ef8bbd058d 0x21f42cf87f3113a))) (q (q (w 0x273e0ff8053023a 0xb4452788730901 0xc6c50887a7139e 0x1f2417183170626) (w 0x34c13d87350f8e 0x101a3f0cb8f0fc2 0x13942408a5b101e 0xf043f082d709ea)) (q (w 0xae438e82bd171e 0x1dc1d08b2f01f6 0xb041eb42b98f12 0x6b45d18c668fc3) (w 0x534261480f97ce 0x13d416b85630a82 0x64406388029647 0x424086893906c6))))) (q (q (q (q (w 0x12ac59182bf0206 0x13d44d4848102ee 0x1e243f0880f18ce 0x205c21a83ef07da) (w 0xae45fa8be7085e 0x221203bc0770742 0x2b434f42b9833a 0x9dc3b186e9026e)) (q (w 0x26a4171436384da 0x230421783b30743 0x273c38e43ed8f92 0x1cd43e380fb01da) (w 0x248234fc27b01a6 0xd242ff85631762 0x142c284830b09da 0xf441c58afb06da))) (q (q (w 0x2a7c33b861b078a 0x1e6439a81ff00a6 0x10d43de480f8f8e 0x65443e80d30836) (w 0xc8c26587cf09d2 0x198c3e9492189da 0xd40dc84cf0112 0x22742d081dd023a)) (q (w 0x248423485670af2 0x198e39a87990692 0x135420d828b0aa5 0x213c5d881dd023a) (w 0x19dc33688b9108a 0x1cd43cc86630a12 0x236c1b744d586da 0x2ee2331c38b08e2)))) (q (q (q (w 0x240c1638a170552 0x11c4322863f0be2 0x2cd246dc38b03fe 0x2e24374492189da) (w 0xc4c4cf4b2384ee 0x8043f74313862e 0x7740ff87888fdf 0xe6417b837d008a)) (q (w 0x191445c87ef0d92 0x2cd60ca81ab0e9a 0x1b221e4c0450791 0xe041ca837d00ba) (w 0x10e417b8b3508a6 0x2d0a59ac7c908a2 0x2ca456d4b438356 0x19d256dc7c91272))) (q (q (w 0x22ec1b84b6396c6 0x25264a4837e9177 0x11c25d1c8af07d1 0x2ee631d8bb18716) (w 0x212c1b64bbd915e 0x319e0ba84ac9097 0x224e2a483a91125 0x1292634c8ab0241)) (q (w 0x36c5ec4c6b8c52 0xea42124bd981ce 0x18be317842498db 0x4721aac3550679) (w 0x310a637c61b108a 0x31bc1b64c719732 0x254c19180d318df 0x18bc4104c73885e))))))) (q (q (q (q (q (q (w 0x12408e4c7581ce 0x31e633d882498ef 0x10e42294c7b8a3a 0x13c4dd811a98fb) (w 0x3206481856698ff 0x1dea641c2eb0935 0x82c2844c8597a6 0x2e560d38b94990f)) (q (w 0x1372644c62907d5 0x2152645c143028e 0x90415981810072 0xb1c0ef806d0a12) (w 0x17c445c85950cda 0x31a01cc61b11b2 0x28822cac0230162 0x340644a21864e))) (q (q (w 0x740438085020e 0xee01d82a2810f 0x41e0a681510421 0x2d8e1c58b630a11) (w 0x12aa646c6610acd 0x7c40c780451596 0xf92565c16b14fe 0xcd45454c8f9116)) (q (w 0x2a2e406837b06fa 0x234a648c39508a5 0x1092649c4f50672 0x5dc5c84c958a32) (w 0x32665998216992f 0x6264dc6190af1 0x2cb408e4c9d803a 0xea41938424993f)))) (q (q (q (w 0x1d8c3ac87550ec2 0xd161a2832e9943 0x1dfa651c9e70f09 0x246a652c7890a92) (w 0x474149802d0336 0x214c44a85790b42 0xe241c285fe8337 0x11c446183248527)) (q (w 0xe265428578870b 0xe9443688710c21 0x22bc232832905a6 0x18ec2a8854f11b2) (w 0xe9617684711052 0xb1c101820716b1 0x11c42c8863e8407 0x1a74194420780da))) (q (q (w 0x164623a88fa88cb 0x1372436c8a511cd 0x2f2438944dd991a 0x1d4248dc4a507d2) (w 0x9b43c44a85814e 0x87c4424b598ec6 0x32360ff81da9793 0x2762653c3170739)) (q (w 0xce454149d980be 0x2f9c0ce89609953 0x522655c7770f9e 0xa1441e4cad8556) (w 0x1fd41634caf90fa 0x14c65782830516 0xa0c1af47f583fe 0x32be0ff8caf023a))))) (q (q (q (q (w 0x1422658c09b0235 0xd4c52f484b9096 0x266c20f8be694bf 0x32ce3e4844905c6) (w 0x32d61f388c308e1 0x1f321ddccb30775 0xb941768045124e 0x1d341b585e1124f)) (q (w 0xe2c3c4880f1967 0xc8c1cf833b0f4e 0x158c5838970996f 0x2a0c65b8be7057a) (w 0x1f2422883d105ba 0x32de3d983bb0786 0x254632cc650f11 0x11b437443e187c2))) (q (q (w 0x3184020871d0272 0x43c08982a30352 0xb741f083df057a 0xf8435282e287c3) (w 0x1ef45fa8b8f057a 0x1f2422880770866 0x158c0e38c6087c3 0x3182352c2bd12e2)) (q (w 0x1d3265cc56309ee 0x236c6594927924e 0xcec3d3838b0f12 0xf4c1cf86a517ce) (w 0x1c742e1832305ba 0xeec1e883c3196e 0x1f2422887b307c2 0xf0e2278b2e8777)))) (q (q (q (w 0x1ecc130809b134d 0x269a1f0c68102f2 0x1d8c228c7b3014e 0x2fd4227807707c2) (w 0x26c42f43e181a6 0x250422889a70ec6 0x2f9c3d983e10902 0x10d406985c30e3a)) (q (w 0x2fd4227842f073e 0x18846278c7087c3 0x26a41f687c908a3 0x113c1f080770902) (w 0x31c21f6cbe717ea 0x298c34086218166 0x113c03b83e107da 0x10b450543e197ea))) (q (q (w 0x31c21f6c44f00ee 0x11444e246a58fd2 0x1dc3e483ed184e 0xf8419d8339089e) (w 0xefa1f6cbf517ce 0x309c1f683bb05b2 0x249c4eb43bb97ea 0xe2c3c48c6f0fea)) (q (w 0xcec3d383230eee 0x1c743d98bf517ce 0xfb41dd80d301de 0x1f21ddcbf507c2) (w 0x9dc5f5407d841e 0xfb64e782d087c3 0x142433a888b1031 0x113c42187690716)))))) (q (q (q (q (q (w 0x2f9c27681f317ea 0x4e400e80c888a3 0x269c5c1809b16d2 0xecc1e9876b0c92) (w 0x6ec228839f079a 0x7cc5fa80d301de 0x1d4020445189da 0x309c1e98113021e)) (q (w 0x113c5f384f708a2 0xb741dd854b17ea 0xb94439877280eb 0x275c25784b105a2) (w 0x6ec3458c0708a3 0x1da407783230716 0xf441ed8433129e 0x2f9c03a85630a66))) (q (q (w 0x152c3b88bf5089e 0x130c50f40758776 0x6b44d4814d0902 0x158c40b84e90a82) (w 0x1f8417184f50672 0x114233ac771089e 0xe2c0dd868b139e 0x1da406980ef0646)) (q (w 0xf6c3b28433129e 0x3ec2b1853307a2 0x1dc45fa844f17ce 0xb42228c7230ede) (w 0x270c5c181e9180e 0x3bc19184e10376 0x253c3b4822501a6 0xf441ed853f0866)))) (q (q (q (w 0x13dc3b88bf5089e 0x25f41f641e997ce 0x1dbc19d84e10ed2 0x25021edc0d30e46) (w 0x9840b981790902 0x269c04d80a70e9e 0x10bc1cf83b30ed6 0x34c07781bb07b6)) (q (w 0xfb65fa8be701f6 0x1cc0dd8c0714b9 0x43c65c87690082 0xc8c19d84e10226) (w 0xfb4613843507a6 0x114427b81e90eca 0x2f9c33a82dd00ea 0xeec2a58bf5089e))) (q (q (w 0x26c01180c880e7 0x1dac2cc89a717d6 0x2fd41cf83cd0766 0xe6c61885e08047) (w 0xb744e18b83003e 0x2f9c5fa88430ed2 0x2fd43b8894f0646 0x40c08681bb0046)) (q (w 0x2f5c06980ef0212 0x1d3a011cbf5089e 0xbb43b9883b04da 0x8dc3b4838b06d6) (w 0xecc191833b0ed6 0x8c6138435073e 0xafc5fa844f17ce 0x152c0398bd7110e))))) (q (q (q (q (w 0x2cc06340238776 0xc142558beb0322 0x26a43a7848104d6 0x8dc0d68ad102d2) (w 0x424081881709d2 0xb8c27a899b0672 0xb044438bd70046 0x113c5f38073057e)) (q (w 0xeec2a5877117ea 0x6b421684e88047 0x1d3c05e8ad107f6 0x313c17d8beb04d6) (w 0xb5c3b88be717ea 0x2e0c022807c80e7 0x273c35585e105a2 0xcec3b487230ede))) (q (q (w 0x2fd403988170646 0x9c06982d917ce 0x40c08682370376 0xb643f080fb01de) (w 0x2fd42278be70046 0x152c5eb8887057e 0x313c1df40278776 0x1ce16c82d70ee2)) (q (w 0x9c613807587c2 0xeec2a58bf5110e 0x3bc63040278046 0x10409c83e080fb) (w 0x1aa2020c113021e 0xf8409c80c70136 0xe2c3558b830042 0x210c21787690646)))) (q (q (q (w 0x6ec02080d300ea 0x1d942a0824d00fa 0xeec2a580270ac6 0x8c16c87e105ae) (w 0x9e5fa844f17ce 0x309a020c33b0fc9 0x7cc5b1407580e6 0x205c42183db0ed2)) (q (w 0x1d9403a8c4f077e 0xb6416b877101f6 0x13b45fa844f0046 0xeec2a58be7004e) (w 0x1d61f08764804f 0x9e1dd854b004e 0x309c011807300e9 0x2fd401381bb01de))) (q (q (w 0x2d32011c3bb0a96 0x114026812d026a 0x285c33b88b903ba 0x138416885c303fe) (w 0xaf415181951392 0xf0a013c4ed01da 0x1ce6108ca509c2 0x295c2e18027171d)) (q (w 0xaf4151807306ca 0x1afa013c02301da 0x27243eb84ed0c92 0x1ce07682bd171e) (w 0x1cc2a486490d91 0x272460e8a390fae 0x3b415e84ed171e 0x1a4a013c0270046))))))))) (q (q (q (q (q (q (q (q (w 0x2c04630813307a6 0x113c5978af506ae 0xa8415181c7004e 0x9e01182bd01da) (w 0x2bd42d183d10ac5 0x3182039c2bd089e 0x168c2b182dd07be 0x2f143228b5c80eb)) (q (w 0x2e6405b8131008a 0x4d40998ca50fae 0xb4403a84391602 0x1cc5c789c90352) (w 0x3b415182a1004e 0x2f32013c023057a 0x223a039c9390a92 0xa8c20d8075832a))) (q (q (w 0xe2c029869f139e 0x11b43d98c3d183a 0x1cd415e827b01f6 0x26c2a481ff0f8e) (w 0x29e454f864480fb 0x1faa084c05303fe 0x211446c811d0836 0x14c53c86450c76)) (q (w 0x186c26a410d983a 0x1e6439a8053153e 0x62442b41138f8e 0x139a0f4c1ab03da) (w 0x2e3a126c4810aba 0x26e215fcbf5163e 0x158438082bd1686 0x24e410786c9072a)))) (q (q (q (w 0x2fd45c781ab0f7a 0xb74033833c8583 0xa7c24085a311ce 0x2b2456181cd167a) (w 0x6ac15f82c10576 0x239215fcbf5171e 0x534160c15115b6 0x2e3c0d582bf0777)) (q (w 0x7a416042bf97ea 0x2e3c15f80450356 0x2cc456143d197ea 0x7a41e881571592) (w 0x6ac3e482bf008a 0x239a15fcbf5171e 0x2b24561848100c6 0x18c0f443d18356))) (q (q (w 0x1ca1edcbf5171e 0xb045c78bf507a2 0x6ac15f871d07b6 0x2fd215fcb8f17ea) (w 0x24f45b342c18776 0x240c163826d04ea 0x3244322863f0be2 0x204c0138701087e)) (q (w 0x1cd4364839508de 0xd8c013c71d0f8e 0x1ef411c82c1032a 0x1c7415f82d103fe) (w 0xd8c13980268583 0xafc16881ff0f7a 0x2c62013c1950e3a 0x1b221ddc50b14e2))))) (q (q (q (q (w 0xeec1e8c39506c6 0x240c16382a91372 0x7fc322863f0be2 0x2fd438e82bf05a2) (w 0x1c72160c2c1004e 0x3b415143bb87a2 0xeec22943d1857a 0xf44380843f0582)) (q (w 0x1ef45fa871d004e 0xb062768508804f 0x178a1ddc43f0e8d 0x2fd407d83bb0552) (w 0xafc16881ff0f7a 0x33a1ddc027022e 0x1b24374800b0272 0x12404d807d06fa))) (q (q (w 0x211454f811b008a 0xa8c0698b5d0c8a 0x7fc3e387990e6a 0x1ef40868bf5057a) (w 0xb4403b83810e02 0xeec3808027057e 0x120459189b887a3 0xb042b184e70496)) (q (w 0xf44229863f1206 0xafc16881ff171e 0x2fd41dd8701057a 0x32404a83d68497) (w 0x1ecc00e813918ba 0x1f43648c3d0dd2 0x47408d80490136 0x1a7c2378c1d0fe6)))) (q (q (q (w 0x1ef45c780770546 0xaf401382bf05a2 0x1f65fa83bb0e02 0x46c052804f0ad1) (w 0x317c46487b3023a 0xe2c1c98c1d1016 0x10ec03e838100ee 0x1e6439a8415087a)) (q (w 0xafc16887bd0f8e 0x92c1dd8701004e 0x254441587cc80ef 0x138417285630a66) (w 0xaf41bd837d08f6 0x17f438080450c9e 0x105421d843f10fa 0x1ef43e38799098a))) (q (q (w 0x9c15f82d103fe 0x2e3c5fa8077032a 0x1b241c983910702 0x9e1c58c1d072a) (w 0x2d6413b89b50dd1 0x19140138b5c80fb 0x76c5948968804f 0x9c45c807d16b2)) (q (w 0xafc16881ff0f92 0x2fd403b81a9032a 0x2ca412d4027971e 0x5643e4807d16b2) (w 0x1f6237881303b6 0x65415f82d103fe 0x2e3c5fa80770352 0x3292013cca5004e)))))) (q (q (q (q (q (w 0x7cc58f82d103fe 0x4ea03bcb8f17ea 0x2dd4064c081003a 0x21f402286430086) (w 0x2bb459a870101b6 0xe2c3648c1d06c6 0x1dc3de8381072a 0x6540138b1f05a2)) (q (w 0x1f45c78bf50352 0x65458f82d100ee 0x1de5c78bf50352 0x329203ecb190a15) (w 0x2c8c5ac407780ee 0x9c2ad84e70902 0x1de6528077171e 0x234c2408c9706a9))) (q (q (w 0x1202125c1ab09ce 0x55a15fc4e71562 0x43415f81a9136a 0x41c109836315da) (w 0x1d8c374824b05a2 0x156c652826d04ee 0x1f245c78bf500ee 0x9e01384390f7a)) (q (w 0x2c7c56581e71931 0x234c27584f70902 0x11bc46c87eb0646 0x2fd45c781ab0716) (w 0x19c60e4077808a 0xaec039407780ee 0x217a039cbf5056e 0xa7c136875904ae)))) (q (q (q (w 0x6ac03b81e900e6 0x15245fa8b8f194a 0x7cc58f4077804e 0x32c18e8982820f) (w 0x2d0453940c7818e 0x32e65280270a92 0xa7c069819510f9 0xd7c08e410d9832)) (q (w 0x306408680d30552 0x9b4652410d83fe 0xdb449085088497 0x936432824c84af) (w 0x3074126838108e1 0x17bc445829b171e 0x2fd465282a9058e 0x95e12b8b8e849b))) (q (q (w 0x2364481824d0716 0xaa416385e90bda 0x9365fa8ca50536 0xafe58783730955) (w 0x297c17281230031 0x2ff419e87db003e 0xc8c15f8865183a 0x142c27684af09d2)) (q (w 0x236412680cb0a12 0xb1c2f689030bd2 0x2e3c03b82d103fe 0x5c414d8ca50552) (w 0x2fd4013854900e6 0x21941c58c1c803f 0x2e3a00fc01f0702 0x7c240855d09ce))))) (q (q (q (q (w 0x17ba00fcbf50536 0x4c2039c2c7191e 0x9ac3ac41238156 0x2fdc2a48131016e) (w 0x32c013801f0246 0x2f14624401f994a 0x9360fe804d071a 0x84c0ab84f703a5)) (q (w 0x30743a0803f136a 0x48c07687b7049a 0x1afc16880ab194a 0x1dc0658b8f157e) (w 0xa7c11580270a92 0x32945398bf5003e 0x1d6201fc0270a92 0xfc14e824b04ba))) (q (q (w 0x9c2a481230156 0x2cda01fcbf50196 0x1edc5fa8b8f0352 0x9620d4c0270a92) (w 0xa7409841d382da 0x32c05b81a903a6 0x52c5b941a997ea 0x9c2a480b70f6e)) (q (w 0x120427341d397ea 0x2f3427b8a6f02f2 0x6a414f822b03a6 0x2e3c00f80270a92) (w 0x9ac652401f97ea 0x7c3ac803f17ee 0x95a00fc0270a92 0xe2c54f861b0cee)))) (q (q (q (w 0x1cb43c787b500a6 0x1dc16880270a92 0xfe652801f15da 0x17aa0d4c05306e1) (w 0x92c3ac41d38092 0x3072125c0270a92 0x32c1c0838b06fa 0x95e33b850a849b)) (q (w 0x18ac348864d0651 0x16a407d80f684d7 0xaa40db82410546 0x17ac24f81950302) (w 0x1ee215fc27b1622 0x3074172826b1562 0xe2c12686bf17ee 0xafc40c83e5013e))) (q (q (w 0x1e3c3da8a9f0c8a 0x2fd41258aed0e5a 0x1dc1688ca503fe 0x9360138549003e) (w 0x12435f8ab10495 0x14c60e80270a92 0x7c576807705a2 0x12045638b7284d7)) (q (w 0x1edc5c78bf504d6 0x9ae01385490496 0x936126824b0162 0x3294126827717ed) (w 0xafe13b8ca4849b 0x13b421c82970ac5 0x307450b8109007e 0x8ac33b88b112de))))))) (q (q (q (q (q (q (w 0x2d4135810d153e 0x9343d482bf17ee 0x2bb4652824b03fe 0x1dc16880cb003e) (w 0x1edc3da878f0e5a 0x7e5fa80270a92 0x29e408e8323140d 0x186c32287f30fd6)) (q (w 0x14c1c58bc508de 0x6ac168402783fe 0x12542498562807f 0x29c4558a8c80ef) (w 0x92e4c288248197 0xf9a126c47518f5 0x20943128aef1612 0xa5e1ac804284d7))) (q (q (w 0xafe04081c5035d 0x142a160c1ff0e15 0x238c0d4431d9822 0x34c4f1435f94a6) (w 0xeee0d584e686c7 0x46a1e8cc571041 0x2841f443d7814a 0xf6e0328aa28143)) (q (w 0xdf21efc29d04c5 0x20921a9c37f06a6 0x1841be43e18c4a 0x11461cf832887db) (w 0x3c5ff44d585ca 0x152659385ae8a83 0x1df43c48b6b0efd 0x166600f87870f0a)))) (q (q (q (w 0x9322d1c32313d5 0x1e1c3c287891842 0x16be0a88ac2849b 0x13ea326c43916b9) (w 0x308233acb070b5e 0x34c22e469384da 0x2e3c1b2838b0686 0x30cc26889e688bb)) (q (w 0x6417282fd13ae 0x1ba40b98045004a 0x26c04f82d1023a 0xe2c22e810901a6) (w 0x1e6439a8bad0686 0x211421c8c210f8e 0x193431d87f10c8a 0x1f3c34987630f62))) (q (q (w 0xe0403e42fd971e 0x7bc1be84ad03e6 0xf5a03ec17300ce 0x2e9454f8a7b01aa) (w 0xbdc03e82d103fe 0x17c4422890305fa 0x193438086450c7e 0x1cd45c78483089e)) (q (w 0x30843d887c70f32 0x2baa03ec6930ec6 0x5e46468c33099a 0x227448187cf02b2) (w 0x9dc5b786e885fb 0x4740528a7a87af 0x17b42cf8ba50236 0x1e6439a83d705fa))))) (q (q (q (q (w 0x5cc1eb42fd8f8e 0x1c0406982fd05a2 0x308403e841f0866 0xb645c787b1077e) (w 0x1f65f386930ec6 0x313c37382771841 0x1f616b8bb700fa 0xcfc1a185c308d5)) (q (w 0x4c403280590022 0xbf607980b70256 0x1a5c0d781510469 0x2c5c613895a87af) (w 0x4b41df83430156 0xf5c0318acf0262 0x1c7407982fd0c26 0x2e3c16b82d900fa))) (q (q (w 0x24e203ecbe7176e 0x2af415d829b15ce 0xc0419a837e8537 0x14fc2b142fd80ce) (w 0x1b245cf8be1056e 0x13ec4418b190d06 0x2edc460848305c6 0x7cc5c881a5171e)) (q (w 0x2f9c033817303de 0xf5c17e8a6a87af 0x2e3c5db807d1182 0x30ec5ac43d796b2) (w 0xa6c115825a883f 0xc8c5d486ab0d92 0x30fc40b80d301e6 0x230416e841f0686)))) (q (q (q (w 0x2f9c5c78bb700fa 0xf5c5d68b5902e6 0x159426589d68537 0x220c6198b1905da) (w 0x26cc1d987b10716 0x23043e7848305c6 0x2d645c78bb700fa 0xa6e14d83d7175a)) (q (w 0x28721ebc0530219 0x284458c841f8702 0x117653583350316 0x3cc05b8b410261) (w 0xe2c089871d08d7 0x30840ff845d175a 0x2edc03e88c10906 0xb445f38b59171e))) (q (q (w 0x203c5d4445d8536 0x2eb419f89b313f2 0xb8c14d82d117ce 0x1f4460845d1842) (w 0x98203ecbb7171e 0x276c1be433f802e 0x1b2429fc05d08bb 0x2d6403e8381072a)) (q (w 0x12bc5168b188bdb 0x7fc03e85ed143a 0x120c14d82d11842 0xa6e0298a9e80fb) (w 0x30844da82770dcd 0x151c15b82bb16aa 0x23c22f6cbe700fa 0x1a4c3b0469f85b2)))))) (q (q (q (q (q (w 0x1f42a385ed0d27 0x48e03181228bdb 0x1a4e03e85470d25 0x2dfc013809b14a5) (w 0x5e425440278716 0x120c25784b11866 0x1b1c1c0853e8953 0x1e942548a3b143a)) (q (w 0x30840ff8b8f004e 0x158a013c07d0a8e 0xa842f381af038e 0x2ea40798a23125a) (w 0x2e3c1688693004e 0x13ea0e3c5ed17ce 0x6942f3856306ae 0xa8c1508433086a))) (q (q (w 0x5cc14e825a86af 0x12a45a081f08953 0x17b40e3835702e6 0x30844238b8f17ce) (w 0x2eea0e3c07d0a8e 0x16c5d686c70416 0x1f42a3843900ce 0x1a0c36344a99842)) (q (w 0x7c40f98be1041e 0x12c40b984a903de 0x120c34988831866 0x1f42a381c7176e) (w 0x9c2358ba8838f 0x71c1688b8f17ce 0x1f42a38c21108e 0x2ebc0b9825a804f)))) (q (q (q (w 0x9c0a886930456 0x20a013c5ed17ce 0x28c4013407d8192 0x3262a481568107) (w 0x5463b2854f0f0d 0x5420e3c2771825 0x20e0418c1304ee 0x11ae29d83b70a5d)) (q (w 0x12a635a854f0d8d 0x97227dc323180d 0x1bfa29fc0830162 0x19522a4c6f10a9e) (w 0x153458e45ed857a 0x195616b8c4e8a9b 0x1a7a349c55118e9 0x4e4043469f85c2))) (q (q (w 0x17d616685f4810f 0x246a355c01f1941 0x6e460746e787c6 0x1dae4608c728dff) (w 0x2d2232ac2db0ca9 0x31fc08e431b8636 0x58c5c682f08f53 0xec404982550932)) (q (w 0x23242db861d0c02 0x110c1e38bbf05aa 0x2dea049c30b16ba 0x1c0c9416380ce) (w 0x126629f8c7085ab 0x26da2dbca590f0d 0x3cc09180f3024e 0x9b42db41278932))))) (q (q (q (q (w 0x187629f849987aa 0x9b41ea4127824e 0x1f36077890a8f63 0x2fba3edc8c505a1) (w 0x49c29f87e184da 0x542093c12702a2 0x14fc5f7880f84da 0xaec15b8b269057)) (q (w 0x63c0338a009077 0x221e181887315c2 0x166e32e80a70b35 0x1daa458c20f0991) (w 0x1dae16880530716 0x7cc10584c90d65 0x2ec432285f1058e 0x9c298847f0a7e))) (q (q (w 0x14bc24a826d0ed6 0x270452048c5804e 0x26f425780d305ca 0x238e1c5868b0d52) (w 0x238e4718b8d05a1 0x14cc4628751014e 0x20ac297853108fe 0x1c1a462c53f004e)) (q (w 0x22c435948e59296 0x6940698b271386 0x1dae3b5829f0542 0x1dac053826d11c5) (w 0x14fc47288c50552 0x20ac29e847f0a66 0x14c42978495024e 0xb5c4d94531804e)))) (q (q (q (w 0x14bc2ab83650a62 0x2941954531804e 0x2364560820306da 0x18ec2f88845123a) (w 0x270c40c80d30c8a 0x1d4c5d9804b071a 0xcae136875b0e42 0xb440bb805b1939)) (q (w 0xbb404d875f07ae 0x22bc19483e705ca 0x1d841958bb10c76 0x20ac1cf812711ca) (w 0x14fc136853118e2 0x1d445de865c8657 0x14c41cf88e50656 0x24a195c1270a7e))) (q (q (w 0x15fc31d854504de 0x119c2ce87f30ffa 0x14cc37980d30c72 0xe7c2978af50866) (w 0x1e043bc84090a1a 0x20ac29f8751014e 0x18ec1f24093804e 0x24c32e88af04df)) (q (w 0xf5e35b853f0ea2 0x22bc32e839f0d09 0xf5c21c8b5d0c76 0xf5e29f8751004e) (w 0x2a341f480451001 0x191431d8845115e 0x10e42238b5d101a 0x14fc3a880a70f06)))))))) (q (q (q (q (q (q (q (w 0x24c1eb832b0ef6 0x2a341cc83c88127 0x34c422889b0252 0x1e0c32e89a70c56) (w 0xf5c29f8751014e 0x24c013832b0ef6 0xcac29f8bd28127 0x2544359432b8126)) (q (w 0x221c5ce82d08793 0xb14159829f032a 0x125c3ad87210552 0xb440f98ae087af) (w 0x17c41eb8b71058e 0x31429643d79172 0x1ff41eb847f0ebe 0x9cc01386450c7a))) (q (q (w 0x9b441585ed170a 0x17461a40c58a7e 0xf941c086b30d36 0x11ac13680c508e2) (w 0xcac049853f1196 0x2a245df4093804e 0x24c47240c58726 0x14fc24c853f024e)) (q (w 0x49e1dc89e08127 0x49a195cc270a91 0x12443e43d78172 0x2034484446b83fa) (w 0x14f631083fa8a63 0x28fc23f83b9060a 0x18740138093048a 0x204463840938a7e)))) (q (q (q (w 0x14fc11885868a93 0x10740698b788a7f 0x39c3b4461d884a 0x25f2310c70f0f3a) (w 0x6241304685834e 0xf462a883d08d37 0x472382c7050e0d 0x304443e476b8b42)) (q (w 0x2dfc08e482b8436 0x1d9402583d09163 0x23163bf877b0d6e 0xca20b3c1670979) (w 0x8c43d848e385da 0x7c2c380930b6e 0x23c609a89ac91cf 0x49621a8125086d))) (q (q (w 0x1a41bd8b1712ed 0x4fc15e83569217 0x248c450807b084e 0x23544b980151072) (w 0x248a1abc0691216 0xd5c079842d131a 0x309c09f435780d2 0x48c58b883900f6)) (q (w 0x20a2444c8d51112 0x5c1be891b8702 0x1a40a88923123b 0x253a444c88901e6) (w 0x1e0c444833b0fca 0x24dc491488980d2 0xd5a490c013002a 0x23540918015126e))))) (q (q (q (q (w 0x158a1abc88900d2 0x53427282c30a46 0xe7410b8a6b06ba 0x7bc4918ac500f6) (w 0x1f941bf8301002e 0x222421684291216 0xd5c03480f301de 0x4bc07989208587)) (q (w 0xb0e03482c3025a 0x87c21285df0529 0x8641de43578752 0x308c1ab8789110a) (w 0x1df40ca84e30eca 0x4c05c81f110ae 0xb0c3bf88a10646 0x2dc3a8812d01a6))) (q (q (w 0x4bc00a8069025e 0x22a41f5435780d2 0x5c42b435d84aa 0x148e0348c288853) (w 0x69c2efc69b042d 0x1a4097807b0a46 0x1d7c05387188a47 0x1d3c2a587628d37)) (q (w 0x53c0a982248fcb 0x152c3c4422582aa 0x15443b848898eca 0x2b5c34d47718f6e) (w 0x29d41f383290cba 0x2ba43d148a98652 0x238a485c5090716 0x102461cbb11186)))) (q (q (q (w 0x21e44f3492180ce 0x1f5c51a487995d2 0x12c449f8b76924f 0x13410089ec925b) (w 0x24fe42387869273 0x279a259c4b30f09 0x1dea4a0c2ed08ea 0x1d624adc6f7055e)) (q (w 0x5bc25e49699796 0x25de53a89ee92e7 0x14224c1c38f190d 0x1fc109498583fe) (w 0x16ac24d41cb8396 0x263613b86f28b57 0x2d724d3c0271051 0x263436549ad8c76))) (q (q (w 0x9c11780928d97 0x61c0c0849c931b 0x324407f806c9367 0x1b61ca85931116) (w 0x3fe1da83fd07ed 0x26de3ba84750ee5 0x167a4dccad90ec1 0x2b041c6804b182e)) (q (w 0x270600b8948871b 0x216a4e7c06903e2 0xc4c1d0485b833a 0x294418982e28743) (w 0x278e02e86b693c3 0x77a48bc50d122d 0x28dc22949ef9822 0x1ada3eac1d50faa)))))) (q (q (q (q (q (w 0xd8421c87d500b2 0xc8c1b2804513f2 0x13140a883270efe 0x1942cd870a8fab) (w 0xee4517459b808a 0x30441c7892c9403 0x12b4503c7850d6e 0xb44007801100b2)) (q (w 0x262c3be804500c6 0x282c23e8a069417 0x18c168898b008a 0x281e500877d00b2) (w 0x57c1c784b10b95 0x308c2a087511822 0x3c55a8785008a 0x1adc03182d11316))) (q (q (w 0x172e0088a0700b2 0x1e140228c11116d 0x18c168800f156a 0x172e2e5801100b2) (w 0x3c2e58a6f0ea1 0x39c2de81a28b97 0x316c0da80e51262 0x2ae2503c597116e)) (q (w 0xa9410c835d0b36 0x29c069841917b2 0xd763be85410ea2 0x15d42dc80010345) (w 0x8ec0c181b50ae6 0x15fc44e825503be 0xd74090859d0b3e 0x13142868045032a)))) (q (q (q (w 0x29c2a887250f02 0x57c3be85cb0e16 0x2ad43c285410ea2 0x3152000c00f0022) (w 0x17242d081210476 0x40af81e10b8e 0x15442a08751014e 0x1de428680451846)) (q (w 0x1df43bf85cb0e16 0x3c0088ab50f0a 0x39c48c87648003 0x1de450381210ea2) (w 0x60e2fd88450e4a 0x1d4448c83d10ec9 0xb440008183014e 0x1c2c00684c5008a))) (q (q (w 0x1e143be877f0b96 0x60078011156a 0x23141c685411509 0x16c033877b0d6e) (w 0x2ad43c2877d0002 0x172c385800f0022 0x293c294830c8003 0x270c06980e70eca)) (q (w 0x16c03386b70ef6 0x28bc3bf85cb0e16 0xaf437941838002 0x1a921aec77f01b6) (w 0x172c0358783007a 0xe3600880010306 0xe34088813918e1 0x34c06d86f306ba))))) (q (q (q (q (w 0x172c035877f0e16 0x150400082910306 0xa461b088b080d7 0xd762e5870b008a) (w 0x39c148406b80d6 0x1c2c022806b0eca 0x22c2035c77f0b96 0xa460738693141a)) (q (w 0x7840ef81b50345 0x24c432285bd1172 0xe54458847101ca 0x1d942a0875102be) (w 0x1ac02e86b70522 0x28bc1cf818305a2 0x1314022877f0002 0x1c2c3c287250ef2))) (q (q (w 0x3c0088ab50b96 0x18fc48184b28003 0x10d421c84531822 0x1ae4cf83810676) (w 0x1ac0c1c0d31161 0x1744cf82d10702 0x172c385804500ce 0x40078011156a)) (q (w 0x238a148c35d00d7 0xd7630883331176 0x2ddc30a862511c5 0x12ec071835d0706) (w 0x32c3a889190eca 0x26b21aec7250ef2 0xc8c21c837111b2 0xd741cf84370866)))) (q (q (q (w 0x1314022829101a6 0x10242e5870b001a 0x2ae43bd87850efa 0x4455a80011402) (w 0x2f8a035c06b001e 0x20b427542918962 0xc443bf435d89ca 0x273457c82e286e3)) (q (w 0xc4448087868707 0x11c43bf80d30c76 0x1e0c04d83850d52 0xe362a38828870b) (w 0x4e45d08b290541 0x10e45ed816d0eca 0x6406980e717b2 0x18d400e8425083a))) (q (q (w 0xea423685790dae 0x1e1c19d877f003e 0xe141918783071a 0xdf41c0805d0f12) (w 0x15e21c2c05d06fe 0xe363bf801f18d6 0x10763c4805d0c4e 0x27844a783d30199)) (q (w 0x1b5c1c6878305c6 0x10741c0837313a2 0x1743c4877d0c86 0xb9417b800b002a) (w 0x159c32b89e68017 0x2c3c3802708ea 0xe1417283030f0a 0x2842005c7890efa))))))) (q (q (q (w 0x1e1c1c0819d0b46 0x1d944448c1f1052 0x1e2416180f305a2 0x1dfc5ed845e86e7) (w 0xc0c3c2848106e6 0x1df4069878905ca 0xe3600f8828870b 0x5e43c2848106e6)) (q (w 0xdf41c080790032 0x206c4788a93070a 0x174005870b016e 0x1d942a788288017) (w 0x253a03cc3811462 0x2a4c07c833b076e 0x28c43c180b711e2 0xc44205877e86e7))) (w 0x1743c186f301ea 0x3858eca 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094503916698198080),(1,163425616602537183590800834570),(5,8929188015807415853120),(13,12215115830),(15,16242131067),(17,133053390495867),(19,16242262139),(20,7969754636150751019153),(27,986399379404021782),(28,455995985973440741594506320497503442706446),(29,579412764798945852448534831245),(31,129205167022126),(32,1058466322848489614),(53,133606434529344),(54,15827522603969639751694),(55,7933045790085596438542),(57,35738154827793),(58,51684530623402246461054990),(59,15369732284),(60,1094489620697931840),(62,62870636585529175610343564),(65,128655142617211),(67,65289668897444495090720913),(73,15704932475),(80,1540278906014588953),(84,14462634693044667080722),(98,2028471241695657233302393184337949),(99,68916926097736737762754708),(100,1094473677444317352),(101,3210102802481504575502),(127,1094492921246458006),(131,129205167054897),(132,247615816065810028409640992799),(134,6899883960038326525966),(137,4908887852158327503805023345041439),(141,157232243359766),(142,157232243359758),(143,157232243326990),(144,1288046537603203086),(145,96217939001497),(146,1089991520709853338),(147,1094501717742641302),(148,8966144560948097646746),(164,14905419600110310195234),(168,128655343706176),(176,1324087980348211239),(177,113811266068649),(178,1324114369164148775),(179,1094477526070583465),(191,5821316506247402456388216608251918),(193,85217520115726),(197,127008761372879),(204,264949393987766175309473579026),(205,1360491114580098908211968849235594733636763666),(208,10994520702001000833034),(209,10994736881380184383498),(212,12322780866295170981919),(216,1035947773545898086),(221,1089973375009251358),(225,1058472916629209118),(227,1053944577587634241),(229,62870673551084263922843784),(232,129206173802669),(233,1771099121151404851217),(244,1058448728514699406),(250,16616688747293212372292601788047179791),(252,102816485294234),(257,117277610869221904951296017),(259,360314359609671692),(265,11879694480),(266,1053968764360220736),(269,927828394320977935),(274,133056276414587),(275,11289920813158069854226),(276,34456821090472030252523530),(286,1035930177131929702),(289,222109200908327),(290,1753174),(292,8966135553749580988598),(293,549496336056860710),(294,8929278100439850025010),(299,237501491576880),(309,986372988977471510),(311,3375121),(323,7505387856700126030729720984199195),(328,13208386729563971313711),(329,15052993570294656000066),(331,111611974221965),(333,8782530970267750569991162705494047),(348,4501487471584208085018),(351,579418809022215563668775616648),(352,86864707313694),(353,986402129592967232),(360,1425454),(362,1044931881915957399),(372,15680281961188467425322),(375,1468220762757857351),(376,1468229558850879559),(382,986406529787338927),(390,1058448728716075162),(392,8670996655768945770638),(393,1058466323519627465),(394,128107534688406),(397,73148609309874236937257110),(398,1657403834689519663),(402,1540294300586926102),(404,188022327492678),(405,70730241067218278168879132),(407,12175256455500821782538),(408,12175328513094859710474),(409,12175328519691929477130),(415,13356163222),(417,8929278094399113904282),(418,12175256457150223441930),(425,113813212414094),(426,121510666289355),(427,8670902055984361103424),(429,995409330659524750),(430,71032730740451889146880014),(431,2914918868504595914774),(432,13825089600),(433,102815746203675),(437,3210102807980673679430),(438,1504246261309063182),(439,1504246261309030414),(440,71032804549986870360752192),(441,4929207429888757789094445417898048),(444,936862535235256395),(449,8966176092744169758924),(450,581894387238194236195095576640),(452,67076048338966),(454,16242131024),(459,63173938059685388611739663),(464,71032804635591002442858703),(466,282281462007015579609039593506),(469,12765561280205473407007),(472,12470512453668838203410),(477,1062978719843836079),(478,1094498968896454834),(481,120410080764061),(484,8523332624587973640208),(488,50031738740750),(490,1053962171786944566),(491,1094501717742641311),(493,113811735699610),(494,121508115734677),(495,6899906536318566621334),(496,2809978),(498,2883601),(499,188022327492630),(500,188022327394326),(501,1540278906820018198),(502,936862535235526801),(513,14564376728),(514,113643233369844494035910722),(527,14026604592),(528,981886985562972225),(529,12765696388745191309338),(530,12765696388194831515674),(532,1058455326389821582),(533,27716902971),(546,247616118703174372530829410332),(548,1026942225773822109),(552,188030649032774),(553,23623073872),(554,102264782463034),(555,7718264861),(556,391857152744415257),(557,23622967369),(558,114363102322830),(560,12765628834750780792858),(561,12765628834200420605963),(562,6936831699963000833059737747865610),(563,391851654179446810),(564,549482588402868246),(565,2398288421856552894481),(567,3375184),(568,2883664),(571,194620672491619),(572,194621209362531),(573,194621209395299),(575,15705358563),(576,16242229475),(577,16242262243),(588,128657491673211),(591,2398346971950243561486),(592,108205613165563492789141574),(593,124807925784691),(594,1540294300586926150),(595,1040455771018895529),(596,1053944577050763280),(601,1657451112078770224),(606,133603213631654),(607,15638249672),(608,15638249640),(609,15638003880),(611,6973711533054328791094),(612,127005405601937),(618,188030649950295),(622,549497984988561450),(633,65289816489413132611166344),(636,8966104026902922125513),(637,111605732204575),(647,32947139713123221101887532),(653,8670956117324985655441),(655,111830139842387967987900435),(657,4766883778363928312501400669249686),(664,1026938926769234065),(668,819754099772031030),(670,118211594469558),(671,1094503366942711931),(676,1026940026482163894),(678,13355924648408021327914),(681,15053097169580437749818),(682,1053956124741918895),(688,409871548636438542),(690,7248609359),(691,3473530),(692,1751936541212688394),(693,114363102060686),(694,1769950939722170378),(695,134706483552362),(696,1787965338231652362),(697,14315123789751604543522),(699,1823994135250616330),(700,3506298),(701,1842008533760098314),(702,15089887040847405711394),(703,3449143),(704,486432744583692336),(705,67072289849358),(706,3547451),(707,128657491705979),(708,117269494144196338226946082),(710,193138595101796551330933891082),(711,3318031),(712,4501528034771005661266),(713,3514641),(714,824251651280019604),(715,4501469454986473979918),(716,916148777717380262761916268594),(720,3514655),(722,14499591230488700059682),(723,14647165183078376472610),(724,247606446115881701997610811420),(725,59485062437019639940397353020015870024),(726,14610375311811408511034),(727,1089973926376087722),(728,16949685348166570070912253863190126626),(731,128657491189824),(735,3350827),(736,1734183115005848895502),(737,120410080534685),(742,282280554095039643588122443794),(743,13651396825956295131218),(745,517946946456313882),(747,3547447),(748,1099011915513651410),(749,202324166148144),(750,127008760971415),(751,824256050131812496),(752,5302206478),(753,8043627195683057156252),(755,16443400371),(757,1771099121151404851214),(758,120409074057373),(760,3547457),(761,3187043),(762,247616118444883924500303011850),(763,14757949264401084923962),(764,1058466321506099357),(765,3539066),(766,14942313105852063088706),(767,15052993570294320398402),(768,3187015),(770,113811735838895),(772,3187019),(773,3219787),(775,3318091),(777,1089973926376063130),(779,3481935),(780,3514703),(782,7018179236681074962464446951866442),(784,8043708259925788049435),(785,4219253764885110546248759616618522),(786,3449175),(787,1058466322915647630),(788,3514711),(790,3383643),(791,10588980587497104424986),(794,3514715),(795,114901045690390),(796,1288077325875011610),(800,891795199122014247),(801,1058459725644046478),(803,3252579),(804,7248150545),(805,3285347),(806,2883805),(809,133605830910133),(810,14430052505),(811,3481959),(812,1589895470011703334),(814,1540278906819895327),(815,3416427),(816,3481963),(817,5302173710),(818,12282364079),(821,549486987993079839),(823,8117409653533988569228),(824,6174761019),(825,194070782279728),(826,8929291613443661979830),(828,3416435),(829,3449203),(830,1058470171944542378),(832,127008090284215),(833,6979715089),(834,129204428857517),(835,963872583026606138),(837,7785480272),(838,8188035152),(839,126456051843137),(841,3357676757270472679438),(842,8966144560948835467414),(843,1053945129088696474),(844,113811266068646),(845,8486322015906839584791),(846,247615514129579597174357114890),(847,120410953392282),(848,414374598507970577),(849,1094503917571203273),(851,19260997711),(852,43982545698838),(853,7018312956572696246452328841265178),(856,15638143153),(865,810742502202146832),(869,10470227996),(870,963870386419859479),(872,8966176092744169619654),(873,4665414777546453007189362027659311),(878,411078048925814595148352666896638757109794),(883,103371201177208933120139334),(892,7600896314770914394139),(893,569514684466311558502000484394),(895,13429720619805338624043),(898,100066162573342),(911,8375664079363223412878),(917,14351864159359312584731),(924,118211795869846),(927,601708682971479263127449272524),(928,129206509478058),(929,1058472920723611790),(930,118761685901495),(931,50581897445424),(932,73450656103665879947215002),(933,113261912137782),(939,1035926881885814886),(949,235847324745742),(952,125908712636539),(980,963203791195346241407481536538),(983,1062978719374221482),(984,1053962171786944577),(998,986375740105891990),(1000,1094495120471548102),(1001,1639370194860736556),(1002,393708156129183121139338575919),(1003,11678122033),(1004,113813010628679),(1005,932341891298746414),(1006,183623744045126),(1007,196819561537571),(1008,1053944579600900161),(1009,1094495670428688586),(1010,1089973376619864118),(1011,1860096054491144290),(1012,1026938926232289433),(1013,183623744045070),(1014,14905460158896645054498),(1015,1360112928807968785),(1016,3383655),(1017,3383583),(1018,4538254862241199677471),(1019,1040450275608510671),(1020,67074571862063),(1021,129206576603341),(1022,3449209),(1023,118208238706833),(1024,114363101986887),(1025,119311240405144),(1026,2892063),(1027,1094503917638443206),(1028,113260301525022),(1029,118761685909711),(1030,1026937277300465809),(1031,128655343706167),(1032,1026940026482163865),(1033,3383599),(1034,8412692695292820635790),(1035,8929215044004330766538),(1036,23622975519),(1037,113811735707807),(1038,86871619674142),(1039,25233883239),(1040,1288079525166702606),(1041,2028448958775171461897076169121826),(1042,3440762),(1043,549501833615016002),(1044,999504),(1045,62265509529824882399109146),(1047,86871082934302),(1048,539769061058762446553242501160),(1049,8188231783),(1050,517972787932479526),(1051,1040455772629704902),(1052,11812593815),(1053,124807254859944),(1054,2398346971951317467150),(1055,8966135553199758074039),(1056,113254932553775),(1057,1058466873409683663),(1058,3547423),(1059,128655075131457),(1060,202317388120143),(1061,3984857051327128535054),(1062,67077122162736),(1063,3383418),(1064,1026937277166223559),(1065,3407994),(1066,269902968788123804504984715298),(1067,1058448728514674830),(1068,1058459724436398255),(1069,91277847448039477437923375),(1070,133603213631638),(1071,12282355862),(1072,12282355865),(1073,74055672631994579234283722),(1074,127007553347743),(1075,1094503917571096746),(1076,1094478076094898346),(1077,100617260548135),(1078,1040455771018879146),(1079,11142315338119512449038),(1080,1012735900393213761054998544402),(1081,127558852591791),(1082,968374535870169230),(1083,118211527385238),(1084,486445391182086192),(1085,486445391182159942),(1086,1771099123350428139534),(1087,2629947),(1088,8523422700980246069390),(1089,127008761110703),(1090,549471593488007194),(1091,15503843503),(1092,133053390217280),(1093,3514721),(1094,2629712),(1095,24181431311148993462222862),(1096,119860592590929),(1097,517964540790104090),(1098,3416379),(1099,1040449725382910154),(1100,67072289882134),(1101,120410416455834),(1102,3481903),(1103,2398346971951317434382),(1104,932356186829086879),(1105,481918149437308975),(1106,15503999119),(1107,1630370142498889802),(1108,103371644007166290231484498),(1109,1292580927314640918),(1110,391851652568793110),(1111,3383639),(1112,43982545698830),(1113,100065759207478),(1114,1292563332980850710),(1115,4501469454986541129742),(1116,3547439),(1118,549472143847866394),(1119,1040432131183337622),(1120,125359158419656),(1121,56630687973455),(1123,963869287847886934),(1124,14315123807345938333762),(1125,16309330098),(1126,28723535963),(1127,986391133402873998),(1128,927828388952268815),(1129,1062978718233223343),(1130,932341340804694166),(1131,1094504467595583658),(1132,3383631),(1133,1098999260659589167),(1134,8670992143371077992590),(1135,3416411),(1136,8634058125027579388063),(1138,12215107614),(1139,15705260155),(1140,8486340029205837258813),(1141,8929061886975671803965),(1142,196819494158374),(1143,2089335797133173826439968242941962),(1144,100615985537169),(1145,8633787858466026315806),(1146,116560246309013),(1147,1089997566144110694),(1148,103375185313601849316196424),(1149,549502933931933778),(1150,8486340030308973068315),(1151,2914918868503522131982),(1152,27716903019),(1153,3481969),(1154,14295900304),(1155,127007553347726),(1156,118211460325521),(1157,1657451120534847536),(1158,1053962723422486682),(1159,7933032288087505485960),(1160,8486484158686758821927),(1161,118211393175694),(1162,113812742193233),(1163,119861197004915),(1164,1094477526070509718),(1165,1712250),(1166,113810661818490),(1167,11142315338119445266446),(1168,1058466322848489647),(1169,1053944579131490446),(1170,71032804604059206840533146),(1171,783705508187480124),(1172,837748699420827695),(1173,1040450275608436886),(1174,3800421136337515970574),(1175,19949416053143706691321866),(1176,14942272563556993196059),(1177,129206173646957),(1178,129207783759915),(1179,1058466322848465038),(1180,31133049948876931300974609),(1181,896331460222736824795153121295),(1182,202317052108817),(1183,15704965226),(1184,13208386729563971575887),(1185,1094498968359354550),(1186,1058448728581857422),(1187,15638077608),(1188,1053962173465280654),(1189,10603651102),(1190,549474892626919453),(1191,1026941125658230984),(1192,127007553347729),(1193,1026941125658214554),(1194,842269349196808334),(1195,96218677321870),(1196,134706416500947),(1197,927827290380279867),(1198,8412710713539755106449),(1199,11142761248908380553254),(1200,549465545972727846),(1201,8412692696942356586638),(1202,986391134678106271),(1203,1288079525166702614),(1204,8043618185727237677083),(1205,96218006151321),(1206,1058466323049865370),(1207,1026938926433222798),(1208,120409073991837),(1209,1094501715594895529),(1210,972895730905194646),(1211,108207347285611608764243998),(1212,3449191),(1213,1040449725315760270),(1214,11812593834),(1215,118211594346646),(1216,14430126247),(1217,1657384041802375185),(1218,1657384041869484079),(1219,936862535503962271),(1220,114363102478503),(1221,87420771614784),(1222,128655411290235),(1223,810742502202261534),(1224,99517681959056),(1225,11141300249),(1226,118211594543254),(1227,133605831155925),(1228,100616455241779),(1229,129207314784410),(1230,1089998115900416169),(1231,1058466322915647686),(1232,118211594494102),(1233,6715263390866586460175),(1234,7600878300365559554063),(1235,16242262096),(1236,129207784661197),(1237,1288077324264357913),(1238,3375196),(1239,481920898216362013),(1240,127007620407462),(1241,196819494387753),(1242,12282306713),(1243,8634112156672665083962),(1244,8634112154473641828406),(1245,117570471175457090184601610),(1246,47834125090838),(1247,32039965665507388009103370),(1248,1053962173465026702),(1250,68916704768358342830153928),(1251,1040449725517127830),(1252,1058449279075868826),(1253,193528677974096),(1255,8634058125026035843231),(1257,129207784562893),(1258,936862535235395729),(1259,43985767317574),(1260,968387730009694353),(1261,1630391),(1262,986402131606118542),(1263,1099011914909311159),(1264,8670996655769617293516),(1265,113809050566672),(1266,94904624852840169098043423),(1267,196819494387782),(1268,133605831123154),(1269,517972787932512298),(1270,255041945181199821217651351566),(1271,1360166255457517582),(1272,2941275),(1273,50031738740758),(1274,23018995743),(1275,32039412254177977467813903),(1276,990912328102273183),(1277,109413152407694),(1278,127005875363990),(1279,936862535235526815),(1280,133605361377423),(1281,262473514573395310948597170186),(1282,3652689537967054798858),(1284,3288653839),(1287,113813010128967),(1288,13960339658),(1289,486445939662864454),(1290,121508585685146),(1291,1657384041802375215),(1292,1499314),(1293,8670996659617572446408),(1294,6979977264),(1295,127558852731055),(1296,12322906976431189925902),(1297,986391685037899935),(1298,67076316831770),(1299,100617059385495),(1300,133606435258599),(1301,15571149026),(1304,16308986039),(1305,127008761307311),(1306,67074571862064),(1309,6979706897),(1310,8929206035155875692742),(1311,1094498968963571890),(1313,1094504467595583690),(1314,549957784213780339210772401837230210220066),(1315,999503),(1316,133605831139541),(1317,1094503917570941109),(1318,8670987648019868508330),(1319,8670987648019868377263),(1320,1058466323519676623),(1322,128654740144299),(1323,130305953980587),(1325,14564376781),(1326,96768432914478),(1328,127008023134391),(1330,118761685434439),(1331,133605361385687),(1332,127008761258150),(1333,8929215044004330725581),(1334,1040455770481934478),(1335,12282282143),(1336,15503646879),(1337,119858981978177),(1339,98967590600768),(1340,23623073871),(1341,122406174417886809864421391),(1342,118760611717268),(1343,1040428282691272873),(1344,1288079523287638030),(1345,8412701696994047139994),(1347,1062970472500002995),(1349,69823878784447326914224270),(1350,1288077325875011598),(1351,129207314809039),(1352,120409073909919),(1353,113810125045910),(1354,7895918111459421577231),(1355,103916332564659),(1356,134706416238771),(1357,113812742193227),(1358,12212194965348715659298),(1359,8782530966338704686193726175043598),(1360,127006881923177),(1362,113808983597127),(1363,127008761307319),(1364,127558852665527),(1365,100617260679321),(1366,133055538471123),(1367,118209245339802),(1369,114363102445713),(1370,1094503917571063974),(1371,118761685827751),(1372,1035945575864393792),(1373,1094503917638443174),(1375,10671562897),(1379,129207784399021),(1380,129207784300717),(1382,56524034363536096271450254),(1384,118209782366383),(1385,968376735967207581),(1386,1441278886633021500),(1390,1058470170803527855),(1391,15504023778),(1393,127008761053359),(1394,96768768680081),(1396,202317388111920),(1397,1657384043412987951),(1399,999516),(1400,27649482800),(1401,1058466322848006215),(1402,990912328639144093),(1403,13355929156955920621615),(1405,12322785372643577421855),(1406,128104850071694),(1407,43435675926545),(1409,28723593247),(1410,134156257820765),(1411,130307833036971),(1412,120406858768467),(1413,102815075917981),(1414,13208386729564038815782),(1416,1771099123350428106766),(1417,127008760987814),(1418,12282355871),(1419,114363102257303),(1421,128658296356969),(1423,129205167063215),(1424,122105197364106410368237602),(1426,111830139842387969061904471),(1427,124806650757288),(1428,8412557571359201657000),(1429,1099011914909573335),(1430,15089733908563597959195),(1431,990912328102273181),(1433,1058448728514674833),(1436,1288061931101593614),(1437,1026923531660001447),(1438,129206173704365),(1439,127558852731046),(1440,1499279),(1442,120410617364555),(1443,127005875388591),(1445,14429905062),(1447,1842027226867269666),(1448,102816485359770),(1449,810742502202212376),(1451,8486430115490425069607),(1452,16241836146),(1453,127008761372847),(1454,2883676),(1455,8929151952371149299727),(1456,128655343706227),(1458,8633913996085943459883),(1462,411077715929231053555777641852316439298066),(1464,175926223011887),(1465,1026923531660001430),(1466,62870562861605474578579596),(1470,269902968788123811652347199522),(1472,1026923531660001433),(1474,100066027642908),(1475,747805852612901954708832616486),(1476,15503646873),(1477,2351183),(1478,43433863667734),(1480,113811198918822),(1481,13825605713),(1482,1058442131310518414),(1483,842269349196734606),(1484,12215058497),(1485,1245239),(1486,50180425894264476946820393908281098274),(1487,824254950418817166),(1489,227054990180374),(1490,122113314147680420777705501),(1491,1012665177679282908346349535261),(1493,15369650290),(1496,2883663),(1497,100065222336528),(1498,927820692370874383),(1500,3375183),(1503,15052993575241854238749),(1504,1058456975590146147),(1505,3080293),(1506,15975704609030874193934),(1507,1058467422225785007),(1508,4501523500381562552346),(1511,22482223184),(1512,1012665177679282912195445588002),(1513,113261912113217),(1514,819754099772031041),(1516,851230361647308827),(1517,119857237172288),(1518,837753101829955608),(1519,102262836715584),(1520,1026919682966642856),(1521,108203104088588605979025455),(1522,8633913994994351669371),(1524,1053955574985613390),(1526,1053944577990287390),(1527,1053944579600900150),(1528,7600896314764337471503),(1529,68916852360328629752225946),(1532,981886985562972214),(1533,15435898944),(1536,1058466322848464977),(1537,1053968769125146726),(1538,119310770569368),(1539,43435675738143),(1540,6973639411135840378894),(1541,1040450275608486038),(1542,981897980947685454),(1544,9664077871),(1546,981886983012835344),(1549,463918595744325706),(1551,8670987648569691291822),(1553,119859250683968),(1554,927843786075037774),(1555,120410617389210),(1557,14351864154961266008074),(1558,1666398940054568995),(1559,12482723895),(1563,73148683042801838890270862),(1564,8080642281021287686286),(1565,14429905071),(1566,1089990971021189270),(1568,15772459210),(1569,12215058496),(1570,12483739706),(1571,282280554095039643588122443799),(1572,3539024),(1573,113259898847297),(1574,5313130711024602046502),(1576,1892581),(1577,1810554),(1580,3514460),(1585,2629711),(1586,16241590386),(1587,1040455772025577647),(1588,26297162157915291007500302),(1589,1932107468168159302),(1590,104576584920183399508426778),(1591,2951834876848101343246),(1592,1491096),(1595,1288055334031802385),(1596,3039354),(1598,23624130640),(1600,3022970),(1601,13208337187768711700553),(1602,13825917006),(1604,1932092074401251350),(1605,1630370142498668579),(1606,1360122824748253222),(1608,23623073809),(1609,1058466322714157231),(1610,856691383666178439769074589722),(1611,127007485976746),(1613,2744442),(1615,123623216890462264161968142),(1617,1612415117013073984),(1619,119311039037584),(1620,71032804604058107328569498),(1621,73148646000643767215185958),(1622,1000285777286429109445917474850),(1623,37176867295617647982624782),(1624,157240296464410),(1626,47834259390486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210a205cc23109d 0x102c1db841d8892 0x11c431d8373070a 0xe6440680790f0e) (w 0x117451887830702 0x3d2005c00b00ba 0xb6418883b7083a 0xdce073842480f3)) (q (w 0x304425943858752 0x10762aa82d08817 0x2a4c06989990571 0x22743f7870b016e) (w 0x1d943c3819d0ace 0x30444b0444982a2 0x1adc0ce844902b2 0x10740a887870eca))) (q (q (w 0x39c1ed870a8893 0x15bc2b1445f81a6 0x11b621283a90f12 0x414236862d04dd) (w 0x206c46a80f90206 0xc8c26286b7016e 0x308c0b98b9109c2 0x1d9419d877f08be)) (q (w 0x1b5c10c8aaa8207 0x21142c289ab052a 0x1c2c236c5fb032a 0x1dfc611845f0206) (w 0x5cc5c887650676 0x11b43b241038892 0x261a236c1731722 0x5cc0f780b70a46)))) (q (q (q (w 0x11b438544bb80ce 0x40e08184490976 0x1e0c069845f06e1 0x24dc00a85de86e3) (w 0x69c1b881031846 0x19c0b98b9103de 0x19b2081c4490eca 0x24dc3c284b10fce)) (q (w 0x2224035847d0966 0x2aa425941a788e6 0x213c336850b095e 0x28441c08c11034e) (w 0x69e1688c1f0676 0xdc635b83950815 0xdc40bc83031569 0xe0418184b286e3))) (q (q (w 0x10941918a1106fe 0x18d41b887890752 0x304442785790cda 0x1d943bf845f1846) (w 0x40c0d38b4105a2 0x24d457441038892 0xb4435b8c110fde 0x213c2b3889d0cda)) (q (w 0x69e51887850902 0x8641b8cc790a41 0x69c452826308e6 0x262c006800f0e16) (w 0x40c51887890752 0x320428541a786ca 0x12bc1c08c110817 0x12ca224caa9120e))))) (q (q (q (q (w 0x213c33686b7072a 0x28c400f8c1108bf 0x28c400f81a70892 0x1df4005810305a2) (w 0x30440ee41a78efe 0x112624084eb032a 0x112455484af0639 0x4742cf8903113a)) (q (w 0x34c079870b0092 0x28c450881250702 0x216416881a70676 0x1df400581030d6e) (w 0x3cc63b870a834f 0x26b218ec6b701a6 0xe7c21984391202 0xc7434b82190a42))) (q (q (w 0x214c33c85790b42 0x2a9c3c28475004e 0xb4451887890906 0x1e1c3be800b0206) (w 0x2f6c449431d834e 0xf6c06980ed0893 0x1dfc024870b08db 0x12ee51887890efa)) (q (w 0x28c43c4846d0efd 0x23c052812088db 0x11b438584630006 0xea447d823f0976) (w 0x11d418e85990efe 0x18d433c8aa70f0a 0x9c2bc88530b42 0xb4451887890906)))) (q (q (q (w 0x1adc3928779049e 0x1df4005810304f6 0xfaa047c1a70f0e 0x18a4001808b0fb2) (w 0x27ac2bc8323065a 0x1e242418aa70f0a 0x1df43928779049e 0x16dc3bf878704f6)) (q (w 0x6540338a31047e 0x1662001c1731722 0x28c42418aa718f2 0x1e12001c5b70006) (w 0x1e242418aa70b22 0x1e241d480030f0e 0x1df43bf85b71462 0xa7400a82588007))) (q (q (w 0xc8c11fc12506fe 0x120c553878513d6 0x6540018a310f12 0x23c03381731722) (w 0x2c08181a70f0e 0x28c411f40038efa 0x2e0b98b9100ce 0x27ac047c2770dc9)) (q (w 0x2c5c1c0850b1636 0x213c3368b730162 0x7cc5c881a5032a 0x2a9c013806703de) (w 0x5cc51888590906 0x9dc5c086e88207 0x69400583230206 0x40e51881731722)))))) (q (q (q (q (q (w 0x1f144f583230015 0x2e440ca87c90f82 0x21642418aa702e6 0xcba005c1031462) (w 0x122c1a481bf153a 0x2e7415986fc8207 0x40c26c848708ea 0x258401781410302)) (q (w 0x19842fd88b903ba 0x1c20d3c2410ace 0xd1419786c50696 0x66430889b3030a) (w 0x148424683ad0af6 0x67c14f82190a3a 0x69c0a1819509a6 0x214c33c85670cae))) (q (q (w 0xb2c51a82a90482 0x1260248a9e80e3 0x1cd40c2c71d0d92 0x17ec16580710f8e) (w 0x6163cc818480e3 0x66414f83ad0b9d 0x11d44f589b3032a 0x214c33c85670cae)) (q (w 0x69c0248718834f 0x28d415482410bf6 0x8fe2b386611916 0x8fe11f8c770e19) (w 0x8fc35c81a70d89 0x90412285fb030a 0x19846458a350552 0x91403888a70ace)))) (q (q (q (w 0x102406980f101e6 0x612038c5670cc2 0x122c1678b9d034e 0x136c26e81b3152a) (w 0xa8c0ca81af03ba 0x93c51a82410552 0x322c2fd88b905a2 0xc8c01385670cc2)) (q (w 0x93c038812507b6 0x2a9c2bc85a10b26 0xc00582d10906 0x7fc1b28a31004e) (w 0x1c6001800b05a2 0xf6a024c1fd0091 0x12438d418581e6 0x1e5c3e187330d8e))) (q (q (w 0x28c401385fb00e2 0xc00582d1030a 0x46c05288ee80e3 0xacc45c8845191a) (w 0x160433b804f0562 0x1b143eb8509021a 0x1b0435c86bd0d5a 0xa7423584ed05a2)) (q (w 0x120427284eb032a 0x24da0d3c0d305a2 0x69a0d9c3031682 0x4940788a110702) (w 0x1041ce41a78676 0x7f41ae8045047f 0x12044d481a70d5e 0xcec50883810366))))) (q (q (q (q (w 0xc00582d100e2 0x13aa005c1851462 0x120400b801507be 0xcec0d98937024a) (w 0x2612038c05d1462 0x246a0c2c56309da 0x1c60388a31004e 0x11720d3ca55057d)) (q (w 0x2e005805d00e2 0xd4a038cb41120d 0x5e44d8839d1682 0x1eaa038c0710606) (w 0x121c3da87c7164a 0x12fa15fc01f091a 0x2d044ed837d0632 0xb6c594431d80e2))) (q (q (w 0x120450c8ac7073a 0xd041be8a3100e2 0x276c1bf800b06a6 0xb545b940719682) (w 0x1c40a5814f02da 0xd0442c831d0426 0x276c1bf800b06a6 0x14fc00f40719682)) (q (w 0xc7613b800285ab 0x2bac1c985fd0fd9 0x1b3c36c843b0ff2 0x2bbc1a6831d0dbe) (w 0x213c33680031052 0x7c4298679057e 0xb44001808f0016 0xf64428408f9462)))) (q (q (q (w 0x1654014801914b6 0x72c108814f0312 0x17400e80b1010a 0x72e5c0808e8053) (w 0x72a0e0c1c10bc5 0xaa40e08211029e 0x7c00181f3146a 0x4e455f800b1462)) (q (w 0x70604780710052 0x72e0a982df0085 0xa8a108c2971421 0x20410881cf038a) (w 0xa409c80f70382 0x17400e8abf0016 0x2132014c08f00e2 0x246c014408f83fe))) (q (q (w 0xa60058a31003e 0xe044a389730719 0x241c0148aa90016 0xa6038805d0052) (w 0x96c115827716a5 0x5cc5cf8b970006 0x706038805d0052 0x1eda0e2cb2904b1)) (q (w 0x7143d687c9094a 0x7448c801905ca 0x15e431481c10162 0x2ccc5cf8b9705aa) (w 0x174005802902e6 0x1242fd402980e2 0x706006856a80e3 0x7163c1806b12dd))))))) (q (q (q (q (q (q (w 0x2a7a0e7c2f70801 0xa140a1876f0ece 0x22e43a38aef03ba 0x2d743228845023a) (w 0x8ae1f286b68423 0x9660ee8c590b91 0x1d1c10882830e11 0xcd416a421184b2)) (q (w 0x28044b74259866e 0x53c0a98be484b7 0xb8c21689e8863b 0x26d45f2432d8252) (w 0x9c049822d0462 0x24c1188151038e 0x255c16841c7804e 0xd165c480828683))) (q (q (w 0x9617b80250641 0xc860a881ff083d 0x9450882590659 0x155416882d50642) (w 0x12c40a584c108fe 0x54c04183451806 0x9c0498231038e 0x12a402e8814804b)) (q (w 0x96417182f71476 0x12c42aa82d11422 0x8c40e381531806 0x9c01289970126) (w 0x12c420f834508fe 0xb440ff83451806 0x24c11881510aaa 0x7140014025804e)))) (q (q (q (w 0x71e0ff8a1c8107 0x966528825b0801 0x7cc12dc60505a1 0x18fc481850b038e) (w 0x2f44ca432188e2 0x200c20183cd065b 0x12c455481b0868b 0xe76190834b895e)) (q (w 0xd14058808304b2 0x20e1c08025062e 0x261212cc39d0005 0x6b616881ad1266) (w 0x24841bf84d5129d 0x22bc48181ad00ce 0xc238863b0c7e 0x1d1412c833b048a))) (q (q (w 0x6b601283810106 0x84218bc8630ac5 0xe6402280650fae 0xc5c21c88c10082) (w 0x74427b860505a2 0x96419d81ad167a 0x1d140018381004a 0x29c447b40838106)) (q (w 0x49419080f50962 0x8c012833b1112 0x19407a41ad803e 0xc044b78877124a) (w 0x7c01181ad017a 0x20e01283810106 0x2a3c1a583211845 0xdf20d6c0250106))))) (q (q (q (q (w 0xe5460a805d067e 0x20c54781c1035a 0x12041d04083804a 0x1ce451883c10366) (w 0xa43a280bd132a 0x1dc2041c0250106 0xcec0d6c01f13be 0x20c24784951882)) (q (w 0x22bc1944025804a 0x6ce05b80f48107 0x26420e8c37d0ded 0x114065414d829a) (w 0x4c2ee421185ca 0x22940bb8a6c84b3 0x1bdc1c581c6862f 0xe2c0e84321804a))) (q (q (w 0x64426141d18702 0x9845c24191863e 0x1b2c5c48b84863f 0x1bb4190808e867f) (w 0x74418f84b102e6 0x276c05886fd1682 0x1bcc3658b85067e 0x5cc5668130811f)) (q (w 0x2f142fd41d180c6 0xc863398452863f 0x17ea19fc2e50c81 0x198449d4345804e) (w 0x44a1a5c5670b06 0x1cd41c581090872 0x1e240ff87c70f32 0x1f244ae41138e9a)))) (q (q (q (w 0x210c1e98a7c873b 0xdec4f082e3073a 0x1f240208643126e 0x9c00f833b18ca) (w 0x1e9c02e81130f4e 0xec08841138226 0xc44629813901e2 0x3542b4403b81e2)) (q (w 0x44613485730f52 0x1d8c48d89090015 0xec38082b30222 0x15e42d08c650f92) (w 0x1143fc82410552 0x2a7c02987a7009e 0x7fc3cc81130bf6 0x1d343c487c70e6a))) (q (q (w 0x226461582b88017 0x32ac0c085730e56 0xab448d86270f9e 0x1fe4120800b0eee) (w 0x14c3d3804f008a 0x1e6408985fb153e 0x1e243e3873503fe 0x944623400b8e9a)) (q (w 0x1f3c65589e50302 0x1ddc4f9874d0f8e 0x1f4c1c989848077 0x29ec2b486671192) (w 0xeac212843b011a 0xec262837b0646 0x1ddc15689f301ce 0x159c48185790c6a)))))) (q (q (q (q (q (w 0x213c5788853112a 0x13c02287f90482 0x17ec54f80530f4e 0x1f1c39a81ff0f32) (w 0x2e1a01dc74d0f12 0x4462de81490302 0xe7644c808d0849 0xc8c08889310aee)) (q (w 0x15e431a84c506f6 0x1eca088c567113a 0x226404d80a5187a 0x108a1d0c7bd01c2) (w 0x36c0ed8507099e 0xad40c08187087e 0x18d408887cf0292 0x159c44e89030af2))) (q (q (w 0x13c02287f90482 0x17ec54f80530f4e 0x1f1c39a81ff0f32 0x9ec2f2874d0f12) (w 0x10ec577403b8076 0x6fc4c283930bfe 0x240c3fc87c70f32 0x7fc4278af10ace)) (q (w 0x1ef401d87890e9a 0xe8453d804f0af6 0x2a7c02987a70016 0x7fc3cc81130bf6) (w 0x1cd43a687890f8e 0xe72005c1131236 0xee2bc863501c2 0xc8c21c8bcf06d9)))) (q (q (q (w 0x10ba06dc4370866 0x1fcc191863b18fa 0x36c069811d18de 0x44e32283e48223) (w 0x1f1c3cc87350092 0x2c36487890e9a 0x1c7455f8c648017 0x7f403941818016)) (q (w 0x1e243a681810d92 0x6fc1a8885480e7 0x7f43e387350c92 0x1cc26281870482) (w 0x604364874d0f12 0x9ec01188ea856b 0x26140df857d0aa6 0x1a34229863f1206))) (q (q (w 0x1f1c39a8187056a 0x131412083950812 0x604364874d0f12 0x2d7c5e2407380e6) (w 0x31945ac80ad004a 0x1b240fe800b0e3a 0x1cc205874d0f12 0x1b240fe83950226)) (q (w 0x2e3a687890302 0x9c039c84f04dd 0x2e0c086c90016 0x1b24005801f00e5) (w 0x26c4fe400b8302 0x6061a788548227 0x215a15ac0d31131 0x1ba21a8c013001a))))) (q (q (q (q (w 0x9b413b876310c2 0x11c2005c7890016 0x189431d83e9154a 0x12aa1cec59d0fe6) (w 0x2cca1d0c18f0312 0xaa42b143ad82ee 0x5d45a088568783 0xa3c0df857287a7)) (q (w 0x19b42c2872b0a0e 0x9e421585fb110a 0x7cc2558195095e 0x8e441c8015144e) (w 0x1de4392823704c2 0x8643b281750f02 0xf4c444800b168e 0x8dc538870a846f))) (q (q (w 0x8dc43086d6846f 0x73446b42378e76 0x2b8c0c78be114ee 0x1e0c55d847d045a) (w 0x1cec11b8b4702ea 0x5d44ce8b12846f 0x9e639d82370906 0x2ca413084a71071)) (q (w 0x5d43c18279034a 0x2d1c39d82370906 0x120c43642798e76 0x9e639d8279046e) (w 0x12f40a880730d6d 0x1cec0ba8279046e 0x29dc1168b4680e7 0x9e439d820d041e)))) (q (q (q (w 0x1cec03984c900e6 0x37606e86f280e7 0x2582116c323050d 0x159c32b8b0d09fe) (w 0x9e655a800a846f 0xa1e21d843d1191 0x1d52147ca3f0015 0x1b4a1e9c6b30096)) (q (w 0xc8c03a43d99252 0x24e203ac4e509ce 0x24bc26e43db871e 0x1dac2bc43df864e) (w 0x10de0c880d0883f 0x1dca20fc053083d 0x235c005445d93ce 0xee61dc800a88c7))) (q (q (w 0x2a117c22f0015 0x14ac005446b8a5a 0x12a6297800a88db 0x120a23ec47d0015) (w 0x149400544838a1a 0x12fe294800a8977 0x2a11ac50d0469 0x15bc00544c18a76)) (q (w 0xed61da800a8987 0xefa1dbc3b70015 0x149c00543bf8a1a 0x8c6118800a8993) (w 0x1202269c50d12b1 0x143451e44818a1a 0x148e524800a89c3 0x2a292c8070015)))))))) (q (q (q (q (q (q (q (w 0x1f4400545279486 0x14ae28688168a53 0x2a296c6d10015 0x92400544f989f2) (w 0x4a6094800a8493 0x2a297ca290015 0x2cac005453b94ce 0x1506518800a8a7f)) (q (w 0x2a2a9c9df0015 0x12f4005456b90d2 0x15be4a1800a897b 0x2a2bac6950015) (w 0x292c00545818ca6 0xef61de800a8b23 0x2a2c9c8670015 0x143461e45958bb2))) (q (q (w 0xc6e286831a8b33 0x30da0ddc50d0375 0x1f8c005459b8a1a 0x16e63a4800a8b47) (w 0xd0a2e3c73f0015 0x143454c43438a1a 0x172e28686aa8b93 0x29aa2e7cabb0015)) (q (w 0x143433a45d98a1a 0x936286824c8bbb 0x2a064c0c90015 0x143430945df90ba) (w 0x17962868aac8bc7 0x9a00fc50d003d 0x49c00540278a1a 0x1816465800a824f)))) (q (q (q (w 0x4922d7c50d0b5d 0x14343f241258a1a 0x18b628689a68c27 0x892011c50d0045) (w 0x59c00542258a1a 0x1906351800a82cf 0x2a1c1c3830015 0x4005406b80d6)) (q (w 0xafe28682be8003 0x2a07fc0ff0015 0xf5c00541c5838a 0x192641f800a87af) (w 0xe3203cc0790015 0x2804005438d8a1a 0xd1628683448017 0x2202286cbb30d6d))) (q (q (w 0x2e40e8465380d2 0xa742c080c883a3 0x25144be847f034a 0x20ec2ac846a8193) (w 0x12ca333c29f0ab3 0x240c13681c506c2 0x2d744a2863f03e6 0x74400d8aef11ce)) (q (w 0x179403180b902ee 0x2adc55780f31302 0x7342b141c5802e 0x8bc2f3807702ae) (w 0x3240f186670532 0x26042f281c50872 0x5dc00b8169156e 0x3260318aaf01e6))))) (q (q (q (q (w 0x716577826d17b5 0x6c064885711ce 0x18c55780f315a6 0x11d42a640c983a2) (w 0x1e143bf877b03a3 0xa661dc890c83c7 0xba62b3847505d1 0x2c32090c8b50241)) (q (w 0x11448a454d8962 0x199e1c988228bcf 0x1e143c38be30ea1 0x19d61c589d68ce7) (w 0xae2346ca470ed1 0xbf43ac4695843e 0x2bbc523843f0eaa 0x7c64980268d2f))) (q (q (w 0x1bbc3ae88110d2e 0x1eba34bc7511732 0x2e74408819509ea 0x7fc15882b31732) (w 0x17c445c875116e2 0x2bbc322801f004e 0x1d74390875b16ba 0x125c34b82d10dde)) (q (w 0x12e41c98a1c8563 0x1d5460084708d47 0x2e942f78c631116 0xc140ff86a30bfa) (w 0x1c843ad80270ea2 0x2aca351c7590ea6 0xe543aa86b305fe 0x20a4352c381148e)))) (q (q (q (w 0x10fc22184410d46 0x1a5c16886ef0562 0x1d7440888b28563 0x1144ee44438ea2) (w 0xd1422b8a9f0eb2 0x1d544ec8a1b0e0e 0x1a0c50e86b30716 0xb7420381ff0962)) (q (w 0x12043a8844305ae 0x1a5c16882b10ebe 0x1d743a987210eb6 0x9cc06242b18dde) (w 0x1d6c4a68aef1052 0x1d3c30987530e42 0x3012062c2b10dde 0x3143a842b185ae))) (q (q (w 0x15f41598a34818b 0x9c13a82730cce 0x1d545df85d913c2 0x11c43a88bb10726) (w 0x1d743a987210eb6 0x1d642208439018a 0x143a203c6ef087e 0x142c28482b30972)) (q (w 0xb9c5df4443858e 0x9cc022857d0cc6 0x81416881ab03da 0x110c0f981ff0412) (w 0x296c4f087550716 0x1d743a987210eb6 0x10fc3ac8441048a 0x240c3a780270ea2)))))) (q (q (q (q (q (w 0x17c4215884f1202 0x101c322863b0c7e 0x81a0f6c6ef018a 0x82c350874701fa) (w 0x27843aa8b9307a6 0x1acc02482d11926 0x1d743a987210eb6 0x1d7a07ecb5d0c8a)) (q (w 0x240c28584b1075a 0xb440838b5d0c7e 0x1c843ad838b0212 0x9c30980fd0ea6) (w 0x1bbc0f6875115de 0xce4225852a81fb 0x3f43aa410785ba 0x2bbc013810713c2))) (q (q (w 0x3163ae80c503da 0x316062801b0e0d 0x7b4062801f15dd 0x3f61f08324818b) (w 0x1d5438384fb165d 0x2784585844f05a2 0x9c07885f91336 0x3143ae8023003e)) (q (w 0x25c12382a0820f 0xf3406280f1021e 0x314c0628af5057a 0xd643374097820e) (w 0x20441ff844d1506 0x25c06280f10eba 0x2bd41e683be812f 0x3140838aef0872)))) (q (q (q (w 0x31b204bc097021f 0x15a4072811d005e 0x20a45778309050e 0x18d42d080fd014a) (w 0x81e37381ed8af2 0x1d6c12285790c52 0x1d6438387530e42 0x174061807e848f)) (q (w 0x1d54359803d022a 0x10e42638bb107ca 0x222c4148aef0702 0x1d741238811119a) (w 0x25c6388759018a 0x62c1224097820e 0xf1c47d88f908e6 0x16942be86030bfe))) (q (q (w 0x1d7c3aa82c7055a 0x1d6c4198bb10a06 0x17a43a787530e42 0x15e4314884f0c76) (w 0x9cc1878aef069a 0xb1a061c54304ea 0xe4c33385ff17a2 0x9d406185450a6a)) (q (w 0x1d4c390875b04e6 0x213c34485e90e9e 0x1d4440c8aef069a 0x1c1c083884f0c76) (w 0x1243a84097812e 0x1263a987210eb6 0x20343aa81090ea1 0x114c32280490d66))))) (q (q (q (q (w 0x1d4c390875b088e 0x1d7421c87070702 0x4560ff8750820f 0x16543af84b10642) (w 0x1acc40684c1079e 0x1d7422986450092 0xdb2024c4390702 0x211446c811d0836)) (q (w 0x191431d8755134a 0x7c1ea84530092 0x1c1c1c081070eb2 0x3743bf40498872) (w 0x41e31d845281bb 0x1d3c3ac83d10e0d 0x7c00085b6848f 0x4943f4813e85bb))) (q (q (w 0x266c44783230b86 0x1e0c01385e3032a 0x212a173c0f30256 0x1e1c3ea888f099a) (w 0x11416e82e700d6 0x1cec6088011001a 0x16435b838f00c6 0x2a8420542dd9316)) (q (w 0x1d4416e88b70f0a 0x30440078011008a 0x1adc1c780630e76 0xb765a0898b00b2) (w 0x207c23985330a7d 0x171c172875f13ce 0x112c2a4875d0a52 0x18ec3f8875d088e)))) (q (q (q (w 0x10e45ae863d0ffa 0xc961dc853c85cf 0xb9418086750ea9 0xc962d183250646) (w 0xc921accbb10ea9 0x20c31d42e785ce 0xb4c1a383b114f2 0xbc308861f0666)) (q (w 0x1c843ee836f10e2 0xb9c12284090ea6 0x2ee2041c38b098a 0x914052808311b2) (w 0x2a5c2b1408385ce 0x149c2ca846b084e 0x159434584ed0a66 0x1494257847d0716))) (q (q (w 0xb9c12282ed0ebe 0x23ea041c08305ca 0x320a169c3a30796 0xb4c222830f861e) (w 0x1d4c3ad875f1372 0x2bbc1a680c501f6 0xc9641289791052 0x1512199c3a911f1)) (q (w 0x111408783cb0186 0x3ec3a9875b0eb2 0xe4c1a688250ffa 0x1acc20181390ea2) (w 0x2bbc0628829072a 0xa1c30083328187 0x1d4c3ad82450186 0xe4c412862515de))))))) (q (q (q (q (q (q (w 0x125c41486a51052 0x9c4f0801e8187 0x1d743aa80c3021f 0x81c2a482448187) (w 0x2094312801b0e0e 0x1d4c390875b0eb2 0x278419242078eba 0x10243ae83650186)) (q (w 0x291c3aa40c3840e 0x204412280c3040f 0x16a2061cc710eba 0x71c0df81870482) (w 0x17c41c58a1716e2 0x2ec431f89030c8a 0x17e439b8751030f 0x9c00f810f0eaa))) (q (q (w 0x1d6c06186130a96 0x31407d875d0e42 0x7c0788ca88187 0x3143ae8613004e) (w 0x25a087c0c305ae 0xac406281390036 0x20a41ca86b30186 0x5dc0f84097821e)) (q (w 0x26c5e240c380c6 0x43e0d580c2818b 0xb440878483062d 0x3f600f80fc821f) (w 0x6b20dcc1b90345 0x13920d6c495091e 0xc96249848f0676 0x29dc24a855317a9)))) (q (q (q (w 0x123c0a98155029e 0x2dd458581ca868f 0x14c3718717026e 0x27b43618459008a) (w 0x31443ab83db05da 0x123c1dd82d103fe 0xb7c1cd8a770926 0xc943d0838b05b6)) (q (w 0x53c0aa8153118e 0xefc02280da8397 0xb8407980b70262 0x2bea06dc3250f42) (w 0x12144c7829b0c36 0x53c53b87930e5e 0xbb406d815302aa 0x123c1dd82d10eae))) (q (q (w 0x231c19287a10926 0x2b7c0a7815502a6 0xb440ff81cb0eba 0x29dc249848f0776) (w 0xe2c0a98155029e 0x36e1a383250f42 0x1140298c390e2d 0xeec16881ff00ea)) (q (w 0x53c53b8493091e 0x1e841c5815302aa 0x29dc06d8bd5064a 0x1d60a98155029e) (w 0x1e8429788c30ead 0x231c1cf8233004a 0x89429f86051756 0x124424a848f00ea))))) (q (q (q (q (w 0x1d60a98155029e 0x1d40d6826d0eb9 0x54c0aa814f14ee 0x54c5ea8a7680eb) (w 0x9c2a9814f02aa 0x1d418e848f092a 0x2f42cc407582aa 0x6b603a8aee81b7)) (q (w 0xb1c0f9866517a9 0x6b421c80770552 0x54c0aa814f14ee 0x1de03a884f0bd2) (w 0x1fe41548b050359 0x124c24a807705a2 0x54c0aa814f14ee 0xf841f3407580ea))) (q (q (w 0x259c073862e80ef 0x54e1f78744829f 0xe7c04d80770489 0x15e203bc153004a) (w 0x19b428541539912 0xe7c04d8cb482ab 0x6b60e08381048a 0xf9a0e0c20103a5)) (q (w 0xed429841cb93ea 0x7020e9c075035a 0x70638986bf1222 0x6b2100c4c308d5) (w 0x27cc0e042258166 0x55a0e0c70507b2 0x16041098193158e 0xa7a16dc0750382)))) (q (q (q (w 0x12fc10981931076 0xb4416d81c109c6 0x9e400381d30136 0xb8c18c837f0026) (w 0xed41f9800d06a6 0xfbc03b82251016 0x2e42003c075035a 0x8cc100419389c6)) (q (w 0x64c34c84c5029a 0x341bf801303a6 0x1c1a881ad07e6 0x2414405400780ee) (w 0xfbc1f9800709c2 0xe041c64193835a 0x64c0d680071212 0x1c0068936800f))) (q (q (w 0x18b2003c1ad07e6 0x341be81938702 0x6b41dc800707e6 0xfcc00689488383) (w 0x1e00381ad0382 0x1a006c0451291 0x2052003c1ad0172 0x6b603a83f107fa)) (q (w 0xb8a0e0c3b9184d 0x1d440841d380ea 0x84e03a88c08403 0x2712112c0750fd1) (w 0x1d440a423380ea 0x55e03a815685b7 0x25ba16fc0750a59 0x1d444042e180ea)))))) (q (q (q (q (q (w 0x4a603a812885c7 0x254a18cc075129d 0x1d44b1431d80ea 0xd1e03a8b28864b) (w 0x2dca1b7c0751675 0x1d42ba43b180ea 0xf2e03a8924876b 0x16e21e6c07517e5)) (q (w 0x1d406343cf80ea 0xf6603a880c818f 0xc421edc0751515 0x1d41c1431180ea) (w 0x1e603a80788707 0x194a1f0c07513c1 0x1c605407580ea 0x326c0d443ef8fee))) (q (q (w 0xb34165837287e3 0xb2c16483f086e7 0xdca1f9c78b07e3 0x9b43bc43738aa2) (w 0x100e0b8827887fb 0x101e16582c90fb9 0x109e16682c90651 0x10418c44418f1a)) (q (w 0xc6418984f88887 0xb6a189c3b90676 0xb82225c0670602 0xe2c1b5444d80ce) (w 0xb3416582c906d7 0x2094312842688b3 0x109e1fe8753004a 0x1e3422cc4590f16)))) (q (q (q (w 0x279c530879488d7 0xb243ee861512f2 0xff43a982cf0596 0x1e2a242c46b0772) (w 0x11ac1dc8485065a 0x19d2242c3fd0ea6 0x1d4a247c2cb0592 0x1a4a248c3fd0a82)) (q (w 0x12143c782cd0596 0x1c32249c4910ece 0x1e2c022849300ca 0x10944f889e68927) (w 0x21d417180d30f2a 0xb3c16582c90176 0x15441fe8753059a 0x12143c784910ece))) (q (q (w 0x1256249846b0f16 0x1e54257c0bd05c5 0xdcc319865713ce 0x11ac24984950e1a) (w 0x1d4c16782c90f16 0x1d9c242878f07fa 0xfe2235c48f0922 0x9844c080170bca)) (q (w 0x1d4c05d846b01de 0xb2457f448587fa 0x4ac09a86b90596 0xff43a980bb090a) (w 0x1cf40fe831e891f 0x123c3c5802500d2 0x1ae443a80450ef2 0x2ec242812b026a))))) (q (q (q (q (w 0x1e3218fc3fd0ea6 0x1e2a213c31f084e 0xc7c3c6842706d6 0xc7e16682cb0592) (w 0x11ac16682cf06e1 0xe2c01c86b886d7 0x11402c81ff0fba 0x3cc06488750e7a)) (q (w 0x151c00f878b0ece 0xb2c16480250a96 0x11ac3bc87270f22 0x11643c683fd0ea6) (w 0xc7c37a821906d6 0x11643c680bb04ba 0x1e3201cc3fd0ea6 0xb341648153017a))) (q (q (w 0x97604d83fd0ea6 0x1d9c1af83510e79 0x942a580270f16 0xb2c164809b04ba) (w 0xff43a980390e1a 0x13b443d431f88d6 0x9c16782c90776 0xff43a980250f16)) (q (w 0xdc6235854b0ece 0x186c213c1ff1789 0xdc439e80530352 0xb2c16480250f16) (w 0x1d4c3bc80390e1a 0x11ac3ca848107fa 0x25e42504371863e 0xdc41b588250432)))) (q (q (q (w 0xb3c1648795063e 0x110218fc3fd0ea6 0x18c4022862505c6 0x53c1b986930136) (w 0xe438682cd0596 0x128c12f414f863e 0x1d4c2358045126e 0x9fc56a425f87fa)) (q (w 0x8642f8825f023a 0x2c0c1b585fb0b42 0x1d4c3bc80390e1a 0x53c3c7831f07fa) (w 0x1dc15a896c84bf 0xe4386825f0136 0x53c3c783fd0ea6 0x7540a7878f183e))) (q (q (w 0xe438683f30ece 0xe41f8870c80ef 0x5e418d8aa8829f 0x53c3c580290d02) (w 0xc7c23583fd0ea6 0x1d4a03bc25d00ee 0x120c18f83fd154e 0x1c341f9846b00ee)) (q (w 0x2f44fe40778072 0x19fc3148441029f 0xb3416782190a42 0xc7c03b873d08d6) (w 0x1d4c5a383fd0ea6 0xc7c03b873d07fa 0x23fc1b182c680ef 0x186c02281f30be2))))))))) (q (q (q (q (q (q (q (q (w 0x6ac203885703d6 0x1c3416582c902ea 0x943c587790072 0x152c3b3831f004e) (w 0xff43a9846b00ee 0x186c04d842684bb 0x1cf40d4835f00a6 0x1dc012878b04ba)) (q (w 0xb2c16480390e1a 0xe61fe87530ef2 0x1de46185110d15 0x49412ec3230ce9) (w 0x97e12282ed003e 0x1de1c584b100ed 0xbd413fc33703a5 0x144072811c856b))) (q (q (w 0x131410a84dc8593 0x2f407a825e8597 0x94612802310be 0x44c354425f847a) (w 0x195411942cd8716 0xbd61d981d2859f 0x2e418fc0590261 0x1ad455f8454866f)) (q (w 0x30940268bdf06bf 0x233c01382d10b36 0xd8e022801f0a96 0x233c2a58c3b1889) (w 0xd8e0228363003e 0x21ca1b5c0f50869 0xc54272848105f6 0x7c1b582130ab6)))) (q (q (q (w 0x19d218ac0270046 0x1fa1b8c3fb05ca 0x21dc01086550276 0x2e5414b83710466) (w 0x114612804b0d6a 0xc8c011854b0e12 0x7c1b183150672 0x7c18a833b004e)) (q (w 0x1202010c363004e 0x2fc419d8c1f12f6 0x152c013801f05a2 0x861b18021008a) (w 0x2072025c42d0bc5 0x195403fcc4b00a6 0x9c00f833b11a2 0x80403f413b86c6))) (q (q (w 0x234409d823307ee 0x9c00f833b0672 0x12c4c0413b86c6 0xb440d5885702e6) (w 0x114013801f0276 0x5dc240404b8042 0x234209dc85715ba 0x26a403fc22500fe)) (q (w 0xb441b189130902 0x84025801f0276 0x8ce00b8027008a 0x239418ac0531909) (w 0xd8c489823302f2 0x84025813b05a2 0x62119c027008a 0xdc618284ab0322))))) (q (q (q (q (w 0x156c17d82f5085d 0x12044d484e500fe 0xd8c489823306e2 0x12c00f813b05a2) (w 0x8601380450042 0x234447280531895 0x5449b835105a2 0x2f405c80b3008a)) (q (w 0x12e00f80270042 0x12c309827117b9 0x8601080bd0166 0x7a44aa81f902ad) (w 0x194170404b8356 0x4ee2fa83e680ff 0xb9417f866b0489 0x49e09388e68357))) (q (q (w 0x8ce0e983831255 0x8cc16b830505bd 0x49e093847d0a46 0x8ce182864105bd) (w 0x2bbc414843f1121 0x1d7c1c5884c85af 0xb7e642826d03fe 0x46a17ac09b05c5)) (q (w 0x3f217dc0391262 0x12d42a240fd8812 0xdc615d82a286c7 0x20a21b9c1bb1051) (w 0x26ec14343f1984a 0x2bbc2d083870592 0xe1e01c85791052 0x18e402280d30095)))) (q (q (q (w 0xce418c43f3951a 0xe241b3882887fb 0x5d41ba8922880f 0x8444cf437598ce) (w 0x7d44b042118622 0xe42b3889d123e 0x66601c819883eb 0x15da213c0390ae1)) (q (w 0xe42bd442f8072 0x110601c8444887f 0x2322222c0390bf9 0xe42ff44598072) (w 0x121601c856888d7 0x24c2247c0390ad9 0xe449744918072 0x101601c84048927))) (q (q (w 0x2cb224ac03911dd 0xe45b644a18072 0x12d601c8a7a8947 0x1caa25cc0391375) (w 0xe45df44c38072 0x8a601c8228899b 0x2a7a270c039104d 0xe40cd44e38072)) (q (w 0x13e601c8c9e8337 0xa4a084c0390211 0xe41d242938072 0x13ee01c858c874b) (w 0x199a14dc0390535 0xe4038450f8072 0xf7e01c83de80e3 0x7b2143c039050d)))))) (q (q (q (q (q (w 0x7cc0f740398072 0x112c16841ed85a2 0x6ce0d9826083df 0x772225c1171055) (w 0x474140c2c70502 0x17ec2d085f11172 0x82c5d945118af2 0x18e2292ca350417)) (q (w 0x41a293c0a71156 0x84454683810fe6 0x8461108254820f 0xc62294c39f0631) (w 0x14a4293452b876e 0x14b61dc84328a53 0x7f60fe804d03b9 0x14be184834d0be9))) (q (q (w 0x1692298c0bd05c1 0x5860b085b304e6 0x2d7229ec2e30489 0x22bc44583e71612) (w 0x15ba2a2c5e90bde 0xe2c088454988fa 0x8de11b82e88223 0xf820a9c41702a5)) (q (w 0xb42158c3ef0562 0xbc27d42e993fa 0x105e1c9828687c3 0x154e3bf80e70ec9) (w 0xb42054c48f0151 0x138c2fd455b883e 0x15b604e84688ad3 0xb4204ac09503a5)))) (q (q (q (w 0x12d40a4456f910e 0x15d624786028ae3 0xfba2bbc15904a9 0x74a0d6c2e3035a) (w 0x28843c342f985f2 0x1143bf86b70002 0xfe42f283fa8003 0x163649182d08af7)) (q (w 0xfd22cac9a103a5 0x18416843f5800e 0x16a60698bc88b4b 0x1dea2d9c1350ffd) (w 0x7fc2b445b9948e 0xfe419283fa8ad3 0x1a4003812e864b 0x170e0598994800f))) (q (q (w 0x13721c3c38713e5 0x9522e3c0310066 0x69416845d9843e 0x17d64aa82d0834b) (w 0x160a0f4c1e905a1 0xab45ce4407880e 0xc5e18b82d08bf3 0xb421f9c3f305a1)) (q (w 0xe4635404b8096 0xd3409d40399606 0x2bbc31483090056 0x15e41c488990b06) (w 0x7c39687b5071a 0x1ca4297413b81fa 0x101c57788290f3e 0xf9c44c85830056))))) (q (q (q (q (w 0x18a41f485790c52 0x180414343898af2 0x18a425283090666 0xc262bc8aef1052) (w 0x289463689f70239 0xcce2bc86350b42 0x1e8a1c6c0a70bb1 0xc243dc4407948e)) (q (w 0xe2297c027094b 0x176601387bb0e66 0x111441982430a99 0x176423a82d3061e) (w 0x20a41a6882512f2 0x20a2121c02715de 0x5040f042d38726 0x7c184430f8286))) (q (q (w 0x7c4298679057e 0x18e42e54445848a 0x17f63ad84e08b97 0x83434245ff8ebe) (w 0x42c08280c6841b 0x4160538898818f 0x20e05380830ea9 0x22a2085c20b058d)) (q (w 0x10fc328420b915e 0x44c44c460188f6 0x180e01d84848227 0x181605382330489) (w 0x26fa17ac04505e9 0x224c0528c6d185a 0x13c17182450752 0x18d433c809b008a)))) (q (q (q (w 0x233442989f307a2 0xe412243a981ce 0x27cc17a83d08c23 0x1856311837c85eb) (w 0x80c13a82ad1959 0x2082101c485085e 0x7c346417f82fe 0x188e07381128c3f)) (q (w 0x22fa2adc0e70ab6 0x44c168462f8136 0x674198803a8c63 0x2e7405486090c67) (w 0xab445c83090ae6 0x13c13b827304ea 0x1fe44f985fb144a 0x188c16881ff0ad2))) (q (q (w 0x125c2ad879f0e52 0x17e2304c0e7049e 0x107c31845f984e6 0x18c6523879c8c47) (w 0x7c30f8609003e 0x321400f8a468c13 0x1152304c6090c3f 0x3f40228245035a)) (q (w 0x15a417440fd8b06 0x1dbc07e809b0232 0xc2412240fd8e46 0x18f604d804505c6) (w 0x168407e8899023a 0x1dbc1b28497119a 0x3f6304801f0eda 0x27ca320c0451161))))))) (q (q (q (q (q (q (w 0xd9424b83d10c7a 0x6740a28b9c8c7b 0x9cc15682bf0572 0x2dc417181ff0752) (w 0x19e4022809b05a2 0x27cc08985f11172 0x125c2fd885307a2 0x39c1278365003e)) (q (w 0x9120a2c0fd0c12 0x27f40a7809b0276 0x53e1e282b48277 0xdf41bd88310f76) (w 0x2bc41c08393033a 0x20a40228275173a 0x4ec168856903fe 0x22e456a82ad0556))) (q (q (w 0x125c2fd884f0be2 0x3f41278609003e 0x3f60a287b50e5a 0x125c22282f51889) (w 0x29cc07e860906ca 0xe1c3a840fd81fa 0x7c3bd86230277 0x154c3bf87810e4a)) (q (w 0x1140d641458eca 0x19040d642b587a2 0x1e0400f863c85eb 0x3f40a287650efe) (w 0x51623e888281fb 0x10541c3c41118dd 0x5141688bf10212 0x1c8c1c58a470b0e)))) (q (q (q (w 0x156a1d4c1170ede 0xb421d4c3a90aa2 0x18cc25a4445828a 0xab40a486dd0c1e) (w 0x7fc027827304ea 0x289416888b90ff2 0x30341e881130bf6 0x1e7c39487690c42)) (q (w 0x93c24b81170752 0x161c3fa84448753 0xea43ce876d0c62 0x31142a88a468753) (w 0xea464280fd0752 0x3f41d48a7301fa 0xa1c50186028753 0x13c1c883930876))) (q (q (w 0xb442b4882915de 0xd943b78723028a 0xa52143c4c5004a 0x18542e6869d0286) (w 0x11c41c083931786 0x18ec2fd8585144a 0x9d414ac84f0d12 0x13c1198245014a)) (q (w 0x27cc12082ad008a 0x51416887f907a2 0x94127828701ce 0x11e40db84d8850f) (w 0x2b542f9857d09fa 0x197c22c846b080a 0xe4c21d85f10d12 0x214c13982750722))))) (q (q (q (q (w 0x20a457785fb109e 0x125c3b787230eea 0x940894445804a 0xa56052829488b3) (w 0x11404d82e3048a 0x27cc1398275055a 0x1fe40ff8511009e 0x1114073845905a2)) (q (w 0x9412780fd050e 0x1ccc2b842878752 0x141a222c5cd0572 0x20c222cc4890916) (w 0xe4c1be837b029e 0xab402283810722 0x1444414827304ea 0x51416887f903fe))) (q (q (w 0x6745ce414f804a 0x155416881ff08f3 0x22e456a82ad0556 0x53c3dd85fb0be2) (w 0x9412780fd092e 0x1db43da872d0752 0xa1e622814f850e 0x3f423e8a330751)) (q (w 0xab402282948ab7 0x7fc288804f13e6 0x9d42ad82d10ff2 0x62c122826d04e6) (w 0x11f4143855101ce 0x14f214ac3a901fa 0x27cc022809b014e 0xad45cc453d87a2)))) (q (q (q (w 0x11ac5e8819a856b 0x289421d8393014a 0x1d84338882913e6 0x9cc13a875b0e42) (w 0xad412280e704da 0xa542c3814f0752 0x53e0a78a73050e 0x4ec61185530c45)) (q (w 0x1dfc3c087250ef6 0x4ee0a787651846 0xb8c1be809b0c6d 0x11f43c3817f008a) (w 0x93c24b82ff0316 0x105c338417f80e6 0x29424287811052 0x9141e889f3009e))) (q (q (w 0x1c9407e807302fe 0x1d9461185530efe 0x1d4207ec13b029e 0x1d9409d80fd0a7a) (w 0x164a07ec14f0efe 0x114491413b949a 0x25421b414f82ea 0xe0c23e85cf14d2)) (q (w 0x65427b8462812b 0x5640b78c8d02ae 0x5fe04a816f8b22 0x1152050c0a10dad) (w 0x291a0cdcc451712 0x1b6a143c19b0a96 0xad613b829590c2 0x226404685350a3d)))))) (q (q (q (q (q (w 0x15f4261848508d6 0x13c15686790ae6 0x9cc13a83910726 0x20a42b487f910a6) (w 0xad464243a98a96 0x1e7c39483a905a2 0x1faa0cdc19b050e 0xd7427183230c36)) (q (w 0x1dbc08b8bf103fe 0x3112143c38b0e46 0x11f414382d1028a 0x1fd4523435d8336) (w 0xd740cd814505a2 0x3646138b84882f 0x72c354839f01a6 0x11f412482450716))) (q (q (w 0x924122808301fa 0x66c23e80fd082e 0x4e40bf435d86ba 0x256c45c89a90db6) (w 0x2e4c51a85fb04ee 0xb440ff847d1052 0x5e404a417f828a 0xa0c4ad844b0272)) (q (w 0x26a40a282d1050a 0x21c07a428388fa 0xe045c98129094e 0x5bc2388a691626) (w 0x17a42f788131116 0xb4408b828315aa 0x5fc4d48383028a 0xd7407e847d0ed2)))) (q (q (q (w 0x32141ae8c4b0336 0xe040c1408786ba 0xf2c0b7c045028b 0xbfc257889707fe) (w 0x5fe19d82b107de 0x494547816f0b35 0x21c443817f0676 0x114020416f81fa)) (q (w 0x113c3778b390426 0x1914422826d0e9e 0x20a20c1c43916ba 0x2a3c1b583810046) (w 0x5bc19d81170306 0x307a011c0fd010e 0x21c011847d1466 0x2f7c523402381fa))) (q (q (w 0x5be01180878ef6 0x22e413c815912bd 0x22c432282e50516 0x234441484710cc6) (w 0xd843b2811700e6 0x1ce0b780230ef6 0xa242eb857704f1 0x26f4354864505ca)) (q (w 0x1814122882908e2 0x11f403987510492 0x1d9407e836102de 0x5fc00140738046) (w 0x5be01180fd00e6 0xf2c1c080d305e9 0xfbc17f889707fe 0x283c233417f8676))))) (q (q (q (q (w 0x29c01b80d30d52 0x1d44638817f048a 0x1cc19d802302de 0xedc2a4402381fa) (w 0x1e7c39483a880e7 0x60e5ad82d082df 0x84e244848b1091 0x8c013819b0b71)) (q (w 0x128c2da81648337 0x5962888a35096a 0xb9406984510861 0x18a4633811306ea) (w 0x16c40fa42798af2 0x67413a827302ca 0xf6c1e2844083eb 0xb941d183288507))) (q (q (w 0xe4c5e1837d0882 0x20a45ae8af10702 0x18a442786890c76 0x2a9c0cd42898af2) (w 0xa22158c0230906 0xf6c1e2850f129a 0x213c3448bc30812 0x15a416842f59052)) (q (w 0x1acc17a804500c2 0x9b4390826f04e6 0x311442786891786 0x3f40c582450562) (w 0x66c01180270906 0x120c0c580028563 0xe340ac84ac85eb 0x175c17a87510356)))) (q (q (q (w 0x1d940c58245068a 0x120c013819b0562 0xee4530419b8046 0xee405e89c68563) (w 0x10e4069852c85eb 0xb421a2caef1132 0x53e5c6811f029e 0xb4402981ff09c5)) (q (w 0x21140a7809b13fa 0x1da41c584710c8a 0x53e011876f0e46 0x10cc13584bf0c5d) (w 0x2bbc089843901a6 0x34c06c832a8227 0x2fa404984bf059a 0x220c15882450226))) (q (q (w 0x7fc2fc87f88563 0x1ca43d288b9033a 0xb3652385fb0f3e 0xb4416687f517d1) (w 0x8c07e84970562 0x53e0a7819b049e 0x81a158c26d05cd 0x8c0a7826d17de)) (q (w 0x2264069826a829f 0xf944a886b4859b 0x213c31d88290702 0x44c13c432b804a) (w 0x44e0128aef0872 0x7fc13a827302c9 0x5962fd88b90e66 0x7d62fd88b903e9)))))))) (q (q (q (q (q (q (w 0x7d40a0c1411919 0x44c1688165033a 0x22e40528bc30656 0x213c2fd82cd0d12) (w 0x8c24b82f5048a 0x53c012824f01fa 0xe041e441138336 0x213c414826f03eb)) (q (w 0x53c089802317de 0x5442dc411384da 0xa0a7c1130046 0x3f40cd814f05ea) (w 0x26c1a242798226 0xbd617f83b907f6 0x91417fc0a70599 0x5440cd82f50657))) (q (q (w 0x44c13c87510046 0x15a207ec0fd029e 0x130c2c4411380a6 0x53e08e8281061e) (w 0x8b20cdc85f05a1 0x1dbc308422d873e 0x17429842798e46 0x1ad43468279188a)) (q (w 0x7c3b6884f04de 0x45c52386208503 0xd1420f816e868b 0x1ca401c4345803e) (w 0xafc4148891148e 0x7c412867b048a 0xd7461d820686bb 0x9b400f834505a2)))) (q (q (q (w 0xcce052833286d7 0x143c1c2894d0881 0x9cc29a83230fbe 0x207c50883930962) (w 0x2d741c0834d094a 0x36c12282bf1052 0x18d442786890c76 0x209433d89790af2)) (q (w 0x16aa1bac365003e 0x10ec28c851506c6 0xb41d58425110a 0x18d44278689005e) (w 0xd8e41289790af2 0xec2c5860b0661 0x2df202bc4fb00ae 0x1fe457582ab055a))) (q (q (w 0x9bc199836300ae 0x12c41e889f3144a 0x1d6c390875912d2 0x3f4427866d0ebe) (w 0x3f41ba826d003e 0xa04262836b06ca 0x97c14382d080af 0x31143b48481022e)) (q (w 0x146a12fc0fd0d1a 0x9bc28286b50702 0x9462242818cda 0x13942768281109e) (w 0x12c412f8c1f0676 0x3f402b84810ee6 0xe2404f829484bf 0x27e61d8245148e))))) (q (q (q (q (w 0x152c414838b02dd 0xa065238c8482df 0x152c0b782d1013e 0x246c547409f84be) (w 0xa561c08a8e850f 0x97c2a58287013d 0xd14346405780ae 0x9c1ae8c3b05a2)) (q (w 0xdac622409f80ae 0x9e43b6409f813e 0x2bdc278824284bf 0x14bc2ec847504be) (w 0x36c1688245057e 0x197c412867b0aaa 0x3f402b802710a6 0x32121c09f06ca))) (q (q (w 0x91c006c9e705ca 0x25e408b875f1372 0x9c04f8243104a 0x27e13680fd00ae) (w 0x207c07d85350881 0xd341c984071786 0xd0c5ae882901ea 0x1a340b782d11876)) (q (w 0x213c344863b022e 0x102407e8057004e 0x8240b040f5813e 0x15341c5840b040a) (w 0x1f7c3b087550eb6 0x9c41289790962 0x3d416f868f04da 0x3d607e8057004e)))) (q (q (q (w 0x13c0ec810309b9 0x15343fc827304ea 0x1dcc4db856915d6 0x19b43b787230eea) (w 0x9c4128979109e 0x1cc423c40fb81fa 0x22120b0c7cb0f7e 0x130c24286ff0446)) (q (w 0x122c2be85730cd2 0x5842588aeb0fbe 0x14445788275009e 0x1fe40ff82ab055a) (w 0x93c2aa82d101f6 0x20944bc884f0cda 0x3f401385fb1172 0x40a07dc3650812))) (q (q (w 0x57426e82ab009e 0x2d943fc856915d6 0xb940c983ed05a2 0x1acc4dc854d13ce) (w 0xd9433687610eb6 0x12c43ef884f04de 0x9c41289790d1e 0x3ec622826d01fa)) (q (w 0x27c204805701ea 0x142c0df818080af 0x9cc13a82c515d2 0x1b3c372809f8962) (w 0x154a07ac2770dc2 0x1dfa07dc0d3086a 0xdf44cf804507a2 0x328c172891b0207)))))) (q (q (q (q (w 0x5be3bd882512f2 0x154c1888061183d 0x3254442418181a6 0xcec0ca877f0aa6) (w 0x1d9427284e70646 0x8265ef85790c6a 0x6044768a090239 0xe5408186b705ca)) (q (w 0x13b457485050702 0x291c3bd816f0412 0x1e1425887650902 0x15e42d0884f0cda) (w 0x3f45ef882512f2 0x8b407d410380ae 0x364379844f184e 0x19ec3b280d30aa6))) (q (q (w 0x2f7c429865f104a 0x11454d82ca81f7 0x5bc0ce858c82df 0x328c1728765010e) (w 0x1e14258849d02b2 0x474022882512f2 0x168410a878701f6 0x15c0818bdf0af2)) (q (w 0x1dbc270405781fa 0x3ee07e80570ee6 0x39c3dc87b509c1 0x40e04f87f881cf) (w 0x15c07e80e701f5 0x5be629852c81cf 0x53c168885f0bfd 0x26c08c80a704e6)))) (q (q (q (w 0x5bc1228bc304d6 0x168442786890bd2 0x3ec2fd88b90af2 0x3f402b80e701a6) (w 0x2f4084819a81cf 0x1c8c3b780250ed2 0x39c3b68415188a 0x9432e874e829f)) (q (w 0x230c31d8769115e 0x6c40a7824516ba 0x1db420a841901fa 0x30ec168414f81ce) (w 0x18840c0c7f502df 0x8262108117004a 0x1884111c8910749 0x8241228421004a))) (w 0x6c40a785510e5a 0x39c02b80fd022e 0x29f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,100953349366834642526265408),(1,117661637206080),(3,950373332574011551),(5,120410952818802),(6,108207494913634332339617807),(13,12215115830),(15,14630740083),(16,118205755318287),(17,129208119935007),(18,13893034107),(19,15704481907),(20,117661637238967),(27,986399379404021782),(28,36876480699793139380273183),(29,549489187284574227),(31,129205167022126),(32,1058466322848489614),(36,66800863092473074349948975),(37,1058448727105191982),(43,12483190815),(53,129202213765184),(54,15827522603969639751694),(55,7933045790085596438542),(56,36875927139820748323151889),(57,71032915284526946693070962),(58,8523364149784896331926),(59,554005982998093903),(60,581898015011997952938223976562),(62,62870636585529175610343564),(63,118211392823446),(65,4766908536861892264854642502131735),(67,113262180851776),(71,1277980),(73,15704932475),(74,581901641457230741620535795826),(75,119309226369078),(79,111225086578215252061036578),(80,12618257541394147573815),(84,25993897523210070901538826),(97,127005338452127),(98,15975704552955713871886),(99,8154379701225671303318),(100,118210050777247),(101,3210102802481504575502),(109,981902930159788147),(110,981870484969185307),(115,837736605262536731),(122,13577839549734522986557),(125,102262769139743),(126,15503671327),(127,968391028141899890),(129,911160745062711797883571920930),(130,549486986986250266),(131,39050514736438826785167541689037086734),(132,30226540047095399769718815),(133,1441251945980895292),(134,6899883960038326525966),(135,1040434328931033134),(136,986403772416909326),(137,36875927202881039583428639),(138,100059182407727),(141,157232243359766),(142,157232243359758),(143,157232243326990),(144,16624574865262352122691598),(145,96217939001497),(146,986405979695562867),(147,1040449721489907826),(148,986400482003206258),(157,71032915316054894205812850),(160,1360122824748253219),(162,114909367230478),(164,14905419600110310195234),(166,12148154512),(167,981886977710481435),(168,128655343706176),(169,36875595197522008932048918),(170,226506375299120),(171,12081004712),(176,50183103494211076549632043348065116204),(177,113811266068649),(178,318524568315122109749415530965671971381266),(179,842273747377660018),(183,14429904942),(191,71032915284528047613747231),(192,64986514866603485074776095),(193,127008761372718),(194,111230178406549131817918511),(195,30226060368695240247492636),(197,127008761372879),(200,1908873),(201,15705186419),(204,32342455257719094366240786),(205,12282150958),(208,10994520702001000833034),(209,10994736881380184383498),(210,102815948431406),(211,70729835076710823032373384),(212,12322780866295170981919),(213,8523328116586273234975),(214,1040449725315358862),(216,1035947773545898086),(217,837770147146203291),(220,10994750418568285085706),(221,837756400364838942),(224,986406526431477874),(225,1058472916629209118),(226,119857237409847),(227,57179973885999),(229,391858252926935062),(231,977398781112344775),(232,109412029908202684592807978),(233,14228750536),(241,896338109720951381094214139946),(244,1058448728111824942),(246,91268994965550),(247,977399330868158510),(250,8523328107237672927248),(252,102816485294234),(254,11142189240628413808657),(256,119311441690777),(257,792311850686476202317969498122),(259,113261912473654),(261,124830077305325958082519122),(262,129204361732241),(264,11437499269896189689875),(265,24696889423),(266,1053968764360220736),(269,927828394320977935),(273,4422075359350436022761675387527202),(274,118211191816345),(275,11289920813158069854226),(276,4206118886174890352650),(277,23623499840),(279,102816485367922),(280,102816619585650),(281,129208120172658),(282,100067639189619),(283,36876480731324931157344294),(286,1035930177131929702),(287,71032472517629884062892174),(290,1753174),(292,8338914727845095194738),(293,549496336056860710),(294,8634112118189757825074),(299,237501491576880),(300,15503999127),(301,113811735838766),(302,13623746630),(309,986372988977471510),(311,3375121),(319,1058462474557808840),(320,13825917050),(321,314457298850149585800023781040356846010396),(324,512550097632267270570079813660),(327,1017933926738837618),(328,13208386729563971313711),(329,1837523629186359375),(330,129207314800721),(331,111611974221965),(332,8634062633025789968498),(333,1072086300081508007805330931743),(344,986406528108871745),(346,927842140296953921),(348,4501487471584208085018),(351,1666451723256750181),(352,86864707313694),(353,986402129592967232),(356,1288079526508879883),(357,69517736151367948662472746),(358,986355394442158102),(359,7933050324479871901849),(360,1425454),(361,999497),(362,128657491681403),(363,119860592853021),(365,977397681265098894),(366,102815008677952),(367,8486430115493378007087),(368,118211392749710),(369,1040449725315334286),(371,986406528108871734),(372,127005875159086),(375,1468220762757857351),(376,1468229558850879559),(378,69823546725036847149236255),(380,1040449725651321031),(381,14943150779228225789974),(382,986406529787338927),(383,986355394442354719),(388,36876480708805286706208846),(390,1058448728716075162),(391,166029410197518),(392,1058466322848104590),(393,1058466323385409650),(394,927841581950820367),(395,15503999022),(396,120410617757896),(397,70428452365695938834120819),(398,120410617741466),(399,87421510402193),(400,57180779315248),(402,968387732626915470),(404,188022327492678),(405,986405974326042655),(406,118211594543287),(407,12175256455500821782538),(411,118208171557009),(415,675618018558533671),(416,93469830922286),(417,8634062632476034154611),(419,842273747646120104),(421,515045622755375252989404241942),(424,129205167054999),(425,113813212414094),(426,121510666289355),(427,8670902055984361103424),(428,193527872405558),(429,995409330659524750),(431,837756946227871760),(432,13825089600),(438,1504246261309063182),(439,102816619528359),(440,102815948423322),(441,837756399827681310),(444,936862535235256395),(449,1058472920589369458),(451,304561360547177340571614396430),(459,63173938059685388611739663),(462,1292646902038978582),(464,127006882013353),(466,34458186280153268995186722),(470,1058472918575866001),(472,102816619528342),(474,986406526230118514),(475,120410819158130),(476,120410953375858),(477,1062978719843836079),(478,1017933376915914866),(479,117661972979827),(480,134156258082877),(481,120410080764061),(486,8080642294766793973914),(487,6936818041063652671602),(489,7600878292668978028559),(490,1053962171786944566),(491,1040451924875534450),(492,116562259992721),(493,8523382166934332252302),(494,121508115734677),(495,20272897396211311467695984435332792330),(496,23576820701280601104318479),(498,2883601),(499,188022327492630),(500,188022327394326),(501,1540278906820018198),(503,127008090284239),(504,927843785537880142),(505,86446866914381592246206495),(506,972895730905170071),(510,1058466323049849032),(513,1058472919314014322),(514,13872465010967345463368),(515,126457662619750),(517,67077189271600),(526,1053956124741918766),(527,549482588402868250),(528,981886985562972225),(529,12765696388745191309338),(531,218255339962378),(532,1058455326389821582),(533,27716902971),(535,222653386473482),(543,224852409729034),(544,30226576990133590396829724),(545,8670956118424497504398),(546,175110733386604064026064117780165529483022374879248399),(548,65892213071112278167257114),(550,118211392954518),(552,188030649032774),(553,23623073872),(554,102264782463034),(555,7718264861),(556,24696889392),(557,23622967369),(558,13208904686951492796474),(559,1035907087320219696),(560,12765628834750780792858),(562,6936831699963000833059737747865610),(564,549482588402868246),(565,1837523629186318408),(566,134155586912370),(567,3375184),(568,2883664),(571,194620672491619),(573,194621209395299),(574,129208120270962),(575,15705358563),(576,15436898419),(577,15705333875),(583,216056316706826),(584,1824007879146070043),(585,2140029502325308669962),(586,255045873156951779398740230154),(588,128657491673211),(591,2398346971950243561486),(592,1841990941372817435),(593,50180385232885341968731617219062284306),(596,134154512908402),(601,1657451112078770224),(602,14942074387581001416719),(604,14351814606019314769930),(605,134705409581170),(606,102816619479154),(607,124808731189362),(608,16443416690),(611,6973711533054328791094),(612,134704335839346),(614,1837523629790265373),(617,134704537428083),(618,188030649950295),(622,549497984988561450),(624,67077860548708),(625,1072086299564922611997169934350),(633,65289816489413132611166344),(636,15090724700481619468302),(637,23575750736072334194630666),(646,12214992912),(657,124259244089458),(658,819734305206444092),(659,3210102802481504575514),(660,542278795339976580317139165210),(661,986405429940125810),(662,990912328974418034),(664,118211393020046),(668,819754099772031030),(669,120411020517490),(671,1099002568590942322),(672,12550856818),(674,1445775887244648470),(678,1612351895698726950),(682,1053956124741918895),(684,851283145856974962),(688,409871548636438542),(690,7248609359),(691,3473530),(692,36875927139820748323151886),(693,846779546565165170),(694,4501361368595416997913),(695,15503843374),(697,14315123789751604543522),(698,179772432990218),(700,3506298),(701,981902929555538035),(702,15089887040847405711394),(703,3449143),(704,124257364779122),(705,67072289849358),(710,1053944578527313966),(711,3318031),(714,968390482211733654),(715,4501469454986473979918),(716,981902930159517811),(720,3514655),(721,990912328974811250),(722,113809185431598),(723,14647165183078376472610),(724,5719040165230378672170),(726,14610375311811408511034),(727,842273197487636595),(729,118208171581585),(731,128657491189824),(732,13825425472),(735,3350827),(736,1734183115005848895502),(737,118211594543257),(739,549497984988176395),(740,134702389682291),(741,57494912166266088324436146942078345242),(743,1058473471284396146),(745,517946946456313882),(747,3547447),(749,202324166148144),(750,8744810645413869043827),(751,102816619348082),(752,5302206478),(753,842273197286178931),(754,119861331779699),(755,113812741693455),(757,1771099121151404851214),(758,120409074057373),(760,3547457),(762,842268248410013742),(763,14757949264401084923962),(764,411078048925841832549705899292620541476898),(765,3539066),(766,819722210041978934),(767,1035927978041557046),(768,4206335084794386464778),(777,837769594504372278),(779,3481935),(780,3514703),(782,7018179236681074962464446951866442),(783,119860593344627),(786,3449175),(787,1058466322915647630),(788,3514711),(790,15704416336),(792,119860592853082),(794,3514715),(796,1288077325875011610),(801,1058459725644046478),(803,3252579),(804,8338910223695779127410),(805,3285347),(806,2883805),(810,14430052505),(811,3481959),(812,1589895470011703334),(814,1540278906819895327),(815,3416427),(816,3481963),(817,5302173710),(821,549486987993079839),(825,886435798775101724901966872623),(826,5302206534),(829,3449203),(830,1058470171944542378),(832,127008090284215),(833,6979715089),(835,963872583026606138),(837,7785480272),(839,126456051843137),(842,36876480731300742438445082),(844,113811266068646),(845,8486322015906839584791),(847,120410953392282),(851,19260997711),(852,43982545698838),(856,15638143153),(870,963870386419859479),(878,411078048925814595148352666896638757109794),(883,103371201177208933120139334),(892,7600896314770914394139),(893,569514684466311558502000484394),(895,13429720619805338624043),(898,100066162573342),(911,8375664079363223412878),(928,129206509478058),(929,1058472920723611790),(931,50581897445424),(933,113261912137782),(984,1053962171786944577),(998,986375740105891990),(1005,932341891298746414),(1008,1053944579600900161),(1013,183623744045070),(1016,3383655),(1017,3383583),(1018,4538254862241199677471),(1020,67074571862063),(1021,129206576603341),(1024,114363101986887),(1026,2892063),(1028,113260301525022),(1031,128655343706167),(1033,3383599),(1038,86871619674142),(1039,25233883239),(1042,3440762),(1044,999504),(1047,86871082934302),(1050,517972787932479526),(1051,1040455772629704902),(1053,124807254859944),(1054,2398346971951317467150),(1056,113254932553775),(1057,1058466873409683663),(1058,3547423),(1059,128655075131457),(1060,202317388120143),(1062,67077122162736),(1063,3383418),(1065,3407994),(1067,1058448728514674830),(1069,91277847448039477437923375),(1071,12282355862),(1074,127007553347743),(1077,100617260548135),(1079,11142315338119512449038),(1081,127558852591791),(1082,968374535870169230),(1084,486445391182086192),(1086,1771099123350428139534),(1087,2629947),(1089,127008761110703),(1093,3514721),(1094,2629712),(1095,24181431311148993462222862),(1100,67072289882134),(1101,120410416455834),(1102,3481903),(1103,2398346971951317434382),(1104,932356186829086879),(1105,481918149437308975),(1106,15503999119),(1108,103371644007166290231484498),(1110,391851652568793110),(1111,3383639),(1112,43982545698830),(1116,3547439),(1118,549472143847866394),(1121,56630687973455),(1127,986391133402873998),(1128,927828388952268815),(1129,1062978718233223343),(1130,932341340804694166),(1132,3383631),(1133,1098999260659589167),(1134,8670992143371077992590),(1135,3416411),(1136,8634058125027579388063),(1138,12215107614),(1139,15705260155),(1140,8486340029205837258813),(1142,196819494158374),(1144,100615985537169),(1145,8633787858466026315806),(1146,116560246309013),(1150,8486340030308973068315),(1151,2914918868503522131982),(1152,27716903019),(1153,3481969),(1155,127007553347726),(1157,1657451120534847536),(1158,1053962723422486682),(1159,7933032288087505485960),(1163,119861197004915),(1165,1712250),(1166,113810661818490),(1171,783705508187480124),(1174,3800421136337515970574),(1179,1058466322848465038),(1182,202317052108817),(1183,15704965226),(1184,13208386729563971575887),(1188,1053962173465280654),(1189,10603651102),(1192,127007553347729),(1199,11142761248908380553254),(1200,549465545972727846),(1202,986391134678106271),(1205,96218006151321),(1206,1058466323049865370),(1208,120409073991837),(1210,972895730905194646),(1211,108207347285611608764243998),(1212,3449191),(1214,11812593834),(1215,118211594346646),(1216,14430126247),(1217,1657384041802375185),(1219,936862535503962271),(1220,114363102478503),(1222,128655411290235),(1225,11141300249),(1229,129207314784410),(1231,1058466322915647686),(1232,118211594494102),(1233,6715263390866586460175),(1234,7600878300365559554063),(1236,129207784661197),(1239,481920898216362013),(1244,8634112154473641828406),(1246,47834125090838),(1248,1053962173465026702),(1252,1058449279075868826),(1253,193528677974096),(1255,8634058125026035843231),(1257,129207784562893),(1258,936862535235395729),(1259,43985767317574),(1265,113809050566672),(1267,196819494387782),(1269,517972787932512298),(1271,1360166255457517582),(1276,990912328102273183),(1277,109413152407694),(1279,936862535235526815),(1282,3652689537967054798858),(1284,3288653839),(1288,13960339658),(1289,486445939662864454),(1290,121508585685146),(1294,6979977264),(1295,127558852731055),(1297,986391685037899935),(1301,15571149026),(1306,67074571862064),(1309,6979706897),(1314,549957784213780339210772401837230210220066),(1315,999503),(1319,8670987648019868377263),(1323,130305953980587),(1325,14564376781),(1326,96768432914478),(1330,118761685434439),(1332,127008761258150),(1335,12282282143),(1336,15503646879),(1339,98967590600768),(1340,23623073871),(1342,118760611717268),(1343,1040428282691272873),(1344,1288079523287638030),(1347,1062970472500002995),(1350,1288077325875011598),(1351,129207314809039),(1352,120409073909919),(1353,113810125045910),(1371,118761685827751),(1372,1035945575864393792),(1375,10671562897),(1379,129207784399021),(1380,129207784300717),(1384,118209782366383),(1394,96768768680081),(1397,1657384043412987951),(1399,999516),(1401,1058466322848006215),(1403,13355929156955920621615),(1406,128104850071694),(1411,130307833036971),(1413,102815075917981),(1416,1771099123350428106766),(1418,12282355871),(1421,128658296356969),(1423,129205167063215),(1424,122105197364106410368237602),(1427,124806650757288),(1438,129206173704365),(1439,127558852731046),(1440,1499279),(1442,120410617364555),(1445,14429905062),(1447,1842027226867269666),(1448,102816485359770),(1451,8486430115490425069607),(1454,2883676),(1456,128655343706227),(1458,8633913996085943459883),(1464,175926223011887),(1474,100066027642908),(1476,15503646873),(1477,2351183),(1478,43433863667734),(1480,113811198918822),(1481,13825605713),(1483,842269349196734606),(1484,12215058497),(1485,1245239),(1489,227054990180374),(1491,1012665177679282908346349535261),(1496,2883663),(1497,100065222336528),(1498,927820692370874383),(1500,3375183),(1504,1058456975590146147),(1505,3080293),(1506,15975704609030874193934),(1507,1058467422225785007),(1508,4501523500381562552346),(1513,113261912113217),(1516,851230361647308827),(1517,119857237172288),(1521,108203104088588605979025455),(1524,1053955574985613390),(1526,1053944577990287390),(1527,1053944579600900150),(1528,7600896314764337471503),(1532,981886985562972214),(1533,15435898944),(1537,1053968769125146726),(1539,43435675738143),(1540,6973639411135840378894),(1542,981897980947685454),(1544,9664077871),(1549,463918595744325706),(1551,8670987648569691291822),(1553,119859250683968),(1554,927843786075037774),(1555,120410617389210),(1559,12482723895),(1565,14429905071),(1569,12215058496),(1570,12483739706),(1572,3539024),(1573,113259898847297),(1574,5313130711024602046502),(1588,26297162157915291007500302),(1591,2951834876848101343246),(1592,1491096),(1602,13825917006),(1606,1360122824748253222),(1608,23623073809),(1611,127007485976746),(1617,1612415117013073984),(1619,119311039037584),(1623,37176867295617647982624782),(1624,157240296464410)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11fc26284270b59 0x35c06a80bd0492 0xee41da8c270de2 0x35639180d30812) (w 0xe2c33181191379 0x1da4116c2ed0413 0x3541228773004a 0x3f402b80e7029e)) (q (w 0x2f41da40d5988a 0x20f408c85448487 0x1be2123c0d3058e 0x8b608b88fd045a) (w 0x17841c581190395 0xb4410282468397 0x9cc13a82b50292 0x72c3cf8729085e))) (q (q (w 0x309c21a839f0646 0x90c122822d089e 0xa1406f80e301a6 0x15c07e80250516) (w 0x37e06a814f01ce 0x22bc31d826d06b1 0xcec42340e39152 0x14b41cf824501c6)) (q (w 0x2e142278c27086a 0x3542a780d901be 0x45c06980e7029e 0x42206ac05701fa) (w 0x1dbc08b8bf1070e 0x66c3b4838b0e46 0x9413b86d50162 0x3ec06a8c450eda)))) (q (q (q (w 0x11e023820281bf 0x291c3d1879f09c1 0x42602b80fd01cf 0x86426f83c11179) (w 0xe7c26084a908da 0xb9417b832903a6 0xe043fd8a1106fa 0x9145ae84710872)) (q (w 0x18a4427863b0a62 0x26c170414f8af2 0x168408e80451132 0x13840b2419b8af2) (w 0x29410c8bc30572 0xb440cd8245077a 0x93c0a7847f0aaa 0x11442786891132))) (q (q (w 0x4242bc85a1023a 0x35407e805701be 0x11142458aea829f 0xaac156827502c2) (w 0xb420b0c7f903fe 0x66c0844165889a 0x18e42ff410981aa 0x15c084819b848a)) (q (w 0x53c2bc85a101aa 0x604606410981fa 0x88c122414f804a 0x6c40128c0d029e) (w 0x42421085510e5a 0x37e02b80fd01be 0xcb2084c3b912fd 0x26c084414f8772))))) (q (q (q (q (w 0x135418c41819132 0x18a419d8041126e 0x72e12280450af2 0x72c2aa816105a1) (w 0x60412280a501ce 0x19b42d088b9023a 0x213c2bc85fb1132 0x15c07e80fb049e)) (q (w 0x1a6a073c0df01aa 0xac412286390bfa 0x168402b80df022e 0x3f407388990af2) (w 0xb9412e40e781aa 0x2f44d083fb0632 0x3ee01287690772 0x134423d864b0bed))) (q (q (w 0x23fc2ce897908ba 0x2944564161823a 0x1c8c26285ad084e 0x132c33a4181848a) (w 0x6043ba81cb8aca 0xbb4258816100a2 0x1dcc3b480fb048a 0x165207dc0250812)) (q (w 0x2f407f865507fa 0x30ec16887f51896 0x4720b0c0250772 0xad416841819716) (w 0x80e0128181195e 0xb445c58cb110bd 0x9415a420580a6 0x17a404f82c68447)))) (q (q (q (w 0x8b62cf87f31206 0x65c5b8887f0519 0x17440a48227055a 0x8b408d80a5096a) (w 0xb440ff827304ea 0x1e8c3cf87290446 0x5841228203040a 0x3ec2a78025049e)) (q (w 0x14cc1c5868a82c3 0x945f4847f0a7e 0x9141c583a48407 0x2fa458d87330406) (w 0x3ec2a781611806 0x39c01280d501fa 0x44207dc0df00ae 0x5c46e41618772))) (q (q (w 0x26c4d083fb0632 0xb445dc87f30236 0x9240b0804500a6 0x2e2c08d41618772) (w 0xd940b082450106 0x15c06f80fb01aa 0x19c5798c688107 0x210c1cf8caf05a2)) (q (w 0xfac0228af282c3 0x1934421839f02c2 0x1fcc31d859d0c4a 0x11c20b0cc450236) (w 0x1e41ec4203852a 0x11402386270d66 0x19142f88845023a 0x1d3c3ad87210406)))))) (q (q (q (q (q (w 0x32140b080a7014a 0x35404182b1048a 0x15c06f80fb01ce 0x39c07d87e1022e) (w 0x16e02d82d0808f 0x14c2041c2f304fd 0x25d40e940d580ce 0x34c01b40df8402)) (q (w 0x15c27040e78236 0x3f407dc7850f02 0x8220b0c0471846 0x7043bd82451572) (w 0x1d9406980d90de6 0x11cc1728ca281b3 0x30ec04d824907f6 0x21143f882d10236))) (q (q (w 0x444322863b11a2 0x36408b83b91762 0x3f43bd805702c2 0xd841d28245008e) (w 0x1d9439280570ef6 0x36602380fd0f0a 0x1d4203cc06b00f1 0x914001839f0a4e)) (q (w 0xf641ad85a31086 0x189c06982e500f2 0x45c19d8311126e 0x11c02b80d900d6) (w 0x1e04270405782c2 0x54407d40798f0a 0x11e07e804700ae 0xb944f380611781)))) (q (q (q (w 0x138a02bc37706f6 0x2cfa030c8b9061e 0xecc17c40d982f2 0x20a207dc3f707f2) (w 0x3f60d585830bce 0xcec101880501cd 0x3ee10080fa81cf 0xdfa08bca5b0705)) (q (w 0x51c300415193f6 0xf641cc852a828f 0x80c31d87f100ae 0x10e408340578676) (w 0x15d41774107873e 0x6620b0c0a70146 0x15fc12a8221043a 0x8ec11441ab904a))) (q (q (w 0xae015815f04aa 0x14408e80330fd5 0x8041fa80de8067 0x148c028c1d305e6) (w 0xac08f40df93a6 0xae42285d70236 0x47e02a848f0b15 0xcec00380690885)) (q (w 0x1ad41ca8686800f 0x8161c088648383 0xdca104c1950b51 0x196412442219012) (w 0xf5c23f42239762 0x8fc4c342278492 0xb42114c33b00d2 0x2024414422d930e))))) (q (q (q (q (w 0xe7c5a284dc847f 0x90e412867b0a42 0xb420bdc1d502f5 0x19c168417382e6) (w 0x5de0bb82d080cf 0xb420b4c16905a1 0x18c168424790e6 0x7ae0f582d080c7)) (q (w 0xb420d7c1d5035d 0x5d416841f183e2 0x79e0f382d082eb 0xb42034c06905a1) (w 0x5ac16841e583ca 0x83e10782d082d7 0xb42124c8a105a1 0x1c7c168425d91a6))) (q (q (w 0x9e647082d084bf 0xb4213fca7f05a1 0x25f4168428592d6 0xa2e52782d0850f) (w 0xb42146c85705a1 0x2354168429595a2 0xb1e58a82d0856b 0xb42170c9ff05a1)) (q (w 0x7541cb42ef95fa 0xbe644182d085e7 0xb42187cb9105a1 0x75460f4331972e) (w 0xd161e782d08667 0xb421adcbc705a1 0x2724168435d943e 0xc3618682d086c7)))) (q (q (q (w 0xb421b5cac905a1 0x2c7c16843738776 0xe0e64b82d086eb 0xb4217ec2fd05a1) (w 0x58c16841238246 0xb0e16182d082c7 0xb421c2c1d5124d 0x2b94168435786ae)) (q (w 0xe2621482d0870f 0xb420b3c16705a1 0x7540d3438d939e 0x75634c82d0834f) (w 0xb421a8c35105a1 0x1d41684397875a 0x30e06182d080eb 0xb42064c0c905a1))) (q (q (w 0x5441684007800e 0x83610682d082a3 0xb4206ac0d505a1 0x11c47242298452) (w 0x5c0ea42d1849e 0x8b4124800700f6 0x274c19d83330452 0xb9447640078902)) (q (w 0x1f6c4ea815f0453 0xe041ca81f30d6e 0x139c27685050a0e 0x4cc621422d8962) (w 0x47c2cb424986ae 0x3a406e8249127a 0x8b40ca8bc901d6 0x10ac412866d12f2))))))) (q (q (q (q (q (q (w 0x1d9439287850efe 0x12041688047049e 0x1c136801f06ca 0x9b4043400785a2) (w 0x308c2704007800e 0x3763c287810586 0x308c02b8a3b0d6d 0x374258878109c2)) (q (w 0x37616880070f0a 0xc6417288af08a1 0x80c02089370c76 0x9b406e40e98676) (w 0x88c504806e81bb 0x1adc3be86830772 0x308c0558abf074a 0x12c41388a470dae))) (q (q (w 0x1c943c283610ef6 0x23a037c24f0eca 0x9b403740eb855e 0x1e168800701ba) (w 0x142037c2a91469 0x5640f8405181fe 0x1234243851c81bb 0x10d40228106823f)) (q (w 0x41e19d831112da 0x1c2a111c3010449 0x2e403a422d8586 0xc243bf40758e16) (w 0x9c609982848493 0x8aa142c26d0b71 0x80c12443578b66 0xe663c085b9148e)))) (q (q (q (w 0x13a21d1cbdb15dd 0x13d44cd83390412 0xe8c63880af01f6 0x18ec1cc824506ae) (w 0x252c24b824f0856 0x30bc2a580070046 0x11f418b40af84da 0xce605780070413)) (q (w 0x140c5a7819703b5 0x254202846b02b2 0x10f434488b90266 0xb4c1d18aef0876) (w 0x1dfc414884f0bf6 0x1c9419989d31846 0x70c19c847d0f02 0x31c400380af0046))) (q (q (w 0x2ed44f74095849e 0x564055812f026e 0x1ac45c81d314d2 0x308c32280731352) (w 0x2543bd85b91762 0x70c19c847d18e2 0x2bc12780070046 0x28aa003c26d185e)) (q (w 0x141a011c47d0322 0x3ac2e9407383fe 0x26c15a80d301de 0xb0c2c6815904aa) (w 0x1c5b085fb0bae 0xad204ac069043e 0x25245e480d3002a 0x1a404a838d032a))))) (q (q (q (q (w 0x18b204ac00716c2 0x291c3d240af86c2 0x2d8404a828481d7 0x25661782d1000e) (w 0x10e4280806f0ac5 0x171c016846106da 0x14741d7853307be 0x15e431a86190a42)) (q (w 0x13b40e888250cf6 0x197c19384d709e2 0x744394402d90a6 0x2bda037c1430e5a) (w 0x854339885b09fe 0x9b412787850f0e 0x214c32f8095185e 0x17ec45c882512f2))) (q (q (w 0x5020cbc00716c2 0x17c14142858286 0xc241a681010492 0x2bbc12288290456) (w 0x18ec24b83650316 0x120c2dc82d3109e 0x19ec08f82d1032e 0x228c5b08695104a)) (q (w 0x30bc10f80070f0e 0x4cc0964101812a 0x21bc5cc8b85008a 0xabc2fd88b903fe) (w 0x1a54069824f0ff2 0x254080824f127e 0x30bc168800716c2 0xe3c267836c812b)))) (q (q (q (w 0x4060fe8983009a 0x203c04a826d00f1 0x1d42dc411f800e 0x28203ac047023e) (w 0xb841d182e504e2 0x20a42dc8381045a 0x15e43148075048a 0x1d6168826d008e)) (q (w 0x93c1ab82270745 0x15e444582d1012a 0xf1c20240a1800e 0xb9426d832909fa) (w 0x17c1bd837d0646 0x2d7411583810722 0x28412288290b72 0x2543c3819d05a6))) (q (q (w 0x222c31482d1185e 0x197c42786890af2 0x9b4003807510a6 0x28d2003c007101e) (w 0x96c33681f3013e 0x1c5438481bb0856 0x1c1c38c870b0e06 0x6a02fc047000e)) (q (w 0x1c02f8075858e 0x1074383405f898a 0xb8204ac047000e 0x12c424d82e50326) (w 0x25e4003875f1372 0x17c04a8b61104a 0x138202fc05f083a 0x1c1c38c8715004a)))))) (q (q (q (q (q (w 0x1d402f8047000e 0x1c00d405f800e 0x207405882e880eb 0x11c00387070e16) (w 0x2dc174409580be 0x17e02f809500ea 0x1fe404ac66d013d 0x1d6c39086130856)) (q (w 0x286003874f0ea2 0x2563fc884f0129 0x17c02b8a3b0d65 0x2545fc80070962) (w 0x1c843ad875f0142 0x131402f80070ea2 0x1c2c04a871880af 0x28602387030e2a))) (q (q (w 0x2dc18f88f101f1 0x47e3c2893d0d6e 0x912096c0db0005 0x2dc03f80e981d2) (w 0x131402b80250142 0x3d41c2419380be 0x64c07c88f10266 0x19b4549812f0006)) (q (w 0x28405b807f109e 0x15c012805f098a 0x131402f80a100ca 0x17fa02bc057004a) (w 0x9bc02a802f13d6 0x22e40a4886f0b1e 0x17ec0ae82ab055a 0x1fe40ff8961109e)))) (q (q (q (w 0x2d943af8bef0ec2 0x1d443a787210eb6 0x17c0238365000e 0xf140e7405580ae) (w 0x4e42358019019e 0xb4c00e80b1121e 0x21bc2778045105e 0x1cc375857d02b2)) (q (w 0x9d44b0866d1172 0x26bc15582ad103a 0x213c2fd84b1109a 0x1c640ff87f9033a) (w 0x1c0c38a871b0e16 0x15c02f80470e12 0x1f2a032c055004a 0x213c33687c30206))) (q (q (w 0x1fe2fd88b9050a 0x153407781590365 0x15c3c38785025a 0x2a4c012882512f2) (w 0x2622050c055016e 0xcb4537842d1236 0x2dc549802501b6 0x115455f81c081df)) (q (w 0x8644358c8c825b 0x4b40aec19d0572 0x22e402b807f01de 0x34c02f80250bf6) (w 0x28402a80b71526 0x53c08f40a180ca 0x17c427866d0006 0x28402a8065004a))))) (q (q (q (q (w 0x213c137835e8007 0x1fc2fd88b902ba 0x2dc54980d3016e 0x15c02f80650006) (w 0x1bfa001c055004a 0x150c039840b069e 0x194433484770a3a 0x19ec36e857d04fa)) (q (w 0xab413a866d1172 0x213c2fd88250556 0x13140e181ff0ff2 0x1c0c38a8707004a) (w 0x1c2c003805f092e 0x15602380030e12 0x17ec3fc88b90bf1 0x1c54381849703fe))) (q (q (w 0x1c6c0ce8707004a 0x17c384870b00aa 0x1560238003000e 0x814414405780ea) (w 0xc02a8057004a 0xc02382208007 0x5bc1d28244804b 0x1c3c0e1838b0e32)) (q (w 0x11c38387090e06 0x1560128003000e 0x287202bc0470e15 0xc387838b0962) (w 0x11c0e181ff0e32 0x9602a802500ae 0x943878bed148d 0x21a012c0470006)))) (q (q (q (w 0x184c10340478006 0xb1c02ac003000e 0x153404f4057804a 0x20944bc87f9080e) (w 0x7fc427866d08b2 0x5642fd88b9050a 0xc53880bb04c2 0x15c023802500aa)) (q (w 0x2f143228bb080bf 0x17c612802100cb 0xc02b804703fe 0x15e02a80250176) (w 0xfc46258abf1725 0x11e02380250006 0x20a412280770479 0x29c402b80470716))) (q (q (w 0x2f12023c055004a 0x2ec02280591822 0x15e03a802480ab 0x16602b82c70049) (w 0xb7a02fca471895 0x1c3a882e717f2 0x42461140738006 0x424336811e80eb)) (q (w 0x1d605d8075109e 0x17a03fc0bb0211 0x21d409780f90266 0x2ec00185fb00aa) (w 0x71a02ac059004a 0x21e1c5805f8962 0x1540018c0d0362 0x11c039807500fe)))))))) (q (q (q (q (q (q (q (w 0x1d7a02ac059004a 0x1c843aa874b074a 0x11c00180070e9e 0x1e12003c055048a) (w 0x1c943bd8361074a 0x71a039c0030eca 0x1e8c2588abf1726 0x17c3b940759896)) (q (w 0x23a43e680f480ff 0x18fc2f8890316e2 0x11c40d8854f0c8a 0xe2c03f8087148e) (w 0x11c05b807300ea 0x154122800300b2 0x92001c025000e 0xe001805714e2))) (q (q (w 0xa003c4490efd 0x15943bd402584f6 0x13ac276833b17f6 0xc01f848106e6) (w 0x55202ac079008f 0x127449b87f106c2 0x11ec0ac801703e6 0x191c25881f114ba)) (q (w 0x10242d6878500d6 0x94001803f098a 0x1faa023c04700aa 0xbb446c82450042) (w 0x12c44248a130cda 0xc8c19d828117a6 0x12041b984ed09d6 0x1a3c0018047007e)))) (q (q (q (w 0x19c0a84055808e 0x3214001803f0676 0x166258856480af 0xc8c1588c1b0489) (w 0x1641c584ed04ba 0x11c02b868f0006 0xd441d8404780aa 0x11c001848106d6)) (q (w 0x59c118855880ab 0xfc02380550ad6 0x246c1bb40478006 0xb2c651832305ca) (w 0x159c32b8787042a 0x7cc0b14055804e 0xaa415b8a3502ae 0x158a02bc003034a))) (q (q (w 0xc15085c90c9a 0x18ec44d85dd00ae 0x15e0018027109e 0x16617e82231731) (w 0x29413783e113d5 0x2264390875f0ec2 0x9144728639023a 0x213c02b80d300b2)) (q (w 0x21140ca805506ca 0x15e02380270bf6 0x29e41b484f90999 0x1dec3798ca308b6) (w 0x1e0438582150596 0x2114427863b0e4a 0x9c2b386570bf6 0x16419183c280b3))))) (q (q (q (q (w 0xc01380eb0596 0x309c52b8a8680e7 0xaf41e185ed089e 0x10d203ac00301e2) (w 0x90c1918219142a 0x26e203fc00309ba 0x1fe013807f04da 0x1d5438782511131)) (q (w 0x159c32b854d148e 0x9c03f80d30d1e 0x15c0758073032a 0x15e0ca8047004e) (w 0x1acc2a685a501b9 0x9b4137875f0ec2 0x47403686b680e7 0x7ac02285a503e6))) (q (q (w 0x1e142a6815903e2 0x23c03987870e16 0x159c32b884f0af2 0x1b601385fb108a) (w 0x13340de85bf0341 0x12c453c84b30a0a 0x164379803305a6 0x1c2c3c2877b06c2)) (q (w 0x213c336863b0f02 0x159c30b85fb108a 0x2f4a02cc025004e 0x3ac02c8073948e) (w 0x9c02b897100da 0xa02bc003008e 0xadc0014059845e 0xfe01f800280ff)))) (q (q (q (w 0xa043c0f10005 0xa74001408f81e6 0x2ee07680028143 0xa06ec29f0005) (w 0xa9400140ed8546 0x3c6150800281df 0xa079c2bd0005 0x940d140f5854e)) (q (w 0x426118800281f3 0xa08fc1a50005 0x974001412d8576 0x54612f8002829f) (w 0x124a0aac4c70005 0x288c0014159804a 0x59e145800282bb 0xa0b7c28d0005))) (q (q (w 0x25c400141938bea 0x6761a38002832f 0xa0d0c36f0005 0xec400141a3897a) (w 0x6c65a88002834b 0xa0d9c5810005 0xd1400141bb8662 0x7061ad8002837b)) (q (w 0xa0e7c3630005 0x27e400141eb861a 0x856548800283fb 0xa10fc3730005) (w 0x7a4001422186ea 0x89e2a0800283d3 0xa116c5ed0005 0x2b1c001422f9076)))))) (q (q (q (q (q (w 0x8f62ef80028463 0xa121c5e30005 0x16bc001410d821a 0x96e4c68002849f) (w 0xa12ec3890005 0xa4001425f8c92 0x9861a880028053 0xa138c3970005)) (q (w 0x2c2c00141f983f2 0x9f64b2800284f7 0x6e20c3c025030d 0x32400141b9804a) (w 0x43e08780028193 0xa141c2dd0005 0xf0c001428b919e 0x12e0258002851b))) (q (q (w 0xa14ec3710005 0x94015400387e6 0x96012802c8057 0xd82016c34102ad) (w 0x6d40db8509146a 0x6d6427866d09e2 0x22c04689b90a41 0x562045c0270146)) (q (w 0x64c016408d836a 0x34c022815983f2 0x158a0dac639151a 0x226c6138b070992) (w 0x21c079822d089e 0x14fc2ab852c810f 0x91417f85fe845b 0xa3c0cd429f845a)))) (q (q (q (w 0x11fc14f80d30142 0x15c47285fb108a 0x13cc05f419b808e 0xb6417b801905b6) (w 0x83c0c68129027a 0x58c0b4889b045a 0x24c0ab80a100ce 0x11fc043819b04b6)) (q (w 0x21e08f8057008e 0x2fe14780a10531 0x91410382ff11c9 0x11c4105863a82c7) (w 0x66e1078386831b 0xe7c0cd8b930319 0x24c0ab80a1121a 0x91408f816304b6))) (q (q (w 0x11fc02b8087017e 0x7bc29d4087808e 0x6d42ff40bf8a46 0x58e2fd884511ca) (w 0x33c36686a90e09 0xe0465380d3027a 0xd4c1be81930376 0x2400b8013005a)) (q (w 0x58c12d830f00ce 0x11fc0cb80bf048a 0x260438057008e 0x26040f840138502) (w 0x21c02b83b90016 0x1fcc5dc8c848017 0xbb40e5402d8c72 0x1d7c3aa87610962))))) (q (q (q (q (w 0x2ae44eb4057848a 0x9b4191877b06c2 0xb405380d3006e 0x2c122805711ca) (w 0x2600480470026 0x101a005c0d50051 0xe7c10c852108ea 0x19ec1a1890d052a)) (q (w 0x226411f4013904a 0x34c05082630136 0x89c0b980eb0026 0x4e00480470016) (w 0xb601381090125 0x4c0b98b4103e1 0x260238009005a 0x87a009c8a90489))) (q (q (w 0x1204016c1cf0aba 0x19c4e081d4806f 0x912023c009006e 0x15e431483010dce) (w 0x7944a482e5003e 0x11e0048037008e 0x11c07680f300d9 0x1cc0f14037806e)) (q (w 0x7c2b3866101d6 0x2adc2f28980808f 0x6540234057802e 0xdc023c48102ce) (w 0x13ea01bc2430012 0x108c44c802f0146 0x1bcc5ec8c911502 0x1dfc392870b17b6)))) (q (q (q (w 0x18ec2fd88450ea2 0xbe2bc8635109e 0x9b43ac815515dd 0x17fa017c0f3005e) (w 0xb9418082450cd6 0x1264033894911ca 0xdc036c009007e 0x4b40b4815680e7)) (q (w 0x1cc0fc80ed061e 0x9b40aa875880e7 0x3cc0178a7917b6 0x2eca017c84f0c76) (w 0x6f403c826f0336 0xdc004884f005e 0x1e601f800911ce 0x1ac5c9888d0215))) (q (q (w 0x1264154804b00b6 0x3b40048073005e 0x1e7a017c03700f2 0x3408e40378426) (w 0x2114383875f1372 0x9b42b386570bf6 0xfc050809301a6 0xbc0ca800900aa)) (q (w 0x2702006c06d007e 0x12e143830f03ce 0x3418780671239 0x158c06386cc80db) (w 0x8c427b84bb02ca 0x3cc06e805902ae 0x11404d81e901ee 0x1d04069811d0236))))))) (q (q (q (q (q (q (w 0xdf41c0846e80e7 0x1fcc1878067002e 0x5c03988e4802f 0xbc036801f001a) (w 0x34004804b0012 0x340048046801b 0x11402b81f0802f 0x21142e5811d048a)) (q (w 0x7c2bc86350bf6 0x59c00b80d311ca 0x24017800d0902 0x11e0068280802f) (w 0x260411784bf01b9 0x114122816f03d2 0xe01f811d0006 0x9b45ed8a790ef5))) (q (q (w 0x70419e404b81e6 0x242c276814f0ac6 0x88406e81f30976 0x1fcc481863b0096) (w 0xfc06980030b3e 0x16406e400382ce 0x7a4106822f0a72 0x12e01f804507a6)) (q (w 0x31bc08e84110d4d 0x1d2c3ac87550096 0x23940b380d30006 0x340178009008e) (w 0x12640234003802e 0x1bda001c0090006 0x59a006c2d7148e 0x2c00140178902)))) (q (q (q (w 0x2424081670017 0x18c2017c003044e 0x2f42bd404785aa 0x15e01c879a8097) (w 0x744019803b0119 0xb940258057064e 0x211423a806f13ce 0x195c2bc86190bf6)) (q (w 0x19b401b85670cc2 0x11c16a8407109e 0x1c4410c82948067 0x23cc3858941004a) (w 0x11c01987190e1e 0xb542b3865701d6 0xce3948056804b 0xbc00180090049))) (q (q (w 0xa5412f400b8016 0xbc23f800b0212 0xb2001c0030012 0x26c1354009811e) (w 0x9c0478245056a 0xc24080c90012 0x324004808f0686 0x4ba004c0030902)) (q (w 0xb84130821700f6 0x1a40e6825d03d2 0xfc10f80170fb6 0x9b402a400b8902) (w 0x2c00d838d032a 0x2430f80030012 0x2e0918c708013 0x12ca00bc003011e))))) (q (q (q (q (w 0x1a412e82e10702 0x272c31f890304da 0x7cc00d80170192 0xb841c0803f050e) (w 0x6e001806904ba 0x13dc59e83550ac5 0x37402c84bb164e 0x59c03181e9045e)) (q (w 0xc01f82870036 0xef200dc0170012 0x5415a847f0142 0x6c1c682790192) (w 0x260018009002e 0x712005c00b0005 0x5c103800b0176 0x5c24c80030012))) (q (q (w 0xb1c00140098036 0x1640d840038012 0x47c0cd81568013 0x5e0ca80ec8017) (w 0x7b200dc56f0005 0x16e45468a35008a 0x81c2bc85a111ca 0x5dc049801b004b)) (q (w 0x3c41548183048a 0xb600181eb0906 0x1dea012c0250489 0x91c29282ef0002) (w 0x186414c800b060a 0x7ac0498579004a 0x55c0b580f10552 0x47c016801b0362)))) (q (q (q (w 0xa000c0f50006 0xfc012c483062e 0xbe5c98828805b 0x12fc486803b8932) (w 0x1642b783170016 0x4001803f005a 0xa72023c243005b 0x441d0404b805a)) (q (w 0x12c0ab815904fe 0xc023800100b2 0x11400c4001805a 0x22642d0809b023a) (w 0xc140c888e50af2 0x24c069817706ba 0xc01f80010142 0x81c08288e4805b))) (q (q (w 0x24c069802d048a 0x6c01f80010142 0x93c1d082168037 0x7c40088271050e) (w 0x94001801b02ee 0x6c1c18002804b 0x4f40688c70805b 0x158c01d844f07ba)) (q (w 0x73406e84bb0412 0x12ac59386b10392 0x44002814d0742 0xc5c14381f100b6) (w 0x6c000802d02ee 0x5ba000c003004a 0x5d417c84831682 0x5d40d180030002)))))) (q (q (q (q (q (w 0x7c2000c0030002 0xc0bb805b0016 0x54400a83a08017 0x55c03183170262) (w 0x30c0008003023e 0x22008c0010006 0x40018011021e 0x15bc005802e8013)) (q (w 0x82406180a10126 0x40018009021e 0x2afc5cc85b88017 0x15bc0508093029a) (w 0xc5c03181510412 0xc087800b0186 0x416380010012 0x2a3407188d08003))) (q (q (w 0x17c44228b710e16 0xe12280130c56 0xc3af88c30ea9 0xb3c6384003848a) (w 0x10cc19d839f0006 0x12042ae855f09ca 0xe00082a91336 0xc004c23501e1)) (q (w 0x1c2c06587508007 0x2e12288d11572 0x1fe43bf84570de5 0x400f82a901e6) (w 0x6ba001c0030012 0x40018009025a 0x2616f86fa8007 0x23b2008c2a901d9)))) (q (q (q (w 0x25e4009c20114ca 0x29c2e286d7048a 0x17044af809b013a 0x1e143a888d102be) (w 0x27a00ac0010e16 0xc4637401b8cee 0x8d407a4025806a 0x1d2c28540038006)) (q (w 0x92c289881e805b 0x29c0af84b104aa 0x213c344870b0f0a 0xbe00088250afe) (w 0x66410e85370499 0x12dc11b81ab0116 0x1e043c3867302be 0x195c38587850ea2))) (q (q (w 0xc6412867b0ace 0x244e9822318e1 0xc24081f9032a 0x9b401740098002) (w 0x1e12004c009048a 0x7ec4b0402f84da 0x1c8404f403582b6 0x1d443fc803b8eb6)) (q (w 0x19b426280090ebe 0x582004c001109e 0x2f8c41a819f0616 0xb141b284590356) (w 0xa14134893f191a 0x19b401887f905be 0x159c32b889d109e 0x1c6a018c02f02be))))) (q (q (q (q (w 0x195c01887190522 0xde426e40318ace 0x21340ec82e50702 0x159c32b854d13ce) (w 0x7fc4d2803f808a 0x26e43b087510ad2 0x1c843ad875f0e0e 0x2600080090062)) (q (w 0x11e2b3889d03b9 0x1b5a025c0a30421 0x25e4122826d0026 0x171404d809d014e) (w 0x57c4cd81df0bd6 0x4e013801f0002 0x11402983111909 0x4013801f0026))) (q (q (w 0x4e004802f11ca 0xf644cf83cd0489 0xcec21a8447020e 0x3e41b0802480ab) (w 0x16ec02a877b002a 0x1e040fd81f70b4e 0x30444cd82390e4a 0x5600081ff0002)) (q (w 0x11402983111081 0x7c0138547002a 0x4c00080030012 0x4e00080130582) (w 0x22406b82b30929 0x21f441e8b110dde 0x19f419d8195051a 0x12c401640158eb6)))) (q (q (q (w 0x5401d889e804b 0x8e40308677004a 0xc444d240158eb6 0x1d42012c001008a) (w 0x9c00f8001002a 0x1c1c01281150a8e 0x7c01380130ebe 0x400184810012)) (q (w 0x99412884a28007 0x2dc40ff800984d2 0x4e39887bf0f0a 0x4c0af82290649) (w 0x195c44e884f0bd2 0x914051809b0ace 0x4740228899014e 0x34c00085790b42))) (q (q (w 0x6dc07c40138006 0x16f4468895f16e2 0x4c5ab8729096a 0x2274051811d009e) (w 0x159c44c85a10bd2 0x420f8579109e 0x4e262800301a6 0x14a2012c145151d)) (q (w 0x24dc020824505ca 0xcec01280450042 0x2a012c01f01a6 0x4840ef851703fe) (w 0x94000802f02be 0x167c44e80a70026 0xc06982450c72 0x99402584a2805b))))))))) (q (q (q (q (q (q (q (w 0x1ca45b881ff04d2 0x14c4688b570f3e 0x15fc44e85e9005a 0x18e42ce859f0fe6) (w 0x940698001048a 0x2e6a016c0030026 0x21040d482e5044a 0x7840ca84eb0646)) (q (w 0x185c017815f03be 0x8408e859f113a 0x34c00089a9005a 0xc009801f004a) (w 0x1d42009c8e50902 0x1314427866d0206 0x43af875b0e42 0x8d408640258026))) (q (q (w 0x1d7c2628481002a 0x5600081ff003e 0x11401080e91349 0x9400f8751002a) (w 0x4e00080130e0e 0x560a181410e49 0x4c01380310001 0x1d440ff803e804b)) (q (w 0x1d543b0875f1372 0xc069811d083e 0x9c00085fb108a 0xe01287070026) (w 0x1dec42080090ff1 0x28c12282e30f3e 0x11444c86390136 0x22e400a884500a6)))) (q (q (q (w 0x116425140098bf6 0x19b43fc826903fe 0x4e2fd88b9109e 0x5f403f812d14ed) (w 0x8640ca81ab01de 0x1e042fd85d704aa 0xd459081da804b 0x8ec0098781004a)) (q (w 0x175c0258255096a 0x4e2fd88b9002a 0xdfc19782e502a5 0x137426c83230692) (w 0xd2a012c8530cbe 0xb6427866d0bb6 0x183401282671409 0x14c0278045084e))) (q (q (w 0x40ad81d90232 0x9404883e6804b 0x75c0ec802d09e2 0x542bc86290026) (w 0x34c00085fb1172 0x120c0c582450232 0x400180270012 0x260008315127e)) (q (w 0x22e40ef8a471081 0x62c12880010bf6 0x9c2c180a7048a 0x239400180090906) (w 0x1c842b487508013 0x1c1c01380010eb6 0x2e9c26640138012 0x2d741c980390512))))) (q (q (q (q (w 0x1d6c39082751052 0x43fc824103fe 0x1d44480863b004b 0x1144d283ef048a) (w 0x25c38387610026 0xc00080270012 0x4e4cd80fa8013 0x7dc522821d0ae5)) (q (w 0xe9c149402d83f6 0x6e412985090a42 0x11dc016804703be 0x12e421f864f0b7a) (w 0x4c3bf82c90922 0x28c33d80d30dae 0x19b445c88450136 0x160c412841f0ada))) (q (q (w 0x125c000884f0bf6 0xb63c08725098a 0x1b5c00980d30301 0x2009c09b013a) (w 0xb400f8013171a 0x24136877b1296 0xd8423840138006 0x91454687f30c76)) (q (w 0xc544a5826d0026 0x245a009c0011296 0x252c63881ad02fe 0xb600980030012) (w 0x29c2c180e7003d 0x1d0c00f8248805f 0xd9424b802f008a 0x4c00180090f02)))) (q (q (q (w 0x9b44a5802d048a 0x138c32283588027 0x1d443ad872103fe 0x1c1c00089a50002) (w 0x1914101402d8026 0x7fc2b484e3003e 0x1d6c39087070002 0x4c01680090ea2)) (q (w 0x15e44458024805f 0xbc0228743003e 0x1d4401683ef048a 0x2400980970e0e) (w 0xc6c06c40038006 0x260bc80bd0d02 0x34c0924013848a 0x14c60388b10646))) (q (q (w 0x961f180010716 0x1dec13b8b890db5 0xbe03a8196805b 0xc00980250059) (w 0x2600480028027 0xafc08980330f39 0x5400f88250cf6 0x242dc85fb1172)) (q (w 0x260008013003e 0x14c2fd80c508d1 0x1c2c5c4881c8027 0x264a004c0030012) (w 0x74c32a86d70342 0x1dec05e81110766 0x6740b68b4a804b 0x26a41188025021a)))))) (q (q (q (q (q (w 0x24240801f0042 0x1e8a012c0030002 0x5422c8031813e 0x7fc45c866d0026) (w 0x16e42fd884f0ff2 0xc2628001004a 0x1dc3be40258012 0x236a019c7850ef6)) (q (w 0x44426983bf088e 0xd6000801f00a6 0xd462580b10349 0xc01984810462) (w 0xc2012c0250012 0x1fe40ff84590226 0x22e400a884f0cda 0x401285fb0b72))) (q (q (w 0x192012c009098a 0x1c2c0ff8021017a 0xc403b87108063 0x2438c80010006) (w 0x1c6442680250e1e 0x438581ff0012 0x4a012c0251012 0x1843224013804e)) (q (w 0xb40ff80128063 0x7419f849a8027 0x11d42a684b10162 0x1e8c62580450436) (w 0xdc00a81130ad2 0x209445c866d12f2 0x4c07585fb109e 0x9c0008003015e)))) (q (q (q (w 0x2d45e24013804a 0x279c426871106ce 0x20944bc881d12ee 0x2438c84750bf6) (w 0x1c3c385871b03fe 0x401280270026 0x3c5a540098006 0xc00480290a62)) (q (w 0x2609a827a8007 0x3e13e8c0901e1 0x31c2009c0b90b31 0xa0c09880158156) (w 0x80447a80cc804b 0x1a7c0078005027e 0x4c4095802f1336 0x405c83370042))) (q (q (w 0x1aea002c0270006 0x774447881304de 0x2ac5c98131008a 0x940ff8c71157e) (w 0x7fc00281250646 0x65401280010502 0x1630f80030486 0xc00280151525)) (q (w 0x1c0098244800b 0x3e1ca850c800f 0x4e4148b99157e 0x2ec00f861f000e) (w 0xc00280d3011e 0xaa40ca815c800b 0x17c445c8b7103ba 0x11400f8c49000f))))) (q (q (q (q (w 0x5a00ac0b70262 0x541c280470552 0xc7c5c98c11008a 0x2dc09882831526) (w 0x5600280030002 0x23c05d801f0019 0xa2006c003002a 0x54047800d01b6)) (q (w 0x1432001c003000a 0x186449f8c850202 0x19b42fd88b90af2 0xc1134005909e) (w 0x7f200acc71001b 0xc11940178872 0xef4050813a803f 0x229412c828b0262))) (q (q (w 0xdf2010c00308fa 0x100a012c37b0106 0x6cc11881570606 0xc42013c00308fa) (w 0xa6001808f00d6 0x442016c08f1525 0x106c458403380a6 0xe7c0884035980e)) (q (w 0x4468877b0016 0xde001853a8017 0xdc10083ff07f9 0xde00a80030772) (w 0xc4a005c26d0015 0x29c07340398006 0x4f201cc039048a 0x63c1cd80cf00fa)))) (q (q (q (w 0x22940b885cf14d2 0x6cc021815704b2 0x8c08b82311352 0x54001847d003e) (w 0x1d2c4964023805e 0x1d543af89a503fe 0x2c472402f8ea2 0x8c01b8245005e)) (q (w 0xe0402f400b8002 0xe450887510ebe 0x2c19d802711ca 0x2e32005c00d0002) (w 0x1dec00f8245014e 0x1d4400181c30002 0x15840c34023804e 0x1d543ac89a50e96))) (q (q (w 0x413687210eb6 0x8c00181c30016 0xd8401a4023804e 0x1ada01ac8d10ef6) (w 0x26c49e80510c86 0x196c3f8802b0cda 0x37c0358473093a 0x13842588015006a)) (q (w 0xc3c2878102be 0x10345ae40358002 0xac31586450cba 0x138401a8245014e) (w 0x1e043a887850efe 0x8c000800b0006 0x95a01bc26d006b 0x7fc3aa874b0536))))))) (q (q (q (q (q (q (w 0x127a01cc75b0e42 0x6e0ff84e30036 0x21e201dc2230029 0x1d1c0a3803f837e) (w 0x1054070814905ca 0xe0408d82fb06fa 0x71c1ce827504e6 0x13c321803b048a)) (q (w 0xc00d80451346 0x1c8400081ff098a 0x2a200dc4b10eb6 0x443e80e501c2) (w 0x9201dc0150182 0x65401d804505e6 0xf8c07f80510e82 0x1c8400a80030002))) (q (q (w 0x10ec20240258136 0xee322869116ba 0x51c0a482e5007d 0x11402784b506fa) (w 0xec2f884e316e2 0x9cc1c083930722 0x91405281c704ea 0x12c401c801b004a)) (q (w 0x1d6c3ac875f012a 0xd40ff80370e42 0x400584c50006 0xc11388e50046) (w 0x6e2588c4c8017 0x49a011c0330001 0x9600a80030166 0x1aa41ce839513c5)))) (q (q (q (w 0x2e8a019c0a70c72 0x2d74303863b05e2 0x1bcc18384390942 0x1c94613831d0866) (w 0x12fc41b403581a6 0x34c44d80350252 0x2e343bd83030066 0x24c0128245014e)) (q (w 0x960008003092e 0xcac00182f50b71 0x1872012c26d004a 0x104c01e8bd90272) (w 0x8ac08e8bdb081e 0x6b4100804515de 0x54523877b07de 0x1684427863b0efe))) (q (q (w 0x29c07e40338af2 0x237c01982450b72 0x9b400585b710a6 0xd62012c00b004a) (w 0x7fc3ad89a50062 0x11c41f281f48063 0x12426081848067 0xaa448383db0702)) (q (w 0x240c5b880451346 0x191431f85f100c2 0xc40ff875b0066 0x1432019c0010006) (w 0x20a4038838112a2 0x1c8400080310066 0xc601287510eb6 0xce00a805d0359))))) (q (q (q (q (w 0x114027880108c9 0x91441285690c4a 0xe4c1c886b30066 0x20a41c0874b072a) (w 0x1d4401883d50eb2 0x401287210eb6 0x8c64240258016 0xee42e180030772)) (q (w 0x18e2011c0150006 0x110423585a10942 0xf1c175834d0baa 0xfa45ae847104aa) (w 0x18ac32282190cba 0xb340af802b0126 0x439287810f0a 0x9b405384090006))) (q (q (w 0x940058023048a 0x4012802e8047 0xc01182e7048a 0x15140088b708057) (w 0xe7408d40118002 0xa5a008c01101a6 0x52c04080850272 0x40bd89890312)) (q (w 0x262017c015003a 0xedc2008a7d032e 0x11b2018c0150006 0xc6419a81d30982) (w 0x26c00c82f70062 0x740d3802f0022 0x28ec1c086b300ba 0x5400084b1038e)))) (q (q (q (w 0xb9c122875f08fe 0x2c012800304b6 0x138401580230ea2 0xc011875b0ebe) (w 0x16dc2704011804a 0x2c00187810f0a 0x661368011004a 0x1d6c1ea84e10ebd)) (q (w 0x9400580030032 0x2e00688e50022 0x1fac2298323002d 0x7fc003861b0c8a) (w 0x9c00f8020800f 0x2ac145400d8016 0x2c00a85b70506 0x1c026850c8023))) (q (q (w 0x85409b8b9317a6 0x3400880150002 0x2ac01640078016 0x2c00a8007002f) (w 0x1e00680110f62 0x4641482050b71 0x85409b80170009 0x1c00580150022)) (q (w 0x2f6a002c001001a 0x18ec5ae822b0012 0x14003800b109e 0x2c55f8014800b) (w 0x2c00980048013 0x5c00a4005800e 0x1dec0af801a800f 0x1a3a006c7510f0a)))))) (q (q (q (w 0x3044008ca1d0962 0x24000800d1726 0x4cc13d400d800a 0x2f6c1904013802a) (w 0x1adc01484b1072a 0x4608800b0f0a 0x30440078010802f 0x40048013002e)) (q (w 0x46005800d000a 0x4e60885b708bd 0x4c3d8800f1051 0x44004800d000e) (w 0x600280010016 0x2c00080ad0479 0x150006 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  intro h16 h28 h31 h44 h48 h55 h56 h59 h60 h67 h95 h97 h112 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u56 Z1192 56),(R (R Z2270 u112 112) u124 124),Z3642⟩,⟨Z402,Z1455,(R (R Z2538 u81 81) u97 97),Z3842⟩,⟨Z681,(R u67 Z1790 67),(R u56 Z2875 56),Z3958⟩,⟨(R u28 (R u18 Z972 18) 28),Z2011,Z3335,(R Z4071 u96 96)⟩⟩,⟨⟨(R u67 Z174 67),Z1251,Z2299,Z3716⟩,⟨Z522,(R (R Z1496 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨(R Z750 u31 31),Z1850,(R Z2938 u59 59),Z3983⟩,⟨Z1044,Z2065,Z3465,Z4107⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u28 (R u18 Z1299 18) 28),(R u48 Z2342 48),Z3762⟩,⟨Z565,(R u126 Z1546 126),(R (R Z2695 u120 120) u124 124),Z3910⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1903 u69 69) u97 97),(R Z3015 u124 124),Z4023⟩,⟨(R u82 Z1103 82),(R (R Z2115 u73 73) u97 97),Z3536,Z4142⟩⟩,⟨⟨Z336,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u63 Z2396 63),Z3806⟩,⟨Z631,(R u98 Z1742 98),Z2736,Z3932⟩,⟨(R Z938 u3 3),(R u98 Z1949 98),(R u126 Z3220 126),Z4045⟩,⟨(R (R Z1155 u31 31) u55 55),Z2166,Z3596,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u56 Z1200 56),Z2276,Z3661⟩,⟨(R u1 Z417 1),Z1466,(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨Z703,(R u34 Z1800 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3965⟩,⟨(R u82 Z997 82),(R u56 Z2017 56),Z3357,(R Z4076 u96 96)⟩⟩,⟨⟨Z184,Z1260,Z2309,Z3722⟩,⟨(R Z536 u3 3),Z1500,(R Z2643 u119 119),Z3885⟩,⟨Z761,Z1867,Z2958,Z3993⟩,⟨Z1058,Z2076,Z3491,Z4114⟩⟩,⟨⟨Z308,(R u82 Z1323 82),Z2362,Z3767⟩,⟨Z613,(R u34 (R u1 Z1663 1) 34),Z2706,Z3915⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1911 34),(R u63 Z3136 63),Z4028⟩,⟨(R u82 Z1113 82),(R u34 Z2125 34),Z3542,Z4148⟩⟩,⟨⟨Z346,(R u28 Z1399 28),(R u63 Z2402 63),Z3817⟩,⟨Z637,Z1752,(R (R Z2750 u119 119) u125 125),Z3937⟩,⟨(R u67 Z949 67),Z1971,Z3317,Z4053⟩,⟨(R Z1176 u95 95),(R (R Z2195 u44 44) u59 59),Z3614,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z1230 u96 96) u120 120),Z2284,Z3670⟩,⟨(R u1 Z424 1),(R Z1470 u31 31),(R u98 (R u82 Z2583 82) 98),Z3864⟩,⟨Z721,(R u98 Z1826 98),Z2918,Z3970⟩,⟨(R u82 Z1012 82),(R u56 (R u48 Z2025 48) 56),Z3395,Z4087⟩⟩,⟨⟨(R u1 Z211 1),Z1274,(R Z2324 u111 111),Z3737⟩,⟨(R u67 Z546 67),Z1512,(R u60 (R u56 Z2652 56) 60),Z3900⟩,⟨(R (R Z776 u95 95) u111 111),Z1875,(R (R Z2964 u123 123) u125 125),Z4005⟩,⟨(R (R Z1074 u69 69) u81 81),Z2089,Z3498,Z4119⟩⟩,⟨⟨Z315,(R u28 Z1349 28),(R u126 Z2374 126),Z3774⟩,⟨(R Z617 u92 92),(R u34 Z1719 34),Z2717,Z3922⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),(R u63 Z3140 63),(R Z4035 u96 96)⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),Z3560,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z379 u16 16),(R u60 (R u28 Z1404 28) 60),(R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64),Z3829⟩,⟨Z654,(R Z1769 u3 3),(R u56 Z2757 56),Z3945⟩,⟨(R u67 Z953 67),(R Z1984 u55 55),Z3321,Z4058⟩,⟨(R (R Z1181 u95 95) u119 119),Z2205,Z3619,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1235,Z2295,Z3686⟩,⟨(R (R Z510 u66 66) u73 73),Z1479,Z2604,Z3870⟩,⟨Z735,(R u98 Z1837 98),Z2932,Z3975⟩,⟨Z1027,Z2044,Z3460,Z4097⟩⟩,⟨⟨Z262,Z1288,Z2329,Z3756⟩,⟨(R u67 Z556 67),Z1534,(R u60 (R u56 Z2664 56) 60),Z3904⟩,⟨Z814,Z1886,(R Z2990 u62 62),Z4018⟩,⟨(R u18 Z1083 18),Z2102,Z3517,Z4127⟩⟩,⟨⟨(R u67 Z331 67),(R (R Z1388 u92 92) u95 95),(R u63 (R u48 Z2388 48) 63),Z3791⟩,⟨Z621,(R u98 Z1736 98),(R Z2722 u55 55),Z3926⟩,⟨Z917,(R u98 Z1938 98),(R u128 (R u126 Z3216 126) 128),Z4040⟩,⟨Z1141,(R u98 Z2158 98),Z3589,Z1141⟩⟩,⟨⟨Z397,(R u60 (R u28 Z1414 28) 60),Z2512,Z3835⟩,⟨(R (R Z669 u69 69) u73 73),Z1780,Z2789,Z3950⟩,⟨(R u67 Z963 67),(R Z2006 u111 111),Z3326,(R Z4065 u96 96)⟩,⟨Z1187,(R (R Z2221 u111 111) u123 123),Z3635,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1196,(R (R Z2272 u112 112) u124 124),Z3644⟩,⟨Z403,Z1456,(R (R Z2539 u81 81) u97 97),Z3848⟩,⟨Z700,(R u67 Z1791 67),(R u56 Z2878 56),Z3961⟩,⟨(R u28 (R u18 Z981 18) 28),(R u48 Z2013 48),Z3337,(R Z4072 u96 96)⟩⟩,⟨⟨(R u67 Z175 67),Z1254,Z2300,Z3718⟩,⟨Z524,(R (R Z1497 u95 95) u125 125),Z2636,Z3882⟩,⟨Z751,Z1852,Z2946,Z3985⟩,⟨Z1048,Z2067,Z3467,Z4108⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u28 (R u18 Z1303 18) 28),(R u48 Z2344 48),Z3763⟩,⟨Z606,(R Z1547 u96 96),(R (R Z2699 u120 120) u124 124),Z3911⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,(R u60 (R u28 Z3086 28) 60),Z4024⟩,⟨(R u82 Z1107 82),(R (R Z2116 u73 73) u97 97),Z3538,Z4143⟩⟩,⟨⟨(R u67 Z343 67),(R (R Z1393 u95 95) u123 123),(R u63 Z2398 63),Z3810⟩,⟨Z632,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2745,Z3933⟩,⟨(R Z940 u3 3),Z1955,(R u126 (R Z3228 u125 125) 126),Z4047⟩,⟨Z1156,Z2170,Z3602,Z1156⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u56 Z1202 56),Z2281,Z3663⟩,⟨(R u1 Z420 1),Z1467,(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨Z704,(R u34 Z1802 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z3966 u96 96)⟩,⟨(R u82 Z1000 82),(R u56 (R u48 Z2019 48) 56),Z3384,Z4079⟩⟩,⟨⟨(R u1 Z205 1),Z1262,Z2311,Z3724⟩,⟨(R u67 Z543 67),Z1501,(R (R Z2645 u119 119) u123 123),Z3886⟩,⟨(R (R Z773 u95 95) u111 111),Z1868,(R (R Z2959 u123 123) u125 125),Z3995⟩,⟨Z1064,Z2077,Z3493,Z4116⟩⟩,⟨⟨Z309,(R u82 Z1332 82),(R u126 Z2363 126),Z3769⟩,⟨(R Z614 u92 92),(R u34 (R u1 Z1666 1) 34),Z2708,Z3918⟩,⟨(R u82 Z906 82),(R u34 Z1912 34),(R u63 Z3137 63),Z4029⟩,⟨(R u82 Z1114 82),(R u34 Z2134 34),Z3543,Z4153⟩⟩,⟨⟨(R Z350 u69 69),(R u28 Z1400 28),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3823⟩,⟨Z638,Z1754,(R (R Z2752 u119 119) u125 125),Z3940⟩,⟨Z950,(R Z1979 u55 55),Z3318,Z4054⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2196 u59 59),Z3616,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z1232 u96 96) u120 120),Z2285,Z3680⟩,⟨(R u1 Z426 1),(R Z1471 u31 31),(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨Z722,(R u98 Z1827 98),Z2921,Z3971⟩,⟨(R Z1021 u92 92),(R u56 (R u48 Z2028 48) 56),Z3397,Z4088⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1282 u73 73) u81 81),(R (R Z2325 u111 111) u125 125),Z3738⟩,⟨(R u67 Z547 67),Z1514,(R u56 Z2653 56),Z3901⟩,⟨Z804,Z1877,Z2965,Z4007⟩,⟨Z1076,Z2091,Z3500,Z4121⟩⟩,⟨⟨Z320,Z1355,(R u126 Z2375 126),Z3784⟩,⟨Z618,(R u34 Z1723 34),Z2719,Z3923⟩,⟨(R u82 Z912 82),(R u98 Z1932 98),(R Z3149 u62 62),Z4036⟩,⟨Z1126,(R u98 Z2152 98),Z3575,Z1126⟩⟩,⟨⟨Z381,(R u60 (R u28 Z1407 28) 60),Z2488,Z3830⟩,⟨Z660,Z1777,(R Z2778 u62 62),(R Z3946 u96 96)⟩,⟨(R u67 Z960 67),Z1985,Z3323,Z4059⟩,⟨Z1182,Z2211,Z3620,Z1182⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z1236,Z2296,Z3688⟩,⟨Z512,Z1481,(R (R Z2615 u55 55) u59 59),Z3872⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1839 98),(R Z2933 u59 59),Z3976⟩,⟨Z1032,(R (R Z2058 u112 112) u120 120),Z3462,Z4103⟩⟩,⟨⟨Z287,(R u28 (R u18 Z1290 18) 28),(R u48 Z2330 48),Z3758⟩,⟨Z557,(R u126 Z1535 126),(R u60 (R u56 Z2665 56) 60),Z3906⟩,⟨(R (R Z826 u96 96) u112 112),Z1892,(R u126 Z2997 126),(R Z4019 u96 96)⟩,⟨(R u18 Z1087 18),(R Z2111 u97 97),Z3521,Z4128⟩⟩,⟨⟨(R u67 Z332 67),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u63 (R u48 Z2390 48) 63),Z3792⟩,⟨Z622,(R u98 Z1737 98),(R Z2724 u55 55),Z3928⟩,⟨Z922,(R u98 Z1942 98),(R u128 (R u126 Z3217 126) 128),Z4042⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2160 98),Z3591,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z399,Z1447,Z2513,Z3837⟩,⟨Z671,(R u67 Z1781 67),(R Z2802 u120 120),Z3951⟩,⟨(R Z965 u81 81),(R (R Z2008 u111 111) u119 119),Z3327,(R Z4067 u96 96)⟩,⟨(R u56 Z1189 56),(R (R Z2222 u111 111) u123 123),Z3637,(R u56 Z1189 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u56 Z1197 56),(R (R Z2274 u112 112) u124 124),Z3649⟩,⟨Z404,Z1457,Z2541,Z3849⟩,⟨Z701,(R u67 Z1792 67),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3963⟩,⟨(R u28 (R u18 Z984 18) 28),(R u56 Z2014 56),Z3339,(R Z4073 u96 96)⟩⟩,⟨⟨(R u67 Z176 67),Z1256,Z2302,Z3719⟩,⟨Z525,(R Z1498 u125 125),(R (R Z2641 u119 119) u123 123),Z3883⟩,⟨Z752,Z1854,Z2947,(R Z3987 u96 96)⟩,⟨Z1051,Z2068,Z3488,Z4109⟩⟩,⟨⟨Z300,(R u82 Z1319 82),(R Z2354 u62 62),Z3764⟩,⟨Z609,(R u28 Z1617 28),Z2700,Z3912⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1906 34),(R (R u60 (R (R Z3092 u44 44) u59 59) 60) u64 64),Z4026⟩,⟨(R u82 Z1108 82),Z2117,Z3539,Z4144⟩⟩,⟨⟨(R u67 Z344 67),(R u28 Z1395 28),(R u63 Z2399 63),Z3813⟩,⟨Z633,Z1746,(R (R Z2747 u119 119) u125 125),Z3934⟩,⟨(R Z941 u3 3),Z1958,(R u63 Z3239 63),(R Z4050 u96 96)⟩,⟨Z1158,(R (R Z2191 u44 44) u59 59),Z3603,Z1158⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1211,Z2282,Z3665⟩,⟨(R u1 Z421 1),(R Z1468 u31 31),(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨Z705,(R u34 Z1803 34),Z2912,Z3967⟩,⟨(R u82 Z1008 82),(R u48 Z2020 48),Z3385,Z4081⟩⟩,⟨⟨(R u1 Z206 1),Z1265,Z2320,Z3733⟩,⟨Z544,Z1502,(R (R Z2646 u119 119) u123 123),Z3896⟩,⟨(R (R Z774 u95 95) u111 111),Z1872,(R (R Z2960 u123 123) u125 125),Z3997⟩,⟨(R (R Z1070 u69 69) u81 81),Z2080,Z3495,Z4117⟩⟩,⟨⟨Z310,(R u82 Z1334 82),Z2364,Z3771⟩,⟨(R Z615 u92 92),(R u34 (R u1 Z1668 1) 34),Z2709,Z3919⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),(R u63 Z3138 63),Z4031⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),Z3553,Z4155⟩⟩,⟨⟨(R Z377 u16 16),(R u60 (R u28 Z1401 28) 60),(R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64),Z3826⟩,⟨Z647,Z1763,Z2753,Z3943⟩,⟨(R u67 Z951 67),(R Z1982 u55 55),Z3319,Z4055⟩,⟨(R (R Z1179 u95 95) u119 119),Z2198,Z3617,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z1233 u96 96) u120 120),Z2286,Z3683⟩,⟨Z498,(R Z1473 u31 31),(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨Z723,(R u98 Z1828 98),Z2922,Z3973⟩,⟨Z1023,(R u56 (R u48 Z2031 48) 56),Z3399,Z4091⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1285 u73 73) u81 81),(R (R Z2326 u111 111) u125 125),Z3739⟩,⟨Z548,(R Z1525 u62 62),(R u60 Z2655 60),Z3902⟩,⟨Z805,Z1880,(R u60 Z2968 60),Z4011⟩,⟨(R u18 Z1077 18),Z2093,Z3505,Z4125⟩⟩,⟨⟨(R Z322 u3 3),(R (R Z1367 u31 31) u59 59),(R Z2377 u112 112),Z3787⟩,⟨Z619,(R u34 (R Z1729 u2 2) 34),Z2720,Z3924⟩,⟨(R u82 Z914 82),(R u98 Z1936 98),(R u128 (R u126 Z3214 126) 128),Z4038⟩,⟨Z1129,(R u98 Z2154 98),Z3578,Z1129⟩⟩,⟨⟨Z393,(R u60 (R u28 Z1412 28) 60),Z2499,Z3831⟩,⟨(R (R Z665 u69 69) u73 73),Z1778,(R u126 Z2787 126),Z3947⟩,⟨Z961,Z1997,Z3324,Z4060⟩,⟨Z1184,(R (R Z2217 u111 111) u123 123),Z3632,Z1184⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1239,Z2297,Z3703⟩,⟨Z518,Z1490,(R (R Z2616 u55 55) u59 59),Z3875⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1840 98),(R Z2934 u59 59),Z3978⟩,⟨Z1038,(R (R Z2063 u112 112) u120 120),Z3463,Z4104⟩⟩,⟨⟨Z288,(R u18 Z1293 18),(R u48 Z2331 48),Z3760⟩,⟨(R u67 Z558 67),(R u126 Z1536 126),Z2683,Z3907⟩,⟨(R (R Z827 u96 96) u112 112),(R (R Z1900 u69 69) u97 97),(R u126 Z2998 126),Z4020⟩,⟨(R u18 Z1089 18),(R (R Z2112 u73 73) u97 97),Z3524,Z4130⟩⟩,⟨⟨(R u67 Z333 67),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u63 (R u48 Z2392 48) 63),Z3801⟩,⟨Z628,(R u98 Z1739 98),(R Z2726 u55 55),Z3929⟩,⟨Z924,(R u98 Z1943 98),(R u128 (R u126 Z3218 126) 128),Z4043⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2161 98),Z3594,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z400,Z1452,Z2525,Z3839⟩,⟨Z679,(R u67 Z1782 67),(R u56 Z2871 56),Z3955⟩,⟨Z970,(R (R Z2009 u111 111) u119 119),Z3328,(R Z4068 u96 96)⟩,⟨Z1190,Z2253,Z3639,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1199,(R (R Z2275 u112 112) u124 124),Z3651⟩,⟨Z405,Z1464,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨Z702,Z1799,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3964⟩,⟨(R u28 (R u18 Z985 18) 28),(R u48 Z2016 48),Z3341,(R Z4074 u96 96)⟩⟩,⟨⟨(R u67 Z177 67),Z1259,Z2307,Z3721⟩,⟨Z531,(R (R Z1499 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z3884⟩,⟨Z755,Z1866,Z2948,Z3989⟩,⟨Z1053,Z2070,Z3489,Z4111⟩⟩,⟨⟨Z302,(R u82 Z1322 82),(R u126 Z2361 126),Z3765⟩,⟨(R Z612 u92 92),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2705,Z3913⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),(R u63 Z3135 63),Z4027⟩,⟨(R u82 Z1109 82),(R u34 Z2122 34),Z3540,Z4147⟩⟩,⟨⟨(R u67 Z345 67),(R u60 (R u28 Z1398 28) 60),(R u63 Z2401 63),Z3816⟩,⟨Z634,Z1751,(R (R Z2748 u119 119) u125 125),Z3935⟩,⟨Z948,Z1965,(R (R u63 (R (R (R Z3247 u31 31) u55 55) u59 59) 63) u64 64),Z4051⟩,⟨Z1161,(R (R Z2193 u44 44) u59 59),Z3613,Z1161⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1214,Z2283,Z3668⟩,⟨(R u1 Z423 1),(R Z1469 u31 31),(R u98 (R u82 Z2577 82) 98),Z3863⟩,⟨Z720,(R u34 Z1811 34),Z2917,Z3969⟩,⟨(R u82 Z1009 82),(R u56 Z2021 56),Z3388,Z4083⟩⟩,⟨⟨(R u1 Z207 1),Z1268,(R (R Z2323 u111 111) u125 125),Z3735⟩,⟨Z545,Z1503,Z2647,Z3897⟩,⟨(R (R Z775 u95 95) u111 111),Z1874,(R (R Z2961 u123 123) u125 125),Z4002⟩,⟨(R (R Z1072 u69 69) u81 81),Z2083,Z3496,Z4118⟩⟩,⟨⟨Z314,Z1341,(R u126 Z2365 126),Z3773⟩,⟨(R Z616 u92 92),(R u34 (R u1 Z1669 1) 34),Z2710,Z3920⟩,⟨(R u82 Z909 82),(R u34 Z1917 34),(R u63 Z3139 63),Z4034⟩,⟨(R u82 Z1119 82),(R u98 Z2148 98),Z3559,Z4159⟩⟩,⟨⟨(R Z378 u16 16),(R u60 (R u28 Z1403 28) 60),(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3828⟩,⟨Z648,(R Z1768 u3 3),(R u56 Z2756 56),Z3944⟩,⟨Z952,(R Z1983 u55 55),Z3320,Z4057⟩,⟨(R (R Z1180 u95 95) u119 119),Z2200,Z3618,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z1234 u96 96) u120 120),Z2294,Z3684⟩,⟨(R (R Z509 u66 66) u73 73),Z1478,Z2594,Z3869⟩,⟨Z724,(R u98 Z1836 98),Z2931,Z3974⟩,⟨Z1025,Z2041,Z3424,Z4093⟩⟩,⟨⟨Z247,(R (R Z1286 u73 73) u81 81),(R (R Z2328 u111 111) u125 125),Z3745⟩,⟨(R u67 Z555 67),(R u126 Z1533 126),(R u60 Z2656 60),(R Z3903 u96 96)⟩,⟨Z808,Z1881,(R u60 Z2969 60),Z4017⟩,⟨(R u18 Z1081 18),Z2096,Z3506,Z4126⟩⟩,⟨⟨(R Z323 u3 3),Z1381,(R u63 (R u48 Z2385 48) 63),Z3789⟩,⟨Z620,(R u98 Z1735 98),(R Z2721 u55 55),(R Z3925 u96 96)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1937 98),(R u128 (R u126 Z3215 126) 128),Z4039⟩,⟨Z1135,(R u98 Z2157 98),Z3579,Z1135⟩⟩,⟨⟨Z394,(R u60 (R u28 Z1413 28) 60),Z2511,Z3832⟩,⟨(R (R Z666 u69 69) u73 73),(R u67 Z1779 67),(R u126 Z2788 126),Z3949⟩,⟨(R u67 Z962 67),(R (R Z2005 u111 111) u119 119),Z3325,Z4062⟩,⟨(R u56 Z1186 56),(R (R Z2219 u111 111) u123 123),Z3633,(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z1248,Z2298,Z3706⟩,⟨Z519,(R (R Z1495 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3880⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1841 98),(R Z2935 u59 59),Z3981⟩,⟨Z1039,Z2064,Z3464,Z4106⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u18 Z1297 18),(R u48 Z2333 48),Z3761⟩,⟨(R Z561 u73 73),(R u126 Z1545 126),(R (R Z2694 u120 120) u124 124),Z3908⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z1901 u69 69) u97 97),(R u126 Z3010 126),Z4022⟩,⟨(R u18 Z1094 18),(R (R Z2114 u73 73) u97 97),Z3525,Z4141⟩⟩,⟨⟨Z335,(R (R Z1391 u92 92) u123 123),(R u63 Z2394 63),Z3803⟩,⟨Z630,(R u98 Z1740 98),Z2732,Z3930⟩,⟨Z935,(R u98 Z1948 98),(R u128 (R u126 Z3219 126) 128),Z4044⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2163 98),Z3595,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z401,Z1453,(R (R Z2537 u81 81) u97 97),Z3840⟩,⟨Z680,Z1789,(R u56 Z2872 56),Z3956⟩,⟨(R u18 Z971 18),(R (R Z2010 u111 111) u119 119),Z3333,(R Z4069 u96 96)⟩,⟨(R u56 Z1191 56),Z2258,Z3641,(R u56 Z1191 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
