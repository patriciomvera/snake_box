import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2561523 : Store4 := (node (node (node (node (node (lf 155655) (lf 11879686315) (lf 63227757764691) (lf 3457359)) (node (lf 113809185431691) (lf 4094074931) (lf 12765570287955625001034) (lf 85771570872336)) (node (lf 119307280507017) (lf 4094124085) (lf 130307900334283) (lf 119307280507017)) (node (lf 56628003282983) (lf 58829174300683) (lf 3416479) (lf 56628003282983))) (node (node (lf 11208351879) (lf 1360113478899384334) (lf 1089988771796639890) (lf 3277149)) (node (lf 7674566190327676371080) (lf 1396146674501828646) (lf 14832853197) (lf 126454038577176)) (node (lf 6107389979) (lf 3825606689) (lf 202317388120144) (lf 6107389979)) (node (lf 127005338427527) (lf 1053955576194228362) (lf 3195173) (lf 127005338427527))) (node (node (lf 2885902347) (lf 3288702993) (lf 16443482325) (lf 3178861)) (node (lf 14161207443) (lf 3825655849) (lf 194621209395299) (lf 128655075131446)) (node (lf 6936696433977169445004) (lf 47834057990151) (lf 134156727763122) (lf 6936696433977169445004)) (node (lf 11879653513) (lf 14027432077) (lf 3162419) (lf 11879653513))) (node (node (lf 112710479093899) (lf 63225878437907) (lf 972895731106496662) (lf 3375481)) (node (lf 5838659591) (lf 33539064487963) (lf 860263) (lf 5838659591)) (node (lf 2214830097) (lf 5973286983) (lf 2007277) (lf 2214830097)) (node (lf 129204361732267) (lf 114363102478478) (lf 3473729) (lf 129204361732267)))) (node (node (node (lf 1204363) (lf 12685025453) (lf 63227757748243) (lf 3342675)) (node (lf 113811198697611) (lf 7852236853) (lf 121510733439179) (lf 117657408552976)) (node (lf 7969714099905612644488) (lf 4094009373) (lf 129758144512170) (lf 7969714099905612644488)) (node (lf 56628540137479) (lf 120410416455883) (lf 3547567) (lf 56628540137479))) (node (node (lf 13356032135) (lf 792729753094504590) (lf 5973385299) (lf 3260771)) (node (lf 7674638256168252833928) (lf 101717107859607) (lf 14832738461) (lf 1277980)) (node (lf 120407060603019) (lf 175925618933792) (lf 1990771) (lf 120407060603019)) (node (lf 1035927981128999046) (lf 6241755211) (lf 3326245) (lf 1035927981128999046))) (node (node (lf 10403029131) (lf 401425) (lf 48934106587207) (lf 3441009)) (node (lf 7748434236364146507923) (lf 3825541145) (lf 16242262243) (lf 128655343566906)) (node (lf 8117414155484147122316) (lf 118211393167559) (lf 7852679221) (lf 8117414155484147122316)) (node (lf 15637749897) (lf 44535523139599) (lf 3424567) (lf 15637749897))) (node (node (lf 918828892453707914) (lf 100617462112403) (lf 1777753) (lf 3539321)) (node (lf 118207768879251) (lf 1414163272303001626) (lf 860201) (lf 118207768879251)) (node (lf 270353) (lf 15638012103) (lf 1941693) (lf 270353)) (node (lf 129205167055019) (lf 5436465229) (lf 3178821) (lf 129205167055019)))) (node (node (node (lf 2617368583) (lf 15906349229) (lf 133605092925651) (lf 3211609)) (node (lf 927837190347636870) (lf 16443154611) (lf 990912328639266970) (lf 128652524994576)) (node (lf 1269787) (lf 103916399599773) (lf 7315742797) (lf 1269787)) (node (lf 100617059377319) (lf 120410282221707) (lf 3211543) (lf 100617059377319))) (node (node (lf 110511187370119) (lf 96768768655502) (lf 7852499029) (lf 3424615)) (node (lf 5570224147) (lf 101167352135830) (lf 778331) (lf 1425454)) (node (lf 837755303000948874) (lf 1745097) (lf 1666395641519685682) (lf 837755303000948874)) (node (lf 3825606697) (lf 7315529805) (lf 3244331) (lf 3825606697))) (node (node (lf 11476787339) (lf 97318457409680) (lf 12617996333166656897046) (lf 3359091)) (node (lf 117108525703317) (lf 101717107974297) (lf 1612345848116068390) (lf 119861129461846)) (node (lf 2214780943) (lf 118210990497927) (lf 134706416484532) (lf 2214780943)) (node (lf 32438747488267) (lf 12322848423588720623630) (lf 3359035) (lf 32438747488267))) (node (node (lf 3154255887) (lf 102816619585683) (lf 12691760790363645214744) (lf 3359103)) (node (lf 118209782145171) (lf 103916399583387) (lf 15638003880) (lf 118209782145171)) (node (lf 10805772432) (lf 15638143177) (lf 3162371) (lf 10805772432)) (node (lf 1053937981860438154) (lf 5436416017) (lf 3293509) (lf 1053937981860438154)))) (node (node (node (lf 9597689991) (lf 26941189316623) (lf 120410953375891) (lf 3490139)) (node (lf 114910844559501) (lf 16443220149) (lf 1810525) (lf 113259898847256)) (node (lf 3959644179) (lf 12684992669) (lf 15906726061) (lf 3959644179)) (node (lf 127005875314855) (lf 129206509461643) (lf 3473695) (lf 127005875314855))) (node (node (lf 1138699) (lf 3288719401) (lf 14295916693) (lf 3391851)) (node (lf 12013707411) (lf 1515577) (lf 1859683) (lf 117659958689846)) (node (lf 981886983751221386) (lf 47834058006599) (lf 134706483585203) (lf 981886983751221386)) (node (lf 12416524455) (lf 15906480331) (lf 3440943) (lf 12416524455))) (node (node (lf 13624500363) (lf 32439284441139) (lf 119311441748119) (lf 3228021)) (node (lf 5838675991) (lf 101717040758936) (lf 127558852821158) (lf 1884262)) (node (lf 1288081172622131214) (lf 127008023044231) (lf 206715971502136) (lf 1288081172622131214)) (node (lf 10994520702001000833034) (lf 114912858300559) (lf 3277117) (lf 10994520702001000833034))) (node (node (lf 5301723143) (lf 837769598330101906) (lf 119311240331416) (lf 3473791)) (node (lf 963870385950048390) (lf 103366643826842) (lf 1630362445917470794) (lf 963870385950048390)) (node (lf 1482925) (lf 50033081294923) (lf 3285391) (lf 1482925)) (node (lf 4094009387) (lf 114912791199944) (lf 3342663) (lf 4094009387))))) (node (node (node (node (lf 141838208024582) (lf 12684992683) (lf 63228026200147) (lf 3490127)) (node (lf 96216999387271) (lf 7852171315) (lf 12765570287955625000986) (lf 100065222246416)) (node (lf 119307280490633) (lf 4094124077) (lf 130307900137643) (lf 119307280490633)) (node (lf 56628540153895) (lf 58829979607051) (lf 3449251) (lf 56628540153895))) (node (node (lf 13355835527) (lf 1360112928808026126) (lf 1089990970819895442) (lf 3342685)) (node (lf 7674638247921714299016) (lf 1396146674501828630) (lf 121510733389981) (lf 100066027552796)) (node (lf 102814874558611) (lf 175925887434800) (lf 202317388120112) (lf 102814874558611)) (node (lf 127005875298439) (lf 1053962173263995018) (lf 3227941) (lf 127005875298439))) (node (node (lf 5033385995) (lf 401453) (lf 16443416725) (lf 3244397)) (node (lf 12013756563) (lf 3825655833) (lf 133606435250403) (lf 119859250413626)) (node (lf 8117288054694580748428) (lf 56630151012359) (lf 133605831098546) (lf 8117288054694580748428)) (node (lf 15637815465) (lf 15906611405) (lf 3277107) (lf 15637815465))) (node (node (lf 95118293082253) (lf 11289920813158069854226) (lf 118761685926038) (lf 3424633)) (node (lf 5838921751) (lf 33539064422427) (lf 7047274569) (lf 5838921751)) (node (lf 270365) (lf 5973352521) (lf 2007261) (lf 270365)) (node (lf 102815948431499) (lf 114363102445710) (lf 3506497) (lf 102815948431499)))) (node (node (node (lf 9799024774) (lf 11879686285) (lf 12470512451469814947858) (lf 3359063)) (node (lf 113811198697607) (lf 12416622771) (lf 121510733439131) (lf 119856431841296)) (node (lf 7969822186296669536392) (lf 11658617006051033448476) (lf 129758144315562) (lf 7969822186296669536392)) (node (lf 10846928735012546469894) (lf 129206509478091) (lf 3383707) (lf 10846928735012546469894))) (node (node (lf 7305658333200028598407) (lf 96768768688294) (lf 6241820755) (lf 3309923)) (node (lf 1204243) (lf 100617327796375) (lf 995415378645057692) (lf 126454307012636)) (node (lf 120409073885339) (lf 630857) (lf 64329148555347) (lf 120409073885339)) (node (lf 1035927981531652230) (lf 7315497035) (lf 3162407) (lf 1035927981531652230))) (node (node (lf 11476770955) (lf 97318524526737) (lf 48934106587159) (lf 3457393)) (node (lf 86321931657363) (lf 466985) (lf 1892455) (lf 117661569302606)) (node (lf 8117414157133615890572) (lf 127007486189767) (lf 1675403390463148084) (lf 8117414157133615890572)) (node (lf 8560118009301034123400) (lf 44535523106831) (lf 3473719) (lf 8560118009301034123400))) (node (node (lf 1171471) (lf 133602945179827) (lf 5973401685) (lf 3187075)) (node (lf 100615582834823) (lf 1414163272302936090) (lf 128108608430249) (lf 100615582834823)) (node (lf 88521223381137) (lf 13490512009) (lf 1810621) (lf 88521223381137)) (node (lf 129204361715851) (lf 5436465225) (lf 3195205) (lf 129204361715851)))) (node (node (node (lf 4764852231) (lf 8707709976289488486540) (lf 118211795902611) (lf 3342681)) (node (lf 1187857) (lf 12685090997) (lf 120960977617050) (lf 133050571571216)) (node (lf 3959660571) (lf 12685107373) (lf 7315742765) (lf 3959660571)) (node (lf 96218610196615) (lf 129206375243915) (lf 3359007) (lf 96218610196615))) (node (node (lf 92919001391241) (lf 96218677297294) (lf 14564368595) (lf 3457383)) (node (lf 3422773267) (lf 828762948696850582) (lf 6376054863) (lf 126455514972206)) (node (lf 981870491076804746) (lf 1745101) (lf 1666395090623021106) (lf 981870491076804746)) (node (lf 3825541129) (lf 7315628109) (lf 3309867) (lf 3825541129))) (node (node (lf 13624270987) (lf 97318457376912) (lf 12617996333166656798742) (lf 3391859)) (node (lf 954862087519248530) (lf 101717107875993) (lf 1612345298024710182) (lf 1753174)) (node (lf 1812127759) (lf 127008023109831) (lf 7852466233) (lf 1812127759)) (node (lf 58827831894059) (lf 12322848423588720590862) (lf 3391803) (lf 58827831894059))) (node (node (lf 3154239499) (lf 133603213631667) (lf 119311441764505) (lf 3383707)) (node (lf 118209782145159) (lf 102816351084699) (lf 1925227) (lf 118209782145159)) (node (lf 160532187676712) (lf 15638012041) (lf 3187075) (lf 160532187676712)) (node (lf 1053944578930204810) (lf 12396576851988690042896) (lf 3342661) (lf 1053944578930204810)))) (node (node (node (lf 10134560903) (lf 25841409253391) (lf 133605092909203) (lf 3539291)) (node (lf 114910844559497) (lf 1499191) (lf 1567303803253391388) (lf 117657945423896)) (node (lf 6107127827) (lf 4094107697) (lf 130307900154029) (lf 6107127827)) (node (lf 127004935774343) (lf 129207314768011) (lf 3490079) (lf 127004935774343))) (node (node (lf 1812062219) (lf 3288719377) (lf 14832836821) (lf 3441003)) (node (lf 14161191059) (lf 3825655861) (lf 63229100089443) (lf 119858981978166)) (node (lf 1286173) (lf 56630151028807) (lf 133605898215603) (lf 1286173)) (node (lf 11342766217) (lf 13758980237) (lf 3457327) (lf 11342766217))) (node (node (lf 7453250302387237781643) (lf 63225610018867) (lf 119311441649815) (lf 3277173)) (node (lf 3691175955) (lf 101716906541208) (lf 127558852591782) (lf 1917034)) (node (lf 1288081172219478030) (lf 963883583378350214) (lf 206715971371064) (lf 1288081172219478030)) (node (lf 10994736874783114616842) (lf 113813078204559) (lf 3350935) (lf 10994736874783114616842))) (node (node (lf 5301985295) (lf 1089971177462849682) (lf 1794139) (lf 3506559)) (node (lf 1253401) (lf 103366643761306) (lf 1630362445917470762) (lf 1253401)) (node (lf 12081004712) (lf 58829979623499) (lf 3293443) (lf 12081004712)) (node (lf 7315234859) (lf 114912656949392) (lf 3244363) (lf 7315234859))))) (node (node (node (node (lf 1138823) (lf 11611234445) (lf 63228026216531) (lf 3244369)) (node (lf 113809185431687) (lf 4094107701) (lf 12765570287955624935450) (lf 102264245534736)) (node (lf 119309428007061) (lf 4094124061) (lf 129207851638955) (lf 119309428007061)) (node (lf 56628540203047) (lf 12175256455500821782538) (lf 3482023) (lf 56628540203047))) (node (node (lf 11208417415) (lf 97318524510351) (lf 1089990970954113170) (lf 3318163)) (node (lf 7674638256168252850316) (lf 1396146674501730326) (lf 14832853149) (lf 102265050841116)) (node (lf 120407060603027) (lf 175925887434784) (lf 202317387923504) (lf 120407060603027)) (node (lf 819750800968704134) (lf 1053962173398212746) (lf 3260709) (lf 819750800968704134))) (node (node (lf 5033517067) (lf 3288670225) (lf 9003002018649834406036) (lf 3285391)) (node (lf 14161240211) (lf 3825639449) (lf 15705358563) (lf 1523770)) (node (lf 8117414157133615939732) (lf 12027664488512367419398) (lf 2007157) (lf 8117414157133615939732)) (node (lf 12416524425) (lf 8707854109071898132620) (lf 3309875) (lf 12416524425))) (node (node (lf 112710479126669) (lf 11289920815357093109778) (lf 118761685827734) (lf 3449251)) (node (lf 84023517546404981246148614) (lf 32439015923739) (lf 7047274537) (lf 84023517546404981246148614)) (node (lf 2214797329) (lf 14027399367) (lf 2007229) (lf 2214797329)) (node (lf 129205167038635) (lf 113813011087502) (lf 3522881) (lf 129205167038635)))) (node (node (node (lf 1105927) (lf 15906250925) (lf 12470512453668838203410) (lf 3424599)) (node (lf 783705509597364358) (lf 12685058227) (lf 120410684874907) (lf 1179664)) (node (lf 7969822190145161576584) (lf 103916399665309) (lf 129207784521898) (lf 7969822190145161576584)) (node (lf 10847144907794660253702) (lf 113813212455051) (lf 3244303) (lf 10847144907794660253702))) (node (node (lf 84122371432583) (lf 792729753094504590) (lf 6241853525) (lf 3342691)) (node (lf 1812127763) (lf 828762948696850582) (lf 6376087639) (lf 128653330300956)) (node (lf 120409073868947) (lf 178126521466952) (lf 1666395641519816786) (lf 120409073868947)) (node (lf 3288670247) (lf 5167996941) (lf 3211559) (lf 3288670247))) (node (node (lf 13624254603) (lf 97318524493969) (lf 47834326425623) (lf 3482023)) (node (lf 117108257235091) (lf 466969) (lf 1612345848116297798) (lf 1687630)) (node (lf 2214813719) (lf 113812943986823) (lf 16443662549) (lf 2214813719)) (node (lf 1400875) (lf 43435743043599) (lf 3506487) (lf 1400875))) (node (node (lf 1140973579) (lf 102816485367955) (lf 5973401673) (lf 3219847)) (node (lf 118207768879239) (lf 1414162721943142426) (lf 15638249672) (lf 118207768879239)) (node (lf 10805805208) (lf 14564335817) (lf 134156258083004) (lf 10805805208)) (node (lf 129205167022219) (lf 5436465169) (lf 3227973) (lf 129205167022219)))) (node (node (node (lf 2617434119) (lf 1433647) (lf 133605361361107) (lf 3391835)) (node (lf 82209907429036952849055752) (lf 12416622741) (lf 120960977551514) (lf 85772107743256)) (node (lf 6107144219) (lf 12685107357) (lf 1639370194860736556) (lf 6107144219)) (node (lf 127005338443943) (lf 129207314800843) (lf 3408159) (lf 127005338443943))) (node (node (lf 110511187435657) (lf 1450033) (lf 14832804051) (lf 3539303)) (node (lf 10134659219) (lf 101167352037526) (lf 778327) (lf 102266795671606)) (node (lf 981886983818403986) (lf 14228750536) (lf 134706483716307) (lf 981886983818403986)) (node (lf 7046897705) (lf 14027432139) (lf 3359023) (lf 7046897705))) (node (node (lf 11476885643) (lf 97318323159184) (lf 12617996332616565440534) (lf 3424627)) (node (lf 1237015) (lf 101717040857256) (lf 127008828350631) (lf 1785946)) (node (lf 1288081172622163990) (lf 118211393151111) (lf 7047159865) (lf 1288081172622163990)) (node (lf 58827026554891) (lf 12322848423038629232654) (lf 3473723) (lf 58827026554891))) (node (node (lf 5301723147) (lf 133602945163411) (lf 119311441666201) (lf 3408255)) (node (lf 819738705199775878) (lf 846779546229620890) (lf 59930565173323) (lf 819738705199775878)) (node (lf 1417385) (lf 8560262142083443769480) (lf 3195139) (lf 1417385)) (node (lf 1417261) (lf 114912858316945) (lf 3162439) (lf 1417261)))) (node (node (node (lf 11208302727) (lf 1360113478899417126) (lf 133605361344659) (lf 3178845)) (node (lf 114910844690577) (lf 31339772796951) (lf 14832853205) (lf 119856968712216)) (node (lf 3959644171) (lf 4094107681) (lf 130307833036972) (lf 3959644171)) (node (lf 100617059360903) (lf 1053962173398221003) (lf 3522847) (lf 100617059360903))) (node (node (lf 2885804043) (lf 401455) (lf 16443449557) (lf 3457387)) (node (lf 10403111059) (lf 3825655849) (lf 194620672491619) (lf 1490998)) (node (lf 121506840682651) (lf 56630687899719) (lf 134156727894226) (lf 121506840682651)) (node (lf 15637749927) (lf 14832771277) (lf 3506479) (lf 15637749927))) (node (node (lf 86321394720907) (lf 32439284424723) (lf 118211661586583) (lf 3342709)) (node (lf 5838659603) (lf 1531963) (lf 127008761233574) (lf 1982578)) (node (lf 1318945) (lf 1035941177416278150) (lf 206715166064696) (lf 1318945)) (node (lf 10994736881380184383498) (lf 114363102478534) (lf 3375425) (lf 10994736881380184383498))) (node (node (lf 81605370723237347941498886) (lf 1089973376486105234) (lf 51133398278219) (lf 3539327)) (node (lf 84122774184073) (lf 102816283967642) (lf 1630362445917274154) (lf 84122774184073)) (node (lf 1368103) (lf 58829979639883) (lf 3326211) (lf 1368103)) (node (lf 7315267629) (lf 1728595) (lf 3342667) (lf 7315267629))))) (node (node (node (node (lf 1204359) (lf 15906218155) (lf 50033618214931) (lf 3293523)) (node (lf 113811198713999) (lf 7852204085) (lf 12765570287405265141786) (lf 113259361976336)) (node (lf 6789122479188201341064) (lf 4094074909) (lf 129758144512202) (lf 6789122479188201341064)) (node (lf 56628003266567) (lf 12175328513094859710474) (lf 3514795) (lf 56628003266567))) (node (node (lf 13355901063) (lf 96218744414351) (lf 1744981) (lf 3514795)) (node (lf 7674638256168252850312) (lf 1396146124410372118) (lf 14832803997) (lf 119857237147676)) (node (lf 102814874558603) (lf 175925887369248) (lf 202317119488048) (lf 102814874558603)) (node (lf 1035923583082487942) (lf 5436448843) (lf 3309861) (lf 1035923583082487942))) (node (node (lf 9597722763) (lf 401449) (lf 1761367) (lf 3375473)) (node (lf 14161436819) (lf 466997) (lf 16242229475) (lf 126456320278586)) (node (lf 8117414157133615939724) (lf 12027736546106405347334) (lf 7852679253) (lf 8117414157133615939724)) (node (lf 15637881001) (lf 1695823) (lf 3359031) (lf 15637881001))) (node (node (lf 112711552868493) (lf 102816619602099) (lf 118211594469526) (lf 3473785)) (node (lf 100615582834835) (lf 11584825526706189451290) (lf 860233) (lf 100615582834835)) (node (lf 270361) (lf 14564270279) (lf 1941725) (lf 270361)) (node (lf 102816082649227) (lf 1712209) (lf 3547567) (lf 102816082649227)))) (node (node (node (lf 1543626759) (lf 12684992653) (lf 120410953392339) (lf 3490135)) (node (lf 927820697673220230) (lf 12148170901) (lf 120960977617098) (lf 126453501706256)) (node (lf 7969822190145161560200) (lf 12685107381) (lf 1941613) (lf 7969822190145161560200)) (node (lf 10847144912192706764806) (lf 129207314784459) (lf 3490065) (lf 10847144912192706764806))) (node (node (lf 92919001325703) (lf 96768768688270) (lf 7852466261) (lf 3359079)) (node (lf 3422740499) (lf 101167352135846) (lf 6376087631) (lf 100067235512366)) (node (lf 120409073868939) (lf 1679561) (lf 1666395641519816754) (lf 120409073868939)) (node (lf 3825541159) (lf 6241787981) (lf 3309863) (lf 3825541159))) (node (node (lf 10403045515) (lf 97318457409704) (lf 12617996333166656897094) (lf 3539313)) (node (lf 99516339658901) (lf 3825541145) (lf 1612345848116297766) (lf 126457662455886)) (node (lf 2214813711) (lf 127008023060679) (lf 16443662517) (lf 2214813711)) (node (lf 58827026571307) (lf 12322848423588720623686) (lf 3522871) (lf 58827026571307))) (node (node (lf 1140973575) (lf 133603213615283) (lf 5973401625) (lf 3416479)) (node (lf 118209782161559) (lf 103916399648939) (lf 15638249640) (lf 118209782161559)) (node (lf 10805805200) (lf 15638077641) (lf 3129438) (lf 10805805200)) (node (lf 837765199746654346) (lf 5436448785) (lf 3260741) (lf 837765199746654346)))) (node (node (node (lf 4765048839) (lf 26941189349391) (lf 133605361377491) (lf 3440987)) (node (lf 114910844559503) (lf 16443187381) (lf 120410617757850) (lf 100065759117336)) (node (lf 50031738724379) (lf 12685058205) (lf 15906726093) (lf 50031738724379)) (node (lf 100616656707719) (lf 120410416439435) (lf 3440927) (lf 100616656707719))) (node (node (lf 900812294115631238) (lf 3288719401) (lf 16443416787) (lf 3359083)) (node (lf 10403094675) (lf 100617260679318) (lf 778319) (lf 113261912113206)) (node (lf 981886983818403978) (lf 1630279) (lf 134706483716275) (lf 981886983818403978)) (node (lf 11879653543) (lf 14832738507) (lf 3408175) (lf 11879653543))) (node (node (lf 13624369291) (lf 1466419) (lf 119311441748167) (lf 3539315)) (node (lf 3691192343) (lf 101717040857240) (lf 127558852821190) (lf 128657491050586)) (node (lf 1288081172622163982) (lf 127007486173319) (lf 206715971502168) (lf 1288081172622163982)) (node (lf 58827831861259) (lf 114912858300615) (lf 3522875) (lf 58827831861259))) (node (node (lf 3154239495) (lf 133603213598867) (lf 119311374647496) (lf 3441023)) (node (lf 963853893275631750) (lf 103366643826858) (lf 58830516477995) (lf 963853893275631750)) (node (lf 1482921) (lf 1663051) (lf 3227907) (lf 1482921)) (node (lf 3288703019) (lf 114912858284177) (lf 3211591) (lf 3288703019)))) (node (node (node (lf 10134610055) (lf 1360113478899417102) (lf 981902380739747986) (lf 3244381)) (node (lf 6493974569610265067656) (lf 30239992635415) (lf 121510733455517) (lf 1245208)) (node (lf 6107127819) (lf 4094042145) (lf 7315726417) (lf 6107127819)) (node (lf 127005875364007) (lf 981897982156300426) (lf 3178789) (lf 127005875364007))) (node (node (lf 5033287691) (lf 3288719377) (lf 14564368533) (lf 3539307)) (node (lf 12013723795) (lf 466999) (lf 194621209362531) (lf 126456051843126)) (node (lf 121506572230797) (lf 56630687948871) (lf 134156727894194) (lf 121506572230797)) (node (lf 12416589993) (lf 15906513101) (lf 3522863) (lf 12416589993))) (node (node (lf 112709673787531) (lf 63225878470707) (lf 118761685926086) (lf 3252619)) (node (lf 3691175943) (lf 33539064487979) (lf 1908841) (lf 128658296356966)) (node (lf 2214830105) (lf 1035945575462789254) (lf 1693417238545760312) (lf 2214830105)) (node (lf 102816082665643) (lf 936862535504150670) (lf 3440961) (lf 102816082665643))) (node (node (lf 96216999387275) (lf 3825639475) (lf 50033349713947) (lf 83572547584016)) (node (lf 119307280507029) (lf 1548349) (lf 1630361895557480490) (lf 119307280507029)) (node (lf 30239724216359) (lf 50033081278475) (lf 3350935) (lf 30239724216359)) (node (lf 7315365933) (lf 50033618231379) (lf 3408207) (lf 7315365933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ac2370c41708bd 0xcd2371c68d047e 0xf8c1c586e586da 0xd941f046e787ca) (w 0x3b400546e987ca 0x117c232841b0dd7 0xe641c583350692 0x1bbe37185268ddb)) (q (w 0x1acc3478071043d 0x162c2da862f099a 0x1ace37185270c8e 0x164a317c6730c5d) (w 0x1bce2ee86f18ce6 0x1bd631886650b71 0x3d237bc4e10db1 0x19cc2ee46f98012))) (q (q (w 0x1bf609081548df7 0x1aca046c0510119 0x73404683e107ce 0x1bfe05e82f88d67) (w 0x144033800b03de 0x1acc1fa83e1078a 0x142c28384b90dee 0xfd41f040678716)) (q (w 0x15642c286668d67 0x1af426682bf0c66 0x16242f246678db2 0xca42c385e28bcb) (w 0x1bdc33345e38b36 0x7ac00580f10ccf 0x14d429b846300ce 0xe2c28585070972)))) (q (q (q (w 0xd4c1a48355066a 0x158c2b08545066e 0x19e234854d0aca 0x177c380c6650cc5) (w 0x198c33286488e07 0x9242ac87058a4e 0x1af434686f7057e 0x13741f183e707ee)) (q (w 0xcd401280f3003e 0x141c1cc838b0016 0x117c232841b0a6a 0x15842a2846900ce) (w 0x92419440678a9a 0xf8c1fb81670d1a 0x4843624707803e 0x12c40b381550e13))) (q (q (w 0x1c1c00580bd05f2 0xe541c586d5066a 0x11e2385c0d50732 0xf7429a845f06da) (w 0x1c362a685610a0e 0x16742ad85890cd1 0x1c1c00580bf0e16 0xcd41cc82cd0a8a)) (q (w 0x130c26b47078716 0x1c4626f86f70e1f 0x21435886e3043d 0x106c035800b0116) (w 0x1c1c23284670dce 0x15942b08509039a 0x177c330858b0b6a 0x1c442af86630b06))))) (q (q (q (q (w 0x19c34f82cd0a8a 0x1c1e38683990a9a 0x14d429b870b08cd 0x160c2c985df0e0e) (w 0x157c33086630b16 0x151434f82cd0e1a 0x1c44033854d0aca 0xe2c028850a8abf)) (q (w 0x3a407683350016 0x117c23384750dce 0x1c1e23a83348dcf 0x14d4283838b0dda) (w 0x1b9e2a685610dce 0x1982376c6730b69 0x13842ab470b8de2 0x1c4e33d856e8e1b))) (q (q (w 0x1c5e2cd87158b0e 0x19c42b7471982b2 0x1c76330871b8b16 0x157a38fc6730cc1) (w 0x18bc330455f8dce 0x1b9e270870d099a 0x156a2e8c6730ba1 0x161431947218e3a)) (q (w 0xac2392c4d30e47 0x7840d347278372 0xadc15881b902f6 0x12e437386d88e53) (w 0xd2419a838b0a0e 0x19c2af833706a6 0x19e2a685610a8a 0x2a2afc71d0e19)))) (q (q (q (w 0x78401081a504ea 0x6f41b7817b07c6 0x1b9e1a584dd09ae 0x123a38fc71f0b8d) (w 0x1c2c0aa472b872a 0x19c369470b8ab2 0x1cb615c82b080cf 0x123a397c1bd09e1)) (q (w 0x7c1f14731882e 0x1cd61da86e48e67 0x19cc323473787c6 0x13842b785270ce2) (w 0x1cee19783a28e73 0xcd2033c0670db5 0x1cfe1fa873d87ee 0x1d061f286e906bd))) (q (q (w 0x142c28380510986 0x199a3a1c0050732 0x141c25c8537056e 0xa401383350716) (w 0x151419b8357069a 0x111c3a1800b0a9a 0x16242ce46678ac2 0xf8c1c5873c8b3b)) (q (w 0x190a39ec08507ca 0x14542d186438cbe 0x190c2f6474582e6 0x163a321c32d0a2a) (w 0x7a4119458f8c4e 0x1d260c2821c8e8f 0xe5424785350a0d 0x1b123a5c5630ac2)))))) (q (q (q (q (q (w 0x4840e6874d85f6 0x5a40ab821f0222 0xf8c035808b0d62 0x16d4324852707ce) (w 0x198c2c585830b26 0x191a2c9c2490cc2 0x734293821d0dda 0x1ac41f1850907ce)) (q (w 0x5f40ce80210a6e 0x1af407582b50562 0x11bc15c82bf0d3e 0x12b42c9870d0ab2) (w 0x1c4436c86d50492 0x2c3a585650a8a 0x199c2b084470e86 0x16d613982f68b27))) (q (q (w 0x199c39e85930d19 0x19c22387430016 0x164e2a686db0ac2 0x150c0de86e709e1) (w 0x130c26b84dd0a12 0x1534333841f0b26 0x1b6c3a1874b0a9e 0x164e2b08067088e)) (q (w 0x1ac4324c23d0651 0x198c2c185df0ccf 0xb6c084815d0ab2 0x7840d282b10572) (w 0xdc406080bb02f6 0x150c26f81bd06e6 0xd2c37384d709ba 0x130c283838b066a)))) (q (q (q (w 0x1d0c2a7854d0a8a 0x2ee0038561088e 0x39c39446638db2 0x15bc2c4867c8dcf) (w 0x16ec32685988e23 0x1d0e19b83e48e7b 0x95c34f86e70d79 0x1564176846f057e)) (q (w 0x160433085d30e1a 0x15bc33886750b16 0x73400385450242 0x38c38546e7895a) (w 0x1ca40b186bd057e 0x44409180bd0d52 0x1b9c362827705f2 0x151437b86d5095a))) (q (q (w 0x1c3a5854f0aca 0x133205dc6630176 0x18c438684870892 0x16042c186610c2a) (w 0x19c433a86770b16 0x1b5425681210ade 0xbdc36286d90dee 0x12e4261853706ee)) (q (w 0x164c05d85090a16 0x158403385650a8a 0x15ba033c6db0e96 0x3b423240bb8cee) (w 0x158609081568a6f 0x12522c0c73707c9 0x71c157458b809e 0x1bba2c9c19909b6))))) (q (q (q (q (w 0x12c436a466389c2 0x1b9e0e9821e8cef 0x149a377c1690d19 0x68426d470b8aaa) (w 0x1cde13b800a8e53 0x98c2cf866b0b81 0xafc150426382e6 0x8e427485228b83)) (q (w 0xd941b684648473 0x1d3e39e81568e97 0x17723a8c28b04f1 0x16e411047538ba2) (w 0x1d5621987348b73 0x13623abc65f0bd9 0x1bcc0ac4759833e 0xc5417c46f3864e))) (q (q (w 0x1d7616981068eb7 0x180a3afc64d0c01 0x16f62de86038c4e 0x174a2c1c5830b91) (w 0xd4c1ee45c98cde 0x1c4638885ce8ec3 0x1d8e25083890929 0x16ea383c4730e0d)) (q (w 0x178411087658b0a 0x4dc00481348ecf 0x4de33985c6826b 0xc9a2e3c71f0549) (w 0x161c2e647698bca 0x18323b5c59b054a 0x1db62cb860d8cca 0x19cc305476f88a6)))) (q (q (q (w 0x160c2cb460b8cc2 0x16ec32686788ee3 0x1dce11085bb8ade 0xada2dfc5890b7d) (w 0x128419a4775833e 0x161e2c3859a8eef 0x170a2cdc2bf0d79 0x15e62d282650af2)) (q (w 0x16a22e1c5e90659 0x12522bfc1730afe 0x15417b45a9872e 0x7a4115477985f2) (w 0x1df60f4850a8ef7 0x18523bfc4c30a11 0xd241f147818cde 0x1e161cb848e8f07))) (q (q (w 0x19c23c3c19f0465 0x19c62b783270df6 0x56237dc4e109a1 0x12d436945e38bc6) (w 0x1e2e25d86da8f13 0x79c117478d8dba 0x5623c8c0890f1f 0x118a39ec2210e7a)) (q (w 0x19ea3c9c4730826 0x1614325467b8c4e 0xcc419983fa8f2b 0x18de33986368f2f) (w 0xb5a3ccc35707c5 0x195216bc2d902ee 0xed41d142d98cca 0x1e6e1f183e50cab))))))) (q (q (q (q (q (q (w 0x12e0258051013d 0xb52328c6730ca1 0xe82339c17502f2 0x1e762498497076e) (w 0x15723cfc1c706e9 0xa4c17c47a18cc2 0x1d4c17447a38516 0x19ac2b847a5864a)) (q (w 0x5cc001859f0f4f 0x1eae0e781d50f53 0x194a3d6c4df0ab1 0x194433046538cde) (w 0x1ec60e982228f5f 0xab23d9c43f01a5 0x15c400147b584ae 0x9c1f145718ae6))) (q (q (w 0xa9438f855c8ae7 0x7ce10081f28e3f 0xbb22dbc66f0b6d 0x16242eb47b784be) (w 0x175e2c285ca8b13 0x1ee602a80570a19 0x14323ddc39507c9 0x1e823dec05100a6)) (q (w 0x13842ae47a189c2 0x16162c285e08f7f 0xe542f0c4b70d99 0x73411947c18cee) (w 0x1e9618287a48f87 0x1e922c2c5850c95 0x12743bb464b84be 0x124a3d2c48f0eef)))) (q (q (q (w 0xd243bb47c5825a 0x193431e47c7891e 0x1edc27f85d50c7b 0x175636e86c503a6) (w 0x1f261018209045d 0x18ca3e5c1b7045d 0x97c17445d78bae 0x1f360e984fc8c67)) (q (w 0x10823e7c66f0c71 0x16dc31c47d1886e 0x125a2dbc4ff043e 0x137c2ae4639872a) (w 0x118c1b3835c8fa7 0x105c24b47d588ce 0x18c633286308faf 0xf92332c727034d))) (q (q (w 0x13c1f0472786a6 0x9401484668fb3 0x1f7621d83348fb7 0x1f7e1de874b08c6) (w 0x1f86010802907bd 0x118a3f1c02908c9 0xedc24947e586ce 0x1fa60bc82548fcf)) (q (w 0x119a3aac75508c9 0x95c15b47eb86aa 0x1fbe0ba82da8fdb 0x946129817504a1) (w 0x94e26885d70549 0x87a268c63d09f9 0x6e40d344fd8eca 0xc3d385e88baf))))) (q (q (q (q (w 0x9743d445e9865a 0x12e429f47a784b2 0x1fce13982b68fe3 0xd6a3fac27305f9) (w 0x15c1f247f786ce 0x1fee20b84628ff3 0x1ff6250838f0929 0x14f229bc7070a6d)) (q (w 0xe541ee47ff8882 0x1f963f284669003 0x1abe35780710d05 0x125a2bcc57902e5) (w 0x3640aa47e78fce 0x9cc2a14803896a 0x201e13482b0900b 0x19d2404c66f0b29))) (q (q (w 0x15bc240880b8f02 0xde41bf85e8901b 0xdbc1b284da901f 0x204e261853c9023) (w 0x124c24780570741 0xa4429c8550902b 0x13fc1728532902f 0x1856404861485cb)) (q (w 0xfcc19687570c09 0x101c1ff85e887e7 0x19e633c856e8c0b 0x454242464d8c9a) (w 0x1c5430c475786fa 0x202608981548e2b 0x8ca40cc35308cd 0x15c3ec47cb8f96)))) (q (q (q (w 0x19d633a856e8fb3 0xe1c2be85db0bf9 0x145c28343878006 0x1c7638e855c9037) (w 0x150240ec2730a7d 0x1c44151481f84ae 0xf5432686008e23 0x19362a2881e8c03)) (q (w 0xbea40fc71702a9 0x1dc4151482185fe 0x1dbe3b781549047 0x19d2412c1ed0fe9) (w 0x19ec307466f8cde 0x1c5c37e467b8ade 0x65c16982b48e2f 0x17ce2f9832c904f))) (q (q (w 0x19f2307c6270c1d 0x20a62b782ed0b12 0x118a2e7c5e70b9d 0xf722f3c45f004e) (w 0xf92415c3e10046 0x1fac1aa882d803e 0x20c62e782a6905f 0x20ce2f3835d08bd)) (q (w 0xabc1588025034d 0x20de28b8334906b 0x133241cc0e302a9 0x6fc15a483b89c2) (w 0x20fe06082b0907b 0x1362420c027056d 0x17b419648438332 0x21161ab84dc8bdb)))))) (q (q (q (q (q (w 0x1cbe26b872f09b9 0xbac2e9c66f0ba5 0xa6614c82f88cdf 0xbb2423c02107c5) (w 0xb405042ed8242 0x212e25c84cc9093 0x11e2426c1210909 0x213e22f846701de)) (q (w 0x190a2f8c5f10659 0x189c30c41fd83fa 0x189e09784968c33 0xa8a321c005073d) (w 0x344222485181c6 0x174e2e982e8888b 0x14242838059073d 0x15bc405848290a7))) (q (q (w 0x117a42ac1171017 0x3a43c9485786a6 0x1bf625886fc8f27 0xa413c0eb104d) (w 0x15f4001457b8af6 0x15d62ba80028afb 0x5ca001c5770005 0x16840b945778b3e)) (q (w 0x16862d181728b3f 0x5ca2d1c5a502e5 0x17ac19641738b4e 0xcb62f7832c8b4b) (w 0x17d22b7c67d0add 0x19ac2d545a78cd6 0x15d633685748b57 0x16922cfc66d0b3d)))) (q (q (q (w 0x197c32c45a58cda 0xe32f80028bd7 0x17b22d0c65f0b41 0x191431445ed8cbe) (w 0x168e32285a28bdf 0x181a196c6450659 0x18942bd45f58c4a 0x17c631285f08af7)) (q (w 0x205a2bec5db0af9 0x12d441c45db886e 0x11b423585f08c0f 0x189618283248be3) (w 0xbf417c820303e1 0x191638d85dc8c53 0x1ffa2e2c57b0b89 0x10dc2a14659886a))) (q (q (w 0x14c1d1465f8a7e 0x17a2335c3e307ba 0x149219cc3410672 0x1914194466d8f2a) (w 0x1ffe0e384f08cfb 0xc9a40bc77903e1 0x1c0c2ae4839846a 0xb2c13147038652)) (q (w 0x1fc612b87f090b3 0x2a322c6450649 0xff4231485b8042 0xca42c2852690bb) (w 0x217e01184668b0b 0xcd2406c37d1019 0x1112430c4a70952 0x108a431c54d0822))))) (q (q (q (q (w 0x2196232845f0182 0x12fc20585f50c55 0x17d626185068817 0xa1e2ae82870a95) (w 0x219e2a684110a79 0x1192143c2870aad 0x153c29f455781de 0xebc1d483ce90d3)) (q (w 0xe861dc83a090d7 0x7f2436c3bb0141 0x138429085270766 0x21be19b846483fb) (w 0xece1d983a909f1 0x1542438c34f08bd 0xda426c48738522 0x4ac17c436989ba))) (q (q (w 0x17d41db885290eb 0xd6423248778986 0xbec146827a90f3 0x95c151487b85fa) (w 0x21fe09382fa90fb 0x32c064488183da 0x125406284209107 0x221e19f844e910b)) (q (w 0x2226198834f10c9 0xaba445c3770929 0x15fc32e488d84e6 0x128c24f8334911f) (w 0x16842d881da9123 0x135c01481a483b7 0xa2c13e45b189b2 0x1152449c2b7056a)))) (q (q (q (w 0x7ba44ac40901ba 0x141c286851b00aa 0x10ec1de86e48a37 0x2216442848e8dcb) (w 0x1ed244bc1250925 0xe3c40d47b58572 0xbec061827a9037 0xb64296489985ee)) (q (w 0xcc086489b8176 0x19ec2028886913b 0x9cc0f282f68cf7 0x227e20e8542910f) (w 0xbe2450c3bd0669 0x18c04f48a384e6 0x229e1a984d6914b 0x2212454c4330e55))) (q (q (w 0xe2c19a48ab8712 0x7be10381ee915b 0x1cce1aa873308c9 0x22aa457c08107c9) (w 0x1441f048ab8666 0x22ce1cc850d1163 0x15b2454c43b1151 0x33406448b58bb6)) (q (w 0x22e61b8872e916f 0x12aa2fbc5a50bed 0x91c2bf48bb8662 0x60c26748bd8486) (w 0x38c0ac44e589ca 0x23061db87dc917f 0x118a461c39907c1 0x1aca462c41b01e2)))))))) (q (q (q (q (q (q (q (w 0xe2c1ee46b38716 0xcbc1998476918f 0x232e07186fc9193 0x14ca466c27705f9) (w 0xd5c1f248cf84ae 0x75e0eb84fe91a3 0x136a44bc41d112d 0x108a469c1a306ae)) (q (w 0x30442b48d58866 0x206246bc35308ca 0x135a46cc0c5017a 0xc1417548b99172) (w 0x23761df833491b7 0xbe246fc40508a1 0x1c6c3d048e18e6e 0xdc40e184f091c7))) (q (q (w 0x239e261872e91cb 0x2a474c59b0ab1 0x1192475c0250182 0x7a417e48ed86aa) (w 0x23c6261850c91df 0x23ce1f283f50745 0xd5423284330b01 0xb1419248f58fd6)) (q (w 0xa3417e48f78602 0x4ac17d48f985f6 0x10f4219853c91f7 0x23fe041823091fb) (w 0x23f2480c1e905f5 0x2241f249038986 0x1f2c0d48232920b 0x242601f8386920f)))) (q (q (q (w 0x7ce11881f30465 0x242e24a80c5091d 0xe7a486c19509b1 0x243e28685090772) (w 0x1c0e11e84e10e05 0x2de0a380b70295 0xbda488c1950455 0x55a489c2fb0186)) (q (w 0xcd248ac1150962 0x1ddc24a49178696 0xd5433b800b009e 0x1e242f083db0692) (w 0x7341e1850a9233 0xbac39587c1066a 0x15042e884c5087a 0xc9436e85dd0a86))) (q (q (w 0x236406181110c96 0x2f4233834908c6 0x58c3c485e10832 0x1b1409286a9060a) (w 0x1af42cd8677025a 0x141c3a588dc85d7 0x1fb435e45d19002 0x1fb617f83268c97)) (q (w 0x88429981850c95 0x193c32385bf0ca2 0x246e05e800a8c97 0x2141ef491d8922) (w 0x2141f1491f86aa 0x1ddc249492186aa 0x249621d84929247 0x3cc0054927866a))))) (q (q (q (q (w 0x24ae3c4892981e2 0x18bc330872d0f7d 0x2472317c4e1099a 0x19dc2f08789105e) (w 0x1b9402784908e5b 0x12461cb83dd07ca 0x2a396c6e50e59 0x22ca3dfc0890116)) (q (w 0xd240058335077e 0x1784283878906aa 0x1b9422f482f8f82 0x1f1c459c72b1002) (w 0x7c028800a8f8f 0x143441785d107ca 0x106420b840f098e 0x17843c487c10f8e))) (q (q (w 0x16842fd47c78cee 0x144c1c282830b43 0x14b429981810a22 0x194410e84fb09fe) (w 0x193c32385bf0c6e 0x191c28785248bf7 0x119231bc6ed0a16 0x882328c45f11d6)) (q (w 0x5f438f46378c6e 0x1bb626b84dd09be 0x4dc26d86610fa5 0x2fc00582a30fb6) (w 0x1bb4264854104ae 0x11cc21e869f0586 0x1af423480d51166 0xd4c42b84911256)))) (q (q (q (w 0x17843c488190cee 0x156c0be85c68ddb 0xcd41b884db0586 0x1f5c2a083890a8a) (w 0x24ac35e846901aa 0x3a434f80bf11b2 0x1bb42c0801f0016 0x19dc1a988570922)) (q (w 0x156e2f087891032 0xcd41c4872d0ec1 0x156c26484d706e2 0x215c45984910dda) (w 0x17843c483531032 0x1cb41ee455b8cee 0x1e2422f849108ce 0x15b22e3c5e10cee))) (q (q (w 0x8cc0ef82f10a3a 0x1f14249800b003e 0x61412f86b10d8a 0x156c36c82a50546) (w 0x1af416180d51166 0x1a7c23384911256 0x17842e383890e0e 0x117c21e843b0cee)) (q (w 0x4dc3d046ed8f12 0x1bb2396c469026f 0x35439682a502fa 0x124449586bd0586) (w 0xe24383869f08ce 0x19dc36e845f0b8e 0x156c36c87890bc2 0x1f142b582f88ddb)))))) (q (q (q (q (q (w 0x4dc151825f0d8a 0x7c00580bd017e 0x1b6436e86ed0b02 0xb0c06a84690ab6) (w 0x119c248892b0d7a 0x171c1c487070d3e 0x1e2422f86770bc2 0x171e00f800a826f)) (q (w 0x23f42a18581017e 0x119c2628491026e 0x17843c488b308be 0x1e9209bc55b0cee) (w 0x4dc1a484918712 0x1bb633b87890bc2 0x2a396c55b0f8d 0x196423180bf0f0a))) (q (q (w 0x1cb426288fd0cbe 0x156c33b86ed066a 0x178409b834906aa 0x249423146598f12) (w 0x1ac2376c0bf0186 0x1b1408985d5120e 0x1af436c878d0db6 0x8d43f645d585fa)) (q (w 0x1eda396c23105f2 0x1ac439686c50226 0x18c4269817d030a 0x18fc31d85e50b12) (w 0xf6c2ea81cd09fe 0x57c24b86bd06ee 0x118c35480bd1256 0x1b7419b843b093e)))) (q (q (q (w 0x1b6432c878d0db6 0x1bb43c9869f0ab6 0x178409b83550016 0x18ba0afc7890cee) (w 0x2f4175846308d2 0x19dc376815f0926 0x1b6432c878d066e 0x4dc1aa800b0ab6)) (q (w 0x1e920afc5e10f12 0xd2433b815f072e 0x57e3c485e1026e 0x125c23180551235) (w 0x57c3e088a90a1a 0x1e2409b83550cee 0x156c32c84c70bc2 0x57c248833482bf))) (q (q (w 0x19dc3c481370692 0x1ebc29641378bc2 0x192c331415f8e1a 0x1e2420b86dd07fa) (w 0x1b8c35881370cee 0x132c26385d10f1a 0xf9c0358459082e 0x21424683dd0042)) (q (w 0x1064027800b0116 0x115c33b840f0b02 0xbae2f081370f12 0x193c0e685bf043d) (w 0x137c26485270a16 0xbac36c84db09ba 0x2141df86b10dc6 0x2c19a808b0042))))) (q (q (q (q (w 0x1ac02783e706da 0x1784246858107ba 0x19dc20784170832 0xbae09b878908ae) (w 0xf6e33b87c10929 0x4dc3c484571171 0x17843df85808923 0x115c33b840f0832)) (q (w 0x178224fc1370f12 0x14b617586770b52 0xff437b864b0a4d 0x1e3435884590dba) (w 0x105c26484910db2 0xf6c3c48677026e 0x156e24f86e305d6 0x17cc2bf82cf0e05))) (q (q (w 0x5940af85470a92 0x16dc38381cf0d3e 0xfc41ee83770712 0x1b8c2ad83e707de) (w 0x2c01080850d1a 0x10641fe85e10a5a 0x1ac422b84690dba 0x1b643c686db093e)) (q (w 0x4dc20b84c90922 0xbac1ed87890cee 0x103c2f0858100d6 0x4dc3c484570cee) (w 0x73e2c5800a82bf 0xb3e23283e5003e 0x1e2433b81370832 0x18d2175c5e102be)))) (q (q (q (w 0x133418282490ed2 0x1b1435481610dee 0x1e3424a812f0252 0x1b64263800b105e) (w 0xbac19b835306aa 0x10642f083f50d1a 0x4dc2078335082e 0xf82175c6770f12)) (q (w 0x17841758733039e 0x1e2433b81370832 0xd2416741cf82be 0x4dc20c85e1039e) (w 0x73e0af86770f12 0x195c2e782c30545 0x1a7c36e83fd0a66 0x35420c800b0a6e))) (q (q (w 0x1e34232892b0d7a 0xd2432888110db2 0xe5c2078389066a 0x4dc20b815f0bc2) (w 0x73c3e087890cee 0x18fc2f2872c859f 0x73410184ff03e2 0x97c36282fd05f2)) (q (w 0x5943c682cf04ae 0xfdc408868d0db2 0x12341bb84170dba 0x1a7c32887c10db6) (w 0x1064005801f0a6e 0xd24232892b0d7a 0x4dc2078389066a 0x73c1cb815f0f12))))))) (q (q (q (q (q (q (w 0x2c39985e10cee 0x17840af81cf072e 0x1e2433b81370832 0xf7448c83e082bf) (w 0x12243c484190bc2 0x73e33b813702be 0x17ec0e9856b0e99 0x1f1c36d86f70a4e)) (q (w 0xff423d83c70db2 0xf9c24584170dba 0xfdc04686e30d62 0x1ba400f800b0072) (w 0xcd43a585e10912 0x73c207815f077a 0x1e2433b81370832 0x13240be8636859f))) (q (q (w 0xdbc1f384d71022 0x1f1c3c682ce85d7 0x7c04682eb0db2 0xd2424484170dd2) (w 0x1ac403886e30e96 0xef419a83f70d1a 0x1e2409b840f02be 0x2362f081cf0cee)) (q (w 0xd2404687bf07c9 0x12240e783bd066a 0x4dc20c840f02be 0x2363c485e10cee) (w 0x2a09bc8d508c9 0x10d4450415f817e 0xd940e7c497092a 0x14f41488278859f)))) (q (q (q (w 0x19541f142eb8a86 0xfbe3aa83e287b7 0x150a1f8c4190fa9 0xa442a14489882e) (w 0x1ea2148c4170a7a 0x9e42a1449183f2 0x21ea148c4170522 0xd9c493449f83ce)) (q (w 0x14b623384630fce 0x6922adc19f0569 0x69626b84dd037a 0xd543f5843308c9) (w 0x14340f7850689af 0x162e1a984dc83df 0xb3e1f282cf07c1 0xac22d4c3530349))) (q (q (w 0x69c0bb81b904fa 0x6043d445b79126 0x97c2984187830e 0x17562fb83448ba3) (w 0x872298c6530a61 0x97c15045e18b7e 0x1c9c1f788188bef 0x115c2c043ef86a6)) (q (w 0x11a443745fb8866 0x8401184dc8c5f 0x18de1a784648c6b 0x125231dc4a50929) (w 0x18fe3138421086a 0x1b62325c4350841 0x3042a04655830a 0x19661b3835e8caf))))) (q (q (q (q (w 0x1432331c2f3056d 0x1a1a1dcc5090772 0xf4a33bc07b00e2 0x16ec11143d3867e) (w 0x1a1e03d87188447 0x114232ac6550d79 0x35c2f146ed81c6 0x1cb62bd85b28bc7)) (q (w 0x13c42d41d983b2 0x244c3a5c22f0456 0x10d4211474d85f6 0x3ac15b448b8916) (w 0xd5c0154755833a 0xd6e1b4835a8ed3 0x13623c2c4c309b9 0xa4c17b47898986))) (q (q (w 0x6fc0dc822a8f1b 0x1ebe18988988f43 0x14223dbc435083d 0x1f060f087bf8a32) (w 0x1f160ef87c905f5 0x8a23c6c28b0f19 0xf3a3e3c1bf0372 0x106c3ea47d386fa)) (q (w 0x1fb60ce82b68fb7 0x41a417c4bb0d7d 0x243a3d9c10d0f66 0x684118485b83d2) (w 0x64e0c988fe90df 0x226600f80250461 0x22861cd81290929 0x22ce28480590a0d)))) (q (q (q (w 0x148a38dc08d0e35 0x23f611e88d589c2 0x23ea487c0350211 0x15c09848fb862a) (w 0x246e1be84849233 0x13c248ec12b0925 0x249e0e3892586e2 0x1c3a495c1d309f5)) (q (w 0x21a2387c37106ce 0x15c09c492d84d6 0x24c61ca83e0925f 0x1c9625d87250cf1) (w 0x1a7a499c36f09e1 0x24de369893588de 0x8aa49cc4c50a85 0x2fc13e493b80a2))) (q (q (w 0x8c249ec2b5055e 0x6f4118493b9276 0xe8c374493f8386 0x33c0874941865e) (w 0x251603d86b69287 0x2132245c0c50915 0x12d4376484d8962 0x12b625688de8ddb)) (q (w 0x1d5a3f6c0f30fd9 0x11cc4314757895e 0x1586258856090c7 0x22fa44ac4b51129) (w 0x12bc33d44b5896a 0x218e25388628cf7 0x203224fc009093d 0x81c28e480d895e)))))) (q (q (q (q (q (w 0xc2c6807c840f 0x1f600f885e8007 0x4c22c6c19d1125 0x133a098c005000e) (w 0xd74232485f8976 0x237e0628542917f 0x1d2a4a3c94106bd 0xda4278494980aa)) (q (w 0x354156494b89b2 0x1a341f686cc929b 0x253e045857287db 0x13724a8c4e10dbd) (w 0xe643a0435b86b6 0x12b43694953800a 0x13fa4aac6dd0daa 0x10cc085495786fa))) (q (q (w 0x4ca066c0cd0192 0x13c0474959817a 0x257607782b092b7 0x17624afc26702f5) (w 0x15c09945a38b46 0x23422ecc91305f6 0x105c29e48d18116 0x258e20b85e692c3)) (q (w 0xad24b2c12b0929 0x941584967804e 0xac24b4c273111a 0x25ae012819712be) (w 0x118c23383670fb9 0x8400f82b48fbb 0xbf402787c892db 0xddc24b47c985ee)))) (q (q (q (w 0x25c60cf82ae92df 0xa8a4b9c12d0e95 0x1e840bd497584be 0xc3c17c49778f1a) (w 0xa6614c881c92f3 0x133a489c1df1225 0x9a415746f58dea 0x25f608986a692f7)) (q (w 0x25fe366837d0da9 0x1a6a4bec12112f9 0x94a34dc0e301ae 0x74c3604253830a) (w 0x45435249818d6a 0x1a5c06c86b89307 0x594346469b8d36 0x87c2de83d082cb))) (q (q (w 0x1ae62f0856e8b7b 0x1b82296c4170a59 0xa92370c36506da 0x15143f8498581c6) (w 0x18c42ac85c1099e 0x21a23f8c7010b06 0x7943df498784de 0x262611e83268f7f)) (q (w 0xac24b5c96b0569 0x195a4c5c2750cae 0x3a4375465782be 0x263e03d86cc931b) (w 0x17424aac60f12a9 0x61436f45d1880a 0x1b7e11086e70d82 0x93a4c8c1bf049d))))) (q (q (q (q (w 0x264e05280a10382 0x19f24cac1670d41 0x9cc2a0467d857e 0x31c05f8462932f) (w 0x1fbe0bc87ee9333 0x1a224cdc499028d 0x173c2e0468980e2 0x267638d85dc8b83)) (q (w 0x14324cfc03d03b9 0x267c11049a18736 0x14a449e499f843a 0x26960d088449347) (w 0x87410f8011031d 0x26a64ce8328934f 0x252a4d5c0150319 0x1f224d6c4d9127e))) (q (q (w 0x8c0af47c983ce 0x24fc49d855b055e 0x13744a581c3038e 0x19f23acc759033e) (w 0x16ac4d349af811a 0x1ac1f149a78aee 0x26ce04287989363 0x14824dac0811185)) (q (w 0x1fc3c749b7875e 0x26e61ca890a8f1f 0x7ca4ddc63506b5 0x2044a949bd8116) (w 0x27061cb88ea937f 0x15c24e1c3951055 0x197c20f49c5823a 0x5f411449c78a86)))) (q (q (q (w 0x37c2b849c980d6 0x8b60e6822c9397 0x15da3d6c5450f59 0x18b425e49cd8b56) (w 0x274612f85d2939f 0x15dc4e2c1191389 0x272e06d89ca93a7 0x275603b80730af5)) (q (w 0xb3a4ebc4c306b5 0x276628687bd00aa 0xabc49d889902bd 0x14ca4edc19f0ab6) (w 0x39c00549dd8976 0x210e0e3884293bf 0x24b2159c17d0565 0x10bc2a5492d8986))) (q (q (w 0x19c22a5c5590aba 0xddc1ef49e1847a 0x19d43e784fe93c7 0xa4c15749e58976) (w 0x1ec2b0428d851a 0x1f361be87cc93cf 0x21fa132c5c504c9 0x22c11845c583ce)) (q (w 0x27a611886b090ff 0x8d4035817d0432 0x2ce05982648433 0xca2132c08b10dd) (w 0x208c303486f848a 0x168c185482381c6 0x168e03886f28617 0x8ca4f5c2bb0aed))))))))) (q (q (q (q (q (q (q (q (w 0x8ec2d149ed8116 0x27be03886808b47 0x77c4f8c24b045d 0xafc166869693e7) (w 0x27d603d81588d2f 0x27de12681910461 0x20de41b88ad0a0d 0x5ea456c3a9070d)) (q (w 0x1dca4fcc313061e 0x205c17b4773830a 0x27ee15f8682902f 0xe8602c85030741) (w 0x24f2281c04f0265 0xb8c10f493d8332 0x1b4407186ba93fb 0x24562c389148da3))) (q (q (w 0x1da24ffc1e305f5 0xb407580850346 0x280603181468ed3 0x4ce00280070265) (w 0x25e22f0c23d0bc1 0x2802501c17b12be 0x2dc4974a018632 0x33c083492f878a)) (q (w 0x33c18b8144940b 0x2276169889c940f 0x2572072c59101c9 0x19f22c8c2d104d6) (w 0x48c005467d847a 0x5ea505c1271413 0x1740504a0d85a6 0x24be4978146941f)))) (q (q (q (w 0x284626281a30015 0x292509c2bf0d6d 0x43250ac23500d6 0x10042f44a1785aa) (w 0xbb60e982ec9433 0x286e08f8383090d 0x217a50ec20102f5 0x11fc2994a1f830a)) (q (w 0x5860b086a888ff 0x7ba510c0710d09 0x7c3f94a23872a 0x119c01487d4944b) (w 0xedc02d4a27856a 0x28ae45c84649453 0x1c434581210d09 0x28aa516c15902aa))) (q (q (w 0xe644574a2b86a6 0x28be49983e2915f 0x215c44489c10ec1 0x229c45c872f1266) (w 0x24f2397c94b06a6 0xd4c232493d82ee 0x28c60f6850c9383 0x118c233836708f1)) (q (w 0x1a9408a86c29467 0x1a960738806822b 0x1a9a403c029034d 0x1362404c8090dfa) (w 0x87a51ac1990386 0x12cc1e9474f8e9e 0x12ce25787d287a7 0x1bfa258c4b11435))))) (q (q (q (q (w 0x99c14c46ff817e 0x195e00386568533 0x1a1a2d1c1690b45 0x12bc30044b7896e) (w 0x12be257891a8c03 0x4de03e8023026d 0x1dea343c20103e1 0x9c4005477b8322)) (q (w 0x246e0cf894a8fa7 0xd120b0c1610d19 0x6f439743458bf2 0x6f6453858b1456) (w 0x63a2fcc8710669 0x167c13185ad0002 0x167e08b84ae84c7 0x28ca397c1df02f5))) (q (q (w 0x9d40788541087a 0x1c0a438c41b118a 0x8f410e4703859a 0x9cc33287f2918b) (w 0x286e17f82f48ccb 0x28ae15b80c71125 0x28de17d83131405 0x5ec0c887c71119)) (q (w 0xbf41878313009e 0xc3e13981e70b6a 0x1f1e51b81e31405 0x280e1a487630669) (w 0x16da51bc7d305f1 0x5ac08345b78a52 0xc5c0bd4a398196 0x218450081451477)))) (q (q (q (w 0x28f60658033006a 0x2682519c0fb1465 0x9c417e49a183d6 0x12942494a3f83d2) (w 0x28de18a8a369483 0x227a521c0350141 0x10cc45f489f84ea 0x22c245fc4230662)) (q (w 0x10144ee48b180b2 0x28fe51f800a93bb 0x21ba45fc8bf0fa9 0xb44158486f8596) (w 0x20fe063883e948b 0x291e02b804f0e81 0xe7a46fc0c311bd 0x12ec4ab43d987b2))) (q (q (w 0x292e15c82b29493 0xb3a50cc4091431 0xd5c2634a4d872a 0x141ca87bb03de) (w 0x21160d18844949f 0x26f2528c2730b25 0x6fc39749bd833a 0x1faa529c2310466)) (q (w 0x295600384d70846 0xbf209bc007026d 0x4bc31f4a5783ce 0x10e4084463f8012) (w 0xfc607883f094b3 0x1d9e324823d0ecd 0x24f246bc8d70015 0xe5c31f48439086)))))) (q (q (q (q (q (w 0x24f60f389068c7f 0x424086829501a5 0x8c00f846481a7 0x234090848294b7) (w 0x5960b2869e8907 0x12bc38ac08d0e29 0x1a560b3869494bb 0x88e04681850445)) (q (w 0x60e16081830549 0x1a52160ca5b1091 0x279c36a469582c6 0x279e1a885369093) (w 0x1aa22cfc59f0d51 0x19d43c086db0eae 0x58c3544757811a 0x1b543ab86cc94bf))) (q (q (w 0x25fc42647578932 0x2fc2a14a618db6 0x2982531c46305d6 0x126404686750f02) (w 0x552532c6d514c3 0x4223b5c08d0ed6 0x21da533c0cb01d2 0x21742414a698ace)) (q (w 0x19d440f878101aa 0x217604684990242 0x130c1e188670955 0x217436a4a6b90ee) (w 0x22ee19788ba90bb 0x1aa2536c2c70aed 0x298a42ac08d10aa 0x117c07783371096)))) (q (q (q (w 0x59c1fe869f08c6 0x186431886f70906 0x29a436c87130176 0x217453282dd0932) (w 0xc8a241c6d5011a 0x1d444a1484b847a 0x167c366475184f2 0x126433a87810db6)) (q (w 0x19342e9459f811a 0x45c18283fd0abe 0x23435488550db2 0x11a424c859f14d6) (w 0x1b622afc6d50906 0xb34530870f11c6 0x11a443087070d3e 0x2342af84a90906))) (q (q (w 0x23433844838daa 0x167e04686448abf 0x19163f987e30cc9 0x193634781850d05) (w 0x21e2338c26f0e5d 0x1714470472f9132 0x16ee04685ba8fc7 0x19c617d867105f1)) (q (w 0x7c242ac1a111fd 0x1fca42ec05d00c6 0x2822470c1a301e6 0x23fe2da88a300aa) (w 0x13724a1c3590e51 0x1f8a530c3590342 0x178a3f1c5c51412 0x166c34f823d00f6))))) (q (q (q (q (w 0x1a7c0b3808d0d7a 0x28260f3800a8bc7 0x1d32531c4b903dd 0x1d36192823505fe) (w 0xf0e1e183b70ef9 0x20ce21a843b1065 0x1bd23f8c2bf0fe1 0x11044cb46f58972)) (q (w 0x120c3624441886a 0x2ee04680ba8907 0x150c2e780d510f9 0x20341fe856f0fba) (w 0x1fc243ec08d0932 0x6143f84a6589c2 0x192436c86f70bbe 0xca22efc6bd057e))) (q (q (w 0x297c2ef474d8e9a 0x20cc25583c30d62 0x120c3ab8a6b1176 0x19f6046867c8bbf) (w 0xafc36a887d0db5 0x11d42f14757898a 0x1b6c40683fd0bf2 0x1ac436684990daa)) (q (w 0x1ec53285b88bc7 0x16e636c8185047a 0x4f409f80a104a9 0x1cbc33882330402) (w 0xdc4275837314b6 0x1f8c0d089431022 0xdc63ab86cc84ab 0x21dc43082550bc5)))) (q (q (q (w 0xc542b384a70952 0x1ac212ac5df0906 0x22041cf877d0b72 0x1b3435e825506e2) (w 0x120c18a84a90ace 0xe7c3be42558bbe 0xc5425485c50ace 0xe7e046880a86e3)) (q (w 0x12a645180550b69 0x131420d88e10015 0x158c3bc881d132e 0x95424182730ad6) (w 0x1ec17f86f289d7 0x3cc00584a9047a 0x11e4366864501aa 0x11e604686b110e2))) (q (q (w 0x25722b1c313110d 0x297c23c8591141a 0x22ec53584ab0786 0x13ac2b1844104e6) (w 0x1d3a1e1c2550906 0x27c3778677047a 0x1fcc4c8801d0042 0x3cc4b481cd0d62)) (q (w 0x16d4088813d027e 0xc541b888a311fe 0x13ac24185630786 0x272200ec08d04aa) (w 0xca40ac82a5046a 0x2342f2859d0b9e 0x1fb4078800a827b 0x2340aa4255856e))))))) (q (q (q (q (q (q (w 0x566046815882ab 0x55a1b8c08d089d 0x2340ad4157811a 0xf0e046848482b7) (w 0x114a220c08d0901 0x23422a444f811a 0x1146046845088a7 0xf4222ac08d090d)) (q (w 0x2341e743d1811a 0xf5604683d4879f 0x1c6223cc08d0de5 0x23439e4481811a) (w 0x121604687108907 0x15ba243c08d0e41 0x23433a44ab811a 0x159e046871289d7))) (q (q (w 0x20a22b5c08d0cf1 0x23440f456f811a 0x16e6046886a8b23 0x226a2e2c08d0e49) (w 0x2342de45df811a 0x174e04685d28b7b 0x1ae22f1c08d13c9 0x2343b945f9811a)) (q (w 0x19be046866e8c8b 0x27822d1c08d0b45 0x2344e84675811a 0x19e604688e28cef) (w 0x28b235cc08d1011 0x23438e46f3811a 0x1c4e04687388e23 0x1c5a38cc08d0edd)))) (q (q (q (w 0x2344fa4717811a 0x2c00f8232811b 0x159a38ec2710556 0x8bc3584721922a) (w 0x1cbe307844e8e4b 0x114a39cc02912cd 0x840d4473d8eda 0x55437e89828e9f)) (q (w 0x4de00f81368eaf 0x1ac23b6c05d0285 0xae411a876f93b6 0x1dce1938989064a) (w 0x8ac1ad81e10991 0xf8a3f8c24b10aa 0x3cc47648098102 0x203608981569017))) (q (q (w 0x3de002800901ed 0x124210ec1af0439 0x2b40208015035e 0x5640ab8221043e) (w 0x56142859d0b7e 0xc9a10ec21d134d 0x562f28329002a 0x12460a186e5021d)) (q (w 0x207e08486e50151 0x12aa04cc0990295 0x20ce0ad88298b3a 0xc8a42ac3bf0a15) (w 0x1c6c323486b933a 0x21de004894890e3 0x15ba439c8730ad9 0xed41ec487d83a6))))) (q (q (q (q (w 0xdb41b3880087b3 0x226e0ce87469103 0x22ee4f680890015 0xe7a470c78108a9) (w 0x44c41148e3880a 0x2456202845491db 0x1ac230ac61508a9 0x1c40ab49498466)) (q (w 0x1b1c32286b492cf 0x1ac24046df8dbe 0x267620284529307 0x26a24d3c1110b21) (w 0x189435449c98572 0x1d5c36146258d8a 0x1d5e41486b98d72 0x274628383b510a5))) (q (q (w 0x1d32438c8710a4d 0x36422849db83d2 0x183c2b349e188de 0x26a43ca870a93cb) (w 0x97c242470b8ad6 0x27c2516c0e313eb 0x59c40149f183c2 0x29964f284529007)) (q (w 0xf52534c0e30b21 0x29ae301815b089a 0x13aa537c23d1351 0x56a298c4050a62) (w 0xf342294a7180f6 0x15aa539c45502b6 0x276c3584a758ebe 0x1346268856a93b7)))) (q (q (q (w 0xbe01780eb0eb9 0x93a3aec0cb0285 0x15aa53bc17702f2 0x1d3c1154a798c7a) (w 0x1c8c2b5474f845e 0xe2448b4a7b899e 0x29f639f83e107c6 0x15e253fc0c704f5)) (q (w 0xa841528281015e 0x90c2f285cf064a 0x15e64d484ab048e 0x1342540c02d0055) (w 0x20a40ab44d186fa 0x2a161be84549507 0x1aec35b86c1080a 0x25d42a985d08d6f))) (q (q (w 0x186c2e780e30dda 0x101430b82d90c1a 0x17461d383848aa7 0x185e1f583e90be5) (w 0x45e08b83050cdd 0x157a30dc2490abd 0x1cbc2b346ed860a 0x29b2543c33f0e5f)) (q (w 0xc9c1928241048a 0xf8c1b388c08483 0x2464249424587c2 0x13c38e4367891e) (w 0x13fa38ec2ab0466 0x23bc35848c194f2 0x20c641884aa91df 0x103248cc25f0add)))))) (q (q (q (q (q (w 0x103622784530852 0x5ca214c0e30901 0x20a42b0444f8602 0xc0c4e981568ac3) (w 0x167406f82bb057a 0x12ac24089a90abe 0xba4180857694db 0x27aa53cc1531396)) (q (w 0x29e42c88485138a 0x271625585890f4e 0x27ae1cc81eb0a19 0x29e603a80791389) (w 0xca45368303057a 0x29b638d85dd064e 0x6c415082df0649 0xe544ec41ad835a))) (q (q (w 0x21b61da886c8363 0x243a06bc0d70e2d 0xe54374490f82d6 0x21cc21b856c93b3) (w 0x10de18a84a5123a 0x1d1a544c46f0e05 0x2a2e0f4822f036e 0x140a4efc0eb13bd)) (q (w 0x14c1ec45038186 0x2a36091814087b3 0x120a04cc09d0131 0x99c1584a8f80e2) (w 0x8f44f44a9185a2 0x59c34f4a93846a 0x1e2e3c586d8952b 0x7c24cec33f1339)))) (q (q (q (w 0x215254bc0a3040a 0x49c3b64855876a 0x2a660ae8a5f0dde 0x2a6e0ae809f0ddd) (w 0x162c39383990991 0x14260f48508953b 0x1922522c26b1489 0x92c3584a9f8bca)) (q (w 0x6e43d1817a9543 0x1f863f082b49547 0x1f62523c005148d 0xf8a04ec877013a) (w 0x120a552c3e5076a 0x4440a144838dc6 0x69c4038846954f 0x106c0788466834f))) (q (q (w 0x1f6417e480786a6 0x2a8c15b48479162 0x80c13986571316 0x265c06288a30fea) (w 0xa401387f29317 0x136c40884f0932f 0x15944514aa98b26 0x1314402853f091a)) (q (w 0x2aae00282730746 0x16d417e831512b1 0x2aac3dd89c70a0a 0xf8c55283e51552) (w 0x9cc01280f3003e 0x25664cb8007000a 0x1e340bd83110265 0x25a428285b505fa))))) (q (q (q (q (w 0xadc01087bb032e 0x14fa554c99704e6 0x2aac2798aa900ce 0x840d18aa507ca) (w 0x265c1398959056e 0x28960108a2492b3 0x15943f78a53102d 0x153e139853f0a9e)) (q (w 0x136c26f846f0e21 0x1b2c15c854f098a 0x2a24367446f8d32 0x1e8c101817b0b26) (w 0x200c08887f51146 0x1ac432485dd0de2 0x1b2c0b3846f0e8e 0x1fcc07580f30d32))) (q (q (w 0x25a415c899704e6 0x1bd44624167944a 0x1e3414b81cd103a 0x11bc2b1817a88df) (w 0x5f44b486cf09c2 0x68c0ce86b1032e 0x19a2237c95902ce 0x13842ac81cd0bc2)) (q (w 0x14fc2a285650b6a 0x1ac4367846f098a 0x59c0be819d0346 0x9cc4b482b912b2) (w 0x11be37f800a82cf 0x153c262872701ed 0x1642a7ca0d111a 0x223410181ed00a2)))) (q (q (q (w 0x153a2b1c4a9051a 0x1494287850b0626 0x193c02b828d047a 0x8cc35884a9153e) (w 0xae413982fd009e 0xbf40938a5f111a 0x9cc42383e70ac6 0x21dc11e86b08a9f)) (q (w 0x158e2ee8327046a 0x297c2b186f102a9 0x49c08884a905fe 0x1174402456381aa) (w 0x17861f28741098a 0x66426a829902f5 0x14402c83e50bc2 0x158c3fa88250406))) (q (q (w 0x2a8a14cc4a90a9e 0x14fa101c7f50406 0x175a2a7c2730aca 0x153c26a817b0f92) (w 0x80c02b804f07ca 0xadc15881b90526 0xa6613984a90532 0x158e00585651315)) (q (w 0x297c3b345d78532 0x13543cd82b900d6 0x221c09686b10cca 0x175c45188ff1226) (w 0x2c4c5829702f6 0xac40dc817d0532 0x2a2ebc273056e 0x175c2a788a311be)))))))) (q (q (q (q (q (q (q (w 0x158c237454f8532 0x59c36682990a9e 0xadc10188a282cf 0x22aa101c2730562) (w 0xbc44b942998942 0x5e60bc87ae88df 0x248a250c2070a3a 0x5b228ec331081e)) (q (w 0x5b605280a3005a 0x153e2a684150a81 0x21d22b1ca4114bd 0x2432b45d7862a) (w 0x193e16886a48bc3 0x279a1f8c00707e1 0xbcc38e4657865e 0x2d605a80f88ccb))) (q (q (w 0x72a334c34d0669 0x4bc52b46998036 0x70c0458a2e8d4b 0x9961ab872904ca) (w 0x2ca365c88b07a1 0x2144183803b0022 0xc9425a8607130a 0x1bc62f2859d0b9e)) (q (w 0x248237ac2191309 0x23741f0471d8e7e 0x4444cd47298dd2 0xe723b3c4550882) (w 0x1e2c53d439d876a 0x73a1dac6d90dba 0x52a3d7c04f00a6 0x4d609c81350092)))) (q (q (q (w 0x1ac23e4c3150fc5 0x48454247ef93e6 0x1a7c06b86c48feb 0x1d3a06bc6d50d7a) (w 0x9dc2a141e183c2 0x6dc41e474f8836 0x207602781389007 0x23a412c0530749)) (q (w 0x2ca047c0070012 0x2ce15382a504fe 0x9fe0ae814714bd 0x23a2153c2490e15) (w 0xafc35a470b8dee 0x211e0748a38907b 0x223243ac70714cd 0x6460c8877b037e))) (q (q (w 0x1eca3bdc2cd1351 0x3a406447b382de 0x4d609a81448193 0x8ca443c33f06e1) (w 0x192c24b48ab9176 0x95c3ba464b892a 0x14a425c84c70a66 0x237612586ee9177)) (q (w 0x2a32474c6e30abd 0x279425649218196 0x106c4038938895b 0x38c129480784ea) (w 0x1d7c1ea4939867e 0xdf41e843d58ad6 0x1d7e25d883a87a3 0xa540844959867e))))) (q (q (q (q (w 0x140c17b4295821a 0x25f408a450385f6 0x25a62c38a6a822b 0x50a4b9c1d30cdd) (w 0x9f613e80c30172 0x1ac249fc93f0d61 0xd04206497d9516 0x159c4b488e08683)) (q (w 0x103603d837d09d6 0x942470c23d0a49 0x235a105c20b0142 0x1ccc3b083e300a6) (w 0x1f6e00387da9317 0xe9e1d383b109f1 0x6d60da81af099d 0x266e13a80bd0ee9))) (q (q (w 0xda24f2c4c311bd 0x130c1a7870f0ca2 0x20be41786c093cf 0xcd2517c1d30e91) (w 0x1f2454c8a91102 0x16744064a39882e 0x22ac358480d8956 0x295e1cc89049157)) (q (w 0x1c3e481870f0669 0x69e0ce8197034d 0x105409888910e55 0x1152098c331149a) (w 0x226a481c4050242 0x1d0c229489b8116 0x4ac0b089a88e87 0x8d415c8a530f46)))) (q (q (q (w 0x9c1564a4d8462 0x59c32583e505e6 0x6744f6808b078e 0x1a844ca877a94d7) (w 0xf9c29389510bc6 0x191c4b580eb129e 0x27b40ef81cd0e36 0x21140458231046a)) (q (w 0xf1c0b3889b0992 0x29ac1bb86dd033a 0x59c045819d149a 0x16841c246a1878e) (w 0x1aaa1d5c3ab03fe 0x13ec25d821d0612 0x17e401f81af0756 0x18f425585bf043e))) (q (q (w 0x2520d7c2850ad6 0x17441c2868f075a 0x1eac2fe81b50366 0x95c29984090afa) (w 0x73427b81d505ee 0x194c2b58723035e 0xbfc4d4828509d6 0x1c400a40958abe)) (q (w 0x2540d9c693035f 0x233a04ac1610956 0x7343d582f70812 0x1c8c25d85e3036a) (w 0x6d627586530ad6 0x1a3a0eac1af0955 0x12ac0d981d5036a 0xbfc4d482850da6)))))) (q (q (q (q (q (w 0x1b4c0b080950abe 0x6ca04ac47b0256 0x7d4344821d036a 0xbec0e681f1043e) (w 0x26a42af828505fe 0x12ac2df86b10536 0x25432583770dde 0x159c2c7800d0536)) (q (w 0x1a8435884c9108a 0x1ac411e83c702ce 0x8ec0d740958d42 0x2543488169035f) (w 0x25635086b10956 0x1a3c1838187133d 0x23a411e83090b66 0x1eec340857b06ae))) (q (q (w 0x374035807100e6 0x161c2df86d302ae 0xb742b384ab0b22 0x44427986b1001a) (w 0xe54325812b02c2 0x1eec3ff896c801b 0x68c1ab88d31022 0x2520d9c3951056)) (q (w 0xf1c0b386a1001a 0x9c331850c801b 0x1eec32584c70052 0xf1c0b383950366) (w 0x294c3334095810a 0xadc15a82670572 0x2594014802714be 0x1ddc25585e507ca)))) (q (q (q (w 0x71413382da8367 0xac15b82b5005a 0x1a7c1668678836b 0x23820e2c9350db2) (w 0xc4c358856d0a1e 0x2a440da817b033a 0x1b4c0e280eb104e 0x1c6c32383e7010a)) (q (w 0x198438686d8838b 0x67433341d58e36 0xb4085802b0572 0x297c0ea893701d6) (w 0x1f4421e8443123a 0x179404281c50a8a 0x59c26488450956 0x2543bb873f078e))) (q (q (w 0xf5c0d9410b87ee 0x42e1fb80850216 0x2a5a0d9c4330211 0x208433a41c58d0e) (w 0x1f820e2c6b1038a 0x1ce20f8c3df004e 0x21408583e30572 0xb6e0028007001a)) (q (w 0x1a410289ed0ccd 0x297c4d4823502da 0x1408582db010a 0x1c25585e50532) (w 0x10da0b6c3c702ce 0x5b42eb88fb040e 0x59c14c8007012a 0x211408581a7078e))))) (q (q (q (q (w 0x59c00380950992 0x1c002800d078e 0x84c09f8872801b 0x27e4198850305f6) (w 0xadc0e3895f09e2 0x20ac00f896d0a0a 0x132446981a30f32 0x2561e38167108a)) (q (w 0xfec0e3896d1549 0xd5c0d188111266 0x140404a410b91a6 0x226c128810b1056) (w 0xf1c0b388450992 0x71c2774095801a 0xdbc276410b812a 0x42c4b6873907c6))) (q (q (w 0x1efc4af410b812a 0x59c04a84c7106a 0x2a941d1889b078e 0x25b439c83e5001a) (w 0x1a644b54095800a 0x94404a8175032e 0x2a941d1889b0216 0x25b439c83e5001a)) (q (w 0x99c4204095800a 0x67444d8a530f36 0x26a2085c0050116 0x42c358823d0dde) (w 0x25600680950572 0x42e0f8801f0fc1 0x1a7a09fc9550acd 0x1b6449b8a950e06)))) (q (q (q (w 0x10fc334416d8d62 0xbc44e802b1192 0x29c105824f036e 0x69e042802d01d6) (w 0x5b40758803049d 0x7c410085d883e3 0x157c15c82ff0216 0x12ac2f282350652)) (q (w 0x69c0b5815d001a 0x712085c16d012a 0xb400280690d66 0x81417d4069810a) (w 0x42c0518069041e 0x69c0ae816b0266 0x254042802d001a 0x8f4389406982da))) (q (q (w 0x7fc470410b8db2 0x1a41f3810a8267 0x294409f40698d62 0x234c0068933126e) (w 0x68c0da80d50ed2 0x2540348357010a 0x25404280690f32 0xae44af82ae801b)) (q (w 0x8d44f98a951352 0x340ce89f70462 0xab2034c095010a 0x3ac50e895f05a2) (w 0x27dc11889f300d2 0x214006819d13da 0xe2c0f7400d812a 0x2560d784aa80d3))))))) (q (q (q (q (q (q (w 0x15ca09fc0070b19 0x21b448f416d803e 0x2141aa85370e7e 0x3ac26b815d005a) (w 0x6be1688a04834f 0x344084843b0131 0x18c10480a10e7e 0xd3423b4099914a)) (q (w 0xbc44e802b01a2 0x6bc04c817b032e 0x21401681a714be 0xbe075815d0dde) (w 0x26f204cc4390365 0xc41ba4197800a 0x3cc3f54031869a 0xbe0178a94834f))) (q (q (w 0x271c06280c10405 0x18e20d7c273100a 0x24f20d9c0c1017a 0x16a0dac0050112) (w 0x1f641c6805f1162 0x20c358405f8102 0x7c653786b0838b 0x2992100c8990d61)) (q (w 0x8f4392420581c6 0x9244d4420b846a 0x84e0bb87e8841f 0x93e11a8a5f0abd) (w 0x99e31a81a11359 0xa6626c81c71295 0x7261b981c909e1 0x12d2168c4690cf1)))) (q (q (q (w 0x16742e783290dea 0x3ac09f42db8bca 0xd4c552833481d7 0x1b32183c8570822) (w 0x16d21a6c6db14ba 0x5a41074355862a 0xdce32381fc841f 0x288a1bac8f713a5)) (q (w 0x12944b243ad8362 0x8dc16489a887af 0x16440588454846f 0x2c62b386190236) (w 0x1d1a1fdc3b10e89 0x29ca204c025003e 0x1dd2203c40701ba 0x1643cd44338516))) (q (q (w 0x6dc26d443787ca 0x29d4259443b8386 0x110e1048976887f 0x16442cf82e10909) (w 0x25c422182f688ef 0x56a221c19f0456 0xddc17244d78242 0x290425283fd092a)) (q (w 0x8ae11586b085cb 0x149a26cc1f30d61 0x1b72276c5590642 0xc7c2fc44ef8f0a) (w 0x122436e44f78cde 0x12040898a208913 0x13ee24089ef0b22 0x135a281c5430db9))))) (q (q (q (q (w 0x233436e44d780f6 0x150e3ed86dc8a6f 0x72427881c7021d 0x149c19087108ae7) (w 0x1c6c32384e707d6 0x41a044e788da 0xd0603d8a828003 0x11522c6c07f0d61)) (q (w 0x101a1bfc11f06fe 0x86c418411b8236 0x1b72203c91904be 0x105c36e458f8efe) (w 0x9ae13586dc882f 0x1b72137c26f0db9 0x14f436e453f8a7e 0x15062a086dc8a7b))) (q (q (w 0x1542261c4c30db9 0x1cdc36e45518a52 0x132629484c88b43 0x1b7229dc53b0db9) (w 0x14a413d45358a6a 0x108e294842284f7 0x1b722a6c54d0db9 0x104436e406780ce)) (q (w 0x105620a86dc8823 0x1092210c5290841 0x107436e44258a52 0x106e20d86dc883b) (w 0x1b7229cc5390db9 0x9dc36e427384e6 0x9d613a86dc84ef 0x131a2d9c7d70db9)))) (q (q (q (w 0x201436e44c78a52 0x17663f986dc8ba3 0x1b7231ac52910c9 0x218c36e466390ce) (w 0x197e32f86dc8ccf 0x22222fac5f50db9 0x14a444246698a52 0x1a2647386dc8d0f)) (q (w 0x1b72349c8970db9 0x14a444942918522 0x127e294849e8d33 0x1b72245c5290915) (w 0x258436e46a192c6 0x16d62da86dc8d57 0x1b7237ac88d0db9 0xbac36e470390d2))) (q (q (w 0x1c963fd86dc85d7 0x1b72370c6e10db9 0x261c36e452d8a5a 0x17862f086dc8e6f) (w 0x1b7239cc92d0db9 0x23c436e4745938e 0x6f629481bc8ed3 0x1b723bdc8130db9)) (q (w 0x14a409b477f913e 0x1e162948a2a826f 0x22fa3ccc52914a9 0x14a452747d18a52) (w 0xc3e18786dc8faf 0x18fa3edc5291085 0x237c36e463f8a52 0x7600e86dc8fc3)))))) (q (q (q (q (q (w 0x1b723f1c7e30db9 0x12a436e47318e62 0x1fa647f86dc8953 0x1fc2338c6710db9) (w 0x1e2436e47eb8a52 0x1fc645186dc8f13 0x1b72250c5290941 0x80c36e416782ce)) (q (w 0x1fce294887a8407 0x1b721dac5290769 0x14a454e454f8a9e 0x1ffe51286dc8ff7) (w 0x5e2402c9970db9 0x14a432541798a52 0x204e52886dc8c97 0x9f23e4c7c90db9))) (q (q (w 0x201c36e427d8a52 0x1d3e3a786dc900f 0x1b720c8c1910db9 0x279c36e435586aa) (w 0x20ae4f286dc9043 0x4fa387c70f0db9 0x14a4075413f8a52 0xc1e18386dc81d7)) (q (w 0x29fa418c99b0db9 0x6bc36e45298a52 0x4c609886dc835f 0x1b7241aca390db9) (w 0x291436e484193ae 0xb9c0fb83268dbb 0xaec14e85770606 0xa762c485e5057a)))) (q (q (q (w 0x5ea15dc4170f39 0x1b1a173c24d0496 0x51a421c6c90b8a 0x217a05bc0b70272) (w 0x287c35a485f89c2 0x21f2431c6c90d8e 0x1e40ad486584be 0x40e08180a090cf)) (q (w 0x14f2434c2570a81 0x1c4322487387fa 0x18962cd862490f7 0x221615189ab0541) (w 0x222652f831704fd 0x14b2446c4071065 0xa4424487e1017e 0x21a62a288688523))) (q (q (w 0x100620084310bbd 0x51414780b904f5 0xafc192428f85f2 0x142628486b08bbf) (w 0x1e6209fc0f3027d 0x8fc43d479981e6 0x1bbc040800a90f7 0x59c31f84249127)) (q (w 0x182c2ae4897878e 0x1cfc404460b88a2 0x20439f83de9133 0x35454a89829137) (w 0x1c4240489f81de 0x227e44f83e49147 0x1bcc30ac1210c29 0xca2452c68b0d0a))))) (q (q (q (q (w 0x17743d58217058a 0x8dc05888c100ee 0x59c25d84810e36 0xe6434588a50d22) (w 0x19fc005868f072e 0xff44518377078e 0x1fec4088306842f 0x8ee11d8a8e846f)) (q (w 0xaac11d82fd1149 0x16402b823702fa 0xff410b88d7072e 0x227c1f1816506ee) (w 0x30422c880b01de 0x185437e421781aa 0xbfc17a86850477 0x1d9a162c68b0abe))) (q (q (w 0xff422a811502e2 0x1bc1ba41718e2a 0xca40ac81550592 0xc0c25585e50b3a) (w 0xbd40b8869d0d86 0x157a037c16505fe 0xb14026806f02ca 0x8bc11a82330556)) (q (w 0x2c1cb805900ae 0x1ac406084591016 0xddc0778165042e 0x1be06a83fd113e) (w 0x30403780530015 0x1be44f84591016 0x30422c880b0015 0x1ac454a8a6e82e3)))) (q (q (q (w 0xaa415c80ef0466 0x1640b8806f0102 0x14ca0b8c89f02e2 0x95c05d82d90f16) (w 0x11641fe8237055e 0x13841da42178822 0x85c0de817d0db2 0xf8c39f84110992)) (q (w 0xe64037808102e2 0x26c4240406f913e 0x202c037800a82e3 0x1142037c0c108b2) (w 0x1b4c05d860d126e 0x277c03783fd01aa 0x204420a8334842f 0x1eec0b68aa50992))) (q (q (w 0x73a117c01f09ba 0x224c37783df07ee 0x141cb8a5f0252 0x1743fc8142839f) (w 0x57400288930dde 0x15c0a1423794be 0x10e411b42a9809a 0x73e0e787b7083e)) (q (w 0x8cc15584c50e89 0x8ec36242378f0e 0x109411b42ab8daa 0x1641cc80c100de) (w 0x236a11bc21700a6 0x1b5c36186a703a6 0x16542e4878108aa 0x2292157c6b9022a)))))))))) (q (q (q (q (q (w 0x5240b582ff0b46 0x8dc35882af0552 0xddc1cc804d00ae 0x3dc0e783fd01aa) (w 0x225c20f84390f6e 0x8de060806f042e 0x241435888290de5 0x1744d38142855f)) (q (w 0xf92157c2af02d6 0xabc3ab42c59306 0x107c21c8897046e 0x3dc0e780d50f6e) (w 0x8de060806f042e 0x3040e780d50589 0x85c11b839700de 0x73e1fe8a6480df))) (q (q (w 0x117406a86d3066e 0x5ac3b6406f80de 0x85e43f86b082d7 0x114411bc2a70d19) (w 0x1bbc36985670c1e 0x5b41f383fd01aa 0xa9e03780c101f2 0x14cc12f87f30d89)) (q (w 0x1b642f184bb039a 0x2ec16c86bd0db6 0xff4153873f082a 0x12341bb816d0f76) (w 0x3e400f802707ca 0x94117806f0182 0x1bc06080f9004e 0x1c6c1b98440845f)))) (q (q (q (w 0x182c23685670c32 0x1b542cd86d90dee 0x13bc279842701aa 0x107c19983a3004a) (w 0x9c1f28377000a 0x10940b683e7003e 0x30407c86d3045e 0x2a0b6c3fd00de)) (q (w 0x30439f871d1012 0x8be0b6841108ba 0x224c0ac866d0b31 0xf9c287823d00d6) (w 0x1441ee850b0d62 0x35400583990112 0x5b422e80ed0182 0x19e033853e82b3))) (q (q (w 0x5641f283990015 0x5b422e80c101da 0x35e0b280d682b3 0xb5c0e587bf02f5) (w 0xa9e06b873704a2 0xb5c0e589f905ed 0x35c282853b04a2 0x9400d822f054e)) (q (w 0x2a9419a836f07ca 0x1ccc208845d003e 0x304037815901ea 0x27b200dc16d08b2) (w 0x9e403340d78a0a 0x35c43f84f30426 0x7c1f28025045e 0x6c204816d08ba))))) (q (q (q (q (w 0x304037815901ea 0x1bbc3cb81708037 0x117400d863501aa 0x1baa00dc16d08b2) (w 0x29ba033c16d0182 0xb0c0f840d78d2e 0x1af4155869f0812 0x3d400f83e506ee)) (q (w 0x1bc1fe80d500ce 0x5660b6845d0182 0x22bc0ac80671529 0x6e0b6845d0036) (w 0x5f425281610905 0x131c35884951022 0x6c452b804f0f5e 0x20043dd806b072a))) (q (q (w 0x200400f873f0016 0x6c20b840f0f76 0x5b422e80c101aa 0x19e06085c68037) (w 0x5660b6845d07ca 0x18c443d885f0d21 0x12020f8c1850176 0x7c435e422f8d5e)) (q (w 0x241435885a90db2 0x1bc0ac80051136 0x105c264840f08ba 0x8ba0acc01b02da) (w 0x1b6407681f102ca 0x30406a86b10016 0x1b6c3e184fe83e3 0x162c3c584eb0f9e)))) (w 0xddc03381f10992 0x5641cb88eb0b16 0x105c037801b0992 0x1f182da))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,23575750664013640577925126),(6,963884132261617799),(10,1950085030084870158),(13,129206777929879),(14,995415378846400626),(23,113811735502881),(24,70125667467950870095929479),(37,6494024117452704669832),(47,936862535705043083),(51,116008611340426),(52,71032730763038616022532234),(55,116012369764503),(62,118211594018951),(70,1288072927291637782),(71,113259563843727),(74,3154378769),(76,7859263322892843270280),(78,7637740264971633303691),(88,50032745381907),(89,6287829244992428595538186706436102),(90,963870385950072966),(91,544759510679549847462585925770),(93,420),(100,64987511238522682488291475),(102,527418073891008798754985894024),(105,534854175943384603354314457224),(107,100065759060000),(114,118477903405421912725274630),(117,6863013050369298194547),(123,117657945956491),(129,537328847096122236276697055372),(133,15435694127),(138,119859250954267),(139,50031738830877),(141,104584702257691367991533587),(152,581898015011997952937150177394),(153,1657368647431479341),(154,544759510679549847462585991314),(155,981902925864427635),(158,130872677099352133174820886),(159,7932937721842857205875),(170,157232310468630),(171,157232310468622),(172,986404330764058775),(173,157231907782670),(175,98416425255046),(176,10470162465),(178,10201727009),(179,102816619053134),(181,66496713050082214595928203),(182,117661905838231),(184,936862535234355222),(185,222104838832168),(188,842273197487636595),(193,1396172513025007638),(195,31131758528153741401669642),(200,8670811988390866919538),(201,792729753027223687),(203,8634008573885799587975),(210,8523413684433464967302),(211,968389382498607239),(214,792375319070627035314632597536),(215,8338910223695779127410),(216,1058470171944542347),(217,1058466322848080019),(218,8486434621845811880075),(222,1040455773166624883),(226,79724190687278),(228,1908873),(231,116004315774998),(234,15435989080),(235,13355924648406880313355),(236,17531121683048928624328710),(237,32038452888361113923944458),(240,71032878224385271357874344),(247,8670987639222433071242),(248,986404330763640976),(249,8633913992245169733770),(254,111225086578211405045563464),(256,96767157788718),(257,842273745968218226),(258,47834259308599),(259,130307833036971),(261,11409670193),(263,458769),(265,12148154512),(267,932341891030114350),(268,3288653839),(270,6125540257300004097690147737665578),(273,463901001343385614),(277,96768433111086),(278,792729752825872427),(283,79170810544160),(284,202317387653161),(285,3357676757270472687638),(288,1747572581306990609),(290,995414828620832910),(295,11879546940),(297,31435871654542306642878486),(298,7932924208295196278922),(305,282281158557949450902709796903),(306,127007485976711),(307,127008761045127),(309,100617462112370),(311,102816485367922),(313,102816619585650),(314,100617327632498),(315,102816350888050),(317,819754100241612915),(318,544749838977813500052443857011),(319,990895282450432033),(323,13873626945170107465812),(326,103916131229862),(327,544750443698991235197847158899),(328,8338914727845095194738),(330,7969808679346279465096),(332,127008761127078),(334,1072173342002614473207792746519),(340,8117481711128026448011),(345,828762948696719399),(349,70730241089747271422132338),(352,534855084408654759800486330503),(359,986402131404865678),(360,14563467320),(364,3449203),(365,1950106471165780000),(370,61484137579594074254026127533993844763),(371,98967926202513),(373,8338874179505261527154),(374,11585037213481465954351),(387,69823436044572410126647410),(389,2250764014361208225820),(391,842273747377414258),(406,220457719136328),(412,26297235985448724523532298),(416,43433863675930),(418,15052930516600733884422),(422,1053955568677117978),(426,842273747042017394),(429,8523413693231168536710),(435,8117553796211801292946),(436,127008761258150),(440,1540279456911474758),(447,1558295504352829451),(451,32039412254177976394006534),(462,1053962173599563979),(463,50583642456090),(464,130305953980587),(467,1630361895557537869),(469,269898132273184108093777444874),(470,8670987648569691291822),(473,1630361895557636173),(474,1053968764360261670),(476,129207784546474),(481,1558296054712582170),(487,1504246261309063238),(488,12322906976431257542670),(489,12322888959833724805134),(490,43435675926542),(491,120410080764061),(492,119860794843279),(493,70730204160228680669446282),(502,13825605713),(503,1040449725315334286),(504,8486488680436113793171),(505,3099417838839076028432),(509,4021867634162894471208),(512,517967839459205205),(515,34758794277445106273533967),(516,1058448728514551943),(517,34458149440711615975153682),(518,3948013107173992554522),(520,118211795902578),(522,120410819158130),(523,120410953375858),(525,118211661160562),(526,120410684416114),(528,963886882650996851),(529,981901281160478835),(532,47832447057934),(537,8523229028602338467990),(539,8634058125027579355278),(541,127006882013353),(543,481935193277063238),(544,1558296054712647754),(545,8523238035801391882410),(546,73752592536779443454320793),(551,1819487788522111016),(552,1540279456911474710),(553,1540278906820018198),(554,1558295504352788506),(567,8080525187430506422427),(571,265743168031686678),(572,270242368068960270),(575,111829881506892948152139803),(576,2147663886),(578,30790016974870),(579,7785349176),(580,1017933926738837618),(581,121510196109427),(584,4239479217460481894408915371786376),(591,6899902034917157068915),(592,8744810645413869043827),(596,846779546564911218),(597,432),(598,517963990832963606),(599,12765628834750780792858),(600,1558304301049856011),(601,12322906976431257542726),(602,1288077325875019790),(603,43433863675926),(609,129208120270962),(611,15436898419),(612,15705333875),(616,486447589735653418),(619,10551947481162623344662),(620,8633913987295756763182),(626,1612345298024587305),(627,47834058006561),(629,416),(630,13873608931871109546017),(631,1058472919313989746),(635,2176927492972508094490),(637,6862891436129814577174),(638,1914056233065988110),(641,124258908258418),(644,1062978719843835950),(653,71032730754029767500349595),(654,120410953392282),(660,950359589014364275),(662,986406526230118514),(664,522480784801194034),(666,134705409843314),(667,842266599142613106),(668,134704335839346),(669,124808731189362),(670,134155586912370),(671,134155586650226),(672,134154512908402),(673,8486470661086043594866),(677,13873626945170107203636),(678,16443416690),(679,120410818887794),(680,134704402956403),(681,12802558351145194446903),(683,972895730301067417),(685,1040432681274695830),(687,4026925088),(688,50031738748942),(689,120410617364513),(691,428),(693,424),(695,32438948806682),(696,213856219643910),(697,8597155625830064529556),(698,216055242899462),(699,213308745809960),(700,4206118888374182133792),(701,222652312666118),(702,224851335921670),(703,224853617901608),(704,977397681265098894),(705,3449143),(706,468418345470132256),(707,3514655),(708,3547451),(710,79724190720046),(711,1062978720179241074),(712,2147696662),(713,1040440377856114857),(717,1491001),(718,3547423),(719,4026990624),(720,842271545871089778),(722,216059672625224),(723,3187015),(724,69823804979453883109982342),(725,3186983),(728,8560329705972183711912),(729,986406529451376754),(730,846779546565165170),(731,569508639874179046496250413171),(732,1504253408134668358),(733,303),(734,24181431311148993462222862),(735,3547439),(736,238047958810662),(737,213310893555784),(738,517972787932479526),(743,3547447),(744,1017928977057505394),(745,32989308665882),(746,25995004526041467670028294),(747,120409074057373),(748,842273746773524594),(749,16443400371),(751,175925887426592),(752,134150553231474),(754,3547457),(755,118761685926023),(756,3099395317538511470598),(757,3252597),(758,218258695880776),(759,3285347),(760,222657078026316),(761,224306009833544),(762,1062978720179503218),(763,11437499272096421175334),(764,26391433527334),(765,977399330801049742),(768,409871001766641678),(769,3514703),(770,27506272503542194532073478),(771,1288077325875019802),(774,3449175),(775,3514711),(779,224306009874511),(780,3514715),(781,4026794001),(786,1441254147555033120),(787,986403780672577675),(788,8633918497494601515146),(791,118207567044679),(792,3449191),(793,11585073225236054728730),(794,8043753311868605218931),(795,1040450275608436886),(796,1058466323049865370),(797,120410080518298),(798,3481963),(799,8080637788417044865139),(801,981897982156300423),(802,463901001410535438),(804,175925618925600),(805,8080637785666051260531),(806,8486322008206566809616),(807,100617461899411),(808,972895730300936330),(809,3416435),(810,126456051392551),(811,118210990121095),(812,1035947225669755014),(815,124259109585010),(817,124259244089458),(818,6899906540717217112215),(819,968391028410359922),(820,8523377665534265466995),(821,8634058125577939419334),(823,32989308600346),(824,6936818041063652671602),(825,12416630957),(826,4026916896),(827,517946946456313882),(828,6912933944),(829,4243215057748501389391),(830,3691372576),(835,8117553798412569755763),(836,1058472919448469618),(841,990912325082046578),(842,10470228001),(843,12215058489),(844,6863013045421294633075),(845,117659959230487),(848,986407080079450226),(850,986391134678147211),(853,1099002568590942322),(855,819750799357165583),(857,1058459725644046478),(859,7018293144695921571928420030791706),(860,10552519497145680920598),(869,100953423491586954449510414),(872,981902378725490711),(878,824258247879999602),(879,747786514375157185341655736334),(880,986406529921523826),(881,11678122033),(882,14832836817),(883,11142315338119512449038),(884,113813011112078),(886,32438814507037),(887,1179681),(888,1072090531616993043387987001373),(889,86446239720610822038487062),(890,842274297670320242),(891,1884265),(892,819738705199718534),(893,196819494158374),(895,103366643605651),(896,3449209),(897,124256962101362),(898,207264921813040),(899,119311441690777),(900,12482994203),(901,206723622551668),(902,206715971493976),(903,1058472920589369458),(904,6980042808),(905,6912868400),(907,50031738748950),(908,3247018808625516986390),(909,413),(911,3837319114888812216342),(912,50029926785038),(913,3481959),(914,986407080079573106),(915,1040449725315760270),(916,1067469673812541582),(917,1058466873409683663),(918,164378196393990),(919,48384350666774),(920,990912328974811250),(922,119311240405195),(923,124257364779122),(924,1058472918307479666),(925,1053962173196869770),(926,1292580927314640918),(927,116562259992721),(928,8486466158039661658246),(929,103370795438902506085302294),(930,8338910223695174844530),(931,1058448728514674830),(932,11142297321521979711530),(933,792729753094414482),(934,11806758476523107713056),(935,1017931725836279922),(936,4381461043096104420541146531512456),(937,2629947),(938,824256600088977543),(939,981886983817396246),(940,127008761110703),(941,102816283861146),(942,66496823744058005826723980),(943,1612351895698726982),(944,1040449725382910154),(945,120410416455834),(946,3481903),(947,856711332602670283501880361034),(948,1058472919582457970),(949,2066283055127843782678),(951,1040432681274703918),(952,2547999),(953,1441278886632980512),(954,1040432131183337622),(955,14832853192),(956,103366643826827),(957,1099007517198532722),(958,1062978718233223343),(959,1017933924591100018),(960,3416411),(961,968388282987126926),(962,7785363769252576936051),(963,1040432130981970062),(964,1058473471284396146),(965,128658296430691),(966,102816753819818),(967,842269899086766219),(968,932347939015483531),(969,118211795427475),(970,3481969),(971,14295900304),(972,8043748803868984664179),(973,8634058125027579117706),(974,8634062630277010899082),(975,65289669010057027776749704),(976,101716571013289),(977,102816753819802),(978,120410617757896),(979,17833685210871661313736710),(980,1918659564040838266886),(982,206724629602360),(984,11142315338119445266446),(985,455616341874975883689278439560),(986,824250001340702771),(987,995415378779332754),(988,129207784136843),(989,1058466322848465038),(990,129207784038539),(991,129207784399021),(992,129207784300717),(994,842269349196808334),(995,842273746907775115),(996,842269348122902642),(997,96218677321870),(998,109411771653779054783848495),(999,3416427),(1000,569518312461471699435135221875),(1001,842273747645841542),(1002,8486470663288824971398),(1003,581898014790542441863391010931),(1004,114363102093451),(1005,8523413677836462268531),(1006,995413729243398294),(1007,995413729243439254),(1008,124255217016946),(1009,6936818041062914310258),(1010,118211594494102),(1011,120410617782426),(1012,6936818045460960821362),(1013,571992983282041853086264336499),(1014,968374537145409671),(1015,842268247806033966),(1016,846779546565034098),(1017,6899902032168378056819),(1018,12765628834200420999227),(1019,977398780709625990),(1020,932353984919879819),(1022,129207314784410),(1023,842273745229897842),(1025,100617193595030),(1026,896319142465953906),(1027,8634044614227690414194),(1029,972895730905047175),(1030,32437740740622),(1031,27506161805062804009533446),(1033,8523287577596651708530),(1034,8634067138824709456076),(1035,8633923006042299809964),(1036,1040449725517127830),(1037,129207784661197),(1038,981886983751221391),(1039,4482848325663525781442146834940040),(1040,8671010164368401842290),(1041,3209985700644520198170),(1042,1053962173398212751),(1043,100616656593031),(1044,287),(1045,1058472916428152946),(1046,932356186828890247),(1047,8634112154473641828406),(1048,8523220017003292156018),(1049,1745010702),(1050,986406525491798130),(1051,1058470171474780360),(1052,175933739204640),(1053,196819494387782),(1054,102266795671609),(1055,116010826260627),(1056,71032915262005098922950770),(1057,70730646787462470421659686),(1058,1040455772629557383),(1059,64986551913254707258335368),(1060,10552519438315299397664),(1061,175925887434799),(1062,1558296054712582203),(1063,7933054830278254051511),(1064,1396163716999209010),(1065,8707921672962785788108),(1066,129206643695786),(1067,1040450275608510671),(1068,34456489031064304971251730),(1069,71032730812578761746538634),(1070,8633859946850014077069),(1071,1612351895698726950),(1072,14832697501),(1073,7261682063565781206096727329161263),(1074,4243233054552609906714),(1075,1288072925882269703),(1076,115456573587507),(1077,4026990640),(1078,7564079388915934544008),(1079,175924612169745),(1080,6979977264),(1081,134155586125907),(1082,64987289796530653948436616),(1083,96768768565387),(1084,1040450275608019079),(1086,481917599077490714),(1088,1058466323519627465),(1089,63475173277808086433841299),(1090,767611684168065468537604784168),(1091,12618036865563303231567),(1092,990891434159734817),(1093,120960977158219),(1094,4243016879570935824406),(1095,205062408601640),(1096,121510733349021),(1097,932325396812185633),(1098,1540294300318351379),(1100,954876933744763019),(1101,7822351843439678726283),(1102,65288746528717261354746001),(1104,1058466873409249419),(1107,1044962122311327951),(1108,1058466323519627468),(1109,932338592495321134),(1110,32039965665507386935296006),(1112,114363102224523),(1113,129758144512139),(1114,1062970472500002995),(1115,64383048328715367900954771),(1116,127008761389254),(1117,111834013960417611940257874),(1118,27447951409),(1120,58830449360938),(1121,1058460275534053515),(1122,166029410254886),(1123,1058460275534569670),(1124,14564376781),(1125,10551947485560669921312),(1128,1040445326933483655),(1130,202317388111920),(1132,1040449725315375251),(1133,1414162721406165018),(1134,97318524526625),(1136,202317387923503),(1137,517964540790104090),(1138,15638143153),(1141,116009685147786),(1142,26296313544650701335167005),(1143,1058448728715903022),(1145,579421832554398342737652990090),(1146,968387729405624455),(1148,102816485294234),(1149,120409073991837),(1150,202317388111919),(1152,1058449279075868826),(1153,12765664862997775466555),(1154,932356186829086859),(1155,8486322025257252274310),(1156,32039412254177976394047494),(1157,120960977551507),(1158,1044962122311000233),(1159,65289410557456870878118033),(1160,1040428282691272873),(1161,846779546028318867),(1162,12765664862997775466522),(1163,1040448076048335047),(1164,517946396431958042),(1165,1040455771018879144),(1168,56826413324833400894414988),(1169,120410617741466),(1170,15638143144),(1171,15638143161),(1172,118209782145162),(1173,13355929156955920621615),(1175,39216688545572550453213186462837874828),(1176,1058466322915647630),(1178,10201276503),(1180,31435871731116144759070767),(1181,96768768655499),(1183,128104447197230),(1184,8634058125027780444298),(1185,1044962121572802695),(1186,927841582420713487),(1187,4746653365566915461945481910894726),(1188,93469629595694),(1190,828762948696850455),(1193,8671005660219421343883),(1195,13355924648408021327914),(1196,13208386729563971575887),(1197,927826745054322822),(1198,968375087236792473),(1199,842273747646120104),(1203,1288055334098911249),(1204,129660504260980009196535822),(1206,101167351849095),(1207,120410617364555),(1208,1040432681274720431),(1209,481918149437284378),(1210,11437499272096421175318),(1211,842274846889312426),(1212,102816485359770),(1213,828762948898177171),(1214,1058448728111824942),(1215,119860592730187),(1216,8633913996085943459883),(1218,1396163716999208998),(1220,175925887361056),(1221,8523368657784785199302),(1222,118207768879242),(1223,13824811023),(1224,101716705263788),(1225,62870562861605474578579596),(1228,118761685672083),(1230,103367400792108542871592982),(1232,1058470171944280203),(1233,6863017558368784269427),(1234,1040455772629491847),(1236,3758489632),(1238,1040455770481934478),(1239,3691380768),(1241,1040445877024596103),(1242,1058460275534078091),(1243,1657384043480326221),(1244,1058466873409659027),(1245,8523413693231168536719),(1247,8671005660219421368459),(1248,1040450275608486038),(1249,1058466322915647623),(1250,146093548989188213653976989702),(1252,12415533088),(1253,213858702778378),(1254,162181455118376),(1255,224307486441571),(1256,8707921672962785812686),(1258,222654258888719),(1260,1058466322848489614),(1261,11806974655894640771104),(1262,111829881547431942942285874),(1263,100615582834826),(1264,188022327492633),(1265,936862535235256395),(1268,96768164479022),(1269,1058470171138973835),(1272,1058442131310518414),(1274,517946396499173398),(1275,824254950418817166),(1276,12685107368),(1277,100065222270992),(1278,91276150149420264703877134),(1279,846779545893945483),(1280,8117346603139205382289),(1281,8080642294766793973914),(1283,8117382631936224346265),(1284,842269349062525062),(1285,102814874558598),(1286,833266548458487961),(1287,62870046285209169762017416),(1288,8634098644228005576842),(1289,113261912113209),(1290,7674566190327541407759),(1291,534845109737661303627906728072),(1292,34759827421229969580310534),(1293,842270998262923325),(1294,98967926169768),(1295,108203104088588605979025455),(1299,69521167673662056447795350),(1300,66800715464475091397607563),(1302,517961789863297079),(1303,91277847448039477437923375),(1304,1058470170803527819),(1305,968390482211291161),(1306,1040455771018895529),(1307,6899906528621179781254),(1309,103915392925853),(1310,48362825755862776908226697),(1311,71031291808897980798419078),(1312,120410617389210),(1313,62871558931738411075223692),(1315,1035945575932190859),(1316,109412029908202684592807978),(1317,824256598410469415),(1324,65289853522512868277403784),(1325,118761685377159),(1327,1277985),(1328,1040455773166362759),(1329,8670879544034477555811),(1330,47834259308566),(1331,65289927079803932852248712),(1332,47832447057946),(1334,355816809846669344),(1335,3758481440),(1336,1288072927291588630),(1339,12148154542),(1340,23878461900911795373342735),(1342,8523382166934332252302),(1344,59847953079089831810809991),(1347,463919145969901590),(1349,1058448728514699406),(1353,11141234737),(1354,1245217),(1356,990894732291956769),(1357,792711609139134497),(1360,97318390079534),(1363,8117288054694178029595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561523,get4 s2561523 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561523 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c439f806707c5 0x5641cb840f08ba 0x7c3cd406782da 0x7c61bb83e482b3) (w 0x8be35d823b0d69 0x12aa11dc2bf08ed 0x8bc11d883d027a 0x127c2d481aa827b)) (q (w 0x297c3ab41ab804a 0xf9402b816b0356 0x3d433587970102 0x1bc06a8651004a) (w 0xccc00d84c90182 0x117431a84350872 0x96033816d08b2 0x6ae0ae82a914bd))) (q (q (w 0x224117c4370465 0x1bcc0b586b884a3 0xaa402383e484f3 0x101c36240478286) (w 0x1af4023811502b6 0x1fe2023c27902ba 0x161c0238115809e 0x3d412886b10ace)) (q (w 0x10e406080d5000a 0x116422e8635086a 0x6c0b6802500ce 0x20b4005402580de) (w 0xccc06080250746 0x19c22c845d0c6a 0x2a012c01b02da 0x5b422e80c102b2)))) (q (q (q (w 0x1fca023c01b00ce 0xf942c8811100b2 0x11c54c848100d6 0x18d421c8435004a) (w 0x116403780c101aa 0x960b6806708ba 0x1c403b864d0165 0xe40da86b10d5e)) (q (w 0x164424085cf05ba 0x14ec17e40478956 0xc1c02c836f114e 0x286a038c98b07ca) (w 0x16a437184790a76 0x1c4035808900a2 0x22640238115000a 0x94208845901aa))) (q (q (w 0x11e037816d08ba 0x4f2038c0d502e1 0x1ac4482843706ee 0x12042c3806b0de6) (w 0x104439f83fd0ace 0x19c06a804700e2 0x5b422e80250036 0x290c19a404780de)) (q (w 0x20444d838d009a 0x574377804d8e7e 0x30400280f5008e 0x94208845d00de) (w 0x3b40b2404782da 0x1ac3cd406f8016 0x35403780718902 0x6c033845d0182))))) (q (q (q (q (w 0x1c2037c16d008e 0x6c033845d01aa 0xf8a00dc16d008e 0x1044037873f08ba) (w 0x224a012c16d004a 0x6c0608025003e 0x1b1411f8a2e8037 0x1af436d868d0db2)) (q (w 0x1602012c4ab0b7e 0x72023c45b08e6 0x28a40a340678846 0x128c033406180c2) (w 0x33c0a0406f8666 0x2ce2a2853c80e3 0x1962060c59b10a1 0x6c4e040f588ae))) (q (q (w 0x129452f411590ae 0x5660cd84ee827b 0x1d820b6c08b11e9 0x2a0b8c1150dca) (w 0x6744d08a3f025a 0x1d408f8156847f 0x10f4253856c823f 0x9e64e482b484a3)) (q (w 0x6a63a38a8b0351 0x2a2c3e288f902f5 0x104c45b42a783d2 0x7860ba81e08553) (w 0x1c3a155c7ad0a7d 0xabe26187251036 0xb0e19a870f0c6d 0x1a22162c59b0e21)))) (q (q (q (w 0xb2600283591042 0x1aa436a81170d89 0x1dec05c85650292 0x1f8420d874f0a06) (w 0xeec1c983b70016 0xee428b81cd0bea 0x130c33182af0586 0x14ec23341178592)) (q (w 0x52643c83591172 0x52157ca1314dd 0xb0e11e84ab00f6 0x17a216bc0d507dd) (w 0x110422a803b0b72 0x11b4235880f0c02 0x25ec4d142f5880a 0xa8c3b88154860f))) (q (q (w 0xdce39f89b486df 0x22e21bac3db0e4d 0xef4498438d86a6 0x150c26288a90e56) (w 0x30c05e84890e4a 0x1f8c35843a3818a 0xf6e2dd86e6876f 0x221a1efc0e90fb9)) (q (w 0x48c51b440788fa 0x1ac2209c009000e 0x106c0644425812a 0x1ac411a82308193) (w 0x121c4348484887b 0x19e03387b68883 0xf9c11bc23706e1 0xf941f08a7d066e)))))) (q (q (q (q (q (w 0x13c36983fd072e 0x4a452f80bb0c1a 0x105c5238417082a 0x116e04a868088b3) (w 0x116c40680950d09 0xc9a04ac6b114be 0x16fc0ab832793fa 0x159c25585870bca)) (q (w 0x11761cb82ce88b7 0x25223ec3970c75 0xf1c0b3806b0112 0x25623e845d0102) (w 0x25402783970dd1 0xe5c04a84590f4a 0x1166089866e812b 0x125c23ec01b0b6d))) (q (q (w 0x2541cb8009000a 0x226c212868c8907 0x297c4018a030f22 0xf5c3e3851d0036) (w 0xe5c31f812f0c4e 0x5c42414425812a 0xe5c004864b092a 0x117a241c425012a)) (q (w 0x1ddc1a483e306da 0x11f4247448b8916 0x2400287270916 0x13c2128095072e) (w 0x15541b8447d8906 0x82c3078a6f10e2 0x1ac41f38a5f0ace 0xff4369812900aa)))) (q (q (q (w 0x11f424783e5066e 0x1f64241804f072e 0x1ba43bb447d8906 0xe5c241804f08fa) (w 0x210c37686a888fb 0x8d4263817d0362 0x21dc52f87870466 0xb3c19b80550252)) (q (w 0x109423e8089120a 0x241a04ac397012a 0xe5c393800500aa 0x27ea212c0950112) (w 0x9262af83250492 0xb3a23ec4ab0bca 0x10960448397084a 0x1ecc34d89350e31))) (q (q (w 0x58401b821305aa 0xf8419b86e90e7e 0x3e409481110da6 0x21dc3e580950012) (w 0x224212890500aa 0x1cba01bc397000a 0x1e9404c869b126a 0x1e5c04e809b0da6)) (q (w 0xf8419b86e9006e 0x21dc04a800901f2 0x140448425120a 0x1cf43034037872e) (w 0xdc167409b81c6 0x224a01bc3970112 0x27622e8009000a 0x20400487f30049))))) (q (q (q (q (w 0x5c426381b100a2 0x11741cb85b3092a 0x9604a80370d62 0x117403584290d79) (w 0x25401286d3013a 0x1ca424e8730804b 0x6c42858953098e 0x940278055072e)) (q (w 0x1a4443286848103 0x161c0ab89670d5e 0x55a04ec6b10ace 0x13ec2c380e30d5e) (w 0x27414886d30ace 0x4bc0948111012a 0x1ac404084c5004a 0x8d4376409d806e))) (q (q (w 0x38c05186a30d6a 0x226c2c8835f06d6 0x1b4c17584150e7e 0xe5c00480050522) (w 0x12402781290222 0x4bc04084c5013a 0xe12024c095004a 0x24ac46085fd0a22)) (q (w 0x1b044c086b50afa 0x1f3c07180dd105e 0x236c35a409d89d6 0x4a408889810d46) (w 0x9409784ab0b12 0xdc3588081012a 0x138c1a285c48363 0x1b1c43181850afa)))) (q (q (q (w 0xc1433b434590ca 0x36c1a286c90d5a 0x55c007809d0362 0x2ec2c885870c62) (w 0x11ec1e380490ace 0x1ac409481110072 0x940978081006e 0x4a452f4037812a)) (q (w 0xde01280370093 0x1af2024c0490049 0x4443d283fd0136 0x1241f283370dd2) (w 0xe5c01b87270da6 0x960128095009e 0xde01289b90015 0x21b2024c4170925))) (q (q (w 0x3140a14081805a 0x19e431786fa812b 0x13e40fd81d88137 0x12aa04ec37d12ae) (w 0x1ed41744015802a 0x3cc47a412f864a 0x221c2a288728363 0xe040eb41d98e1a)) (q (w 0x7ee01e81da83af 0xbaa174c9c3006d 0xc640a542eb8986 0x19dc35e434580c6) (w 0x3e607c810c870b 0x156a1cbc33f07a9 0x1d4c2ef43d58866 0x15d407244158c66))))))) (q (q (q (q (q (q (w 0x109617f867681cb 0x10a6076802d0529 0x1502219c0d10669 0x1ac2145c2970516) (w 0x27540b9429784ca 0x32c1a2817a88bb 0x34c52c84628907 0xfbc023811481a7)) (q (w 0x1b6c1ed86c4808f 0x29c1e0809e87b7 0x1bbc0408706814f 0x1a840ae8731152a) (w 0x11d454a4081906a 0x297c35080811122 0x297c32b88908103 0x131c28d448b952a))) (q (q (w 0x1a6426d848d0dbe 0x84035800700fa 0x16fc07686b10046 0x20c09580810956) (w 0x19405480a1046a 0xb40ae8a5f0e0e 0x2a447286ef152a 0x57452f870700ca)) (q (w 0x2063778a95005a 0xf6a246c31514bd 0x2040a3848d0ffa 0x1ac04182350d62) (w 0x1c1c03280a10152 0xb452f848b02ba 0x5ea040ca950dde 0x2a40a381bf0412)))) (q (q (q (w 0x5ec1a8879e8917 0xd460328063066a 0x3441a88a5b0141 0x2042148109021a) (w 0x297c37780ed005a 0xb02040c15d152a 0xb0654a86ef02ba 0x43408480d106a1)) (q (w 0x3b4377802d0852 0xb060ae82c1152a 0x584076802d01a5 0x1c0ae82c10d2a) (w 0x1ac32286d881a7 0x1bbc04186b1046a 0xad409c848a8583 0x136c16086bd0ffe))) (q (q (w 0x84076800511ca 0x29dc04081370046 0x1c042807d00de 0xb405080830152) (w 0x297c383806502ba 0x20654a80d30dde 0x216377802d1529 0x8c411981bf1439)) (q (w 0x14e415b82d481a7 0x2644104856d0aa2 0xefc05380d3037e 0x119419a806f0052) (w 0x1cfc32b85e714b6 0x10a4086810901a2 0x214040800702ba 0x2a5407686ef14be))))) (q (q (q (q (w 0x4de08586b080df 0x6fc0dc819309b6 0xd140a5829302f6 0xf9c0ae8105124e) (w 0x1c1c1e086e514be 0x2a5403780810dde 0x72c26f82c4820b 0x1bbc0ae80a70042)) (q (w 0xaa010ca95104e 0x5ec0108097036e 0x41c06786ef0632 0x8654a8a5f02ba) (w 0x154429a88b903a9 0x33c010856d0a8a 0x57422b8105020e 0x11a40768a5f010a))) (q (q (w 0x11cc38383bf0dca 0x8654a806f0102 0x151438684e10e09 0xefc23483e70ada) (w 0x1f405382350dca 0x1b640ae8707010a 0x3b4010846706b2 0x2043778a9500de)) (q (w 0x5ec1268136812f 0x2a540ae8107019e 0x5ea082c6ef14be 0xc640828293037e) (w 0x119c0538359012e 0xf9c0ae802100fa 0x1bbc0768a5f010a 0x20454a806f0e0e)))) (q (q (q (w 0x106409285628043 0x4a431d406f94be 0x297c010806f0016 0x74c03d85bc80fb) (w 0xf9c11a82e70d62 0xcd401a80a1013e 0x33c06886cd0db6 0x941cd80530722)) (q (w 0x2c252805d0356 0x2a54010815d00de 0xddc36286ef14be 0x1cfc1f0406f80fa) (w 0x2063f2833480fb 0x21633b831d13e9 0xef41e0875d0845 0xccc1fc40978666))) (q (q (w 0x31451e40ed8846 0x3b408b410594ce 0x4de18c8a3a81db 0xdf42ff87810ece) (w 0x17407686db0966 0x115c44e81050016 0x297c1f3815d07fa 0x1b3403786d50dde)) (q (w 0xd94010835d066e 0x10fa076ca9501de 0x1b3403786d507ce 0x9a413e4139866e) (w 0x274426a82b70d32 0xefc09c86db022e 0x118c3ef87070782 0x2a540ae80ef01da)))))) (q (q (q (q (q (w 0x841ae806f14be 0x3440b540ed86ca 0x25c06284228273 0x44404b84628357) (w 0x7344fa891901aa 0x274426183f910aa 0x10fc36d86c502ba 0x1b341f383370d7a)) (q (w 0xd94010835d0daa 0x25e0378a9514be 0x25a0dbc3bf07f1 0x3b435e81b7057e) (w 0x11fc1e7409786ca 0x2ec48c860305b2 0x1c1c42a81cd0ace 0x12e4261825f012e))) (q (q (w 0x10fc36d81b713a2 0xd941ae80ed0d7a 0x2a541f38021066e 0x1b3403786d50d8a) (w 0x142c1e886da812f 0x8d404f804b00d6 0xbfc09b886b0066 0x159c2a286030ada)) (q (w 0x2a540ae82bf090e 0x15b2076c6ef14be 0x14ec29a8593026e 0xc8443841b79172) (w 0x11a436c86790dee 0x2c07686bd036e 0x57423381ab0836 0x1b5452f83e70042)))) (q (q (q (w 0x11cc372873508d2 0x2a5438383bf0782 0x21ac11a8a9a81db 0x50c15f82ff103a) (w 0x3a407f86bd026a 0x574076810101de 0x25c3668a5f00de 0x2a5438383c10dca)) (q (w 0x3fe208845e81db 0x35421a8aa70109 0x3fc0ae846508be 0x15a42fa40ff81a2) (w 0x1ac413f86db0216 0xf6403f804f07a2 0x17436a83e700d6 0x1b12027c6ef14be))) (q (q (w 0x40636686d509ae 0x8cc17380551111 0x13c08086b11276 0x1b3415f82a502fa) (w 0x1bbc52f805d0d7a 0x159c301858701aa 0x2a542ab84ab0b9e 0x18d423280210016)) (q (w 0x25c076845f00ce 0x91c2bb404f80de 0x17407f804e80cf 0x1bbc52f80210016) (w 0x3b42ab86bd0d8a 0x1192027ca95012e 0x25c076804f01d2 0xd8437d404f952a))))) (q (q (q (q (w 0x8a4309817d08e2 0x1c4414181cd117a 0xc7c19085d30cde 0x149c2768087046a) (w 0x18c408586f70d62 0x1c6c05d86470cc2 0x109c08a86d90242 0x3ec1fa873f0e0e)) (q (w 0x2a5437786c50daa 0x13c1f3806f088e 0x3a444983e0809f 0xff4426846306ee) (w 0x842b3839f0c32 0xae44ae859a812f 0x3fe04386b081db 0x3b4435884b0416))) (q (q (w 0x174c3378257039a 0xfca076c71b0bba 0x19e41d88363085a 0xc7c18e85270a46) (w 0x24c1e386f701da 0x48404b871b0c8e 0x1b1402786d90dde 0x201a04bc06f0daa)) (q (w 0x2ec31886db0ebe 0x7bc25c883a81db 0x213c19b80ed0716 0x13c377805f0016) (w 0x8423a8473066a 0x25c36c80bb0c62 0x73425c83b881db 0x1ac19b822309a6)))) (q (q (q (w 0x2ec31886b3118e 0x28543d84101830a 0x61408086db145e 0x12ac2df80ed0d7a) (w 0x1b64362815d0d62 0x11d4239833500ca 0x25c52f804f0dde 0x237451d80b681db)) (q (w 0x28405282450066 0x57402f80ed010e 0x11cc19a806500de 0x297c02786ef08ea) (w 0x21840a140b7812e 0x13400580cb018a 0xcd403280b701ea 0x25c239847514be))) (q (q (w 0x2a54377802102ba 0x2de2bf85f2812f 0x139429785490a8e 0xcec2ab86bd04be) (w 0x1444289883b066e 0x3b605d86310976 0x26341ae810508c1 0x214c1c9832f0016)) (q (w 0x297c010815d0a0e 0x3b427c40f58dde 0x1842076c4bb06fa 0x156421784710b4a) (w 0xc841f483eb0cf2 0x3d428788d50a42 0x111c27080ed0db6 0x191c36a84c701f6)))))))) (q (q (q (q (q (q (q (w 0x194c3e7871b0cc2 0x1b1436686d909d6 0x3b60378097152a 0xc5c41282e70149) (w 0x143c358892f078a 0xdf452484f903a6 0x1b140ae86db0976 0x1bbc03286cd0daa)) (q (w 0x2543ea40f594be 0x22cc005898d0196 0x218403280f50a2e 0x1f3c07684750e0e) (w 0x297c37786d909d6 0x1bc010815d098e 0x25654a8097009e 0xf12076c0e90a85))) (q (q (w 0x1b6a07ac3930a2e 0x186438380f50fea 0x3d6377805d0ace 0x6fc40e8a0102f5) (w 0x43405480a1052a 0x3d4232835d06d6 0x13c0ae87d507fa 0x1bc36a86c5003a)) (q (w 0x3b4005805d0d9a 0x297c0108097152a 0x1ac207ac6ef012a 0x8d4173806b0c8a) (w 0x33c07e80a90142 0xcc09b40fb80ba 0x52c40e81018142 0x1af407d81058286)))) (q (q (q (w 0x2c02e80f501de 0x840ae86ef0db2 0x1bc00e8a5f009e 0x25c54a809501da) (w 0x25e15c8486812b 0x102a076c475121d 0xf0c22a84f90856 0x159c27586190f9e)) (q (w 0xe941be83c50a1e 0x24265882b0db6 0x1b3436a81110156 0x1dd404889928157) (w 0x57410886770d7a 0x1802048c2ff0042 0x1dd41c240f5931e 0xf141bb80f50d62))) (q (q (w 0x1b3419b80ab0122 0xbfc36286d508ce 0x44406280c311b2 0x218403281430296) (w 0x57422380ed066a 0x3a4004804f00de 0x1bbc06580950f26 0x19a4430409194be)) (q (w 0x2540378115003a 0x4dc09a40ab94be 0x2274231842301a2 0x297c037815d01de) (w 0x3b605580910dde 0x50c09a81110849 0xf142b4814681eb 0x3f40508053103a))))) (q (q (q (q (w 0x344211833508c6 0x2c02e804f02ba 0x1bbc52f80210122 0x25403786690156) (w 0x57407686bd01ea 0x2c02e86c500de 0x1bbc52f80210122 0x57408240ed8156)) (q (w 0x2c02e806f009e 0x1bbc52f80210122 0x1da41ed40f58156 0x1ac02980510d62) (w 0x2a4050823505ce 0x254027815d01fa 0x84048800b00ba 0x3d406780ed0dde))) (q (q (w 0x6fc086409594be 0x25409b80330152 0x2c02e804f02ba 0x297c37780210122) (w 0xcd4106892e812b 0x294019803502f6 0x25413f881d0142 0x2ac07a80cf01a2)) (q (w 0x297c377800b00ba 0x13c037802102ba 0x207408140958122 0x297c0ae827f0296) (w 0x11d402788610dde 0x244005805d00de 0x2543778a5f0042 0x2a64308a5e814b)))) (q (q (q (w 0x143c28b87cd0db5 0x13ac3e780a9078a 0x1bbc52f805d0d8a 0x14c03f86cd0d62) (w 0x1bc36a804f1126 0x2c2398475066a 0x25437780210122 0x2c02e80a50202)) (q (w 0x5740488a5f0dde 0x13e54a804f0042 0xd43708053141d 0x1f9c1ef88910016) (w 0x4ac20b80490b66 0x297c54a802102ba 0x51a01ac04f0dde 0x49c1b9805d003a))) (q (q (w 0x322024c04f02ba 0x2c2d081230196 0x297c54a804f0042 0xd418a804880df) (w 0x13c52f806f0dde 0x12652f8a950cce 0x74048c31504fd 0x8402d8893012b)) (q (w 0x17409380350012 0x297c02786ef00de 0x33c18681408013 0x34439f809480b7) (w 0x12c05081bf0922 0x78c028817b0066 0x1bbc02e805b006a 0x2a5452f806f024e)))))) (q (q (q (q (q (w 0x124204ac15d009e 0xe740df873f01a2 0x27e01980a1013e 0x34402683490669) (w 0x51c0a08061003a 0x14c04f817b0622 0x12402d80950012 0xd4037812700ba)) (q (w 0x297c54a804f02ba 0x49c4ff40098dde 0x18c18889210016 0x2a54027802102ba) (w 0x13a00ec6ef14be 0xc54027403585f6 0x3bc44e404994be 0x49c0248034809b))) (q (q (w 0x19a201ac04f14be 0x17e40c286d907ae 0x5741b6804d0d7a 0x1bbc52f8a95009e) (w 0xef404840098012 0x12440688009066a 0x1ac40508235037e 0x79c02c80510096)) (q (w 0x5ec0198035039a 0x13c0ae812700b6 0x743778a5f152a 0x211c0df881e8013) (w 0x16c0a1817b0066 0x2c09180e90196 0x13c010815d0012 0x743778a5f152a)))) (q (q (q (w 0x5ec13682a88013 0x32c4878033066a 0x1c1c43a812301d2 0x2402e80650016) (w 0x2a5452f86ef003a 0x26027802102ba 0x61a00ec1c3014d 0x17742fc83270076)) (q (w 0x8625585bf0e36 0x119a00ac23d0029 0x65a01ac4650bf6 0xd5c479403b801a) (w 0xd1a002c0051366 0x1712024c5c30b4e 0x2302025c0110026 0x1ac2020c0410086))) (q (q (w 0x1f14358404383be 0x13e13386b0809b 0x1ac2028c4a50d51 0xa9c35840598e9a) (w 0x1fc041800a80b7 0x18e38486d480c3 0x1c5a032c7db1235 0x18c303406f81c6)) (q (w 0x1b4c2b385870d7a 0x20e30386b680ff 0x782048c0d30ab5 0x49444140958496) (w 0x27e20e827501ce 0x18b2050c9cd1109 0x242052c4c10afa 0x1ac048c19f07aa))))) (q (q (q (q (w 0x161c2c8815701aa 0x45c36940a78ace 0xb5a054c0d501c6 0x22b448a40ab80d6) (w 0xfbc36988e301ba 0x354035807300ee 0x159c38b85610c32 0x2ac2b040c98242)) (q (w 0xc0c22740ab8e2e 0x15c42bd824110de 0xd0405386b081a3 0x1b5409086cd01d3) (w 0x91c4e240ed8d8a 0x37c2b089af00ea 0x97c20a836f0606 0x48436686bd0b36))) (q (q (w 0x3be36a80ed0d8a 0x24a207ac5050f0d 0x3ee1f787270732 0xc0c07ec1d30439) (w 0x262411e80c9058e 0x17942df86b10c92 0xf1c26584ab014e 0x1b1407781210536)) (q (w 0x2ac36240c98daa 0x1b5406480ef00fe 0x88406a82b280ff 0x25c4358898f14e2) (w 0xc7419085d304ae 0x12ac2ce85bf0572 0x35419c8a648157 0x19425c88bb0802)))) (q (q (q (w 0x14ca064c0090da6 0x38416f857d139e 0x8f4538884b043e 0x2ac06486b1131e) (w 0x16fc2f286d30996 0x32600484ab0b3a 0x32435e80e30109 0x11543fa837f06f2)) (q (w 0x183c30c86530236 0x159c27588e30b3a 0x1b5403184050956 0x2436986cd0d8a) (w 0xfc2b8408580fe 0x29940ad861d0026 0x14cc06a849b04c2 0x19425c88bb0802))) (q (q (w 0x11541d484ab0b3a 0x238c20285670c32 0x11ac024403f8242 0x12b40ad83610026) (w 0x12ac2ce8a7114ca 0x159c30c84550752 0xe1a024c8e3080a 0x374373821f008a)) (q (w 0x8f4024815101c2 0x115401f83a90d62 0x238c2df86190ca6 0x132c255856709d6) (w 0x24369840502c6 0x1d0a01fc6c5078e 0x1ac41bb860f010e 0x25d444684550b9a))))))) (q (q (q (q (q (q (w 0x1af42cd80e30aa6 0x1bbc0318405007e 0x2436986c50daa 0x11a01fc08500fe) (w 0x1d62022c56100d6 0xc0403340498986 0x167c4d489cb0606 0x1c5c03a859b0d7a)) (q (w 0x1b3407686c50ac2 0xe3408a40678daa 0x1b4c06e87a880ff 0xc0c03580d507de) (w 0x1cc38b82c70596 0x19d411e845b00ee 0x48405386b114de 0x3f203bc0670d8a))) (q (q (w 0x2163588a6f047a 0xdd203bc0770da9 0x141f780470df2 0x1c041554005810e) (w 0x5f42cb82570f12 0x2a43b588cb1046 0x1b4c09084c30d7a 0x130c362807f0b36)) (q (w 0x11e03b8067007e 0x1a32022c0450d2d 0x29bc3588005041e 0x1af2002c353008a) (w 0x19c00286d300de 0x16362804700ee 0x1b44345808707dd 0x11dc10786b101aa)))) (q (q (q (w 0x1b0c35d82bf0cfa 0x160338077000a 0x21043b483b90c85 0x88410f817d039a) (w 0x8f403d84ab0b7e 0x130c02486cd0d62 0x33c0b540458012 0x7cc3c382e700aa)) (q (w 0x25a40cf806b0462 0x10343fa84990d62 0x1bbc36d834d06fa 0x2436986cd152a) (w 0x11e2b386190242 0x17407b828d00e1 0x1e1c04882e700aa 0x1560cf823103e6))) (q (q (w 0x297c3628045008d 0x11636a8005007e 0x1d140be80071081 0x12142e78257130a) (w 0xfc261859b0956 0x2436986bd01c6 0x12fc1d94047800a 0x10ac31586230936)) (q (w 0x1fd403a857b0afa 0xd3408d883310ce 0x1b3436280630db6 0x1af40718a5f0276) (w 0x183c255859d0da6 0x13ac3e785670c32 0x8d411640678012 0xfc265806680df))))) (q (q (q (q (w 0x1b540028045008e 0xda42198572808b 0x11e38784c30f12 0x5ec0e685190b1d) (w 0x1ce40be8199118a 0xfd402f806880cf 0x1a4033804680d3 0x1bbc35884ab0b7e)) (q (w 0x5742618049152a 0x114002803f14be 0x1a6043805480cf 0x1444236846b07e5) (w 0x13a411c871110e2 0xc74181830104c6 0x74c43e897309ee 0x191c03486b1047a))) (q (q (w 0x1bbc03186db0e36 0x1b4c0ae84cb0d8a 0x5a401f8a5f0012 0x11414d83c7000a) (w 0x5f4023406780ce 0x1ac2e786b3130a 0x166c07188330956 0x57454a86ef00c6)) (q (w 0x1af4022803f14be 0x1400486d300ce 0xc01c81f2807f 0x1e9a038c06b042a) (w 0x212c039817f0606 0x5f400880710d62 0x17942e7825d130a 0x166c41984ab090a)))) (q (q (q (w 0x38c0b486c500c6 0xf1c00486d30d7a 0x140228067007e 0x1ac407a8064800b) (w 0x1ac201fc06b00f6 0xfc25c801500ca 0x12941fe84950a66 0x44417086a91482)) (q (w 0x17743b980e9060a 0x91c050403f8e36 0x29b4022c3030602 0x166c12f867d0bbe) (w 0x173c329803f0d7a 0x1c6c25584eb0bba 0x1426586c50d9a 0x90c1238a78807f))) (q (q (w 0x167a033ca6d0902 0xb0c35840718b36 0x2a403340498092 0xfc36280490d7a) (w 0x30c31c403f8d9a 0x67c3ba87850d32 0x9940d9800a8093 0x2a024c0250092)) (q (w 0xb3c3eb86a9024a 0x5433a806b060a 0xe5402486b10d8a 0x126002803f004a) (w 0x5c436988ed00a1 0x19f435888d1006e 0x1b1435e859b04be 0x1401f83950092)))))) (q (q (q (q (q (w 0x107441586388093 0x130c1d689a50016 0x1401f80250092 0x126071823a807f) (w 0x2994228846b0671 0x47408c849307fa 0x183c2c38a710222 0x193c50640778ace)) (q (w 0x3ac00587eb060e 0xfa4365407f833e 0x161c53880770222 0x1c4203bc5670c06) (w 0x63c29984e90896 0x18ac2d782df097a 0x384055857b0646 0x74403b814d01ba))) (q (q (w 0x263c11e821f0442 0x4f4450807f0d62 0x12ac2ee82d90b7e 0x132c14d871b0176) (w 0x2a54369800509e6 0x243778a5f0d8a 0x28b203bc03f0d9a 0x1dc03fc6bd0b36)) (q (w 0xfc00486c50da6 0xd2c1fb83dc80ef 0x28601680988123 0x1cac01b86870036) (w 0x1dc1ca80911122 0x2a54004815d000a 0xde01f86ef14be 0x130c0d1881b008d)))) (q (q (q (w 0x66c3818a1680ef 0x1c3c023875111d6 0x1dc17584c31036 0x2284349800b005a) (w 0x2a540ae8005027a 0xdc01f86ef14be 0xfe4c78014806f 0xdc26480650d62)) (q (w 0x97c02285de80ef 0x1af42cd867d135e 0x2ec2ee85830d8a 0x11626580770e36) (w 0x24362807f0da5 0x1fe11e83da80ef 0x1dc03286b100f6 0xdc26480450d9a))) (q (q (w 0xc0c07e86da808b 0x8f433a82850d8a 0xa6c03286b114de 0x132425585bf0996) (w 0x97c4284065806e 0x19436286bd0b36 0x6f436980bb0b06 0x19602280370992)) (q (w 0x1b9c17f814f12e5 0x32c092823d028a 0xbc034800b0d62 0x12ac03b813d0b7e) (w 0x1b1452f86ef0db6 0x1940ae8009152a 0x140228025006e 0x129444588c0808b))))) (q (q (q (q (w 0x44c3b986a905c6 0x1c6c05385dd0222 0x19636d87590972 0x14362803f0d62) (w 0x18402a4069806e 0x1ac44c7807e80ab 0x1bbc09e869300aa 0x1a40ae800914be)) (q (w 0x1560028045006e 0xa442bd84b903ad 0x1b4c3e7830102e6 0x90c12380df01b6) (w 0x19c02484eb0b3e 0x1b3435e859b14da 0xdc00286db0d8a 0x152a030c055008a))) (q (q (w 0x15f43d3865d09d2 0xb84419886700ea 0x161c38d86610606 0x121412c825d0ace) (w 0x4425818c80cf 0x22f42bb86090b56 0x17744358243048e 0x19c2b3860f0e36)) (q (w 0x12142c18259130a 0x1af4071859b0176 0x2436986c50d9a 0x11ec265805500c2) (w 0x212000c045000a 0x1dcc181830100ca 0x1c6c25585dd0b7e 0xdc26586db0d8a)))) (q (q (q (w 0x2a01bc0050536 0x2a5452f802f013e 0x40128045006e 0x3542204037800a) (w 0x105c23482bf1032 0x1b4a02ac1150d7a 0x1b1435e80550092 0x1402280370002)) (q (w 0x26cc2a7873e8093 0x121434982570016 0x1af4071859b027a 0x243698a5f0dde) (w 0x401280370092 0x1b52000c005008a 0x25fc48a4005869a 0x116201bc6db0daa))) (q (q (w 0xb943544045860a 0x26a024c1110226 0x1e1441f817d0572 0x15609f87d50fa2) (w 0x1014443833f05e9 0x6b40ed406181ba 0x24644d7854903ee 0x1b4c02a86bd0e16)) (q (w 0x1ac403c80d500c2 0x21242b08717023e 0x1b5403186d90d9a 0x161c38d86610bba) (w 0x159c30c860f0c06 0x405d86310b06 0x5f410c827880ab 0x18c401a83370df6))))))))) (q (q (q (q (q (q (q (q (w 0x2422030c06b0176 0x238c48180dd0752 0x91c0fd4065801e 0x246433e85490486) (w 0x18435e870b135e 0x1c5c06a80650da6 0x1b5403186d90ac2 0x198430c8055078e)) (q (w 0x13cc000871b0ace 0x4fc00540558d8a 0x54c1cb406587e2 0x12541fe837714ca) (w 0x44c35484a51482 0x1452033c33f0222 0x2354181864107d2 0x864097857110e2))) (q (q (w 0x55c06a80e100ea 0x1bec0be80670b22 0x194369833f112a 0x138427984c71342) (w 0x1c6c32385dd0db2 0x159c30785870d8a 0x12ac2c480bb0c62 0x185c29040658d9a)) (q (w 0xbfc2b688bd0a1e 0x12942a285490a8e 0x189438589af0bbe 0xfc35880650d7a) (w 0x15436c84e10d9a 0x1c6c33086470bba 0x129417440658002 0x148402283e70d52)))) (q (q (q (w 0x141c286850f039a 0x13843238065072a 0x131c36286d90e36 0xa022c0550002) (w 0xf9401c83770162 0x1ac1e382150f36 0x15c420185c280ab 0x1fd419d83b30162)) (q (w 0x1b34002897f03ae 0x1b6c36a85670c32 0xc041308186800b 0x19d417680730a26) (w 0x8bc358406591fa 0x5f4002806500d3 0x217c19b801700d6 0x1b1436c883b0ac2))) (q (q (w 0x1e2c36a80630db6 0x2ec318871b0c8e 0x13ac3e784ab0b12 0xeaa002c001008a) (w 0x604460830100e6 0x149c03784fe80cb 0xfc1e583cd0d62 0x1ac38d86470d9a)) (q (w 0x74c032867480df 0x136438d864711fa 0x1ac03783c7004a 0x217c37b815702fa) (w 0x1b1436c80491076 0x1423d878b0db6 0x161c31882d90f9e 0x1142b380bb09d6))))) (q (q (q (q (w 0x7fc1fd40058002 0xb2c18d88d50a4e 0x1482022c4e1058e 0x29ba024c3a70a22) (w 0x1963588675008a 0x8618083030041 0x11da039ca410d51 0x1fe2cd86bd01c6)) (q (w 0x19d411e81d30041 0x1b6c005803b0d62 0x19c3668395004a 0x14424a81190db2) (w 0x107400081110226 0x1cc00284170da6 0x1b4c03f81110226 0x1b140898073082e))) (q (q (w 0x8600280630222 0xee39f87830669 0x1fb415a826b01a5 0x2712039c0f3033a) (w 0x29b403a82470486 0x1b44e5829c810b 0x2462c884ab041e 0x21c2036c06d01a1)) (q (w 0x7ac22a820b0792 0x1b5436686f707fa 0x1ac03987d50016 0x114367409b8a86) (w 0x17741a089890c92 0x1ac204fc71b0c8e 0x159c30c809f0136 0x20a40aa815701aa)))) (q (q (q (w 0x28cc072409b89e6 0x1fd408f80b107fa 0x1b6c36686d506fa 0x18642c384470536) (w 0x198c00780d50ace 0x159c2c38157098a 0x26c00080050b22 0x1401086c50002)) (q (w 0x1d4052883a8137 0x13cc36c86cd067e 0x37407080bb0c62 0x159c2c381570b22) (w 0x1fd422581d8814b 0x1b6c36c86cd0daa 0x183c30c80a5098a 0x1c6c2b385910cc2))) (q (q (w 0x14000809b0da6 0x21204dc0210d8a 0x159c2c38157001e 0x26c35e86cd0b22) (w 0x1b62042c0210d8a 0x5ea030c0d500c2 0x1b7403289f113ee 0x1b6434f806d0d1a)) (q (w 0x1ac38d86470bba 0x36400780d509e6 0x55c03086d301ba 0x1962c885670b0e) (w 0x1d041af80390e75 0x8540cb80550006 0x216201cc06b078e 0x29bc43e83010606)))))) (q (q (q (q (q (w 0x1b401c86b10cea 0x177414d86db0daa 0x161c0ab800f0e36 0x164436980dd0ace) (w 0xc0c165845c8073 0x15633a8a6f0602 0x55c03080650071 0x42b385910b0e)) (q (w 0x21401086c5000a 0x1860b686b08073 0xa7c001803d0add 0x1bec35e80db0122) (w 0xf1c10a8035066e 0x55c007806b01aa 0x18c42c885670b0e 0x19f435e40358176))) (q (q (w 0xd636c80350d62 0xe401a807f0da5 0x1b140108001010a 0xe60d3800a806b) (w 0x13cc039809f0d61 0x159c2c3815700d6 0x164406a84170faa 0x151404b8a2680cb)) (q (w 0x11a403284c50d56 0x164406a84170e4a 0xe8c3d280570072 0x35420b852d0fca) (w 0x161c0ab806b0b22 0x91c43840398ace 0x11ac2d6818b0c2e 0x7642be85750df6)))) (q (q (q (w 0x1b6437b8075067e 0x131414d86cd131e 0x183c38d8661014a 0x55c00780bb0c62) (w 0x1b4c06e85670b0e 0x8da02bc5910072 0xcdc09883fd0e7e 0x1eec3a083e70f4a)) (q (w 0x183c1ca893113b2 0x196369806b0ace 0x1ac2036c0250015 0x1dfc036819700aa) (w 0x37402b8065098a 0x161c0ab80390da6 0x436285670b22 0xe601a8021000a))) (q (q (w 0xe3c28082510101 0x1ddc3d282ff06ce 0x1f941d185df098a 0x1af4148852d0e4a) (w 0x181c35e4055882e 0x1401a80550da6 0x1ac06a871b0bba 0x16442b3858702ae)) (q (w 0x1601080010072 0x46c4ce80e105e9 0x180c2c3867b067e 0x862b386190c1e) (w 0x26fc3a0808703dd 0xd601786ef0012 0x15c402580e102b5 0x1004130849b0c3a))))) (q (q (q (q (w 0x1b6c3c589dd0962 0xea401086cd006a 0x186416c891506ee 0x159c05d88e30b0e) (w 0x1b64263816300ee 0x1b4c20286c50002 0x1b5403180050012 0x2a1c2368604806b)) (q (w 0xe5c0a8807900ea 0xe600486d308aa 0xffc1bc85f1050d 0x1c6c330839f0786) (w 0x196c31585670c32 0x17c4203404b8bde 0x18ac02585b90072 0x159c30c860f0c06))) (q (q (w 0x12e00486d3067e 0x12bc1be85b90071 0xe600486d3067e 0x20ec01c804b0981) (w 0x1b4c366833f09c2 0x186430186d50012 0xe605d86310ace 0x11341f1806b02b5)) (q (w 0xebc0fe404b866e 0x11b414340558656 0x126c30f85eb0bda 0xf0c215805500af) (w 0x298a02ac4e108aa 0xf84032c83b010e 0xb44222404b8096 0x149c430854d0642)))) (q (q (q (w 0x12c1f383f70e7e 0x138400486d307fa 0xf8419b80648097 0x11b433c406587ba) (w 0x149c213832103fa 0xe7c03283e70e7e 0x26fc02a83770096 0x58c00486d309e6)) (q (w 0x161c38d86610c8e 0x2ec31885670c32 0xcb4310404b89c2 0x14444db40558936) (w 0x11541e1842b00ae 0x186438d86610c8e 0x4437d40578ace 0x11b4224815b0c0a))) (q (q (w 0x2cc38640118896 0x152008c3fd0022 0x152032c46d08d6 0x1c341b88431067a) (w 0xe0c008839f00ca 0x131436d805706f6 0x297c0b186d30096 0x1c6c33086ef152a)) (q (w 0x18c42b3860f0b0e 0x1b6427080090176 0xd401c80050002 0x18c00086d90daa) (w 0x139c3694011800a 0xc400540358012 0x32c0e3873f066a 0x11a4084810d0132))))))) (q (q (q (q (q (q (w 0x114401980250036 0xff40bd86cd0712 0x281c5008067092a 0x1b4c0ae80510ac6) (w 0x2a542b3860f0012 0x53408886ef14be 0x13b2018c6d902c6 0x1d450c852b07d2)) (q (w 0x1b4c0ad886708a6 0x1c6c33086470012 0xd42b3860f0b0e 0x123c050800a8073) (w 0xe5c1bb86871216 0x228401c80d502a2 0x297c54a815d0f16 0x13840b180510dde))) (q (q (w 0xcfc05d86311076 0xe600486d30db2 0x205431584f30981 0xb41f4886d0be2) (w 0x4a41bb800b079e 0x1ac1fe8563091e 0x5740ad8a8708a6 0x159c30786030b0e)) (q (w 0x18c441d86ef152a 0x24369833f0176 0x1302025ca5f0d26 0x185c315857d0702) (w 0xfa40ec846b0be2 0x38406e83d3072e 0x12e401c804b02a2 0x1b4c366833f1076)))) (q (q (q (w 0x183c301871b0cc2 0x2405d86310ace 0x436280310db2 0x44002816300a2) (w 0x41c16984828073 0x32c51e80e7140e 0x574017800b024a 0x943778a5f152a)) (q (w 0x152c181888e8097 0xc01e84e10cde 0x19540c4825904ba 0x60c4c282a302b6) (w 0x1dc35e859b01c6 0x14401c83c70096 0x19840b181690da6 0x160c2b385870e36))) (q (q (w 0xc436c80090176 0x400280110d8a 0xaf412383288003 0x1607885428007) (w 0x1c3a008c19b02f5 0x4c37d40319192 0x18c406f81890902 0x25bc46040138176)) (q (w 0x2ec16c853307fa 0x12e1b080b68073 0x1ac2028c1e90d61 0x68435840638116) (w 0x19e0f386b080cb 0x1ac2036c19f0d61 0x2243584073844e 0x1de11286b080eb))))) (q (q (q (q (w 0x1ac203fc1950d61 0x1f2c3584081849a 0x21e10a85b0810b 0x1ac2044c77d0d61) (w 0x854314408b893e 0x25e10a81a48123 0x1ac204cc9110d61 0x1e84358409b8e96)) (q (w 0x28642d86b0813f 0x1ac2052c7550d61 0x1fb435840a78e8e 0x2ae48986b08153) (w 0x1ac2059c2151325 0x1e3c35840b792ee 0x32648d86b08187 0x1ac2068ca3f0d61))) (q (q (w 0x298435840d98ce2 0x37610a885c81b7 0x1ac206fc9430d61 0x240435840e184aa) (w 0x3a610a881681cf 0x1ac2075c7c10d61 0x199435840ed93d6 0x3c635286b081df)) (q (w 0x1ac2079c90d0d61 0x64c35840f588de 0x3f60c886b081ef 0x1ac2080c1b50d61) (w 0x102435841039062 0x42622186b0820b 0x1ac2089c30f0d61 0x282435841158f92)))) (q (q (q (w 0x4664d686b0822f 0x1ac208dc9a50d61 0x6a4358411d847e 0x34e06986b08243) (w 0x1b4a04ac0950d61 0x2bc39641258012 0xf400781f903ba 0x1d242fb82a1054a)) (q (w 0x8f442581850c8a 0x1e240dd8086801f 0x5ea01ec4c30392 0xa5433980878372) (w 0x32c21040af821a 0x129452081450872 0x4a64a3879a8197 0x29bc38d86470089))) (q (q (w 0x2312022c6bf0cea 0x245a097ca6f1496 0x17e39f83e300be 0x4c628783e711c1) (w 0x276a09ac2dd0001 0x438d85dd0b36 0x402888fb14be 0x3d4095824e826f)) (q (w 0x14417b82fd05fe 0x2041f640f58002 0x3d4323895f0a4a 0xe5400082350e36) (w 0x1434075850f0456 0x1442638509023a 0x27e2075c001026e 0x4dc07585b501fa)))))) (q (q (q (q (q (w 0x15b2075c00100a2 0x29043b185db0942 0x4ac18a85d7094a 0xd842ea40f58002) (w 0xb6c024883b0a8e 0x1e2c38580130cf2 0x1b6436d859b0dee 0x198432383c70d7a)) (q (w 0x15ac31e87230e36 0x22d208ec0eb0956 0x175c2528a410742 0x4095831507ae) (w 0x151c184804a826f 0x19e402484cd0a92 0x1e2c38580030bbe 0x1af436c859b0dee))) (q (q (w 0x47436d81370d52 0x1c6c33086470bba 0x3ac2b5863d0e46 0x297c07a81368093) (w 0x162024c0eb0092 0x1c6c2ee804b8b36 0x12a07ac00114be 0x177402488fb14be)) (q (w 0x2024c0010e36 0x9bc000404b84da 0x4f60f28000823b 0x209fc1ed0001) (w 0x1684000405180a2 0x4b609680008283 0x2095c12b0001 0x49c000414385e6)))) (q (q (q (w 0x48e0918000824f 0x20a2c2f70001 0xbe4000414785f6 0x53618a80008297) (w 0x20a8c2fd0001 0x10c000415384e6 0x19e03380008087 0x20aac2770001)) (q (w 0xbbc000415b84e2 0x5ae189800082d3 0x20b6c3110001 0x1744000417185e2) (w 0x6063bc800082e7 0x20c1c5d90001 0x14dc00040898112 0x22e0458000830b))) (q (q (w 0x2048c0910001 0x29c00040a18142 0x1360268000814f 0x20c3c8fb0001) (w 0x1e3400041898f46 0x6364af80008317 0x20c7c6ff0001 0x1bd400041918b6a)) (q (w 0x6564bc80008327 0x2055c0ab0001 0x2dc00041978e6e 0x30e0618000816f) (w 0x20ccc1350615 0x1fbc000419d93f2 0x6865058000833f 0x20d1c7c70001))))) (q (q (q (q (w 0xedc00040d181a2 0x6a62548000834b 0x20d5c7e90001 0x364000405980b2) (w 0x6b6518800081b3 0x2073c0e70001 0x3a400041b391de 0x6d609a857881d3)) (q (w 0x20dbc5090001 0x25f400041bf8fe2 0x3be07780008387 0x20b3c1670001) (w 0x175c00040f181e2 0x72e3df8000838f 0x20e8c1350de1 0x1fcc00041d38406))) (q (q (w 0x75e3ff800083ab 0x20ecc8050001 0x204c000417982f2 0x7763a7800083b7) (w 0x207ec0fd0001 0x6bc00041018202 0x360068000835f 0x2082c1050001)) (q (w 0x23e400041098212 0x44e089800083bf 0x208ac1150001 0xa3c0004117822e) (w 0x78e3e9800083c3 0x20f2c3550001 0x16c00041218242 0x79e209800080b7)))) (q (q (q (w 0x204ec1350139 0x2140bd40018eb6 0x4d630d8682810b 0x1360ef804d0109) (w 0x290410385390ad9 0x5340e384a50ec6 0x3fc54940858256 0x1aac36941e982fa)) (q (w 0x1c2c354854503a2 0x13140f5c6bd0b36 0x1c6c33084ab010a 0xaea0f6c0eb0092) (w 0x7aa0f7c4890286 0x7ae38d84ab0cc2 0x7aa07bc08101ed 0x131402481ed026e))) (q (q (w 0x61c0f5413781d6 0x4dc02480eb098a 0x297c0428186826f 0x1260758049026e) (w 0xcfc3ce80e3039d 0x297c36c86cd0256 0x3ac35e812500ce 0x1212024c049026e)) (q (w 0x5440718257057e 0x4940248a5f0256 0x6c2024c1370d7a 0xab2042c00d00c6) (w 0x167c24b82b90036 0x23040be82ff06ee 0x1bdc3c583b50296 0x45c0f1812d0db6)))))))) (q (q (q (q (q (w 0x7341e38167010a 0x50c01c401b80ce 0x5f436980e104ae 0x7343c583b512b2) (w 0x1c8c36d86d900ce 0x278434f41378ad6 0x7bc05283fd0da6 0x54c3bf81730016)) (q (w 0x1bdc2b3860f026e 0x3ac262801b0d9a 0x54200dc0670092 0x2140f1800b025a) (w 0xb341684137804a 0x10406a80e508ca 0x1bc0ab8481015a 0x5f400b86d3066e))) (q (q (w 0x1e2c42f89591076 0x1b6436686db0dee 0x15ac2ce87230c7a 0x24d200bc29b0956) (w 0x2c3698887014a 0xff42b3860f0db2 0x1dfc0b980f10912 0x4dc00b816702a6)) (q (w 0x3ac02484c50036 0x6e0e38a5e802f 0xe436681cd026d 0x95c0a984bb12b2) (w 0x297c09586db0036 0x1b64092856b0e46 0x5e0758049002e 0x131c0738569036d)))) (q (q (q (w 0x1cfc1dd80a28073 0xcc066807d0076 0xae434b80ff131a 0xbfc0bd83250492) (w 0x1794045814b032a 0x1b62019c0430956 0x2664234859b0cf2 0x1af2019c1170066)) (q (w 0x1b4c094806b096a 0x12ac2ce808b0066 0x1e6a019c0170072 0xa603182170052) (w 0x2437780ff0251 0xe404580290066 0x166c1944029802e 0xa411a84ab0bca))) (q (q (w 0x53443081e08067 0x2504019815d14be 0xe4045802900ee 0x53407a4029802e) (w 0x1c2014c029028e 0x292436a403385fe 0x73436d86cd0db2 0xa4050856b0c7a)) (q (w 0xa600b808b098e 0x51c0a68a5f0065 0x362014c0290067 0x1bbc08a814d01ee) (w 0x7a4346403994be 0x166c10781b51352 0xee01480390d7a 0x2c400182890f51))))) (q (q (q (w 0x1af40388013023e 0x12ac2ce85e50db2 0x198438580390007 0x25fc268871b0a26) (w 0x14436686db0daa 0xec0148017039a 0x1ee405040138066 0xce03081208053)) (q (w 0xcdc4d482190df5 0x1ac019879b0b36 0x35407181570da6 0x15ac2c8859d0e46) (w 0x1af408880170956 0xce00981010db2 0x144082818b020d 0x9c23482948077))) (q (q (w 0x33c01d879b0cf2 0x67c01680f702f6 0x1bbc2cd81a101fe 0xcc0ae8a9514be) (w 0x5c36c80130202 0x1c2c1218002804f 0x166c2f286610652 0x1b6c4bf84ab0e36)) (q (w 0x29a001c6cd0daa 0x55c267806b02fa 0x12ac2b5859d0e46 0x44400180290972) (w 0x5ea001c6f70db2 0x70c0a284c7023a 0xb60288029012a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11946664090),(1,69521278336098904108810272),(2,8486470661088258187378),(4,1761313),(6,117661637206151),(7,6491138687271034080913202864381999),(8,1040430481513177223),(9,126456052269102),(10,3154378766),(11,15436832814),(13,14698299425),(14,70427492918818678030581896),(16,517970588104056911),(18,14698537099),(19,126457730220078),(20,8670987648019868114990),(22,39050737870194867395678305590902374446),(23,113811735502881),(24,1058472920589451378),(26,5302198305),(27,104580717454789895864901658),(28,84670046126113),(30,8671010146222164820015),(31,13824811040),(33,11611234350),(34,8486321987316315709472),(35,581901641457230741620535795826),(37,12148170899),(38,93468824289326),(39,127008760717358),(40,15771983918),(42,418880949934686236),(43,282282671560074036738823258138),(44,1441245343005392928),(45,129202952192046),(47,8523350638984000815243),(50,127004801294382),(51,11476754478),(52,70730204160225929742893102),(54,127005875298350),(57,94019452526638),(58,113809051181102),(63,127004935774254),(64,97318121644078),(65,57494912166266088324436146942078353434),(66,113811735502894),(67,101716906573991),(68,129758144315438),(70,1288072927291637782),(71,113259563843727),(72,1053940179675463727),(75,8523413684433464639535),(76,1040428282355720238),(77,792727003308638254),(78,7342497225312352008637223834566662),(79,101716235460654),(80,8670987648019867975726),(83,129203757498414),(84,968374537145081902),(85,103365704048686),(87,65288709626221914680901768),(88,50032745381907),(89,62870489020577737673375791),(90,963870385950072966),(91,101716369686574),(93,420),(96,1396215945881903154),(97,96766755168302),(100,1040455771018821678),(101,542282421675042377043832676467),(104,8670793958046955520046),(105,833264898251276334),(107,100065759060000),(108,846769099258085422),(109,1040455773166034990),(110,8633846428353745231919),(111,1044962121572474926),(112,7932924208294592069678),(115,129205233991726),(116,1053945678844493871),(118,1058470171138678830),(119,824257148502597678),(121,1044962122310950958),(123,92918464438318),(124,4381530368342877992106098234032262),(125,8671010164368804864142),(126,1058446529088340014),(127,113809185431598),(129,8523220006007638736942),(132,1040432131183296558),(133,15435694127),(137,100614643007534),(138,86320656302126),(139,94018043166766),(140,1040455769877757998),(141,1040455772629164078),(142,12148170866),(143,1288079526508888075),(145,10537361555),(146,704545),(147,10537361547),(149,14698127515),(150,14698111123),(151,91280651690958680584699936),(152,202326046023727),(153,1657368647431479341),(154,819734301045604384),(156,66498779098929819039178891),(158,15772000427),(159,15771984011),(160,98415552807026),(161,12013887643),(162,12617924778),(163,12617859226),(164,8523364134390055624818),(165,12617924762),(166,1548445),(168,11946770586),(169,12282388594),(170,12013690994),(171,157232310468622),(172,8671010155020405497970),(173,12282388627),(175,98416425255046),(176,10470162465),(178,10201727009),(179,12281856078),(180,12685041835),(181,1548461),(182,12684992669),(184,12684976283),(188,100067169353843),(192,12617924747),(193,100616455241842),(194,93468824330354),(195,14698234013),(196,12416622746),(198,100617327837352),(199,12617703571),(200,103366375325810),(201,101167352037490),(202,12148162714),(203,15168086130),(204,274748167525040156),(206,1548456),(208,10537361542),(209,100616589492363),(210,846763050601955374),(211,968389382498607239),(212,103366375071858),(213,846777345796784242),(214,129207784521867),(215,1017933376915955826),(217,129204562903086),(222,1040455773166624883),(223,103366375194738),(225,129203958825006),(226,79724190687278),(228,1908873),(229,15772434605),(232,130870426222776371537772573),(233,100615649935474),(234,819748601005752435),(235,100614911615090),(236,109413688991858),(237,1040440377856041074),(238,124259243548786),(239,12148097178),(241,100617327558790),(242,100616723734642),(243,12282208403),(248,113812742193227),(256,96767157788718),(258,47834259308599),(263,458769),(265,12148154512),(270,6125540257300004097690147737665578),(277,96768433111086),(297,31435871654542306642878486),(317,819754100241612915),(319,990895282450432033),(325,115461137539186),(331,127007485648942),(332,127008761127078),(343,927841584031326240),(354,12214665304),(356,1058472920454586482),(364,3449203),(365,1950106471165780000),(429,8523413693231168536710),(436,127008761258150),(463,50583642456090),(476,129207784546474),(502,13825605713),(505,3099417838839076028432),(525,118211661160562),(539,8634058125027579355278),(541,127006882013353),(542,91268994965550),(554,1558295504352788506),(572,270242368068960270),(574,100065222295584),(576,2147663886),(597,432),(601,12322906976431257542726),(602,1288077325875019790),(603,43433863675926),(609,129208120270962),(611,15436898419),(612,15705333875),(616,486447589735653418),(638,1914056233065988110),(660,950359589014364275),(664,522480784801194034),(672,134154512908402),(687,4026925088),(691,428),(693,424),(705,3449143),(706,468418345470132256),(707,3514655),(710,79724190720046),(712,2147696662),(717,1491001),(718,3547423),(735,3547439),(736,238047958810662),(743,3547447),(751,175925887426592),(752,134150553231474),(754,3547457),(768,409871001766641678),(769,3514703),(780,3514715),(798,3481963),(810,126456051392551),(815,124259109585010),(817,124259244089458),(826,4026916896),(830,3691372576),(845,117659959230487),(848,986407080079450226),(878,824258247879999602),(887,1179681),(891,1884265),(897,124256962101362),(905,6912868400),(909,413),(911,3837319114888812216342),(912,50029926785038),(913,3481959),(930,8338910223695174844530),(946,3481903),(951,1040432681274703918),(964,1058473471284396146),(965,128658296430691),(970,3481969),(972,8043748803868984664179),(974,8634062630277010899082),(990,129207784038539),(1004,114363102093451),(1019,977398780709625990),(1025,100617193595030),(1029,972895730905047175),(1036,1040449725517127830),(1044,287),(1049,1745010702),(1050,986406525491798130),(1051,1058470171474780360),(1052,175933739204640),(1053,196819494387782),(1058,1040455772629557383),(1061,175925887434799),(1071,1612351895698726950),(1088,1058466323519627465),(1097,932325396812185633),(1109,932338592495321134),(1112,114363102224523),(1120,58830449360938),(1121,1058460275534053515),(1132,1040449725315375251),(1136,202317387923503),(1138,15638143153),(1150,202317388111919),(1162,12765664862997775466522),(1169,120410617741466),(1170,15638143144),(1180,31435871731116144759070767),(1183,128104447197230),(1186,927841582420713487),(1188,93469629595694),(1190,828762948696850455),(1195,13355924648408021327914),(1197,927826745054322822),(1206,101167351849095),(1215,119860592730187),(1218,1396163716999208998),(1223,13824811023),(1228,118761685672083),(1236,3758489632),(1245,8523413693231168536719),(1263,100615582834826),(1265,936862535235256395),(1268,96768164479022),(1288,8634098644228005576842),(1295,108203104088588605979025455),(1306,1040455771018895529),(1327,1277985),(1332,47832447057946),(1335,3758481440),(1344,59847953079089831810809991),(1353,11141234737),(1354,1245217),(1360,97318390079534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561523 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1b6c4bf802100ad 0x6840a681c5005a 0x44452f86ef02c6 0x49436686d50db2) (w 0x4c37b80270006 0x38c09a4003802e 0x1ac0e140138902 0x297c354819d0e42)) (q (w 0x3440f181a1028a 0x144001808501da 0x9e00b86d5098e 0x28401487bd00b5) (w 0x9e00b84c7004e 0x9c07e819d0321 0x2532013c00300a2 0x78c10784810572))) (q (q (w 0x3fc03a868d0dde 0xcdc0be806900d6 0x1c8c042883b10be 0x1b643c586db0ad6) (w 0xa60018017004e 0x27403c83430c01 0x8409280b1023e 0x1b6c3c5897f0d9a)) (q (w 0x167431e86d90daa 0x9c01484ab0ad6 0x44c0054021802e 0x6bc1e380a9000a) (w 0x1314010816702a6 0xe0018017004e 0x160bd816b0155 0x14408b84190f39)))) (q (q (q (w 0x862ef86ba802f 0x4e03580ff0025 0x9e0e081bb0455 0x5ea014c12b14bd) (w 0xb6021811701ee 0x163411a81610abd 0x632019c04d0456 0x27a201dc0811542)) (q (w 0x12603f80419072 0x4c024819502f5 0x1b4c02184ab0bca 0x6cc2648003037a) (w 0x6e00d814b05fe 0x1b5435e84050409 0x1cc26e40498da6 0x6f40248337086e))) (q (q (w 0xc00d81b30992 0x15e08d81168037 0x12ac00985e50081 0x1fc2a0841b0da6) (w 0x52c17f819d0aca 0xa5c08b80030072 0x10f200dc0030036 0x161c25a855f00d6)) (q (w 0x13c08b40398ace 0x13e26480030083 0xe435e40618366 0x1c8401040398da6) (w 0x5c354811900d6 0x40bd807f0072 0x19c0218003032a 0x1c25585e50992))))) (q (q (q (q (w 0x6cc00d82ff00c2 0x452f40178296 0x11f200bc0170003 0xbfc01c841b005a) (w 0x1fc0a585650a82 0x10c00b819502f6 0x60a880010006 0x14426480570005)) (q (w 0xcdc4918048802f 0x13240de84dd06d2 0x5ec03f80c700a2 0x10c00080170096) (w 0x30435e40178006 0x86028804e8037 0x266426f84690589 0x5ec03f835b01e6))) (q (q (w 0xc01080070096 0x5c02884c90086 0x41c0b240078002 0xd6421d8200802f) (w 0x166c16d40218292 0x1bbc36984ab0d7a 0x55406c802d0042 0x5a40038141023a)) (q (w 0x1e000800300ce 0x5bc083869b08f1 0x8d4040808f1032 0x1404c809f004e) (w 0x16c0358003029a 0x77c29480e705fe 0x1c0ea80bf0172 0xbfc00940058002)))) (q (q (q (w 0x6f43698147009a 0x1426480070006 0x5e40ef817a800b 0x2040474013800e) (w 0x1fc04c827b1292 0xc002801302ee 0x5a002c0070002 0x9ec04080b9017e)) (q (w 0x5dc04c809f004e 0xc002815d0026 0x4d2002c0070002 0x412b84ab0b82) (w 0x2c061817d05fe 0x614001822b00ca 0x1400381470412 0xbfc08a80328027))) (q (q (w 0x8c005807f028e 0x1340c280990876 0x408e801302f6 0x4e0038003000a) (w 0x59401187f701f1 0x9c45580810876 0x5ec03f8099013e 0x5740048a5f02da)) (q (w 0x4740a3804d0026 0x40038005030a 0x29a435e40018006 0x13240de80058da6) (w 0xc00080510222 0xc0968040800f 0x4e02880010992 0x1574259851f09a1)))))) (q (q (q (q (q (w 0x1b6c2cd86cd0daa 0x1c6c33085670c06 0x119c231833708d2 0x5e08b80bd018a) (w 0x40e6800301b6 0x4c02880070992 0x8404186d28043 0x159c2c386190026)) (q (w 0x1440008111000e 0x45c0918a5e800f 0x14426480030236 0x44401480368027) (w 0x4c2b38619024a 0x1e0288001000e 0xa5c08b88d90009 0x4e00180010222))) (q (q (w 0x20d406f893f1249 0xafc0e840218d42 0x8436986bd0956 0x4ac09686a9022e) (w 0x8600380030002 0x3540ab806b0055 0x7242b385910b0e 0x5c03280df06b2)) (q (w 0x14400081cd0222 0x1401080030026 0x297a002c0010222 0x4e0018297034a) (w 0x48c4ab84b90e89 0x297c36d86d50d9a 0x4c2b5863d0012 0xa40a18171039a)))) (q (q (q (w 0x14400380050002 0x1e096800a800b 0x12ac2f2859b00b1 0x23940864013800a) (w 0x84c21d84db05aa 0x7c011801902ca 0x26c0328949038a 0x57452f81230342)) (q (w 0x1400180010026 0xa6451a876e8003 0x222002c06d0192 0x25b40af80530ad2) (w 0x8240bd80b71006 0x8ac01d8213028e 0x132405380510212 0xc000806d000a))) (q (q (w 0x136c26f85848027 0x8c15c86ef07da 0x4c077895b056a 0x8d401d815b1156) (w 0x144053822b0212 0x4002806d0992 0x15942f040058006 0x62406981d70016)) (q (w 0x1b40c98183037e 0xa44d4401380ce 0xa2c2788331083e 0x34c54981db09b6) (w 0x40c00581d703b2 0xae403380e10026 0x140a981930212 0x6001800100da))))) (q (q (q (q (w 0x13cc53782bf0089 0x166c00740038002 0x160c35e80010db2 0x15ac05d85dd0eca) (w 0x1bdc50f40058e36 0x1c8c00280010db2 0x32a002c6bd0ad6 0x19f4000400f829a)) (q (w 0xf9c4f188c08027 0x20ec389821b066e 0x1ac2b5872310be 0x6627e856a802f) (w 0x200bc23d002d 0x12dc000401f802a 0x44a2801e8043 0x4c35e40238026))) (q (q (w 0x9e01f80008027 0x2c0f1818f0561 0x230c098850a8053 0xbfc0148399027e) (w 0x453786750572 0x3ec006871b0c8e 0x9c009801f00d6 0x940f18090803f)) (q (w 0x1e01280070002 0x22c410e83e70265 0x96142823d039a 0xf9c36d84f511c1) (w 0x51c08887d9122a 0x60412b8533004a 0xbfc36a8029080a 0x1b4c53786750572)))) (q (q (q (w 0x191c2b386190536 0xb6425585bf0e36 0x211400080070176 0x7c26584c9037a) (w 0x6b2003c013004e 0x63c097401f8732 0xbfc0a281cd0016 0x16fc0f180010cea)) (q (w 0x96263801f0956 0x1e642078881106d 0x9400681a71016 0x5c00a400d898e) (w 0x436c86db0f16 0x4c0138007001a 0x2a54095800e800f 0x1c004815d14be))) (q (q (w 0x640fc8198801b 0x152007c25b02fe 0xe7c29883790862 0x514088825708aa) (w 0x159c30c814d028e 0x640e68035080a 0x1b3436a898f047a 0x340b1812514be)) (q (w 0x7c200ac0070002 0x1864419845500d6 0x53c00740178ace 0x5c00d89851096) (w 0x173c19b823d057e 0x2425580490bca 0x1b542028a5f0276 0x3e09286bd01c6))))))) (q (q (q (q (q (w 0x17c09384a70271 0x1bbc0f388930016 0x3c0178a9514be 0x5400680070002) (w 0x2ca002c005001b 0xf9c02e81a302ea 0x42c00588930342 0x4002802f03ce)) (q (w 0x1bbc006801502ba 0x25a002c00714be 0x1400084c3069e 0x35408881d2800f) (w 0x59c000808d02ae 0x59c000807b000a 0xaba006c829000a 0x8a007c0010042))) (q (q (w 0x2a540064015952a 0x4404b4015802a 0x72c41b834b06d2 0x426187030cbe) (w 0x4600283c702ce 0x5040bd835702b1 0x440cb801f0396 0x2008c0050986)) (q (w 0x541e3816701ae 0xee200aca95000a 0x1c0058335027e 0x130c16481dd0cc6) (w 0x38c0074007800a 0x1af400386d30022 0x11a001c00d0006 0x543c489bb003a)))) (q (q (q (w 0x43a003c0050986 0x66c0dc80af016a 0x72c0cb817b000e 0x130c0088031007a) (w 0x240ae80150002 0x140018a5f0dde 0x149c1d883f2800f 0x172c235879511fa)) (q (w 0xa9438f8939067a 0x1b6432a86f704a6 0x38c15f823d000e 0x49435e86ef0126) (w 0x52003c0010006 0x1b74043400b93be 0x4f400581830562 0x140a981e5027e))) (q (q (w 0xc52f8007002a 0x1e00680128007 0x129413f80dd030d 0x1bbc0018001029a) (w 0x360038a5f0256 0xa040cc81f501d1 0x1c6c2ee80011096 0x6c4c2817f04ae)) (q (w 0x297c09d814d057e 0xc00080bb0b06 0x600381250d7a 0x2c0eb81d91501) (w 0x6a40d587451422 0x540a681e7001a 0x54c37780090006 0x140038a5f0002))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h31 h32 h48 h55 h56 h59 h61 h79 h95 h96 h97 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have good : Claims4 f s2561523 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1103 82),Z2067,Z3684⟩,⟨Z330,(R u18 Z1293 18),(R Z2297 u61 61),Z3896⟩,⟨Z600,(R u32 Z1501 32),Z2732,Z600⟩,⟨Z924,Z1868,Z3331,Z924⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1154 u31 31) u55 55),(R Z2114 u97 97),Z3746⟩,⟨Z401,(R (R Z1363 u31 31) u59 59),(R u126 Z2363 126),Z3934⟩,⟨(R u15 Z634 15),(R u32 Z1623 32),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u15 Z634 15)⟩,⟨Z962,(R Z1901 u97 97),Z3489,Z962⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1196 32),(R u98 Z2160 98),Z3810⟩,⟨(R u65 Z447 65),(R u60 Z1403 60),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4045⟩,⟨Z718,Z1764,(R (R Z2961 u123 123) u125 125),Z718⟩,⟨(R u82 Z1008 82),(R u98 Z1944 98),Z3553,(R u82 Z1008 82)⟩⟩,⟨⟨Z282,Z1254,(R Z2218 u111 111),Z3858⟩,⟨(R u15 Z530 15),Z1453,(R u60 (R u56 Z2652 56) 60),(R u15 Z530 15)⟩,⟨(R u15 Z779 15),(R u34 Z1801 34),(R u128 (R u126 Z3214 126) 128),(R u15 Z779 15)⟩,⟨Z1053,(R (R Z2008 u111 111) u119 119),Z3617,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1113 82),Z2080,Z3706⟩,⟨Z342,(R u18 Z1306 18),Z2307,Z3907⟩,⟨Z613,(R u32 Z1514 32),(R (R Z2748 u119 119) u125 125),Z613⟩,⟨Z937,Z1880,Z3339,Z937⟩⟩,⟨⟨(R u65 Z130 65),(R Z1176 u95 95),(R u34 Z2119 34),Z3771⟩,⟨Z405,Z1375,(R u126 Z2375 126),(R (R Z3952 u48 48) u112 112)⟩,⟨Z653,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2912,Z653⟩,⟨(R Z967 u81 81),(R u34 Z1910 34),Z3496,(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z225 65),(R u56 (R u32 Z1202 32) 56),Z2172,Z3828⟩,⟨Z455,(R u32 Z1411 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4060⟩,⟨Z722,Z1777,(R u60 Z2969 60),Z722⟩,⟨(R u82 Z1012 82),Z1962,Z3575,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1264,Z2223,Z3864⟩,⟨Z542,(R (R Z1470 u31 31) u61 61),(R u60 (R u56 Z2665 56) 60),Z542⟩,⟨(R u32 (R u15 Z785 15) 32),(R u98 Z1828 98),(R u128 (R u126 Z3218 126) 128),(R u32 (R u15 Z785 15) 32)⟩,⟨Z1064,(R u56 Z2014 56),Z3632,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1120 82),Z2093,Z3726⟩,⟨(R Z352 u79 79),(R u82 Z1323 82),(R Z2324 u111 111),Z3913⟩,⟨Z618,Z1534,(R u56 Z2756 56),Z618⟩,⟨Z948,Z1887,Z3424,Z948⟩⟩,⟨⟨Z176,(R (R Z1180 u95 95) u119 119),(R u34 Z2134 34),Z3787⟩,⟨(R u1 Z421 1),(R (R Z1390 u95 95) u123 123),(R u63 (R u15 Z2398 15) 63),(R (R Z4025 u48 48) u112 112)⟩,⟨(R Z665 u79 79),(R u98 Z1736 98),(R (R Z2935 u59 59) u61 61),(R Z665 u79 79)⟩,⟨(R u18 Z981 18),(R u34 Z1917 34),Z3521,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1232 u96 96) u120 120),(R Z2193 u59 59),Z3833⟩,⟨Z498,Z1423,(R (R Z2619 u55 55) u59 59),Z4114⟩,⟨(R u15 Z729 15),Z1781,(R (R Z3015 u114 114) u124 124),(R u15 Z729 15)⟩,⟨Z1037,(R Z1982 u55 55),Z3589,Z1037⟩⟩,⟨⟨(R u15 Z308 15),Z1273,(R Z2245 u48 48),Z3880⟩,⟨Z554,Z1481,(R (R (R Z2699 u114 114) u120 120) u124 124),Z554⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u98 Z1839 98),Z3317,(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨(R Z1072 u81 81),(R u56 Z2030 56),Z3639,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1135,Z2103,Z3739⟩,⟨Z395,(R u82 Z1332 82),Z2329,Z3928⟩,⟨(R u15 Z630 15),(R u126 Z1546 126),(R u126 Z2788 126),(R u15 Z630 15)⟩,⟨Z952,Z1894,Z3464,Z952⟩⟩,⟨⟨Z194,(R u56 Z1189 56),(R u98 Z2152 98),Z3803⟩,⟨(R u65 Z440 65),Z1394,Z2488,Z4039⟩,⟨(R Z670 u79 79),Z1751,Z2948,(R Z670 u79 79)⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),Z3539,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1236,Z2200,Z3845⟩,⟨(R u15 Z519 15),(R (R Z1445 u96 96) u124 124),(R (R Z2642 u119 119) u123 123),(R (R Z4135 u48 48) u112 112)⟩,⟨(R (R u15 Z749 15) u31 31),Z1792,(R (R u60 (R Z3093 u59 59) 60) u64 64),(R (R u15 Z749 15) u31 31)⟩,⟨(R Z1044 u17 17),Z1988,Z3602,(R Z1044 u17 17)⟩⟩,⟨⟨(R u15 Z318 15),(R Z1282 u81 81),(R (R Z2275 u112 112) u124 124),Z3884⟩,⟨(R Z564 u79 79),(R (R Z1496 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),(R Z564 u79 79)⟩,⟨(R u82 Z910 82),Z1854,Z3324,(R u82 Z910 82)⟩,⟨(R u18 Z1081 18),(R (R Z2058 u112 112) u120 120),Z3651,(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1107 82),Z2070,Z3686⟩,⟨Z332,(R u18 Z1297 18),(R Z2299 u61 61),Z3901⟩,⟨Z606,(R u32 Z1502 32),Z2736,Z606⟩,⟨Z926,Z1872,Z3333,Z926⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1155 u31 31) u55 55),(R Z2115 u97 97),Z3749⟩,⟨Z402,(R (R Z1364 u31 31) u59 59),Z2364,Z3944⟩,⟨Z650,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z650⟩,⟨Z963,(R Z1903 u97 97),Z3491,Z963⟩⟩,⟨⟨(R u1 Z212 1),(R u56 (R u32 Z1197 32) 56),(R u98 Z2163 98),Z3813⟩,⟨(R u65 Z449 65),(R u60 Z1404 60),Z2525,Z4055⟩,⟨Z719,Z1765,(R (R Z2964 u123 123) u125 125),Z719⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),Z3559,(R u82 Z1009 82)⟩⟩,⟨⟨Z287,(R Z1259 u17 17),(R (R Z2219 u111 111) u123 123),Z3860⟩,⟨(R u15 Z531 15),Z1455,(R u56 Z2653 56),(R u15 Z531 15)⟩,⟨(R u32 (R u15 Z780 15) 32),(R u34 Z1810 34),(R u128 (R u126 Z3215 126) 128),(R u32 (R u15 Z780 15) 32)⟩,⟨Z1057,(R (R Z2009 u111 111) u119 119),Z3618,Z1057⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1114 82),(R Z2088 u33 33),Z3716⟩,⟨Z345,(R u82 Z1316 82),Z2309,Z3908⟩,⟨Z615,(R Z1525 u62 62),(R (R Z2750 u119 119) u125 125),Z615⟩,⟨(R Z938 u17 17),Z1881,Z3341,(R Z938 u17 17)⟩⟩,⟨⟨Z139,(R (R Z1177 u95 95) u119 119),(R u34 Z2122 34),Z3773⟩,⟨Z406,Z1381,(R Z2377 u112 112),Z3955⟩,⟨Z654,(R u34 Z1719 34),Z2920,Z654⟩,⟨(R Z969 u81 81),(R u34 Z1911 34),Z3498,(R Z969 u81 81)⟩⟩,⟨⟨(R u65 Z226 65),Z1211,Z2174,Z3829⟩,⟨Z486,(R u60 (R u32 Z1412 32) 60),Z2594,Z4103⟩,⟨Z723,Z1778,(R (R Z2990 u50 50) u62 62),Z723⟩,⟨Z1021,Z1965,Z3577,Z1021⟩⟩,⟨⟨Z300,Z1265,(R u60 Z2226 60),Z3866⟩,⟨Z546,(R (R Z1471 u31 31) u61 61),Z2683,Z546⟩,⟨Z814,(R u98 Z1829 98),(R u128 (R u126 Z3219 126) 128),Z814⟩,⟨Z1065,(R u56 Z2017 56),Z3633,Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1126,Z2094,Z3732⟩,⟨Z353,(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3915⟩,⟨(R u15 Z621 15),(R u126 Z1535 126),(R u56 Z2757 56),(R u15 Z621 15)⟩,⟨Z949,Z1888,Z3460,Z949⟩⟩,⟨⟨Z184,(R (R Z1181 u95 95) u119 119),(R u98 Z2145 98),Z3789⟩,⟨(R u1 Z423 1),(R Z1391 u123 123),(R u63 Z2399 63),Z4028⟩,⟨(R Z666 u79 79),(R u98 Z1739 98),(R (R Z2938 u59 59) u61 61),(R Z666 u79 79)⟩,⟨(R u18 Z984 18),(R u34 Z1922 34),Z3524,(R u18 Z984 18)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1233 u96 96) u120 120),(R Z2195 u59 59),Z3835⟩,⟨(R Z510 u66 66),Z1428,(R (R Z2620 u55 55) u59 59),(R (R Z4115 u48 48) u112 112)⟩,⟨(R u15 Z735 15),Z1789,(R u60 Z3087 60),(R u15 Z735 15)⟩,⟨Z1038,(R Z1983 u55 55),Z3591,Z1038⟩⟩,⟨⟨(R u15 Z314 15),Z1274,Z2253,Z3881⟩,⟨Z558,Z1490,Z2700,Z558⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1841 98),Z3318,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1074 u81 81),(R Z2033 u48 48),Z3641,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1141,Z2106,Z3741⟩,⟨Z398,Z1341,(R (R Z2355 u48 48) u62 62),Z3929⟩,⟨(R u15 Z631 15),(R u32 Z1617 32),Z2789,(R u15 Z631 15)⟩,⟨Z953,Z1898,Z3465,Z953⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1190 32),(R u98 Z2154 98),Z3805⟩,⟨(R u65 Z441 65),(R u32 Z1395 32),Z2499,Z4040⟩,⟨Z671,Z1752,Z2958,Z671⟩,⟨(R u82 Z999 82),(R u98 Z1938 98),Z3540,(R u82 Z999 82)⟩⟩,⟨⟨Z244,Z1239,Z2205,Z3847⟩,⟨(R u15 Z524 15),(R (R Z1446 u96 96) u124 124),(R (R Z2645 u119 119) u123 123),(R (R Z4136 u48 48) u112 112)⟩,⟨(R (R u15 Z750 15) u31 31),(R Z1794 u97 97),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R (R u15 Z750 15) u31 31)⟩,⟨(R Z1046 u17 17),Z1997,Z3613,(R Z1046 u17 17)⟩⟩,⟨⟨(R u15 Z320 15),(R Z1285 u81 81),Z2276,Z3885⟩,⟨Z565,(R (R Z1497 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z565⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1860,Z3325,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1083 18),(R (R Z2063 u112 112) u120 120),Z3665,(R u18 Z1083 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1108 82),Z2076,Z3691⟩,⟨Z333,(R u18 Z1299 18),(R Z2300 u61 61),Z3902⟩,⟨Z607,(R u32 Z1503 32),Z2745,Z607⟩,⟨Z935,(R Z1874 u33 33),Z3335,Z935⟩⟩,⟨⟨(R u65 Z128 65),Z1158,(R Z2116 u97 97),Z3756⟩,⟨Z403,(R (R Z1366 u31 31) u59 59),(R u126 Z2365 126),Z3945⟩,⟨Z651,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z651⟩,⟨(R Z964 u81 81),(R Z1904 u97 97),Z3493,(R Z964 u81 81)⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1199 32),Z2166,Z3823⟩,⟨(R u65 Z450 65),(R u32 Z1406 32),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z4056 u48 48) u112 112)⟩,⟨Z720,(R Z1768 u33 33),Z2965,Z720⟩,⟨(R u82 Z1010 82),Z1955,Z3560,(R u82 Z1010 82)⟩⟩,⟨⟨Z288,(R Z1260 u17 17),(R (R Z2221 u111 111) u123 123),Z3861⟩,⟨Z536,Z1464,(R u60 Z2656 60),Z536⟩,⟨(R u15 Z782 15),(R u98 Z1826 98),(R u128 (R u126 Z3216 126) 128),(R u15 Z782 15)⟩,⟨Z1058,(R (R Z2010 u111 111) u119 119),Z3619,Z1058⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1115 82),(R Z2089 u33 33),Z3719⟩,⟨(R Z347 u79 79),(R u82 Z1319 82),Z2320,(R (R Z3909 u48 48) u112 112)⟩,⟨Z616,Z1532,(R (R Z2752 u119 119) u125 125),Z616⟩,⟨(R Z940 u17 17),Z1882,Z3385,(R Z940 u17 17)⟩⟩,⟨⟨Z172,(R Z1178 u119 119),(R u34 Z2128 34),Z3774⟩,⟨(R u1 Z417 1),(R Z1388 u95 95),(R u63 Z2394 63),Z3956⟩,⟨Z663,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2933 u59 59) u61 61),Z663⟩,⟨(R u18 Z971 18),(R u34 Z1912 34),Z3500,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1214,Z2185,Z3830⟩,⟨Z489,(R u60 (R u32 Z1413 32) 60),(R (R Z2615 u55 55) u59 59),(R (R Z4105 u48 48) u112 112)⟩,⟨(R u15 Z725 15),Z1779,(R u126 Z2997 126),(R u15 Z725 15)⟩,⟨Z1023,Z1971,Z3578,Z1023⟩⟩,⟨⟨(R u15 Z302 15),Z1267,(R u60 Z2231 60),Z3868⟩,⟨Z547,(R (R Z1473 u31 31) u61 61),(R (R (R Z2694 u114 114) u120 120) u124 124),Z547⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u98 Z1836 98),(R u126 (R Z3228 u125 125) 126),(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨Z1069,(R u56 Z2021 56),Z3635,Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1129,Z2096,Z3735⟩,⟨Z379,(R u82 Z1328 82),(R (R Z2326 u111 111) u125 125),Z3918⟩,⟨(R u15 Z622 15),(R u126 Z1536 126),(R (R Z2778 u50 50) u62 62),(R u15 Z622 15)⟩,⟨Z950,Z1892,Z3462,Z950⟩⟩,⟨⟨Z185,Z1182,(R u98 Z2148 98),Z3792⟩,⟨(R u65 Z434 65),(R (R Z1392 u95 95) u123 123),(R u63 (R u15 Z2401 15) 63),Z4034⟩,⟨(R Z667 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2946,(R Z667 u79 79)⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),Z3536,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1234 u96 96) u120 120),(R Z2196 u59 59),Z3837⟩,⟨Z512,(R (R Z1442 u96 96) u124 124),Z2636,(R (R Z4124 u48 48) u112 112)⟩,⟨(R (R u15 Z747 15) u31 31),Z1790,(R u60 Z3091 60),(R (R u15 Z747 15) u31 31)⟩,⟨Z1039,(R Z1984 u55 55),Z3594,Z1039⟩⟩,⟨⟨(R u15 Z315 15),Z1277,Z2258,Z3882⟩,⟨(R Z559 u79 79),(R Z1494 u95 95),Z2706,(R Z559 u79 79)⟩,⟨(R u82 Z906 82),Z1850,Z3319,(R u82 Z906 82)⟩,⟨Z1076,Z2041,Z3642,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1151 u31 31) u55 55),Z2109,Z3742⟩,⟨Z399,Z1344,(R u126 Z2361 126),Z3930⟩,⟨(R u15 Z632 15),(R u32 Z1618 32),(R (R Z2802 u114 114) u120 120),(R u15 Z632 15)⟩,⟨Z960,(R Z1899 u97 97),Z3467,Z960⟩⟩,⟨⟨(R u1 Z206 1),(R u56 (R u32 Z1191 32) 56),(R u98 Z2157 98),Z3806⟩,⟨(R u65 Z443 65),(R u32 Z1399 32),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4041 u48 48) u112 112)⟩,⟨Z701,Z1754,(R (R Z2959 u123 123) u125 125),Z701⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),Z3542,(R u82 Z1000 82)⟩⟩,⟨⟨Z275,Z1247,Z2211,Z3849⟩,⟨(R u15 Z525 15),Z1447,(R (R Z2646 u119 119) u123 123),(R (R Z4138 u48 48) u112 112)⟩,⟨Z777,(R Z1795 u97 97),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z777⟩,⟨(R Z1048 u17 17),(R (R Z2005 u111 111) u119 119),Z3614,(R Z1048 u17 17)⟩⟩,⟨⟨Z323,(R Z1286 u81 81),Z2281,Z3886⟩,⟨Z593,(R (R Z1499 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z593⟩,⟨Z917,Z1866,Z3327,Z917⟩,⟨(R u18 Z1089 18),Z2064,Z3670,(R u18 Z1089 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1109 82),Z2077,Z3704⟩,⟨Z336,(R u18 Z1303 18),(R Z2302 u61 61),Z3906⟩,⟨Z612,(R u32 Z1512 32),(R (R Z2747 u119 119) u125 125),Z612⟩,⟨Z936,(R Z1875 u33 33),Z3337,Z936⟩⟩,⟨⟨(R u65 Z129 65),Z1167,Z2117,Z3763⟩,⟨Z404,(R (R Z1367 u31 31) u59 59),(R u126 Z2374 126),Z3951⟩,⟨Z652,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z652⟩,⟨(R Z966 u81 81),(R u34 Z1906 34),Z3495,(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z221 65),(R u56 (R u32 Z1200 32) 56),Z2170,Z3826⟩,⟨(R u65 Z452 65),(R u60 (R u32 Z1407 32) 60),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4059⟩,⟨Z721,(R Z1769 u33 33),(R u60 Z2968 60),Z721⟩,⟨(R u82 Z1011 82),Z1958,Z3572,(R u82 Z1011 82)⟩⟩,⟨⟨Z289,Z1262,(R (R Z2222 u111 111) u123 123),Z3862⟩,⟨Z541,(R Z1468 u31 31),(R u60 (R u56 Z2664 56) 60),Z541⟩,⟨(R u32 (R u15 Z783 15) 32),(R u98 Z1827 98),(R u128 (R u126 Z3217 126) 128),(R u32 (R u15 Z783 15) 32)⟩,⟨Z1063,Z2011,Z3620,Z1063⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1119 82),Z2091,Z3722⟩,⟨(R Z348 u79 79),(R u82 Z1322 82),(R (R Z2323 u111 111) u125 125),Z3912⟩,⟨Z617,(R u126 Z1533 126),Z2753,Z617⟩,⟨(R Z941 u17 17),Z1886,Z3397,(R Z941 u17 17)⟩⟩,⟨⟨Z175,(R (R Z1179 u95 95) u119 119),(R u34 Z2131 34),Z3784⟩,⟨(R u1 Z420 1),(R (R Z1389 u95 95) u123 123),(R u63 Z2396 63),Z4017⟩,⟨Z664,(R u98 Z1735 98),(R (R Z2934 u59 59) u61 61),Z664⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),Z3505,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1230 u96 96) u120 120),(R Z2191 u59 59),Z3832⟩,⟨Z497,(R u60 Z1414 60),(R (R Z2616 u55 55) u59 59),Z4108⟩,⟨(R u15 Z726 15),Z1780,(R u126 Z2998 126),(R u15 Z726 15)⟩,⟨Z1027,(R Z1979 u55 55),Z3579,Z1027⟩⟩,⟨⟨(R u15 Z305 15),Z1268,(R u60 Z2233 60),Z3875⟩,⟨Z548,Z1478,(R (R (R Z2695 u114 114) u120 120) u124 124),Z548⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u98 Z1837 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R Z1070 u81 81),(R u56 Z2027 56),Z3637,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1132,Z2102,Z3737⟩,⟨Z389,(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3923⟩,⟨Z628,(R u126 Z1545 126),(R u126 Z2787 126),Z628⟩,⟨Z951,Z1893,Z3463,Z951⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1187 32),(R u98 Z2151 98),Z3801⟩,⟨(R u65 Z437 65),(R (R Z1393 u95 95) u123 123),(R u63 (R u15 Z2402 15) 63),Z4038⟩,⟨(R Z668 u79 79),Z1746,Z2947,(R Z668 u79 79)⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),Z3538,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1235,Z2198,Z3841⟩,⟨(R u15 Z518 15),(R (R Z1443 u96 96) u124 124),(R (R Z2641 u119 119) u123 123),Z4128⟩,⟨(R (R u15 Z748 15) u31 31),Z1791,(R (R u60 (R Z3092 u59 59) 60) u64 64),(R (R u15 Z748 15) u31 31)⟩,⟨Z1043,Z1985,Z3596,Z1043⟩⟩,⟨⟨(R u15 Z317 15),Z1280,(R (R Z2270 u112 112) u124 124),Z3883⟩,⟨(R Z560 u79 79),(R (R Z1495 u95 95) u125 125),Z2719,(R Z560 u79 79)⟩,⟨(R u82 Z907 82),Z1852,Z3321,(R u82 Z907 82)⟩,⟨(R u18 Z1077 18),Z2044,Z3644,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1153 u31 31) u55 55),(R Z2112 u97 97),Z3745⟩,⟨Z400,Z1355,Z2362,(R (R Z3931 u48 48) u112 112)⟩,⟨(R u15 Z633 15),(R u32 Z1620 32),(R u56 Z2871 56),(R u15 Z633 15)⟩,⟨Z961,(R Z1900 u97 97),Z3488,Z961⟩⟩,⟨⟨(R u1 Z207 1),(R u56 Z1192 56),(R u98 Z2158 98),Z3809⟩,⟨(R u65 Z446 65),(R u60 (R u32 Z1401 32) 60),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4044⟩,⟨Z706,Z1763,(R (R Z2960 u123 123) u125 125),Z706⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),Z3543,(R u82 Z1007 82)⟩⟩,⟨⟨Z277,Z1248,(R (R Z2217 u111 111) u123 123),Z3854⟩,⟨(R u15 Z529 15),Z1452,Z2647,Z4153⟩,⟨(R u15 Z778 15),(R Z1796 u97 97),(R (R u60 Z3097 60) u64 64),(R u15 Z778 15)⟩,⟨Z1051,(R Z2006 u111 111),Z3616,Z1051⟩⟩,⟨⟨Z329,(R u18 Z1290 18),Z2294,Z3895⟩,⟨Z595,Z1500,(R (R Z2726 u55 55) u61 61),Z595⟩,⟨Z922,Z1867,Z3328,Z922⟩,⟨(R u18 Z1094 18),Z2065,Z3682,(R u18 Z1094 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
