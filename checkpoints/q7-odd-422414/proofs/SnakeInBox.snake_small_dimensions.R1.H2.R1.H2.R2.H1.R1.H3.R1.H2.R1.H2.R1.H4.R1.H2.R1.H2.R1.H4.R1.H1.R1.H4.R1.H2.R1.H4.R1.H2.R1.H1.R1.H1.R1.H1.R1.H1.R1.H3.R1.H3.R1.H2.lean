import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2538589 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1035941177416278150) (lf 778303) (lf 141838208024582)) (node (lf 120409073868947) (lf 133605092925651) (lf 3539287) (lf 120409073868947)) (node (lf 11745452175) (lf 139103053766861) (lf 1982578) (lf 11745452175)) (node (lf 136901614297269) (lf 1974385) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 13356032135) (lf 1663051) (lf 3482023) (lf 13356032135)) (node (lf 127005875314855) (lf 14832836821) (lf 3342697) (lf 127005875314855)) (node (lf 63225610018867) (lf 1892455) (lf 126456051843126) (lf 63225610018867)) (node (lf 103366643826842) (lf 134156727894226) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 1171471) (lf 15906513101) (lf 3162419) (lf 1171471)) (node (lf 8560118009301034123400) (lf 1777753) (lf 3391859) (lf 8560118009301034123400)) (node (lf 1089973376486105234) (lf 136905372803303) (lf 138552290541646) (lf 1089973376486105234)) (node (lf 103916332548268) (lf 139104933028021) (lf 103916332548268) (lf 103916332548268))) (node (node (lf 1237015) (lf 5436465229) (lf 3547567) (lf 1237015)) (node (lf 12684992683) (lf 121510733373595) (lf 3539325) (lf 12684992683)) (node (lf 101717107957911) (lf 7584194605) (lf 138554572243056) (lf 101717107957911)) (node (lf 1745097) (lf 136904768684216) (lf 1745097) (lf 1745097)))) (node (node (node (lf 9799024774) (lf 5436416071) (lf 1056893) (lf 9799024774)) (node (lf 1269903) (lf 133605092909203) (lf 3473755) (lf 1269903)) (node (lf 3288719405) (lf 6376087639) (lf 102266258800686) (lf 3288719405)) (node (lf 136351858475176) (lf 13577380161131920359472) (lf 136351858475176) (lf 136351858475176))) (node (node (lf 13423149193) (lf 120410416455883) (lf 3178789) (lf 13423149193)) (node (lf 1035923583082487942) (lf 12617996333166656897094) (lf 3178861) (lf 1035923583082487942)) (node (lf 63225610002451) (lf 128108608643271) (lf 113262180548666) (lf 63225610002451)) (node (lf 1548349) (lf 2007157) (lf 1548349) (lf 1548349))) (node (node (lf 11745222791) (lf 52232104534087) (lf 3424567) (lf 11745222791)) (node (lf 3154468875) (lf 16711885015) (lf 3539315) (lf 3154468875)) (node (lf 12416622771) (lf 136905372803241) (lf 138552827412566) (lf 12416622771)) (node (lf 516155) (lf 1135043461982617780) (lf 516155) (lf 516155))) (node (node (lf 12282159239) (lf 14027448525) (lf 3342661) (lf 12282159239)) (node (lf 15906349229) (lf 120960977617050) (lf 3441023) (lf 15906349229)) (node (lf 101167352135846) (lf 139104396091565) (lf 101167352135846) (lf 101167352135846)) (node (lf 56630151028807) (lf 14020102025498824900668) (lf 56630151028807) (lf 56630151028807)))) (node (node (node (lf 4764917767) (lf 14564270279) (lf 3162371) (lf 4764917767)) (node (lf 1417385) (lf 1089990970819895442) (lf 3514795) (lf 1417385)) (node (lf 7583703087) (lf 1810641) (lf 126455514972206) (lf 7583703087)) (node (lf 11584834534455804051482) (lf 1085497268139327664) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 10403029131) (lf 119860459298954) (lf 3326245) (lf 10403029131)) (node (lf 7046897705) (lf 119311441748167) (lf 3375473) (lf 7046897705)) (node (lf 102816619602099) (lf 1044962122311188646) (lf 133053390143546) (lf 102816619602099)) (node (lf 8389107771) (lf 68727597867061) (lf 8389107771) (lf 8389107771))) (node (node (lf 3422740499) (lf 12322848423038629232654) (lf 3391803) (lf 3422740499)) (node (lf 95669055742090) (lf 1117012018962530504) (lf 3375481) (lf 95669055742090)) (node (lf 16443187381) (lf 1117020816129196200) (lf 136354072559706) (lf 16443187381)) (node (lf 4228309039) (lf 13872528070709319761976) (lf 4228309039) (lf 4228309039))) (node (node (lf 963870385950048390) (lf 16174948553) (lf 3457359) (lf 963870385950048390)) (node (lf 11142112670088899674150) (lf 68725718605909) (lf 1425454) (lf 11142112670088899674150)) (node (lf 1515577) (lf 138554371571884) (lf 1515577) (lf 1515577)) (node (lf 113812943986823) (lf 139104664395965) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 11208351879) (lf 14027399305) (lf 3293443) (lf 11208351879)) (node (lf 1368103) (lf 7852433491) (lf 3457383) (lf 1368103)) (node (lf 97318457409704) (lf 7718363235) (lf 138550143057966) (lf 97318457409704)) (node (lf 103916399648923) (lf 1666395641519685682) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 13624369291) (lf 7315529805) (lf 3440943) (lf 13624369291)) (node (lf 12416589993) (lf 118761685926086) (lf 3482023) (lf 12416589993)) (node (lf 133602945163411) (lf 66527500754985) (lf 119860592590926) (lf 133602945163411)) (node (lf 8389107757) (lf 136905641320629) (lf 8389107757) (lf 8389107757))) (node (node (lf 14161207443) (lf 113813078204559) (lf 3408193) (lf 14161207443)) (node (lf 7315234859) (lf 12765570287955624935450) (lf 3219847) (lf 7315234859)) (node (lf 11437260579666835947558) (lf 199018852991018) (lf 136354877866086) (lf 11437260579666835947558)) (node (lf 1441222253663944752) (lf 136904835801273) (lf 1441222253663944752) (lf 1441222253663944752))) (node (node (lf 14698111123) (lf 63227623530515) (lf 3408215) (lf 14698111123)) (node (lf 11879702695) (lf 14832853205) (lf 1753174) (lf 11879702695)) (node (lf 8120639543) (lf 1892559) (lf 8120639543) (lf 8120639543)) (node (lf 127008023109831) (lf 139104060407996) (lf 127008023109831) (lf 127008023109831))))) (node (node (node (node (lf 1138823) (lf 1035945575462789254) (lf 210015311609918) (lf 1138823)) (node (lf 120409073868939) (lf 120410819158163) (lf 3359067) (lf 120409073868939)) (node (lf 11745419407) (lf 16980353237) (lf 2031736) (lf 11745419407)) (node (lf 136901614297257) (lf 62129722695729) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 7305658333200028598407) (lf 50033081294923) (lf 3514795) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 16443449557) (lf 3359083) (lf 100617059360903)) (node (lf 63225878454323) (lf 1612345848116297798) (lf 131953610063926) (lf 63225878454323)) (node (lf 103366643761306) (lf 134156727894194) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 5301985295) (lf 15906611405) (lf 3277107) (lf 5301985295)) (node (lf 1400875) (lf 14564384981) (lf 3424627) (lf 1400875)) (node (lf 3825639475) (lf 136904835915977) (lf 119861129461846) (lf 3825639475)) (node (lf 138551150198964) (lf 1135043461982863540) (lf 138551150198964) (lf 138551150198964))) (node (node (lf 12282159251) (lf 62127843434569) (lf 3178821) (lf 12282159251)) (node (lf 15906218155) (lf 120410684874907) (lf 3359103) (lf 15906218155)) (node (lf 101717107859607) (lf 8389500973) (lf 136355683172466) (lf 101717107859607)) (node (lf 1745101) (lf 2072701) (lf 1745101) (lf 1745101)))) (node (node (node (lf 1105927) (lf 7047028807) (lf 8658034801) (lf 1105927)) (node (lf 1237135) (lf 133605361344659) (lf 3490139) (lf 1237135)) (node (lf 3288719401) (lf 6376087631) (lf 113261375242286) (lf 3288719401)) (node (lf 136351858458792) (lf 16175177937) (lf 136351858458792) (lf 136351858458792))) (node (node (lf 2885804043) (lf 120410282221707) (lf 3195173) (lf 2885804043)) (node (lf 3825541159) (lf 12617996333166656897046) (lf 3244397) (lf 3825541159)) (node (lf 11289668611578937106450) (lf 15638257863) (lf 119859250413626) (lf 11289668611578937106450)) (node (lf 499771) (lf 68727597867123) (lf 499771) (lf 499771))) (node (node (lf 13892706439) (lf 12322848423588720623686) (lf 3473719) (lf 13892706439)) (node (lf 102816082665643) (lf 136903762043081) (lf 3277173) (lf 102816082665643)) (node (lf 12685058227) (lf 136904835670185) (lf 126458467762266) (lf 12685058227)) (node (lf 516151) (lf 2039929) (lf 516151) (lf 516151))) (node (node (lf 14429642887) (lf 14027448521) (lf 3359055) (lf 14429642887)) (node (lf 8707709976289488486540) (lf 120960977551514) (lf 3473791) (lf 8707709976289488486540)) (node (lf 101167352135830) (lf 139104127393965) (lf 101167352135830) (lf 101167352135830)) (node (lf 56630687948871) (lf 14020102025498824769596) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 9597689991) (lf 15638012103) (lf 3187075) (lf 9597689991)) (node (lf 1482921) (lf 1089990970954113170) (lf 3342691) (lf 1482921)) (node (lf 7583703087) (lf 1777873) (lf 131953073193006) (lf 7583703087)) (node (lf 11584834534455803985946) (lf 1990771) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 11476787339) (lf 1679437) (lf 3391789) (lf 11476787339)) (node (lf 11879653543) (lf 119311441748119) (lf 3408241) (lf 11879653543)) (node (lf 133603213615283) (lf 1908841) (lf 136351925076026) (lf 133603213615283)) (node (lf 499765) (lf 13724936103172250435636) (lf 499765) (lf 499765))) (node (node (lf 3422773267) (lf 114912858300615) (lf 3506491) (lf 3422773267)) (node (lf 102266259726474) (lf 1794139) (lf 3424633) (lf 102266259726474)) (node (lf 16443220149) (lf 1117024664621220008) (lf 138553095848026) (lf 16443220149)) (node (lf 1441185969646010416) (lf 136905641238745) (lf 1441185969646010416) (lf 1441185969646010416))) (node (node (lf 1269787) (lf 1080978823360118984) (lf 3490127) (lf 1269787)) (node (lf 11142112670088899674126) (lf 6241869909) (lf 1490998) (lf 11142112670088899674126)) (node (lf 3825655861) (lf 1974503) (lf 3825655861) (lf 3825655861)) (node (lf 127008023060679) (lf 139104597410012) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 13355835527) (lf 15638143177) (lf 3350935) (lf 13355835527)) (node (lf 56628540203047) (lf 14564368595) (lf 3506535) (lf 56628540203047)) (node (lf 131953275027628) (lf 194621209362531) (lf 102266795671606) (lf 131953275027628)) (node (lf 102816351084699) (lf 1666395090623021106) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 13624500363) (lf 14027432139) (lf 3457327) (lf 13624500363)) (node (lf 15637815465) (lf 118761685926038) (lf 3506545) (lf 15637815465)) (node (lf 133603213598867) (lf 66528037642313) (lf 126457662455886) (lf 133603213598867)) (node (lf 1024061) (lf 139104664576213) (lf 1024061) (lf 1024061))) (node (node (lf 12013756563) (lf 13893165199) (lf 3440961) (lf 12013756563)) (node (lf 7315267629) (lf 12765570287405265141786) (lf 3375485) (lf 7315267629)) (node (lf 11437260579666835947542) (lf 199018181902378) (lf 138553901154406) (lf 11437260579666835947542)) (node (lf 1441222253529727024) (lf 136905574121688) (lf 1441222253529727024) (lf 1441222253529727024))) (node (node (lf 12550627467) (lf 63228026216531) (lf 3424599) (lf 12550627467)) (node (lf 11879702671) (lf 14832853197) (lf 1785946) (lf 11879702671)) (node (lf 66524279136297) (lf 1892527) (lf 66524279136297) (lf 66524279136297)) (node (lf 118211393151111) (lf 1139544861982818492) (lf 118211393151111) (lf 118211393151111))))) (node (node (node (node (lf 1204359) (lf 1035945575865442438) (lf 8658067577) (lf 1204359)) (node (lf 981886983751221386) (lf 133605361377491) (lf 3391835) (lf 981886983751221386)) (node (lf 792729753094504590) (lf 16980353229) (lf 2064508) (lf 792729753094504590)) (node (lf 101717040857256) (lf 13577380161132188991536) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 11275411590) (lf 6107553867) (lf 3547567) (lf 11275411590)) (node (lf 127005875364007) (lf 16443482325) (lf 3391851) (lf 127005875364007)) (node (lf 63225475784723) (lf 1612345848116297766) (lf 136351656640566) (lf 63225475784723)) (node (lf 846779546229620890) (lf 134156727763122) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 11745222795) (lf 8707854109071898132620) (lf 3359031) (lf 11745222795)) (node (lf 3154485291) (lf 136903762043093) (lf 3473779) (lf 3154485291)) (node (lf 7852171315) (lf 136904835915945) (lf 126458199326806) (lf 7852171315)) (node (lf 138551150198956) (lf 1117027414004367540) (lf 138551150198956) (lf 138551150198956))) (node (node (lf 14429642899) (lf 5436465225) (lf 3227973) (lf 14429642899)) (node (lf 12685025453) (lf 120960977617098) (lf 3383707) (lf 12685025453)) (node (lf 100617327796375) (lf 13429788193594314162220) (lf 138554706460786) (lf 100617327796375)) (node (lf 14228750536) (lf 68727329366077) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 2617368583) (lf 7047094345) (lf 1056889) (lf 2617368583)) (node (lf 10335993998) (lf 981902380739747986) (lf 3539291) (lf 10335993998)) (node (lf 62125695688745) (lf 6376054863) (lf 117659421818926) (lf 62125695688745)) (node (lf 1531963) (lf 16175145169) (lf 1531963) (lf 1531963))) (node (node (lf 5033287691) (lf 120410416439435) (lf 3260709) (lf 5033287691)) (node (lf 7046766631) (lf 12617996333166656798742) (lf 3342701) (lf 7046766631)) (node (lf 11289920813158069854226) (lf 15504007367) (lf 126456320278586) (lf 11289920813158069854226)) (node (lf 8389107771) (lf 66528306159701) (lf 8389107771) (lf 8389107771))) (node (node (lf 13892968591) (lf 12322848423588720623630) (lf 3522871) (lf 13892968591)) (node (lf 102815948431499) (lf 16711885013) (lf 3309941) (lf 102815948431499)) (node (lf 16443154611) (lf 1117024664621465800) (lf 131956025983066) (lf 16443154611)) (node (lf 516143) (lf 13872528070710125199448) (lf 516143) (lf 516143))) (node (node (lf 14429905047) (lf 16174948559) (lf 3408207) (lf 14429905047)) (node (lf 1433647) (lf 120410617757850) (lf 3506559) (lf 1433647)) (node (lf 101167352037526) (lf 138554573168844) (lf 101167352037526) (lf 101167352037526)) (node (lf 56630151012359) (lf 14020102025498287898684) (lf 56630151012359) (lf 56630151012359)))) (node (node (node (lf 11208302727) (lf 14564335817) (lf 3260675) (lf 11208302727)) (node (lf 1482925) (lf 1744981) (lf 3359079) (lf 1482925)) (node (lf 401449) (lf 14765719760) (lf 133052584837166) (lf 401449)) (node (lf 11584834533905444192282) (lf 1666395641519816786) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 13624270987) (lf 5436448843) (lf 3359023) (lf 13624270987)) (node (lf 12416524455) (lf 119311441649815) (lf 3441009) (lf 12416524455)) (node (lf 102816619585683) (lf 66528037642343) (lf 138550948364346) (lf 102816619585683)) (node (lf 8389107765) (lf 139104933028083) (lf 8389107765) (lf 8389107765))) (node (node (lf 10403111059) (lf 14027448523) (lf 3522875) (lf 10403111059)) (node (lf 1417261) (lf 12765570287955625001034) (lf 3449251) (lf 1417261)) (node (lf 1499191) (lf 199018853187658) (lf 131956831289446) (lf 1499191)) (node (lf 1441222253663977528) (lf 136905641238713) (lf 1441222253663977528) (lf 1441222253663977528))) (node (node (lf 6107389979) (lf 1728595) (lf 3539279) (lf 6107389979)) (node (lf 11142112670088899641358) (lf 6241869901) (lf 1523770) (lf 11142112670088899641358)) (node (lf 66524279136309) (lf 1974479) (lf 66524279136309) (lf 66524279136309)) (node (lf 118210990497927) (lf 139104597409980) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 11208417415) (lf 14564270217) (lf 3416479) (lf 11208417415)) (node (lf 100617059377319) (lf 14832804051) (lf 3211625) (lf 100617059377319)) (node (lf 131953275027624) (lf 1884387) (lf 113261912113206) (lf 131953275027624)) (node (lf 846779546229620890) (lf 134706483585203) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 368653) (lf 14832738507) (lf 3506479) (lf 368653)) (node (lf 12416524425) (lf 118761685827734) (lf 3539313) (lf 12416524425)) (node (lf 837769598330101906) (lf 66528037642281) (lf 133054732320846) (lf 837769598330101906)) (node (lf 139100906021045) (lf 139104664576181) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 14161240211) (lf 936862535504150670) (lf 3473729) (lf 14161240211)) (node (lf 90673421238059478307651596) (lf 121510733439179) (lf 3391869) (lf 90673421238059478307651596)) (node (lf 11437260579666835849238) (lf 1941613) (lf 133057014022256) (lf 11437260579666835849238)) (node (lf 178126521466952) (lf 136905574121656) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 14698111115) (lf 63228026183699) (lf 3473751) (lf 14698111115)) (node (lf 96218744414351) (lf 16980353243) (lf 1884262) (lf 96218744414351)) (node (lf 8120639541) (lf 1695919) (lf 8120639541) (lf 8120639541)) (node (lf 127008023044231) (lf 1056863) (lf 127008023044231) (lf 127008023044231))))) (node (node (node (node (lf 1204363) (lf 1646665) (lf 8658067569) (lf 1204363)) (node (lf 1269911) (lf 120410953375891) (lf 3440987) (lf 1269911)) (node (lf 1450033) (lf 1135028616763703500) (lf 100067235512366) (lf 1450033)) (node (lf 136351858475188) (lf 13577380161132188794928) (lf 136351858475188) (lf 136351858475188))) (node (node (lf 13422895238) (lf 50033081278475) (lf 3383707) (lf 13422895238)) (node (lf 127005875298439) (lf 52232775720983) (lf 3457387) (lf 127005875298439)) (node (lf 63225878470707) (lf 1612345298024710182) (lf 138550679928886) (lf 63225878470707)) (node (lf 102816283967642) (lf 133605831098546) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 13892706443) (lf 1695823) (lf 3408183) (lf 13892706443)) (node (lf 3959808043) (lf 14564384969) (lf 3506547) (lf 3959808043)) (node (lf 7852204085) (lf 136905372803273) (lf 131955757547606) (lf 7852204085)) (node (lf 138551150149804) (lf 1135041812513849524) (lf 138551150149804) (lf 138551150149804))) (node (node (lf 118209782145171) (lf 7583965263) (lf 3293509) (lf 118209782145171)) (node (lf 15906250925) (lf 990912328639266970) (lf 3408255) (lf 15906250925)) (node (lf 828762948696850582) (lf 139104396091597) (lf 138555109113976) (lf 828762948696850582)) (node (lf 1630279) (lf 14020102025498824900700) (lf 1630279) (lf 1630279)))) (node (node (node (lf 4764852231) (lf 14027399367) (lf 1056881) (lf 4764852231)) (node (lf 160532187676712) (lf 1089988771796639890) (lf 3318163) (lf 160532187676712)) (node (lf 401455) (lf 1810649) (lf 119858445107246) (lf 401455)) (node (lf 11584834534455804051498) (lf 132507057856721) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 2885902347) (lf 113263389532298) (lf 3309861) (lf 2885902347)) (node (lf 7046832169) (lf 12617996332616565440534) (lf 3285391) (lf 7046832169)) (node (lf 11289920815357093109778) (lf 15504007335) (lf 131953878499386) (lf 11289920815357093109778)) (node (lf 68723570860077) (lf 66528306159669) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 927837190347636870) (lf 12322848423588720590862) (lf 3359035) (lf 927837190347636870)) (node (lf 102816082649227) (lf 16711885001) (lf 3252619) (lf 102816082649227)) (node (lf 12685090997) (lf 1080992019110232232) (lf 133055537627226) (lf 12685090997)) (node (lf 4228341807) (lf 13872528070710125068344) (lf 4228341807) (lf 4228341807))) (node (node (lf 118209782145159) (lf 16174948557) (lf 3440975) (lf 118209782145159)) (node (lf 26941189349391) (lf 1810525) (lf 3539327) (lf 26941189349391)) (node (lf 100617260679318) (lf 131957301805228) (lf 100617260679318) (lf 100617260679318)) (node (lf 118211393167559) (lf 139104664527069) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 10134610055) (lf 15638077641) (lf 3285391) (lf 10134610055)) (node (lf 12081004712) (lf 6241820755) (lf 3424615) (lf 12081004712)) (node (lf 925745) (lf 1859683) (lf 136351119769646) (lf 925745)) (node (lf 103916399648939) (lf 1666395641519816754) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 11476885643) (lf 7315497035) (lf 3408175) (lf 11476885643)) (node (lf 15637749927) (lf 118211661586583) (lf 3457393) (lf 15637749927)) (node (lf 133603213631667) (lf 66527500755017) (lf 117661569302606) (lf 133603213631667)) (node (lf 499757) (lf 136905641320661) (lf 499757) (lf 499757))) (node (node (lf 12013723795) (lf 14027448519) (lf 3375425) (lf 12013723795)) (node (lf 4094009387) (lf 12765570287955625000986) (lf 3187075) (lf 4094009387)) (node (lf 31339772796967) (lf 199018853187626) (lf 133056342933606) (lf 31339772796967)) (node (lf 1441222253663977520) (lf 136905641107641) (lf 1441222253663977520) (lf 1441222253663977520))) (node (node (lf 12550627475) (lf 63228026200147) (lf 3359063) (lf 12550627475)) (node (lf 11142112669538808283150) (lf 8389369947) (lf 1687630) (lf 11142112669538808283150)) (node (lf 3825655849) (lf 1974447) (lf 3825655849) (lf 3825655849)) (node (lf 127007083520135) (lf 139104597278908) (lf 127007083520135) (lf 127007083520135)))) (node (node (node (lf 13355901063) (lf 8560262142083443769480) (lf 3449251) (lf 13355901063)) (node (lf 100616656707719) (lf 16443416787) (lf 3309929) (lf 100616656707719)) (node (lf 1466419) (lf 1982691) (lf 119858981978166) (lf 1466419)) (node (lf 103366643826858) (lf 133605898215603) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 13691363466) (lf 15906480331) (lf 3522863) (lf 13691363466)) (node (lf 15637881001) (lf 118211594469526) (lf 3359091) (lf 15637881001)) (node (lf 1089971177462849682) (lf 13282196226605859799080) (lf 136353267253326) (lf 1089971177462849682)) (node (lf 139100906021037) (lf 139104933028053) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 14161436819) (lf 1712209) (lf 3522881) (lf 14161436819)) (node (lf 11879686315) (lf 121510733439131) (lf 3416479) (lf 11879686315)) (node (lf 101717107957927) (lf 8389533805) (lf 136355548954736) (lf 101717107957927)) (node (lf 1679561) (lf 136905573990584) (lf 1679561) (lf 1679561))) (node (node (lf 14698373275) (lf 120410953392339) (lf 3490135) (lf 14698373275)) (node (lf 11745452199) (lf 139103053766869) (lf 1966192) (lf 11745452199)) (node (lf 8120639529) (lf 131956832059566) (lf 8120639529) (lf 8120639529)) (node (lf 963883583378350214) (lf 1056831) (lf 963883583378350214) (lf 963883583378350214))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e22b4c4e50929 0x139422b456b89aa 0x117e212845e8adb 0x116c2b7c4d509a5) (w 0x134c26a84b48ae3 0x134e08b81d8896b 0x141a2b9c4e50869 0xf322bac1cd0396)) (q (w 0x138c2014577866a 0x13942714579884e 0x113e272844e8af7 0xc9c24cc4210931) (w 0x15ee2bd84d08afb 0x10d22bfc5770806 0xd400444358ada 0x160e27284b08b03))) (q (q (w 0x15cc258458589c6 0x162608881d88b0f 0x3ca276c4ed0805 0x724284458b818e) (w 0x4ec004458d839a 0x10a426b84408b1f 0x232096c08f025a 0x5e40ac444180da)) (q (w 0x164e0a883c88b23 0x436086833d0709 0x165610782150579 0xe1224ac5830929) (w 0xd7c19a83d1096a 0x38c1fa4597880a 0x113c22b459981c2 0x105c216808e8b37)))) (q (q (q (w 0x167e06780088b3b 0x16860d081a3026a 0x75a2d1c42709b5 0x12e423845a58392) (w 0x11ce248847288e3 0x107c224443d887a 0x137426f84588b4f 0x120a2d5c1d70b53)) (q (w 0x108c22945ad89ca 0x114e26f84508847 0x136a211c4230915 0x106c23445af8b5a) (w 0x100a2d8c43103ba 0xc0c0f244e989d2 0xa1415c45b3860a 0xc2c18685428b6b))) (q (q (w 0x16e6210843a8b6f 0x222ddc45d01ea 0x9a40f245bd808e 0x1e403e80088b7f) (w 0x111627284448b83 0x115a2e1c571079d 0x6422e2c15d088a 0x135423d45c7823e)) (q (w 0x11de272847688f7 0x100c21d84b909d5 0x10fa2e4c0f50877 0x11ec237443f884a) (w 0x172e18081e488df 0x110a2e6c4df09b9 0x4be216812f082e 0x105e047841b0861))))) (q (q (q (q (w 0xf7a20dc22d05d5 0x10ac047442d876a 0x10c601981a68857 0x222e7c07f0119) (w 0x174e03d85d180ee 0x175603d80450119 0x14022ebc04d0119 0x8b400445d9826e)) (q (w 0x177618c84fc8bb7 0x222efc3b50745 0x4d400445e1806e 0x1796272846a8bc7) (w 0xc52242c4df0909 0xd1c2d981e504de 0xf7c1f085e7877e 0x17ae1da83da8bd3))) (q (q (w 0x11222f6c49908f9 0x8b417244498ad6 0x155c13d854a8ad7 0x75c2b684e28bdf) (w 0x15b60dd84e38806 0x14622f8c1ab0a59 0x108425b45f38376 0x128e27284a28beb)) (q (w 0x17de0d880c70325 0x61e0c48093030d 0x7620c4c10f03b1 0x10041fe810f0b76) (w 0x68c02d813e8b77 0x135426145f9833e 0x139627284be8987 0xba4176823d045d)))) (q (q (q (w 0x17f609a81a08bf7 0x7522ffc0b90231 0x16ea300c3eb0b52 0x47c0cf45bb8136) (w 0x12fe2d184be8c07 0x222d1c04b0b79 0x6822dec06b00ca 0x642302c149029e)) (q (w 0x18260ea86078b36 0x6840d380e101a1 0x135e26b84108c17 0x32404780010852) (w 0xeb41e74429818a 0x130626f84c08c1b 0x183e079843503ad 0x10041fe810f035a))) (q (q (w 0x104c20880008c23 0x1a403180088823 0x12ce2e684b28827 0x114622884df086d) (w 0x64a309c1790a05 0xff40d681d50b36 0x31c28b46158802 0x1fc17446178a66)) (q (w 0x186e0a5813e8c33 0x115230ec0550011 0xeac1f54425884a 0x187e19a83d088ab) (w 0x1172235c58308d5 0x6ac30444218842 0x12da2c1c40107fa 0x6a41fb44218842)))))) (q (q (q (q (q (w 0x18260938582896f 0x172a310c0490011 0xa8c1e242ff85fe 0x129e25c84a68b97) (w 0x12e61fc815307e5 0xfe41f981530789 0x111c26f84a48c47 0x189e1d483f48c4b)) (q (w 0x63a314c29f051d 0x161c079462b884a 0x18b615283f88b0f 0x134a317c26d0629) (w 0x144a318c40107fa 0x3b40888633821e 0x18ce08b86328c6b 0xfb230fc3fd0c3d))) (q (q (w 0x11dc258463786be 0x18e61e483a288ef 0xaec0f782c303c9 0x844100463b857e) (w 0x18fe15f82bb0c7b 0x190616381ef0579 0x125c1ad8249064d 0x10e420e841f094a)) (q (w 0xc6406380f7086e 0xd7c1c342498802 0x107e26a8496883b 0x79221bc14102d5) (w 0x8415f443985f6 0xa840f24497803a 0x64010825c894b 0xb0c16381e489ab)))) (q (q (q (w 0x19160fd82be8c87 0xaf411d820f03c9 0xb3c0f24647862a 0x192e048818a8c93) (w 0xf1a326c6430579 0x193e1ed83e102a2 0x46a328c2f90871 0xae208dc11d0122)) (q (w 0x2e40c2411d84a6 0x194e0a4818484a7 0xf6c1ef80bf069d 0xd6625383588cab) (w 0x195e1fb80e906dd 0x9ac2df465987e6 0x5ac05a80a88b7f 0x13ea32ec16f0cb7))) (q (q (w 0xfb232fc4f70616 0x572213c42709b6 0x135c23144498892 0xc72231c1dd0002) (w 0x54c1e444d786f6 0xe8a331c3f10cc3 0x9c40f2466589ae 0x19a609b816e8ccf)) (q (w 0x16dc29c83090a6d 0x19ae18484fa8b6f 0x19b627b830d09f1 0x23a337c137034d) (w 0xdcc18e45b18b62 0x19ce15183f28ce3 0x19d6285830d0a19 0x19d233bc3b507e5))))) (q (q (q (q (w 0x19e63198375021e 0x18cc1ba810f0a15 0x19f633584f88cf7 0xfb233fc09b09f9) (w 0x1a061fe835f05ee 0x1a0e1f88153038d 0x7fa342c05900e1 0x2d404b41ff8422)) (q (w 0x1a2614282ba8d0f 0x1692345c2a50741 0xbf41fb46078c0e 0xf6c05f83de8d1b) (w 0x4be097808e8d1f 0x1a46176823d05d1 0xf3a349c137074d 0x139a2bdc4030af6))) (q (q (w 0x100c16a8695890a 0x88c11384628d2f 0x89e16482ba8447 0xba41728039045d) (w 0x10240dd81d48d33 0x5341ce83c48d37 0x10342e181d48d3b 0xdc612183708b87)) (q (w 0x120a34fc07f0341 0xd52213c2d5084e 0xb34324448386be 0x199e13786668c93) (w 0x1a860a68153033d 0x122c1ca8491098d 0x1a9609b83a28d47 0x100a353c1a90345)))) (q (q (q (w 0x137c27346a989ce 0x13761f3840309ba 0x25a234c46903b9 0x136c1f444e7813e) (w 0x1ab62d483ec8d57 0x11fa357c38f07b5 0x1094277447f8922 0x65620181950d63)) (q (w 0xaea226c4610899 0xae2230c2b9003e 0x1952359c4610402 0xb2418a46b58592) (w 0x1ae600e80a88d6f 0x1ae235dc16902d6 0xf240b4816b0126 0x90418a46b98b26))) (q (q (w 0x161420146bd8486 0x1afe0c180968b0b 0x772360c3350645 0xd041ed446588ca) (w 0x1b1614f83da8d87 0x77205bc0b7069d 0x5341e441dd88ce 0xcfa233c3a1074e)) (q (w 0x1b1e1918327015a 0x122a364c2c90d65 0x20c176448b8922 0x64435884028923) (w 0x1ac618183f28323 0x1a56201869505ad 0x92a365c5b307e5 0x15c00446cd83d6))))))) (q (q (q (q (q (q (w 0x1b460fc82b88d9f 0x5a2369c1e7049d 0x198a36ac16b003a 0x102c2bb4663854a) (w 0x436205810c8aef 0x15b22c8c1cb0b21 0x1064000456d8812 0x620a80008833)) (q (w 0x372047c42f011d 0x13bc20140dd8866 0x100e2758402882b 0x10aa06ec4df01b9) (w 0x133c232442b89b2 0x62578000885f 0x77220cc48f0831 0xa7c34e41dd891e))) (q (q (w 0x73e0e785f68867 0x1b32232c23d0629 0xe341ed448f844a 0x11b6242846c895f) (w 0x16c2267c1ab03a9 0x34219bc3370672 0x16432e4339806e 0x17430544d9800a)) (q (w 0x15e422b44df800e 0x13be33d81d689d7 0xbaa2d8c585070d 0xa7434545f78456) (w 0xe8c14f83a68d17 0x195e32b86b08d3b 0x22358c07b0011 0x1ab40eb46cd814e)))) (q (q (q (w 0x1b5e02c828c8d5b 0x76236cc05f0519 0x15c41e846db89d6 0x1404246dd83b2) (w 0x1b7e0348008810b 0xb922d8c35f0b61 0x7f415f46e18476 0x88e13e82228dc7)) (q (w 0x12ee16a848b0975 0x109e1af8225084d 0xc8c16a848b0935 0x752372c22503d6) (w 0x11c412846e789d6 0x138422f81da8dd3 0x138603185a283b7 0x1b1224fc1dd093d))) (q (q (w 0x1bb634c86eb871a 0xbaa377c3bf0cb1 0xe22378c22100e6 0x1bd60ec86f38842) (w 0x10040dd85ab0d01 0x1bce37981d68b57 0x68226cc05f09b1 0xb5237bc073023e)) (q (w 0x89416a46a38d46 0x1a5e11286968df3 0x19ca256c4170959 0xae2339c6230542) (w 0xa4237dc1e704ea 0x1bf615e82b900b2 0x221dec3bd0745 0x1bc37146ff80b2))))) (q (q (q (q (w 0x1c0620b84a08dc7 0x342381c1f30571 0xaf2382c1a7037e 0x186c0d1470783fa) (w 0x7d40f2461b834e 0x1c2e08f815a8e13 0xa3a386c45703b1 0x171a387c2eb00ba)) (q (w 0x171e17483a500e6 0x137a154c1eb0551 0x1c4614784df80be 0x1c4e0f0820f0df9) (w 0x1c560f081f30df9 0x17438bc22f05d5 0x1c6634c828f000e 0x5a2343c14f0d0d))) (q (q (w 0x1ac383471b826e 0x1c7e109864e8e3b 0xfca390c1f50579 0x5240a0472386ce) (w 0x1b4a392c16f02da 0x1b4e04682bd0082 0xb1616582c503c9 0x193a383c06f0e0d)) (q (w 0xd1c3274727854a 0x1c3c172472983c2 0x1cae0d685a48e1f 0x1cb60f082170c9d) (w 0x1cbe27484c30729 0x5ba2fec5fd0011 0x54c1e34731826a 0x1cd60c183e08e67)))) (q (q (q (w 0x37c08c4737868a 0x8ec11e86b68e73 0xd3c04983c68e77 0x88e13b82228e7b) (w 0x7fa39fc131012d 0x9ec1544741803e 0x1d0e34780968553 0xfda145c28b074d)) (q (w 0x8fc172474581d2 0xc0433b47478486 0xa143a382c48603 0x1d2e09b81a08e93) (w 0xb1616287490601 0x19da180c36907e9 0xe8a3a4c1e506ce 0x1aea36cc3a10db2))) (q (q (w 0x8a438746bb826e 0x1d3e18c83228e9b 0x1d460f083bf0ca9 0x1d4e1a483410151) (w 0xe541cd81450765 0x1bbe37781e48eab 0x1d5e0f081ef0df9 0xaea096c1430259)) (q (w 0xaea0a1c28900ce 0x110c09547598512 0xa0e14182e88257 0x1b42221c29b0521) (w 0x7e60fc82bd00b2 0xe62368c47f098d 0xd9c311475b8752 0x78c1b7475d83c6)))))) (q (q (q (q (q (w 0x1d8613d82aa8ebf 0x64a3b1c3ab0b85 0x10940c944238846 0x1d9e13486488ecb) (w 0xb5a3b4c2a3078d 0x7437f476b80ea 0x1db60fd82bc8dff 0xa1c15f825905d9)) (q (w 0x1dbe0dd852684b3 0x1062210c4210839 0x42c04740118022 0xc143b741098212) (w 0xa8c14d83a08833 0x1dc614d828c8edf 0x1b5a21cc2a10871 0xcd436e46d78536))) (q (q (w 0x39c1fc46dd8222 0xee41d1477381ca 0x16c0cf47758266 0x2f401447778346) (w 0x2f617f82e88053 0x195217fc72707b5 0xaf2393c64f0e7a 0x3ca37fc2b90dfe)) (q (w 0x31c2c3473d887e 0xa841744587883a 0x52c0e3477983ca 0x69a3bec0e50ef7) (w 0x17140ec477f82ca 0x110e22182bc8f03 0xe9c1d0814d0279 0xd8e1b183e8827b)))) (q (q (q (w 0x18fa2e2c5c503a9 0xa141d34783850e 0xe840a683a68f0b 0x33c30d4787850a) (w 0x1de634887788f13 0x108608b84210e55 0x10041fe86130b89 0x114622881928b8b)) (q (w 0xaf22d2c1ab0b49 0x1cae0fd86450536 0x10da3c5c1e7064d 0x1c940548093016a) (w 0x1e362608398886f 0x5623c7c43f01e1 0x10d40784791824e 0x86c10982bc886b))) (q (q (w 0x1e5611580088f27 0x6123cbc32d0639 0x1e661ef868f029e 0x18f2399c3f10e65) (w 0x18f615f82bb0036 0x1e6e21b80190e49 0x18423cec1f30579 0x1c0384611818e)) (q (w 0x1c140d0479f8006 0xa3c14e82ea8e0b 0x104c04644918922 0x5a403486ce8f43) (w 0xdac1fc47a382da 0xf41b080dc8f4b 0x80a01ec1b7018a 0x84410140dd8426))))) (q (q (q (q (w 0x80e18c8396836f 0x93a1b0c3b50d49 0x99c1c4424f83d6 0x10ee21d80f68f4f) (w 0xbaa2e4c09b0b91 0x1fc0d147a985f6 0x18ae31584148f57 0x9323d6c07f034d)) (q (w 0xa74148446d88da 0x76c31b47af85be 0x25a0edc1bb05ee 0x1a742c947b18196) (w 0x11431045938746 0x1ece0a7819e8c43 0xf123dac29d0519 0xddc1b7462d8c5a))) (q (q (w 0xfdc1fa80d10486 0xddc06847b78b32 0xa941fc80e306de 0xfca3dbc7b703c6) (w 0x16c0b747458e8a 0x1ece0a487b28f73 0x1eee05c80b50209 0x62a1e1c62d0785)) (q (w 0x72427a462d8592 0x18f4052804e8f7b 0x105c249831a8c7b 0x124e112824a8637) (w 0x6140a4814f0339 0x8422141498f76 0x124046419d892e 0x404046444380d6)))) (q (q (q (w 0x33c221800900ca 0x1ba424441018f7a 0x5ba374c2d503ce 0x72c27947bf8146) (w 0x33c2e887bf0f83 0x1ef4080819b010e 0x8c10e80288203 0x11040a44029857a)) (q (w 0x6120a4c07b008a 0x40431087bb0f66 0x1b1414847c38f7a 0xddc0fa82bb069e) (w 0xa4316818b06f6 0x1ecc3dd807f026e 0x12422187bf0146 0x5243e1806d0012))) (q (q (w 0x1cc2014c7bd0202 0x61a221c0050c7a 0x52415d84430592 0x1dc046804d0202) (w 0x13601480650f7a 0x1dc026805f034d 0xa63de81010052 0xa4026c1cd09e1)) (q (w 0x40611f86428053 0x6820a4c01b0119 0x1b3c0464187827e 0x52603581488887) (w 0x61a316c33106fd 0xed41fa41878c0a 0xfd4121836e8c7b 0x6f40cf424387ee)))))))) (q (q (q (q (q (q (q (w 0x1ece0e585208d8b 0x149a3e1c1cb0a3d 0x78418347c58396 0x86c05b47c783be) (w 0xf823e4c3dd07be 0xf1c15181e1016e 0xcd41c240b78f92 0x1f361a383908f97)) (q (w 0x9323e7c5b307f1 0xc2c11284ed08e6 0xe441b983508fa3 0x1f4e333831486a3) (w 0x8023eac22505b1 0x1f5e14886fd000a 0xf6405f821b06a5 0x1f66063835687b3))) (q (q (w 0x7123edc34303c9 0xd3a0e1c1c3012a 0x100a0e2c37506f2 0x5022bec3190afa) (w 0x78c13947dd80be 0x12fc1f447df83c2 0xbec11582e687d3 0xae410986b2897f)) (q (w 0x1d84368839a8fc3 0x174c22047e384f6 0xae410983e08fcb 0x1fa60e5851c8fcf) (w 0x1fa23f5c5d30119 0x33c36747e986fa 0x1b5a367c1a10346 0xa9439946d78566)))) (q (q (q (w 0x1ebe02e87ae8e67 0x115220ec4070839 0x101c31b4455880a 0x1d8618487608c6f) (w 0x123a3dfc06f0f7d 0x854389448f8616 0xaa618582a88e27 0x10823f3c2cb0fcd)) (q (w 0x102c2bf4421881e 0x16ae20385aa8aff 0x183a300c4090c01 0x103c0ed460f839a) (w 0x1b760e686dc83b7 0x1d5a372c30d0dc9 0x1c3c442cb8596 0x1a5e18586968f13))) (q (q (w 0x1b720edc11703b5 0x101c2c346dd881e 0xe417082308b0f 0x18e634e863885c3) (w 0xc923f6c1bb0c01 0xc04247ef8632 0x16361bb858c810b 0x156a0a0c05b0281)) (q (w 0xaf23f8c54103d6 0x5c0b647f38402 0x1afe0c086be8feb 0x502052c0a50f91) (w 0x506046816b029a 0x5ba052c0a502d9 0xcbc1d147f78826 0x1fee054816c8ff3))))) (q (q (q (q (w 0x1ff63d180a30011 0x2323ffc1c107ed 0x18c07d80f90f72 0x1ee6112835a81f7) (w 0xaea400c02902d5 0x57c0cf4803853e 0x201e02a81a0900b 0x164a19cc3390341)) (q (w 0x28418e4809826e 0x202e09b871b0c72 0xc061b483c30601 0xdb61b6803f01d5) (w 0xf1a402c8050209 0x99c29e480d853e 0x15841d5855c901f 0x8a432483149023))) (q (q (w 0x205614283a09027 0x107240bc28508c1 0x67a259c6370966 0x740b54819826e) (w 0x5aa40dc1370e36 0x7600e809f0e7e 0x12921e1c3c307e9 0x84615d82bf0422)) (q (w 0x90c1e1875f0789 0x1d7e00c87f4894b 0x1fd610b821507c1 0xe620f8c1f104b9) (w 0x4c41e346d18da2 0x9ec37243c7826e 0xf743b483e08dcb 0x56e093815a903b)))) (q (q (q (w 0x6821f4c3e9072d 0x6ec356481f837a 0xdd427f811706be 0x1ab620083fd05de) (w 0x1e02410c2fd0a0a 0x184a3c0c40107fa 0x26c3c08171085a 0x13c4030806d09e6)) (q (w 0xdf433d87570c82 0x16cc33e82c7048e 0x13f441086ad0a0a 0x45c37946ad86f2) (w 0x1bce20083fd0376 0x18060dd86130c01 0x140c0eb85a908a9 0x13c417f81bb021e))) (q (q (w 0xadc004808d008a 0xff417781f50426 0x190c17c81e50802 0xb7c17e850505f6) (w 0x197c1428501050e 0x1ab427b830d09f2 0x140c1d5860085ff 0x99c37944558802)) (q (w 0x193c394833309fe 0xaf403684f308aa 0x794142850105fe 0x190c17e850505f2) (w 0xc3427c865f05f6 0xbfe17786ad09ee 0xea422ac1710fd9 0x13c23c0c3db07c2)))))) (q (q (q (q (q (w 0x26c40a87ed89ae 0xeac0dd85c50a02 0x140c20086010752 0x1b427e84f30f02) (w 0xaec0f9821300c2 0x190c28282ff0572 0xbec17e84f903ca 0x13dc32f830d05f2)) (q (w 0xbfe17784010d5a 0x5aa2e2c4df0749 0x1472300c16f0d0e 0x1b92356c53b0136) (w 0x68c27a46e58632 0x208e1a386ca8f03 0xf6c1df83ef0fa5 0x1f643128158904b))) (q (q (w 0x49c0e883190136 0x8dc14c849e8c4b 0xe5c10580af067e 0xc94193835b0736) (w 0xc64063862501e2 0x112c25384990b72 0x49c0ac84470982 0x13c2223c1d10136)) (q (w 0x10c29e444b86ee 0x18960e48790893f 0x10f6079843d0499 0x15623c7c78f0829) (w 0xba23c8c5250136 0x1f6614286910422 0x16d610782150b69 0x75a0c8c1c90321)))) (q (q (q (w 0x51c04748278222 0x10342af40ab8156 0x5e436d4147881e 0xe9609b83a48db7) (w 0x192a414c4d701a1 0x99c2d8464b812a 0x108c16c482b880e 0xeac1d8831a8847)) (q (w 0xec619d84688637 0x5d60bd8175082d 0xd6a0bdc4a706ad 0x113c25181930de2) (w 0x11a607e87ea86af 0x1052378c34107b9 0x45c3d347658eca 0xe9c34e828c8fd7))) (q (q (w 0x78c17d874c851b 0x20b62df83148e9b 0xeca417c3670c91 0xed41fb42998532) (w 0xc9c105833e8767 0x31c3154325864a 0xa641cd462b8392 0xc7c1984299872e)) (q (w 0x20ce063818e9063 0x64c0c780530259 0x53405b40538392 0xc641cd40b78f92) (w 0x5362568364825b 0x63e20b84a10649 0x12b60a5814f02d1 0x114606384510b15))))) (q (q (q (q (w 0x6840d380e1038d 0x45608a81d88f93 0xf7a152c2a5078d 0x184c27947338e66) (w 0x20de08884e2906b 0x1d0a41cc3b50db1 0x16141c44743876a 0xce619c819e8b0b)) (q (w 0x183e08780430c1d 0x14e241dc1bb0ac1 0x5c40b6483d80ea 0x20fe07a81d90132) (w 0x207a1a0c34107c1 0x159a40fc0970e7e 0xefc1ef48418376 0x103408886da9087))) (q (q (w 0x20de2078836908b 0x6421e3c3c707bd 0x1b3418e4191824e 0xf9e2d783e68d9b) (w 0x14ca423c09b0fdd 0xe8a223c563088e 0x162c294484982a6 0x212e063852e8b17)) (q (w 0x14e2426c23103e1 0x8431f484f8086 0xc72428c16d057e 0x31c29a4853865e) (w 0x10b436b83a090ab 0xa7c34c46d7876a 0xfdc1fc83c506d6 0x172c40183c486d7)))) (q (q (q (w 0x7c15a81fe9007 0x5b401080a890af 0x161619a858490b3 0x13fa42dc35f09b9) (w 0xde427b485d86e6 0x2405387a290bf 0xe7e1cf833090c3 0x14fa431c035009d)) (q (w 0x11c04648658086 0xb8611e82e090cf 0x15d2400c06d1001 0x7240c947e98fd2) (w 0x93e186824e8327 0x1faa249c30b0925 0x15c40347eb881e 0x1626207858880af))) (q (q (w 0x11423e5c40b0f95 0x7340c444518392 0x195e18186568313 0x161a180c0950601) (w 0x38430045878392 0x108e0e484228c03 0x172209dc13b0b89 0x74442245c583a2)) (q (w 0x6560e481948b93 0x1d9236dc1cb0db5 0x24c40547658392 0x171e0e485c6900f) (w 0x16220adc1c902b5 0xc2c3ea4589839a 0x1f560e488328617 0x1cb21ddc3bb0cad))))))) (q (q (q (q (q (q (w 0xc243f14215842a 0x195e20686da8613 0xd5a2d8c4070b61 0xd424843578392) (w 0xa740f18716806b 0x1f9236dc5fb051e 0x1b4044807f033a 0x5ac3ee8850833b)) (q (w 0x1cb617e83148e2f 0xc223eec2670a51 0x7ac2a543098632 0x161a3f1c2ad0ec2) (w 0x1d42a5458784ce 0x20ce1bd84f09017 0x12d63e584b50aed 0x1f92000c0010255))) (q (q (w 0x5b43fe80a3008a 0x1b44008029026a 0xeac18c83e88257 0x15de036816a87d3) (w 0x5ba089c1130b0d 0x7921cfc3d9073e 0x1c0c0f245878f3a 0x1e7612b83148e07)) (q (w 0x18e438d80ff0d41 0x4dc26b86651012 0x4dc32d866881ff 0x1f2e116837e8d43) (w 0x200609a80670cb9 0xbaa32dc65b0e61 0xec352828d07e2 0x21160d081a7063a)))) (q (q (q (w 0x21460d181bf103d 0x207a422c1371089 0x211240fc851019a 0x10d40eb4845800e) (w 0x21460228440886b 0x14f2145c1390515 0x13ac0c4486983d6 0xa6c3f944eb839a)) (q (w 0x196a3f9c29103c2 0x9ec096465b826a 0xab44348556825b 0xaa427b48698ec2) (w 0x1fcc31f42a989fa 0x4560bf81148fe7 0x17f401d80070921 0xddc02645fd8f56))) (q (q (w 0x21b6095804c90d7 0xe9a2b4c5690f15 0x11023c5c05b00ba 0x21be2fe87ab0066) (w 0x19b2438c2c90e0d 0xf7a438c87106f2 0x70c1b641418282 0x1bbc13583148387)) (q (w 0x60404b81c305fa 0xc06986490282 0x46c0028725013e 0x1d341be80690096) (w 0x16fc26a40d386ea 0xe9c0b7869d05c6 0x181a08dc871063a 0x5060d5840107fa))))) (q (q (q (q (w 0xed417e87450ffd 0x47c0a084f48387 0x1a4069867b0236 0x19b41be824700e6) (w 0x1af43e740d380fe 0x46e3e981e50e4e 0x5ba1b6c0050e49 0x7d408d836d0332)) (q (w 0xaf416f827f0042 0x1bc16482bb102e 0x19f4069c87101a6 0xa7c25786b48237) (w 0x19a43d782910d6e 0xaf401081f5010a 0x46c03782c90576 0x34e002887101a6))) (q (q (w 0x62422b85730b15 0x5c433a830d021e 0x1d7c024804b09f2 0xff4034808d0082) (w 0x1f5208dc0d30802 0x115c0b7844f023e 0xff421a81d70132 0x1922186c0c70802)) (q (w 0x204c175436d8452 0x1400186da8b17 0x23400c804b0cd2 0x46e08d80d300d2) (w 0x7d40f2873b0f51 0xb2415d82bd04fe 0x46e069811b00de 0xc2db804b0f41)))) (q (q (q (w 0x1e8208dc11b01a6 0x1bc16482bd0036 0x34e00180d30236 0x64a08dc1ab0619) (w 0x13d2186c5a50b36 0x23403f86790236 0x1a4336804b09e2 0x115a2cdc66d06fa)) (q (w 0x6ac2d2831906ae 0xc321abc3fd0ac6 0x202440d430d818e 0x1e8c32581c08b4b) (w 0x10e41e4874707f2 0x125c16182c70c86 0x205c3c388150d26 0x166c0698003050a))) (q (q (w 0xaf413f87088793 0x972303c64308c2 0xaf4220831305c6 0x1bc0fd86450096) (w 0x1fc22042e38b36 0x1405180490e4a 0x8415e467580de 0xb8c33a837e8cf3)) (q (w 0xb8e18e83c90b36 0x1c5a33ac1bb0ec5 0x6ac1f447098316 0xff427a85010a0a) (w 0x160e2c1853487d3 0xd5a1f4c3e909f9 0x156430b8517021e 0x127c30843578a66)))))) (q (q (q (q (q (w 0x922298c5310aca 0x19d429a85410086 0x1d8a124c4010a62 0x159628a85190be6) (w 0x14b42ad80c70c29 0x5ac0b885650492 0xd741ab83e9023e 0x46430383510eba)) (q (w 0xb041638709012a 0xaf403982df0626 0x27c24b80210882 0x1004392879b0132) (w 0xf2403780d3000a 0xb8c1bb8375063a 0x8fc1c841198b36 0x62c17580bf045e))) (q (q (w 0x17fc302830f0626 0x5243af82bd0c96 0xddc08c807f011a 0x34c00182e306ea) (w 0x5b208cc59b00de 0xc7c198837307b2 0x1b8c38381fd050a 0x166c0378119014e)) (q (w 0x139a0a4c67d0233 0x1694334864b077a 0x1104042881b026e 0x1bc08c80d30096) (w 0x46432f40d38292 0x1912069c31d01a6 0xb8e002872b0522 0x4640a4806f0cbe)))) (q (q (q (w 0xe7c43040d381a6 0x7f4053806f0006 0x46438382c30522 0x52406986e3000a) (w 0xc52069c0d306e6 0xbfc175411985fe 0x34c004807d045a 0x7f603e88668293)) (q (w 0x5221a8c0d30011 0x526336831d0516 0xbe423387e703c9 0x176c17282fd05f6) (w 0xe9c14580d302c2 0xbec2b5439f850a 0x34c1cf863b0012 0x18fa145c2850516))) (q (q (w 0xa14069828b00da 0x19f20a4c149063a 0xc52145c14900da 0xa241d3439f8b66) (w 0x16ac29a41398272 0x16cc0a0852f0a56 0x18cc158811f062a 0x19041be825d0cba)) (q (w 0x110401c80730fca 0x19f409c8009008e 0x50614580d30292 0xc44189879d0579) (w 0xf6608d85328793 0x13f425a811b0a5d 0xc3c122835d07b2 0x18ec1d482c10592))))) (q (q (q (q (w 0x13c431983a10576 0xc41e4837d0282 0x11c22087e50072 0xa2c06981390012) (w 0x197c18e81490cfa 0x4d4382411b8292 0x52631486588283 0x91600380830921)) (q (w 0x20b2145c37d086d 0xf26172827f0566 0x136208ec11d05c9 0x20c14543d986fa) (w 0x34c11683c905d6 0xdaa1e4c2fd000e 0x188c1b7809501d2 0xdae17e869904fe))) (q (q (w 0xb92012c025043d 0x9fc35943e98456 0x3a42e5868c8923 0xdbc17e8673012a) (w 0x125e3a682fd0ce6 0x22141c0790505 0x17041e487a104b2 0x96608d80d300da)) (q (w 0x221e4c07d0835 0x125c18a85bf0506 0xf2412c811b01a6 0x954387428385fa) (w 0xa0c3248751062a 0xbf408d82590e9a 0x160212cc66d04ab 0x18fc04682eb050e)))) (q (q (q (w 0x964141c06d0b82 0x95606982fd04aa 0xd4403c83d905d1 0x19b412cc2ff0792) (w 0x24432587fa86a3 0x10dc32e886f0ef6 0x18fc143800910a2 0x9641a8806d0b82)) (q (w 0xf2612a811b01a6 0xaf413f871f0401 0xd4403682c90c7e 0x34c12a83c904b2) (w 0x96633e82558236 0x197412d805b0881 0x34c1ec837d057e 0x17c43b1405b80da))) (q (q (w 0x2212dc55b0aae 0x16e12c80d300b6 0x1c02387e50515 0x34c12c806d00b6) (w 0x40c220405b8236 0x17c26c805d02de 0x16dc036863f0fe6 0x34c08d825500b6)) (q (w 0x19b4081c37500b7 0x95603e85f68237 0xbaa033c0670f05 0x80212cc22b0106) (w 0xaf407483910426 0xbf4187877b0efa 0x1e6c3d5865d0506 0x11040048033008a))))))))) (q (q (q (q (q (q (q (q (w 0x16c2e08067050a 0x46c069806d0c7e 0x19e081865f0206 0x9bc100806d0c99) (w 0x40c08d806704e2 0xde402dc0d300b6 0x1a62081c66d00cf 0x6ec0eb411b87d2)) (q (w 0xdec43182ea84df 0x40c2e084410507 0x34e069805b00ce 0xbec17c830f0b0d) (w 0x40c02d806d01a6 0x774062808e80b7 0x19c02d865e81a7 0x4dc03d843080b7))) (q (q (w 0x90433940678fca 0x1a62081c2c90c86 0x1af41b5428b8dc2 0x190a17cc6670c46) (w 0x16c27942298452 0xd46116824485f7 0x95c32c829f0571 0x9a41dd85be84af)) (q (w 0x474145436b84da 0xf2614282c90d6e 0x16ca1ecc2dd04b9 0x184428d43e983de) (w 0x96e12d85588837 0x926223809b0491 0x141a218c5650a2d 0x10c02d85270836)))) (q (q (q (w 0x106e02d851d0a0e 0x184c12d82490ac9 0x92620083570836 0x10de2ab86750ab5) (w 0x1562220c4010b76 0x184c21884410b76 0x1004046804105f6 0x92403f86910566)) (q (w 0x190c3ae837706e6 0x1082124c3810582 0x149c28e851b04ce 0x20ec2e144218a46) (w 0x44a218c4011022 0x49c29a41138086 0x15941e785310756 0x49e20d840107fa))) (q (q (w 0x145c29981130abd 0x160a089c53f0ace 0xf3c09385310756 0x116c2b781130aca) (w 0x1fc20d861303b2 0x18cc20083fd00e6 0x15bc1e88112824f 0x71c09f845b0342)) (q (w 0x184c049809103b2 0xcc417d833306a6 0xa1c15882830032 0x18cc0938691011a) (w 0x16c20083fd06fe 0x18c200cc31f0582 0x44e218861f0ae2 0x49e2b186090a65))))) (q (q (q (q (w 0x1084309825b0226 0x16c200807300fe 0xa1c02487948507 0xa0c348808d05d6) (w 0x66160801906f6 0xa0e15980870ef1 0x146c02181ab08a1 0xe1a1a9c51d0a0e)) (q (w 0x127c42586250fba 0x10041fe80f501e2 0x1454312850881e3 0xe142af40f181e2) (w 0x264198833307a2 0x11142b785f501e2 0x115c22d845d0ae6 0x18cc1a9861303b2))) (q (q (w 0x16c20083fd06fe 0x182429740f1863e 0x182429643538aba 0x187c093441b8aae) (w 0x18c422d856f0836 0xdec17d861306a6 0xac4039807f01e2 0xd7411f874705d6)) (q (w 0x190c14180190c46 0x6612482c30582 0x1e415f87970279 0xa143bc828300fe) (w 0x164200cc05b0032 0x6432f40798136 0x66328831505fe 0x197a078c6510629)))) (q (q (q (w 0xdd400cc66d0032 0x148c03c85548493 0x152c0dd868080f3 0xe8c08f80790dba) (w 0x17342b783cf0752 0x115c22c845b088a 0xdf4278863303b2 0xff41248379063a)) (q (w 0x20d416080190802 0x141402d82ff062a 0x76c1ba855e8507 0xa0c2a88567057f) (w 0xa0e02d88350032 0xa2415885a304b9 0x190c36583a1047e 0xbee18a8379063a))) (q (q (w 0xbec1d483cf0a05 0x18cc0ec845b0ade 0x20d4141837506fa 0xff417f83150582) (w 0xa0e00c805b0802 0x10c436e837d0ac9 0xb041bc84370492 0x100441a82ff062a)) (q (w 0x926141801900b6 0x154400c8613057d 0x9242b3805b0a4a 0x115c2b4825c8493) (w 0x26c2dd81890082 0x148c1fe837d0a26 0x8fc339418980b6 0x15742aa83190312)))))) (q (q (q (q (q (w 0x77401e808e8313 0xcec19e860d075e 0x187c1e885570a22 0x116422d856f079e) (w 0x10041fe863303b2 0x20d40c4837d0a06 0x190c1bc823306ea 0x16c2d9839f0582)) (q (w 0xf612482830032 0x13f2047c0650eb1 0xf20c4c5050b2e 0x22412e40f181e2) (w 0x10e417282eb0562 0x3c401e80190452 0xb42078c67d007b 0xc7408c803d0ede))) (q (q (w 0xd5a114c01906f2 0xba403f825b0226 0xc3c16888350536 0x8a4160805b0802) (w 0x641ba837906fa 0x44e0788119007a 0x78c15183750cb1 0x6408982fd05a2)) (q (w 0x660788119007a 0x64a01ec3790639 0x6ac063860f107a 0x64163811881e3) (w 0x46633584f90227 0x19b20c9c1170965 0x6ec31b42298226 0x62403c85128493)))) (q (q (q (w 0xea41d18659023e 0xbfc18a82c1079e 0x111418e801903be 0x76422d856f08ae) (w 0x10041fe805b106a 0xde41be82470cf6 0x10da00cc22906ea 0xbfc18a82c10c3e)) (q (w 0x116c2b7837509fe 0xff402d883503b2 0x19ec28180190802 0x8a41bc837d048e) (w 0x1e424b872c80f3 0x4641ba85030032 0x19b200cc1130452 0x6417f80798d6e))) (q (q (w 0xbfc35b867c8227 0x194c1d141198032 0x13d20c4c3df0d1e 0x9ba0e7c44f039e) (w 0x10041fe81cf08ae 0x1cc03f867b0a0a 0xdf417f84f10b16 0x6408982470232)) (q (w 0x2541a3836e839f 0x1e640c283f50b66 0xc14216868f07b6 0x1e41da805b061e) (w 0x62203cc1cf0032 0xed402d830f007a 0x8a603c81cf0032 0xf40e1814b0bbd))))) (q (q (q (q (w 0xecc33e858b00fe 0x73c03c82290d6e 0x1fac291403d8032 0x92429a40798a3a) (w 0x6ac27a414b8a5e 0x44c1b6870e8387 0xbfc18a82cd0d6e 0x6608c803d0032)) (q (w 0xefc3cc86af07f5 0xf600c805b0cce 0x13cc27f861303b5 0x9b402d850509f6) (w 0x62089c0190cbe 0x9a412b411986d6 0xbfc089865f04da 0x642df80190626))) (q (q (w 0x44e33584f90cbe 0x197c0e7c26d09fd 0xde432f41db8032 0x12f422f826e8453) (w 0x97c20083fd083a 0x141412bc1170032 0x16fc114875103b6 0x6432f826d0592)) (q (w 0x44e33584f90226 0xc44333827f0515 0x76e27f81130032 0x76a114c20f0571) (w 0xbe20edc50504ae 0xa2c142827f0206 0x44c00c81db05fa 0x73e0e780188207)))) (q (q (q (w 0x794321827f0239 0x208400c826b04d2 0x40e0898103023b 0xbf432885b50429) (w 0xdcc13941db8032 0xaec04382e70e76 0x76c08e80190d92 0x199c27f425b8592)) (q (w 0x6410a825b04fe 0x40c08981db0792 0xccc12f86f284df 0x85412d827f0c9e) (w 0x76c1e482c90032 0x141413781030226 0x2d43dd862c842b 0x85c3fa83c1030a))) (q (q (w 0x8bc01d82730cb2 0x22c15b82eb0e76 0xf2418f805b010e 0x6410a828b007a) (w 0x40c0ed82c9023a 0xd3c1f0422f8226 0x24400481850e3a 0x1f3c1f981530382)) (q (w 0xbac120825500fe 0x8bc2ca86470dde 0xf414587df050e 0xb2408e81db042a) (w 0x44c00c805b0206 0x40e0dd8192807b 0x73c08ec03d0cd9 0x73e28282570327))))))) (q (q (q (q (q (q (w 0x140427a82a702b5 0x16c1fe83cf09e6 0x56c093852482b7 0x115c22d84450ade) (w 0x1fc41a863109f2 0xea414f80bd00e6 0x73c32c85bf0232 0x9a4136826b0326)) (q (w 0x6402d82ff023a 0x1bba01ec03d0226 0x64134826d04d6 0x47408982fd007a) (w 0x12c0464019839e 0x16e03a8552807b 0x44e00d80170579 0x108a08cc1c90d2d))) (q (q (w 0x89400c80750362 0x13c4063860e823b 0x112a093c1ad06ee 0x49c27b415b818e) (w 0x6ac21141278812 0x16c42a8193844a 0x13dc17781270aa6 0x640c6837709e2)) (q (w 0x49e089800880b7 0x150435982750d2d 0x6404d843a839f 0x8561a4873483b7) (w 0x13fa117c019084d 0x17340d683ed06be 0x16c0e482ef0d52 0xf9c185405b8032)))) (q (q (q (w 0x16bc185424186be 0x102402d42558c6e 0xf6c19483a080b7 0x16c28242578572) (w 0x96e112848280b7 0x23c15d806d0279 0x1aa422980f0827b 0xddc27880f18392)) (q (w 0x6407842698032 0x1faa078c37b09e2 0x15442a5854d066a 0x7242bc81190962) (w 0xc7409e82750032 0x9a40c684f701e2 0x103429f40f185de 0x185c03a81928233))) (q (q (w 0x4f600c818d081a 0x4f20c9c40d0aa1 0x64c0a382ef06ee 0x1c82078c0f10232) (w 0x5840c4411980de 0xd0c3c9831d0746 0xed41ed842d0b66 0x3c602d80f104d3)) (q (w 0x16ca137c69709f5 0x16c0788283858e 0x3c641a81d880b7 0x117c2ba869709dd) (w 0x76600c8575082a 0xa1e204840d0acd 0xa2e35281370d71 0xc7413a837703b2))))) (q (q (q (q (w 0xa1c17783730d66 0x76602d87c709ea 0x10640ac86970d59 0x68408f82ef106a) (w 0x121422682d700e6 0xbbc2ba86a9082a 0x13c414580190352 0x1acc18e827506ee)) (q (w 0x16c27a81d906e6 0x76618382870f8e 0x76414e83730d65 0x96a0ecc30f0f8e) (w 0x9d42518467062e 0x6ec0a5822f09b6 0xa1c29485350a5e 0x6441a86e68297))) (q (q (w 0x2102151c2870517 0x6441d84190b92 0x22151c5750546 0x50c38382a780ce) (w 0x13c418382a30287 0xbbc02d814b06f6 0x148a151c1d9061e 0x1fa40e587c5045e)) (q (w 0x134a117c2870516 0x20ec0e5841508be 0xbbc41a822f0832 0xdfc07f8019050e) (w 0xa8c18e846704ea 0x16c0ec814b060e 0xcb435940ff85de 0xa7434582c30572)))) (q (q (q (w 0x13d207fc7c701fe 0x19e4350414b80b6 0x8be03681d98cd2 0x1bd2143c0730d29) (w 0x3fc27d428b84ce 0xa8e0e6882681ff 0xf7c0b8858d0d35 0x117c26d83eb0752)) (q (w 0x6ec16a848d0b5a 0x14a429a82250812 0x1f22158c0190a56 0xb240c4839d050e) (w 0x6418e877504ea 0x13ec1bb85750d92 0x1f2404381d8850f 0xddc3ba8287026e))) (q (q (w 0xc7436482750562 0xbbc02d82c906e6 0x9420ecc7c701fe 0x10242a082250086) (w 0xaf424481e708e2 0x1f24039808705ae 0x9d41648189073a 0x154a0c4c0190eea)) (q (w 0x8bc0c442878812 0xddc27881d9050e 0xc7402d82ef0562 0xb241b986c904ea) (w 0x40a0c4c0ff0f8e 0x14a429a852f04ce 0xcac22a83e08207 0x76612b82b90752)))))) (q (q (q (q (q (w 0x75c22b85ad0df1 0x102431a80190376 0x14140ec84f704ea 0x1c7408182a70aea) (w 0x13c41bd82c9011e 0x62402d82ef06f6 0x16a4151408f81fe 0xdec0dd824909e2)) (q (w 0x23c2a9854d050e 0x1aa2047c18905de 0x73a0ecc0190812 0x73e0ec8561081e) (w 0x1f14120883b07d5 0x1efc0e783ff0fd2 0x16b4242820109b6 0x1cc04382d7057a))) (q (q (w 0xea400c81030f92 0x1b2413a82c90caa 0x19541ce83b906fe 0x23c27d86c90592) (w 0x3fc3e3805b05de 0x4cc3d8405b8312 0x1ba2047c1a30342 0x6415d82bd04ea)) (q (w 0x29c037866881ff 0xe9c230858e8207 0x1afc05081688313 0x1bec12841cf826e) (w 0x76600c82250d2e 0x80614e82a10d65 0x13a42d3867f02b1 0x13aa117c4f30032)))) (q (q (q (w 0x6427442418032 0x6430984ea8493 0x112212bc37709e2 0x43c07f80f500c2) (w 0x10343c88865044a 0x95c0c980ff8c26 0xdcc14184f109ee 0x16c17783770aea)) (q (w 0x11c402181d884af 0x147c292840d0806 0x15d4278828304ae 0x13dc02d82ef06ee) (w 0x51c13741d98032 0x1c0c13a837b0aea 0xc0c18282ef0506 0x95e02d81d909ee))) (q (q (w 0xe9c22680610e15 0x1a5c13a84150422 0x1b3a137c01905de 0x11840c4866300f6) (w 0xa2a0c4c2110742 0x152c2a68335022e 0x9bc2a842878d2e 0xdfc0c48275050e)) (q (w 0xc740a383050c26 0x52c02d82ef0506 0x9be12b84f703b2 0xcd420185f500f1) (w 0x9bc29285210a46 0x6412b81d9028e 0x1e413a84ba828f 0x149429183350312))))) (q (q (q (q (w 0x1ecc112830f0396 0xc740a387c30aea 0xc1427b81d904ae 0x640a5805b05de) (w 0x51e00c857880f3 0x9a20c4c0190d29 0x1e602d80790592 0x1d2c40c81190bc1)) (q (w 0x1a9433185b30506 0x11b416a41398272 0x50a0ecc019044a 0x16c09c831d0506) (w 0x206a09cc14b00f2 0xdc40c41438c96 0x73c04b42578e96 0x2412b81bd037e))) (q (q (w 0xed41d282890206 0x4e40a58361063a 0x1f5a02dc05b00f2 0x1e602d86b30402) (w 0xb5a09cc01905b1 0x6416a414b8032 0x80600c82ac839f 0xaaa134c019055d)) (q (w 0x6416d426f8032 0x93600c824c850f 0x942125c0190495 0x642b642518032) (w 0xa2e00c857a8513 0x1aa2150c0190829 0x6427642a78032 0xab600c84028557)))) (q (q (q (w 0x652157c0190d45 0x6436941958032 0xafe00c876a8563 0x1cba168c0190af9) (w 0x642bf42d58032 0xb6600c843c85af 0x195a16dc01909b9 0x6441542e78032)) (q (w 0xbee00c862a85f3 0x138a17fc0190b61 0x643c743178032 0xcae00c85c48653) (w 0x1722196c0190ec9 0x6441b433b8032 0x64600c8190867b 0x1f8a1a9c01910b5))) (q (q (w 0x6443443578032 0x6600c858486d7 0xe4203cc65100f1 0x199c3e9836f905e) (w 0xf262048504875f 0x13f2100c47f0401 0x1fc17543cf83d6 0xb3c3a483c887a3)) (q (w 0x53c3a143e78fa6 0xf9c1668314829f 0xf9c16683b7095e 0x94c1c843b78a02) (w 0x2e41b8839084a7 0x81401243718122 0x8160368069004b 0x4e00d8013043d)))))))) (q (q (q (q (q (q (q (w 0xc0c17e86710db1 0xd1c2d9401b876a 0xed400d82c907b6 0x14041db83c90037) (w 0xc540f186ec876f 0x13ea1f3c3750fa6 0x11fc1f6c26904f6 0x93c2a143fb8936)) (q (w 0xff612682250a96 0x612200c7330629 0x7fc198440382a2 0x1db20ffc3450e6e) (w 0x1dfc082433180de 0x20fa204c0cf0106 0xcf220ac45f087e 0x31c0ca433d839a))) (q (q (w 0xa8e0dd82a2832b 0x106604b873f0d89 0x15609a8055034d 0x178a20dc2f70965) (w 0x10760b6816b0146 0x71a210c77d0209 0x46a211c74b108a 0x46e0e382fd0292)) (q (w 0x1a1a0a4c46b0499 0x19bc3a5816b01c2 0x972213c1370cd2 0x6740b642e185c2) (w 0x67603580771036 0xb1636b82c50859 0xa1a218c27b0311 0x103c27f443784f6)))) (q (q (q (w 0x10ee20685028873 0x1b1c24e80ad0855 0xc52056c327041a 0x1acc03c87d30dd6) (w 0xf6a106c37506e6 0xdd421c442b877e 0x1106245830a887b 0x1c62222c2cd0875)) (q (w 0xc143ae444785fa 0x113e20685248893 0xe52228c6490875 0xaa423c84c10bba) (w 0xaa627c843d04f6 0x13ec0e087110c31 0xf4c1d780e50552 0xfe41bb87230752))) (q (q (w 0xdcc1b383050972 0x10ec16484510792 0x70616084450a02 0x10ea154c43d09ed) (w 0x7041c983af876e 0xfbc12941c18872 0x17a41ed83c104a7 0x7041e482ef027a)) (q (w 0x1c4c3f083150872 0xb4c0e0843d0d66 0x4f621c837309ea 0x1f9c1ed83f1030d) (w 0x61c07f844e830f 0x7843e9808705de 0x1acc3f0806d00ca 0xe4c0e0843d0576))))) (q (q (q (q (w 0xf241ff837709e2 0x4f2032c43906e6 0xaec036843906ee 0x9d427c80650382) (w 0xf6a032c27b0726 0x94a07fc6c30fc2 0x17a433387d307aa 0xf241df83c10382)) (q (w 0x1b421e80ff027b 0xeba07fc1c10576 0x1a62032c43900ca 0xbf417283150476) (w 0x70421e83c90326 0x64e17e84fa830f 0x12ba11dc2fd07cd 0x94e3e98315077e))) (q (q (w 0x93c19181b30159 0x117c238849903a6 0x47c1cb84c9098a 0xc640468085033e) (w 0x4c06a884f03d6 0x150c2a58205020e 0x9404b84f10e72 0xddc07f83730722)) (q (w 0x4f41f883ef042a 0xd1c1ed83a90782 0x8ec12985b30622 0x10f41ff85e902e2) (w 0xf240e083cb0702 0x9d40328187076e 0x46400440138872 0xd1c1c7839e804b)))) (q (q (q (w 0xf240e08439104a 0x21621587d280cb 0xc6427d8225055d 0xbbc21c83b70026) (w 0x2b61e483a905fa 0x74c1cc86030be1 0x1234243845f0986 0x2b42a58225039e)) (q (w 0x10e41db801307fe 0xfc41d482fd05de 0x41c05c87390792 0xddc0b886670722) (w 0x194042842b07c2 0xf6c1e481c10872 0x4e21c83730382 0x19400985e71045))) (q (q (w 0x10ec1e481c10872 0x51c38640138552 0x21603d881e80cb 0x9a2056c27b0295) (w 0x51c22b40b984f6 0xdd427b40ff83aa 0x52e08b82e6827b 0xa9a0c3c11100c9)) (q (w 0x70613d81b38f1a 0x74e0b6874107c1 0xab211dc07b0825 0x100c1f0424f86b2) (w 0x129c156425387b6 0x101c0a386aa84d3 0x14409742a986be 0xfdc1df85be825f)))))) (q (q (q (q (q (w 0xf0412142af862a 0x55c19242d3812a 0xb9623982aa82af 0xc8e37887690681) (w 0xce2127c225049d 0x4cc04a86711092 0xa1e11282868267 0x147c28e832584f6)) (q (w 0xa0e14186728683 0xc5a1acc2e5091d 0xe460d5838f8026 0x8060f582010555) (w 0xd6a16dc3ab05b5 0x5e4299426984d2 0x5260a4838686b7 0x1c04084df0bf5))) (q (q (w 0x17e401c87a28103 0x86c1e340398346 0x4dc40e834f03c2 0x5841bb837b0262) (w 0x14ec09685368437 0xf7a1d7c5390a7a 0xede406828f0536 0x1d4205cc1eb0171)) (q (w 0x1e921e0c5bf0ece 0x16cc37783c7837e 0x20c41a28343012e 0xf1e18283c6868b) (w 0x9a1e4c0690bc5 0x153a013c0c1043a 0xc2428740c18406 0x80e28a850d0a22)))) (q (q (q (w 0x13e410085ef04dd 0x92423d84c3075e 0xdd4100c203039a 0xb0400981e5097e) (w 0x1ec030811f059a 0xddc1a38135076e 0xc8c40e83c900da 0x87609b81610262)) (q (w 0xf7c152838d0629 0x4c409b881d043a 0x4c100421d82c2 0xdd442b88310c32) (w 0x1b403081a30d06 0xdd41d742018582 0x130c21f80f30086 0x80c0e682490542))) (q (q (w 0x30c0cb83730bfa 0x9c31481070402 0x85400983dd0582 0x87404280910692) (w 0x47c1bb806d00f6 0x5840308135026e 0x9e1e4800302ca 0x68c01d831304b9)) (q (w 0x73431a83170352 0x9c03d80470026 0x1b41e48003036e 0xf041c4883a832f) (w 0x51c31a84b1062e 0xccc12f8013039a 0xec20080388403 0x11c098820104ba))))) (q (q (q (q (w 0x65c1f080dd004e 0x1840b2837d0406 0xc0b0811f026e 0xaaa01cc06d0792) (w 0x17ba06ec013039a 0x14041cb83990632 0x73412484c309f2 0xea41ef41978026)) (q (w 0x58408f82c1032e 0x13c401c813700da 0x1faa01cc37906fa 0x14ec3b0819788ee) (w 0x1d3a100c5570a96 0xd5c0f5847d0932 0x80c18485388407 0x153c0cb836a8407))) (q (q (w 0x65e10082030a7a 0x3061cc827b0181 0x11fc1b583570a71 0x123a101c0c1098e) (w 0x153c407836b08de 0x1d82101c2030a7a 0x155c2a585ef0da2 0x20c427f84f90406)) (q (w 0xf740e982c10752 0x13943ad41d387c2 0x1fac16084b107be 0x155c29d85ef0402) (w 0x21410d42018aaa 0x59406781050176 0x1fac28540bb8792 0x17d415381cd0176)))) (q (q (q (w 0x30404584c50982 0x74c19980130752 0x594013806d0072 0x4dc08f806102c2) (w 0xf7c16081968407 0x74c19982010406 0x9c01c816500da 0x47c09b806102c2)) (q (w 0x123a0cbc02709fe 0x157440787eb08d6 0x8040cb853d0a9e 0x1b401c81d30666) (w 0x1840b08165004e 0x1e9a0cbc11f026e 0x4c0e681470962 0x1464133841a8403))) (q (q (w 0x13dc08b82010a1e 0x3340d181a909fe 0x7fc1bd8085012e 0x1ec18f8003032e) (w 0x1b401c81d30666 0x5840b283c9004e 0x47c09b813100c2 0x10c05d850c832f)) (q (w 0x12c42f2824d0082 0x150c11287eb04ce 0xccc0cb85470a6e 0x4dc08f803903a6) (w 0x9c0b2816100c2 0x194430c403980da 0x21440e83b70686 0x4c409a87cb03fe))))))) (q (q (q (q (q (q (w 0x9c001816502c2 0x1b41a88245063e 0x2ee1e48039026e 0x2ec20480e50235) (w 0xd412283510456 0x1b403d80390bfa 0xc0988135026e 0xa42013c0270792)) (q (w 0x3340754035853e 0x2ee16688428073 0xd2c10982e1103d 0x15c00440cd8fea) (w 0x13dc1be804c8237 0x65e15a81b6826b 0x19a20dbc02702d9 0x15a010c021003e))) (q (q (w 0x1a4a0e9c05501c2 0x15402c81d31052 0xcbc3504055800e 0x5bc213878b09ae) (w 0x15609b800500aa 0x74e09b885302dd 0x7fe09b807f0519 0x7fc19883d70315)) (q (w 0x109c02a80a706fe 0xe8c0a8816f016a 0x4f4358813702d6 0x29e0e9842700aa) (w 0x109c05380a30d61 0x29e02a813702de 0x6fc3e4807b0dbd 0x54602a8137012a)))) (q (q (q (w 0x12b433287f90151 0x220a9c09302a6 0x54c42f86b10846 0x15409b806900da) (w 0x46a0a8c0a702a2 0x29c0a8825700d2 0x46e30e865c814f 0xa8422f858909fd)) (q (w 0x26431a832882a3 0xde408d806902de 0x30c01b84f706ea 0x13c400981a1033e) (w 0xabc2234037826a 0x69a08dc2fd0c92 0x96401d86590866 0x20c17e82e905d6))) (q (q (w 0x5a60db816882a7 0x6de02480690119 0x74e04f818302d1 0xe8202bc0570119) (w 0xddc09941ff876a 0x78e0f183ba8267 0x196a100c0051001 0xc0334203800a)) (q (w 0x47617b811c80cf 0x50210ac40f0545 0x7242674141800e 0x45620681148437) (w 0xe4205fc0bf06e1 0x101c1a9421d8392 0x6620580188457 0x1052122c1cd0869))))) (q (q (q (q (w 0x4c0eb42a3839a 0x65e00f8196854b 0xb6a0e8c1d103b5 0x6bc1b141db880a) (w 0xa0c08082ea835f 0xbcc0ee410185fa 0x121415f428385ea 0xad6153827b05de)) (q (w 0x6cc26080c10bdd 0x25e0e980968183 0x146a15fc1a9062d 0x3a433b42cd86b6) (w 0x1c8c32140e98766 0xfa415c42db8fa6 0xbce1be84f08573 0xc5a184c64907c1))) (q (q (w 0x5c42bb43138c66 0x95c0688818863f 0xcc640d86a08647 0xd2e18283030fb5) (w 0x189c16a43538ee6 0x39c009813504f6 0x68c296435781ca 0x4c21880731016)) (q (w 0x39409a83570632 0x1dcc17e82ef01be 0x4c08387a686af 0x73c24485f50aaa) (w 0xccc1ab82250dca 0xbbc1a985b3068e 0xbf427d827b0ee6 0x18f428043538ee6)))) (q (q (q (w 0xd6e07280e706af 0x1bf427c435386a6 0xc0c2d9821306a6 0xbf407280e70c7a) (w 0x72415a43538ee6 0xbf41ad801309f6 0x64c3b942b58ee6 0xd8e11281ce8327)) (q (w 0xe6408f819f09e9 0x4d41b184870986 0x624039878086c7 0x9ec1b1c01306c6) (w 0xea417780df0326 0xd4c072877307b6 0x37e27c835b056a 0x8443f980fb09b1))) (q (q (w 0x7bc0fa8253040a 0x1bf42d9820f03e6 0x24431e835301be 0xc1418180e501ce) (w 0x93206fc77305fa 0xc6436040e5844a 0xed434740fb83d6 0x7be063832c8327)) (q (w 0x14dc29c81c10a79 0x70432482ae8383 0x57c01141f3826a 0x1fd410782190012) (w 0x192418a808904e6 0x89c04281f3048e 0xf1c0098091006a 0x1ddc1b487450752)))))) (q (q (q (q (q (w 0x67c01381a3023e 0x8e0df83f901c6 0x46c37786490049 0xf1c1df80230106) (w 0x68c3bb83690e8a 0x8e0df83f901c6 0x6fc1fc80e30f55 0x15340968554804b)) (q (w 0x1f7a041c5470aba 0xe1c041411b86fa 0x4c1bf82470cf6 0xde43ef41f384be) (w 0xab426185f503e6 0x46c27881cd0492 0x67c08f835d0026 0x6fc1fc836901c6))) (q (q (w 0x8c2e58315078a 0x9601280950e8a 0x8c01280871005 0x38c0d18745012a) (w 0xb82011c1bf07f2 0x21c1ed864b10b2 0xdf4048830f0112 0xe14199802306f2)) (q (w 0x130c2fa80830222 0xfbc0098249055a 0x67c08f837d09e2 0xd7407181bf0346) (w 0x4d401182fd06f2 0x1b41084025848e 0xc0c14883c7004a 0xbf407181bf0eee)))) (q (q (q (w 0x8c18185bf0046 0x334118825c804b 0x1041f081c50426 0x4c2c482a302e2) (w 0x13c4088845f05fa 0x47c261808306fa 0xae401b82a10492 0x4d40488203006a)) (q (w 0xc0c17e85bf048e 0xdf432480130046 0x25401283c307ea 0x21e1e38379037e) (w 0xdf40438027006d 0x6fc04a80250786 0x37c01c4025848e 0x6fc1e380310c92))) (q (q (w 0x3e41eb81688063 0xc401f80eb01be 0xfd41bf80cb0346 0x6fc1e380950786) (w 0x18844024031804a 0x67c013837f014a 0x192c3fe40378eee 0x2143bb803706fe)) (q (w 0xc41f780e701c6 0x9401181bf0122 0xde32187148063 0x166408f83a90381) (w 0x10c403981a30342 0x14f42d980370a6e 0x6fc1e381350a72 0x6ca01cc2fd05de))))) (q (q (q (q (w 0xfe13d84310dee 0x240b78015043d 0xc4403b819b03ce 0x104238808d0496) (w 0x99c0e781d90912 0x104c2898363044a 0x9ec01f81cd010a 0xbbc0df818d0122)) (q (w 0x4c012803906f6 0xd0c1e386490752 0x2541e285b30062 0x5627c80230606) (w 0x57c0fb83450c95 0x1ddc04288610012 0x25400a8599033e 0x16cc01881bf0122))) (q (q (w 0xbf427d85010046 0xdc2d940158046 0xbf41e38031002a 0x199c3e640158046) (w 0x192406f83030b66 0x8c00a830106d2 0x50a00ac1bf078e 0x15407180090c7a)) (q (w 0x6fc00a881904ae 0x140018860802b 0x8d411c83548047 0xecc0a7842c8063) (w 0x7b4231403781d2 0x9f413b87b9005e 0xc2c12880310412 0x89407286970632)))) (q (q (q (w 0x122c15684a708e2 0x1a401e402f8556 0x5b201cc07f0063 0x6ec2ad403f89aa) (w 0x97400f803e810f 0x1941be86328123 0x4c1ba8247026a 0x85c42640a582e2)) (q (w 0xd3a065c00303be 0x1d7c065834d03a6 0x51402880008197 0xde41ba80ca8003) (w 0x154a028c039014a 0x542052c4370512 0x5c41238013026a 0x30415340cb85e6))) (q (q (w 0x6a401282428183 0x9612380a7067a 0x5e0488017007d 0x641f283dd0acd) (w 0x88400b825f070e 0x1cc19e80a5010e 0x3041d480250062 0x13c4065805109f2)) (q (w 0x12c4155848b0c66 0xa9c2608083028e 0xde4009813506fa 0x140412380a70072) (w 0xbc247014e 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,35363220289262872636243974),(8,1823996883291488266),(9,129),(10,139100771770541),(11,72543445315689237655380018),(13,1139547611231822045),(14,6899911046515666509959),(16,1094484123408851079),(17,127005942538375),(19,1121499123834839191),(20,14429921343),(23,316947410474814931345915494414),(24,113811735658631),(26,1103514964244193426),(27,1139547611231650008),(30,113809789468807),(38,1425471),(41,6368958884011645846577117779017768),(42,133603213631635),(43,846779544618819726),(45,1094496220117393614),(50,70372905386032),(51,1094492919501873291),(60,8486497688185728516296),(64,986401580642582675),(66,1139513522344231051),(71,8965964399368870363290),(75,9187320822455069933703),(83,133603213631566),(85,1819518574713471015),(86,12765664863547799822362),(91,623997044361407791257462661287),(92,103367400792108542871592982),(93,139104932765880),(94,1139531116342476954),(95,9298244502169805332649),(96,4908912642392955575482632607612978),(101,16107823289),(105,25390246441294180148142120),(110,3506223),(116,1139547611231649965),(120,11807033199945849487408),(125,108203325485551235315195983),(127,70372905418808),(128,76473708765677376149053594),(129,8966158069546815512711),(132,222104838873135),(134,13577348635934796931113),(137,118761685377159),(138,175929981124649),(140,972895730502393991),(142,562999986502459434),(147,972895726811078794),(149,968376736504209471),(150,13651108585133172252722),(151,34456525915544702910005271),(153,133606837543093),(154,639039),(156,1558296054712582170),(157,1099011912291958931),(158,1974350),(160,9334894775044343546003),(163,27717009470),(164,316946806196318514975489785870),(165,8121098295),(166,37480832969660159670714408),(168,1080934283474305071),(169,9335169525960714707083),(171,59822521210098784730594229708680224808),(173,16173719595),(180,1121499123901980838),(186,1842038771873669164),(189,233653469462570),(195,576522878871601199),(196,4722780864068645797914),(199,7261399777570449922909246547361830),(200,4722884429816101527578),(201,1139547611231617193),(202,576493191252271130),(203,126458401448087),(206,7932942225992777425031),(215,14020102025498824499245),(219,100617059254407),(225,1523773),(232,4722830383870988599310),(237,4612231017211466842174),(238,222656742391880),(241,139104530333909),(247,576493741612064794),(248,7674777890850203615367),(252,1040450275608486035),(254,120410416005259),(255,1139547611231699154),(256,8486470650642897944723),(262,1121528812863676616),(266,175930249977903),(269,175930450862136),(270,483376),(273,34759974995184208725999622),(276,972895731106586825),(277,563013732679778366),(279,69519949819178848744783919),(285,102816619389079),(288,8590393391),(290,4722636725238720970790),(292,28186771518),(294,1504246261309063182),(295,4722852921662482399274),(296,1504245711217672206),(298,37783101241499018867474458),(299,1094478076094898315),(300,990912328303599755),(301,13356005721448121065551),(308,576514633339748394),(311,1540279456911474710),(321,222657346494536),(323,1558295504352829466),(324,8389115952),(325,4722911482202137542712),(326,8966135553199758000274),(332,921139219441970303187357696050),(336,28992077886),(338,175926021685296),(339,27918336062),(340,563013732679532604),(341,28723642430),(342,28455206974),(344,100953275899619970961244239),(351,103912439267376),(354,76473745663672971351752855),(357,9187568539678377894089),(358,1116994974383554617),(360,4722884453456339779622),(361,1139547611030061237),(362,4722888963654916128830),(363,4464634545523806371902),(364,198094285300995605387404460046),(365,9335151512112028377300),(369,8929206034605582499975),(370,22482518078),(371,8120623152),(377,1695790),(380,563012081130389552),(381,576493741612089391),(383,563012081197498416),(384,9335169527061702738093),(388,136904768585912),(390,4722636731286102073370),(393,1080959576670978108),(395,70372905418800),(397,37783396502000237560561704),(399,118209782366265),(401,8965964399369407283372),(402,12765664862997775507482),(404,4722645732437975711782),(405,4722830383871055749134),(408,73450729886136926427529366),(411,36573880323514957748928556),(412,846779546229653676),(413,66528037232687),(416,856720401243530424248489656346),(421,1139547610560651485),(424,8929210537655454359691),(427,1139547610761625714),(428,38689426666822717974110270),(432,9335174031210079281335),(438,1121516718302814411),(439,76473745654669070766309552),(455,4161241136),(463,139102718132424),(466,1099011913835569335),(471,916148777569752264777151397938),(472,15053088161831360036940),(473,1139547611231649980),(478,1139544311555596466),(480,9335174029561080455375),(481,9335169527061367193780),(483,139101979762861),(487,126449676312647),(488,120960977551547),(492,66801232157986431163744398),(502,12618554794363857715222),(509,13245744092869982470166),(510,100953792421997814362005518),(520,213856219643910),(521,12282159242),(523,224853617901608),(524,9334894775044209459368),(526,6899911046515867697290),(527,3449191),(528,76169300311222052193616014),(530,3547451),(531,1094477526070411414),(532,1918673076490464280582),(535,218258695880776),(539,12765664862997775466522),(543,3547439),(544,1932094823784374298),(545,806229005225246854),(547,76473487301162951090225356),(548,1139547061408899277),(549,1974318),(550,3547447),(559,3547457),(562,118761216123083),(564,6899870507521614725254),(568,3481935),(569,3514703),(575,3514711),(578,3416411),(581,3514715),(584,69521315274641193637101768),(585,1504252308690165830),(586,3023207),(588,3481959),(594,76473708765688919074701484),(595,3481963),(598,103916131229862),(603,139104597278781),(608,3416435),(609,3449203),(624,113811735634063),(627,824257699399393415),(711,1094477525801844870),(712,1396182408629731366),(713,9298276039463032791218),(718,220455571390504),(719,842269349062525062),(720,6936818045462168944774),(729,16980353224),(732,3481903),(734,14429642890),(735,14228791503),(739,777500098112323837167787278395),(743,120409073827982),(744,102814740201606),(745,12550627462),(746,102816082477195),(747,113811198787734),(748,102816619585650),(749,986402131471908998),(751,1139547611231699122),(753,842273747645841542),(756,1139547611097399480),(757,1139547611231748312),(758,2941271),(764,8929070911221921120426),(765,986403780940742794),(768,851280946833744022),(773,842270998531358858),(777,16643465271),(781,8929066404872709161106),(788,1103514963975757970),(791,132505916866767),(794,16106528815),(796,9298276039463032750258),(800,118211393167510),(801,14564384972),(804,16711885004),(808,14832853192),(809,101717040849064),(810,9187577558973267247304),(812,1139544862251253964),(816,1135043461982617789),(817,136355885326525),(819,16174973137),(820,1094477526070509718),(823,1094477526070542490),(824,1974499),(826,4612231017210124419128),(831,126447528566823),(834,963886330949066886),(836,1094495120471548054),(839,136905573990569),(841,1094498968359362743),(843,4722780864068645937214),(846,133605831123122),(847,120409141239986),(848,73450729886136376067539078),(850,1099011914909311159),(851,102815746965565),(854,8486430115490425069607),(857,8486475169637500305608),(858,9187577558973267239112),(859,136903963369680),(861,73450729886136926427529384),(869,139104597409992),(870,1022417731935420554),(871,6936818041062713122950),(874,101167352135815),(876,9003105606939157643476),(877,73148092724472930144239754),(895,972895730300936330),(896,198465338834984),(909,1094477526137757862),(910,127008090284167),(916,9298280542513911234761),(920,842273746773524627),(926,15975159617400802197518),(933,1094478076094898330),(937,9187564044322335940742),(938,921139219441970303187357958226),(939,8929206035155875651785),(942,9335169527061703000269),(952,981904030141407378),(954,1121529913046163637),(962,1094498968963571890),(964,8929066404873044705419),(972,1121530462130905270),(975,117659959222411),(982,120409074057386),(986,995415378779332754),(987,1139527816330961034),(988,1630356947285434410),(990,1523775),(992,1491007),(996,1135009922515615898),(1000,4722776354421503148046),(1001,132505916866772),(1004,1094495120403939478),(1010,968376736503939206),(1013,202317723664463),(1014,1859630),(1015,1612351895497400358),(1016,9298194954321929101383),(1017,599232500292500697545736077446),(1019,100617260679306),(1020,1099011915244781735),(1027,76171477315259724081848489),(1029,1035947767908229147),(1034,1099011914909573335),(1038,9298280542513306992820),(1049,1892398),(1050,16644489273),(1052,76473745663672971553325268),(1059,13208386727914703872047),(1063,981897974504611855),(1070,1892464),(1072,1040432681274458250),(1075,113809789468811),(1077,1974335),(1078,118210050842687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2538589,get4 s2538589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2538589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x32c00b811f0da9 0x4c0a8401786ea 0x960b8801989e2 0x65200bc01709e9) (w 0xc40b58073023e 0x4c1be84f100d2 0x4d41be8025002e 0x45c10e4017848e)) (q (w 0x5e1ba8016804b 0xa3402e8059084d 0x1aca018c1370d26 0x11a40d340398452) (w 0x5bc05185d2807f 0x69c0b2842080a3 0x114067807b0b42 0x1761f1841300d2))) (q (q (w 0x178c0d386010341 0x13fa041c05d0ba2 0x4d4039837704aa 0x12404681bb05ee) (w 0x1742ea805d0106 0x17602687bd0f82 0xe6a041c2fd05d5 0x1044217812504f2)) (q (w 0xd940a684a90956 0x36c0578383010f 0xca4105802d001e 0xa8421f87ef01ee) (w 0xa9c26082ad0932 0xb618c8269046e 0xe141be811109e1 0x12c4365835d0123)))) (q (q (q (w 0xb0416b81470752 0xcd420582c7026a 0x140c27b837509fe 0x242052c4fd0592) (w 0x4f427f833506be 0x141420281470962 0x13f427b8135014a 0x13dc1bc82c90a06)) (q (w 0x2961bd804c8123 0xf3417881750761 0x31418d822b0516 0x434268825b049e) (w 0x129c0a384b106be 0x75a065c40b055a 0x11d41fc845f0352 0x10c0a4824d06ba))) (q (q (w 0x102c112811104ce 0x16f43ec8100819b 0x33427d815300fe 0x13fc27885030b66) (w 0x244052837b06e6 0x13ca066c2c9058e 0xb2428181030676 0x20d206dc37309fe)) (q (w 0x140433a81710046 0x20412c800901b6 0x190c16382c10ca2 0x24412382c90a06) (w 0x34a011c4f1014a 0x5f40bf82f104c6 0x19d40ed82ff049e 0x2061af81110816))))) (q (q (q (q (w 0xe943fc82b30cd1 0x15400482570cc2 0x2042808103026e 0x8c27d80cb09e6) (w 0x13c427f80cd0a0a 0xb0c160837b06e6 0x190c11982c90a06 0x8e05283210122)) (q (w 0x2172040c2850b8d 0x20428040cb8552 0x140c06583a90756 0xb1c32884f50592) (w 0x29401182a1084a 0x20601184f50362 0xb2408082850179 0x7bc41940bd858e))) (q (q (w 0x1cc01184f50356 0x2060408505017a 0x140c040840b10b9 0x1d418640818592) (w 0xdec27881110356 0x20427d802309ea 0x472011c85d0026 0x1faa03ac091018e)) (q (w 0x102c04881470962 0xb2428184ff066a 0x13ca040c02309fa 0x13d41bf81cb0256) (w 0x24412380810392 0x16cc3ae40818046 0x6b414b83ea8123 0x6bc1cb8123066e)))) (q (q (q (w 0x134426d84c3079a 0xeac0a3824905aa 0xc640488505080a 0x140c27e82330a02) (w 0x56c02940bd8392 0x10140d78179035a 0xe4c14583cd0162 0xb1c3218081017a)) (q (w 0x134415084250582 0x724202814709b6 0xb24281802309ea 0x13ec03a844a80a7) (w 0x141402983a9102a 0x20427a80bd063a 0xb2416386430046 0x5ac41a40538582))) (q (q (w 0x47c0b883a70566 0x72416082fb0516 0x13c41d480130352 0xd9c1bb82db07f2) (w 0x13d405e80530b66 0xc7432182c70582 0x20416485030046 0xacc19840538586)) (q (w 0xa2c41a81710d26 0xb6c1d48013009a 0xb042d9809106ee 0x8c18e8643058e) (w 0xb0c04082c90a06 0x201c35d407580a6 0xe5c08f831e8123 0x5c404885010632)))))) (q (q (q (q (q (w 0x134124828b0986 0x140c282840509fa 0x72c145409186ee 0x101404884f3106a) (w 0xcaa048c5030a0a 0xb0404840bd8086 0x1d402980810046 0x20d411740918592)) (q (w 0x13cc08f84f10396 0x140435283a306ee 0x101404883a90756 0x20402980750a0a) (w 0xb242818023063a 0x14e1ba805a8047 0x115c0dd810f03ad 0xddc278804d028e))) (q (q (w 0x1d62828503080a 0xc543e982810071 0x9c410640398c5e 0x20603a80230d6e) (w 0x1a2403680bf0309 0xf6c184805b0772 0x77c1a3872904e2 0x1d4011808100f2)) (q (w 0xb94249407586ea 0x1d61b9807480f3 0xdcc01c82fd00a5 0xba029c02300ea) (w 0x13c402680130086 0xbbc27e850106ee 0x16cc3ab84f709f6 0x8c3e982fd00a6)))) (q (q (q (w 0x784248408180ea 0x1d404083030c5e 0x78435940918046 0x1d404083030c5e) (w 0x36404340bf8046 0xbd4015811506aa 0x130c25381e903da 0x1e434b87d108be)) (q (w 0x9a41508249055a 0x1d52043c2250632 0x130c0f48283099a 0x92403c8697010e) (w 0xc6405f827510d6 0x97c009809109f6 0xc0c317831509ee 0xe0427e8081052a))) (q (q (w 0x1404011807507c6 0x13ca029c37300a6 0x7240e584f510da 0x1ec15f86ce80eb) (w 0x20600980030baa 0x4c15584730561 0x175c043c4f704ce 0x45c04085bd0046)) (q (w 0x24603a805309fe 0x13dc0f3826700f1 0x1fc27d837d057a 0x45c04085bd0122) (w 0x1d402984ff0046 0x2f427b40818026 0xaf4088801303f6 0x13f402984ff09e6))))) (q (q (q (q (w 0x61a048c0230e3a 0x13fc048819d02e2 0x13c4009807500a6 0x16f403b80090102) (w 0x13c0fc82008123 0xf4205ec1130012 0xcac27e40bf85fa 0x1402781f9018f)) (q (w 0x13fc27881110026 0x2f4279804100a6 0x2042de8091011a 0x24404681270046) (w 0x13ca048c5bd0046 0x11c04340bd818e 0xc5a023c07b0116 0x44403a80130d4e))) (q (q (w 0x13ea043c05309fe 0xb642828225017e 0x13fc133804305f2 0xca205fc07500a6) (w 0x13dc1bc84fd0136 0x21c061803b017e 0x1ec02387e509e6 0x13c408880910006)) (q (w 0x14c27f80230102 0x13fa011c01300ea 0x8c27a8053004a 0xdc1a585ea8047) (w 0x11e3c28500806f 0x140203ac2fd05d1 0x4c15540818b26 0x24602184f6810f)))) (q (q (q (w 0x140205fc0430d59 0xe4c09f40c78b1e 0x3361c982908197 0xa3a069c3b50a01) (w 0xe4c14940d98726 0x37e1ce850081b7 0x18a2072c01303a9 0x1a4c28040e78726)) (q (w 0x3de334850081d7 0x51a07cc1e30a01 0x4c15041018026 0x43600982488207) (w 0x1402089c0130559 0x1b6428041158d3a 0x4761c982ca8237 0x1402091c3610a01))) (q (q (w 0xe4c3c441258eea 0x4ae00982d0824f 0x140209bc5df0a01 0xe4c180413d8c72) (w 0x50e3528500827f 0x14020a2c71b0a01 0xe4c1e14147877a 0x5361c984a48293)) (q (w 0x140209dc13b0a01 0xe4c05b414f8766 0x5460098328816f 0x6420a9c0130655) (w 0x4c120415b8026 0x5f6350850082eb 0xb8a0bfc0130489 0xe4c3f941858726))))))) (q (q (q (q (q (q (w 0x19e0338500830f 0x14020c8c39306a1 0x4c0e8405b80b6 0x3c600980f0832b) (w 0x622047c08f0a01 0xe4c22441898026 0x6be3378500835b 0x111a0d8c3930db5)) (q (w 0xe4c2fc41b38726 0x19600980648377 0x14020e0c8390a01 0xb1428041c583fe) (w 0x6e00d8500839f 0x14020e8c0130435 0x4cc28041d38e96 0x75600983588267))) (q (q (w 0x2072053c0a70a01 0xe4c1d741d78726 0x76e213850083b3 0x14020efc3930c35) (w 0xe4c01a405580aa 0x860108500806b 0x1402074c0e90a01 0x4c18941e18646)) (q (w 0x3fe00980fe83c7 0xba0c9c1930a01 0x4c060402f8026 0xc428040c18726) (w 0xb6009802c8063 0x1e201cc0390a01 0x4c05e40798026 0xde01b85008027)))) (q (q (q (w 0x17417b8441010d 0x44c18c817a817b 0x79e265829882f7 0xddc278810f071d) (w 0xda417e83f90352 0x6fc0a441e98396 0x55c14c4149812a 0x167420b84cb0942)) (q (w 0xba0abc17302ee 0x14a427887b901de 0xfe4177837506ee 0x55c03280ff0352) (w 0x3541f183810a56 0x434261841f06d2 0x7a40e58113094e 0x26c085818e805f))) (q (q (w 0xe04032837709e2 0x72c086841f01aa 0xea41cb812102ae 0xe0401781bf07ea) (w 0x107c1b480d507c6 0xc640e5810d0986 0x6a407f402f8796 0xda409f8149059a)) (q (w 0x4fc01784fc827f 0x56a017c1cb02aa 0x55a09fc80b0356 0xe040e881790632) (w 0x40c22f80d507c6 0x72c08684c3083e 0xdcc0f4802f027e 0x6e00d80e8805f))))) (q (q (q (q (w 0xbc00d861301fd 0x5d4278401b8396 0xbc1ab861306ee 0x6e1b4801b0352) (w 0x612017c10f0439 0x64406d406f80de 0xc5206ac247014e 0x36e13f85bf07b2)) (q (w 0x3a612e84650461 0x195400cc8350031 0x4d414f826b06f2 0x9b41be829b048e) (w 0x4d400c413f8b7e 0x194c0e74019848e 0xc1c00c81370326 0xc740668375047a))) (q (q (w 0xdf414e825d01b6 0xadc18a808b06f2 0x6609f80590566 0x97418a82dd01d1) (w 0x117c31a80f08117 0x1dc41b6826f0902 0x13c41ba808b0582 0x12c00f837d04ba)) (q (w 0x6427c86850006 0x9d40308247026a 0x78a00cc13f00b2 0x70c123813506ea) (w 0xa7406c80a706fa 0x1b402c8247062a 0x138412e401f8032 0x1dc41bc81970bb6)))) (q (q (q (w 0x1b40348059003e 0x3540e1401f8032 0x91c09a81e30012 0x1b400f837d04da) (w 0x6602c801900d2 0x1cf200fc0cd00b5 0x12e0a88103017e 0x2540c0801d02d1)) (q (w 0x107202dc09700b3 0x22e3de804d0baa 0x25e19385ed0171 0x25a05fc4130115) (w 0x15243f8855b0632 0x17609a824700ba 0xc640f583fb064d 0x6bc02e854b0a86))) (q (q (w 0x2fc06780850f5a 0x8c05287bd026a 0x13404e809900c2 0x1ef42e9808b02ca) (w 0x3ea02ec08b00d2 0x4d419a87eb092a 0x140c27f84f909fa 0x1740b4814506ee)) (q (w 0x13401180a50f7a 0x22e11d87bc80bb 0x204bc5d30f79 0x4b412883950056) (w 0x72411283190f72 0x9ec09a81eb0396 0x121c23884a70986 0x4d411284370912)))))) (q (q (q (q (q (w 0x604b800b00e6 0x2e423c8485050d 0x4d4039827b0002 0x63de807f09f6) (w 0x22c00085d900a1 0x60e684f10f7a 0x4026837b09f9 0x602e802909f2)) (q (w 0x18c3984029836e 0x33c01480090f7a 0x178a015c04d0f7a 0x1740d381610baa) (w 0xa400087bd0056 0xa401f402b809a 0x174015816302be 0x1f0402680010f7a))) (q (q (w 0x40a014c0870003 0x51c0c5402b8002 0x407a403f826e 0x14600080f2809b) (w 0x57202ec0010549 0x407240878002 0x25e00081588117 0x40204ec0010511)) (q (w 0x408640a58002 0x2fe00081128173 0xe3a066c0010255 0x40a840d58002) (w 0x36e000818881b3 0x752032c00100c9 0x40f140e58002 0x3c600080fe81d3)))) (q (q (q (w 0xb2060c0010181 0x403c402d8002 0x12e000804a80f3 0x1ed2000c00102f5) (w 0x9b41e0401f803e 0x7f400c82ec81e7 0x14203ec22d00fa 0x2fa07ac10f0086)) (q (w 0x207dc7ef0932 0x19c409e4001805a 0x3fe08284f0805b 0x36006800f0199) (w 0x192007c17101e1 0x1962080c16d02e2 0x99c0724103847e 0x154c133807881cb))) (q (q (w 0x1e62b085410fe2 0x13c2051c0a309e1 0x3b402740498092 0x34607680d0809f) (w 0x13c2067c0cf09e1 0x3f42784045808a 0x416076837e81fb 0x13c2054c0ed0151)) (q (w 0x3b43a9410d824e 0x49e076813a8227 0x13c2095c0ed02f9 0x23c278412d8baa) (w 0x4d6076860a811f 0xce209dc0ed0281 0x3b40f0413d81da 0x3a607680e8827f))))) (q (q (q (q (w 0x79a076c59f09e1 0x506214859d0252 0xcfa0a3c38b07e5 0x42c09741498e02) (w 0x19404b8087036a 0x113405284570116 0x3cc1cf40a58056 0x1ad2085c2c9023a)) (q (w 0x71408d80190c82 0x46e06980f9063a 0x13da012c02509e9 0x13fa08ec3ed079e) (w 0x3e40e04025804a 0xfe05a803e81f3 0x13d2012c44b0049 0x43c06a402f805e))) (q (q (w 0x960178024816b 0x92017c05309f1 0x4c40124053831a 0x4c60de8024825f) (w 0x92063c0c70049 0x1ec012407f80fe 0x5460cd802480f7 0x920aac1990049)) (q (w 0x67c012407780ee 0x5660d1802482af 0x920adc1a50049 0x69c012415d8342) (w 0x5862ec802482bf 0x92067c0cf0049 0x3ac01241638ba6 0x3de07b802481d7)))) (q (q (q (w 0x92091c1230049 0x4340124125824a 0x5de3988024821b 0x9200ec01d0049) (w 0x51401241438286 0x49e0938024828b 0x92095c12b0049 0x23c012412d825a)) (q (w 0x5ee3e48024811f 0x9209ac1350049 0x674012417d8376 0x4ee09d80248303) (w 0x92042c0850049 0x74c012413d827a 0x4ce0998024830b 0x920c4c3c70049))) (q (q (w 0x5a401240a7814e 0x9e013802482d3 0x9202bc0570049 0x77c012418b83b6) (w 0x63e34f8024831b 0x9202ac0550049 0x5401240218042 0x4fe09f8024802b)) (q (w 0x92018c0310049 0x1eb4012406780ce 0x3b607680248323 0x9202cc0590049) (w 0x16c01241938bc6 0x65e2e7802480b7 0x292012c4190049 0xb7c0a7405380a6)))))))) (q (q (q (q (q (q (w 0x2dc0b440a582aa 0x6660d48158816f 0x2320cdc79f0259 0x14120cec0690092) (w 0x40c175419f813a 0x40e17e844b07e6 0x40c09b80a50389 0x140a052c7ed01a6)) (q (w 0x40e27984ff0296 0x45c02e41378896 0x17c27f815d0352 0x117c08685fb0362) (w 0x23a02fc0230056 0x9bc160868f0f32 0x37c024819700c2 0x13e42fd80c704ea))) (q (q (w 0x8c0cd408f8046 0x294047817a818f 0xc7409b805f024a 0xbcc014847f018e) (w 0x39427e405f8896 0x17c27d84f709fe 0x112c01184f905e6 0x13dc19284fa80bf)) (q (w 0x13e4047c0290916 0x17c03f82f300e6 0x2f403c40a58046 0x3e427c84f709f6) (w 0xc7417980a50896 0x17c039807f026e 0x28c004405f8046 0x81c111853680f3)))) (q (q (q (w 0x16cc056813901b6 0x28e014848b05de 0x29609781550299 0x3b404680fd02ed) (w 0x17c0ce80cf0826 0x35205ec15f015b 0x59407f81070332 0x2f40c9812d008a)) (q (w 0x11602f819d015a 0x1dc03c81510fed 0x2b602f804500f6 0x12407f81070201) (w 0x1e4056816300d2 0x17c022807b00ee 0x19fc04b40459066 0x4840b980968093))) (q (q (w 0x600080cc80bf 0x65405780c50291 0x16e4028407982a6 0x25e0208051817e) (w 0xb9c03280b10281 0x211c261800d01de 0x406280b9083e 0xac226809b00be)) (q (w 0x21c0948010801b 0x42403c81790b22 0x17c006804d0222 0x324015844d087e) (w 0x107c423820b0002 0x604d80cd0172 0x360c180a102d1 0xb4a008c01d02d9))))) (q (q (q (q (w 0x12dc045401d8262 0x4640b880350b66 0x190c0c380110576 0x24c0eb4011802a) (w 0xd60b481130152 0x5409e812f0299 0x114027844280bf 0x15c061809680f3)) (q (w 0x34202bc1a902b2 0x4d40c680cb012a 0x11403c8134810f 0x15e02b80d480f3) (w 0x22e282821509fd 0x112037c06f002d 0x160028003010e 0x202bc10f00ad))) (q (q (w 0x632000c4fd0632 0x232043c0870066 0x43c009404f809e 0x1c4043808c8027) (w 0x1e2038c0450046 0xdba03cc071000e 0x17a41a480b30cce 0x60c08281690176)) (q (w 0x3a2006c045001a 0x17e02f80878352 0x39c14d81470629 0x1d603a82fd0366) (w 0x2560ac81a90169 0x474030808d0066 0x6b41b9807509f2 0x34014847f00be)))) (q (q (q (w 0x56a006c045010a 0x104061808d004e 0x5a404c804d01b2 0x19421f81a902e2) (w 0x272014c02b01d2 0x34019c505021e 0x11403c80230012 0x1c031804e801b)) (q (w 0x1e0228079001a 0x112006c83502e9 0x362011c07100ae 0x18d40af80990186) (w 0x60c1ba802702d2 0x4ec004808510ce 0x18d40144027808a 0x1060b881748053))) (q (q (w 0x9c0148373006a 0x21c0a64027808a 0x24042809306ea 0x9c02280150276) (w 0x67a011c0070046 0xa61ba80278c6a 0x1e02280070046 0x34404a4005800a)) (q (w 0xc0028033002a 0x58c001c045000e 0x1e05b816a800b 0xfe438e80a3109d) (w 0x38c324804b00a2 0x4f40ab81890186 0x2c06580e90352 0x1cc31a8163003a)))))) (q (q (q (q (q (w 0x114001807f00ee 0xaf40fa820c8047 0xd0201ac06b0592 0x2401a84f90002) (w 0x122c1f1802306e6 0x1ec03f807701ba 0x6022800300e6 0x4045808f005d)) (q (w 0x1fc039802b08be 0x58a000c003008a 0x4001801500b6 0x1ec43080068047) (w 0x1a4020800300ee 0x1e022800302c6 0x152a017c0fb0a89 0x764017832501f6))) (q (q (w 0x75c04c811f0666 0x5c40b4818102d6 0x2e40ba848b0986 0x1cc02c806901ba) (w 0x1c002837300fe 0x11400180010046 0x1e00680448003 0x2940b7400d8002)) (q (w 0xeb42a84023802a 0x99413080a303ba 0xff406b83f70156 0x10c07a83a9009a) (w 0x59c08f81d90182 0x5d402e81710352 0x130c00884f9021e 0x2e4239845f087e)))) (q (q (q (w 0xdcc0d680dd0056 0x1a4012809f0046 0x5406880050016 0x1dc03d8073001a) (w 0xc000804500fe 0x792000c0450066 0x6243db823103e2 0x1ec022813d02fa)) (q (w 0x1dc065800100fe 0x22407980870006 0x114000837902c6 0x2005c01d0006) (w 0x5c004400d86ea 0xde4085800d0016 0xc03f807700f6 0x12005c1030002))) (q (q (w 0x1fc006800b00de 0x112001c0010006 0x41ba8003004e 0x3dc273812a8003) (w 0x190c159802d0312 0x7c33380390d6e 0x4cc0758047022a 0x11402a83730ce2)) (q (w 0x62a001c00102c2 0x16000807f0826 0x13f40dc809b00a5 0x53a005c0f10a0a) (w 0xdc16785b3010e 0x9c0008045020a 0x244009400d808a 0x36022800d06e6))))) (q (q (q (q (w 0x6c09e811f0091 0x46015844d008a 0x512003c00d000d 0x1b3401f400d801e) (w 0x4d407b816b00ee 0x584022806700da 0x32007c001000e 0x198c175400d865e)) (q (w 0x140c8818f0076 0x50c018812300fe 0x5841b9800f063a 0x1bfa009c001000e) (w 0x840a1808107ae 0x5ac03b80090d9a 0x19c036813501ee 0x5e0008161008a))) (q (q (w 0x140c8803b0105 0x16000816100fe 0x6a4002800d0061 0x540078105027e) (w 0x160228001000e 0x71c0bf80990959 0x30c07081a90c6a 0x40b08191031e)) (q (w 0x21c0c2400d808a 0x3da007c0450002 0x1ec03b84130d9a 0x5c0068031001e) (w 0x160038001000a 0x4cc018807f02f5 0x58400180130ce2 0xe0028001000e)))) (q (q (w 0xf4004400586f2 0x6408d807f00fa 0x11406981c5024e 0xa40008375063a) (w 0x1e00280450006 0xc12380a70206 0x6a400840098002 0x1c41a800901e2)) (q (w 0x40018247014e 0x91c05384f3000a 0x112004c0010006 0x1400388350016) (w 0x40018247014e 0x91c05384f30012 0x10006 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h55 h59 h61 h76 h79 h80 h95 h111 h112 h117 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3895 u12 12) u72 72) u76 76)
  have u14 := (R (R (R Z3918 u12 12) u76 76) u78 78)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u32 := (R (R (R Z3925 u12 12) u76 76) u96 96)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u53 := (R (R (R Z3935 u12 12) u76 76) u117 117)
  have good : Claims4 f s2538589 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1795 u97 97),(R u63 Z3246 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z663,Z2093,Z3724,Z663⟩,⟨(R u119 Z1171 119),Z2363,(R (R Z3937 u12 12) u76 76),(R u119 Z1171 119)⟩,⟨Z1424,Z2859,Z1424,Z1424⟩⟩,⟨⟨(R u65 Z130 65),Z1852,Z3335,(R u65 Z130 65)⟩,⟨Z952,(R u98 Z2154 98),Z3800,Z952⟩,⟨Z1239,Z2594,Z4044,Z1239⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z300,(R u98 Z1943 98),Z3553,Z300⟩,⟨Z1021,Z2223,Z3835,Z1021⟩,⟨(R Z1286 u81 81),Z2678,Z4113,(R Z1286 u81 81)⟩,⟨(R (R Z1547 u78 78) u96 96),Z3004,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨Z512,(R u8 Z2015 8),Z3620,Z512⟩,⟨(R u82 Z1107 82),Z2311,Z3879,(R u82 Z1107 82)⟩,⟨Z1370,(R u53 Z2757 53),Z4164,Z1370⟩,⟨(R u98 Z1736 98),(R (R Z3122 u123 123) u128 128),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u34 Z1800 34),(R u63 (R u32 Z3268 32) 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2106,Z3738,(R u80 (R u79 Z752 79) 80)⟩,⟨(R u32 Z1184 32),(R u63 Z2394 63),Z4018,(R u32 Z1184 32)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z2884 u55 55),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z1880,Z3488,(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R Z966 u81 81),(R Z2191 u59 59),Z3810,(R Z966 u81 81)⟩,⟨Z1251,Z2623,Z4053,Z1251⟩,⟨Z1500,Z2965,Z1500,Z1500⟩⟩,⟨⟨(R u79 Z343 79),Z1969,Z3575,(R u79 Z343 79)⟩,⟨(R u53 Z1039 53),(R u112 Z2255 112),Z3841,(R u53 Z1039 53)⟩,⟨(R u82 Z1316 82),Z2691,Z4123,(R u82 Z1316 82)⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z3017 u114 114),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩⟩,⟨⟨(R u79 Z555 79),(R u112 Z2039 112),Z3641,(R u79 Z555 79)⟩,⟨(R u82 Z1120 82),(R (R Z2325 u111 111) u125 125),Z3883,(R u82 Z1120 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2794,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1752,(R Z3199 u61 61),Z1752,Z1752⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 Z1827 98),Z3317,(R u1 Z103 1)⟩,⟨(R u82 Z906 82),(R Z2115 u97 97),Z3763,(R u82 Z906 82)⟩,⟨(R u32 Z1191 32),(R u112 (R u80 Z2476 80) 112),Z4028,(R u32 Z1191 32)⟩,⟨(R Z1470 u61 61),(R Z2911 u128 128),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1903 u97 97) u117 117),Z3496,(R u65 Z225 65)⟩,⟨(R u18 Z985 18),Z2198,Z3826,(R u18 Z985 18)⟩,⟨Z1262,(R Z2644 u123 123),Z4062,Z1262⟩,⟨(R u14 Z1510 14),Z2978,(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1984 u55 55),Z3591,(R u1 Z420 1)⟩,⟨(R (R Z1072 u81 81) u117 117),(R Z2273 u76 76),Z3858,(R (R Z1072 u81 81) u117 117)⟩,⟨(R u82 Z1329 82),(R Z2697 u114 114),Z4131,(R u82 Z1329 82)⟩,⟨(R u63 Z1571 63),(R Z3096 u59 59),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R Z562 u76 76),(R u112 Z2054 112),Z3684,(R Z562 u76 76)⟩,⟨(R Z1151 u55 55),Z2335,(R (R Z3922 u12 12) u76 76),(R Z1151 u55 55)⟩,⟨Z1394,(R (R Z2804 u114 114) u117 117),Z1394,Z1394⟩,⟨Z1779,Z3222,Z1779,Z1779⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1838 98),Z3325,(R u65 Z126 65)⟩,⟨Z917,(R u34 Z2125 34),Z3789,Z917⟩,⟨(R (R Z1229 u72 72) u96 96),(R u53 Z2499 53),Z4033,(R (R Z1229 u72 72) u96 96)⟩,⟨Z1479,(R (R Z2935 u59 59) u61 61),Z1479,Z1479⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1917 34),Z3539,(R u65 Z238 65)⟩,⟨(R u82 Z1007 82),(R (R Z2217 u111 111) u123 123),Z3830,(R u82 Z1007 82)⟩,⟨Z1277,Z2656,Z4104,Z1277⟩,⟨(R u32 Z1515 32),Z2995,(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨(R u65 Z447 65),Z1997,Z3615,(R u65 Z447 65)⟩,⟨(R u18 Z1083 18),(R Z2300 u61 61),Z3868,(R u18 Z1083 18)⟩,⟨(R Z1363 u59 59),(R (R (R u53 Z2724 53) u55 55) u61 61),Z4156,(R Z1363 u59 59)⟩,⟨(R u32 (R Z1631 u16 16) 32),Z3117,(R u32 (R Z1631 u16 16) 32),(R u32 (R Z1631 u16 16) 32)⟩⟩,⟨⟨(R u79 Z657 79),Z2074,Z3718,(R u79 Z657 79)⟩,⟨(R u119 Z1162 119),(R u112 Z2356 112),(R (R Z3929 u12 12) u76 76),(R u119 Z1162 119)⟩,⟨(R u32 Z1401 32),(R u127 (R u119 Z2849 119) 127),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z1789,(R (R Z3227 u125 125) u128 128),Z1789,Z1789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1796 u97 97),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u65 Z24 65)⟩,⟨Z664,Z2097,Z3733,Z664⟩,⟨(R u119 Z1174 119),(R u112 Z2367 112),(R (R Z3938 u12 12) u76 76),(R u119 Z1174 119)⟩,⟨Z1429,Z2872,Z1429,Z1429⟩⟩,⟨⟨Z139,Z1854,Z3337,Z139⟩,⟨Z960,(R u98 Z2157 98),Z3801,Z960⟩,⟨Z1242,(R (R Z2615 u55 55) u59 59),Z4046,Z1242⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u8 Z310 8),(R u98 Z1948 98),Z3559,(R u8 Z310 8)⟩,⟨Z1023,(R u112 Z2250 112),Z3837,Z1023⟩,⟨(R u18 Z1290 18),Z2681,Z4114,(R u18 Z1290 18)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z3013 u114 114),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩⟩,⟨⟨(R u79 Z550 79),Z2017,Z3632,(R u79 Z550 79)⟩,⟨(R u82 Z1109 82),Z2320,Z3880,(R u82 Z1109 82)⟩,⟨Z1375,(R u53 Z2762 53),Z4165,Z1375⟩,⟨(R u98 Z1739 98),Z3177,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨Z88,(R u34 Z1802 34),(R u63 Z3269 63),Z88⟩,⟨(R u80 (R u79 Z755 79) 80),Z2109,Z3739,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u32 Z1187 32),(R u63 Z2396 63),Z4022,(R u32 Z1187 32)⟩,⟨(R (R Z1446 u76 76) u96 96),(R u119 Z2888 119),(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u1 Z206 1),Z1887,Z3489,(R u1 Z206 1)⟩,⟨(R u18 Z972 18),(R Z2193 u59 59),Z3813,(R u18 Z972 18)⟩,⟨(R Z1256 u17 17),(R u119 Z2626 119),Z4055,(R Z1256 u17 17)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z2966,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1979 u55 55),Z3577,(R u79 Z344 79)⟩,⟨Z1051,Z2257,Z3847,Z1051⟩,⟨(R u82 Z1319 82),Z2693,Z4127,(R u82 Z1319 82)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z3071,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩⟩,⟨⟨(R u79 Z556 79),(R u112 Z2042 112),Z3680,(R u79 Z556 79)⟩,⟨Z1126,(R (R Z2326 u111 111) u125 125),Z3884,Z1126⟩,⟨(R (R Z1390 u95 95) u123 123),Z2799,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1763,(R Z3200 u61 61),Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1828 98),Z3318,(R u65 Z115 65)⟩,⟨(R u82 Z907 82),(R Z2116 u97 97),Z3774,(R u82 Z907 82)⟩,⟨(R u8 Z1192 8),(R u112 (R u80 Z2479 80) 112),Z4030,(R u8 Z1192 8)⟩,⟨(R Z1471 u61 61),Z2912,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R u65 Z232 65),Z1905,Z3528,(R u65 Z232 65)⟩,⟨(R u82 Z997 82),Z2200,Z3827,(R u82 Z997 82)⟩,⟨Z1268,Z2647,Z4063,Z1268⟩,⟨(R u32 (R u14 Z1512 14) 32),(R Z2991 u50 50),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩⟩,⟨⟨(R u1 Z423 1),Z1985,Z3595,(R u1 Z423 1)⟩,⟨(R (R Z1075 u81 81) u117 117),Z2276,Z3860,(R (R Z1075 u81 81) u117 117)⟩,⟨(R u82 Z1332 82),(R Z2699 u114 114),Z4132,(R u82 Z1332 82)⟩,⟨(R u32 (R Z1627 u16 16) 32),Z3111,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩⟩,⟨⟨Z618,(R Z2060 u72 72),Z3686,Z618⟩,⟨(R Z1153 u55 55),(R u14 Z2336 14),(R (R Z3923 u12 12) u76 76),(R Z1153 u55 55)⟩,⟨(R u32 Z1395 32),(R u127 (R u119 Z2837 119) 127),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z1780,(R (R Z3224 u125 125) u128 128),Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1839 98),Z3328,(R u65 Z127 65)⟩,⟨Z935,(R u98 Z2145 98),Z3791,Z935⟩,⟨(R (R Z1232 u72 72) u96 96),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4034,(R (R Z1232 u72 72) u96 96)⟩,⟨Z1490,(R (R Z2938 u59 59) u61 61),Z1490,Z1490⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1932 98),Z3540,(R u65 Z239 65)⟩,⟨(R u82 Z1009 82),(R (R Z2219 u111 111) u123 123),Z3831,(R u82 Z1009 82)⟩,⟨Z1280,Z2664,Z4108,Z1280⟩,⟨(R u32 (R u14 Z1516 14) 32),Z2997,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩⟩,⟨⟨(R u65 Z449 65),(R u119 Z2003 119),Z3616,(R u65 Z449 65)⟩,⟨(R u18 Z1089 18),(R Z2302 u61 61),Z3873,(R u18 Z1089 18)⟩,⟨(R Z1364 u59 59),(R (R (R u53 Z2726 53) u55 55) u61 61),Z4157,(R Z1364 u59 59)⟩,⟨(R u32 (R Z1632 u16 16) 32),(R (R Z3118 u123 123) u128 128),(R u32 (R Z1632 u16 16) 32),(R u32 (R Z1632 u16 16) 32)⟩⟩,⟨⟨(R u79 Z658 79),Z2076,Z3719,(R u79 Z658 79)⟩,⟨(R u119 Z1165 119),(R u112 Z2357 112),(R (R Z3930 u12 12) u76 76),(R u119 Z1165 119)⟩,⟨Z1403,(R u127 (R u119 Z2850 119) 127),Z1403,Z1403⟩,⟨Z1790,(R Z3229 u128 128),Z1790,Z1790⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1798 u97 97),(R u63 Z3265 63),(R u65 Z25 65)⟩,⟨(R Z669 u78 78),Z2102,Z3735,(R Z669 u78 78)⟩,⟨(R Z1176 u95 95),(R u112 Z2369 112),(R (R Z3939 u12 12) u76 76),(R Z1176 u95 95)⟩,⟨(R (R Z1441 u76 76) u96 96),(R Z2881 u55 55),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u53 Z1866 53),Z3339,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨Z961,(R u98 Z2160 98),Z3803,Z961⟩,⟨Z1245,(R (R Z2616 u55 55) u59 59),Z4048,Z1245⟩,⟨(R Z1498 u125 125),(R (R Z2961 u123 123) u125 125),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨(R u79 Z340 79),Z1955,Z3572,(R u79 Z340 79)⟩,⟨(R u53 Z1027 53),Z2252,Z3839,(R u53 Z1027 53)⟩,⟨(R u18 Z1297 18),Z2682,Z4118,(R u18 Z1297 18)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z3015 u114 114),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩⟩,⟨⟨(R u79 Z551 79),(R u8 Z2018 8),Z3635,(R u79 Z551 79)⟩,⟨(R u82 Z1113 82),(R (R Z2323 u111 111) u125 125),Z3881,(R u82 Z1113 82)⟩,⟨Z1381,(R Z2779 u50 50),Z4166,Z1381⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3195,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u34 Z1811 34),(R u63 (R u32 Z3271 32) 63),(R u1 Z100 1)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z2112 u97 97),Z3741,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1189,(R u63 Z2399 63),Z4023,Z1189⟩,⟨Z1447,(R u119 Z2891 119),Z1447,Z1447⟩⟩,⟨⟨(R u1 Z207 1),Z1893,Z3493,(R u1 Z207 1)⟩,⟨(R u18 Z974 18),(R Z2195 u59 59),Z3817,(R u18 Z974 18)⟩,⟨(R Z1259 u17 17),(R u119 Z2632 119),Z4059,(R Z1259 u17 17)⟩,⟨(R u32 Z1504 32),Z2968,(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1982 u55 55),Z3579,(R u79 Z346 79)⟩,⟨Z1057,(R u112 Z2261 112),Z3848,Z1057⟩,⟨(R u82 Z1323 82),(R Z2694 u114 114),Z4129,(R u82 Z1323 82)⟩,⟨(R u63 (R u32 Z1562 32) 63),(R Z3092 u59 59),(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩⟩,⟨⟨(R u79 Z557 79),(R u112 Z2045 112),Z3682,(R u79 Z557 79)⟩,⟨Z1129,(R (R Z2328 u111 111) u125 125),Z3885,Z1129⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2800 u114 114) u117 117),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1765,(R Z3201 u61 61),Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1836 98),Z3323,(R u65 Z117 65)⟩,⟨(R u82 Z910 82),Z2117,Z3784,(R u82 Z910 82)⟩,⟨(R u32 (R u8 Z1199 8) 32),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4031,(R u32 (R u8 Z1199 8) 32)⟩,⟨(R Z1473 u61 61),(R (R Z2933 u59 59) u61 61),(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1906 34),Z3536,(R u65 Z233 65)⟩,⟨(R u82 Z998 82),Z2205,Z3828,(R u82 Z998 82)⟩,⟨Z1273,Z2652,Z4064,Z1273⟩,⟨(R u32 Z1513 32),Z2992,(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨(R u65 Z443 65),(R u119 Z1987 119),Z3596,(R u65 Z443 65)⟩,⟨Z1076,(R Z2297 u61 61),Z3861,Z1076⟩,⟨Z1341,(R (R (R u53 Z2721 53) u55 55) u61 61),Z4154,Z1341⟩,⟨(R u32 (R Z1629 u16 16) 32),Z3112,(R u32 (R Z1629 u16 16) 32),(R u32 (R Z1629 u16 16) 32)⟩⟩,⟨⟨(R u14 Z628 14),Z2064,Z3688,(R u14 Z628 14)⟩,⟨(R Z1154 u55 55),(R u14 Z2338 14),(R (R Z3924 u12 12) u76 76),(R Z1154 u55 55)⟩,⟨Z1398,(R u127 (R u119 Z2840 119) 127),Z1398,Z1398⟩,⟨Z1781,(R (R Z3225 u125 125) u128 128),Z1781,Z1781⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1840 98),Z3331,(R u65 Z128 65)⟩,⟨Z948,(R u98 Z2148 98),Z3794,Z948⟩,⟨(R (R Z1233 u72 72) u96 96),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z4038,(R (R Z1233 u72 72) u96 96)⟩,⟨(R Z1494 u95 95),Z2948,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R u98 Z1936 98),Z3542,(R u14 (R u8 Z261 8) 14)⟩,⟨(R u82 Z1010 82),(R (R Z2221 u111 111) u123 123),Z3832,(R u82 Z1010 82)⟩,⟨(R Z1282 u81 81),Z2665,Z4111,(R Z1282 u81 81)⟩,⟨Z1533,Z2998,Z1533,Z1533⟩⟩,⟨⟨(R u65 Z450 65),(R Z2006 u111 111),Z3617,(R u65 Z450 65)⟩,⟨Z1100,Z2307,Z3874,Z1100⟩,⟨(R Z1366 u59 59),Z2753,Z4162,(R Z1366 u59 59)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3119 u123 123) u128 128),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u79 Z659 79),Z2083,Z3721,(R u79 Z659 79)⟩,⟨Z1167,(R u112 Z2358 112),(R (R Z3934 u12 12) u76 76),Z1167⟩,⟨(R u32 Z1407 32),(R u127 (R u119 Z2852 119) 127),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z1792,(R u63 Z3235 63),Z1792,Z1792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1799,(R u63 Z3266 63),(R u65 Z28 65)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2103,Z3737,(R u80 (R u79 Z751 79) 80)⟩,⟨Z1182,(R Z2380 u78 78),Z4017,Z1182⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z2883 u55 55),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z1867,Z3341,(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨Z963,Z2177,Z3806,Z963⟩,⟨Z1248,(R (R Z2620 u55 55) u59 59),Z4049,Z1248⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z341 79),Z1958,Z3574,(R u79 Z341 79)⟩,⟨(R u53 Z1038 53),(R u112 Z2254 112),Z3840,(R u53 Z1038 53)⟩,⟨(R u18 Z1303 18),Z2690,Z4120,(R u18 Z1303 18)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z3016 u114 114),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩⟩,⟨⟨Z554,(R u8 Z2021 8),Z3639,Z554⟩,⟨(R u82 Z1115 82),(R Z2324 u111 111),Z3882,(R u82 Z1115 82)⟩,⟨(R Z1388 u95 95),Z2793,Z4167,(R Z1388 u95 95)⟩,⟨Z1746,(R Z3198 u61 61),Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1826 98),(R u63 (R u32 Z3273 32) 63),(R u1 Z101 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2114 u97 97),Z3756,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u32 (R u8 Z1190 8) 32),(R u112 (R u80 Z2474 80) 112),Z4024,(R u32 (R u8 Z1190 8) 32)⟩,⟨(R Z1469 u61 61),Z2897,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1901 u97 97) u117 117),Z3495,(R u1 Z211 1)⟩,⟨(R u18 Z983 18),(R Z2196 u59 59),Z3823,(R u18 Z983 18)⟩,⟨(R Z1260 u17 17),(R u119 Z2633 119),Z4061,(R Z1260 u17 17)⟩,⟨Z1509,Z2969,Z1509,Z1509⟩⟩,⟨⟨(R Z349 u72 72),(R Z1983 u55 55),Z3589,(R Z349 u72 72)⟩,⟨Z1063,(R u112 Z2266 112),Z3854,Z1063⟩,⟨(R u82 Z1325 82),(R Z2696 u114 114),Z4130,(R u82 Z1325 82)⟩,⟨(R u63 Z1568 63),(R Z3094 u59 59),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨Z558,(R u112 Z2051 112),Z3683,Z558⟩,⟨Z1132,Z2329,Z3886,Z1132⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2802 u114 114) u117 117),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1777,Z3220,Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1837 98),Z3324,(R u65 Z125 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2122 34),Z3787,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 (R u8 Z1202 8) 32),Z2488,Z4032,(R u32 (R u8 Z1202 8) 32)⟩,⟨Z1478,(R (R Z2934 u59 59) u61 61),Z1478,Z1478⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1911 34),Z3538,(R u65 Z237 65)⟩,⟨(R u82 Z1000 82),Z2211,Z3829,(R u82 Z1000 82)⟩,⟨Z1274,Z2655,Z4103,Z1274⟩,⟨(R u32 (R u14 Z1514 14) 32),Z2994,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩⟩,⟨⟨(R u65 Z446 65),(R u119 Z1990 119),Z3614,(R u65 Z446 65)⟩,⟨(R u18 Z1081 18),(R Z2299 u61 61),Z3866,(R u18 Z1081 18)⟩,⟨Z1343,(R (R (R u53 Z2722 53) u55 55) u61 61),Z4155,Z1343⟩,⟨(R u32 (R Z1630 u16 16) 32),Z3113,(R u32 (R Z1630 u16 16) 32),(R u32 (R Z1630 u16 16) 32)⟩⟩,⟨⟨(R u79 Z656 79),Z2070,Z3716,(R u79 Z656 79)⟩,⟨(R Z1155 u55 55),(R u14 Z2339 14),(R (R Z3928 u12 12) u76 76),(R Z1155 u55 55)⟩,⟨(R u32 Z1399 32),(R u127 (R u119 Z2841 119) 127),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z1782,(R (R Z3226 u125 125) u128 128),Z1782,Z1782⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1850,Z3333,(R u65 Z129 65)⟩,⟨Z951,(R u98 Z2151 98),Z3799,Z951⟩,⟨Z1235,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4040,Z1235⟩,⟨(R (R Z1495 u95 95) u125 125),Z2958,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R u98 Z1937 98),Z3543,(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R u82 Z1011 82),(R (R Z2222 u111 111) u123 123),Z3833,(R u82 Z1011 82)⟩,⟨(R Z1285 u81 81),(R Z2673 u50 50),Z4112,(R Z1285 u81 81)⟩,⟨Z1535,Z3003,Z1535,Z1535⟩⟩,⟨⟨(R u65 Z452 65),Z2011,Z3619,(R u65 Z452 65)⟩,⟨(R u82 Z1103 82),Z2309,Z3875,(R u82 Z1103 82)⟩,⟨Z1369,(R u53 Z2755 53),Z4163,Z1369⟩,⟨(R u98 Z1735 98),(R (R Z3120 u123 123) u128 128),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u79 Z660 79),Z2091,Z3722,(R u79 Z660 79)⟩,⟨(R u119 Z1168 119),Z2361,(R (R Z3936 u12 12) u76 76),(R u119 Z1168 119)⟩,⟨(R u32 Z1412 32),(R u119 (R Z2855 u117 117) 119),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z1794 u97 97),(R u63 Z3236 63),(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
