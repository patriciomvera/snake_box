import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2442898 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1062952877763674252) (lf 132505178595529) (lf 136905775456441)) (node (lf 9731956871) (lf 1107986675685277846) (lf 136903762026649) (lf 3260709)) (node (lf 119307280490633) (lf 35738221912093) (lf 9076843046387410583718) (lf 3391851)) (node (lf 105563922071704) (lf 15638077641) (lf 13577380161132188991568) (lf 102266795671606))) (node (node (lf 13355835527) (lf 63225610018867) (lf 120410819158163) (lf 139104664527069)) (node (lf 3422740499) (lf 106115288719541) (lf 999920078253867210) (lf 3473719)) (node (lf 3959644171) (lf 106115557073053) (lf 136905372803273) (lf 3178869)) (node (lf 100616656707719) (lf 120410282221707) (lf 134706483716307) (lf 136351925076026))) (node (node (lf 10403029131) (lf 837769598330101906) (lf 16443449557) (lf 8658067521)) (node (lf 86321931657363) (lf 7084382990303170461848) (lf 139103053717661) (lf 3178821)) (node (lf 121506840682651) (lf 11806492703664571285536) (lf 130307900137643) (lf 3383707)) (node (lf 15637881001) (lf 15906480331) (lf 13724936101522781667380) (lf 138552290541646))) (node (node (lf 112710479126669) (lf 16443187381) (lf 14966907031) (lf 3514795)) (node (lf 100615582834823) (lf 102816351084699) (lf 133606435250403) (lf 3359067)) (node (lf 1288081172622131214) (lf 13893181639) (lf 13429734148749316948012) (lf 128653061865496)) (node (lf 15771984011) (lf 114912858300615) (lf 2040055) (lf 136354877866086)))) (node (node (node (lf 9799024774) (lf 11409866894) (lf 132505178546321) (lf 136904835801273)) (node (lf 927820697673220230) (lf 35737953558581) (lf 51133398278171) (lf 3211559)) (node (lf 6789122479188201341064) (lf 95509714816837451367415836) (lf 66528037642343) (lf 3178861)) (node (lf 1417385) (lf 8560262142083443769480) (lf 132507057856721) (lf 1490998))) (node (node (lf 7305658333200028598407) (lf 63225610002451) (lf 133605361344659) (lf 139104597410012)) (node (lf 10134659219) (lf 106115288719513) (lf 990912328639266970) (lf 3391803)) (node (lf 120407060603027) (lf 139100905906333) (lf 1117024664621465800) (lf 3252619)) (node (lf 15503646887) (lf 129206509461643) (lf 133605898215603) (lf 1572928))) (node (node (lf 11476787339) (lf 1482805) (lf 9003002018649834406036) (lf 3162371)) (node (lf 954862087250813074) (lf 9150449853405433495704) (lf 1135028616763703452) (lf 3342661)) (node (lf 121506572181645) (lf 106115490054304) (lf 1062978719843958954) (lf 3506559)) (node (lf 58827831877675) (lf 14027432077) (lf 136905641320629) (lf 131956025983066))) (node (node (lf 918820095555379338) (lf 31339772796967) (lf 1108004269683425430) (lf 3211543)) (node (lf 12282159239) (lf 102816283967642) (lf 1892455) (lf 3539291)) (node (lf 2214830097) (lf 13893165191) (lf 132507057873069) (lf 100066027552796)) (node (lf 3288703019) (lf 113813078204559) (lf 16577880247) (lf 138554169589866)))) (node (node (node (lf 4764852231) (lf 35737416605713) (lf 1080978823360086160) (lf 9187586568371679461560)) (node (lf 114909770817679) (lf 66524816023607) (lf 12765570287955625001034) (lf 3391789)) (node (lf 7969822190145161576584) (lf 139101174472891) (lf 66528037642281) (lf 3375473)) (node (lf 1368103) (lf 58829979639883) (lf 16175136976) (lf 138550679928886))) (node (node (lf 92919001391241) (lf 102816619602099) (lf 6241820755) (lf 1139544861982818492)) (node (lf 12013723795) (lf 136901614297241) (lf 68725718605901) (lf 3522875)) (node (lf 120409073868947) (lf 9298023808193998979228) (lf 1117024664621220008) (lf 3449251)) (node (lf 1384489) (lf 1053962173263995018) (lf 1099011914909499570) (lf 133053792796736))) (node (node (lf 13624500363) (lf 7852204085) (lf 14564352151) (lf 3227907)) (node (lf 1677910035) (lf 33539064487963) (lf 778331) (lf 3490127)) (node (lf 8117414157133615939732) (lf 178126521466952) (lf 1941613) (lf 105562780467216)) (node (lf 1342130966025822218) (lf 8707854109071898132620) (lf 139104933028021) (lf 1917034))) (node (node (lf 1140973579) (lf 1396146674501828630) (lf 66526426865689) (lf 3408159)) (node (lf 88520954929301) (lf 35738222026781) (lf 1612345298024710182) (lf 3162467)) (node (lf 4362346513) (lf 7047028807) (lf 139104396091565) (lf 119857237147676)) (node (lf 7315267629) (lf 999913480378695822) (lf 2039929) (lf 136355683172466)))) (node (node (node (lf 9597689991) (lf 62126769446929) (lf 1522279351851835410) (lf 14020102025498824900700)) (node (lf 936836693155233932) (lf 35737953542169) (lf 121510733439179) (lf 3309875)) (node (lf 6107144219) (lf 139100906021037) (lf 132506789404841) (lf 3391859)) (node (lf 1324114368224616454) (lf 120410416455883) (lf 1666395641519816786) (lf 1523770))) (node (node (lf 2885804043) (lf 133603213615283) (lf 14564368595) (lf 2023647)) (node (lf 14161436819) (lf 106115288604825) (lf 121510733455517) (lf 3440961)) (node (lf 981886983818403986) (lf 35738221944865) (lf 1630362445917470762) (lf 3391869)) (node (lf 12416524455) (lf 7315497035) (lf 66528306159701) (lf 1687630))) (node (node (lf 112709673787531) (lf 12148170901) (lf 14967005383) (lf 3350935)) (node (lf 3691175943) (lf 1414163272302936090) (lf 1827023) (lf 3293523)) (node (lf 1812127759) (lf 14228750536) (lf 68726792478797) (lf 100065759117336)) (node (lf 102815948431499) (lf 12322848423588720623686) (lf 1135041812513849524) (lf 2064508))) (node (node (lf 5301723143) (lf 101717107957911) (lf 14564368537) (lf 3522847)) (node (lf 119307280507017) (lf 68723570860077) (lf 128108608413863) (lf 3457383)) (node (lf 106113677893785) (lf 14564270279) (lf 1080994218401956012) (lf 131951865233436)) (node (lf 15906218155) (lf 62127843434569) (lf 13872528070710125199416) (lf 15906218155))))) (node (node (node (node (lf 1138823) (lf 11476983951) (lf 114912858284177) (lf 136905641238745)) (node (lf 13892722831) (lf 1107986675685179542) (lf 136903761928345) (lf 3309861)) (node (lf 119309428007061) (lf 68723839311917) (lf 1108013067185733798) (lf 3441003)) (node (lf 105563922071696) (lf 15638143177) (lf 13577380161132188991536) (lf 105565330604086))) (node (node (lf 11208417415) (lf 63225878454323) (lf 16309248211) (lf 139104664527037)) (node (lf 5570224147) (lf 101717107974297) (lf 8191345281055680184474) (lf 3506487)) (node (lf 6107127819) (lf 139101174472877) (lf 136905372803241) (lf 3277173)) (node (lf 127005875314855) (lf 129206375243915) (lf 134706483716275) (lf 138550948364346))) (node (node (lf 11476770955) (lf 1089973376620331187) (lf 16443482325) (lf 8658034801)) (node (lf 117108257235091) (lf 9150449853405433594024) (lf 139103053652125) (lf 3195205)) (node (lf 121508719730843) (lf 11806492703664302850080) (lf 129207851638955) (lf 3408255)) (node (lf 15637749897) (lf 13758980237) (lf 13724936103172250435636) (lf 1785946))) (node (node (lf 112711552868493) (lf 12685058197) (lf 1108007568621060294) (lf 3547567)) (node (lf 10268893319) (lf 103366643826858) (lf 15705358563) (lf 3391835)) (node (lf 1288081172219478030) (lf 15503794375) (lf 13429788193594314162220) (lf 131951596797976)) (node (lf 129205167022219) (lf 114912858300559) (lf 16712130743) (lf 138553901154406)))) (node (node (node (lf 1105927) (lf 1392782) (lf 1080978823360118984) (lf 1121531563521933528)) (node (lf 1187857) (lf 31339772813337) (lf 51133398212635) (lf 3309863)) (node (lf 7969714099905612644488) (lf 106115557187765) (lf 62129454243913) (lf 3244397)) (node (lf 1482921) (lf 1663051) (lf 132506990739664) (lf 128655075131446))) (node (node (lf 84122371432583) (lf 63225878437907) (lf 1089990970819895442) (lf 139104597409980)) (node (lf 10403094675) (lf 136902151184567) (lf 999919527894007962) (lf 3440955)) (node (lf 102814874558603) (lf 7084401006900703232156) (lf 1117024664621465768) (lf 3375481)) (node (lf 15503515783) (lf 129207314768011) (lf 1108019665061036242) (lf 126456722931776))) (node (node (lf 13624270987) (lf 4094074931) (lf 14967054547) (lf 3187075)) (node (lf 954862087519248530) (lf 9150449853405299277976) (lf 1135028616763637916) (lf 3375433)) (node (lf 121508719730837) (lf 12953551008) (lf 129758144315562) (lf 3539327)) (node (lf 58826892337163) (lf 15906611405) (lf 139104664576213) (lf 136354072559706))) (node (node (lf 918828891648401546) (lf 31339772796951) (lf 1108007568620961942) (lf 3375389)) (node (lf 819738705199775878) (lf 1548349) (lf 1612345848116297798) (lf 3244381)) (node (lf 4362346525) (lf 15503777927) (lf 139104127639757) (lf 102265050841116)) (node (lf 4094009387) (lf 999913480378728646) (lf 2023655) (lf 133057014022256)))) (node (node (node (lf 2617434119) (lf 62126769446957) (lf 1728595) (lf 1121531562716496056)) (node (lf 720655664502898824) (lf 31339772715033) (lf 12765570287955625000986) (lf 3211569)) (node (lf 7969822190145161560200) (lf 103916399665309) (lf 13282196226605859799080) (lf 3457393)) (node (lf 56628540153895) (lf 50033081278475) (lf 132506990739664) (lf 105565599039546))) (node (node (lf 110511187435657) (lf 100617462112403) (lf 7852433491) (lf 1139544861982818492)) (node (lf 14161207443) (lf 106115288703129) (lf 68725718605853) (lf 3277117)) (node (lf 120409073868939) (lf 1581121) (lf 1925227) (lf 3187075)) (node (lf 3288670247) (lf 1053962173398212746) (lf 1108019114164240562) (lf 136352327729216))) (node (node (lf 7453250302387237781643) (lf 7852236853) (lf 14967054535) (lf 3260675)) (node (lf 1677910023) (lf 32439015923739) (lf 778319) (lf 3539279)) (node (lf 8117414157133615939724) (lf 1679561) (lf 68727060930667) (lf 1179664)) (node (lf 12550774955) (lf 1695823) (lf 136905641074869) (lf 1966192))) (node (node (lf 1140973575) (lf 1396146674501730326) (lf 66526426767385) (lf 3440927)) (node (lf 84122774184073) (lf 68723839311931) (lf 128108608643271) (lf 3309923)) (node (lf 35736342732825) (lf 7047159881) (lf 132507057627309) (lf 1277980)) (node (lf 90673421238059478307651596) (lf 999912930287337614) (lf 70926621122617) (lf 138555109113976)))) (node (node (node (lf 11208302727) (lf 11216124826914660876304) (lf 14698586323) (lf 14020102025498824900668)) (node (lf 936836693155233928) (lf 66524816023605) (lf 121510733439131) (lf 3359031)) (node (lf 50031738724379) (lf 139100906021021) (lf 136904835915977) (lf 3424627)) (node (lf 12282306727) (lf 129206509478091) (lf 1666395641519816754) (lf 126456320278586))) (node (node (lf 5033287691) (lf 133603213631667) (lf 14832804051) (lf 2015454)) (node (lf 7748434236364146507923) (lf 136902151184553) (lf 139103053766861) (lf 3506497)) (node (lf 981886983818403978) (lf 35737953509409) (lf 1630362445917274154) (lf 3416479)) (node (lf 11342766217) (lf 7315628109) (lf 66528306159669) (lf 128656685744206))) (node (node (lf 95118293049483) (lf 16443154611) (lf 14967005335) (lf 3416479)) (node (lf 10256632912558071889926) (lf 1414162721943142426) (lf 1859683) (lf 3178841)) (node (lf 1288047087359016974) (lf 1630279) (lf 68726792478765) (lf 105563317338136)) (node (lf 129205167038635) (lf 12322848423588720623630) (lf 1135043461982617780) (lf 128658296356966))) (node (node (lf 9961593089371192508422) (lf 100617327796375) (lf 16711885001) (lf 3178789)) (node (lf 101715631349909) (lf 68723570860061) (lf 127008828350631) (lf 3309929)) (node (lf 106113677893777) (lf 15638012103) (lf 1135037413930401964) (lf 133051376877596)) (node (lf 12684992653) (lf 62127843434513) (lf 13872528070710125068344) (lf 12684992653))))) (node (node (node (node (lf 1204359) (lf 11409866894) (lf 132505178595473) (lf 136905641238713)) (node (lf 13892706443) (lf 1107986125593821334) (lf 1117012018828214424) (lf 3326245)) (node (lf 119309428072601) (lf 68723839311901) (lf 1108012517094375590) (lf 3457387)) (node (lf 105563922038928) (lf 14564270217) (lf 13577380161132188794928) (lf 113261912113206))) (node (node (lf 13355901063) (lf 32439284424723) (lf 14698569875) (lf 139104664395965)) (node (lf 3422773267) (lf 136901614297269) (lf 999920078253867162) (lf 3522871)) (node (lf 6107389979) (lf 139101174472861) (lf 132506789159081) (lf 3309941)) (node (lf 127004935774343) (lf 129207314800843) (lf 134706483585203) (lf 113262583201856))) (node (node (lf 13624254603) (lf 1089971177462849682) (lf 14832803989) (lf 8658034753)) (node (lf 99516339658901) (lf 9150449853405433594008) (lf 1135028616763703500) (lf 3227973)) (node (lf 121506840682637) (lf 106115557171361) (lf 129758144512202) (lf 3441023)) (node (lf 1044936279962468488) (lf 14832771277) (lf 139104933028083) (lf 126458467762266))) (node (node (lf 112711552966797) (lf 16443220149) (lf 999917878626533526) (lf 3383707)) (node (lf 12282175639) (lf 103366643826842) (lf 16242229475) (lf 3473755)) (node (lf 1318945) (lf 13490512007) (lf 139104396091627) (lf 136349643374616)) (node (lf 1053944578930204810) (lf 114912858267791) (lf 16577880295) (lf 131957099724906)))) (node (node (node (lf 1543626759) (lf 1360014) (lf 941365585509941392) (lf 1121531563521933496)) (node (lf 88520417992845) (lf 35737953558569) (lf 52232909905995) (lf 3244331)) (node (lf 7969822190145161576596) (lf 106115557187757) (lf 66527500755017) (lf 3342701)) (node (lf 1482925) (lf 50033081294923) (lf 16175169768) (lf 131953610063926))) (node (node (lf 92919001325703) (lf 11289920813158069854226) (lf 1744981) (lf 139104597278908)) (node (lf 12013707411) (lf 101717107875993) (lf 1810525) (lf 3473723)) (node (lf 120407060603019) (lf 9298023808194401697964) (lf 1080992019110232232) (lf 3408249)) (node (lf 127005875298439) (lf 981897982156300426) (lf 1108019665061036210) (lf 128655746220096))) (node (node (lf 11476885643) (lf 7852171315) (lf 14564352199) (lf 3195139)) (node (lf 954862087519273109) (lf 1531963) (lf 1826911) (lf 3293515)) (node (lf 6936696433977169445004) (lf 12953518240) (lf 1062978719843958954) (lf 85771570872336)) (node (lf 58827831861259) (lf 14832738445) (lf 139104664576181) (lf 138553095848026))) (node (node (lf 918828892453707914) (lf 31339772698647) (lf 1108007568218308758) (lf 3391773)) (node (lf 1253401) (lf 35738222026805) (lf 1612345848116297766) (lf 3318163)) (node (lf 2214797329) (lf 1035941177416278150) (lf 139104127639725) (lf 105563585773596)) (node (lf 7315234859) (lf 936862535504150670) (lf 16577781943) (lf 136355548954736)))) (node (node (node (lf 4764917767) (lf 35737416572945) (lf 63228026200147) (lf 2072701)) (node (lf 7674566190327676371080) (lf 66524279136297) (lf 12765570287955624935450) (lf 3162419)) (node (lf 1269787) (lf 139100906021045) (lf 136905372803303) (lf 3482023)) (node (lf 56628540137479) (lf 58829174300683) (lf 1990771) (lf 113262180548666))) (node (node (lf 110512261177481) (lf 133602945179827) (lf 6241853525) (lf 1056863)) (node (lf 12013756563) (lf 136902151184565) (lf 12839352759550854397980) (lf 3375425)) (node (lf 837755303000948874) (lf 35738222010417) (lf 59930564976683) (lf 3219847)) (node (lf 3825606697) (lf 1679437) (lf 2007157) (lf 138551351017536))) (node (node (lf 24740152582155) (lf 12416622771) (lf 14967054487) (lf 3285391)) (node (lf 3691192343) (lf 1414163272303001642) (lf 1827035) (lf 3162451)) (node (lf 8117414155484147122316) (lf 1745097) (lf 62129722712141) (lf 136349106503696)) (node (lf 11611234443) (lf 44535523139655) (lf 1135043461982863540) (lf 1982578))) (node (node (lf 5301739535) (lf 1396146124410372118) (lf 1549287205720621080) (lf 3473695)) (node (lf 119307280507029) (lf 33539064504349) (lf 128108608643239) (lf 3359079)) (node (lf 35736342700049) (lf 99135754527527676485877768) (lf 139104127393965) (lf 126454307012636)) (node (lf 12684992683) (lf 1712209) (lf 70926621024313) (lf 12684992683)))) (node (node (node (lf 10134610055) (lf 1466419) (lf 16309199059) (lf 14020102025498824769596)) (node (lf 936836693155217544) (lf 66524816023593) (lf 121510733373595) (lf 3408183)) (node (lf 3959644179) (lf 106115557138589) (lf 136904835915945) (lf 3473779)) (node (lf 11342766215) (lf 113813212455051) (lf 1666395641519685682) (lf 128655343566906))) (node (node (lf 2885902347) (lf 133602945163411) (lf 16443416787) (lf 8658067577)) (node (lf 29139004497941) (lf 136902151184537) (lf 121510733389981) (lf 3522881)) (node (lf 981886983751221386) (lf 11806492703664571351088) (lf 1630361895557480490) (lf 3539325)) (node (lf 15637749927) (lf 14027432139) (lf 68727597867093) (lf 131955220676686))) (node (node (lf 112710479093899) (lf 12685090997) (lf 16577618119) (lf 3449251)) (node (lf 100615582834835) (lf 103916399648939) (lf 63229100089443) (lf 3211609)) (node (lf 1288081172622163990) (lf 56630151028807) (lf 68727060930637) (lf 119856968712216)) (node (lf 12550758539) (lf 12322848423588720590862) (lf 16712130803) (lf 131956831289446))) (node (node (lf 9731956875) (lf 135801968418983) (lf 14564270233) (lf 3195173)) (node (lf 119307817394325) (lf 35738221977629) (lf 1108013067185963206) (lf 3342697)) (node (lf 106113677861009) (lf 13490512009) (lf 1135039063399170220) (lf 136349911810076)) (node (lf 15906349229) (lf 132505178595533) (lf 13872528070709319761976) (lf 15906349229))))) (node (node (node (node (lf 1204363) (lf 1392806) (lf 132505178579089) (lf 136905641107641)) (node (lf 13892706439) (lf 1515577) (lf 1794139) (lf 3162407)) (node (lf 119309428007049) (lf 68723570745373) (lf 1908841) (lf 3539307)) (node (lf 160532187676712) (lf 15638012041) (lf 13577380161131920359472) (lf 119858981978166))) (node (node (lf 13356032135) (lf 63225878470707) (lf 16309182611) (lf 139104127525053)) (node (lf 5570453523) (lf 106115288719529) (lf 999920078253801626) (lf 3359035)) (node (lf 102814874558611) (lf 139100905971869) (lf 136904835670185) (lf 3342709)) (node (lf 12282290311) (lf 120410416439435) (lf 135805995212979) (lf 119859653066816))) (node (node (lf 10403045515) (lf 1089973376486105234) (lf 16443416725) (lf 8657969217)) (node (lf 117108525703317) (lf 9150418326558640242840) (lf 995415378645057692) (lf 3293509)) (node (lf 121508719763613) (lf 12953551032) (lf 129758144512170) (lf 3473791)) (node (lf 1400875) (lf 15906513101) (lf 136905641320661) (lf 128657491050586))) (node (node (lf 774704907479523466) (lf 1499191) (lf 1108007568621060246) (lf 3244303)) (node (lf 12282159251) (lf 103366643761306) (lf 16242262243) (lf 3490139)) (node (lf 2214830105) (lf 15503843527) (lf 132507057873101) (lf 138548666662936)) (node (lf 1417261) (lf 122609573945487) (lf 2023667) (lf 136355146301546)))) (node (node (node (lf 2617368583) (lf 11409866894) (lf 1080978823360118928) (lf 1121531563521802424)) (node (lf 88520417992841) (lf 35737953558553) (lf 50033349713947) (lf 3309867)) (node (lf 7969822186296669536392) (lf 106115557187741) (lf 66527500754985) (lf 3285391)) (node (lf 12081004712) (lf 58829979623499) (lf 16175169744) (lf 136351656640566))) (node (node (lf 110511187370119) (lf 11289920815357093109778) (lf 5973385299) (lf 139104060407996)) (node (lf 10403111059) (lf 136901614297257) (lf 68725718605909) (lf 3506491)) (node (lf 120409073885339) (lf 9298010295745849426076) (lf 1117020816129196200) (lf 3424633)) (node (lf 1035927981128999046) (lf 1053955576194228362) (lf 1108019665060905138) (lf 131954281152576))) (node (node (lf 13624369291) (lf 3825639445) (lf 16577667283) (lf 3219847)) (node (lf 1237015) (lf 33539064487979) (lf 6376087631) (lf 3457359)) (node (lf 8117288054694580748428) (lf 630857) (lf 129207784521898) (lf 100065222246416)) (node (lf 1342104577746755594) (lf 15906480269) (lf 139104933028053) (lf 1884262))) (node (node (lf 1171471) (lf 1396146674501828646) (lf 1777753) (lf 3359007)) (node (lf 31337759285257) (lf 35738222026797) (lf 1612345848116068390) (lf 3514795)) (node (lf 4362346521) (lf 5973286983) (lf 139104396091597) (lf 113260167282716)) (node (lf 4094042157) (lf 999913480378728590) (lf 2023607) (lf 138554572243056)))) (node (node (node (lf 4765048839) (lf 62126769446953) (lf 63228026183699) (lf 68727329366109)) (node (lf 936828446616682632) (lf 66524279136281) (lf 12765570287405265141786) (lf 3277107)) (node (lf 3959660571) (lf 103916399599773) (lf 132506789404873) (lf 3359091)) (node (lf 1324087979945549830) (lf 12175328519691929477130) (lf 63228563054643) (lf 119859250413626))) (node (node (lf 900812294652502150) (lf 102816485367955) (lf 7852466261) (lf 25636634718)) (node (lf 14161240211) (lf 136901614280857) (lf 139103053766869) (lf 3408193)) (node (lf 981870491076804746) (lf 35738222010401) (lf 1630362445917470794) (lf 3375485)) (node (lf 7046832169) (lf 6241755211) (lf 68727597867123) (lf 119860592590926))) (node (node (lf 86321394720907) (lf 12685058227) (lf 16577667271) (lf 3293443)) (node (lf 3691175955) (lf 1414163272303001626) (lf 14967070927) (lf 3277139)) (node (lf 8117414157133615890572) (lf 1745101) (lf 62129722712109) (lf 85772107743256)) (node (lf 15772000427) (lf 44535523139599) (lf 1117027414004367540) (lf 2031736))) (node (node (lf 5301723147) (lf 101717107957927) (lf 16711885013) (lf 3490079)) (node (lf 101715631349911) (lf 33539064438813) (lf 135805324288167) (lf 3424615)) (node (lf 88521223381137) (lf 14027399367) (lf 1135039063399416012) (lf 128653330300956)) (node (lf 11611234445) (lf 62127843434573) (lf 13872528070710125199448) (lf 11611234445)))) (node (node (node (lf 11208351879) (lf 32439284441139) (lf 14295916691) (lf 14020102025498287898684)) (node (lf 1204243) (lf 66524816023577) (lf 120410684874907) (lf 3424567)) (node (lf 6107127827) (lf 139101174472885) (lf 128108608430249) (lf 3539315)) (node (lf 15503532199) (lf 129207314784459) (lf 1666395090623021106) (lf 131953878499386))) (node (node (lf 5033385995) (lf 133603213598867) (lf 14832836821) (lf 8658067569)) (node (lf 46731190542357) (lf 136901614182553) (lf 139103053766813) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 11806492703664571351072) (lf 130307900334251) (lf 3359103)) (node (lf 12416524425) (lf 14832738507) (lf 68727597867061) (lf 136353267253326))) (node (node (lf 95118293082253) (lf 12416622741) (lf 16577618071) (lf 3482023)) (node (lf 10268893331) (lf 103916399583387) (lf 194621209362531) (lf 3342681)) (node (lf 1288081172622163982) (lf 56630151012359) (lf 68727060930605) (lf 1245208)) (node (lf 15772115115) (lf 12322848423038629232654) (lf 16712130791) (lf 133056342933606))) (node (node (lf 113809185431691) (lf 1107986675685277862) (lf 16711884953) (lf 3227941)) (node (lf 101715094446217) (lf 68723839311925) (lf 1108013067185963174) (lf 3359083)) (node (lf 88521156264080) (lf 14564335817) (lf 1974385) (lf 138548935098396)) (node (lf 15906218125) (lf 114912858316945) (lf 136905775554745) (lf 15906218125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19ba3fac37f06b1 0x1fde35a866f8e82 0x14243eb47f982ba 0x1d0435a47fb8f9e) (w 0x1ffe092815c8ffb 0xb9235ec6630d79 0x1cc43974801822a 0x1e62402c6b91007)) (q (w 0x138427e4807824a 0x202e23e83589013 0x18da406c5090bed 0x1caa407c6650e7e) (w 0x1d0439f48118e82 0x1a9e3a086a69027 0x61c36386ed0d05 0x197c37c481586a2))) (q (q (w 0xa0240bc4f10df3 0x204c39548198372 0x203440dc6371027 0x207639585f8901b) (w 0xb8a408c8110d35 0xa1c140481f83be 0x208e0de85309043 0x1fd2412c01d07e1)) (q (w 0x20a61f88827877a 0x20ae1ff840306b1 0x19e2416c3d106b1 0x77c107482f8cc6) (w 0x20ce0e382e69063 0x38607081a70505 0x18da41ac23b05c5 0x198c3a547498e92)))) (q (q (q (w 0x19e633c88378c6e 0x11aa41cc0cf0501 0x4940af483b81c6 0x20a641483f2907b) (w 0x1d4a41fc4d10f85 0x8fc004484182e2 0x19ec39986949087 0x9ba34ac187045a)) (q (w 0xbcc19e48458522 0x212613085da908f 0x212e2c883c70b19 0xddc1b683fd06b1) (w 0x82c025854a909b 0x21460eb8569109f 0x18aa429c2550481 0x1ad242ac1f503f2))) (q (q (w 0x5e43d448578d4e 0x216e2b2858a90b3 0x209a42ec5150b19 0x1ca4362485f8872) (w 0x12d625a83510dd6 0x16ba362c47f0c25 0x17bc31d46eb8b8a 0x218e2b2854490c3)) (q (w 0xb92432c2b3031d 0x17ac31d48678636 0x1b3e38a86ce90d3 0x1a7a368c6ef0da1) (w 0x4b4004469f8cba 0x4ac004486b8252 0x1d04370486d824e 0x1aa639d86a88dc3))))) (q (q (q (q (w 0x19043ec486f8ce2 0x21ce370873690e3 0x18da43ac36707d5 0x20dc35247458e8a) (w 0x21de191834a906f 0x129a432c2b910c9 0x202a43cc4bb0732 0x6a4103480b88f2)) (q (w 0x108c2f3846290f7 0x4ec003813890fb 0x4ee3a0869a8273 0x17ec34dc81104e5) (w 0x1ad2408c7d70f12 0x17bc140487f8276 0x220e10e82d69103 0x19dc13986610d45))) (q (q (w 0x221e34f8672910b 0xa12444c1d50415 0x12ec1ac488b8352 0x223e39d8738911b) (w 0x183a330c6610ced 0x6f40c7467788fe 0x1ea414887d69123 0x195434b48938f12)) (q (w 0xd4232ac681045e 0x196434246978d82 0x17a431d4659830e 0x2256023820e8d0b) (w 0xd1a44bc5c50c1d 0x17244484899861a 0xb92448c60f0c26 0x134171489b8622)))) (q (q (q (w 0x774004489d85ca 0x22860ef8206913f 0x1a72451c1df0a95 0x9d416b88a58d52) (w 0x22a62e285ac914f 0x1b8a455c4e10a8d 0x221c0ad48ad8e76 0x190431e87b282b7)) (q (w 0x22c61b083f0915f 0x22ce32186470f65 0x1f5a45ac6cf0ce9 0x190c3eb48b78c7a) (w 0x1ea432287d69173 0x67c28c85029177 0x1f6443b818e917b 0x11140a580ca917f))) (q (q (w 0xe9c25048c184c6 0x23160d4820e9187 0x231e17982f10efd 0x18dc1a087fd0e7d) (w 0x13be28484ee8e7f 0x22560ee889505cd 0x1f54464c4dd0fa1 0x96612c80ca9197)) (q (w 0x23363b981190f85 0x214467c1dd0415 0x2136426859091a3 0x234e261832902a9) (w 0x235623c841f08cd 0x163c2c683810a5d 0x23660cd820c91af 0x1f4a46dc67902c1)))))) (q (q (q (q (q (w 0xe0c2c848b99172 0x197c38948dd86fe 0x1f6425987c28cbf 0x7f42a548df8ee6) (w 0xf1c2be48e183ea 0x1d063a086fe91c7 0x62c16248e58e56 0x63416342c58592)) (q (w 0xf842c542c98312 0x141c23284a10fa6 0x104c25685510aa6 0x166430e861b0bf2) (w 0x197438b87390e5e 0x1adc35c86650cb6 0xc143dc833f0d6a 0x5dc41f877309a6))) (q (q (w 0x1f3c26e86350c72 0x179c3ea85b70bd6 0xc0c0f948e782ca 0x1540e582110ab6) (w 0x192433e8001030e 0x1b6c36e864b0c9e 0x1cbc2fd842f08ea 0x1ae432d865d0d22)) (q (w 0x8443640558d6e 0xc141728773041a 0x143402a833f05d6 0x13ac0c88193032a) (w 0x11943cc835b09e2 0x29c10e82270442 0x1c5c2cc859b0826 0x1e2431a86390dea)))) (q (q (q (w 0x17ac3e784dd0bde 0x1562f387d50b6e 0x15ec09781d305cd 0x16442c6883f078e) (w 0x141c3cc87730fa6 0xbac17983050432 0x1cac19f83430bf2 0x1d4c02a86650d6a)) (q (w 0x3b407b810511ce 0xa1c31a87a9058a 0x1f542db85ef0fa2 0x5943eb87d90bce) (w 0xb9c05a824480ab 0x72e0e980a785c6 0x1aac0f9c7310e35 0xbec11382d70b36))) (q (q (w 0x72c3cc8117085f 0x216415988650ee6 0x16dc3e784dd0f12 0xd1419987d70faa) (w 0xf1c0fc857a8397 0x16442c682070c9f 0x141c3fd81910fa6 0x1cac34e85f904de)) (q (w 0x1c5c38c86650cb6 0x1f3c26e86350b36 0x1f5c3ec85b70fa2 0x20fc097817e8d23) (w 0xfcc1de83b08d73 0x72c35c46db87e2 0x1192045c7d10116 0x8c24f881108de))))) (q (q (q (q (w 0xda410683f30322 0x4c43dc80090106 0x20fc3af80d509a6 0x134045875302fa) (w 0x89c3cc82e505c6 0x1541a28691043a 0x17ac14386350c72 0x1f542db85ef0f12)) (q (w 0x1563eb87d90bce 0x10e02180490125 0x15442a9858d0fa5 0x16341e2857a8117) (w 0x1f0c3e984a10b22 0xe2c24684130ff6 0x1cb429b85990bf2 0x199432d86ff0e2e))) (q (q (w 0x22c30d87370e72 0xbac12e82c70382 0x18d431c82c90696 0x16dc3e887cf09ba) (w 0x17ac02a87d70fb2 0x17bc2f387d5050e 0x1236186834a8397 0x89c3cc81cb10ca)) (q (w 0x1e242f582870d22 0x1542f387d50bde 0x14e447285f880ab 0x1f5c31a85530ff6) (w 0x22c0e088d68397 0x72c29c87d30aa2 0x4bc41f408b850e 0x97416181890662)))) (q (q (q (w 0x163224fc2e305d2 0x17e428385910c9e 0x1f4c37f86650e56 0x127c0e381cb0116) (w 0x1a4410e82270f32 0x1f5426e85b700aa 0x17ac2f387890f9e 0x1f5c3ec87d10bde)) (q (w 0x15ea02ac2870c6a 0x22e2c8858d078e 0x1ff437f449f8382 0xefc1d7464f867e) (w 0x1192348c4a50956 0x12ac1cc83e91016 0x1ae631c842501be 0x1a7237ac7410e6d))) (q (q (w 0x1192396c7190e76 0x7041c4472f887e 0x17ac2f387de8e83 0x95412e82e48ffb) (w 0x239e0c8820c91cb 0xb5a474c6b5067d 0x152475c33f10ae 0x1ccc32440558bc2)) (q (w 0x61c000867b11db 0x23c61f1859091df 0x9c238cc73b0e31 0x1f4a396c59b0e5a) (w 0x72c2bd88f38b1e 0xb9417481c703ea 0x1cb410e82270f32 0x1d7c1cc83e301aa))))))) (q (q (q (q (q (q (w 0x13a431c86b90956 0x17843eb85b70fa2 0x2421287d50fb2 0x134c3dc8085010e) (w 0x72e41f85e71196 0x4c43b9842f0f31 0x72c08a842f90d6 0x1ee404380850012)) (q (w 0x1f5c3ea84d30b6e 0x17842f388cb0fb2 0x17ac3e741cb907e 0x1e220e5c1cb0e5b) (w 0x72e0e588f58bde 0x2247bc2970ebd 0x11c0438115085e 0x10be26987b909ba))) (q (q (w 0x1ae404380850011 0x20fc26987b9085e 0x1f542db82970ebe 0x179c3c487d70f9e) (w 0x1f442f785e10bd6 0x1eb20e5c1cb0fb2 0x1fc2217c7e70522 0x247cc5e10bce)) (q (w 0x83a324c64b0c92 0xa443b2464b8322 0xcbc1a34765851e 0x14f2197c1890316) (w 0xbac0e3861d0dea 0x1bd631a82e505d2 0x187429e82eb1065 0x199432e87370e06)))) (q (q (q (w 0x8742cd87170e36 0x12ac256838b0dea 0x1bd631a8639094a 0x100429b85530fa5) (w 0xe6432e83590e06 0xfcc1f8871b0716 0x104c22e841b0b32 0x17843eb85b70c72)) (q (w 0x17ea419c5e70faa 0x23de237880b11ee 0x204247dc023041d 0x1d7c06a82970c96) (w 0x23ec232846f1016 0x17bc3c486350c72 0x1ee41b485e10fae 0x16dc29e81c709a6))) (q (q (w 0x179c3ea85e10fae 0x1ee41b483f30716 0x9ca408c63909a6 0x38c3af829711ce) (w 0x1a7447b8465019e 0x1c04332865b0e56 0xfcc1cc88110dfe 0x4c4099800906d2)) (q (w 0x1e2431a86390dea 0x17843eb85b70bde 0x1ee441985e70faa 0x8c232465b89a6) (w 0x1dcc435820d06d2 0x18e408a82d705f6 0x179c3ea8799044e 0x1ea234ec5ef0f12))))) (q (q (q (q (w 0x187417582f3068e 0x18d431c84a5095a 0x23dc1cc83f28deb 0x1aac37a869d08ae) (w 0x199432e872b0e6e 0x89c2cd87170e36 0x1ee4419865b0f32 0x1f5c3ea85b709a6)) (q (w 0x18e43ec87d10f12 0x17bc0e580550c6a 0x179c465883f0bc2 0xd6202ac5eb0f9e) (w 0xfac2be81cb8802 0x129c22e841b0796 0x2222bc6390956 0xb6a32dc01d015e))) (q (q (w 0x198c358465d844e 0x197639e865d0cc7 0x1e92332c5b70c39 0x1a9c39b469d85e6) (w 0x134027854e8d63 0x1f5c2db87d48deb 0x186237fc5e10bce 0x4c425687990cba)) (q (w 0xda422e80090942 0x1bfc08a86350c72 0x1f542f787890fb2 0x15442a781c70dea) (w 0x134c3dc83a50a8a 0x17ac2f384e5107e 0x1cbc250465d80aa 0x238c20083590836)))) (q (q (q (w 0xfcc1f5865b078e 0x153c2a281f90cba 0x13943dc86f5074a 0x18e42f585e709a6) (w 0x115a32dc83f00aa 0xe942a7854503f2 0x115e2f585e709ca 0x16342c783810819)) (q (w 0x1c5e26987b88cbb 0x15441f865b08ae 0x124025854e80ab 0x196e2b2854688af) (w 0x1c6e41f83a50e2d 0x832397c5b50c51 0x77c105473d804e 0x20ce452826e9023))) (q (q (w 0x1f5a471c5650c51 0x139247bc7890bc6 0x223247dc5df0bba 0x12dc1ac488d896e) (w 0x11741b0856b0942 0x179c27283f30a8a 0x15431c87170bd6 0x2247ec83f0e36)) (q (w 0x12ac21288ff810e 0x12438b883f0c72 0x179c27288fd0a9e 0x1c5a480c71b0bd6) (w 0x241647e8903810e 0xd841f5837f08c9 0x128425b890786b2 0x24140048425015e)))))) (q (q (q (q (q (w 0x1514024856b1202 0x17ac2f384e50a9e 0x1c6c41f88fd0e2e 0x215238dc0550c72) (w 0x79447ec18d0bae 0x12ac2508131096e 0x11042eb49018c72 0x11940c68855120b)) (q (w 0x18e409880af03ca 0x242621285e70bc2 0x237416e85790c55 0x242e31c84650176) (w 0x1ea429e88410c9d 0xbac18887d11126 0x232c2f085ef0c6a 0x179c38d85eb0f9e))) (q (q (w 0x175c485464f80aa 0xb9405880ad046e 0x23f40f280830c9e 0x242425284b706b2) (w 0x24041c5839907d2 0x1c6c02a8639038e 0x10942f385e10e2e 0x21fc13848cb907e)) (q (w 0x1ea442080d5067e 0xc4404187891126 0xb9c3af821d05d6 0x18d409886b905d2) (w 0x232c2f085ef00aa 0x18d638b883f0012 0x18e425f886b0949 0x3540ad82708d73)))) (q (q (q (w 0x37c232415b852e 0x45c0ad487f9016 0x232e0c8820682b7 0x1dcc0b3822702b5) (w 0x1e243eb87d50f32 0xfa431a887f0ebe 0x17bc38b86390732 0x1ae403785e70bc2)) (q (w 0x15441f8009084a 0x12dc25d890682b7 0x56c25584a1015e 0x15431c8009084a) (w 0x2144818717107e 0x10042bc415b8e2e 0x18d62eb83590c52 0x12dc35cc1310949))) (q (q (w 0xd841b483590012 0x18e41f783f10732 0x56c38b883f00aa 0xd8444688c29203) (w 0x18e41d383f308ba 0x12841b0888c9187 0x1c12481c63907e6 0x14f435689078e2a)) (q (w 0x18bc13286289217 0x100431a8579121b 0x23f4105463586b2 0x126431ac3f10c6a) (w 0x178431c845d0836 0x18d220dc3990bce 0x178431c835906c2 0x7e410544998bce))))) (q (q (q (q (w 0x243e0fa820a8c6b 0x832488c6350c5e 0x110423249138046 0x2416f80230c5a) (w 0x82c106890903ca 0x106c25288c307c2 0x20fc1cc84990c72 0x56c488871b0e2e)) (q (w 0x794105449980aa 0x244424c89011213 0x1c5c0ad841b1186 0x106e02a871b107e) (w 0xb94315825b0bad 0x23f42bc81e50c9e 0x1004201820b038e 0x12741ac836107e2))) (q (q (w 0xe2c1cc841b096e 0x179c2f0871b0c72 0x20fc38b815b1186 0x1174481439980aa) (w 0x1c5c0ad839907e6 0x15602a8639107e 0x1c020adc22705ad 0xa9c1a343998e76)) (q (w 0x106e1c281c48807 0x18ba22ec66305a9 0x1ccc36a44998886 0xc4431644b78d82) (w 0xdf41bd81c48c9f 0x1c062a9861e8dab 0xdb238bc2970f65 0x1c6e236846706f2)))) (q (q (q (w 0x1bda3d9c4230955 0xd9c1f946f78e62 0x1a6e34d85f88e63 0x11aa41fc43f06b1) (w 0x133431d485f90be 0x230e1b4846c899b 0xb2a47ec5510b1d 0x10ec1ac49018312)) (q (w 0x184c13085d89207 0x70429649118c16 0x14ea48ac60b0c1e 0x9741a54917920e) (w 0x23b43604919869a 0x23ba476c3510002 0x176a10fc21f044a 0x2476312891b84ca))) (q (q (w 0x18a248fc23b05d1 0xd41ac49218882 0x13241ab84ca806b 0x8ec2f482848993) (w 0x248e2f3863a8997 0x16aa41dc80b1075 0x177444b49258886 0x149c23d860a912f)) (q (w 0x182c0e0860e924f 0x195632a81869253 0x24ae25583bf0949 0xa02496c23b0b65) (w 0x1cec33842338466 0x18dc40985fa925f 0x1d0a499c5b71263 0x18dc2488935915a)))))))) (q (q (q (q (q (q (q (w 0x179c2f584e4926f 0xe341c988ec9273 0x128402783ae871b 0x221c0b048ed894a) (w 0xc1419f488784e2 0x16942eb493b8c82 0xf2c2bd493d84b6 0x14f4169859e927f)) (q (w 0x25062a9853685a7 0xd224a1c5150b21 0x24bc371494582f2 0x49424a87ff0dc7) (w 0x251e2ef860c925f 0x25261c881190929 0x124438287150dc9 0x572382c3910a7a))) (q (q (w 0xd9c236494b822e 0x11c1f7494d89b2 0x15ac2a2494f809e 0x254e11d85ac92a3) (w 0x9c24aac21d0b5d 0x1d1c31b4837906e 0x255238ac7150e8f 0x19e40ae49558b6a)) (q (w 0x256603a88da92af 0x18da4adc05700a5 0x1ce439d87438e86 0x257633c87fe8e73) (w 0x18624afc36d08d1 0xaa41a649618e72 0x2596187894492c7 0x2512364c6c906a1)))) (q (q (q (w 0x177431d4945864a 0x25a62c4860a92cf 0xb6c4b5c6630e95 0x1afc352496d8c6e) (w 0x118c01284668d4b 0xfbc01083ea804b 0x25be143834c8d7f 0x1c4a4b8c1c10699)) (q (w 0x1c562c087138e2a 0x96012836d08c5 0xd4437887330d81 0x1bc628484ea8d83) (w 0x2cc140497389b6 0x13fc0dc861292eb 0x208c28249778a3a 0x1714314482389fa))) (q (q (w 0x25ee15e834c92f3 0x14b24bec02b0129 0x49424a497f837a 0x11b407284849303) (w 0x1b1c1a8498388c6 0x261626886368d8f 0xa5c4c288130bf9 0x261626d85aa9027)) (q (w 0x16ac2d9825b0bb5 0x2626203858e930f 0xd424c5c4d50c75 0x1bbc37344b7896e) (w 0x4ce09984aa8dcf 0xeb2377c96b0c6d 0x25ae2a3854500a2 0x11a2377c6ef05ad))))) (q (q (q (q (w 0x235a4c6c35b019e 0xbac1a3498f8312 0x18dc49a84929323 0xc3c17249358236) (w 0x26560e083469327 0x118a4cbc5e50c75 0x1ac430e499986ce 0x267603a815e9337)) (q (w 0x183a4cfc04f0759 0x2b412c49a18556 0x21e626b887884b3 0x21d23d9c4d50f65) (w 0x17a4496487589b2 0x2476221891c925b 0x25324d1c6470fa5 0x37c46a494d8bd6))) (q (q (w 0x234e03288d291ab 0x1ffa461c4d91185 0x178449347ff89a2 0x22462ee8890924f) (w 0x24bbc5df12ed 0x193400046578cae 0x194632880008c9b 0x61a000c6530001)) (q (w 0x19f40c346538cf6 0x19f633f81868cf7 0x61a33fc681030d 0x1b0c1a841878d06) (w 0xdd6365837486a3 0x19b231bc74b0c6d 0x1ccc343466d8e76 0x193639a864c8d03)))) (q (q (q (w 0xd4233dc7350cf5 0x1ca432843518e6a 0x19f6394867c8ca3 0x19fa000c70f0001) (w 0x1bb4366467f8e1e 0x1a1e37686d88d07 0x1b1a32bc6ed0cad 0x10f449e46c38dda)) (q (w 0x1b2e32088468d8f 0x214a366c4d1125d 0xcd42fc46d984f2 0x223c39585830c36) (w 0x1d1c3a1880f0cbe 0x1c3e010836c8ddb 0x1d0a394c2f1067d 0xe4449b4733915a))) (q (q (w 0x1cee1e5858e8e6b 0x20523a5c56f0b1d 0x4da423c50d0a1e 0x1ad2497c2e5009a) (w 0x1c4c2c24937901e 0x1c4e32b86988b0b 0x16ca492c43b1249 0x57a49ec5ad087a)) (q (w 0x12c1d849a5916a 0x250448387468763 0x18b40fe8578934f 0x26ae18186589353) (w 0x46c30f88730929 0xd2a4d6c2fb0966 0x12cc4a449af8642 0x261620989849363)))))) (q (q (q (q (q (w 0x16ba4d9c7331291 0x24dc1a149b58bb6 0x19bc35a8340926f 0x26e620985ae936f) (w 0xa7434a49bb843a 0xfec4d283da8d2b 0x87441049a580ea 0x26f6188862e9043)) (q (w 0x16124c8c2871321 0x104c25245858aa6 0xbac1a549bf822a 0x270e2f0863a9383) (w 0x224e2c287068d 0x87441c49c7803e 0x27262b2896a9073 0x20524e5c6791339))) (q (q (w 0x18a24e6c55f0aba 0x173c31449a99352 0x2746179873e939f 0x11b24e9c2650bad) (w 0x274c31749d58042 0x14642c649d38c52 0x27661e2858e93af 0x163a25bc4b70831)) (q (w 0x130c1ac49db8aca 0x196438649dd8982 0x248621f89208e1b 0x10aa4efc3250695) (w 0x278623584630166 0x13f22b0c70b0ac1 0x1c2e1b185eb0a2e 0x10624f1c36309f9)))) (q (q (q (w 0xe042c646d78dae 0x1a1c37949e58b1e 0x151220cc4df0832 0x9442e0468789c2) (w 0x10742d546f38bfa 0x279a4f4c44113cf 0x17da4f3c5e70b96 0x39423546f38de6)) (q (w 0x27b62e685ac93d7 0xd2a1d7c3c1075d 0xec1cb49ef82f6 0x11aa01dc3dd07b2) (w 0xedc29b439786b6 0x179c4c543d98776 0x27c64f2888c87bb 0x27ce282837b09fd))) (q (q (w 0xb924fac31105cd 0xefc4b549f7825e 0x9124fcc4e10d0e 0x27ee17482e704ae) (w 0x27f61bf838310b5 0xb9a4ffc21d04e1 0x1ad41a14a018256 0x85c14e86ca9407)) (q (w 0x20262f28808940b 0x273414e82170679 0x187c30e85bf0b7a 0x15140ed857c867b) (w 0x15742c045bd8a9e 0xd8c4f0455d87ee 0x274a4e6c3550bd6 0x8ec13f4a078ade))))) (q (q (q (q (w 0x2a40654a098bd2 0xd62054c1110226 0x742505c4bd0972 0xd1a346c67d0d1a) (w 0x9541234a0d8556 0x1512507c2850506 0x14841ac4a118ace 0x11ec23b83589427)) (q (w 0x177c28d89e2942b 0x120c240835893c7 0x120e22189108903 0x1fd621f83c50fe9) (w 0x285e2b688e10c5d 0x184a50cc56b06b1 0xbcc19f4a1b857a 0x287e1798340943b))) (q (q (w 0x262a1cfc39f12a1 0x7cc2cc49518bc2 0xa9430745998e8a 0x288620984689317) (w 0x288e189823105c9 0x18ba512c2650bb1 0x28a62b68a278652 0x442515c5230b19)) (q (w 0xef42c74a2d8062 0x1594517c54512d6 0x14b40c585d89463 0x28d622984fc9467) (w 0x262e2ee85c91315 0x28de11d81db05c5 0x57251cc1fd0c59 0x1b0426f4a3b81aa)))) (q (q (q (w 0x1b061e2835889bf 0x18ea51ec23b05c9 0x8e42d74a3f8896 0x28fc2d54a418b92) (w 0x18ac18d84c6947f 0x18aa521c5c512f2 0x159c1ac4a458ae2 0x86c33d8692948f)) (q (w 0xda4412846a8437 0xd542e789148cf7 0x20962b6862a8d27 0x273e44689cf06b1) (w 0x29261aa836113c1 0x18c2525c04907dd 0xe6c5084a4d8d8e 0x28460bf834c8737))) (q (q (w 0x131a527c0c30175 0x85c32c4a5186aa 0xf842c74a538426 0x143c0c984ec87c3) (w 0x295618882e28a1f 0xfba52bc3bf107d 0x171c2d543a98752 0x4c42554a59883a)) (q (w 0xff40e544298852 0x100429085908397 0x24841ac43fd86b2 0xfc2490c56513fa) (w 0xec61b388750762 0xba252dc2570481 0xefc4814a5d847e 0x206e40d85fc9207))))))) (q (q (q (q (q (q (w 0x16b2392c6c30e49 0x73429e4a5f843a 0x298e21c842a94c3 0x2662532c4d90c75) (w 0x17ac26c846b0166 0x2bc4a640b386ce 0xe0c4114a67816e 0xd5c5034a6989fa)) (q (w 0x29ae1ab8578940f 0x2922536c84305c9 0x17443074a498bc2 0x29c62b78a1494df) (w 0x221a539c0d50d99 0x198c16c488781aa 0x29de15d861294eb 0x29e630684410bb1))) (q (q (w 0x124a53dc1c70a71 0x178c3094a7d8236 0x2a0644985f894ff 0xba2541c29f0f1d) (w 0x10e44144a8583be 0xda6461836908d6 0x230e14d82ff067d 0x2a1e08f81230cad)) (q (w 0xa661768299067d 0x2a26173825705d1 0x81a545c12f05cd 0x20410644f789ee) (w 0x2a3e0ef82e6951b 0x1632548c1830211 0x2141f946358c6a 0x129c05b84a09527)))) (q (q (q (w 0x2a5e0f28206952b 0xeb254cc19f09fd 0x2a6e2a785470782 0xd32379c7250de5) (w 0xacc1a447258572 0xb9254fc31d153b 0x20c1064aa1847e 0x54c05581569547)) (q (w 0x2a960de81ae8157 0x2a9e11c85c90b59 0x81a4c2c9851281 0x2d41714aa9833e) (w 0x7ec0354aab85ce 0x57a035c14f02a2 0x1d7a556c11909a2 0x2abe147889308fe))) (q (q (w 0x129202ac0550999 0x120c30544cd911a 0x244451989148907 0x2ac612d82449467) (w 0x1032559c9410fb1 0x95c1984ab5877a 0x2ae6531846a956f 0x1b0255dc0b10011)) (q (w 0x1b0625584a70876 0x16cc2d5825b0481 0x217e42f83f0957b 0x1c6a55fc55b0c35) (w 0x108c2d94ac1884a 0x16ac12d85b29587 0x9042d94ac58846 0x27ea562c423158a))))) (q (q (q (q (w 0x6a41414ac783ba 0x2b2e060810c9593 0xb5a557caaf0f11 0xddc36048339066) (w 0x131a566c3f307de 0x2b3e316862b0796 0x9ba568c7190b39 0x217c4a64ad3844e)) (q (w 0x20a2398c3670e62 0x2892226c439089a 0x7f42be48298c4a 0xe5e237839690bf) (w 0x253600f80210a09 0x289640185b70bf1 0x291a56ac5750c5d 0x13743e34a4791ba))) (q (q (w 0x2b5e26e859a8f8f 0x90256cc5c512a5 0xefc12b854d05ba 0x28542b586290c56) (w 0x17142d685ab0172 0xc64315454d8bba 0x214c12a818f0ada 0x2e42a6860f1252)) (q (w 0x17742e285ad0b56 0x151c1e0854e8a9b 0x2b6e18287728783 0x265a51fc5dd147d) (w 0x15a42a349978896 0x2b7e42087a895bb 0x1fba570c165013a 0x13644cf4ae38c8e)))) (q (q (q (w 0x7f4211863b05ce 0x76c1e0854f0a8e 0x183c12a818f10a6 0x16ac05c8a3f1252) (w 0xb9a4cfc5dd0b5a 0x217e1e0854710be 0x1176179845d0c6d 0x73e0e786570d1d)) (q (w 0x82c1038047138d 0x74c55581d3138f 0xc3451fc1d305ce 0xb9c55589c695cb) (w 0x126c21d842a95cf 0x18ac22185d68937 0x24f44244ae98c5e 0x7d417248498b5a))) (q (q (w 0x9dc1614aeb85d2 0xb8a576c1b904aa 0x6e41034aef84ba 0x2bce18c80a695e3) (w 0x18a224cc4990bad 0x15c44c74a399472 0x75c2b6854695eb 0x74c48782e695ef)) (q (w 0x2bbe12a8aee95f3 0x175257dc1b90409 0xe444d644998932 0x26b62b2858c8bab) (w 0xf7a57ec4270e35 0x69c1424aff86b6 0xaec0c74b018bde 0x9141724b03856a)))))) (q (q (q (q (q (w 0x17143154b0591ca 0x26c1e4806c960f 0x8e440f4b098126 0x2c2e1e58578903f) (w 0x153a586c1df1535 0x16d44dc4b0f83be 0x2c46578818e9373 0x106a589c30d0616)) (q (w 0xaec1a6441b8706 0x2c5e21385ae962b 0x16bc0ef85e509c5 0x2a8405b8aab0b62) (w 0x18ac585862c8b63 0x832585c2611543 0x2a324a6c94d0356 0x1f40044b19833a))) (q (q (w 0x133c1c889a69637 0x244e00e8912934f 0xa0c13f8abb9576 0x22342634b1d8c72) (w 0x2c7e22189dd078a 0x25fa590c1d715b9 0x2c8e306860f0706 0xeac592c12d094d)) (q (w 0x103c1a98410964f 0x10461ab840c881f 0x1ad4594c055101d 0x2cb60fc82069657) (w 0x2cbe106804903c9 0x2cc60dc818915e2 0x13922c1c5090b05 0xcc0854b338b46)))) (q (q (q (w 0x2a2e18d8a8a966b 0x131a59bc311068d 0x2c7c3174b39878a 0x15c44f24b1f8c56) (w 0x2cf627a82069677 0x2b762c681f515ba 0x4d259fc06f0415 0x148c2c84b41809e)) (q (w 0x2d1646e83589687 0x24a25a3c2af14fd 0xc7c1a34b498bc2 0x1d2e3a583589697) (w 0xd1a5a6c1650695 0xe4424a4b4f84aa 0x2d4e204835896a3 0x10ac4f0800506d9))) (q (q (w 0x18fc2a9871496ab 0xe0c1bc88088e2b 0x2d5e28e84fe9013 0xd325acc4570415) (w 0x22dc3ec4b5b82ca 0x21c643887a896bb 0x2d7e4ee83290c65 0x205e26e88170e8d)) (q (w 0x96c2d280b9048d 0x118c1bd802496c3 0x2d96191834696c7 0x91a024c049040d) (w 0x91e141827f0162 0x2d9e20986e714f9 0x832427c1e1109d 0x110452340498092))))) (q (q (q (q (w 0x291e309808b0c1a 0x22a5b4c1bd0419 0x179c5614b6b8a46 0x28ee0b38a3a9587) (w 0x2db6271819f031d 0x126a414c4431051 0x135443e449b816e 0x2a7e0bc8a9e90fb)) (q (w 0x22a25b7c17d0e49 0x13644cc48a98bba 0x29662ee8a589333 0x260250fc641143d) (w 0x17a456c498189a2 0x199631e866495b3 0x2682380c63f0e01 0x75c10549a18bc6))) (q (q (w 0x2c060748b0096e3 0x26724a4c4cf1291 0x133c4d8499d89a6 0x1346268883c9363) (w 0x292233dc4d90cf5 0x18f4461483d89b2 0x29262f38ac49187 0xec2557c333155d)) (q (w 0x136439843b189b2 0x2b160c48b6a8e63 0x24ca406c6431019 0x17bc4c149338c7a) (w 0x1c1626787049307 0x2b324d2c4d31349 0x18f43764acd89ae 0x26662f589988ddb)))) (q (q (q (w 0x1572553c5dd154d 0x11ec41e455d8c7e 0x16c611f85b0907b 0x1132563c007158d) (w 0x95c5a7444d8896 0x1cd62678734969f 0xda24e8c64113a1 0x190422e436989b2)) (q (w 0x204e31e881288bb 0x8325b5c1f90af1 0x199c03d4b73833a 0x176c2d6407b8ca2) (w 0x744ea4651927a 0x27560d38a0e8ccf 0x4d600180050269 0x13b2304c6090b19))) (q (q (w 0x13e45524b7589ba 0xa845a54b77804e 0x2de60fc81e49697 0x2de25bdc54100a2) (w 0xd1a5bcc2070092 0xa840c74b7d8542 0xd4c2bd4b7f854e 0x2e0603788e68af7)) (q (w 0x16325c1c3bd0759 0xdb42354b8596f2 0x6a40cd88d6970f 0x14be2bd852e9713) (w 0xa0c2f181a91645 0x1344e3457b8bc6 0x13fc4f985309717 0x1f8c28487f2971b))))))))) (q (q (q (q (q (q (q (q (w 0x1d4c1fd87b88fc7 0x2b262f68ac887f7 0x2e3e2a383c10af9 0x1f7e3ef85090fe1) (w 0x1f6e3ed85090fcd 0x14f23f8c391092d 0x10e40874b918722 0x2b9a5c9c0c30176)) (q (w 0x7745734b9583be 0x2e660578136972f 0xb9a5cdc14102fd 0xc2c0c74b9d808e) (w 0xf8c2a24b9f861a 0x2bc1724ba18b1e 0x26f62b289bc9747 0x2ce2440c0e51101))) (q (q (w 0x212259cc58f0b96 0x15c43174ba58476 0x15c424c8a44974f 0x2ea60fc82e28933) (w 0x2dfe1a28a3f16fd 0x2dfe5bf8b9f0695 0x2e325d5c1df0a8d 0x63a5d6c5ed0352)) (q (w 0x19fc3594baf8462 0x2ec615d83468d67 0x17e2519c4431465 0x135c2554bb38a12) (w 0x2ede09784a6976b 0x2eba5dcc5e90b5d 0x2eee17482e7062e 0x8ec50480230501)))) (q (q (q (w 0x2c2e0c68b0a977b 0x119c2368379107d 0x2ba453585d6977f 0xdac2814a6b9542) (w 0x10fc3074bc189c6 0xdfc3094bc38b9e 0x66c10343818702 0xba4023890e978b)) (q (w 0x6a40244bc785c6 0x14be297808a9793 0x1992255c38b0955 0x187239cc63d0e72) (w 0x1cdc4dcc4931372 0x2f2e3a4880f0dce 0x153c22b83e30111 0x2f3e09889c6979b))) (q (q (w 0x251a5e8c5e714c9 0x89c1384bd38576 0x2c465778b1097ab 0x251c5e982b5031d) (w 0xa94157818e928f 0x2f5e18a82e497a7 0xa0a5ecc2c10c1d 0x2f6e31c82ad0336)) (q (w 0x19e603a867909a1 0x1dc25eec19d040d 0x57c2688bdf822e 0x2f8e191818e97c3) (w 0x2f9e1a38be5863e 0x18325f4c6230b19 0x1f0a5f5c5dd0b8a 0xd1a5f6c7b90722))))) (q (q (q (q (w 0x2fa65f3852317d2 0x148c5f485e10c19 0x4945ef4be797ce 0xad42b8818e97bf) (w 0x18aa5f4cbe70576 0x2c0c5f34bef8622 0x240d7804897e3 0x6440e3820697e7)) (q (w 0x16343028a4497eb 0x2fa45f8832317ce 0xc00f890897cf 0x2fa608c876a9213) (w 0x1d4a484c909035d 0x2efc252416d82da 0x2fc626a84231256 0xdfe1bb837f10f9))) (q (q (w 0x28ea43ec63f0e8d 0x8e44f64bf7822e 0xa3c0b7833e93db 0xb5c01e81d097f3) (w 0xf3c2be4bfb85aa 0x2ffe071800897fb 0x147453b4c0181be 0x21c42e888ba9807)) (q (w 0x301e49d8772980b 0x1fb2604c4bf0c59 0x902605c6470c8a 0xa4449b4c0d800e) (w 0xb8c13b8206926f 0x2ee611d8bb8981f 0x2cb2480c18d1201 0x12b40a94c118352)))) (q (q (q (w 0x26ae17f89aa9827 0x1c9a60ac1c70a75 0x16d452f4c1794a6 0x30661d5854e94bf) (w 0x66260dc23705c9 0x7745e340138026 0x30764f98358978f 0x233a60fc1e10415)) (q (w 0x241c29c48cf80fa 0x2a561d28a949843 0x1afa611c0870419 0x48432446bf874a) (w 0x2d5e0cf8b56984b 0x22a2b0c67d0ac1 0x21f233ec85d03f2 0x18da43ec5531842))) (q (q (w 0x14d424a4a7594ea 0x71c10545358c3e 0x223c45689b8984f 0x30a6037820c9373) (w 0x58a597cb2f1551 0x183a615c2d910de 0x1922616c5c9056a 0x27944ee4c2f81b2)) (q (w 0x2522618c5710c5e 0x7c5524c338dc6 0x30de21985c2986b 0x96e12b825b0c59) (w 0x1a940e388cb15a5 0x30ee2da88e29873 0x2cc261ec5c50c59 0x2eca61fc1c1135a)))))) (q (q (q (q (q (w 0xdc42894c418c86 0xd621b8c4ed09e2 0x144e2c788dd0796 0x194c612c11d1849) (w 0x30be06b8c2e9887 0x167a622c2b50691 0x153261bc59b186e 0x2e41204c4789c2)) (q (w 0x13842e58c1c9893 0x10fc2894c1d8bca 0x16442b98a128a27 0x101c5a945738b1e) (w 0x2625a9c5731427 0x12455d4c4b80be 0x2aee0d48ac904fe 0x3136130825d0c55))) (q (q (w 0x2a5a58ec0491639 0x313e0cd8a978092 0x2fac61e838313b9 0x15ac60e4383912e) (w 0x17f421b85c0983b 0x1c342b145c18bf2 0x145c20485908bfb 0x31461ae84ea8e1b)) (q (w 0x1632629c1c10b19 0xa443b44a47948e 0x8be389822e8ed3 0x2802389ca87030d) (w 0x18e40704a0183ba 0x296052822e81c3 0xa34117c2150685 0xc26359830898ab)))) (q (q (q (w 0x291a359c4e10781 0xa243294c578a46 0xb9c55b82e898b3 0x149c3094ab783be) (w 0x7f442e4c5b86b2 0x315e31c8c5698bb 0xb9262fc51d0a05 0x1f4a630c1470282)) (q (w 0x10145a14c638c7e 0x319e0e9820a98cb 0x1d663b28a830eb1 0x1c5e3b287170eb5) (w 0x1d962e882b70c1d 0x19343344a838c72 0xa8c0c740db81b6 0xc645d44669855a))) (q (q (w 0x18e433482809753 0x2e9e18c8ba68cd3 0x1d3e3aa82910e9d 0xeba3aac5250b21) (w 0x152a1d7c0510a82 0x111c12c43ab8756 0x31a602381368a83 0x2ab2384c6490e11)) (q (w 0x2bfc2344c339866 0x31ae5d7866895ff 0x2ad2636c21d0ddd 0x15942a589db13ca) (w 0x31c63308aac98df 0x54a639c1d905cd 0x1409b4c7580be 0xc40494c778006))))) (q (q (q (q (w 0xb9c0fb814c98f3 0xc5c6394c7b862e 0x1bae31c86ea98fb 0x53a625c4051895) (w 0xca463a4c7f80c2 0x3206291861298eb 0x320e25c80c7029d 0x2b5619484c315a9)) (q (w 0x29fc44b81bd048d 0xc1b642478c72 0x28b253fc3ad08d2 0x8ec33442ad855a) (w 0xa8c11a88808cd3 0x32160938008945b 0x252643c5b70fb1 0x6e427f4c8980ae))) (q (q (w 0x1bba645c6390382 0x28dc3344c8d844e 0x18e415f8c808cd3 0xadc2e4860e9903) (w 0x32462b38988991f 0x1ef63dd85530f79 0x1efa3b4c7690ef9 0x22a649c7850522)) (q (w 0x53a64ac58d03fa 0x214a64bc32d03f6 0x214e2d585ad0172 0x31242d64c998c72) (w 0x19da624c6390b56 0x168c3154c9b8c72 0x7f42a34c9d85c6 0x32862938358993f)))) (q (q (q (w 0x12a262dc69318b5 0x21cc30c4ca38826 0x329e1918498994b 0x26961c881191349) (w 0x32a606f842708d1 0x432655c17d0695 0x2a72656c45b0896 0x45c4ce4a9d863e)) (q (w 0x32be0b281790ee6 0x2a82658c1690ee5 0x25da659c18d0b9a 0x275a4bbc639146a) (w 0x2ce43174a358aca 0x32d60bd8b149673 0xd1a653c18d194d 0xefc0294cb78642))) (q (q (w 0x32ee27d846c9973 0x32f63d181250f99 0x26ba65fc3c50989 0x3a40044cc182f6) (w 0x24cc3f54cc381ce 0x27823f5c7ed0fde 0x33161b38999087a 0x2092663c36708d5)) (q (w 0x171459148258646 0x3326284881a9647 0x332e0c485190115 0x33363b581190f2d) (w 0x1dc206ec0dd0465 0x2582119c94b0ffe 0x7fc5fe47718aa6 0x300e2ef8c0297fb))))))) (q (q (q (q (q (q (w 0x1cc263ec12b18f9 0x178436247318bd6 0x2c2e12e8b0a8d8b 0x329a4bbc51d12ed) (w 0x2c45d14ca797ce 0x24e649c8bc09747 0x160a5e0c5e717e1 0x63424c45838c86)) (q (w 0x91e15782468933 0x33124d2c1691349 0x17745914bf189b2 0x2fce0c48bf29647) (w 0x315a269c4d31395 0x191c19e49cb97ce 0x13842f285aa867b 0x2ef62f48bbc8bcb))) (q (q (w 0x29024a9c5e912a5 0x17b455d4a418bba 0x2d462678b509577 0x91a5d2c5e91749) (w 0x17ac5f842478316 0x24de322893697e3 0x30c22c2c63f0b09 0x133c33c4c318652)) (q (w 0x10461aa8410899f 0x199e33380211571 0x163a33cc1f9031d 0x154c3e84ab98ae2) (w 0x206c49987e298af 0x1f6446f87388fc7 0x1f12662c7d70faa 0x2282667c7750236)))) (q (q (q (w 0x1f8c3ef4cd18336 0x14bc46b47df9036 0x1f8e65887528a5f 0x2a5a3efc7df0fd5) (w 0x59c3b947eb837a 0x232e46584ec9963 0x1b8416b89bb14f9 0xa9c55d46e18d4e)) (q (w 0x29f621184a09377 0xbec669c11705ad 0x335e0248cc299ab 0x2da24b1c9630ebd) (w 0xa9c0c74cd980de 0x33765b2818e99b7 0x307a66fc19b0091 0x1bd442f4c1f80fa))) (q (q (w 0xa1405c8a0e90bf 0x66c57d8a08941f 0xc5418c8047031e 0x8ec0ee883505d2) (w 0xea603f83a895f7 0x338606081770211 0x544671c327031d 0xc401989dd18ea)) (q (w 0x305c2e04c758182 0x305e0f08c188b83 0x129260cc41d0b5d 0x1fc43d24ce5897e) (w 0x2523f8c7ad0f4e 0x12fc3be4ce78066 0xd5421c8b8699d3 0x14452544398856))))) (q (q (q (q (w 0x10e621c871a9497 0x263a117c29d045d 0x189c4f8498f8ad2 0x25d605c897493e3) (w 0xde61bc837d021d 0xd629280350711 0x2e1e05a80b70b65 0x2e421f1c3e30759)) (q (w 0x24942624ceb89ba 0xcfc41082d699db 0xb6235dc6bb0d5e 0x14333482190ae) (w 0x30662e58c188ccf 0x16ca677c0c902a9 0x17a411e8cf1884e 0x17bc0738ac099e7))) (q (q (w 0x33d61bd836c9583 0x1ae2059c0b30011 0x10744cc4cf7884a 0x21d41df83b099f3) (w 0x28ce519891499f7 0xd2267ec50f030d 0x22940ad4cff9606 0x1c5c3c148a597aa)) (q (w 0x190c31e87ee8e2f 0x1f045a887cc8fdf 0x1ccc5a84d018fd2 0x34165bc858e9a07) (w 0x341e010801d08d5 0x1ed42a9863f0ba9 0x1db43d387ad0f4a 0x1fb22eac0550f5e)))) (q (q (q (w 0x1d32684c63d0c7e 0x124a0b8c17102d6 0x1b8c3a6c055024a 0x1ccc3a64d0b8ffe) (w 0x32fe2088cbe8e67 0x1f443af8bed14e5 0x3544ac4a738f12 0x343e0b6875e9a1b)) (q (w 0x34463d4816f0ebd 0xbcc4c088730e01 0x1f4c3e187d117da 0xc746224d138f52) (w 0x309e0378c26988b 0x20bc48384d10a76 0x154c4c086e90dca 0x1f4c3e187d117da))) (q (q (w 0x1db40b3875a9a2b 0x1d5e0b787568eb7 0x2f2a68bc0d512b9 0x1fe25e5c05518da) (w 0x1fe602a8bf901aa 0x1312441c8831371 0x1d4a5fcc35306aa 0x27420bac75f02ea)) (q (w 0x1b8c5a849d180aa 0x34660928bca98db 0x346e1798871095a 0x131439dc3c50e75) (w 0x2268fc9251a3b 0x83402484690042 0x346e2f38d1a9a43 0x4946814d238f86)))))) (q (q (q (q (q (w 0x348c3d387a50f5a 0x348e02a8871095a 0x3496040823d0011 0x27e427083cb19d9) (w 0x1adc353888299db 0x346c3d446b78d6a 0x340c3e848838f86 0x1cca681c0550f72)) (q (w 0x25c42c64d1b8826 0x349e0b289c092e3 0xbac4ce89ef0ea5 0x49431b8bcb105e) (w 0x110c68e4d2980aa 0x349c6944d1d9342 0x132425687b91796 0x4942f388831a4f))) (q (q (w 0xa1c10e88869a53 0x1314221860f0b5e 0x35468584130e76 0x5e43a9875f00ea) (w 0x1e2426484ad02f6 0x63a68ec0551a3a 0x311658a89af188a 0x1ee42f384c91a3a)) (q (w 0x34740b28c449a3b 0x220c2648d29116e 0x14058895e9107 0x220e44187c2916f) (w 0x1f625a3c523168d 0xbcc3d648839106 0x1d0c4568bcb16a2 0x1a765e5869d00aa)))) (q (q (q (w 0x297e16b8a5f0c39 0x2f2a34ec1250d39 0x1ada5e5c2fb0236 0x179c68c46b780aa) (w 0x347617987a8988b 0x220c2568d09188a 0x34a62138240988b 0xa5614a819304e5)) (q (w 0x31140928d091a4d 0xea622c8830bce 0x61c3e2868306ba 0x15442af85bf13f2) (w 0x187c30e834f07f2 0x223c3688a05067a 0x18dc3a187490d7a 0xbcc3db8533095a))) (q (q (w 0x1f2c3e48d0900aa 0xcf662287c28077 0x33b42f384ad0d39 0x347430e434f8bce) (w 0x223c5fc89150b6a 0x179c256834f0e86 0xd3e02a833d1106 0x2d422afc0b10db1)) (q (w 0x2202341c553194a 0x21cc5a8469d8562 0x19043d746d98e02 0x220c1a787c58c7e) (w 0x182c27985aa869f 0x33046878a7290e7 0x183c15a82bd031e 0x281660185e71342))))) (q (q (q (q (w 0x63a622c1651a29 0x17246228ca5935e 0x300c2648ced140a 0xd3c44185e7095a) (w 0xad46944a05867a 0x268430785ab0b5a 0x2c546524c038bce 0x32962698752988b)) (q (w 0x5ec0b28d27824a 0x17243dc8c451a53 0x28142648bf9122a 0x179c19e834f1106) (w 0x1f643e1888318c6 0xd3e3f787f2867b 0x1f4a3abc16b0ead 0x21c468c488398ae))) (q (q (w 0x262502c5e71a3a 0x19840b6816300de 0x1e2406a874912ba 0x311602a81251a52) (w 0x2a7c4d78725031d 0xec3d34c5782f2 0x315c691873b140a 0x2fe426484ad090a)) (q (w 0xee19e843f098a 0x162c27186030b55 0x9541a4458b9286 0x32d417585af031e) (w 0x343c36c85b51982 0x3454092868302ca 0x25021a4c7d10fa6 0xd243e14a058722)))) (q (q (q (w 0x162c68987b90992 0x1fd421f84c50796 0xec23f84ad0896 0x318c2f3833d1246) (w 0x179c22587f50b16 0x10fc49184c50796 0x144a1a4c03b067a 0x2ccc2bd458b8fea)) (q (w 0x28741438b338502 0x4943fc86b70f12 0x1ea43af82f302de 0x12b4438858b0f86) (w 0x33b401d847f08aa 0x179c52b83490a8a 0x248c26283cb17f2 0x2cca35bc33d087e))) (q (q (w 0x18fc6224b338556 0x1f0c3dc875f0fa6 0x151435b85131666 0xec23f834919da) (w 0x1fd452b83cb079a 0x11542648bf9098a 0xcf421f85e71246 0x302c3d7403b8fb2)) (q (w 0xd9441d433d9166 0x144e39a87d08693 0x1ade3d4816b0ee5 0x20ee3e88bed1301) (w 0x22ce55e80b10b65 0x1543a188ad1075 0x2cce45d84ad1077 0x572605c855040d)))))))) (q (q (q (q (q (q (q (w 0x42a622c055110a 0x1f0a689c0c101be 0xa4434a4d159666 0x34662b289e48d2b) (w 0x34643e987fb0b81 0x185419f834305da 0x279c26345c18fae 0x348e4fc84e10796)) (q (w 0x4fc19f824f0d29 0x19b435e80a103d2 0x255c3778a750e7e 0x15417887430c6e) (w 0x93e2ca84ad0ee6 0x27e43108d1b0bc9 0x179602a803b095a 0x1e4148829f01b5))) (q (q (w 0x13442e080a30726 0x1af4395874d1302 0x203c4ab88ad0cc2 0x17943a187490c6e) (w 0x1ea4092824f13ba 0x12b445d87b90fae 0x15468a803b0b2a 0xd4c528424f8f86)) (q (w 0x33c510874c8727 0x1543a4895d0dce 0x15449a87728b83 0x2040c880288cdb) (w 0x242768c0106ca 0x25ac2a584db03c2 0xf544b946958066 0x154431085810b56)))) (q (q (q (w 0x34643e987fb0d2a 0x1d344c084130716 0x344c38886e70dee 0x203c3a487450066) (w 0x17940b787cf0ebe 0x12b43e187d70f52 0x1ee445d81650bce 0x130468a835915be)) (q (w 0xec12786b70986 0x191c399424f80aa 0x1543e187a90fa6 0x1b8432388e887ab) (w 0x1dcc3e9812505e2 0x15435b87c30f52 0x116c2af86ea8bcb 0x179c43984688abf))) (q (q (w 0x12b428a85e48c43 0xa1c2f385c50c16 0x1cec26345e5912e 0x138c48a89e70d2b) (w 0x179c2e283930bca 0x954605818e8bcb 0x138c2d68c9904ee 0xb342f289dd0a36)) (q (w 0x171430588971252 0x248c01d824f0bce 0xefc4818a7e8bcb 0x2c1c626818f11c2) (w 0xe4c69189150aca 0x179c2e28929112e 0x11a420983d48e67 0x1ccc4ee852106f6))))) (q (q (q (q (w 0x182c491855f0bca 0x12b412785c5112e 0x93e01d82cd0bce 0x11a427984fb1709) (w 0x30645a782410162 0x179c39d84c7124a 0x22dc2d943d5859a 0x179c1ea84e3157a)) (q (w 0x1a521eac393059a 0xec12783d50876 0xc7c45b824087ab 0x131c58f843b1832) (w 0x348c2b2873b0b1e 0x93c16685e707aa 0x20ea1eac3930076 0x28ec3af45e59172))) (q (q (w 0x15409287730f12 0x2dbc54e88be8e67 0x32923a6c61502fa 0x1ccc3dc874d0fc6) (w 0x22e409287490cc2 0xf543e180550076 0x5e453943d5849e 0xc94256834b02ca)) (q (w 0x1f0c01d824f07aa 0x1e2468b875e8e67 0x315c5a688b900aa 0xec19289dd1a32) (w 0x93c1ea87330f86 0x2cb458f8d0487ab 0x26ec0d48be5031e 0x1cec263892509c6)))) (q (q (q (w 0xb341c985e71696 0x6f458e47338076 0x2c7c5f289ad054e 0xec39985650b1e) (w 0x12b42f247338726 0x28b45ed8cdc8bcb 0x1f0a3a6c0e50552 0x9c61448738bca)) (q (w 0x1704417836d155a 0x1dcc3af81670c6e 0x12b43a680551172 0x21cc69183930bce) (w 0xec12783d50e66 0x63a2e0c7c31246 0xc942018b4b1862 0x17041ea824f0076))) (q (q (w 0x22e469387b887ab 0xec19289ef169a 0x1f0c1ea824f0b82 0x118c2af846887ab) (w 0x146c27983590876 0x209458384e30796 0x300c15a818f17ca 0x171444b860b1252)) (q (w 0xb342f3824f07aa 0x255437743d58076 0x46c1788413101a 0x1dcc3e9866d0f9e) (w 0x15419e87d70f52 0x100e66487ce867b 0x2ccc691873b0679 0x179c237803b095a)))))) (q (q (q (q (q (w 0x1f0c1ea843f098e 0x202420187d2867b 0x1d7c14f883b13fa 0x22ec23787d70f52) (w 0x202c4ee84ad00aa 0xf5401d833d0986 0x10fc34a433d8f86 0x130c5a2440387aa)) (q (w 0xec1ea843f0806 0x1cec49044038bca 0x1bcc26d8c508a37 0x10cc39586f70b56) (w 0x203440787450b6a 0x1f3c3fd83b50826 0x12b469184c70cda 0x11bc30a85e70b2a))) (q (q (w 0x1f4c45c87d7087e 0xf5420187b90a36 0x33222afc0550076 0x277440487cf138a) (w 0x22e43e9855f064a 0x11bc20187d70a36 0x15401d833d07aa 0x265c271433d8f86)) (q (w 0xb5c10e88a90b5e 0x46c5a886e90cc6 0x179c3dc87d10ee6 0x10fc56782eb0b8a) (w 0xec1ea833d0b8a 0x46c3704403895a 0x138c28e89468a37 0x100c3e1455f831e)))) (q (q (q (w 0xcf423d803b13ba 0x2d9c357440387aa 0x71c12b82d90b5e 0x148c2a588e1031e) (w 0x46c17585c510b6 0x142c1ba45c180aa 0x3bc36483f906ba 0x268c1a0833f14a6)) (q (w 0x2f405f85c10fa6 0x1b8435a866b027e 0x1f3c3d4811b02e6 0x179c3dc875f0ee6) (w 0xbac23f85c508de 0x15428d40bd80aa 0x1bc06a8c2a817f 0x152c5b48789038e))) (q (q (w 0x2fac591863b163a 0x1dcc0c7811b0576 0x20945f385e70ebe 0x2f418f80550b8a) (w 0xefc3e182eb08fe 0x2b3c1da83c50796 0x10fc2568d23098e 0xf5419e803b0b8a)) (q (w 0xcf423d89dd0806 0x1ed201dc03b07aa 0x2f645787f30c8a 0x2612077c7570eb5) (w 0x1dc439a83990b6a 0x1d7209fc3910e86 0x15409f4173853e 0xcf6684834e827f))))) (q (q (q (q (w 0x1f043bf89490fd1 0xdd60e9818e869f 0x318417383d58472 0x1e640a3c141028e) (w 0x100e65f85910a32 0x1e6223dca0114d9 0x33c57f450b8076 0x1d1c4ac84130d9e)) (q (w 0x1d4c1c880750e6a 0x146e02a87b90fa2 0x3642df871316a1 0x24c41088215115a) (w 0x24dc3a1895908de 0x1d4c3c488930a36 0x1ea43eb87b90fa2 0xf54172421180aa))) (q (q (w 0x12b4108421585ce 0x2c421eac5e710e2 0x394004890103ba 0x2c041428a0901ce) (w 0x146e2f3823b0352 0x142c28d83d50fb1 0x2a321eaccbf1286 0x2c5c00445c18356)) (q (w 0x67c554804905ba 0xc4c48e818f0bce 0x1796436847b062e 0x11ec18b893f10ba) (w 0xf54335c5c110da 0x2b7a1eac4c90a16 0x132428583d50cd6 0x31b40af43d58f86)))) (q (q (q (w 0x3a4265466b80aa 0x134642466d835a 0x347a34ac835147a 0xf561ea84e30bce) (w 0x63c6608403135d 0x16bc2718b4f1996 0x131421d8443124a 0x100e01d85e70e76)) (q (w 0x1e243af8d0d0ea5 0x1322370c0551a1e 0x11ea1eac3d50806 0x1f62201ca01190a) (w 0x84605e8adf0422 0x146c10885c10bc9 0x132425685e70f32 0x116c26542118076))) (q (q (w 0x14741ba820e88f7 0x6ac2348503003a 0x2ec004437586d6 0x168c578846103ba) (w 0x147449486130a06 0x52c18b818f033e 0x29041ba84030286 0x1ef429c41438bce)) (q (w 0x1f420a5c7c10f76 0x1b94483814b0e0a 0xb8c08a81c70926 0x52e02a84db05ca) (w 0xdd61898317031d 0x16a42d089290296 0x179c25681430826 0x63c0e982008287))))))) (q (q (q (q (q (q (w 0x100c0d589390a3a 0x146e0cf8c5e8297 0x146c0c783170295 0x114c1e583cd1482) (w 0x21a40a18a150896 0x63a0a1c5e70f32 0x2534201831716ae 0x179c3cc8143154e)) (q (w 0x132410883d50076 0x52e44187d88287 0x8ec5e981a304fd 0xf3663e818e8423) (w 0x14c20a1c1430f85 0xdac0d58503132a 0x179c3cc830f0806 0x50c01d83d517f2))) (q (q (w 0x26bc67f451d8992 0xc3c5d882150282 0x50c28e87990a63 0x25f20a1c4c90076) (w 0x144c3dc451d8102 0x261c209833d095a 0x50c271892507aa 0xae44b241438bce)) (q (w 0x50e0a187c2867b 0x1e742f384ad027d 0x1e8c3cf863f0f2a 0x1f1457187b48bcb) (w 0x1f4409f87d28de7 0x179c3dc86f30fb2 0x179429884ad07aa 0x50c1ea84c90076)))) (q (q (q (w 0xbac573413f8f86 0xf561488143867e 0x14c61e583bf1145 0x2a9403e8cbf0b21) (w 0x81c105819d0012 0x9c22f2c98f031e 0x1e2444986f1131a 0x1d1437b869f0f9e)) (q (w 0x1f4c3eb8055017a 0x2f41878ae6817b 0x87411c823f0bca 0x10fc5dc85af09b6) (w 0x131421d8443124a 0x179c0ef8ced0a62 0x2f6285813f0992 0x179621d843f0049))) (q (q (w 0x1bce21d84431771 0x31ea382cc630fb1 0x8fc0a3818f138e 0x110c52085af1252) (w 0x131450a843b088a 0x51e2f381df0a62 0x110c520892917b1 0x8e440044458876)) (q (w 0x1e640a384c8898b 0xee01d813f017a 0x2e4205ec30f1729 0x241c26d83d5038e) (w 0x18dc3a385ab0d7a 0x4fe02a87350826 0x1543b989b30fa1 0x1ee43e188bb028f))))) (q (q (q (q (w 0x348c01d43d5895a 0x20c438784688993 0x21141388191019e 0xa440a186b50276) (w 0x10fc10e87d703be 0x14c4263843b1832 0x22ec1c9803b0bce 0xf54264850b0f12)) (q (w 0x327209dc7a90d6e 0x32cc0c781d3165a 0x253449c85170a3e 0xc6c2f384030356) (w 0x104c28987c287ab 0x12b446e891308d2 0x2072289c3650bce 0x1fec09f880f0b6a))) (q (q (w 0x1f443eb88930fa6 0x144c02a88bb0f86 0x1ee420188bb0bce 0xec18d89dd07aa) (w 0x1e24256850b0276 0x27b45b9818e827f 0xf5404084e318ce 0x2b7c18d85e70806)) (q (w 0x4ec28589dd027e 0xc6c5ca413f8076 0xec09d850b027e 0x51c3dc413b8f52) (w 0x24bc52a413f8f86 0x24410641478622 0x63c28c81b90b22 0x1cec2638c190472)))) (q (q (q (w 0xd1c16485e702fe 0x144e188834b0622 0x144c09fc8b9027d 0xec285813b095a) (w 0xf143a5813e8a27 0x144c27189e7098e 0x4fe1c9803b095a 0x4fc1a38a3f10c9)) (q (w 0xec285813b0622 0x1e24443875e827f 0x31845b9821d00de 0xa1c1a589ed031e) (w 0x2d341a384e315ea 0x27742f3840307aa 0x142c09d8311027e 0x1ee21eac0550076))) (q (q (w 0x22e41a5817b0dc2 0x4ec188813f07aa 0x21921eac03b0a16 0xf540bc8965135e) (w 0x4fe09d850b027e 0x4ec1eac3111729 0x4ee09f803b0a16 0x4fe4f6853f1899)) (q (w 0x1f443e989a50ea5 0x1112289c7c30ee6 0x146c2714445887e 0x24a422584530b56) (w 0x2b3c18a8319031e 0x11162e285e7088a 0x63c28dc319147d 0x111423f8a831252)))))) (q (q (q (q (q (w 0x171428585e71246 0x1baa222c03b0276 0xb74494851f8896 0xc641df854b031e) (w 0x2b3c2638627062a 0x2912370c5c50bce 0x24a448a818f0632 0x1b8421d843f1482)) (q (w 0x111426489230726 0x4ec2e2850b0bce 0x31dc075443f8076 0x2b3c48a843b0c42) (w 0x19e44fa8aab0726 0x225c49482b5057a 0xc445f783cb142a 0x142c2f3843f17ce))) (q (q (w 0x10fe01d813b0b8a 0x182c2908b6b15cd 0x17142f3831b142a 0x15b429f8b10888b) (w 0x130c1c184450a9a 0x1304521831b13ba 0x142c09d843f0986 0x13441a413b8076)) (q (w 0x1a1409d4383947a 0x2bec66184ca887f 0xe0c09b44458352 0x33cc4a9891d147a) (w 0x142c01d844509c6 0x2c0434a44458276 0x8ec222831b0993 0x111609d803b0a16)))) (q (q (q (w 0x131a310c319146d 0x14c609d86f30a62 0x19a40d0813f0595 0x20d40748bbd0996) (w 0x10fc298831b0d2a 0xec2f384450a16 0x77c222413f8276 0x4fc285823b14aa)) (q (w 0x63a09fc13b0076 0xe0c18a83190422 0x109c2f3866d0012 0xa020d0c5c51772) (w 0x18845e9889708a2 0x8ec5dc81a109c6 0x142c2e285e715b2 0xee01d813b027e))) (q (q (w 0xec01285e516a9 0xb5c35886648277 0x2c040738008827f 0x23aa073c5ef050a) (w 0x2b241428287043a 0x1540ae41a18352 0x58602a816082bb 0x58a0afc05502bd)) (q (w 0x15424a416380aa 0xb2e02a84928423 0x125a1c1c0550921 0x1541ed443f80aa) (w 0xf7e02a83de87b7 0x24ca222c05511b5 0x1544a5445180aa 0x124e02a88368923))))) (q (q (q (q (w 0x1bb224ac0551261 0x15431b449780aa 0x14c602a87448a17 0x1d22310c0550e85) (w 0x1543a3463780aa 0x19a602a896c8ccb 0x1172336c05512ad 0x15438a445d80aa)) (q (w 0x1a5602a88168d0b 0x20322ccc0550b31 0x15451d46b180aa 0x1bae02a89608dc3) (w 0x1ce2376c05517c1 0x15437746f380aa 0x1c3e02a8bf68ddf 0x21f2389c055126d))) (q (q (w 0x15429a471580aa 0x161602a85848a6b 0x26e2399c0550e7d 0x15453a473980aa) (w 0x1d0e02a88868e7f 0x1f7a3a2c0551919 0x154664474780aa 0x1d2e02a87708e93)) (q (w 0x8ca3a6c0551989 0x15440d423380aa 0x1d7602a87f08eb7 0xa0202ac05512b9) (w 0x1dc60c78baf15de 0x1dc40cd8af10505 0x1dfe63886368ee3 0x29da3dec5f111f1)))) (q (q (q (w 0xaec53c87c58a46 0x1f7e5f3818b0a46 0x24a23f8c0790149 0x177461647f38b8e) (w 0x1e74619876a9003 0x6ba406c7970f2a 0x832407c20b003e 0x205e0d780490112)) (q (w 0x206e1038c350415 0x20760ae87ff17d1 0x2096351866102c1 0x2cdc18882b5014d) (w 0x74c5818b36906b 0x1d40b04835906a 0x7600e8666906f 0x2bc2333c057029d))) (q (q (w 0x984160483b8a7e 0x22dc26c846690b7 0x21f608b815e90e7 0x291a443c4d51581) (w 0xabc5a3858d14e2 0x331a457c1890a46 0x1fd404e48b789b2 0x20bc28548db8216)) (q (w 0x322247cc16311d3 0x494377490380fe 0x24964478620923b 0x21b2497c0071715) (w 0x40404e49318b82 0xf8a499c061029e 0x22448743e3877a 0x24de03e8c66926b)))))))))) (q (q (q (q (q (w 0x24e631c82a30501 0x97448687f50c1d 0x23ca4a3c63904ca 0x18aa4a5c7a90c8e) (w 0x21c445d8c05128e 0x28ac3e949479296 0x2fb41ed49558c8e 0x238433a87d10d9e)) (q (w 0x1dcc58f8ab5155a 0x2b7c03a8c3113ca 0x1d4c3dc84d50f86 0x1f4c2e78a130396) (w 0x25540c783f50c8e 0x251c45d88711296 0x2cfc33546758f52 0x1adc272865b0fa2))) (q (q (w 0x46c26c824f0f72 0x27c43cc87730f86 0x317419484ad0fea 0x18ac31488550632) (w 0x251c4aa818f0cea 0x1ea432387d31296 0x25a2127c8711176 0x1f4c2b78639142a)) (q (w 0x93c43887a90c8e 0x29ec05346759176 0x89c33887990732 0x1d406a874302c2) (w 0x5d426e87890faa 0x320414387cf0ebe 0xe041bb84fd168e 0x139c3a987b911ba)))) (q (q (q (w 0x284c0e583590faa 0x17442e785c5031e 0x18e42c486750c46 0x15bc2b885511176) (w 0x191c3e985650fa2 0x5d6438824f0f52 0x12046408765031d 0x1b8c37043818c72)) (q (w 0x1f0c3b988cd1292 0x1e2444689dd095a 0x97415285210c5a 0x285431c860f0c16) (w 0x1d7c2b287d1180a 0x1f4c2b8856f0702 0x22ec438824f0c8e 0x2d0c0c742a58f52))) (q (q (w 0x1f4c2b88175054a 0x21c412787a90c8e 0x13643dc41759176 0x32020bac175049f) (w 0x97431642a58902 0xe0631c85d10c1e 0x10fa0fdc1fb0139 0x1c242b145898dc6)) (q (w 0x1b4c417815e8ac7 0x5d60ba863a8c8f 0x5d60ba85e11175 0x232a33ac2b7031d) (w 0x2bbc05346cf8dee 0x1b8e40782068da7 0x1c262e285dd0b5d 0x16aa3b2c21d05b5))))) (q (q (q (q (w 0x7242b1480f8bba 0x1d6438b4563839a 0x21c61ad83de8e2f 0x2d5245dc0070759) (w 0x22d44ce48cb8bc2 0x191c1ed48b587b6 0x191e08a815e87b7 0x1ea24a3c571144d)) (q (w 0x173c5a9494982de 0x13424a5c57116be 0x21722c4c1250b12 0x2ca450149558ae2) (w 0x256643782d892af 0x98c00484210891 0x10862f08a6484c7 0x1ea43cc87290ee5))) (q (q (w 0x20743cb444982ea 0x23343fc42338466 0x5d43d487890ebe 0x25764748232903b) (w 0x2c7a4b0cb2b067d 0x7d431749658aca 0x25a62b8865b0e76 0x25b62cd81f30a61)) (q (w 0x1fe24b9c4210f71 0x77c0a1416f82de 0x161c59487108ff3 0x261664987a492fb) (w 0x186a259c4b31795 0x2b44310498d924a 0x99412b85ae931f 0x75c64f49958c72)))) (q (q (w 0x268e1858346932f 0x134a4d2c1190dc1 0xc3c4f749b382d2 0x2b9c589834c9373) (w 0x1c945cf49bb83be 0x245e48b8664938b 0x101e03084070139 0x184a4f6c0c1029d)) (w 0x28fa305c60b10b6 0x241c332485b98ba 0x154c31f898c93f3 0xaa7)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,1324114368224616471),(14,9076888077435344642183),(18,74357424408491479264772296),(26,4888595568657767060404891605606545),(29,133605495619790),(33,770203506942501000),(36,1360011),(42,576510784042172438),(53,544755278406032920444406988938),(61,2877773149089082458118),(69,1135039612953886892),(82,34456525915544701768908806),(83,8929070911221921120426),(84,534854176828936409132123234440),(85,8117414157133615882380),(89,1040450275071049862),(94,129205569806493),(95,8377244306560908820678865173569565),(109,1992356458997280227334),(110,9076626847213997465747),(112,1004403884255551623),(115,100617260679306),(119,105563586494497),(153,8191340772507713495179),(154,102265051635847),(156,119859250954395),(157,609136020754384720533869150408),(159,309521584070553912365539541018),(161,96720965417136211108495392),(163,76472601740338977031028882),(165,138554573144173),(173,11585073225236054728730),(174,157232310468630),(175,157232310468622),(176,157232310435854),(177,157231907782670),(182,9663946777),(183,4722659249834464329753),(184,85771571175457),(185,8043465029807218630713),(186,1572993),(195,222104838832168),(208,40878446560136000447003977960531427354),(229,132505379938511),(231,2140020494574620327942),(249,3449203),(253,7674696810111240904840),(264,1558296054712582170),(266,1094478076094775450),(269,4132304886632550826000),(271,17833685210871661313736710),(279,96718788480624495413166097),(281,10552519497145680920598),(291,76473745573595479300038825),(295,1826894),(300,116560246309013),(301,139102986346675),(305,4949452703104951727475511396483206),(330,11437526317883373985814),(332,96718788228419618550841369),(338,9187564038826791084185),(342,65288746528717261354746001),(354,1116998273120780440),(356,1116994424628682904),(357,1558296054712647706),(361,7505387856700126030729720984199195),(388,37478951172067865624117276),(407,9298028310144627318940),(414,869297543762387097),(420,9076797995546051813511),(423,856730678146122925657738149979),(424,216059672625224),(436,1107999317854109831),(440,891425031574052344718489354278),(442,103916399558813),(444,7416487435122425118868),(447,133605361328329),(448,9335174020214560587957),(449,1558296054712647754),(454,27506161805062804009533446),(457,121510666248348),(459,1108007564190883911),(460,3416427),(461,1085496717980852429),(463,1139539913509396685),(468,8670969628123867521163),(469,1062978719373934731),(471,130305953980587),(472,8634116677870720508108),(480,129207784546474),(486,842272097640358027),(490,139103993077947),(492,1630361895557636173),(493,2951834876848168452110),(494,1990875),(495,1504245711217672206),(496,1085497266461565127),(497,981899631356141706),(509,113259362263121),(510,1121528812595175628),(513,1094478076094685318),(515,8892253969423082332296),(519,131955422773392),(520,117112015798416),(524,4206317070399232958482),(525,977391632407404710),(528,2040015),(532,8966117539350199099539),(535,9150639008432972570679),(540,4990071994998751012451958110961798),(543,1558295504352788506),(546,70370891841550),(548,11806781000567618994208),(550,119311173279886),(552,563016481593032760),(555,129207784038539),(558,562985691509047338),(573,8966122038550773293222),(576,136903761952921),(577,76171514222288910174363864),(582,106115422855328),(584,1288061931168702486),(585,576491542320398358),(586,576527280542253112),(587,37783396497502685851615297),(588,9335169527061702738093),(589,133055739748507),(591,9298244509315087302825),(597,999919527893614667),(601,74357903600448994974064669),(602,3431499767861029175324),(603,4206235996809310306322),(610,1094478076094881819),(612,8965964399369407316125),(613,1094477526070509718),(614,9335052420824927109274),(615,4722776353870404911121),(616,1288079525166710798),(617,576504185160417297),(623,4206317070399232901192),(631,13208413754460270542886),(635,135805324288170),(645,3539072),(647,13208413748962376736809),(649,8855491117550627061839),(653,16980074669),(654,7674566194725924208775),(655,9335174031209878200498),(663,76171477306278366437277864),(664,3440768),(666,63145347830456800377835441619514777626),(672,134702188167317),(678,9335174031210683580598),(681,563013732679901244),(686,13577366650333038239821),(687,75264635336085756714582188),(688,33853944816841031007174696),(689,2515296122368783587787465577086982),(697,1121528812595183789),(701,9187577558970179969174),(705,13577348635934797389872),(706,563012083009585200),(708,3357676757270472687630),(709,16175046873),(716,576524531696156754),(728,1099011912359174291),(734,76171182131347189529133243),(736,15503335559),(746,5111761502069282085085689812615227),(754,74357424408494228245168328),(766,37480832969660159670714408),(772,1121528814205870265),(773,616568497062287809880083726488),(784,3408000),(794,132506721820814),(795,3506304),(803,157240564908046),(804,213856219643910),(805,11409670183),(806,216055242899462),(807,1139544860908855483),(808,76171477328801312108085426),(809,213308745809960),(810,34456525915544702910005266),(811,222652312666118),(812,224853617901608),(813,1139543212648317098),(814,1085497266394464400),(815,3481969),(816,3514655),(817,3547451),(818,3473536),(819,66496823744058005491163275),(820,576493191252230170),(821,32342160285471891928596494),(822,70370891874326),(823,3383583),(826,1121498023584923801),(827,1121531563521540249),(828,130304208887976),(829,1108004269549281415),(830,76171514199766513991082155),(831,220455571390504),(832,3186983),(833,2596457949340253374254621141884954),(834,563012083009781840),(835,1094504467595583690),(838,3910943954999190028298),(840,70730351788228314701971594),(841,76473745677191467822153941),(842,4722884455657577693222),(843,213310893555784),(845,316949224343213723158590046230),(846,136901480038553),(847,3449143),(850,3547447),(851,3383611),(852,3416379),(856,544999334170386520),(857,1094503917571121322),(859,12886179873),(860,8191345281055680061587),(861,71118687700386891330621947790678556698),(862,3547457),(863,8670969634171249090695),(864,8191340771957957787802),(865,222656742391880),(866,136904768422041),(867,136355885244595),(868,224306009833544),(869,11806479192865622130736),(870,3394610777814538125334),(871,1896108908591505506),(872,3514703),(873,8929070911222122463402),(874,905332938857848998),(875,1801502528748806162),(876,309519165923766794971609792538),(877,70730351783723065270190218),(880,1288059731944095769),(881,126456052400296),(883,3514715),(885,576529479565672540),(886,10552519480646496944142),(887,576493741612089370),(888,13208413754460270772294),(889,563016481593065532),(890,129207784136843),(891,3449191),(892,3481959),(895,16576913525),(896,14020088508102268911676),(898,16913399937),(900,1139547611231568050),(901,132506655146185),(902,132506654941329),(903,1288061932712206361),(905,544971292731113504),(906,563012083009732650),(907,1116998272919207993),(908,3416435),(909,74357424408488180460994694),(914,106114214789273),(916,96718788228419618752167965),(918,2023526),(919,139104060407925),(920,127007485771918),(921,576496490458251296),(922,4722848418613416312911),(924,69290999354743899200632382046886920218),(925,16175046861),(926,13355827335),(927,576493741612023834),(928,65289669010057027776749704),(929,2066283061724913541134),(930,4722884429816101527578),(931,5111781311528574055189794104475704),(932,4722911480553876947000),(933,4722929496602325114972),(934,9298276038912739868732),(935,9150404794861318774800),(938,132505111437481),(939,85772108046369),(940,1116992773347090489),(941,576527279736946744),(942,856725237389638869256136818714),(946,1414228693244788762),(948,9150404801458388541468),(952,9076640358012275736726),(959,576510782230208526),(985,133605361270938),(990,16712130674),(994,9187586566721338089641),(995,8634058074443668545626),(1005,9150639029324163661929),(1007,9187586567272771625129),(1009,10470162465),(1013,1053970418392989865),(1015,138554572284025),(1016,282274207382060619373490593802),(1017,9187586567820849881257),(1018,14832836817),(1019,2629919),(1020,96722736381128480890748960),(1021,136354877808745),(1022,16576823398),(1023,1288079525166710806),(1024,1121529912375124149),(1025,3449209),(1026,3088705),(1027,12482994203),(1028,1094503917571219657),(1029,14564294809),(1030,4746623651378161906564458566909966),(1031,1121530463943147730),(1032,15772115086),(1033,37783396443447394352685081),(1034,3099395317540793450536),(1035,8486430115496465662086),(1036,9076622340864785834134),(1037,128108541165738),(1038,65893541538462498778742816),(1039,1094503914685292725),(1040,1445688469694529562),(1041,74962477695182193261347014),(1042,170976205783054),(1043,119311240405195),(1044,134706416558269),(1045,116562259992721),(1046,71334740879533037279838348),(1047,3547423),(1048,129205166981262),(1049,18136064262251954405949466),(1050,9335174030658108874934),(1051,1288072926284922897),(1052,1107986675684237335),(1053,1067482319538299049),(1054,1121529362753642697),(1055,121510599164104),(1056,9664208929),(1057,1094477525801844870),(1058,11437526296992653131814),(1059,36573880323514957748928556),(1060,76171477328801312108126386),(1061,16175136973),(1062,8892375605099619737734),(1063,15839617163),(1064,132506923147403),(1065,74357941011906631254352054),(1066,139104596893867),(1067,2629947),(1068,88521223381056),(1069,1121528813870080173),(1070,136905372827879),(1071,76171182131347188388020363),(1072,1818807),(1073,1139543212648317130),(1074,106115288629401),(1075,1139513522008596634),(1076,1892574),(1077,120407060603014),(1078,102814874558598),(1079,2580767),(1080,1504311682250915854),(1081,609136020532974242155365318803),(1082,127007553347786),(1083,139101174341792),(1084,1139531116141191322),(1085,15503646890),(1086,1288061931168702478),(1087,8191300236812263563411),(1088,101167352135833),(1089,131957099831405),(1090,1292563883072208918),(1091,8486488675486767669382),(1092,11610996875),(1093,1108012514208530582),(1094,139103053766856),(1095,3416445),(1096,9187573042176412975271),(1097,136352328237113),(1098,103366643728523),(1099,1139547611231617208),(1100,106115422945453),(1101,1139516821147631770),(1102,103366643826827),(1103,102815814008966),(1104,15772115110),(1105,129758144315579),(1106,34758831188952601950634006),(1107,18136064257745605194104854),(1108,1139547611231699122),(1109,1094504467595583658),(1110,3416411),(1111,1121531563320205481),(1112,999913480378720398),(1113,74357904041848494076903575),(1114,24181431311140195959709710),(1115,1108012516423360662),(1116,16644964481),(1117,981897982156300435),(1118,1108018014988058793),(1119,869293695404605564),(1120,121508719665298),(1121,11806479223652350337056),(1122,127005875323022),(1123,1134992872366907451),(1124,128650578813027),(1125,41377130281449111746390438578101010632),(1126,14631010331),(1127,12550545547),(1128,13893066891),(1129,9334975834338937225364),(1130,1108007568419266707),(1131,1117025214578606248),(1132,12282306702),(1133,547217860042301974545221910664),(1134,16175014089),(1135,138553096110173),(1136,129206173802669),(1137,1139544862318485724),(1138,102816753819802),(1139,1163303),(1140,2351232),(1141,316932297315501120111107112986),(1142,70730351792736862400528588),(1143,1918659564040838266886),(1144,1085495067438309519),(1145,15839395952),(1146,2023478),(1147,16576872502),(1148,70370489188366),(1149,16712130787),(1150,16174940269),(1151,113809252540554),(1152,1116998273120706712),(1153,62871780292669494613074056),(1154,1117027414004408500),(1155,3481963),(1156,70730646787499310907195559),(1157,1418692713071067178),(1158,139104060407989),(1159,12684992654),(1160,76171514222288910174322900),(1161,1237127),(1162,75264709168105197135397064),(1163,576520133112578090),(1164,12953493664),(1165,1135043461982617789),(1166,576510784109502514),(1167,1094477526070542490),(1168,1139543212648243404),(1169,1990878),(1170,3121280),(1171,136905573867689),(1172,1121531563521802409),(1173,999919527894032538),(1174,1094498968359362743),(1175,1269899),(1176,1040434328797143185),(1177,4462667441652123854000901881798801),(1178,7600909833815328899206),(1179,102815948218507),(1180,8228072115124017766550),(1181,11806479192865420607517),(1182,1108019114164265138),(1183,1135037413930541228),(1184,13356005721448725102666),(1185,136905372786896),(1186,1139516820946133145),(1187,1139543211641249949),(1188,12885172249),(1189,76473745654651475627057297),(1190,135255434215559),(1191,999913480378343563),(1192,2040027),(1193,1099011914909311159),(1194,1139547611097522349),(1195,576496490189815840),(1196,1292566082363932698),(1197,61057026490673648194666635),(1198,8043618171438552580118),(1199,609136020532974245455309488262),(1200,576496490458316832),(1201,106115154313240),(1202,9335137998013873062076),(1203,16712098014),(1204,9335137998015013953709),(1205,8707921672962785788108),(1206,576524531696156722),(1207,12953321529),(1208,1085497265521762464),(1209,2039886),(1210,1108001519159402643),(1211,1121523315976691881),(1212,1139547611231781084),(1213,136902150979737),(1214,576522881690370096),(1215,1080992019110232231),(1216,1558296054712582203),(1217,74961592125354319019557047),(1218,9150512907648506642489),(1219,76171477328801312108347602),(1220,132506990518417),(1221,1121529912375042229),(1223,576524531696025650),(1224,12952510521),(1225,869297544366366874),(1226,1094497319091937461),(1227,129207784415405),(1228,127008090243279),(1229,11622025295916583059516),(1230,1288072926284955665),(1231,9187577560622870315190),(1232,1121530462130938039),(1233,106115422945461),(1234,1288079524898250777),(1235,38690238422652149320867919),(1236,9335151511563212128460),(1237,1842040971433844776),(1238,139104396075240),(1239,106114483224733),(1240,12765709907790410670109),(1241,576504184959090705),(1242,623996742277540341094867697842),(1243,10589007594799740878880),(1244,106115422724241),(1245,129205569806496),(1246,9335137998014611202235),(1247,999920078252826651),(1248,12953321533),(1249,2040030),(1250,869298644481999001),(1251,11409776786),(1252,76473450479738995181469900),(1253,75264524606063026254479529),(1254,8929264585249767751881),(1255,9335174027361318961352),(1256,562985691509030944),(1257,9335169527061367455956),(1258,74357866968201515739791495),(1259,132506990731433),(1260,132506990649549),(1261,139104396075216),(1262,139103053611165),(1263,139101174235293),(1264,74357867130350348208341190),(1265,136904701657289),(1266,16175169737),(1267,139104530219221),(1268,1108019114164297941),(1269,9076798002142920499353),(1270,66496823744058005826723980),(1271,106115489833105),(1272,1139543211708735677),(1273,1108012517094400166),(1274,1139516821147566234),(1275,986391685037965469),(1276,2973824),(1277,8929066404872709161106),(1279,1396214294534086678),(1280,103366643654795),(1282,109412398870107956041179215),(1283,9335169527061703000269),(1284,1094477526137757862),(1285,121510733349021),(1286,136902151209143),(1287,74357867080793157906251926),(1288,869295893622489232),(1289,132505379938449),(1290,16711885004),(1291,1139539913106604205),(1292,1139541013624946888),(1293,9187586561773535764633),(1294,96718788498638895130804256),(1295,11806479192865622065184),(1297,842273747780214938),(1298,127244165443939071876202552),(1300,1139539913106366621),(1302,133602945179801),(1303,8892393622247847968974),(1304,9335137998015014060238),(1305,5111783788617652277633345994293448),(1306,1139543212648358057),(1308,139104597278893),(1310,1094478076094898330),(1311,12617998509),(1314,1139544862318100653),(1315,76171514222288360418246828),(1316,8966135553747634798738),(1317,999913480378474635),(1318,76473708738656327737770163),(1319,64383048328715367900954771),(1321,1842034374364004401),(1322,1139516821147631786),(1323,121510599155912),(1324,136905506963669),(1325,851282596369686674),(1326,1094477525197996179),(1327,517281374908735492078776234537981474988058),(1328,13355924648406880313355),(1329,1089990971155439762),(1330,2015439),(1331,127007485812883),(1332,74962477695182193261486278),(1333,626472622208523650349258932396),(1335,9335174032858675609781),(1337,4746623651378014314597472595828768),(1342,1094496770007457994),(1344,931005870027791523546487750760),(1346,129205167079578),(1347,222657211752454),(1348,102816485294234),(1349,1139531114798727325),(1351,129205234262170),(1352,475424591429361582716973351048),(1353,999912930287337611),(1354,8670969634721743102099),(1355,128655344107686),(1356,1108013067185963177),(1357,8670987648019868237962),(1359,106115020071065),(1360,9335151511563211866284),(1361,13892894865),(1362,1049465169229701254),(1364,15503540393),(1365,103366643761299),(1366,1288079523354746894),(1367,119309225959481),(1368,1103514961828012178),(1369,13356577678601401155658),(1371,76170997470230225832083610),(1372,139104395853997),(1373,15503655095),(1374,74357904041848494076903570),(1375,114852675792886373519163437),(1377,133605831172274),(1378,1135044011470176425),(1379,1089973926375932043),(1380,127005942538390),(1381,65288783381671362860073107),(1382,986402131404865678),(1385,11437499272096421175334),(1386,139101979648157),(1387,13651113095330943262770),(1389,85770296107069),(1390,8892393622248183275693),(1391,12886081569),(1392,936854285005684769),(1394,12953542829),(1395,12617998506),(1396,9335169527061367193780),(1397,102816283992218),(1398,1116998273120755879),(1400,12416532649),(1401,76473487157030168680571050),(1402,1139547061341700269),(1403,139103993348269),(1404,102815948292238),(1406,609139950058450870256167706758),(1408,12282380423),(1409,136902151184556),(1410,73146948904731627220058258),(1411,1139547611231781052),(1412,51989713904173907562283144),(1413,1139542662825058485),(1414,8670987648019868377226),(1415,129207784521915),(1418,136902151053472),(1420,11342585991),(1421,80274080784518),(1422,122607896027302),(1423,1139540462124204220),(1424,132506923581613),(1425,76473745663680668939780263),(1426,8191345281055142944907),(1427,8670969634721742692491),(1428,3383424),(1429,2629760),(1430,15906218150),(1431,8634116660276118233254),(1432,128655344214185),(1434,65289410570967669760229521),(1435,139101174456504),(1436,626471715551056932225949335708),(1437,139104395796653),(1438,128108608643242),(1439,1392655),(1440,914332989407846546),(1444,136905573990569),(1446,12953550881),(1447,12953493683),(1448,12765628834750780792858),(1449,1121528812594897041),(1451,1121531562649469097),(1452,129207784259723),(1453,12953518113),(1454,16913465473),(1455,9335151509361906786461),(1456,134704335896755),(1457,74357535124988017478615246),(1458,139101174431917),(1460,15637749902),(1461,1080994218401956011),(1462,1053967119455453351),(1463,106114214731921),(1464,15772000398),(1465,11342561415),(1466,13208386729564038815782),(1467,128106460790951),(1468,130307832889510),(1469,130305752514731),(1470,106115490046133),(1471,869297544836341928),(1472,319503),(1473,981899631557959818),(1475,1108019114163789971),(1476,1117025214578221223),(1478,74962477695182193261084838),(1479,9298240006267967209642),(1480,13355924648408021327914),(1481,527418073891008798754985894024),(1482,15772123323),(1483,12617998475),(1484,981870491076845706),(1485,995384038738034832),(1486,846779545692528779),(1487,106115557187752),(1488,8892393622247847878799),(1489,103366643605651),(1490,76171477315281164759933111),(1491,1139543211641364653),(1492,1139541010403442861),(1493,129758144512187),(1494,9150666051479267631272),(1496,136902151209129),(1497,113643749955257346237980728),(1498,986403781008244890),(1499,8191345281055143190685),(1501,6899906535768945041562),(1503,9076798004892505047190),(1504,133605360877718),(1505,9335174032859011391672),(1506,12282314921),(1507,102816283992203),(1508,15503646859),(1510,71032730772026571004960902),(1511,120409073991835),(1512,1990863),(1514,11437499272096421175318),(1515,1139513522210095258),(1517,1004403333560213654),(1518,11409891463),(1519,119857236893723),(1521,1139516821281865896),(1522,139101174472872),(1523,139104932995265),(1525,1139547611231748280),(1526,119860592730187),(1528,9039994594235728462031),(1529,1035927981464371334),(1530,352295),(1533,94911671576630870917136428),(1534,138554573168781),(1535,84122774159498),(1536,10268893322),(1537,75264635376617605148713146),(1539,11806618837439822102560),(1540,1139544860841705629),(1541,139104596893862),(1542,837769598330101899),(1543,846779546699489450),(1544,130307631538349),(1545,6936696433977169379421),(1546,1630397080600928330),(1547,129207784661131),(1548,1139545961964150962),(1549,846779546430816403),(1550,76473598089726430331855014),(1551,15771771019),(1552,1914089222441812010),(1553,13892894855),(1554,213858971246598),(1555,352271),(1556,1359887),(1559,213858702778378),(1560,139104395567261),(1563,921139219441970303187357696050),(1564,15975398314228970872875),(1565,1139543212648267893),(1566,1139547611231649980),(1567,1139543209359646889),(1568,13872496542763753201720),(1569,2176950012070290743302),(1570,2066283055127843782678),(1571,9335174031210683621558),(1572,73753441132048326315131060),(1573,72845418363038630533013646),(1575,1053944579668410537),(1577,132506990354601),(1578,96718788228417418722279441),(1579,12953297049),(1580,14314966166514163875880),(1581,5132066198221230116037304411160745),(1582,1121528813870096557),(1586,1121528812259319953),(1587,12550774926),(1588,981870491076804751),(1589,67404514350052444946505878),(1591,9335137998013671489680),(1593,846779545893945483),(1594,626446022704158281875865084041),(1595,119857237680263),(1596,6235720156976579199116),(1599,66498483964537087903039633),(1601,66196547657538609962229900),(1603,138546586230899),(1604,62870046285209169762017416),(1605,1040455773703315625),(1607,9187586567820849619097),(1608,132506923409553),(1610,1135039612953886909),(1611,41875144472763757057525538908229812372),(1613,1121530462600626329),(1616,1121524414548639913),(1617,990912328102002771),(1619,1139543762806513837),(1620,9076892577735095034003),(1621,106115489800337),(1622,8228198217561643622548),(1623,86445317270822095826673681),(1624,10469253145),(1626,1121502421430018193),(1627,106115221528733),(1628,66800715464475091397607563),(1629,74357461324500923355291798),(1630,1135026965348057115),(1632,106114483200145),(1633,12282159242),(1637,1135039612953878697),(1638,981886983817609243),(1639,8486484144393913065499),(1640,129205167120553),(1641,1414163272303001629),(1642,1414199006430904349),(1643,12282282135),(1644,15637749775),(1645,869296445190471852),(1647,12282306699),(1648,55616380669045303061651592),(1649,1139514621117661341),(1650,9335052420824926757018),(1651,62871558931738411075223692),(1652,9335169515515353694236),(1653,109412029908202684592807978),(1655,4462655056206179551408873255616652),(1656,1108019114163978387),(1657,133605830877331),(1658,1049465170840576134),(1659,999920078253678739),(1660,1094501717541298383),(1661,8634116679520659046607),(1662,1000363755068018761908720402476),(1664,856730678146176996341057290266),(1665,8634004038394227417114),(1666,1085496167016906918),(1667,1108007568620511367),(1669,3394610782212584636438),(1672,12886147105),(1673,7969714102104837218440),(1676,139104396075209),(1678,105561505374267),(1680,9076770977244473639058),(1682,8965941876970673528970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442898,get4 s2442898 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442898 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81a4c6c1fd1729 0x16d455049fd9646 0x1be43324a0385d6 0x2e41224a2189da) (w 0xbfc0508654848b 0x1a9419f826f04e6 0x142c10b82130d7a 0x92c32a40a192ae)) (q (w 0x2e442cb843e8497 0x2cac3fc45978722 0x6342e88aa08cab 0x289e0ef865a8ff3) (w 0xdc2515c20315cd 0xe4448b4a3784d2 0x28ee5098590922f 0x10fa159c2b3068d))) (q (q (w 0x249430f4a418722 0x22d603a88b4924b 0x290e1fc83f70d91 0x2a6a375c5b70dd5) (w 0x2d042524a5189c2 0x17b444544a18942 0x5ae0b587289117 0x6dc1b984351029)) (q (w 0x63a0dbc5f90bf6 0xba218ac3150632 0x2c2c535427d84fa 0x29b64e382e88bf7) (w 0x14f2538c1750c41 0xa443c9453d93f2 0xeec2b049f98f42 0x1e2444982708ac3)))) (q (q (q (w 0x7f4313893e94eb 0x29de2f186e2927f 0x2ca435a86b7067d 0x5d42ef85ed1126) (w 0x1b3c2984a798f52 0x235c3e988b90ff6 0x17ac3e784dd14ee 0x2d7465388b88d9f)) (q (w 0x1aa43104a7782ea 0x13743964a7b85aa 0xd1c38c8a708e5b 0x17fe2da85ff0b36) (w 0x1ea42c68601068d 0x71c38a845d0fa6 0x178c31587d90dc6 0x13742f888f7044e))) (q (q (w 0x1b8a22ec5df0f9e 0x13742ff845d03f2 0x177c47b87cf044e 0x11760c485f10bc6) (w 0x16d42db8c0b0fb1 0x64439687190b36 0x1f5c11388450bff 0x29dc28586a50c42)) (q (w 0x1ea42ca87d108ba 0x89c2ff460191ea 0x2184143878915a6 0x142c3528601068e) (w 0x29dc3eb86390c42 0x11762ca87d108ba 0x7f43e881890d9d 0x1b8a22ec45d03ea))))) (q (q (q (q (w 0x178c2ef85ff83a6 0x2f3c3a646018312 0xbac18b831904fa 0x62457382070dc6) (w 0x11743cc86010b2a 0xc3418b8a7884fb 0x9f42f680a705d6 0x11743cc8595031a)) (q (w 0x9f622e879903a6 0x9f422ec5e70fa9 0xa1c1a3889284fb 0x112417888208c03) (w 0x1b3e3b982cd0f52 0x18da38ac2270cd1 0xa844d1472d8c7e 0x74c1868c0e9043))) (q (q (w 0x310c0af48f59132 0x364144828d05de 0x11144ab8733105e 0x23de19981750a16) (w 0x30bc16b82ed0ca5 0x309462c415982b2 0x87c0ac866d0926 0xccc0ba850b0cc6)) (q (w 0x7c60f8856082b3 0x158603b807902b1 0xd0c47b82ef051a 0x5d459486b50682) (w 0xb3c19f48f78666 0x5d40d981b504de 0x1a3c0e842cf8666 0x268e06a805483a3)))) (q (q (q (w 0x2cd2017c02f021d 0x17ac45b4a7982ee 0x2aa42728b0c916f 0x20440ef808300fa) (w 0x2a0e05a8c6894ff 0x4240868385107d 0x43c047810c870b 0xf8e02583e2811f)) (q (w 0x27241fc1270299 0x26dc4ce4a8d82fa 0x13744b649b78432 0x232646487ce92db) (w 0x10aa54ecad70eed 0x298e531860f087a 0x199a553c3a30a95 0x59435b8adf0256))) (q (q (w 0x2b0656d87a8956b 0x2b7a567c3fb0fa5 0x217a568c1650126 0x2f140c7485f83c6) (w 0x23d41a382dd0462 0x8c647a823119b6 0x2264410819b031d 0x8c6118863904fe)) (q (w 0x8c611882a716fd 0x9fe1ee8bd10075 0xa9e0cd82a71639 0x258a410c2571271) (w 0x2e220b3c16502ce 0x23d6106820b03f2 0x24e6048869d02fd 0x24e42c7872d0fa5)))))) (q (q (q (q (q (w 0x19843548cd5043a 0x594037887d0ce2 0x7f448787d90ee6 0x28345b28cb7069a) (w 0xaae11887990556 0x243c03788e910f9 0xd341a3877302ca 0x22e41188799196e)) (q (w 0x59c43e49398556 0x1dcc037872d0cc2 0xc8c190890f0fb2 0x59e3e982310f32) (w 0x192423884730d2d 0x1dc48b85550eb6 0x75c3dc87c30fa2 0x82c26c84d5038e))) (q (q (w 0x124403780d1001a 0x1f0a068c79910fa 0x136426a87b9099e 0x3443b98cc10ea6) (w 0x1f5c3cc87fb11d2 0x3461a581650ebe 0x1f0a267c8e909a1 0x83403784cf09aa)) (q (w 0xd2c0b280d10352 0x24e414382a902ce 0x8c43cc88b90fa6 0x2ce452240d18556) (w 0x29dc1918c310ae2 0xe441ed416796ba 0x1ee45a682a98fa2 0xfd41f381f503ae)))) (q (q (q (w 0x1bc5c4858f040e 0x49415580d111ea 0x133a1edc2310f32 0xf6c0fe834b02ca) (w 0x23d403782310f32 0x34426a81670f86 0x11544d040d18556 0x2d74259874c82cf)) (q (w 0xa0426a87c302ce 0x95c13287d90ee6 0x18e4175831f063a 0xa9c0c782a10f32) (w 0x63c5be80d10462 0x1d92068c0d1054e 0x59448c4167838e 0x6e4472818e8463))) (q (q (w 0x74c58183468543 0xaae1058b9f054f 0x53a1edcc4f031d 0x20e437743e7822a) (w 0x344430472d8cda 0x247c0fa82a08e9b 0x17a41408285147a 0x25b43d842a18476)) (q (w 0x17a60ba87ad0f56 0x2bca16fc2df179d 0x2dac2bc8765831a 0x20e62ef8b568f63) (w 0x2233bc5e10ced 0x32ec27148f5834e 0x1ada48fcac30846 0xc6c4fb493999ca))))) (q (q (q (q (w 0x1db40b4875092c7 0x3440ba416982e2 0x5c626a8a7c81a3 0x203a4a6c5eb1299) (w 0x135467b480f8b8a 0x37615180dc92db 0x221a4d0c4bb140d 0x190450e4887800a)) (q (w 0xd261a983488c83 0x2eaa117c645045d 0x6e40244645931a 0x272e15d89ca931b) (w 0xa0a2f2c3550bc9 0x18e43b845e38bc6 0x21ce05c88728ee3 0x1d2a2bbc7b10aed))) (q (q (w 0xd5401a474b8c7e 0x98e1328262806b 0x102a3d8c1771265 0x29cc3e1493386aa) (w 0x1d1e3f7874693ef 0xd0619981750681 0x272a3f7c5e71831 0x190c3a449cb8312)) (q (w 0x1d2605888728c87 0xd231ec63d0dd5 0x18fc34140358812 0x1bae2f088ae8d07) (w 0x1d1a439c3571265 0x17b40d047478be2 0x22be28a8a468343 0x18b2499c08716e5)))) (q (q (q (w 0x5dc0494315862a 0x184405810a941b 0xbe617c8abe943b 0x2dc251ec6a905ad) (w 0x243c1a54a7380de 0xe0c08a8c1294ef 0x12cc3b94383887e 0x29f63ec87990f86)) (q (w 0x1f0c5f681251169 0x31744574abf87a6 0x1f544648a20915f 0x2afc3a94a218f9e) (w 0x2b5e5098088957f 0x1dca56cc18500d5 0x2aec2714adb85e2 0x116c14385b31577))) (q (q (w 0xb5c35d833f043a 0x1adc06885e715b6 0x1aa435a87a90e9a 0x1bb4338866f0cc2) (w 0x1d3435b879917be 0x5cc3e54adb89aa 0x1ce4271855110ba 0xcfc10e8a5f0c3e)) (q (w 0x223c35a82d71a02 0x19c433786a9115a 0x20344638bdf0dda 0x5ce199875702ea) (w 0x237c3d4874d13ed 0x297e658875e8eaf 0x1d5e52f87571019 0x20420b9c8df02e6))))))) (q (q (q (q (q (q (w 0x2a6222bcb0d08ae 0x2036590818f0a32 0x2bdc5288c0d0ca1 0x63c5d681d70c8a) (w 0x163254cc4e1101a 0x2e0c2a5483b9076 0x15a40eb88510b1e 0x210c3f7835890a3)) (q (w 0xdac5bc80490ade 0x67c2c68ccb06c6 0x22f62f38519117a 0x28ba42fc85f1619) (w 0x179c4064a2f8ace 0x15f40c48a98901b 0x179c4f38a59101a 0xd5c26c84d512d6))) (q (q (w 0x2b8e5ac8a9a901b 0x25ac4f3857d03f2 0x15f61ab84d909aa 0x9e4577c02108d1) (w 0x337c1068b1d0012 0x20343a4841d0336 0x179c4f48355127a 0x25ac2be8569031e)) (q (w 0x15f626a84d906ae 0x3be0b2815101dd 0x2bce54d86f505cd 0x1d242be84571579) (w 0xd5426a84d9101a 0x179c20e893d13d2 0xa5c06a84928afb 0x1e24406c75f0fae)))) (q (q (q (w 0x1cf6010873c95f7 0x29d257fc0e308d2 0x2d7428586a5061e 0x18741a787cc94eb) (w 0x33c1758a7511be 0xdb40048469172e 0x1d2410e84d915fe 0x18dc3738b290e6e)) (q (w 0x2af457d8b5d09aa 0x16d452c8b5d043a 0x279c2be841d0b56 0x27a41aa893d0e92) (w 0xbcc48e434f8bce 0x1f643e187990f52 0x1d3411d891d96ba 0x24f410e8a59069e))) (q (q (w 0xd3e4f384d50bce 0x55a4f4ccbd1a01 0x10609e81390082 0x1d5a53acc9702a1) (w 0x1d5e19984d509b2 0x542585c179135d 0x1bbc3b982eb02f2 0x1e245c3880d0966)) (q (w 0x1e64092874d157a 0x1ea417986ee901b 0x1f0c3cc8125101a 0x24f410e827f0fb2) (w 0x16ac2238a5916ba 0x279c26a85e7083a 0x22f42a987d2901b 0x1dcc20183cd05d6))))) (q (q (q (q (w 0x1b9c4a689b10012 0x1f443e187b90c6e 0x29645ae84d90fb2 0x15f420e85ab0b6a) (w 0x203411f834f09aa 0xd3e4f385e7127a 0x11a22bec30f0695 0xd642d2836314d2)) (q (w 0x203613f85e71352 0x179c2d5860308d1 0x32b428d8986927b 0x2b9412c818315da) (w 0x179c1e68049126e 0x144a12cc18f069e 0xf34322885b126e 0x774554818f04b2))) (q (q (w 0x2426c87b909aa 0xa3c0a14259847e 0x1ad457281750f52 0x233452f815d0cde) (w 0x13540c783cd03b2 0x1d7c06a823f0012 0x76611d878904b2 0x240ec81dd1551)) (q (w 0x18ba0ecc94d047e 0x294212cc3191752 0xb8a289c6f503b6 0x1b9418b8907182a) (w 0xe44341843f11be 0x1f643e988830fa2 0x145428987c30f72 0x2bac08a82590bb6)))) (q (q (q (w 0x13f428281bd031e 0x16b420984590b6a 0x13642f381d90b66 0x7661a7827f09aa) (w 0x144e3db81250f29 0x137a337c1d70d65 0x241c2c08a0507f2 0x10fc25786e50cbe)) (q (w 0x220c3e88bed0d06 0x1f643e981250cde 0xed43e187b90f32 0x22a428a83590e0a) (w 0x135426c859513c6 0x104c0ec84e9069e 0x63c28385ad0b6a 0x116428284fd037a))) (q (q (w 0x2afa1dac5e70b66 0xc8c1fa8a130d6e 0x15d4411862f1572 0x188226fc35315aa) (w 0xd6445685171172 0x4945f684df087e 0x1f0c3dc87990fa2 0x49452044df89fa)) (q (w 0x6f426f818e8cbf 0x104c22c850509fa 0x194454c84d909aa 0x13f428281bd076a) (w 0x13642f385b308b2 0x7641a7827f09aa 0x9040d48504876b 0xed42f38459084e)))))) (q (q (q (q (q (w 0x9ec40644df83b2 0x15c42ba856d171a 0x21ea337c1890bce 0x1714337862f03ea) (w 0x1184141466f84fe 0x1ace27f85050c0a 0x1b9622984f90c25 0x1b9427ec93d09f9)) (q (w 0x16ac359827b04ee 0x118428246b38bce 0x63c64581a30506 0xd3c35985db0cde) (w 0x179c26f85ab076a 0x11860f28aa88347 0x19be5ef89590dd9 0x22ac0e38a7b0f31))) (q (q (w 0x146445c862f05d6 0x8740c78461183a 0x81a230c4ff0b8a 0x15d4317851983ea) (w 0x9fc4f9835908c2 0x68c55e8007069e 0x137c2d583b503b2 0x2f8c57644618bce)) (q (w 0x2b5c48746b39916 0x18bc4eb818f1572 0x1c2e38583590ade 0x1d6419f87f70dd9) (w 0x2243d48799011e 0xc8c48786b700de 0x18bc22982eb0d66 0xd4c46985751046)))) (q (q (q (w 0x67c0c78af7101a 0x1714230870b1172 0xd3c13f84d509b2 0x2e1c00380050b56) (w 0x68c55e80b1015a 0xed40ec84df0bce 0x13f62f384fc88c3 0x1ace03788df0ead)) (q (w 0x1c2e26a890f0642 0x224101808d0401 0x1fde4fb87988eb3 0x1e7c3b581190d05) (w 0x1e543cb87a30f3a 0x55446f89f70233 0x9fc3ac820b03ee 0x1aca341c4d509b2))) (q (q (w 0x19e40ff820b02aa 0x1c2c5a6834b0d06 0xb0613f84d50582 0x2f7c2ea88c711d5) (w 0x1c1446f86b70232 0x5540bb89348bab 0x286c2ea806514ea 0x135426c85e70582)) (q (w 0x2942160c28704fe 0x212c16045d583ae 0x179c27c86e50baa 0xb0622984d509b2) (w 0x53c07788df0fed 0x81c04881f50696 0x224031808f07a2 0xecc13f8b2d041a))))) (q (q (q (q (w 0x18142ea84d509b2 0x13f422982c109fe 0x25dc4f1818f06b2 0x2b40588461130e) (w 0x2af40028007170e 0x137c2d585b50346 0x179c0ec83b5043a 0x18e1a784d509b2)) (q (w 0x23e0b28b151a21 0x68e0308bfd12d5 0x1f243cf89a30ec5 0x268c3cc41d98f1a) (w 0xb063e187890ebe 0x135416043b58e0a 0x75c37144618e0a 0x23e04784df831e))) (q (q (w 0x136426a885f08c2 0x150467880ca88c3 0x4944db44fd8bce 0x21643cc875305e6) (w 0x1f0c3dc87d90fa6 0x13fe0bb81650e0a 0x43c2eac11109fa 0x18c1a784611802)) (q (w 0x136426a885f133e 0x137c0de81c30092 0x267c03186030c0a 0x118604782c08387) (w 0x136442f87050d8a 0xafc230468389aa 0x136442f84df0d06 0x70c382806309aa)))) (q (q (q (w 0x176c42f8c488387 0xd3c26a84d90386 0x223c30c87d88387 0x57a230c7050ce2) (w 0x23a230cc6ed199a 0x2dc40c746838e0a 0x1a0c30c806f11b2 0x136426a885f0386)) (q (w 0x1ace37a813c8d07 0x552196c9970659 0x68e53a81850346 0x3240d180ef0d05) (w 0x33cc359834f04fe 0x136426a885f065a 0x2b8a077c1c30e9a 0x3945ed818f03ae))) (q (q (w 0x135426c81c301de 0x109c11f85b281df 0x231c33741a38bce 0x23c0ba82c08387) (w 0x31242ed82a51396 0x63c22b8063069e 0x3bc517896b0ad2 0x2472047c4d909aa)) (q (w 0x1bac07382a5843a 0x66c22b874d19be 0x25ac2b4818f011e 0x3bc26a84d9145e) (w 0x62450483da811f 0x2e941ed40e7811e 0x24b2077c189055e 0x9e407342af88f6)))))))) (q (q (q (q (q (q (q (w 0x66c2f3845b0b66 0x39c077828281cf 0x39e04785e70336 0x16ac4c386071a41) (w 0x179c1418cf3069e 0x20456c8ada81df 0x834004813d00de 0x1d3413f84d50092)) (q (w 0x245415883530192 0x33cc0478063069e 0x3bc5b0844b0506 0x9e62f38285055e) (w 0x103c196c3891059 0x2040f281f70032 0x81c5bc83b30012 0x9e42958049041a))) (q (q (w 0x1364077844b08b2 0x18c1a7827f09aa 0xabc0738cf3011e 0x3be5bc88d68033) (w 0x7d40fb815502e5 0x834103813d00de 0x3bc15880c90092 0x135426c8019031e)) (q (w 0x23c031834f04fe 0xa0c15780e719e6 0x11c09e40198bce 0x4f40268209008f) (w 0x4f403540ef82aa 0x17c02d8065030a 0x16c28c80ee80b7 0xabc3a684d504fe)))) (q (q (q (w 0x39c0c78cf30192 0x6600c80e5069e 0xabc00c8c2915b5 0x116c2d94019811e) (w 0x22032c5e704f6 0x33cc0c781a71112 0x2b6c037801901ce 0xe442c4406b811e)) (q (w 0x1f043e687a30fd2 0x9dc64d891c81df 0x179c2d6821d02e7 0x82600c874d09aa) (w 0x1b142d28cf508d1 0x176c158869d08fe 0x13642f381a70412 0x640328063069e))) (q (q (w 0x29d4023890e8413 0x75409e427782ae 0x16c487820b02aa 0x69c13b81851636) (w 0x13540c7874d00b6 0x1ac00c80e704fe 0x33cc1a782090192 0x1ae1e688f480b7)) (q (w 0x63c0358bc7026d 0x19402d823b0542 0x135467980e70032 0x4645ef86ce8033) (w 0xcb42078a0d11be 0x71c0fc81f715a2 0x62430581890dc6 0xb0202dc613050e))))) (q (q (q (q (w 0x24c0b2805b057a 0x7e40fb832d081e 0x184c31a87050dc6 0x135413f84d90bce) (w 0x2b441da405b8312 0x7dc4878605068e 0x2af4225805b0dc6 0x16d42ed80050bce)) (q (w 0xc1d98c671892 0x23c01384d509b2 0x6bc00d801f069e 0x1ae0c480630032) (w 0x1ac017c5d5005d 0x112c02d897f0c0a 0x176c00285e7157a 0x8c6338c490b6a))) (q (q (w 0x135426c80030766 0x6bc00d801f004e 0x18c04780190312 0x2afc3cc4023869e) (w 0xfd4035c7b90fa2 0x8c5a9857315be 0x112c02d8605068e 0x312455e85b50bb6)) (q (w 0x9c1d9890f18ce 0xc002801b003e 0xd3c26c85e7035e 0x6426a808f00c6) (w 0x8e024801b8312 0x8c04480e3005d 0x6c26a84d9041a 0x31242ed86050c06)))) (q (q (q (w 0x14b41c3834f0032 0x1d82011c0630312 0xbe0ec87670d0a 0x2fcc60084271279) (w 0x8c106807d0102 0x1354296837b005e 0x6c0c4808f00c6 0xd3c00c8c490bb6)) (q (w 0x2d4c03540238a0e 0x135404784d90046 0xd3c00c8c490bb6 0x8c07682c08047) (w 0x11a011c01909aa 0x12c1d9402f970e 0x39e0a5846080b7 0x237c0738c290c31))) (q (q (w 0xfd401140e78d6e 0x39c5968d050b1a 0x23c26a81750d6e 0x6462485b50036) (w 0x81c0fa834681cf 0x30a43ab4119857a 0x135446f80e70232 0x31242ed801b011e)) (q (w 0x33ba073c34f0032 0x205c01781f7000a 0x3304190820d040e 0x135426c85e70232) (w 0x6c0c4806304fe 0xd3c00c8c490bb6 0x1c04441a781ce 0x29d406481d5800a)))))) (q (q (q (q (q (w 0x2b42d940c9830a 0x2c6c0fa842702aa 0x9fc02f8081040e 0x6162f384d5005e) (w 0x8c1fa8d0509fd 0x54c0aa80fb0d8a 0x32410381f503ee 0x834017818515be)) (q (w 0x9fc26a84d90bce 0x31242ed801b011e 0x5d4073834f0032 0x354336401b834e) (w 0x6a011c7890ebe 0x6403181890bfe 0x1f440a589168037 0x32638287c30f72))) (q (q (w 0x23c26c8207038e 0x185c2fc40e789aa 0x14c430087351006 0x1f5c48b82dd0826) (w 0x71c328898716ba 0x22c1038ac50a0e 0x1ee40c787d90fa2 0x13642f380e70f86)) (q (w 0x6426a808f069e 0x272c5ae40e78036 0x297a0c2c1750e0a 0x2c6c10541a78afa) (w 0x5941a68adf033a 0x2abc44841d98372 0x16543d480a11126 0xd1a050c7890322)))) (q (q (q (w 0x1dcc0ec80a1061e 0x1f4c06489b1038e 0x6e4310808b115a 0x1f643e88185037a) (w 0x13643e187b9031e 0x68c07382cd09aa 0x28600d8019011e 0xbac1798bb10f51)) (q (w 0x1f443cc87d30aa6 0x63a073c18f0fb2 0x16d42ed80e7158a 0x6400d80a11892) (w 0x75200cc34f011e 0x794105881b1476 0x71c40d401b800e 0xbac31182d90b1a))) (q (q (w 0x22b43318a71068e 0x2af4209843f0dd2 0x4941c88b310036 0x1f0c3dc87d10f32) (w 0x13641a785e7031e 0x18c00c8c4909aa 0x18c62485c515ea 0x25e446b401b8032)) (q (w 0x18c13f81890ae2 0x1d52047c3db0032 0x6a050c3591426 0x6241ed401b811e) (w 0x39e0728bda811f 0x63a0ecc44b048d 0x30f44bc820983fa 0x2f7c33086ba848f))))) (q (q (q (q (w 0x1943cc87a90c32 0x1adc105820700de 0x179c175832903ea 0x1963a680d109aa) (w 0x18dc33084d10f85 0x54c35b40d181a2 0x1e64068827782ca 0x82c3a6806f005e)) (q (w 0x3464748618805f 0x18bc33c81ff005d 0x64047818f00ca 0xbe2f384d504fe) (w 0x1962f3845b1165 0x1f4c3eb87fb1501 0x27e43c0408f9172 0x200c2da808e84f3))) (q (q (w 0x171445c80630a62 0x6c00c802f1892 0x1f3c5d987d684f7 0x22e43e985311006) (w 0x15041bc87488507 0x16cc55e8469128a 0xa5c209846f0ebe 0x1e243cc865f0d62)) (q (w 0x1943e187cf0fa2 0x179c14182870fa6 0x171445c8621115a 0x9ec3eb84d50b6a) (w 0xbc62485c500c6 0x13643dc80190036 0xbe092873e8037 0x63c4d98b6f0ea5)))) (q (q (q (w 0x1d7c4a28af70ee6 0x2ecc0478287052e 0x1f5c09285311006 0x1f3c3c487990fa6) (w 0x136445c87b90f86 0x18c00d801909aa 0x2362032cc490b6a 0x1d7c4a484cf00de)) (q (w 0x39c3a687c30f32 0x22e44b5856d031e 0x9ee26c84d51462 0x12142d28aef11b1) (w 0x240738b0101d2 0x15140fa83a3031e 0xf042b5862f0c52 0x194679827b06a6))) (q (q (w 0x28c41a7827f0bce 0x136426a80190036 0x15340ec824680cb 0x9fc00d8065101e) (w 0x112c494401b8032 0x179c2e2880f048e 0x2072032c01904fe 0x60a0ecc6b709aa)) (q (w 0x2bc4087810d0062 0xc6c16e80cb03b2 0x254c316864f05d6 0xd3c13f85e70b5a) (w 0x116c00d81a30032 0x42c0408182821f 0x240ce802d0052 0xd3c27e8a6d03ba))))))) (q (q (q (q (q (q (w 0x116422d801b0346 0x57a123c10f0b4a 0x1d7403780811082 0x67401681150052) (w 0x91c18d840305ca 0x29c431b88ad0cc2 0x116c209801902ea 0x135400d845708b2)) (q (w 0x91e08785a509b2 0x1354123833d028d 0x169400d81a30032 0xbac40e4247821e) (w 0x29b40ee813705ca 0x135400c81470d6e 0x8a0a3c01b0346 0xb9408a8d1102ea))) (q (q (w 0x22e4011427b8636 0x1f0c15487b88507 0x16444d683f50543 0x6fc014806f0506) (w 0x5941a381b90382 0x454004827b0696 0x51c18d82e5113a 0x136426a8019048e)) (q (w 0x116c032801b0346 0x51e08785a508b2 0x16940a388190995 0x6c2f3845b021e) (w 0x284c1bb840c821f 0x51e2c685910ade 0x6fe31782dd15e1 0xd4c2bc81e315e5)))) (q (q (q (w 0x8320f1c00306da 0x51c0f188430042 0x136426a8063069e 0x64311801b0b66) (w 0x11a2123c5e70b56 0x242f382471226 0x188c44a801b0346 0x9fc0dc81c1037e)) (q (w 0x16ac2d981890032 0x91e00d810f0bce 0x179c2d988430035 0x2a403e818284f7) (w 0x6ec18d83110416 0x9ec0ee8049172e 0x43c00c834f01c6 0x3aa054c2470036))) (q (q (w 0x43c49680a91226 0x2dca054c01b0346 0x6240f188430042 0x14940a340eb8c5e) (w 0x3ac0a3c56f06b2 0x1adc40e40eb8c5e 0xbac18d83110507 0x135400c827f01d6)) (q (w 0x6c49685b309b2 0x179c054846900c6 0x210a075c34f021e 0x18bc0a381e30e7a) (w 0x11a4031818904fe 0x179c08785b30152 0x136426a80190036 0x2bfc1b64147869e))))) (q (q (q (q (w 0x51c18d84fd06f2 0x91c054846901d6 0xd3c2f3810f0b56 0x6c26c801900c6) (w 0x6ec03e8a908153 0x9ea075c2070416 0x115410380eb033a 0xd3c18d84fd0622)) (q (w 0x16ac31181bf05ba 0x179c054844b0b66 0x76413f80190036 0x64175831b0622) (w 0x2a4225801b125a 0x43e5cb813681d7 0x1f5a0a3c44b04f5 0x60c0848287092a))) (q (q (w 0xb40ce80290102 0x11542378175028e 0x13f403285b508a6 0x7741a785e70b56) (w 0x2a4225810f05ce 0x6c07584d50346 0x62443283468053 0xb8408181548213)) (q (w 0xf3c2948ae7038a 0xb40ce880b0ade 0x4240148a01028e 0x16cc032806308fa) (w 0x18bc054844b0bce 0x6c13f801901d6 0xd4c46e85788053 0x136422b8029090a)))) (q (q (q (w 0x19400d834f09aa 0x3ac31780a90312 0x1b8a014c27f0032 0x63c12c81d30476) (w 0x18c00c801b0052 0xfec45a401984fe 0x6e3dc87d30ea6 0x6a014ca3f031d)) (q (w 0x1f0c3dc87d10722 0x7c0048937119a 0x8fc26c890f040e 0xc5c35b84d505ba) (w 0xb60c78029061a 0x138c0168b3d0b19 0x63c01481fd05ba 0x138426f40298032))) (q (q (w 0x6411d8029005b 0x181c14084de8053 0x16bc1b685db08d2 0x2e64213835306ae) (w 0x31dc0278009075a 0x1384171831711c2 0x135426c85e703b6 0xa4575827f04b2)) (q (w 0x176a031c019031e 0x13ec2d784690882 0x4dc5cc8207084e 0x74c5e382e3062e) (w 0x96400c84d50bce 0x1b62032caeb04fe 0x1f4c175831711be 0x1940e9885b05c6)))))) (q (q (q (q (q (w 0x642718aeb022a 0x13643dc84d50f86 0x1f4413f82590fb2 0xa60318029031e) (w 0x46415e84f50c25 0x11e44da406388fe 0x250a032c5e70896 0x6c03582c707ea)) (q (w 0xc844f78b0b196e 0x1f0c3cc81250e9a 0x188200dc7d117da 0x260403188ad16ba) (w 0x2fb400d88df13ee 0x138c3e187990fa2 0x63c26c85e7005a 0xa426a874d0032))) (q (q (w 0x18e0b289ae8037 0x1f427d8ca90011 0x243c3718207003e 0x1d342f382bd00ca) (w 0x1f8c1a581f5069a 0x63c00d816500c6 0x6c0318a5f0032 0x2d7453e401b831e)) (q (w 0x18c1a68a5f057a 0x63c26a85e702ca 0xbac51e406b8052 0x5f41a5867117be) (w 0x75430c87570f32 0x135446f84d900de 0x11a408287f68153 0x243c106834709f6)))) (q (q (q (w 0xb427180a914ee 0x8740c784d90bce 0x90405880190b52 0x1ac00d874d0052) (w 0x82a035c4d511be 0x33040aa81d503ee 0x2d4056806b0642 0x9fc26c801b0482)) (q (w 0x6e3a68029031e 0x4141b180f708d1 0x138c1a38359058e 0x15b42ba85a10b96) (w 0x21dc317862d187a 0x179c3a6801b0646 0x6e00c818f04fe 0x1ae61e81fd12f1))) (q (q (w 0x243c35b806f01a1 0x1112054c1750652 0x33c06f89c704ee 0x82c27d846900de) (w 0x7fc59685a11016 0x18bc31685750cf2 0x6c0ba85e70152 0x63c271802909aa)) (q (w 0x294a054c27f0032 0x1b2450f86410512 0x1b6438384af0d7a 0x1f4c29b83f907ee) (w 0xe441fa858f0296 0x2b63ec82f30fa2 0x82c0e3890b05b1 0x49405682a100de))))) (q (q (q (q (w 0x1f443d4839105e6 0x1ee43ec87890f32 0x24bc00440ad8f86 0x5dc02f80ab02a6) (w 0x2b626d80ac81d7 0x2b7c35b85c101d5 0x5d407580d081ef 0x3dc0568b2d0356)) (q (w 0x138c26c84d504fe 0x187c4f440eb80de 0x231c33888ad111e 0x237c3d486190f32) (w 0x133c3cc410582ea 0x1f2c1488640821f 0x43c3c387970f4e 0x3bc0ba8b290d6a))) (q (q (w 0x3f430984690826 0x5540a980fb01e2 0x3ac0ea89c7020a 0x82c27a84fb00de) (w 0x154433c81ff165a 0x138c13f80f7015a 0x63c014801b0152 0x179c26c84d50032)) (q (w 0x1f4450287b8815b 0xe643ec87d30f86 0x81c27a858d14e2 0x2a405681f503fa) (w 0x136c26a84d909c6 0xb400d8019031e 0xbcc0b7402d8032 0x2b668882c08153)))) (q (q (q (w 0x5d401484d5005a 0x15b455d402d8036 0x18bc194895c81d7 0x34440ba84d501d6) (w 0x28e42d18281019e 0x9fc03589010bce 0x3be539815e81d7 0x1a3c34c822d17f5)) (q (w 0x29cc0b080d30cae 0x474090853303ce 0x1e9c07782f30532 0x2ca435a87cd0f2e) (w 0x142c33186370cc2 0x29cc26740d382ea 0x34c077c79902ea 0x344413385950ebe))) (q (q (w 0x34e27184d501d6 0xbcc0d081a919ad 0x1f643cc87a9024a 0x344407580d30f86) (w 0x1e62069c17509aa 0x40c0aa87a90386 0x7d41b5827708d2 0x81c00481c703ee)) (q (w 0x1bc02386290092 0x8342d185a9047a 0x30440d4888b1592 0x39413f84d50bce) (w 0x1941aa895e81d7 0x8f42d7869d0bb6 0x39426c85e7084e 0x6c01680d301d6))))))))) (q (q (q (q (q (q (q (q (w 0x19600c818f0052 0x394140828712c1 0x8742d1817281e3 0x5d42f3820701e2) (w 0x34c07584e303ae 0x640c7801b005a 0x15ea078c02909aa 0x39434e82b10b46)) (q (w 0x3c617980f081ef 0x1e5a07ec0ef0f4d 0x138c07e80f101de 0x6c06984d501d6) (w 0x64016818f0052 0x214407b82a481df 0x34c26c80eb09c6 0x64016818f0036))) (q (q (w 0x1f62078c02909aa 0x2460f8adf01de 0x138c0788b0100ca 0x6c01680d301d6) (w 0x19600c818f0052 0x2ec07f80fb03f5 0x213c1f180090112 0x18bc1408b01121e)) (q (w 0x15b42d185a10272 0x19451c8a171452 0x34c07280eb09c6 0x63c014801b005a) (w 0x9fc26a84d90bce 0x3494142401b8032 0x179c0cd88d91986 0x1b541b640298036)))) (q (q (q (w 0x11a420d8484805b 0xb626c82c5005a 0x2ec08a873f0f31 0x2c640ba802d0182) (w 0x18bc1758207038e 0x37c6888444805b 0x168c2e5802d019e 0x18bc4bc86290656)) (q (w 0x8340ef853f00de 0x62413f85e7040e 0x109c01484e102ea 0x307c00c8b190012) (w 0x37c670402d8036 0x19435b80d080cb 0x5d405640d382ea 0x18bc29f820a81d7))) (q (q (w 0x194069832b00de 0x62413f84d501d6 0x6e40dd8b190012 0x307c0148019005a) (w 0x200c04740d38036 0x4542da815f0ce6 0xc6c52e85af0d6e 0x2e540ef884300de)) (q (w 0x2fac4d680d31022 0x179c01681b9037a 0x24213802909c2 0x6c60f80191632) (w 0x1adc5ca80d0805b 0x2972069c1750662 0x3382075c1df10da 0x33c0e3803115e2))))) (q (q (q (q (w 0x133c47c873f1a22 0x1ea43cc812505e6 0x3ac0ba87c30fb2 0x240c484d501a6) (w 0xb400d8c1f1632 0x5d403280ac81a7 0x6c0dd81b909aa 0x176c15285ae80cb)) (q (w 0x2b626a85e706ae 0x25c23483770815 0x1b14056806d1016 0x194584818101be) (w 0x204410681b90376 0x179c069806f16d2 0x109c014818909b2 0x6c60f8b190012))) (q (q (w 0x14fc40d402d805a 0x344a032c58f0b22 0x11dc3f940ad9016 0x2a1416040d38bce) (w 0x11a406f80af1a22 0x5d426a85e70e92 0xd541b68009084e 0x324405084d91632)) (q (w 0xa400c84e1005a 0xb02057c01b183e 0x110468885af047e 0x324405080af08f2) (w 0x5d426a85e7005a 0x2c6400484270052 0x2862014c01b183e 0x17144bc80d3124e)))) (q (q (q (w 0x2a3a016c01b04fe 0x1ccc3cc811505d6 0x1d410c84cf09a6 0x1f0c3dc87530fa6) (w 0x5d426a84d90f52 0x314a050c02915be 0x66c5e28b1d0a7e 0x1bc08787c2815f)) (q (w 0x1354103820d03be 0x1e62069cadf02ea 0x1f0c44984cf0caa 0x209413a40eb82ea) (w 0x8742d48469019e 0x1bc07540ef8bce 0x16343d4853f0416 0x2b7c26a80d3037a))) (q (q (w 0x6400d80a1015e 0x20ec52340298052 0x642f38523005a 0x284014801b0312) (w 0x1f445f6853c8053 0x136455481c70143 0x138c0ba84db09aa 0xa600c801b0052)) (q (w 0x6400d88bd09c5 0x34641928964815f 0x2bc41a640d393b6 0x14fc014801b02ca) (w 0xb02075c0af0032 0x3ac4b840f18e9a 0x135418780f102ca 0x3ae00d81850052)))))) (q (q (q (q (q (w 0x3ac52f88cd0045 0x614014874d09aa 0x14fc10340eb8036 0xd1c0dc81c10b1a) (w 0x6400d80af01d6 0x284c50840eb8052 0x26b406985cb0382 0x9fc07589db11c6)) (q (w 0x34e05780290036 0x3ae037866f0f31 0x26b46378b69038e 0x9fc26a84d9137a) (w 0x2bc62b8b6f0fc6 0x34c15c834705d6 0x1e22078c0290036 0x21342b3880b01de))) (q (q (w 0x2f744518a6d0322 0xf8c0ea881b040e 0xcbc40881df00de 0x1943f1841101e2) (w 0x34c5b782b918ae 0x135426c80af09c2 0xa43a6801b0032 0x23344d9875280cb)) (q (w 0x135426c87b90ee6 0x6c62b818516de 0x2db459740af8052 0x1f3a069c18909c6) (w 0x64429886f709e2 0x11a41ac835b0daa 0xf442d085cb1016 0x150c60080670c52)))) (q (q (q (w 0x9fc2f381e10a7e 0x103c62b818909b6 0x19445c84d916de 0x2cdc06984e1005a) (w 0x6400d82b9015e 0x116c1bc40678052 0x32c40585af0712 0x1fbc2b5862306b2)) (q (w 0x7540448241109e 0x82c0de81bb033a 0x2cdc0698067040e 0x315c2078347015e) (w 0x13642f38b6f0572 0xa43a6801b0032 0x33c05d406780ca 0x23a42e58233019a))) (q (q (w 0x82c29f86290b46 0x2421380d100de 0x5fc09c8c1f1632 0xd1c1a6832502ca) (w 0x22e4033827f09aa 0x641ea802d00ca 0x342057c01b0052 0x1bc317832514be)) (q (w 0x6e4578820d0a7e 0x9fc26a83d5015e 0x19445c80670036 0xb60148019005a) (w 0x2aa40e388b90141 0x135426c864f0b8a 0xa400d84db04fe 0x6401684e300ca))))) (q (q (q (q (w 0x6c00c802d01a6 0x1f4c4d387d8805b 0x136c3e187b90fa2 0x6403284d9030a) (w 0x28601684d50036 0x5b4057c8370ea5 0xe3425b843e8197 0x11c41af8125044a)) (q (w 0x1bc42ae879908e6 0x2bec3fd830f1026 0x32d40bd834b0fae 0x1bdc4d287730196) (w 0x14c438886610dce 0x1f6406a8b290c6e 0x1e243e787d30ebe 0x28427087c30f72))) (q (q (w 0x194033802d030a 0x136c00d80290e9a 0x135426c85950032 0x6e18e89ee8033) (w 0x6c6888b810889 0x269413980cb0ee6 0x1ee43af829701aa 0x14c434f86370cc2)) (q (w 0x54418987988037 0x2e040b18115024a 0xa606287c302ee 0x582016cadf015d) (w 0xb45c080290d6e 0x301a014c7b904e6 0x1312016c7a90d6e 0xcfc0af879905d6)))) (q (q (q (w 0xac50e40658c82 0x9fc189840302ae 0x19e0bb8019018a 0x109c2d785b5036d) (w 0x1ce42e08b1b0962 0x7a410e86e30416 0x49416c82d7038e 0x19c3cc86cb05e6)) (q (w 0x1cac124818b0bce 0x1ea4310850b0cc6 0x1a7c00d8029019e 0x1e2431b86610a62) (w 0xb426c827f0032 0x13543e18b290d6a 0x1d403240298fb2 0x224c0148adf0ea6))) (q (q (w 0x13643dc80190f52 0x198459486b50fae 0xa65ae87d90c6e 0x104c3cc8995103d) (w 0x2d4416584b30fa2 0x2a7c46f8773119a 0x18dc373801b0052 0x1ee400c85e70f12)) (q (w 0x1f645ae87d709b2 0x1e6200dc4d50f86 0xb432082eb0992 0x8d459486b5067e) (w 0x28b43a68d110f52 0x1ea43af829f0032 0x1f6400d874d145a 0x6e3eb801916ba))))))) (q (q (q (q (q (q (w 0x224c59486b50891 0x116c35b81750502 0x16bc193831f04ba 0x173412d83150c5a) (w 0x62c13f85e70036 0x147c1c0401b8032 0xa600c827f04b6 0x124c22281230fe1)) (q (w 0x344406a89a30cda 0xa1c15b87890ebe 0x2004307898b02ea 0x179c2ca85af0896) (w 0x172426c87b90492 0x13543e1801b0032 0x5d405487a8805b 0x326c092875f169e))) (q (q (w 0x8d412a87990f12 0xa43ec802d0472 0x13543e1801b0b92 0x37c05d40198032) (w 0xa602081508037 0xa8c06e80e10011 0x120450d402d8c72 0x15b44708b068083)) (q (w 0x19e2ee8c8e80cb 0xb5401e81e90d19 0x154449240a185ae 0x2be060883e8153) (w 0xac423584f90bc5 0x14d205dc5ed01ca 0x18840178737115a 0x42a017c1251652)))) (q (q (q (w 0xb8a065c11104be 0x3332066c2e71506 0x26440ad40d197be 0x1a7c33886a917aa) (w 0x12c1e840d38ce6 0xfc402580b281bb 0x2ce2f5867b10ea 0x3864878821031d)) (q (w 0x3be002801915f9 0x250a078cbdb18d5 0x2e1a07bc85d078e 0x214c30740fb89c2) (w 0x97410440fd8bba 0x1e7426e879a81ff 0x4164d089208207 0x248a087c99b05b1))) (q (q (w 0x1c9c2e141198032 0x1f444648ab2826f 0x144ea41398fa6 0x55626b86be828f) (w 0x291c0018aa50091 0x2b1437181f503ca 0x1d3435b416d868e 0x164525805282df)) (q (w 0x14e03f894f073a 0x2e3a02cc03f0149 0x295a0b9c1df0c8a 0xfac0598cfb1012) (w 0x2ce01d83670032 0x2cc0e587f519f1 0x3543ff40b38076 0x3be2f380ee8303))))) (q (q (q (q (w 0x60e0fa8c5d1035 0x6240e9885b0dc5 0xb240bc80cc830b 0x2264186820b030a) (w 0x1d3404581d3091a 0x7c5ce8088830b 0x74c18682070416 0x2e7c159818e8113)) (q (w 0x336455687728343 0x5e40d0850b105e 0x224243818502ca 0x27141a541b796ba) (w 0x68429181b68377 0x6ec24381850112 0xaf444c81a08113 0x33410541b7958a))) (q (q (w 0x6ec0bc81d3061a 0x1bcc3bd40cd890e 0x23a4556877d17a2 0x2da41a3806f05d6) (w 0x2d7406681a10382 0x5e446f8089036e 0x121c0c281bb02ca 0x6ac43640898c2a)) (q (w 0x4540af806f041a 0xb242978b5d11d2 0xb1c5a789930382 0xd1c0e0874d0112) (w 0x18542438185061e 0x2260b2808902fe 0x14545cf82a70dc5 0x6143a68089158a)))) (q (q (q (w 0x63a044c615090e 0xd3448c848d0382 0x19cc51287d4819b 0x233444f86e10b62) (w 0x1dcc3c4875f0fae 0x31120dbc61516ba 0x6dc06a82070322 0x17043c4875f119a)) (q (w 0x2c0c0c7852f04c2 0x26e40b285070e9a 0xd14143808902fa 0x121c0c281c1019a) (w 0x145440d41b78c2a 0x1d340db81d30592 0x614066808902fa 0x163a0dbc615090e))) (q (q (w 0x2da45ae80910152 0xd1c1758b9f0a46 0x2244dc88df036e 0x121c30a8185019a) (w 0x5740398c248113 0x4bc4c940a982c2 0x6de25f8bb6830b 0x47c33680a3087d)) (q (w 0x18ea0dfc6370dce 0x21f20e1c4e90ffa 0x238a0e2ccd510de 0x34644b241d993e2) (w 0x78e58f858e83b7 0x6243f541f793ca 0x7fe27487fc83f7 0x1461f980510db5)))))) (q (q (q (q (q (w 0x1c92104c5150cf9 0x2ddc1f8422582f2 0x76c4ed422d841a 0x8b6116859083b7) (w 0x19b44b082d10925 0xb4a119c33302ea 0x12fc20984a70716 0x136c534423599ca)) (q (w 0x8f62db85528477 0x91e2ab81c90a71 0x926221843b0b5d 0x9662fc833b0b0d) (w 0x96e31f82fb0ddd 0x1bcc3a28489131d 0xb5212fc5b7044e 0x1a943318ad317ea))) (q (q (w 0x2b0c3ea427b844e 0x1c544df898e84ff 0x5944ef4285844e 0xb1c6458868852f) (w 0x464053429989ce 0x1c1445c83110ff2 0x1e22053c1750e9a 0x203a150c1750e9a)) (q (w 0x90c05c85c50abe 0x1c14188832314b6 0x95c0ba874d1172 0x45c4ac870e8487) (w 0xc2c18e87990ee6 0xa8e17582a102ea 0x5d2152c0d302b9 0xc7c3fc42a797ca)))) (q (q (q (w 0x49406981808553 0x157a157c17501aa 0xb5a160c8a90b8a 0x5d2162c2f50446) (w 0x285462d42cb9606 0x7dc45c42d18bc2 0xec433587b885a7 0xbd63e8809700de)) (q (w 0x311417a809111cd 0x226c44e811500da 0x3542e08799006e 0x4640bf87d5055e) (w 0x1e2444689dd0f86 0x59414381db0e9a 0xd1c5a7856f0696 0x15c40c782b30ebe))) (q (q (w 0xb4c25688b902ea 0x3543668798806f 0xe4c1c8814117ae 0x5943a687890f86) (w 0x2d3c0ed87d10696 0x22e40ba82b30ebe 0x12fc0bf4141895a 0x164420087b90282)) (q (w 0xd2c01b870d0a2e 0xb4c2b8818f0566 0x98431688b902ea 0xb4c2b8818f068e) (w 0x2de201bc8b902ea 0x5060ba874d1212 0xbd6234863908c9 0x1d340d78913004e))))) (q (q (q (q (w 0x1bc0af430b82ea 0x1c1c417830b041a 0x126c2c584dd0a72 0x226c32787d5022a) (w 0x1b8c0e381410232 0x2d3c13080370f9e 0x5941a3874d031e 0x5d40ed87d10696)) (q (w 0x22e416985710aa2 0x21341f28410806f 0x145d1824505ea 0x162c5cd8b051136) (w 0x24408c83470e9a 0x5060ba834b0b22 0x308c44d886d02fd 0x175c2cd8411043a))) (q (q (w 0x7cc0a0862d0b6a 0x1f3c26e85390e06 0x8343ea82990122 0x6e408c8591038e) (w 0x30fc08481c115e2 0xb4c2a880370316 0xd1c1a581db0fa2 0xde0ba874d1172)) (q (w 0x1e62084c1190fa9 0x1e242ca82af106a 0x1c220a0c1750e9a 0x19cc209869f13fe) (w 0x29c3cc81811a16 0x171461e8855095a 0x1d7c06a81410faa 0x2ec43a6818f0f12)))) (q (q (q (w 0xaf415a828717ce 0xd2c0b28037068e 0x2de4583414182ea 0x34c62287d50322) (w 0x5943cc870f022e 0x1d7c06a828710ee 0xaa40c78b65057a 0xdc5f387891762)) (q (w 0x29a069c1750e9a 0x2cfc3a140a783a6 0x18bc3ea81f9044e 0x34c3b984bf00d6) (w 0xaf43af80a70f32 0x21dc5b28165050e 0x1e243e182a9031e 0x2f9c5d8874d0282))) (q (q (w 0xda053c175006e 0x2ec40c740d38596 0x29ba0a0c175006e 0x18ac2b585e1142a) (w 0x29c01b81410ba2 0xefc034403781a6 0x152c3178145011a 0x15b41058201109e)) (q (w 0x29c01b887703ae 0x1bc337403782ea 0x23ec0e3860d16d2 0x1e6445c85450a96) (w 0x1cec25d83bf031e 0xc7c192832305d6 0x59431386250622 0x1a601b8175068a)))))))) (q (q (q (q (q (w 0x23ec3068bc31941 0xdc4f888b8811b 0x1514046818e814f 0x189c312831f0646) (w 0x1a401b8175068a 0x22e45b489ac81a7 0xdc18f8323031e 0x163445c414182ea)) (q (w 0x151c0c7808d037a 0x189418f8323040e 0xdc0ba83450c4e 0x3ac0a0408d80d2) (w 0xc4419282eb014e 0x5d404681c702ca 0x20e416840a7806e 0x2f9c069818f0a86))) (q (q (w 0xd14034808d014e 0xdc0ba831f0646 0xdc19182ca80d3 0x2360ba8069069a) (w 0x2340c78c3f1171 0xc7c1918069069a 0x1a60ba80370622 0x281c2728ba10819)) (q (w 0x46468c856513b6 0x30fc51a834d0122 0xc440a088b913b6 0xc7c1918069031e) (w 0x1784034c175006e 0x11fc5b48a1a811b 0x1c3c0af875f00de 0x2c540b2866102ea)))) (q (q (q (w 0x1dcc08b874d0f12 0xdc1888799064a 0x311c4fe40a782ea 0x56c16c87d5038e) (w 0x1dcc08b80a70d5e 0x2c0c04687890f32 0x1d340c7806917ce 0xc7c192832305d6)) (q (w 0x1a60ba80370622 0x724051825111dd 0x167c2cd8015039a 0x241c0f984f10a72) (w 0x229c35686ab0df2 0x6c4175815b1066 0x137411381910aa2 0x2de40cf87cf0fa2))) (q (q (w 0xc4445c81fb0b1a 0xdc153806902ea 0x17d408b877c811b 0xdc19286f916ea) (w 0x196409b40a382ea 0x72421985f304a2 0x1c7416a859f0b36 0xbac30a80a30d5a)) (q (w 0x1f0a051c4dd006e 0xe2c24784130952 0x1c1c38f85370b3e 0x23408a80a304f6) (w 0x1f44175822709ba 0x64449f85510362 0x16345bc819f0f9e 0x5d418888b903f6))))) (q (q (w 0x42401b82a700d2 0x1c3c33b875e811b 0x19840f9859b0b6a 0xbac0ad86af0d56) (w 0x89c19287730596 0x139c41c87cf09ba 0x63c16087d50fa2 0x2345f382430646)) (q (w 0x5d40348037063e 0xdc1928773022e 0xc443cc82a102ea 0x58201bc175006e) (w 0x33464a4069910a 0xdc5ae408d8696 0x147 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(9,1324114368224616471),(12,1990879),(13,7748434236364347834515),(14,9076888077435344642183),(17,819738703655338010),(18,74357424408491479264772296),(20,544759510679549847462585991314),(22,1004403334365520010),(23,38690238395622304749420603),(26,72845750544066088493457553),(27,2072705),(29,133605495619790),(32,9187586561772730458265),(33,770203506942501000),(35,981886983751221391),(36,1360011),(40,70730351783723065270427790),(41,8191291231262745960587),(42,576510784042172438),(44,34457153131865357024452614),(45,1053962173398212751),(49,106114483200033),(50,9335174031210683383981),(51,1121529912375025817),(52,2066283055127843749902),(53,1139547611231649965),(61,2877773149089082458118),(68,8892384591956231037019),(69,1135039612953886892),(70,9298244509315624296608),(71,113648177709826069652488308),(80,777458383419313630123598946344),(81,2031745),(82,34456525915544701768908806),(84,14352854951277199802385),(85,8117414157133615882380),(86,7526992244335807979656),(87,56826413324833400894414988),(89,1094507216106135770),(93,75264229494202588986794137),(94,129205569806493),(95,8377244306560908820678865173569565),(100,9298240005717674803242),(101,7969808679346279465096),(104,119859250954267),(109,1992356458997280227334),(110,71334740861516985543000203),(112,67404588137026539754799246),(115,122607828803737),(119,1094501167113879699),(120,8228090130621636223126),(123,136905372786893),(125,9076892588182670106771),(126,75264635376617605148655798),(127,130304812982440),(129,8634112156672665083962),(130,76473708765689471984951513),(132,114),(135,316950433268979296791528030234),(153,8191340772507713495179),(154,102265051635847),(156,109417084915129658790273098),(157,609136020754384720533869150408),(159,309521584070553912365539541018),(161,96720965417136211108495392),(163,9076888057641786589319),(165,138554573144173),(170,1058466322915647623),(172,1318502717786347765770225310580742),(173,11585073225236054728730),(174,157232310468630),(175,157232310468622),(176,157232310435854),(177,157231907782670),(179,1414228700761120794),(180,105563586428961),(181,11806492703664504242205),(182,41875732796355505005556522448267444406),(183,12282200097),(184,133605428519114),(185,1135039063265132731),(186,1572993),(193,9187564044323342696621),(194,986394433817034909),(195,222104838832168),(208,869297543963803801),(209,133605830910099),(211,869297543158366241),(219,9335052420824390131869),(221,106115422748825),(223,576510785048805395),(225,15503966322),(226,4611951758295341178894),(229,132505379938511),(231,2140020494574620327942),(232,1819512526527094794),(234,113259563843727),(236,9335151512113035043005),(237,139104396075196),(241,1139543212715212988),(248,33853944816850376856051752),(249,3449203),(251,139104396083388),(253,128658498338985),(255,16577781874),(260,9298280541963685781675),(264,1558296054712582170),(266,1094478076094775450),(269,4132304886632550826000),(271,17833685210871661313736710),(274,106114214764697),(278,8892330557008382443662),(279,11806461178465904492561),(280,12953493537),(281,2398342472750273396758),(282,4126130632636805403974371225820104741190328347),(285,74962477695182192657350755),(286,4612231017211802509372),(290,1089987120515678387),(291,13355951674954057474093),(292,1108019113828720818),(293,34456636623030742931537938),(295,1826894),(300,62481180045574414184449226366842839073),(301,4612194957624229470234),(303,316950433453550337362550546487),(305,544759813944144032382082695302),(315,8117432186925086769185),(316,9150449853955188408377),(318,16577806509),(319,124259512238194),(321,8043645207331847995452),(322,4503239691821367914301845013979178),(330,11437526317883373985814),(331,139101174210593),(336,1056822),(337,851279844032725017),(338,58334913813285427608764438),(341,1121502422638067854),(342,65288746528717261354746001),(345,106115490029721),(354,11585073224685896048666),(356,1116994424628682904),(357,136901614207105),(359,6491138615640113003696900110884896),(367,120409208348827),(378,118761350283414),(380,114852675792886373519155245),(388,37478951172067865624117276),(416,1441187618913386528),(420,1108007567613960327),(424,216059672625224),(436,1107999317854109831),(440,891425031574052344718489354278),(442,103916399558813),(447,133605361328329),(449,856711332602670283501880361034),(450,66800678634040638034854036),(457,121510666248348),(459,1108007564190883911),(460,3416427),(461,1085496717980852429),(463,1139539913509396685),(468,8670969628123867521163),(469,1062978719373934731),(471,130305953980587),(480,129207784546474),(492,1630361895557636173),(494,1990875),(495,1504245711217672206),(496,1085497266461565127),(497,119860794843279),(499,8117288054694178029595),(510,1121528812595175628),(513,1094478076094685318),(515,8892253969423082332296),(520,117112015798416),(524,4206317070399232958482),(528,2040015),(532,8966117539350199099539),(535,9150639008432972570679),(540,4990071994998751012451958110961798),(543,1558295504352788506),(546,70370891841550),(548,11806781000567618994208),(550,119311173279886),(552,563016481593032760),(558,2023538),(577,76171514222288910174363864),(584,1288061931168702486),(585,576491542320398358),(586,576527280542253112),(587,37783396497502685851615297),(588,9335169527061702738093),(591,9298244509315087302825),(592,67103500542408130997485714),(597,999919527893614667),(602,3431499767861029175324),(614,9335052420824927109274),(615,576510784042172430),(631,13208413754460270542886),(635,135805324288170),(645,3539072),(647,13208413748962376736809),(649,981897980947316763),(653,16980074669),(654,7674566194725924208775),(663,76171477306278366437277864),(664,3440768),(670,576519582752784426),(681,563013732679901244),(688,195614173428622344027323498511),(689,2515296122368783587787465577086982),(699,73148867591322213893497014),(702,106115422748829),(705,13577348635934797389872),(706,563012083009585200),(715,7343088965789655503642497999257626),(716,576524531696156754),(728,1099011912359174291),(734,76171182131347189529133243),(736,15503335559),(754,9076834034240018096334),(756,73148646198845036336513074),(765,626472622208523650349258973356),(766,37480832969660159670714408),(767,1035930730847641768),(772,1121528814205870265),(784,3408000),(795,3506304),(798,563016481593196636),(800,11806479192865622130720),(801,544997684231733304),(803,157240564908046),(804,213856219643910),(805,11409670183),(806,216055242899462),(808,76171477328801312108085426),(809,213308745809960),(811,222652312666118),(812,224853617901608),(813,1139543212648317098),(814,1085497266394464400),(815,12765628834200420999227),(816,3514655),(817,3547451),(818,3473536),(819,66496823744058005491163275),(820,576493191252230170),(822,70370891874326),(826,1121498023584923801),(827,136905573728409),(831,220455571390504),(832,3186983),(835,1094504467595583690),(838,3910943954999190028298),(840,70730351788228314701971594),(841,76473745677191467822153941),(842,4722884455657577693222),(843,213310893555784),(845,316949224343213723158590046230),(846,136901480038553),(847,3449143),(850,3547447),(851,3383611),(852,3416379),(856,544999334170386520),(859,12886179873),(860,8191345281055680061587),(862,3547457),(864,8191340771957957787802),(865,222656742391880),(866,136904768422041),(867,136355885244595),(872,3514703),(873,8929070911222122463402),(875,1801502528748806162),(877,70730351783723065270190218),(881,126456052400296),(883,3514715),(887,576493741612089370),(888,13208413754460270772294),(889,563016481593065532),(890,129207784136843),(891,3449191),(892,3481959),(895,16576913525),(896,14020088508102268911676),(898,16913399937),(905,544971292731113504),(906,4722884429266077171738),(907,1116998272919207993),(908,3416435),(909,74357424408488180460994694),(914,106114214789273),(916,96718788228419618752167965),(918,609122116668194192911713435674),(919,139104060407925),(920,127007485771918),(922,4722848418613416312911),(927,576493741612023834),(928,65289669010057027776749704),(929,2066283061724913541134),(930,4722884429816101527578),(931,76171255940843675956478008),(933,563013732679901276),(934,1581239),(935,9150404794861318774800),(941,576527279736946744),(946,9335142475223409205418),(948,9150404801458388541468),(952,8228090130621636362390),(959,576510782230208526),(984,544759209186050273497125691537),(985,133605361270938),(990,16712130674),(994,9187586566721338089641),(995,8634058074443668545626),(1005,9150639029324163661929),(1007,9187586567272771625129),(1009,10470162465),(1018,14832836817),(1021,136354877808745),(1025,3449209),(1026,3088705),(1027,12482994203),(1029,14564294809),(1032,15772115086),(1034,3099395317540793450536),(1037,128108541165738),(1043,119311240405195),(1044,134706416558269),(1045,116562259992721),(1047,3547423),(1048,129205166981262),(1049,18136064262251954405949466),(1052,136904701657257),(1054,1121529362753642697),(1057,1094477525801844870),(1058,11437526296992653131814),(1059,36573880323514957748928556),(1060,76171477328801312108126386),(1067,2629947),(1068,88521223381056),(1070,136905372827879),(1072,1818807),(1073,1139543212648317130),(1074,106115288629401),(1075,1139513522008596634),(1076,1892574),(1077,120407060603014),(1078,102814874558598),(1080,1504311682250915854),(1081,131955691233486),(1082,127007553347786),(1083,139101174341792),(1084,1139531116141191322),(1085,15503646890),(1086,1288061931168702478),(1087,8191300236812263563411),(1088,101167352135833),(1091,1035948324644380819),(1093,127005875388566),(1094,139103053766856),(1097,136352328237113),(1099,1139547611231617208),(1100,106115422945453),(1103,102815814008966),(1104,15772115110),(1106,34758831188952601950634006),(1109,1094504467595583658),(1111,76171514222288360351178936),(1112,999913480378720398),(1115,127008090218646),(1117,981897982156300435),(1119,869293695404605564),(1120,121508719665298),(1121,11806479223652350337056),(1122,127005875323022),(1124,128658296430691),(1125,41377130281449111746390438578101010632),(1126,14631010331),(1127,12550545547),(1128,13893066891),(1130,1108007568419266707),(1131,1117025214578606248),(1133,547217860042301974545221910664),(1134,16175014089),(1135,138553096110173),(1137,1139544862318485724),(1138,102816753819802),(1139,1163303),(1140,2351232),(1142,70730351792736862400528588),(1143,1918659564040838266886),(1144,1085495067438309519),(1145,15839395952),(1147,2914878330061172637728),(1148,70370489188366),(1149,16712130787),(1150,16174940269),(1151,113809252540554),(1153,62871780292669494613074056),(1154,1117027414004408500),(1155,3481963),(1158,139104060407989),(1159,12684992654),(1160,76171514222288910174322900),(1162,75264709168105197135397064),(1163,4722852930459380867114),(1164,12953493664),(1165,1135043461982617789),(1167,609139950206024829994548912278),(1168,1139543212648243404),(1173,999919527894032538),(1176,1040434328797143185),(1177,13892919431),(1180,76472749431397802342301729),(1181,11806479192865420607517),(1184,13356005721448725102666),(1187,1139543211641249949),(1189,76473745654651475627057297),(1192,2040027),(1194,1139547611097522349),(1195,576496490189815840),(1197,61057026490673648194666635),(1200,576496490458316832),(1201,1139531114798792861),(1203,16712098014),(1204,9335137998015013953709),(1205,8707921672962785788108),(1206,120960977428627),(1207,12953321529),(1209,2039886),(1210,1108001519159402643),(1213,136902150979737),(1214,576522881690370096),(1216,1558296054712582203),(1217,74961592125354319019557047),(1218,9150512907648506642489),(1220,132506990518417),(1222,12416524427),(1223,576524531696025650),(1228,127008090243279),(1230,1288072926284955665),(1232,9335169527061702992077),(1237,1842040971433844776),(1239,106114483224733),(1244,106115422724241),(1245,129205569806496),(1248,12953321533),(1249,2040030),(1252,76473450479738995181469900),(1254,8929264585249767751881),(1255,9335174027361318961352),(1256,562985691509030944),(1257,9335169527061367455956),(1259,132506990731433),(1260,132506990649549),(1261,139104396075216),(1262,139103053611165),(1263,139101174235293),(1264,74357867130350348208341190),(1266,16175169737),(1269,9076798002142920499353),(1270,66496823744058005826723980),(1272,1139543211708735677),(1274,1139516821147566234),(1277,8929066404872709161106),(1281,9335133493862006169661),(1283,9335169527061703000269),(1285,121510733349021),(1287,74357867080793157906251926),(1289,132505379938449),(1296,8929278100440655659046),(1297,842273747780214938),(1299,1139543212648317115),(1301,103366643736719),(1304,9335137998015014060238),(1305,5111783788617652277633345994293448),(1307,59822521210098784730594229708680224808),(1308,139104597278893),(1311,12617998509),(1313,1837530776011939919),(1314,1139544862318100653),(1315,76171514222288360418246828),(1316,8966135553747634798738),(1318,76473708738656327737770163),(1319,64383048328715367900954771),(1321,1842034374364004401),(1322,1139516821147631786),(1327,10470228001),(1328,13355924648406880313355),(1329,75264709159085901977419922),(1330,2015439),(1331,127007485812883),(1333,626472622208523650349258932396),(1336,3408064),(1338,5111711971772808855189187672096916),(1339,106114483224718),(1340,65289410557456870878118033),(1343,8929282597447173218449),(1346,129205167079578),(1347,222657211752454),(1348,102816485294234),(1349,1139531114798727325),(1350,7674714813513627435144),(1351,129205234262170),(1353,999912930287337611),(1354,8670969634721743102099),(1355,128655344107686),(1357,8670987648019868237962),(1358,916146356987535491015058538524),(1360,9335151511563211866284),(1361,13892894865),(1363,1062978718434410635),(1365,103366643761299),(1367,119309225959481),(1368,1103514961828012178),(1370,8117432186374928293921),(1371,76170997470230225832083610),(1372,139104395853997),(1376,105563586273341),(1378,1135044011470176425),(1379,1089973926375932043),(1380,127005942538390),(1381,65288783381671362860073107),(1382,986402131404865678),(1383,131955220938833),(1384,864769203177062433),(1385,11437499272096421175334),(1390,8892393622248183275693),(1391,12886081569),(1392,936854285005684769),(1394,12953542829),(1395,12617998506),(1396,9335169527061367193780),(1402,1139547061341700269),(1404,102815948292238),(1405,1116992773347606578),(1409,136902151184556),(1411,1139547611231781052),(1413,106114483200153),(1414,8670987648019868377226),(1415,129207784521915),(1418,136902151053472),(1420,11342585991),(1421,80274080784518),(1422,122607896027302),(1426,8191345281055142944907),(1427,8670969634721742692491),(1428,3383424),(1432,128655344214185),(1435,139101174456504),(1437,139104395796653),(1438,128108608643242),(1439,1392655),(1444,136905573990569),(1446,12953550881),(1448,12765628834750780792858),(1449,1121528812594897041),(1453,12953518113),(1455,9335151509361906786461),(1457,74357535124988017478615246),(1460,15637749902),(1466,13208386729564038815782),(1468,130307832889510),(1469,130305752514731),(1472,319503),(1475,1108019114163789971),(1480,13355924648408021327914),(1481,527418073891008798754985894024),(1482,15772123323),(1487,106115557187752),(1489,103366643605651),(1491,1139543211641364653),(1493,129758144512187),(1498,986403781008244890),(1499,8191345281055143190685),(1501,6899906535768945041562),(1503,9076798004892505047190),(1504,133605360877718),(1508,15503646859),(1510,71032730772026571004960902),(1511,120409073991835),(1514,11437499272096421175318),(1515,1139513522210095258),(1523,139104932995265),(1526,119860592730187),(1528,9039994594235728462031),(1535,84122774159498),(1536,10268893322),(1537,75264635376617605148713146),(1540,1139544860841705629),(1547,129207784661131),(1549,846779546430816403),(1551,15771771019),(1552,1914089222441812010),(1553,13892894855),(1554,213858971246598),(1555,352271),(1556,1359887),(1559,213858702778378),(1560,139104395567261),(1563,921139219441970303187357696050),(1564,15975398314228970872875),(1565,1139543212648267893),(1568,13872496542763753201720),(1570,2066283055127843782678),(1573,72845418363038630533013646),(1578,96718788228417418722279441),(1579,12953297049),(1582,1121528813870096557),(1586,1121528812259319953),(1593,846779545893945483),(1594,626446022704158281875865084041),(1596,6235720156976579199116),(1599,66498483964537087903039633),(1601,66196547657538609962229900),(1603,138546586230899),(1604,62870046285209169762017416),(1605,1040455773703315625),(1610,1135039612953886909),(1617,990912328102002771),(1619,1139543762806513837),(1621,106115489800337),(1623,86445317270822095826673681),(1627,106115221528733),(1628,66800715464475091397607563),(1637,1135039612953878697),(1639,8486484144393913065499),(1640,129205167120553),(1641,1414163272303001629),(1648,55616380669045303061651592),(1649,1139514621117661341),(1650,9335052420824926757018),(1651,62871558931738411075223692),(1652,9335169515515353694236),(1653,109412029908202684592807978),(1658,1049465170840576134),(1662,1000363755068018761908720402476),(1665,8634004038394227417114),(1667,1108007568620511367),(1672,12886147105),(1673,7969714102104837218440),(1676,139104396075209),(1678,105561505374267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442898 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8a053c9670fa9 0x23ec5e640cd98ba 0x2b1415d8091148e 0x206c37185910312) (w 0x7c05180370e9a 0x7e0ba820b040e 0x9cc14388af068d 0x3540b086730d3e)) (q (w 0x145407b80410ebe 0x28c0b2801f0bbe 0x82c03782070322 0x7e01b82a102ea) (w 0xd2c58a80cd0595 0x28c3a6801f069a 0x7e01b870502ea 0x87a020c0370e09))) (q (q (w 0x2c0a066c193032a 0x28c1a6834b03ea 0x1f52069c175003e 0x74c60140eb81fa) (w 0x7d41a3858d0c0a 0x5d40fc885d09c6 0x7c0eb80a30082 0x1bc4738b7481ef)) (q (w 0x89c35087430df2 0x74c3cc816517aa 0x141c14381d70fa2 0x7e442e87cf0b1a) (w 0xd1c15e875f01aa 0xa840ba801f03ea 0x1f52069c0a301a6 0x34e02080d301ee)))) (q (q (q (w 0x183c3e28265031d 0x10405182cb068e 0x28c06985e102ea 0x7e430483468083) (w 0x7c051817503ea 0x6431d40d38082 0x63a07bc0a30bba 0x11fc3ef875f0546)) (q (w 0x71c07b80410bc2 0x34c1658347003e 0xdc38280a302ea 0x1a4201bc8e9003f) (w 0x185c2cc404189aa 0x199448385370e6a 0x1f52051c01f0722 0x8f43d740d381de))) (q (q (w 0x297a077c7b50f5a 0x3de0b287a9135e 0x25f207ec01f0c6d 0x1f6c3f24119803e) (w 0x49417982d6826f 0x89c14480a08283 0x1f44ad4145836a 0x60645587d482eb)) (q (w 0x1f520c5c4230fa9 0x16b43ea41bd8472 0x8062d787d48383 0x175a10fc4e10fa9) (w 0x16542ec42398b2a 0x94642187d48487 0x1f5213dc59509cd 0x7c1a142998b42))))) (q (q (q (q (w 0xa8e2ca842a8543 0x17da153c5c50fa9 0x7c2fc42a9803e 0xb0620e87d4855f) (w 0x1f52165c4270fa9 0x7c2c042d18b4e 0xb5e00f861a85a7 0x1f5216cc01f0c39)) (q (w 0x8fc3ea430b8b8e 0xc5600f833e847f 0x1112190c01f0b0d 0x1ecc3ea4327803e) (w 0xcbe2ca84e4865b 0x2442198c5951209 0x7c249433d8b2a 0xd0e2ca89d2867f))) (q (q (w 0x2ca21a7c59513c1 0x7c24a4355803e 0xd9e00f850a86bf 0x18821bcc01f0a61) (w 0x7c332437b803e 0xe1e00f87348703 0x19b21c4c01f0cd1 0x1a1c3ea438d803e)) (q (w 0xec62ca89cc875b 0x281a1dac4290fa9 0x165441e43cd8b2a 0xf5652487d4879f) (w 0x120a1edc595158d 0x165441443e58b2a 0xfee00f869487d7 0x1f52200c01f0b31)))) (q (q (q (w 0x21243ea440d8b62 0x106e32887d4881f 0x1f5220ec5950931 0x16545744423960e) (w 0x10a62ca8a6a884f 0x1f52215c01f0ddd 0xdfc3ea43dd87ba 0x10ce5e087d486ff)) (q (w 0x1cfa220c8970fa9 0x7c62a4443803e 0x112e00f8744888b 0x2fc2229c5950e8d) (w 0x165465344558b2a 0x116600f875a88af 0x268202ac01f00a9 0x165400e445b8b2a))) (q (q (w 0x11862ca8a0e803b 0x1f5221cc5950871 0xec3ea4469970e 0x100e20187d48077) (w 0x1f520b8c1710fa9 0x7c0a140bf817e 0x85610a87d48287 0x1b4a238c5951465)) (q (w 0x7c4ab44738b2a 0x11ee2ca88ca88ef 0x5aa240c5951561 0x165453f416b803e) (w 0x121600f87148907 0x1dfa243c01f0e51 0x7c34d4489803e 0x123e00f853c891b)))))) (q (q (q (q (q (w 0x15da249c01f122d 0x7c47c44958b2a 0x126e2ca8a628933 0x17a2254c01f0e59) (w 0x16544fd44b38b2a 0x7c2ca8a20896f 0x131648f87d48977 0xbe2264c01f131d)) (q (w 0x16543b242f9803e 0x1ae03587d48997 0x2582032c0650fa9 0x7c01744d1803e) (w 0x134e00f8afa805f 0x1f52267c01f099d 0x7c01140198032 0x68e0d187d48047))) (q (q (w 0x1f52059c0b30fa9 0x7c68140fb81f6 0x43e00f810e89bf 0x9120a3c595028d) (w 0x165408242458b2a 0x6fe00f81be820b 0x962124c2490fa9 0x7c12f4259803e)) (q (w 0x7e00f828484bf 0x1f52142c5950bf5 0x1d3c3a8406780ce 0x127e0c4849e89c3) (w 0x1a42272c3550e6d 0x16dc15744e78316 0x119c20f833c89f3 0xe0426e8c20867b)))) (q (q (q (w 0x2ac09e815289fb 0x13fe2848b74827b 0x12ce3c182270965 0x252285c227067d) (w 0xd5435a41018202 0x146606788b68a2f 0x108a01bc03702bd 0x223228fc06b13e2)) (q (w 0x70c57a45239676 0x70e2b8851f0032 0x166a204c4090b25 0x40c5ba84d104d2) (w 0x1bdc3cd87930f3a 0x328a28fc37903e6 0x89c225859d022a 0x14940b4851e8a4b))) (q (q (w 0x251c55c8b53077a 0x115c1bc81f30b6a 0x196c29089cf0a0e 0xbac62e81f5065e) (w 0x70c5d385710c5e 0x16342918a390b9e 0x147e57a84578ae2 0x13342508a6711d9)) (q (w 0x28e41a1843d09aa 0xca418c845b111a 0x107428f857113ca 0x2b72250c1c308ae) (w 0x1074250851f0ae2 0x5a20e1c1c308ae 0x8e41ac8b5f1312 0x59443b8571031a))))) (q (q (q (q (w 0x63418c842682d3 0xc8c19486b6884f 0x17c055802888af 0x111c22a84110d6e) (w 0x5940c686330662 0xa426086b68053 0x2ae44f28af502d2 0x21dc2b88109084e)) (q (w 0xa60b281c308ae 0x2ae0148be70d6d 0x15c44a585210811 0xa45f380ab15be) (w 0x18bc1c981e28157 0x70c191857102d3 0x28dc61b41e39862 0x19fc32c87230dfa))) (q (q (w 0x7da144c289051a 0x15fc14484d105d6 0x2ac2b881e70c2a 0xc8e1bc81f30dee) (w 0x27221c9c1890bfd 0x40a204c9690842 0x10242f883230a36 0x1e4a081c1c3065e)) (q (w 0x40e0f181030a36 0x9e417584d10f25 0xc8e2b8841d084e 0xc8c081851b0f35) (w 0x40e0f180ab04ce 0x1dd43d582f10895 0x1f1c1444323999e 0xa4408d81c70cb6)))) (q (q (q (w 0xbc4243815b05aa 0x2ac0f386150afe 0x198c35e8227065e 0xde40f986f706ce) (w 0x30c40f181030646 0x16d425942d58386 0x71c175865b0c56 0x1e9c08d84850896)) (q (w 0x78c2b8826705aa 0x46e081832f0386 0x2a7216ac4dd0eed 0x18ac20e85b50812) (w 0xb5414444098ae2 0x7d4268865b0522 0x46c3b6840905d6 0xde437b81f30646))) (q (q (w 0x15fc1978103044e 0x30c405581e70c2a 0x1072081c1c303c6 0x112208dc57110ba) (w 0x1af422442899126 0x3174133889306ce 0x30c405582cd0236 0xc5208dc1e30206)) (q (w 0x1e6216ac2af100a 0x25542b884270236 0xa4416a41038206 0x141c3eb87a90237) (w 0x78c05585710b1a 0x19445d824085ab 0x131c1e984e30492 0x1fd41e2897301d6))))))) (q (q (q (q (q (q (w 0x1ef403582a71572 0x63413382d510ba 0x40c61881c30ae2 0xc643cc4065859a) (w 0x19416a842300d7 0x2bd2032c1030ae2 0x15c431481c30166 0x2ce08180650b6a)) (q (w 0x1fd422482870881 0x1dcc05f8ab90d6a 0x18a4256806b0f86 0x291418c87bd0ae2) (w 0x70c03285b50166 0x40c0f18c310156 0x194175816880cb 0x1962b881c31862))) (q (q (w 0x4e138801304dd 0x2774035c0330159 0x130c688816515be 0x2ce43283848157) (w 0x2ae0b289df0155 0x284c1ac80331519 0x37c06180b2817f 0x1b6003806d017e)) (q (w 0x297a059c56f13b1 0x5943f180b300da 0x1d343c48be70052 0xd32036c0ab0d6e) (w 0x1e240148a5f10ca 0x59435b874d17ce 0x29e2055c2970053 0x2ffc08540b388fa)))) (q (q (q (w 0xcc570814900ae 0x2b7c50981651a22 0x1304261806d06b2 0xd6446e80ab0052) (w 0xa601484c30982 0x10ca036c0190c75 0xf5413f84690162 0x71c27e40ab88ba)) (q (w 0x2fe14883148163 0x12a2061c4e50e01 0x3a40a340eb850e 0x2b7c03f800881d3) (w 0x1fc41583ec8207 0x114027814e828f 0x5260bb8666809f 0x83a0b4c45f14c9))) (q (q (w 0x13c35b405180a2 0x339c1ac417782ca 0x1fc0a3839d008a 0xa8c01d40459056) (w 0x17465c8152828f 0x70e026820a80bb 0x9ca107cb0b031d 0x45c01140cd819a)) (q (w 0xd2c3b9830d0f32 0xaec0c789af01ee 0x1d3419982b5057a 0x90608b844a81ef) (w 0x3dc1a642498f32 0x81c0fa834a81ef 0x80e1018a76852f 0x22153c8770835))))) (q (q (q (q (w 0xe2c5f682cb1526 0x136c27d894108da 0x80c37181ab054e 0x8740678019098a) (w 0xa5c0c8826f04e6 0x1a7c3ec827d050e 0x21dc1bd839906f2 0x1e2407b8919031e)) (q (w 0x80e3e887d30e9a 0x1f6410189c10479 0x1f4c48c818f10ee 0x3de07b87d70fa2) (w 0x35461481a7064d 0xae43a687890ebe 0x3dc59880f70372 0xc4404640f7869a))) (q (q (w 0x89c207408d8696 0x1dcc08b8833043a 0xb1c46b820f167a 0xa1c175874d0f12) (w 0x163445f86150f32 0x81c0c8827d01fe 0x234598818f03ea 0x3dc1a58919069a)) (q (w 0x69c42e881a834f 0x3fc0c7858d03ea 0x24641a6808d1662 0x3de3a680f70696) (w 0xe3434f81210199 0xe4c3cc8379067e 0x3360f387890f9e 0x81c037819100d1)))) (q (q (q (w 0x35406682090416 0xa1c58182bd0ebe 0x3dc0b2874d0f12 0x9043b9406997ce) (w 0x63c0b6831d0f7a 0x2e7c0c185150f32 0x1a41a382eb192a 0x1d343c48be7158a)) (q (w 0x12ec13682ae80d3 0x5843e183dd0b6e 0x1984401806f0112 0xde42838b6903f6) (w 0x1f6464a852f01fa 0x1d3407b81650f12 0x422066c0690fae 0x1e643b981170896))) (q (q (w 0x1d343c48b37064a 0x7d440d40ff85d6 0x1d3407f8c95019a 0x89c20d40cd868e) (w 0x1bc0e284f5043a 0x32543cc8773040e 0x32dc0fa890f0fb2 0x63413e81e31132)) (q (w 0x3dc0b2874d0f12 0x3fe066834700d2 0x1bc0e282270381 0x81c27b820b09ea) (w 0x5b40e3844282db 0xc741328773022e 0x2e7c0c7879904ae 0x1e243ec8c951996)))))) (q (q (q (q (q (w 0xbac3a680f702ca 0x5b607f80cd068e 0x63c4eb819f16f1 0x3fc0b6831f166e) (w 0x1f0a066c347019a 0x45c09287731812 0x35454b8191188a 0x63c15982610ebe)) (q (w 0xa1c0b287991662 0x19407b80cd068a 0x1ee207fc74d0f12 0x15440e387c30926) (w 0x7dc23984d509b2 0x1f4407f810910d2 0x3dc06683450e9a 0x5fc2e0889e82db))) (q (q (w 0x95447281850262 0x28fc573818f0342 0x3dc1a280890f86 0x3340b6849f0fb2) (w 0x16dc05587c28113 0x354622848d024a 0xacc0c884f50ebe 0x22c0c78a970a0e)) (q (w 0x1f5c3a681650f12 0x3dc1a2828700d2 0x3340b6849f0fb2 0xf72055c0890f32) (w 0x4c608b87890896 0x4c43e188df005d 0xb24585877305f6 0x1f6404487990156)))) (q (q (q (w 0x1d3403487d102da 0x7e4297402f819a 0x2cc407f88d70dc6 0xbc06680690e9a) (w 0x2ae24f852e8113 0x7dc57385510161 0x2241c980ab0212 0x3341a2802f0f9e)) (q (w 0x3dc3a687d100d2 0x2c0c1428108805f 0x134c02c802280d3 0x227c29d800b10ca) (w 0x16dc2068ae7038e 0xe6462085b50b7e 0x52c1bc837b1006 0x2c0c3eb80690fb2))) (q (q (w 0x1f4401787d302ca 0xa1c3a687cf059a 0x1d341c980f7068a 0x135437f863a8017) (w 0x1f642a980c311be 0xd1c59b82eb061e 0x2c3e8802f0fa6 0x2b3c28c838c8017)) (q (w 0x12d42c289b90916 0x61c18381ef0ee6 0x1b0c34580130442 0x1a7c2748165076e) (w 0x1f4c3a6878906f2 0x14ec0e384728027 0xdcc21a85110026 0x8f422882af08de))))) (q (q (q (q (w 0xde440185b70c7a 0x1f4c3a6837b0732 0xc9a009c347050e 0xaac3af806f01aa) (w 0x4c3eb82bd0576 0x5943a68789068e 0x8f441c87d68027 0x9ec00982eb173e)) (q (w 0x2c3e980f70fa2 0x4e017814b0fb2 0x2c00981ff00d9 0x2b940348b368017) (w 0x2e017800b0622 0x66432984dd048d 0x2f5413a82930516 0x193434483dd044e))) (q (q (w 0x1d7c3a980a900e6 0x1f0c3b9817902f6 0xc9c2488121023a 0x1d343c4838d00aa) (w 0x3f4330879902ca 0xdec1cc83790d3e 0x30da009c7d10fa6 0x232412d82f719fa)) (q (w 0x1e6411382c50896 0x195c39081090f9e 0x1bc0388731185e 0x1dcc3a9811710fa) (w 0x3543af885902fa 0x4c06780d901ae 0x198437b81f30cc6 0xccc07e837906ce)))) (q (q (q (w 0x1f4c0b2874d0f12 0x3dc017800b0f32 0x5f465787528047 0x4c33080d50ebe) (w 0x1e643a6878901fa 0x3dc00580230f72 0x5a445b400b805e 0xbac0ed40139332)) (q (w 0x30ec08d4023817e 0x346428382eb13ba 0xbe2b2858d03b6 0x334a02cc08706d1) (w 0x1fd443a406985e2 0xf1c2de406d8026 0x57a039c21f075a 0x306a044c0770246))) (q (q (w 0xd8406940a98626 0x2ae165845d08da 0x2b02058c41f149d 0x30e17587d90806) (w 0x2be444f80a9031d 0xdbc15440cd85ce 0x80207bc50d09d6 0x3ac26840ff8616)) (q (w 0x1bd41ed40eb8c72 0x7fc07d411d961a 0x48606f8bbe81f7 0x6a098c4dd0fc9) (w 0x89410741698596 0x5e626a84e682db 0x70a0bdc1170885 0x2141d38acd010a)))))))) (q (q (q (q (q (q (q (w 0x135c54a8008810b 0x62c252417d810a 0x190c1cb84ee82ff 0x14dc0f681ce8307) (w 0x29820c2c3911722 0x9ac1c6418d872a 0xe434641998856 0x5560aa817c8343)) (q (w 0x5f607282b10219 0x112c3eb878908fe 0xeaa0d3c1650de6 0x215c05f41b983c2) (w 0x64413741c182b6 0x71c1a38207050e 0x1abc0ad82db05d6 0x12120adc2270d46))) (q (q (w 0x3f4330815f184e 0xbbc0d9821a8387 0x2fc389884505da 0x70e09281c2838b) (w 0x194c23b82170fa5 0x1f4432482871462 0x8742cb822b0502 0x1f640d48389065e)) (q (w 0xbb4179820d038e 0x1e459f80cf05de 0x1b9c483806f00ee 0xe04267805501d6) (w 0x1ea4092863901fa 0x1f0c0e187890e9a 0x135426c8019049e 0x74c5dd40eb8f32)))) (q (q (q (w 0x33ac3e741c3831e 0x9ec3e881c71916 0x66c6688771163a 0x33c51181c30312) (w 0x23341c08327120e 0x93c00c8037022a 0xde07584d50f86 0x6a41c888c9091d)) (q (w 0x71c0ef820d0fa2 0x6401b806f167e 0x3ac26a87c3049e 0x224c10480c8806f) (w 0x165c256826f121a 0x1f44249855109be 0x3263c487c3038e 0x32408a80a91199))) (q (q (w 0x17040cf8009031e 0x1f441c8848f1192 0x74c0ee81910016 0x8344088753038e) (w 0x1f0c0378075167e 0xd9c35280fd0dce 0x33203ac381120e 0x67c0d583751456)) (q (w 0x14141c888708153 0x2a4450827b0fa2 0x23240c240a98c72 0x2a4197811d0fa2) (w 0x36406b8773022a 0x1d4193848902be 0xe0448386d1059a 0x1e2407e86610112))))) (q (q (q (q (w 0x136400c80370f86 0xde075824f09aa 0x1e6414381251149 0xd2c2be834d05d6) (w 0x1d7c3a6878901aa 0x3260b28d1114be 0x4fc031887711bd 0x63c45f8125044e)) (q (w 0x24643cc82eb0fae 0x6ec392834b12f6 0x1212031c7c302ca 0x112c19b83671872) (w 0x32403187a9024a 0x135400c80370f86 0x232449880a8819b 0x3f403a848f0da2))) (q (q (w 0x2e540e387d10722 0x643e187b915ce 0x4e2075cadf0d6e 0x37c67080a9093e) (w 0x21b436889070722 0xe0403a87d10012 0x120c0188b1901fa 0x233c07583750636)) (q (w 0x1adc56f80cd0f32 0x3243dc826700c6 0x135400c80370f86 0x211c3eb406389b2) (w 0x88c25784b10d3a 0x69c54d84bb043a 0xcbc3e781910856 0x7d43ec887b040e)))) (q (q (q (w 0x3040c781e70652 0x1e64004802d024a 0x3841ba808100fa 0x39c072816f05d6) (w 0x135400c87c30192 0x1e243a68adf09b2 0x36a03ac03700c6 0x2cfc0b183df002a)) (q (w 0x2324675818d038e 0x561c881250f9e 0x2a643d81671115 0x1f4432f84170029) (w 0xb40eb818e802b 0xcbc00a8c1f1536 0x1b9c33189070152 0xd9c1c086610da2))) (q (q (w 0x32407687b901fa 0x1e243a68adf0032 0x3c200ac7c3024a 0x1d400a8799147e) (w 0x18c3c480e501ce 0x6401b87c30192 0x32a00ac4d909aa 0x142a00cc0e30056)) (q (w 0x2f43cc810912de 0x59452f800b01aa 0xb63af874d0f12 0x2c6a01bc0150c75) (w 0x2741de86c1003a 0x11f440580610126 0xb200ec031002a 0xb2031c1650e4a)))))) (q (q (q (q (q (w 0xc740b640759956 0x132203ac02d00ea 0x18c0c740a9844e 0x1e24124877280c7) (w 0x1d418682eb0e9a 0x8c40848b4d00c6 0x2d6c15c820e80c7 0x18c11887e3005a)) (q (w 0x26c1e48092805b 0x184040809480c7 0x63c1b2874080eb 0x206030805f06b2) (w 0xb456f81650a39 0x344204dc02d1a22 0x31c04040bd805a 0xac00c81110216))) (q (q (w 0x26c05e80e315be 0xb435b802d02ca 0x2b7c01580748103 0xb40b2880b0d6e) (w 0x1d60168d110102 0x3442040c02d15bd 0xae01680810056 0x17bc2f08b190585)) (q (w 0x59407181110032 0xb456f8d110056 0xd2403183588033 0x42c06380191a0e) (w 0x1adc688802b01c6 0x5940168adf002a 0x59401080628033 0x344400c880b0056)))) (q (q (q (w 0x1ac2010c02d15be 0x18a43e787d90dfe 0x11bc071846d0bd6 0xf1c23f87d70fea) (w 0x11e450987d31016 0x1d456f8d110032 0x1ea2015c015005a 0x190c08c80638676)) (q (w 0x11bc1fa809b8a12 0x284c3e9847f0fae 0x2b7c688801908f2 0x422064c02d00ea) (w 0xac00284790546 0xb468880190042 0x16dc11d84008197 0x3243e780cb02e2))) (q (q (w 0x104c22786290fb2 0x1f5c3fa80210056 0x202c1e3882708fe 0x344400c84791426) (w 0x86016807515be 0x141c1aa872b0551 0x1f5c23781a50a02 0xb4688801908fe)) (q (w 0x1f3c1b5846d0532 0xca422e818f0d62 0x16d4132891b0472 0x11bc07186b70042) (w 0x284c3e9847f0fae 0x2b7c688801908f2 0x8600a802d00ea 0xe4407e86e70705))))) (q (q (q (q (w 0x104c15180730fa2 0x1f3c2f5836b08da 0x18bc5db87c30136 0x11bc07183f5000a) (w 0xf1c413847f0fae 0x1ee400a8a130fa6 0x8456f84791056 0x202c1e481650fea)) (q (w 0x344400c86b700ea 0x2a413c4073805a 0xac0d684130f12 0x141c2f5836b0a06) (w 0x16dc04d82a90f9e 0xd543ec872b08a2 0x4f40b883310c66 0x840ab80c500e6))) (q (q (w 0x209c1e483c70fa6 0x11e440587d71426 0x6423787f508fe 0xfd468886b715be) (w 0xb40b2800300ea 0x54c175823c8007 0x15c593812d0fa2 0x6656f86b702ca)) (q (w 0x5421281290945 0x8459280088043 0xb435b8003002a 0x59402181748043) (w 0xcc35b80030012 0xae0168adf1a22 0x282a021c07d0129 0x2409680210056)))) (q (q (q (w 0xae01686b70006 0x304505880b14f1 0x8425e802b01be 0xb456f86b71a22) (w 0x4a449c87d88043 0xb435b8015084a 0xd6401980928057 0x12c1d080c700e7)) (q (w 0x2425f805702ee 0xc0b2802b0fb2 0xb456f86b71a22 0x320c039402b8042) (w 0x59402b804b0742 0xb456f86b71a22 0x12f40358a0a80e7 0x54412b8a7480d7))) (q (q (w 0x304212801b00d6 0xc0b280730012 0xb456f86b71a22 0x84015886b0c2a) (w 0x6e001802d0d6e 0x142a010c82b07dd 0xa8a015c44b066e 0xd5c1e283c913da)) (q (w 0x344c05b8c7480d7 0x1d61948ce280e7 0xa8a054c25f0211 0x21a2035c06b016e) (w 0xc1b680c9802a 0xa4422940cb86ee 0x17ac22e87890686 0x33600a846d1306))))))) (q (q (q (q (q (q (w 0x344423f80a90fad 0x22054c2f3005a 0x1e2400182cb1792 0x1f4c04d87cf0152) (w 0x1f5c23787c30fb2 0x26e0168d1108fe 0x36e148872f06bd 0x1e24070c01510c1)) (q (w 0x1ac04d80db01c7 0x1adc1fa8165019a 0x11fc3eb847d08de 0x11e456f8a130fea) (w 0xb4688880b078e 0x53c0238ad08137 0x26c07c80df01ea 0x1e6435b801b02ca))) (q (q (w 0x202c1e487f50196 0x118a04dc02d1a22 0x33600a845d0582 0x36e00a85ef13d5) (w 0x33c21d83e70055 0x59400a846b08c6 0x644024402b819a 0xac2f087d7108a)) (q (w 0x33411383670d4a 0x36c3c48a13018e 0x2b7c35b80571a22 0x33c2854049805a) (w 0x1f5c151829105ea 0x6c22e85e110e6 0x12468880db0f12 0x32c04d80030012)))) (q (q (q (w 0x1f42066c02d0f32 0x8141c881af0302 0xf1c08a804d087e 0xcc079840b029e) (w 0x59403e80930062 0x1adc02b87b91a22 0x1f0c07e86e715be 0x240248d1101b6)) (q (w 0x104c23587990006 0x3342318147069e 0x32c00a802d0136 0x31c01540498036) (w 0x2402b80cd0092 0x1e6456f86b70006 0x32c04d80db0f12 0xd62015c02d1a22))) (q (q (w 0xcc22e841f00d6 0x37c689846b08ca 0x54065809b0056 0x1adc688801b02ca) (w 0xb43d4802d15be 0x12601687a88057 0x1362f082c101fd 0x134225817d0f11)) (q (w 0x1f641798141043a 0x31c0b285e10d26 0x29c435481250d6e 0x1360168d110026) (w 0x64423a836f09dd 0x71c52982050dbe 0x10ac2218459049a 0x96404183390676))))) (q (q (q (q (w 0x1343eb87fb0642 0xde4388872b0dee 0x1243e9812506aa 0x202c21680130f9e) (w 0x3b41ff84051056 0x344456f87990f86 0xac1fa801b005a 0xa1c44088928057)) (q (w 0x163c5bd820a8093 0x2a8c040404d8106 0x1343e984ef0322 0x20c1f783f106b6) (w 0xac04083790dee 0x1363e787d7002a 0x1ea2035c2cb08cd 0x2b2a040c5b7092e))) (q (q (w 0x25ac1d180091802 0xa1c04085510a8a 0xc0b285091882 0x1cac35b832f017a) (w 0x1343e7801b06aa 0x20601687d70b6e 0x24e2db8d1d05ad 0x1544015808111e5)) (q (w 0xd5439b87d90126 0x20601687990fae 0x88c4238049055d 0x28c2cd8415043a) (w 0x1f4426e85590ab6 0x1f5c2db8a710e32 0x164c3e94049805a 0x11bc15486b10a0e)))) (q (q (q (w 0x15442db802b0102 0x1f5c39b80930092 0x1f3c1aa872b0fb2 0x6c3e1804d0f72) (w 0x12605e802d0f32 0x166c2dd85b91029 0x36c3c482270a1e 0x155c378835b06ba)) (q (w 0xde437b84dd0aaa 0xdb403984648103 0xe8c1a980091802 0x59400a854512d6) (w 0xb456f86b70006 0xe44040853680e7 0xd4436e408189ba 0x190c157843708ea))) (q (q (w 0x1ea419d83f707f2 0x1cc2a8858305a6 0x3b428480810fa2 0x1c443eb87c3065e) (w 0x1c641cc83550e56 0x1243dc87cf14e2 0x13405e802d0f32 0x14da039c7d30036)) (q (w 0x1f4426e839111fa 0xcbc01483cd1392 0x1f3c53883990f86 0x16c04c40298f72) (w 0xe4429b855107a2 0x1f0c0b287d109ba 0x1adc56f80610f72 0x16c2b5834280b7)))))) (q (q (q (q (q (w 0x11e423e880b13ba 0xe64024802900e6 0xb435b87cf14e2 0x2f4026802b0036) (w 0x12606f80d28053 0x1f4c32180630b05 0xe8c1e885510ace 0x16e3eb83550e22)) (q (w 0xe4421f81150f61 0x11bc405805b0fa2 0x15c3e780fd0dce 0x27202dc02d15be) (w 0x18e235836d06fa 0x5438d841300b6 0xec22e802b02ca 0x15c3dc801b0f86))) (q (q (w 0x13405e80490012 0x2b7c01486b70006 0x3cc04e405b805a 0xb4a040c05700e7) (w 0x159c3e987fb07ae 0xd641e884990aa2 0xb0421f83910fa2 0x3f437387c30826)) (q (w 0x92049c3550e22 0x254019809301f2 0x53c0278115008e 0x15c02d80cf0102) (w 0x5456f87b90012 0x1174015800302ca 0x6c01d802d0d6e 0x13405e80290092)))) (q (q (q (w 0x1f4c2da874a804b 0x277462587d9122a 0x1f440188033031e 0x59403f83a91206) (w 0x12b456f86b71a22 0x2406f806a8053 0x5401d80670052 0x344423f85e10006)) (q (w 0x2d4c33a4049805a 0x37c06088d5021a 0x13623f85e1002a 0xff42e982b70ced) (w 0x134004802900a6 0xf3c4ee847118ca 0x1adc2f08003002a 0x594688847f15be))) (q (q (w 0x1e22014c049005a 0x33c07282870a16 0x2b467a84390c26 0x17941a98033069e) (w 0x5402480290276 0x2b7c35b85e10006 0xb40b28d1108fe 0x126c5b186c48053)) (q (w 0x3943c4850b050e 0xc00a8439019e 0x11ea024c47f0bc2 0x30446a871b14f2) (w 0xc00a804901be 0x11fc56f86b70bc2 0x31fa024c02d1a22 0x23542338359016e))))) (q (q (q (q (w 0x13600a80df0182 0x2408180570131 0x1241e7804d009f 0x2b7c35b85e10006) (w 0x1e640148d1108fe 0xac012802d02ca 0x59402740498036 0x132027cadf0d6e)) (q (w 0x13600a80df0156 0x524029c0470131 0x594040405b80ae 0x13c02b805b00c6) (w 0xa4024804d0012 0x178400d8003002a 0x11fc3cc8adf0d6e 0xb40b2802b1a22))) (q (q (w 0x13cc19e4025804a 0xb0c1c387d10a92 0x9740c781f51116 0x104c05b80b9029a) (w 0x119c235810d0062 0x17ac0b280151a26 0x1f0c06080df004a 0xa601687b90036)) (q (w 0x1f5c237828706bd 0xb405487a88093 0x1363ec8ac90f12 0x11fc3eb85b70092) (w 0xefc036803b0052 0x1f0c3ec80610796 0x6c4ee83590f32 0x942f588d501be)))) (q (q (q (w 0x1062014c4ad002a 0x84421f85370862 0x3f453886e70732 0xecc1c883d10aa2) (w 0x1c27480fb0fa2 0x1ee43e18115013e 0x13e22587888093 0xbac3cc80491116)) (q (w 0x55c08a80b514ce 0xd640148061029e 0x6c01681650166 0x17ac46a80df0056) (w 0x2b7c0608015004a 0xa601686b7005a 0x541f280bb009d 0x1f446240498bd6))) (q (q (w 0x43c11381c70f12 0x1243eb85b7027e 0x243e18adf024a 0xbcc25680030052) (w 0xec44ee87d90f32 0x5400d80130076 0x1ea401686b7004a 0x14c13b4013805a)) (q (w 0x594029814e8093 0x2402b801b0056 0x2b7c35b80030052 0x1ca027c013005a) (w 0x2402b802b02ca 0x13c56f80030052 0x272029c02d0d6e 0x37404c405b8062))))))))) (q (q (q (q (q (q (q (q (w 0xd6402d818f03fa 0x594029846b06c6 0x942f580150056 0xc014800900ae) (w 0x31c062801315be 0x12401686b7009e 0x2b7c00480570026 0xc01681650d6e)) (q (w 0x4e014802b0036 0x9dc0ab80470201 0x11e56f86b702ca 0x277407c81070099) (w 0x10c01686b708fa 0x940158165008e 0x15c00d87c30f32 0x1adc00180290012))) (q (q (w 0x10e016801315be 0x2b7c00180291635 0x1d40264047805a 0x25401880f9020e) (w 0x2402b8043008e 0x1adc56f87990f86 0xb40b280290026 0x94015801b0006)) (q (w 0x3222009c02d1a22 0x24019837f0096 0xcb449581211416 0x54097818b02fe) (w 0x1adc688800302ca 0x4c22e802d15be 0x49c06081688037 0x4c001800904a2)))) (q (q (q (w 0x9601686b71a22 0x2b7c012812b02e9 0xa601686b70026 0xae06283130299) (w 0xce00981dd0049 0x31c022836106b1 0x54c0a6805d0076 0x12c63c818f062e)) (q (w 0x15c01580330052 0x59400d80250256 0x2b7c35b8d110026 0x4ac639401b805a) (w 0x17c18b80af0012 0x3444009800302ca 0x960168adf0d6e 0x72014c2e70025))) (q (q (w 0x1adc56f81650bde 0x7600d802d1a22 0x11bc2288aaf0f51 0x6c23f87d7003a) (w 0x940c7812b000e 0x4c18d87d91a22 0xb5a00ec02d0d6e 0x1f44553855109ca)) (q (w 0x1f5a019c5b7047a 0x1f4c00d80331692 0x63c6888031080e 0x59435b8adf004a) (w 0x3941564033805a 0xd5c12180328077 0x2ad2019c01b0fb2 0x34441f58243018e))))) (q (q (q (q (w 0x44a021c6b70636 0x34440188165131a 0xddc02d404595be 0xcc02280c706b2) (w 0xa4175831b003a 0xac56f8025031e 0x4c68886b70256 0x23a023c02d02ca)) (q (w 0x17c42db80190762 0xb43e9801b002a 0xafc29386108033 0x1cac00c87d70bc2) (w 0xd64023803506aa 0x10c02280c71182 0x1f6400e803b0066 0x2b7c01482eb0636))) (q (q (w 0xac0c780070036 0xb468886b70256 0x77401281650026 0xc446d40078026) (w 0x304015814f031e 0x1c004812701be 0x3444009800302ca 0x940168adf0d6e)) (q (w 0x63c11b80b0800f 0x30453c803106b2 0x202c056812701be 0x1c02b80610012) (w 0x344435b8adf004a 0x4c001802d02ca 0x11ac226846c8007 0x544e14007802a)))) (q (q (q (w 0x6632b81d08027 0x1a9403788e704e9 0xfea00dc367064e 0x123a007c00f0022) (w 0x760af803d007e 0x512012c8070f85 0x8642704029866a 0x1b5a015c341062a)) (q (w 0x7340ac40018002 0x2b4c06c82ef0366 0x133c0e08713090a 0x1eec3c2898500aa) (w 0x1e943ca85130f7e 0x1332016c3670d4a 0x34641ac81d9087a 0xce00a845b03b6))) (q (q (w 0xc9c10982170ac1 0x89c034403591ee 0xee3d0878f0efa 0x45c178819902d5) (w 0x58201ec3550d6a 0x137c3e1403f81b2 0x116178817a8087 0x127409a82630655)) (q (w 0xcc0ed865d1426 0xce082856513b6 0x38c3d085170045 0x1941cf80328047) (w 0x151451881b901c6 0xce064832f0aca 0x12fc47185b5003d 0x28c40e380230066)))))) (q (q (q (q (q (w 0x38c064832f0cb6 0xb43db401f802a 0x1f5c4ce81c48047 0x1e641138023004a) (w 0x19841aa86b504ce 0x8e1bc869f01fa 0x6540c680d711dd 0x8cc17682ef0326)) (q (w 0x1da405f884509ba 0x99c01d87750eee 0xde434f83550d6a 0xf411383670cc6) (w 0x10bc26e87e0805b 0x18b417584d1017e 0x104c2cf859d0b6a 0x7cc1aa86b511da))) (q (q (w 0x1dba019c01506f2 0xf401984bf005a 0x8c22d8799044e 0x38c00f8a710732) (w 0xa2200fc57f0192 0x34416d86a70d6a 0x104c1f082f48047 0x1b9c0ae843f019e)) (q (w 0x49416d86af0cc2 0x24841c5865b038e 0xcbc431839b0aca 0xbc3e5402d844e) (w 0x38c1138023005a 0x71c1d2879901c2 0x324197865b10c6 0x6fc2b14023803e)))) (q (q (q (w 0x133c006848f0a6e 0x14dc4c083bb00aa 0x65c3408696805b 0xfec275822f0a1a) (w 0x72c1ad8753085a 0xe3c1f783f3080a 0x1bdc1cc802d0716 0x1b9c35e806f001a)) (q (w 0x133c02a837914e2 0x1f5c3e780fd06ce 0x15fc46487c30fa2 0x7c30a80c9002a) (w 0x1ea016c7990046 0x73435a8159045e 0xd5400780d70392 0x1f3c2678055090a))) (q (q (w 0x1f0c01287d10fae 0x7c1e980c9005a 0x129a007c7990046 0x5408a811719d2) (w 0x45c11a8772805b 0x192a017c015022a 0x224c0328ad303ca 0x57c03780e10f12)) (q (w 0x1a7c0f98399005e 0x3f41bc8a710cc2 0x3c04288c90fa2 0x32400f80230f32) (w 0x7e430878e801f 0x60a011c5ef01d1 0x11844ba8191050e 0x17bc011871b0872))))) (q (q (q (q (w 0xb3c3464033802a 0x121438985bb03d2 0x33c0198789011e 0x1ee43e980550112) (w 0x1f0c01287d70f9e 0xd5439586b5001e 0x1bdc34f80fd0cc2 0x13ba019c0c906f2)) (q (w 0x1c01dc35b1702 0x1bc1bc86f70bde 0x84c10b81a0800f 0x23c38984850b76) (w 0x15406780070f12 0x1f5c3e787d3099e 0x1cac01987c3004a 0x14cc00780c906aa))) (q (q (w 0x1dc0af40078f32 0xbb43298c2f184a 0x84c10b80d909a2 0x1e3c47b80350052) (w 0x1fb43d087bf01c2 0xd9c33180fd0cc2 0x71c242801e8053 0xa41d2854f005a)) (q (w 0x54299832f0f42 0x221c0118008803f 0xb4a011c32f182e 0x18c452985511486) (w 0x16d42dd85b905d6 0x23c38980bf097e 0x1ee401187890512 0x1c00f87cf0a12)))) (q (q (q (w 0x1c4435a800f0fa6 0x8e06483550e56 0xfd43b984bf02a9 0x15440e382d3008a) (w 0x8c1d285450a9e 0x1f4c1aa85090e22 0xcbc00f87990f9e 0x1e003800f0192)) (q (w 0x6fc32484150d2d 0x63432f835d07b2 0x1b9c3dc804317da 0x7e3e887c301fa) (w 0x64400f801500a1 0x13fc1ad801700de 0x1f3c3e986f1099e 0x943e887990fae))) (q (q (w 0xde437b88c90f86 0x3c0038a710732 0x2e040af40178192 0x1f3c3e9802f09fe) (w 0x23243e887990fae 0x1bdc0f98399002e 0x3f41bc8a710cc2 0x1e064800f000e)) (q (w 0xb6416b829d03e1 0xbcc32089d11186 0x1e643eb87d90b6e 0x1c1aa86b50e6e) (w 0x2202007c57f0a66 0xa7c050875f043a 0x198c10b82870536 0xd9c4e884d10f12))))))) (q (q (q (q (q (q (w 0x16dc28482f30236 0x1f5c3e787d30fb2 0x324299800f0f32 0x10c440a400f800e) (w 0x3dc17c81b507b2 0xe6426886f31186 0x1ad439587370dee 0x29c417989d10802)) (q (w 0x1f642db835506f2 0x1f443cc87d70f9e 0x324003800f1192 0x64c42240078f52) (w 0x1e0038108801f 0x5441588b106b1 0x10fc2578000802f 0x1dc1c88b51037e))) (q (q (w 0x19840af800d0dce 0x9c2000c38d01fa 0x194a00fc2950496 0x36461780a5001e) (w 0x3e091811f003e 0xa82003c003000d 0xfa00fc28d042e 0x16d433b402380f2)) (q (w 0xa600a80a6804b 0x654193801109dd 0xb61bc86f701b2 0x35c01c81eb0031) (w 0x36006844b090a 0x5420280830459 0x1984006815e8033 0x6a006c2a502b6)))) (q (q (q (w 0x1e2462b875f01aa 0x89c08b87730e9a 0x1e2200dc74d0f12 0x2c299874d001a) (w 0x1e6400181090036 0x104c255848e801b 0x541bc81f30b3e 0xbe00a887e8037)) (q (w 0x1ae2019c0150769 0x540994035802a 0xf600a8ce48073 0x6da01fc0150db5) (w 0x540104043802a 0x8609887dc802b 0xd9c41780710039 0x30bc114833e803b))) (q (q (w 0x1bf41b881950cae 0xc0c4d581870ca6 0xd5435a831505fe 0x166a022c3790dee) (w 0x961bc81f3004a 0x1e009800d000d 0x191c25b400d859a 0x189c4b64047800e)) (q (w 0x1bc00180471556 0x77c1978bab1022 0x1c1978173000e 0x3840848367105e) (w 0x82c01988fe808f 0x1c0ef88d1074a 0x1c1d28b0f065e 0x74c1428b368067))))) (q (q (q (q (w 0x2a82024c0070622 0x2954555804d8902 0x1c18880490996 0xee417e85fc8093) (w 0x2fc027c301091e 0x1f94010850f09fa 0x1e343ee87ed0ef2 0xe0437c83550d6a)) (q (w 0x1b1c24a86328043 0x258c25f803d10f2 0x146003812f0636 0x1f5c0478a03017d) (w 0x1ea439586b50f12 0xebc526405386aa 0x10c4b184bf007a 0xf6003812f0636))) (q (q (w 0x74c023804900a5 0x14401e4043800e 0x11c02480430d6e 0x1adc2658052807b) (w 0x14600380490087 0xf40038a8b0085 0x13e201ec0470092 0x1f9c3f48137085e)) (q (w 0x10e1aa872b0f16 0x10c3e7814b09f9 0x2a029c1c70016 0x2fc3c84055808e) (w 0x1f6202bc23d01de 0x4bc3b987a9060a 0x1ad402b82eb05ce 0x1c021805306aa)))) (q (q (q (w 0x1543e987d70006 0xf60098047007a 0xba41ed82450081 0x1a020c0071512) (w 0x6f40034043846e 0x14e0ef8006808f 0x1a02ac251000d 0xb840034057825e)) (q (w 0x176171800680b7 0x1a02fc2e7000d 0xc6c003406185ca 0x196174800680c7) (w 0x1a033c1d3000d 0x8fc003406983ba 0x1b616e800680d7 0x1a01ac035000d))) (q (q (w 0xf6c00340398072 0x1ce4fa800680e3 0x1a03ac00d039d 0x20c40034077961a) (w 0x1ee5eb800680f3 0xc2203ecbcf000d 0x50c003407f801a 0x21610a80068103)) (q (w 0x1a049ca8f000d 0x26ec0034095950a 0x26e51380068133 0x1a04ec811000d) (w 0xb7c003409f9746 0x28e25b80068143 0x1a052c1a3000d 0x5cc00340a791a2)))))) (q (q (q (q (q (w 0x2ae55b80068153 0x1a056ca89000d 0xe4c00340af913e 0x23604680068163) (w 0x1a059c0c3000d 0x34007400790ce 0x3e01e8108801b 0xf613f805b02f1)) (q (w 0x1ea2007c0e1001d 0x2d6005889309a2 0x14c03080b785d6 0x24ec287804e8177) (w 0x232405a877309fa 0x1f3c3e888930f52 0x1be43c4800b0fae 0x15c1aa83810d6a))) (q (q (w 0x71c007857f0176 0x14c271827f00a6 0x1f44464801a809f 0x16c10e8053038e) (w 0x24cc01e401b809e 0x1b400d8055010a 0x1a4271804f00b6 0x284032401b80a6)) (q (w 0x264055403d80ba 0x164450980910972 0x28c0ea80b9006a 0x206c01e807d013a) (w 0x3c058832f0136 0xce1ee80330036 0x82c5da881b11e1 0x28c02080650172)))) (q (q (q (w 0xcc00d800f00fa 0xd6271827e801f 0x12c01c82d1006d 0x81c105819d0012) (w 0xd4023806b031e 0x2c400d8033001e 0x3e07089510006 0xfa4122802f0505)) (q (w 0x28c03982eb00c6 0x24c04a854f015a 0xcbc02983c1013a 0x20ac1e180968037) (w 0xc45c98015002e 0xa1c38b80831802 0x840c783150056 0x184003807b05d6))) (q (q (w 0xd9c35e80710c2a 0x10a2003c067038e 0x1c03680158086 0x6c02487a900ce) (w 0xfa003c0af001e 0x5e0438c23004e 0x1c400b8003000d 0x2ba003c00f0036)) (q (w 0x14200ac067002a 0x6c003805f00c6 0x540304007801e 0x1c41978077016e) (w 0x13200ac00f000e 0x1840338015000a 0x1c41978077016e 0x16001800f000e))))) (q (q (q (q (w 0x17c03186b7016d 0x1c03b8049000a 0x16197800f00e2 0x1e19780a90015) (w 0x1cac0038c87011d 0x42400287d706aa 0x7c12988ee800b 0x2d40168089037e)) (q (w 0x1ea43e787d70f12 0xd9c41786bd0016 0x29402c80ae800f 0x1bd403b401588ba) (w 0x27401d803e8037 0x20bc37c815f00de 0x45400783670702 0x1405387cf0fae))) (q (q (w 0x1a00fc0030fa6 0x1cac150808f0426 0xd5444987a90d7a 0x1f440058bed06ce) (w 0x1e3dc87c30fa6 0x13b4037819100f1 0xe0441786f902be 0x1c00d84db06ce)) (q (w 0x1f4c3fd87cf022a 0x3c002801f0006 0xf8c2c840058026 0xcbc2a7881b013a) (w 0x3c002810900a6 0x5200dc00b000f 0x242a8809f09fa 0x20400b81f7038e)))) (q (q (q (w 0x2d41b382eb0d7a 0x1f3c3d488930fa2 0x3c01b801b0bc2 0x1400380a709c6) (w 0x94c244807e8013 0x6c4157806f0b6e 0x22c297850716d2 0x224c18180170166)) (q (w 0x29c05887d7016a 0x2c3d487d90f86 0x2a1a00ac3550e56 0xe3419386fb0022) (w 0x9a4135837109e2 0xa1c147875f004a 0xa4464801d008a 0x1be422280150be2))) (q (q (w 0xd9c1c087a90d7a 0x1f643e8800b0ea6 0x243c487cf0f86 0x1c00c857f001e) (w 0x23456f4009800a 0x1400c800902ca 0x340004009800e 0x15440fb87d905fe)) (q (w 0x7bc03a8ceb0926 0x241c38980230112 0xbac0df882f0d4a 0xd9c1c087a91126) (w 0x2c3eb80b517da 0x1f3c3e187b90fa2 0x24002800f0f12 0x3840018013000e)))))))) (w 0x192 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h48 h55 h59 h61 h79 h88 h95 h97 h107 h112 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2442898 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1126 u88 88),Z2043,Z3106⟩,⟨(R u87 Z332 87),(R Z1390 u95 95),Z2265,Z3493⟩,⟨Z606,Z1514,Z2644,Z3803⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1837 98),(R Z2880 u55 55),Z4034⟩⟩,⟨⟨(R u65 Z127 65),Z1239,Z2097,Z3220⟩,⟨(R u1 Z420 1),Z1421,(R Z2323 u125 125),Z3577⟩,⟨(R u15 Z632 15),Z1540,Z2690,Z3842⟩,⟨Z951,Z1887,Z2946,Z4063⟩⟩,⟨⟨(R u65 Z225 65),(R Z1282 u81 81),(R u98 Z2157 98),(R u63 Z3268 63)⟩,⟨Z486,Z1441,Z2374,Z3632⟩,⟨Z701,(R Z1630 u31 31),Z2736,Z3881⟩,⟨(R u82 Z1011 82),(R u98 Z1937 98),(R Z2990 u50 50),Z4113⟩⟩,⟨⟨Z288,(R u82 Z1329 82),(R u107 Z2214 107),Z3337⟩,⟨Z546,Z1490,Z2525,Z3733⟩,⟨(R (R u15 Z749 15) u31 31),(R u107 Z1777 107),(R Z2776 u50 50),Z3935⟩,⟨(R u87 Z1065 87),Z1985,(R u127 (R u107 Z3050 107) 127),Z4156⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R u87 Z1178 87) u88 88) u119 119),Z2056,Z3117⟩,⟨(R Z348 u79 79),Z1395,Z2283,Z3500⟩,⟨Z612,Z1525,Z2652,Z3810⟩,⟨(R u82 Z906 82),Z1850,Z2897,(R (R Z4041 u48 48) u112 112)⟩⟩,⟨⟨Z139,Z1251,Z2109,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z434 65),Z1426,(R Z2327 u125 125),Z3591⟩,⟨Z651,Z1546,(R Z2694 u114 114),Z3854⟩,⟨(R u87 Z961 87),Z1894,Z2958,(R (R Z4070 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z232 65),Z1288,Z2166,Z3317⟩,⟨(R Z509 u66 66),Z1445,(R Z2378 u112 112),Z3641⟩,⟨Z715,(R (R Z1655 u95 95) u128 128),(R Z2749 u119 119),Z3885⟩,⟨Z1032,(R u98 Z1944 98),Z2995,Z4129⟩⟩,⟨⟨(R Z295 u66 66),Z1343,(R u107 Z2220 107),Z3424⟩,⟨(R u107 Z558 107),(R (R Z1499 u95 95) u125 125),Z2594,Z3741⟩,⟨(R u15 Z779 15),(R u107 Z1790 107),Z2783,Z3944⟩,⟨(R u18 Z1077 18),Z1997,(R u127 Z3057 127),Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1196,(R Z2062 u112 112),Z3121⟩,⟨Z388,Z1401,(R Z2297 u61 61),Z3528⟩,⟨Z616,Z1530,Z2665,Z3826⟩,⟨Z917,Z1866,(R (R (R Z2910 u88 88) u119 119) u128 128),Z4049⟩⟩,⟨⟨Z184,Z1262,(R u34 Z2122 34),(R Z3228 u125 125)⟩,⟨(R u65 Z446 65),Z1430,Z2337,Z3596⟩,⟨Z663,Z1552,(R Z2699 u114 114),Z3861⟩,⟨Z970,(R Z1903 u97 97),(R Z2963 u125 125),Z4076⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1303 18),(R u107 Z2200 107),Z3321⟩,⟨(R u15 Z513 15),Z1453,(R u63 (R u15 Z2398 15) 63),Z3686⟩,⟨Z720,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2753,Z3903⟩,⟨(R (R Z1046 u17 17) u23 23),Z1955,Z3004,(R (R Z4136 u48 48) u112 112)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1364 u31 31) u59 59),Z2239,Z3462⟩,⟨Z592,Z1503,(R (R Z2620 u55 55) u59 59),Z3765⟩,⟨(R u15 Z785 15),(R u34 Z1802 34),Z2794,Z3951⟩,⟨(R u18 Z1089 18),(R Z2009 u119 119),Z3071,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1202,(R (R Z2088 u33 33) u43 43),(R Z3198 u61 61)⟩,⟨(R Z403 u88 88),Z1406,Z2307,Z3560⟩,⟨(R u15 Z622 15),Z1535,Z2680,Z3835⟩,⟨(R (R Z940 u17 17) u23 23),Z1880,(R (R Z2933 u59 59) u61 61),(R (R Z4056 u48 48) u112 112)⟩⟩,⟨⟨(R u1 Z206 1),Z1268,(R u98 Z2145 98),(R u127 Z3258 127)⟩,⟨(R u65 Z452 65),Z1437,Z2362,Z3616⟩,⟨(R Z667 u79 79),Z1620,(R (R Z2722 u55 55) u61 61),Z3874⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),Z2968,(R (R Z4105 u48 48) u112 112)⟩⟩,⟨⟨Z277,(R u82 Z1322 82),(R u107 Z2207 107),Z3328⟩,⟨(R u15 Z529 15),(R (R Z1471 u31 31) u61 61),(R u127 (R u107 Z2425 107) 127),Z3704⟩,⟨(R u15 Z735 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2761,Z3923⟩,⟨Z1057,(R Z1979 u55 55),(R Z3016 u114 114),(R (R Z4140 u48 48) u112 112)⟩⟩,⟨⟨(R u15 Z318 15),Z1370,(R u107 Z2253 107),Z3467⟩,⟨Z600,Z1509,Z2630,Z3789⟩,⟨Z815,(R u98 Z1827 98),(R Z2802 u114 114),Z3957⟩,⟨(R u82 Z1109 82),Z2017,(R Z3093 u59 59),(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u87 Z1167 87),Z2044,Z3111⟩,⟨(R u87 Z336 87),(R Z1392 u95 95),Z2269,Z3495⟩,⟨Z607,Z1515,(R Z2645 u119 119),Z3805⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1839 98),(R Z2881 u55 55),Z4035⟩⟩,⟨⟨(R u65 Z128 65),Z1242,(R u107 Z2102 107),Z3221⟩,⟨(R u1 Z421 1),Z1423,Z2324,Z3578⟩,⟨(R u15 Z633 15),Z1541,Z2691,Z3847⟩,⟨Z952,Z1888,Z2947,Z4064⟩⟩,⟨⟨(R u65 Z226 65),(R Z1283 u81 81),(R u98 Z2160 98),(R u63 Z3269 63)⟩,⟨Z489,Z1442,Z2375,Z3633⟩,⟨Z707,(R Z1631 u31 31),Z2745,Z3882⟩,⟨(R u82 Z1012 82),(R u98 Z1938 98),(R Z2991 u50 50),(R (R Z4124 u48 48) u112 112)⟩⟩,⟨⟨Z289,(R u82 Z1331 82),(R u107 Z2217 107),Z3339⟩,⟨(R u107 Z547 107),(R (R Z1495 u95 95) u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3735⟩,⟨(R (R u15 Z750 15) u31 31),(R u107 Z1780 107),(R Z2779 u50 50),Z3936⟩,⟨Z1069,Z1988,(R u127 Z3051 127),Z4157⟩⟩⟩,⟨⟨⟨Z88,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R Z2058 u112 112),(R Z3118 u128 128)⟩,⟨Z353,Z1397,Z2285,Z3505⟩,⟨Z613,Z1527,Z2653,Z3813⟩,⟨(R u82 Z907 82),Z1852,(R (R Z2906 u119 119) u128 128),Z4045⟩⟩,⟨⟨Z172,Z1254,(R Z2115 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z437 65),Z1427,(R Z2328 u125 125),Z3593⟩,⟨Z652,Z1547,(R Z2695 u114 114),Z3858⟩,⟨(R u87 Z962 87),Z1898,(R Z2959 u125 125),Z4073⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1293 18),(R u107 Z2197 107),Z3318⟩,⟨(R Z510 u66 66),Z1446,(R Z2379 u112 112),Z3652⟩,⟨Z716,(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R Z2750 u119 119) u125 125),Z3886⟩,⟨Z1033,(R u98 Z1948 98),Z2997,Z4131⟩⟩,⟨⟨(R Z296 u66 66),Z1344,(R u107 Z2221 107),Z3451⟩,⟨(R Z559 u79 79),Z1500,(R (R Z2615 u55 55) u59 59),Z3745⟩,⟨(R u15 Z780 15),(R u107 Z1792 107),Z2787,Z3945⟩,⟨(R u18 Z1081 18),(R Z2005 u119 119),(R u127 (R u107 Z3061 107) 127),Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1197,Z2064,(R Z3122 u128 128)⟩,⟨(R Z400 u88 88),Z1402,(R Z2299 u61 61),Z3546⟩,⟨Z617,Z1532,(R Z2673 u50 50),Z3829⟩,⟨Z926,Z1867,(R (R Z2911 u88 88) u128 128),Z4050⟩⟩,⟨⟨Z185,Z1264,(R u34 Z2125 34),(R Z3229 u128 128)⟩,⟨(R u65 Z447 65),Z1432,Z2339,Z3602⟩,⟨Z664,Z1606,Z2700,Z3866⟩,⟨(R u18 Z971 18),(R Z1904 u97 97),(R Z2964 u125 125),Z4077⟩⟩,⟨⟨Z244,(R u18 Z1306 18),(R u107 Z2201 107),Z3323⟩,⟨(R u15 Z517 15),Z1464,(R u63 (R u15 Z2402 15) 63),Z3688⟩,⟨Z721,(R u98 Z1735 98),Z2755,(R (R Z3909 u48 48) u112 112)⟩,⟨(R u87 Z1051 87),Z1958,Z3007,(R (R Z4137 u48 48) u112 112)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1366 u31 31) u59 59),Z2243,Z3463⟩,⟨Z593,Z1504,Z2623,Z3773⟩,⟨Z789,(R u34 Z1813 34),Z2795,(R (R Z3952 u48 48) u112 112)⟩,⟨Z1100,(R Z2010 u119 119),Z3084,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1205 u23 23),(R u107 Z2091 107),(R Z3199 u61 61)⟩,⟨(R Z404 u88 88),Z1407,Z2309,Z3572⟩,⟨Z628,Z1536,Z2681,Z3837⟩,⟨(R u87 Z948 87),Z1881,(R (R Z2934 u59 59) u61 61),Z4059⟩⟩,⟨⟨(R u1 Z207 1),Z1274,(R u98 Z2148 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z455,Z1438,Z2363,Z3618⟩,⟨(R Z668 u79 79),Z1623,(R (R Z2724 u55 55) u61 61),Z3875⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),Z2969,Z4109⟩⟩,⟨⟨Z281,(R u82 Z1323 82),(R u107 Z2209 107),Z3331⟩,⟨(R Z536 u43 43),(R (R Z1473 u31 31) u61 61),Z2488,Z3725⟩,⟨(R (R u15 Z745 15) u31 31),Z1746,Z2762,Z3925⟩,⟨Z1058,(R Z1982 u55 55),(R Z3017 u114 114),Z4153⟩⟩,⟨⟨(R Z323 u23 23),Z1381,(R u107 Z2257 107),Z3488⟩,⟨Z603,Z1510,Z2636,Z3799⟩,⟨Z817,(R u98 Z1828 98),(R Z2804 u114 114),Z3958⟩,⟨(R u82 Z1119 82),Z2021,(R Z3094 u59 59),(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u87 Z1176 87) u88 88) u95 95),Z2047,Z3112⟩,⟨(R u87 Z342 87),(R Z1393 u95 95),(R Z2275 u112 112),Z3496⟩,⟨Z610,Z1516,(R Z2646 u119 119),Z3806⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1840 98),(R Z2883 u55 55),Z4038⟩⟩,⟨⟨(R u65 Z129 65),Z1247,(R u107 Z2103 107),Z3222⟩,⟨(R u1 Z423 1),Z1424,(R Z2325 u125 125),Z3579⟩,⟨(R u15 Z634 15),Z1542,Z2692,Z3848⟩,⟨Z953,Z1892,Z2948,Z4067⟩⟩,⟨⟨(R u65 Z227 65),(R Z1285 u81 81),(R u98 Z2161 98),(R u63 Z3271 63)⟩,⟨Z497,Z1443,(R Z2376 u112 112),Z3635⟩,⟨Z712,Z1644,(R (R Z2747 u119 119) u125 125),Z3883⟩,⟨(R Z1021 u88 88),(R u98 Z1942 98),Z2992,Z4127⟩⟩,⟨⟨Z293,(R u82 Z1332 82),(R u107 Z2218 107),Z3341⟩,⟨(R u107 Z548 107),(R (R Z1496 u95 95) u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3738⟩,⟨Z777,(R u107 Z1781 107),Z2781,Z3938⟩,⟨(R Z1074 u81 81),Z1991,(R u127 Z3055 127),Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R Z2059 u112 112),(R Z3119 u128 128)⟩,⟨Z381,Z1399,Z2287,Z3521⟩,⟨Z614,Z1528,Z2655,Z3817⟩,⟨(R u82 Z910 82),Z1854,(R (R (R Z2907 u88 88) u119 119) u128 128),Z4046⟩⟩,⟨⟨Z175,(R Z1259 u17 17),Z2117,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z440 65),Z1428,Z2329,Z3594⟩,⟨Z653,Z1548,(R Z2696 u114 114),Z3859⟩,⟨Z963,(R Z1900 u97 97),(R Z2960 u125 125),Z4074⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1297 18),(R u107 Z2198 107),Z3319⟩,⟨(R Z511 u66 66),Z1447,Z2382,Z3668⟩,⟨Z718,(R (R (R Z1657 u88 88) u95 95) u128 128),(R Z2751 u125 125),Z3896⟩,⟨Z1043,(R u98 Z1949 98),Z2998,Z4132⟩⟩,⟨⟨(R Z298 u66 66),Z1349,(R u107 Z2222 107),Z3452⟩,⟨Z565,Z1501,(R (R Z2616 u55 55) u59 59),Z3756⟩,⟨(R u15 Z782 15),(R Z1795 u97 97),Z2788,Z3946⟩,⟨(R u18 Z1083 18),(R Z2007 u119 119),(R u127 Z3062 127),Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1199,Z2070,Z3177⟩,⟨Z401,Z1403,(R Z2300 u61 61),Z3553⟩,⟨Z618,Z1533,Z2678,Z3830⟩,⟨Z937,Z1868,Z2912,Z4053⟩⟩,⟨⟨Z186,Z1265,(R u34 Z2128 34),(R u63 Z3235 63)⟩,⟨(R u65 Z449 65),Z1433,(R Z2351 u48 48),Z3614⟩,⟨(R Z665 u79 79),Z1617,Z2710,Z3868⟩,⟨(R u18 Z981 18),Z1905,Z2965,Z4078⟩⟩,⟨⟨Z250,(R u82 Z1316 82),(R u107 Z2203 107),Z3324⟩,⟨(R u15 Z518 15),(R (R Z1469 u31 31) u61 61),(R u127 (R u107 Z2420 107) 127),Z3697⟩,⟨Z722,(R u98 Z1736 98),Z2756,Z3916⟩,⟨(R u87 Z1052 87),Z1959,(R Z3013 u114 114),(R (R Z4138 u48 48) u112 112)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1367 u31 31) u59 59),(R (R Z2245 u43 43) u48 48),Z3464⟩,⟨Z595,Z1506,Z2624,Z3784⟩,⟨Z794,Z1824,Z2799,Z3955⟩,⟨(R u82 Z1107 82),Z2011,Z3089,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1235,(R u107 Z2093 107),(R Z3200 u61 61)⟩,⟨(R Z405 u88 88),Z1412,Z2311,Z3574⟩,⟨(R u15 Z630 15),Z1538,Z2682,Z3839⟩,⟨(R u87 Z949 87),Z1882,(R (R Z2935 u59 59) u61 61),Z4060⟩⟩,⟨⟨(R u1 Z211 1),Z1277,(R u98 Z2151 98),(R u63 Z3265 63)⟩,⟨Z471,Z1439,Z2364,Z3619⟩,⟨(R Z670 u79 79),(R Z1628 u31 31),(R (R Z2726 u55 55) u61 61),Z3879⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),Z2977,Z4110⟩⟩,⟨⟨Z282,(R u82 Z1325 82),(R u107 Z2210 107),Z3333⟩,⟨Z541,Z1478,Z2499,Z3726⟩,⟨(R (R u15 Z747 15) u31 31),Z1752,Z2767,Z3930⟩,⟨(R u87 Z1063 87),(R Z1983 u55 55),(R u127 Z3045 127),Z4154⟩⟩,⟨⟨(R u87 Z329 87),Z1382,(R u107 Z2258 107),Z3489⟩,⟨Z604,Z1512,(R Z2641 u119 119),Z3800⟩,⟨Z820,(R u98 Z1829 98),(R Z2805 u114 114),Z3959⟩,⟨(R u82 Z1120 82),Z2040,(R Z3096 u59 59),(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z2053,Z3113⟩,⟨(R u87 Z345 87),Z1394,Z2276,Z3498⟩,⟨Z611,Z1520,Z2647,Z3809⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1841 98),(R Z2884 u55 55),Z4040⟩⟩,⟨⟨(R u65 Z130 65),Z1248,(R u107 Z2106 107),Z3223⟩,⟨(R u1 Z426 1),Z1425,(R Z2326 u125 125),Z3589⟩,⟨Z650,Z1545,Z2693,Z3849⟩,⟨(R u87 Z960 87),Z1893,Z2954,Z4069⟩⟩,⟨⟨(R u65 Z231 65),(R Z1286 u81 81),(R u98 Z2163 98),(R u63 Z3273 63)⟩,⟨Z498,Z1444,(R Z2377 u112 112),Z3639⟩,⟨Z713,(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R Z2748 u119 119) u125 125),Z3884⟩,⟨Z1023,(R u98 Z1943 98),Z2994,Z4128⟩⟩,⟨⟨(R Z294 u66 66),Z1341,(R u107 Z2219 107),Z3385⟩,⟨(R u107 Z554 107),(R (R Z1497 u95 95) u125 125),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3739⟩,⟨(R u15 Z778 15),(R u107 Z1789 107),Z2782,Z3939⟩,⟨Z1076,Z1993,(R u127 (R u107 Z3056 107) 127),Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R u87 Z1181 87) u95 95) u119 119),(R Z2061 u112 112),(R Z3120 u128 128)⟩,⟨Z384,Z1400,Z2294,Z3524⟩,⟨Z615,Z1529,Z2656,Z3823⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1860,(R (R (R Z2909 u88 88) u119 119) u128 128),Z4048⟩⟩,⟨⟨Z176,(R Z1260 u17 17),(R u34 Z2119 34),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z443 65),Z1429,Z2335,Z3595⟩,⟨Z654,Z1551,(R Z2697 u114 114),Z3860⟩,⟨(R Z967 u81 81),(R Z1901 u97 97),(R Z2961 u125 125),Z4075⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1302 18),(R u107 Z2199 107),Z3320⟩,⟨Z512,Z1452,(R u63 Z2396 63),Z3684⟩,⟨Z719,(R u34 Z1719 34),(R (R Z2752 u119 119) u125 125),Z3901⟩,⟨(R (R Z1044 u17 17) u23 23),(R u98 Z1950 98),Z3003,(R (R Z4135 u48 48) u112 112)⟩⟩,⟨⟨Z300,(R (R Z1363 u31 31) u59 59),Z2223,Z3460⟩,⟨Z579,Z1502,(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨(R u15 Z783 15),(R u34 Z1801 34),Z2793,Z3949⟩,⟨(R u18 Z1087 18),(R Z2008 u119 119),(R u127 (R u107 Z3063 107) 127),Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1200,Z2083,Z3194⟩,⟨(R Z402 u88 88),Z1404,(R Z2302 u61 61),Z3559⟩,⟨(R u15 Z621 15),Z1534,Z2679,Z3833⟩,⟨(R (R Z938 u17 17) u23 23),(R Z1877 u33 33),Z2932,Z4055⟩⟩,⟨⟨(R Z191 u66 66),Z1267,(R u34 Z2131 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z450 65),Z1436,Z2361,Z3615⟩,⟨(R Z666 u79 79),Z1618,(R (R Z2721 u55 55) u61 61),Z3873⟩,⟨(R u18 Z983 18),(R u34 Z1910 34),Z2966,Z4104⟩⟩,⟨⟨Z275,(R u82 Z1319 82),(R u107 Z2204 107),Z3325⟩,⟨(R u15 Z524 15),(R (R Z1470 u31 31) u61 61),(R u127 Z2422 127),Z3703⟩,⟨Z723,(R u98 Z1739 98),Z2757,Z3918⟩,⟨(R u87 Z1053 87),Z1962,(R Z3015 u114 114),(R (R Z4139 u48 48) u112 112)⟩⟩,⟨⟨(R u15 Z315 15),Z1369,(R u107 Z2252 107),Z3465⟩,⟨Z597,Z1508,Z2629,Z3787⟩,⟨Z814,(R u98 Z1826 98),(R Z2800 u114 114),Z3956⟩,⟨(R u82 Z1108 82),Z2014,(R Z3092 u59 59),(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1236,(R u107 Z2094 107),(R Z3201 u61 61)⟩,⟨Z406,Z1413,Z2320,Z3575⟩,⟨(R u15 Z631 15),Z1539,Z2683,Z3841⟩,⟨(R u87 Z950 87),Z1886,(R (R Z2938 u59 59) u61 61),Z4061⟩⟩,⟨⟨(R u1 Z212 1),Z1280,(R u98 Z2154 98),(R u63 Z3266 63)⟩,⟨Z472,Z1440,Z2365,Z3620⟩,⟨Z694,(R Z1629 u31 31),Z2733,Z3880⟩,⟨(R u82 Z1010 82),(R u98 Z1936 98),Z2978,Z4112⟩⟩,⟨⟨Z287,(R u82 Z1328 82),(R u107 Z2212 107),Z3335⟩,⟨(R u107 Z542 107),Z1481,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3732⟩,⟨(R (R u15 Z748 15) u31 31),Z1765,Z2768,(R (R Z3931 u48 48) u112 112)⟩,⟨(R u87 Z1064 87),(R Z1984 u55 55),(R u127 Z3049 127),Z4155⟩⟩,⟨⟨Z330,(R Z1389 u95 95),(R u107 Z2259 107),Z3491⟩,⟨Z605,Z1513,(R Z2642 u119 119),Z3801⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1836 98),Z2859,Z3960⟩,⟨(R u82 Z1121 82),Z2041,Z3101,(R u82 Z1121 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
