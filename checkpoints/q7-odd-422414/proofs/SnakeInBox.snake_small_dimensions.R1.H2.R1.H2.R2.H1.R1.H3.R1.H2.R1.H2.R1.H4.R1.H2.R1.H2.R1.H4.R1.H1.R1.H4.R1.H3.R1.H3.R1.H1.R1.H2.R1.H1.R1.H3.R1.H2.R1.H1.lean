import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 95667712540696) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 32438747488267) (lf 14027432139) (lf 13651140117479000129618)) (node (node (lf 87420906365067) (lf 16107044899) (lf 87420906365067) (lf 87420906365067)) (lf 132503030849705) (lf 1089988771796639890) (lf 139104597409980)) (node (node (lf 100615985504407) (lf 119860592590926) (lf 100615985504407) (lf 100615985504407)) (lf 136901614297269) (lf 139103053652125) (lf 3391803)) (node (lf 2080595991) (lf 696397) (lf 1925227) (lf 3178861))) (node (node (node (lf 10134610055) (lf 10469269532) (lf 10134610055) (lf 10134610055)) (lf 4094009387) (lf 100949364644900102929465358) (lf 66528306159701)) (node (node (lf 7600842271574581174410) (lf 131953073193006) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 133603213615283) (lf 14430036119) (lf 8658034801)) (node (node (lf 10268876937) (lf 126458467762266) (lf 10268876937) (lf 10268876937)) (lf 11585104750433446215706) (lf 1859683) (lf 3342661)) (node (lf 532497) (lf 127007083520135) (lf 68726792478765) (lf 3539315))) (node (node (node (lf 5033287691) (lf 10603487262) (lf 5033287691) (lf 5033287691)) (lf 1433647) (lf 5436465169) (lf 1135043461982863540)) (node (node (lf 936845489248239752) (lf 12482773050) (lf 936845489248239752) (lf 936845489248239752)) (lf 7852236853) (lf 67626206978123) (lf 3383707)) (node (node (lf 87421711769739) (lf 133056611369066) (lf 87421711769739) (lf 87421711769739)) (lf 68723839311931) (lf 13208364209916567371814) (lf 3293523)) (node (lf 1482925) (lf 14027399305) (lf 1080994218401956012) (lf 3441021))) (node (node (node (lf 112709673787531) (lf 138549069316126) (lf 112709673787531) (lf 112709673787531)) (lf 1450033) (lf 1728595) (lf 8255332459)) (node (node (lf 14161436819) (lf 15435874368) (lf 14161436819) (lf 14161436819)) (lf 1396146124410372118) (lf 1810525) (lf 3408175)) (node (lf 8043618171440365453450) (lf 1532079) (lf 66528037642281) (lf 3309923)) (node (lf 8486322024707362447522) (lf 120410282221707) (lf 111225898279995991999184976) (lf 102264245534736)))) (node (node (node (node (lf 1204363) (lf 10201096216) (lf 1204363) (lf 1204363)) (lf 129204361732267) (lf 14832771277) (lf 134706483716307)) (node (node (lf 96216999387271) (lf 16644333688) (lf 96216999387271) (lf 96216999387271)) (lf 797232803100295312) (lf 7852433491) (lf 1139544861982818492)) (node (node (lf 118208171532435) (lf 133054732320846) (lf 118208171532435) (lf 118208171532435)) (lf 136901614182553) (lf 1135028616763637916) (lf 3522875)) (node (lf 4362330141) (lf 1745101) (lf 109412288176132714901618730) (lf 3285391))) (node (node (node (lf 13355901063) (lf 102265050841116) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 114912858300559) (lf 112434676543674628493180980)) (node (node (lf 97316511015053) (lf 102266795671606) (lf 97316511015053) (lf 97316511015053)) (lf 133603213598867) (lf 14430150809) (lf 8657969217)) (node (node (lf 32437673631771) (lf 136354072559706) (lf 32437673631771) (lf 32437673631771)) (lf 12685107355) (lf 106994141370980030466244642) (lf 3162443)) (node (lf 417827) (lf 127008023044231) (lf 110016824868412175078228012) (lf 3252619))) (node (node (node (lf 10403029131) (lf 102265185058846) (lf 10403029131) (lf 10403029131)) (lf 25841409253391) (lf 7583965201) (lf 66528306077753)) (node (node (lf 5570224147) (lf 119859250413626) (lf 5570224147) (lf 5570224147)) (lf 16443154611) (lf 104576584825608357357961242) (lf 3162395)) (node (node (lf 102814874558603) (lf 136355548954736) (lf 102814874558603) (lf 102814874558603)) (lf 68723839311901) (lf 128108608413863) (lf 3473755)) (node (lf 56628003282983) (lf 1663051) (lf 7584211047) (lf 3383707))) (node (node (node (lf 112711552868493) (lf 12483584058) (lf 112711552868493) (lf 112711552868493)) (lf 35737416622121) (lf 12470512450370236071954) (lf 8255266875)) (node (node (lf 99516339658901) (lf 16643981376) (lf 99516339658901) (lf 99516339658901)) (lf 35737953558581) (lf 6241869853) (lf 3522863)) (node (lf 103914386186389) (lf 1433759) (lf 132506789404873) (lf 3424615)) (node (lf 7046897705) (lf 129206509461643) (lf 132507057856721) (lf 14362476560)))) (node (node (node (node (lf 1105927) (lf 10201374744) (lf 1105927) (lf 1105927)) (lf 102816082649227) (lf 14832738445) (lf 134156727894226)) (node (node (lf 113811198713999) (lf 11677466670) (lf 113811198713999) (lf 113811198713999)) (lf 32439284424723) (lf 16443416787) (lf 1007727)) (node (node (lf 118209782145159) (lf 1753189) (lf 118209782145159) (lf 118209782145159)) (lf 33539064487979) (lf 778271) (lf 3440961)) (node (lf 4362330129) (lf 56630151012359) (lf 129758144512170) (lf 3457393))) (node (node (node (lf 92918464454791) (lf 119857237147676) (lf 92918464454791) (lf 92918464454791)) (lf 15906218155) (lf 114363102478478) (lf 136905641320629)) (node (node (lf 97316510998665) (lf 14362787894) (lf 97316510998665) (lf 97316510998665)) (lf 8929061900174174208146) (lf 16711852185) (lf 3260675)) (node (node (lf 50029859659795) (lf 16107044965) (lf 50029859659795) (lf 50029859659795)) (lf 12550824091) (lf 133056612294818) (lf 3359055)) (node (lf 1466531) (lf 1646665) (lf 132507057873069) (lf 3449251))) (node (node (node (lf 11476787339) (lf 14362591262) (lf 11476787339) (lf 11476787339)) (lf 11142328842871013425166) (lf 114912858284177) (lf 1693423836756508728)) (node (node (lf 10403094675) (lf 133053390143546) (lf 10403094675) (lf 10403094675)) (lf 16443220149) (lf 121510733439131) (lf 3195173)) (node (node (lf 120407194820755) (lf 138555109113976) (lf 120407194820755) (lf 120407194820755)) (lf 103916399599773) (lf 127558852591782) (lf 3375457)) (node (lf 96218610196615) (lf 50033081278475) (lf 7449960527) (lf 3506559))) (node (node (node (lf 25840603766799) (lf 1753123) (lf 25840603766799) (lf 25840603766799)) (lf 62125695688721) (lf 133605361361107) (lf 114852675792889672658419804)) (node (node (lf 30238247673875) (lf 14630469699) (lf 30238247673875) (lf 30238247673875)) (lf 66524816023607) (lf 8389369885) (lf 3359031)) (node (lf 121508719730829) (lf 4362575921) (lf 128108608430249) (lf 3211625)) (node (lf 12416589993) (lf 1053955576194228362) (lf 132506990739664) (lf 131951059927056)))) (node (node (node (node (lf 4764917767) (lf 133051108442136) (lf 4764917767) (lf 4764917767)) (lf 8633859947400709554314) (lf 44535523139655) (lf 1099011914909499570)) (node (node (lf 113811198697607) (lf 119858445107246) (lf 113811198697607) (lf 113811198697607)) (lf 92487031301390908245950482) (lf 16443482325) (lf 8658067577)) (node (node (lf 84122774184073) (lf 16242098290) (lf 84122774184073) (lf 84122774184073)) (lf 32439015923739) (lf 778321) (lf 3195205)) (node (lf 237585) (lf 127007486189767) (lf 129207784521898) (lf 3359091))) (node (node (node (lf 900812294652502150) (lf 131951865233436) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992653) (lf 5436465229) (lf 139104933028053)) (node (node (lf 936828446616682632) (lf 131953610063926) (lf 936828446616682632) (lf 936828446616682632)) (lf 4094074931) (lf 136353670561944) (lf 3449251)) (node (node (lf 50031738707987) (lf 131956831289446) (lf 50031738707987) (lf 50031738707987)) (lf 1548349) (lf 958565) (lf 3490127)) (node (lf 1417379) (lf 15638012103) (lf 139104396091597) (lf 3219847))) (node (node (node (lf 13624500363) (lf 128653464518686) (lf 13624500363) (lf 13624500363)) (lf 11879702695) (lf 1080978823360118984) (lf 8389615731)) (node (node (lf 12013723795) (lf 13825065024) (lf 12013723795) (lf 12013723795)) (lf 31339772796951) (lf 990912328639266970) (lf 3326245)) (node (lf 120409073868947) (lf 139100905906333) (lf 62129454243913) (lf 3490145)) (node (lf 127005875364007) (lf 120410416455883) (lf 7449731119) (lf 86871082516496))) (node (node (node (lf 43433863536651) (lf 1335397) (lf 43433863536651) (lf 43433863536651)) (lf 91880723694654925561987088) (lf 120410953375891) (lf 139104664527069)) (node (node (lf 87421443301523) (lf 16241279043) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023593) (lf 139103053766861) (lf 3522871)) (node (lf 990895282651873420) (lf 614467) (lf 136904835670185) (lf 3441003)) (node (lf 15637749897) (lf 6241755211) (lf 132506722107568) (lf 85772107743256))))) (node (node (node (node (node (lf 1138823) (lf 100065759117336) (lf 1138823) (lf 1138823)) (lf 58827831894059) (lf 14832738507) (lf 13651140117479000129586)) (node (node (lf 96216999387275) (lf 16107462768) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849681) (lf 1089990970819895442) (lf 139104597278908)) (node (node (lf 118208171548823) (lf 126457662455886) (lf 118208171548823) (lf 118208171548823)) (lf 101717107875993) (lf 1135028616763703500) (lf 3440955)) (node (lf 10551960965571011592206) (lf 11953940565911115726914) (lf 109412288176133265261609034) (lf 3244397))) (node (node (node (lf 11208351879) (lf 10940022812) (lf 11208351879) (lf 11208351879)) (lf 7315234859) (lf 100949364644900102929432590) (lf 66528306159669)) (node (node (lf 7600842271574581174406) (lf 133052584837166) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 133602810945683) (lf 118211661586583) (lf 1056889)) (node (node (lf 12416393365) (lf 128657491050586) (lf 12416393365) (lf 12416393365)) (lf 11585104749883086422042) (lf 63229100089443) (lf 3162439)) (node (lf 1335331) (lf 127008023109831) (lf 68727060930637) (lf 3228021))) (node (node (node (lf 5033385995) (lf 10940039198) (lf 5033385995) (lf 5033385995)) (lf 26941189349415) (lf 62127843434513) (lf 1117027414004367540)) (node (node (lf 1204243) (lf 12482797626) (lf 1204243) (lf 1204243)) (lf 12416622771) (lf 51133398212635) (lf 3162391)) (node (node (lf 120407194837147) (lf 136355146301546) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860085) (lf 13208364209916567142438) (lf 3359067)) (node (lf 98967590600866) (lf 1908937) (lf 1135037413930401964) (lf 3473789))) (node (node (node (lf 112710479093899) (lf 11677319203) (lf 112710479093899) (lf 112710479093899)) (lf 35737416622125) (lf 63228026200147) (lf 8255332443)) (node (node (lf 7748434236364146507923) (lf 15704342592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416639155) (lf 6241869909) (lf 3440943)) (node (lf 8043618172539877081226) (lf 1532063) (lf 108807456308923179341512744) (lf 3342691)) (node (lf 8486285992611741450374) (lf 129206375243915) (lf 111225898279995991999184944) (lf 9664200720)))) (node (node (node (node (lf 1335435) (lf 113259898847256) (lf 1335435) (lf 1335435)) (lf 102815948431499) (lf 15906513101) (lf 134706483716275)) (node (node (lf 113809185431687) (lf 16912769148) (lf 113809185431687) (lf 113809185431687)) (lf 1080961229026328744) (lf 7852499029) (lf 1056891)) (node (node (lf 118209782145171) (lf 136353267253326) (lf 118209782145171) (lf 118209782145171)) (lf 833265998702641304) (lf 1135028616360984732) (lf 3244349)) (node (lf 253981) (lf 14228750536) (lf 130307900334283) (lf 3375473))) (node (node (node (lf 13356032135) (lf 10469507100) (lf 13356032135) (lf 13356032135)) (lf 11879686315) (lf 113813078204559) (lf 112434676557187076642734132)) (node (node (lf 114908697059469) (lf 12214337590) (lf 114908697059469) (lf 114908697059469)) (lf 6863008549520194945170) (lf 16711868617) (lf 1056833)) (node (node (lf 50029859676187) (lf 138553095848026) (lf 50029859676187) (lf 50029859676187)) (lf 103916399648939) (lf 133606435250403) (lf 3244363)) (node (lf 811043) (lf 963883583378350214) (lf 110016824881924623227781164) (lf 3375481))) (node (node (node (lf 11476770955) (lf 10603724830) (lf 11476770955) (lf 11476770955)) (lf 61026049810471) (lf 132505178595533) (lf 1693423836756607080)) (node (node (lf 3422773267) (lf 126456320278586) (lf 3422773267) (lf 3422773267)) (lf 12685090997) (lf 104576584825608357357895706) (lf 3490079)) (node (node (lf 120407060603019) (lf 138554572243056) (lf 120407060603019) (lf 120407060603019)) (lf 95507501207548606221221916) (lf 127558852821190) (lf 3490139)) (node (lf 30239724199943) (lf 50033081294923) (lf 7584211023) (lf 3408255))) (node (node (node (lf 112711552966797) (lf 524323) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688745) (lf 120410953392339) (lf 8255135803)) (node (node (lf 117108525703317) (lf 16912449600) (lf 117108525703317) (lf 117108525703317)) (lf 66524279136309) (lf 68725718605853) (lf 3326257)) (node (lf 103914386186381) (lf 102266796621982) (lf 132506789404841) (lf 3457383)) (node (lf 11879653543) (lf 129207314768011) (lf 132507057856689) (lf 119856431841296)))) (node (node (node (node (lf 1543626759) (lf 126454038577176) (lf 1543626759) (lf 1543626759)) (lf 129204361715851) (lf 15906480269) (lf 134156727894194)) (node (node (lf 113810124955787) (lf 11677491246) (lf 113810124955787) (lf 113810124955787)) (lf 63225878470707) (lf 1810645) (lf 1007711)) (node (node (lf 7896026202252887867526) (lf 15436791910) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 67624059232307) (lf 6376087631) (lf 3522881)) (node (lf 253969) (lf 12027628456416746422278) (lf 1062978719843958954) (lf 3482023))) (node (node (node (lf 92919001391241) (lf 10469810204) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 114363102445710) (lf 139104664576213)) (node (node (lf 114908697043081) (lf 119858981978166) (lf 114908697043081) (lf 114908697043081)) (lf 8929061901273685835922) (lf 16711753881) (lf 3293443)) (node (node (lf 32437673615371) (lf 16241279077) (lf 32437673615371) (lf 32437673615371)) (lf 12550758555) (lf 827491) (lf 3408207)) (node (lf 1859747) (lf 7047028807) (lf 139104127639757) (lf 3506553))) (node (node (node (lf 13624270987) (lf 119857371365406) (lf 13624270987) (lf 13624270987)) (lf 11142328842320922066958) (lf 132505178595473) (lf 16712114409)) (node (node (lf 12013707411) (lf 136351925076026) (lf 12013707411) (lf 12013707411)) (lf 16443154581) (lf 121510733373595) (lf 3227941)) (node (lf 102815008776331) (lf 139100906021037) (lf 127008761233574) (lf 3408225)) (node (lf 127005338443943) (lf 99739700883462732043010058) (lf 7449960495) (lf 3539327))) (node (node (node (lf 43432789811215) (lf 1753251) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446957) (lf 120410819158163) (lf 114852675792889672658419772)) (node (node (lf 30238650327059) (lf 15435874371) (lf 30238650327059) (lf 30238650327059)) (lf 66524279136297) (lf 105181121517887267174711324) (lf 3408183)) (node (lf 846763051944411276) (lf 4362543153) (lf 136905372803273) (lf 3342697)) (node (lf 11879653513) (lf 1053962173263995018) (lf 132506990739632) (lf 133050571571216)))) (node (node (node (node (lf 4765048839) (lf 136349643374616) (lf 4765048839) (lf 4765048839)) (lf 8633913991695749628042) (lf 61028331806795) (lf 133605831098546)) (node (node (lf 113811198828687) (lf 11677769774) (lf 113811198828687) (lf 113811198828687)) (lf 92487031319405306755432466) (lf 16443416725) (lf 8658067569)) (node (node (lf 10268893333) (lf 16644751480) (lf 10268893333) (lf 10268893333)) (lf 67623924949035) (lf 8657805393) (lf 3227973)) (node (lf 532509) (lf 113812943986823) (lf 1941613) (lf 3391859))) (node (node (node (lf 1138699) (lf 133051376877596) (lf 1138699) (lf 1138699)) (lf 15906349229) (lf 5436465225) (lf 139104933028021)) (node (node (lf 7674638247921714299016) (lf 133053121708086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852171315) (lf 1794139) (lf 3482023)) (node (node (lf 50031738707979) (lf 136354877866086) (lf 50031738707979) (lf 50031738707979)) (lf 35738222026805) (lf 1892455) (lf 3539279)) (node (lf 1482915) (lf 13490512009) (lf 139104396091565) (lf 3375485))) (node (node (node (lf 7453250302387237781643) (lf 131951999451166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524477583) (lf 941365585509941392) (lf 8389615723)) (node (node (lf 14161207443) (lf 1753152) (lf 14161207443) (lf 14161207443)) (lf 1396146674501828646) (lf 120960977617050) (lf 3162411)) (node (lf 120409073868939) (lf 851282596235411612) (lf 66527500755017) (lf 3514795)) (node (lf 127005338427527) (lf 129206509478091) (lf 1974385) (lf 10939924496))) (node (node (node (lf 43432789794823) (lf 15436374118) (lf 43432789794823) (lf 43432789794823)) (lf 97318524526737) (lf 133605092909203) (lf 139104664527037)) (node (node (lf 100615582834835) (lf 16643981379) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023577) (lf 121510733389981) (lf 3211577)) (node (lf 8117414155484147122316) (lf 680003) (lf 1080992019110232232) (lf 3457387)) (node (lf 1400875) (lf 7315497035) (lf 1085497268139327664) (lf 86871619387416))))) (node (node (node (node (node (lf 1204359) (lf 102264782405656) (lf 1204359) (lf 1204359)) (lf 58827831861259) (lf 15906480331) (lf 13651140117478999998514)) (node (node (lf 113809185431691) (lf 16241279011) (lf 113809185431691) (lf 113809185431691)) (lf 132503030833297) (lf 1744981) (lf 139104060407996)) (node (node (lf 118207768879239) (lf 128656685744206) (lf 118207768879239) (lf 118207768879239)) (lf 136901614297257) (lf 995415378645057692) (lf 3473723)) (node (lf 10671579279) (lf 1679561) (lf 109412288176133265261609002) (lf 3309933))) (node (node (node (lf 13355835527) (lf 95667980976156) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 100949364644899552838074382) (lf 68727597867093)) (node (node (lf 7600842271574514024582) (lf 136351119769646) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 133603213631667) (lf 118211594469526) (lf 8658034753)) (node (node (lf 828746454143238280) (lf 131956025983066) (lf 828746454143238280) (lf 828746454143238280)) (lf 12685107379) (lf 106993846205060452603936802) (lf 3211591)) (node (lf 319523) (lf 118211393151111) (lf 68727060930605) (lf 3309941))) (node (node (node (lf 5033517067) (lf 95668115193886) (lf 5033517067) (lf 5033517067)) (lf 61026184060971) (lf 7583965261) (lf 1135043461982617780)) (node (node (lf 1812127763) (lf 113262180548666) (lf 1812127763) (lf 1812127763)) (lf 12685058227) (lf 50033349713947) (lf 3277079)) (node (node (lf 102814874558611) (lf 138554169589866) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860061) (lf 13208364209366475784230) (lf 3391835)) (node (lf 1368103) (lf 1646729) (lf 1135039063399170220) (lf 3506557))) (node (node (node (lf 95118293082253) (lf 11678277678) (lf 95118293082253) (lf 95118293082253)) (lf 26941189365777) (lf 63228026183699) (lf 8255332411)) (node (node (lf 86321931657363) (lf 16107044928) (lf 86321931657363) (lf 86321931657363)) (lf 828762948696850582) (lf 6241869901) (lf 3457327)) (node (lf 6241624093) (lf 1499311) (lf 108807751456828358694338600) (lf 3359079)) (node (lf 8486322024707295297670) (lf 129207314800843) (lf 111225898279995991998988336) (lf 9664225296)))) (node (node (node (node (lf 1335443) (lf 14362542104) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 14027432077) (lf 134706483585203)) (node (node (lf 96217938927759) (lf 100067235512366) (lf 96217938927759) (lf 96217938927759)) (lf 1466419) (lf 1745107) (lf 1056879)) (node (node (lf 118208171532423) (lf 138552290541646) (lf 118208171532423) (lf 118208171532423)) (lf 1116994424628740264) (lf 778331) (lf 3350935)) (node (lf 4362330137) (lf 1630279) (lf 130307900137643) (lf 3408241))) (node (node (node (lf 7305658333200028598407) (lf 113260167282716) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992683) (lf 114363102478534) (lf 139104933028083)) (node (node (lf 97316511015049) (lf 12214362166) (lf 97316511015049) (lf 97316511015049)) (lf 8929061901273753084066) (lf 14430052505) (lf 3162371)) (node (node (lf 50031738724379) (lf 15435874405) (lf 50031738724379) (lf 50031738724379)) (lf 103916399648923) (lf 128658297348258) (lf 3293515)) (node (lf 1368227) (lf 1035941177416278150) (lf 139104396091627) (lf 3408249))) (node (node (node (lf 13624254603) (lf 10603749406) (lf 13624254603) (lf 13624254603)) (lf 11142328842871013457958) (lf 114912858316945) (lf 13872528070710125199416)) (node (node (lf 5570256915) (lf 128655343566906) (lf 5570256915) (lf 5570256915)) (lf 16443187381) (lf 104576584825607806998102042) (lf 3522847)) (node (node (lf 120409073885339) (lf 136355683172466) (lf 120409073885339) (lf 120409073885339)) (lf 103916399665309) (lf 127558852821158) (lf 3244381)) (node (lf 56628540203047) (lf 58829174317131) (lf 7584210991) (lf 3441023))) (node (node (node (lf 918828892453707914) (lf 1335360) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416622097) (lf 133605092925651) (lf 2072701)) (node (node (lf 954862087250813074) (lf 13825065027) (lf 954862087250813074) (lf 954862087250813074)) (lf 35737953558569) (lf 8389369941) (lf 3162419)) (node (lf 121506572230797) (lf 35738222010417) (lf 136904835915977) (lf 3506535)) (node (lf 11342766217) (lf 1053962173398221003) (lf 132507057660081) (lf 126453501706256)))) (node (node (node (node (lf 4764852231) (lf 128653061865496) (lf 4764852231) (lf 4764852231)) (lf 129205167022219) (lf 8707854109071898132620) (lf 134156727763122)) (node (node (lf 96217938911367) (lf 113261375242286) (lf 96217938911367) (lf 96217938911367)) (lf 63225878437907) (lf 2007253) (lf 909407)) (node (node (lf 1253401) (lf 15705227370) (lf 1253401) (lf 1253401)) (lf 33539064422427) (lf 6376087583) (lf 3547567)) (node (lf 532511) (lf 12027736542807803314182) (lf 129758144315562) (lf 3506545))) (node (node (node (lf 110511187435657) (lf 126454307012636) (lf 110511187435657) (lf 110511187435657)) (lf 11879686285) (lf 113813011087502) (lf 139104664576181)) (node (node (lf 114910844559501) (lf 126456051843126) (lf 114910844559501) (lf 114910844559501)) (lf 1482805) (lf 136353804878024) (lf 3326211)) (node (node (lf 50029859659787) (lf 16643981413) (lf 50029859659787) (lf 50029859659787)) (lf 102816351084699) (lf 860261) (lf 3440975)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 139104127639725) (lf 3539321))) (node (node (node (lf 11476885643) (lf 10604027934) (lf 11476885643) (lf 11476885643)) (lf 97318524510375) (lf 132505178579089) (lf 16712114361)) (node (node (lf 14161191059) (lf 138550948364346) (lf 14161191059) (lf 14161191059)) (lf 1499191) (lf 120410684874907) (lf 3260709)) (node (lf 120407194820747) (lf 139100906021021) (lf 1908841) (lf 3440993)) (node (lf 127005875314855) (lf 99740291179273090748661770) (lf 7449927759) (lf 83572547584016))) (node (node (node (lf 43433863553039) (lf 14630469667) (lf 43433863553039) (lf 43433863553039)) (lf 62126769446953) (lf 133604958691475) (lf 114852675792889672658288700)) (node (node (lf 30238650327047) (lf 15704342595) (lf 30238650327047) (lf 30238650327047)) (lf 66524279136281) (lf 139103053766869) (lf 3424567)) (node (lf 990878240020267148) (lf 11806492703664571351088) (lf 136905372803241) (lf 3359083)) (node (lf 15637815465) (lf 1053962173398212746) (lf 1085497268139327664) (lf 136349106503696)))) (node (node (node (node (lf 11208302727) (lf 138548666662936) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 43435743043599) (lf 2007157)) (node (node (lf 6420178585566483398790) (lf 126455514972206) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 133602945179827) (lf 14430134471) (lf 1056893)) (node (node (lf 10268893321) (lf 16913186940) (lf 10268893321) (lf 10268893321)) (lf 11585104750433446281258) (lf 761937) (lf 3260741)) (node (lf 204817) (lf 127008023060679) (lf 68727060930667) (lf 3424627))) (node (node (node (lf 1812062219) (lf 136349911810076) (lf 1812062219) (lf 1812062219)) (lf 15906218125) (lf 62127843434569) (lf 139104664330421)) (node (node (lf 936845489248256140) (lf 136351656640566) (lf 936845489248256140) (lf 936845489248256140)) (lf 4094107701) (lf 51133398278219) (lf 3514795)) (node (node (lf 85232590831888008332066826) (lf 138553901154406) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 35738222026797) (lf 57731273482311) (lf 3162451)) (node (lf 1417385) (lf 1712329) (lf 132507057627309) (lf 3391869))) (node (node (node (lf 86321394720907) (lf 133051511095326) (lf 86321394720907) (lf 86321394720907)) (lf 11879702671) (lf 1080978823360118928) (lf 8389615707)) (node (node (lf 12013756563) (lf 14630469696) (lf 12013756563) (lf 12013756563)) (lf 1396146674501828630) (lf 120960977551514) (lf 3309867)) (node (lf 8043618172539944263826) (lf 1135011022429913260) (lf 66527500754985) (lf 3539297)) (node (lf 127005875298439) (lf 113813212455051) (lf 62129856946281) (lf 95667175669776))) (node (node (node (lf 43433863536647) (lf 15704342563) (lf 43433863536647) (lf 43433863536647)) (lf 132503030849709) (lf 133605361344659) (lf 139104127525053)) (node (node (lf 118207768879251) (lf 16912449603) (lf 118207768879251) (lf 118207768879251)) (lf 94298575369917379513745432) (lf 139103053766813) (lf 3277113)) (node (lf 990895282651824268) (lf 811075) (lf 1117020816129196200) (lf 3506539)) (node (lf 32438747504683) (lf 7315529805) (lf 1990771) (lf 10200834072))))) (node (node (node (node (node (lf 1335431) (lf 10201071640) (lf 1335431) (lf 1335431)) (lf 90068884532266470469812234) (lf 13758980237) (lf 13651140116928103333938)) (node (node (lf 87420906365063) (lf 16241680498) (lf 87420906365063) (lf 87420906365063)) (lf 132503030800529) (lf 6241820755) (lf 1139544861982818492)) (node (node (lf 118209782161559) (lf 131955220676686) (lf 118209782161559) (lf 118209782161559)) (lf 136901614280857) (lf 1135028616763703452) (lf 3506491)) (node (lf 87421510402190) (lf 1745097) (lf 109412288176133265261412394) (lf 3342701))) (node (node (node (lf 11208417415) (lf 100066027552796) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 114912858300615) (lf 68727597867061)) (node (node (lf 79724190736521) (lf 138550143057966) (lf 79724190736521) (lf 79724190736521)) (lf 133602945163411) (lf 16711868629) (lf 1056881)) (node (node (lf 1269787) (lf 133055537627226) (lf 1269787) (lf 1269787)) (lf 12685107371) (lf 106994141352965631956762658) (lf 3293511)) (node (lf 352291) (lf 127007486173319) (lf 110016382146554406048989228) (lf 3342709))) (node (node (node (lf 9597722763) (lf 100066161770526) (lf 9597722763) (lf 9597722763)) (lf 61026184060967) (lf 7583965257) (lf 2039929)) (node (node (lf 3422740499) (lf 14362820666) (lf 3422740499) (lf 3422740499)) (lf 12148170901) (lf 104576584825608357357961290) (lf 3293463)) (node (node (lf 120407060603027) (lf 133057014022256) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311917) (lf 128108608643271) (lf 3440987)) (node (lf 30239724216359) (lf 15638012041) (lf 7584211051) (lf 3359103))) (node (node (node (lf 112710479126669) (lf 12215148598) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688749) (lf 12470404363979179180050) (lf 8255266907)) (node (node (lf 117108525670547) (lf 16241279040) (lf 117108525670547) (lf 117108525670547)) (lf 1515577) (lf 8389369947) (lf 3506479)) (node (lf 86322065875085) (lf 1499295) (lf 136905372803303) (lf 3408231)) (node (lf 3825606697) (lf 120410416439435) (lf 111225898279995991730552880) (lf 113259361976336)))) (node (node (node (node (lf 89070240874630) (lf 119856968712216) (lf 89070240874630) (lf 89070240874630)) (lf 129204227498123) (lf 15906611405) (lf 133605898215603)) (node (node (lf 113810124972175) (lf 102266258800686) (lf 113810124972175) (lf 113810124972175)) (lf 32439284441139) (lf 14832804051) (lf 1056863)) (node (node (lf 118209782210711) (lf 14631485530) (lf 118209782210711) (lf 118209782210711)) (lf 1531963) (lf 778319) (lf 3375425)) (node (lf 253977) (lf 56630151028807) (lf 129758144512202) (lf 3441009))) (node (node (node (lf 84122371432583) (lf 14362574876) (lf 84122371432583) (lf 84122371432583)) (lf 11611234445) (lf 936862535504150670) (lf 136905641320661)) (node (node (lf 114908697059465) (lf 113261912113206) (lf 114908697059465) (lf 114908697059465)) (lf 8929043885775664726162) (lf 16711868569) (lf 3187075)) (node (node (lf 32437673615379) (lf 15704342629) (lf 32437673615379) (lf 32437673615379)) (lf 12550824107) (lf 133056343859362) (lf 3342667)) (node (lf 1400995) (lf 1035945575462789254) (lf 132507057873101) (lf 3424633))) (node (node (node (lf 10403045515) (lf 113260301500446) (lf 10403045515) (lf 10403045515)) (lf 11142328842871013457934) (lf 132505178595529) (lf 1693423836756607032)) (node (node (lf 5570453523) (lf 131953878499386) (lf 5570453523) (lf 5570453523)) (lf 12685058197) (lf 121510733439179) (lf 3178789)) (node (node (lf 102815008776339) (lf 138554706460786) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021045) (lf 1044962122311188646) (lf 3318163)) (node (lf 56628003266567) (lf 58829979639883) (lf 7449960551) (lf 3473791))) (node (node (node (lf 1171471) (lf 13825761358) (lf 1171471) (lf 1171471)) (lf 62126769446959) (lf 118211795902611) (lf 68727329366109)) (node (node (lf 1237015) (lf 1753155) (lf 1237015) (lf 1237015)) (lf 35737953558553) (lf 8389369933) (lf 3309875)) (node (lf 121508719730843) (lf 4362575929) (lf 136904835915945) (lf 3539303)) (node (lf 15637749927) (lf 981897982156300426) (lf 132506789224625) (lf 128652524994576)))) (node (node (node (node (lf 2617434119) (lf 131951596797976) (lf 2617434119) (lf 2617434119)) (lf 6862972516324592599178) (lf 1695823) (lf 1099011914909499570)) (node (node (lf 113810124955783) (lf 14362722350) (lf 113810124955783) (lf 113810124955783)) (lf 92484965266054652776169490) (lf 1745045) (lf 1720445434587889758)) (node (node (lf 3825410071) (lf 16107880560) (lf 3825410071) (lf 3825410071)) (lf 67624059232299) (lf 6375989279) (lf 3178821)) (node (lf 237593) (lf 118211393167559) (lf 1062978719843958954) (lf 3539313))) (node (node (node (lf 110512261177481) (lf 128653330300956) (lf 110512261177481) (lf 110512261177481)) (lf 15906250925) (lf 1712209) (lf 134706483601589)) (node (node (lf 792713258540826760) (lf 128655075131446) (lf 792713258540826760) (lf 792713258540826760)) (lf 3825639475) (lf 117661972889752) (lf 3350935)) (node (node (lf 50031738740763) (lf 128658296356966) (lf 50031738740763) (lf 50031738740763)) (lf 846779546229620890) (lf 893029) (lf 3457359)) (node (lf 1384611) (lf 1646791) (lf 130307900154029) (lf 3187075))) (node (node (node (lf 13624369291) (lf 126454441230366) (lf 13624369291) (lf 13624369291)) (lf 11879702699) (lf 132505178546321) (lf 136905574121656)) (node (node (lf 10403111059) (lf 548928) (lf 10403111059) (lf 10403111059)) (lf 31339772796967) (lf 120960977617098) (lf 3309861)) (node (lf 120409073901723) (lf 139100905971869) (lf 66528037642343) (lf 3473761)) (node (lf 127004935774343) (lf 99740291233316286277107722) (lf 7449927727) (lf 85771570872336))) (node (node (node (lf 25840603750411) (lf 14631067738) (lf 25840603750411) (lf 25840603750411)) (lf 62126769446929) (lf 133605361377491) (lf 114852675792889672121417788)) (node (node (lf 10256524826167014998022) (lf 16107044931) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 66524816023605) (lf 121510733455517) (lf 3473719)) (node (lf 990895282651873428) (lf 581699) (lf 132506789159081) (lf 3391851)) (node (lf 15637881001) (lf 1679437) (lf 132506990543024) (lf 138548129792016)))) (node (node (node (node (lf 13355786375) (lf 86871887822876) (lf 13355786375) (lf 13355786375)) (lf 3288703019) (lf 100949364644900102929465414) (lf 68727597867123)) (node (node (lf 7600842263877932630150) (lf 128654538260526) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 102816485367955) (lf 14430134423) (lf 8658067521)) (node (node (lf 12416393367) (lf 14630559834) (lf 12416393367) (lf 12416393367)) (lf 11585104750433446281242) (lf 1585337443887579216) (lf 3293509)) (node (lf 532505) (lf 118210990497927) (lf 68726792478797) (lf 3506547))) (node (node (node (lf 2885804043) (lf 138548935098396) (lf 2885804043) (lf 2885804043)) (lf 8707709976289488486540) (lf 7583965263) (lf 1135043461982863572)) (node (node (lf 936845489248256136) (lf 138550679928886) (lf 936845489248256136) (lf 936845489248256136)) (lf 7852204085) (lf 51133398278171) (lf 3547567)) (node (node (lf 87421711769747) (lf 131957099724906) (lf 87421711769747) (lf 87421711769747)) (lf 35738222026781) (lf 13208364209916567371846) (lf 3277139)) (node (lf 1482921) (lf 15638077641) (lf 1135039063399415980) (lf 3416479))) (node (node (node (lf 95117487743115) (lf 136350046027806) (lf 95117487743115) (lf 95117487743115)) (lf 11745452199) (lf 1080978823360086160) (lf 8389615675)) (node (node (lf 14161240211) (lf 827456) (lf 14161240211) (lf 14161240211)) (lf 1396146674501730326) (lf 120410617757850) (lf 3359023)) (node (lf 8043618172539944263818) (lf 1532087) (lf 66528037642313) (lf 3162467)) (node (lf 6715398561535624495238) (lf 129207314784459) (lf 62129722695729) (lf 100065222246416))) (node (node (node (lf 43433863667727) (lf 15704809578) (lf 43433863667727) (lf 43433863667727)) (lf 97318524493969) (lf 981902380739747986) (lf 139104597410012)) (node (node (lf 87421443301511) (lf 14362984526) (lf 87421443301511) (lf 87421443301511)) (lf 101717107974297) (lf 139103053717661) (lf 3359035)) (node (lf 1302559) (lf 630857) (lf 1117024664621220008) (lf 3539307)) (node (lf 58827831877675) (lf 7315628109) (lf 64329148555347) (lf 10939990040))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22424a9c5370b51 0x1f8a13bc27104ee 0x9de13b87dd04de 0x172c4aac50f083d) (w 0x172c4814957887e 0xdf429f49598b92 0x6ac2a0495b86ee 0xef41c5495d834a)) (q (w 0x10d41da843092bf 0x24e42e6889c92c3 0x17242eb88a092c7 0x1f243b2496392c6) (w 0x259e0ca885a92cb 0x1b8a4b4c19510ad 0x65442f496b8f62 0x25be028809c92db))) (q (q (w 0x2444b8c44d0861 0x1c4e35f871292e7 0x1e3a4bac7b10f5d 0x12e24bbc7af0f62) (w 0x14ac2a54979877a 0x25f6256838a92f7 0x192a36fc7c90dbd 0x1f1c34b497f8aae)) (q (w 0x1f243e349818d82 0x14fc4b287aa9307 0x26162e4855712fe 0x1fc24c3c7c90dfd) (w 0x1aec3b549898342 0x1eaa4c6c5451317 0x263e34b89839306 0x21424c8c97f0b92)))) (q (q (q (w 0xf9426b4993832a 0x265e0cf880c932b 0x15fa4ccc19f1029 0x10044af499b83de) (w 0x1e2a4cec43312bf 0x6843f7499f8f92 0x1134228838a9343 0x1b3635f86cc9347)) (q (w 0x1e0a4d2c1fb0b21 0x16a436989a78f52 0x16a44d3871a9353 0x73412649a78706) (w 0x26b6304858e9357 0x1a5a4d7c6df0f15 0xcfc41c47d18fa2 0x199c33488c89363))) (q (q (w 0x171c2e789389367 0x26de286890e936b 0x214a4cec99d0869 0x93a4dcc50d0a22) (w 0xaa400749bb8406 0x1edc37649bd8362 0x6d414c86cf0ddb 0x26fe17882da8533)) (q (w 0x19ca4e0c34106e9 0x270e34c86270686 0x27162fc840b0be5 0x271e13585610bc5) (w 0xe2a4e4c99f0ec9 0x272e1da83ad0896 0x1a024e6c2c30555 0x1c3a4e7c22d0462))))) (q (q (q (q (w 0x17c24e8c31d130e 0x12344af49d38b5a 0x275e316861493ab 0x276647583551181) (w 0x22ba4edc873001d 0x1d624eec88d0136 0x1e4c39b49df8eb6 0x1ce63ad87388e6f)) (q (w 0x1ae437a46e78dce 0x51c0a5800e8d73 0x278e3e4874293c3 0x197446a49e58ea2) (w 0x1af438349e79192 0x1c063df870093d3 0x23024f4c9e90e95 0x1aac46e49eb8d56))) (q (q (w 0x21a44f088c893db 0x21de43b800e93c3 0x27840a681450292 0x27be4f187ba93c3) (w 0x3a445c88b001d 0x21a400749f190da 0x27ce09f814110d3 0x1b641c186b70e41)) (q (w 0x27de1d1842c93eb 0x23624fcc7cd0d2d 0xf6426e49fb87ce 0x12a44be49fd89f2) (w 0x27fe35d86e492fb 0x21cc47f8093001d 0x280607c81030a1e 0x5760af800902b9)))) (q (q (q (w 0x57e47f851710a1 0x280e0a88155001d 0xc7a502c7c90de1 0x219c0074a07851a) (w 0x28263c987ce90cf 0x944372c6970dca 0x1ba635f86e89417 0xbc448d4a0d84a2)) (q (w 0xe2a507c8db1162 0x1efc3de4a1189f2 0x1af635e86ca9427 0x70a365c6590ce9) (w 0x1c5c1c1487390e6 0x216c2e5884e942b 0x6d435b86d8942f 0x128e25184348d6f))) (q (q (w 0x1b6646c809313e1 0x1bca4d4c9a90369 0x18b43094a198e02 0x287602a800e9437) (w 0x1cc250fc52b0b21 0x1efc3a24a218f92 0x245c2b389128e8b 0x28962dc85f69447)) (q (w 0x289e35586a311d1 0x248a37ac96b0de9 0x25ae4d988cd0cd6 0x213a4d9c7b10e69) (w 0x2162514c8570baa 0x20fa515c84f0ba2 0x2362516c341067e 0x3a517c8910bb2)))))) (q (q (q (q (q (w 0x21bc0074a3190ca 0x28ce288885090df 0x216251ac51110ad 0x144451bc85d0a46) (w 0x28ee28888429473 0x17c251ec4fb02e9 0x28fe1c589cb0b7a 0x17e20f1c1ad03c5)) (q (w 0x24fa520c1eb03de 0x17e2521c5cf0b92 0x1e42522c3bd0786 0x174c45046bb8d76) (w 0x171c44f4a47927e 0x1652523ca470b9a 0x1712524c22d0476 0x1f243ba4a4b8816))) (q (q (w 0x10ca526c7ab0eeb 0x80c1904a4f874e 0x26bc2f14a51868a 0x294e3d8879c935f) (w 0x29560258051016d 0x170a52bc7c90f31 0x29662fc85f30816 0x296e0de81c10619)) (q (w 0xb252ec19b105d 0x6843f54a5f874a 0x6843f44a61811e 0x1fac0d088dc94c7) (w 0x299e235838a94cb 0x1bce3cd87bf0de5 0x29a60868109001d 0x1b3c535c7b70d59)))) (q (q (q (w 0x1932536c1b50002 0x18843274a6f8aaa 0x29ce30f885e94e3 0xb723cdc7bf0f35) (w 0x1bce34986030de6 0x94a53ac1a11155 0xbc44714a778406 0x29cc4304a799286)) (q (w 0x1abc356800094e7 0x1b0437882dc8d5b 0x1e32357c7ab051a 0x1efc37046f19426) (w 0xbbc178881a8dc3 0x7860d681e08f1b 0x206e46982031149 0x29ee44682f11121))) (q (q (w 0x236453ec19b1059 0x1434287890094ff 0x2a0e0cb881e9503 0x1c22542c44f0715) (w 0x166c33b46bf8d7e 0x13c41a286748e13 0x163a543c6930d1e 0xbd43274a898a42)) (q (w 0x2a360e685449517 0x2362297c1b30a5d 0x261c3dd4a8f8682 0x15402b85989523) (w 0x14402985989527 0x2a5e2d68590952b 0x213a398c99f0e61 0xf944cfc50f0a22))))) (q (q (q (q (w 0x187433f4a999372 0x2a762d6867e9537 0x212a54fc5110ff5 0x14444234aa185e2) (w 0x2a9614986069547 0x135c508c4f51421 0x2aa628788fe954f 0x190a51dca3b001d)) (q (w 0x66c4254aab892a 0x166c54d4aad903e 0x6844254aaf8c02 0x2ace28888449563) (w 0x136a55ac61d0d05 0x144442c4ab782b2 0x286650c831c9573 0x1c1455dc7930ef5))) (q (q (w 0x1a14168867e957b 0x2b06149831e957f 0xc82561c2030b0d 0x1dda562c587157a) (w 0x2af42c24ac78f7e 0x17b42e04abd8642 0x2b2e2cd86849593 0x160c3ce87b10ef1)) (q (w 0x1afc18e479d8c02 0x2b3e0ce87e8959b 0xb6a370c6e10eed 0x166c2f84777839a) (w 0x2b4e286892095a3 0x1cf256ac4990d09 0x2b5e38b873d8f6e 0x1c5c394c7b70e51)))) (q (q (q (w 0x28c21e9c38307a6 0x137a04dc0970136 0x9b43f84ad987ca 0x9041378adb9142) (w 0x2b6e13b8ada95bb 0x27c256fc59d0ced 0x135c26e80df02aa 0x2b8e17a88e895c3)) (q (w 0x2b9628883671095 0x137a573c48d0715 0x16742f24ae988ee 0x2bb63d8876895d7) (w 0x10d24d7c9af04a1 0x13c2184aef8746 0x2bce1cb838a95e3 0x20aa57ac5111095))) (q (q (w 0xac2524af7868a 0x124c1c54af9804e 0x2bf620483bd15f7 0x212c57c8a0309bd) (w 0x21b4286851111ba 0xe5c2164aff91b6 0x236404b86d89603 0x236401584348db3)) (q (w 0x212c28784790db2 0x2bfc28688dd0a22 0x10245794b0391b6 0x2c0c5708431086a) (w 0x212c23c846b0db2 0x143c28888dd11b2 0x2b8646d8aff0a1a 0xe8c0f2836915e9))))))) (q (q (q (q (q (q (w 0xac57288db10da 0x2b9628788d883cb 0xedc1d641e583ca 0x12940848af495ff) (w 0x236c28688dd08f2 0x237257ac00f03ca 0x21b457a4b038a1a 0x143c4fd88dc95eb)) (q (w 0x2b8457a89fb8a1a 0x236c4ea8af895eb 0x7942198af515c2 0x61a0f2caf50046) (w 0x2b8446d8af909aa 0x212c57a80270046 0x236428988dd0a2e 0x7d42be402783ca))) (q (q (w 0xe2a0f2c5f10bee 0xf645814ae1892a 0xf945814af595ca 0x280c4254b0595ca) (w 0x236c25283a50a22 0x2bd41f883f309aa 0x2bd6582805710da 0x212a582c3a50949)) (q (w 0x2bd428b8b07830e 0x27c41e28a5e8a2f 0xf9c23584790716 0x124c26d4a5f87b2) (w 0x12941db8b098716 0xf6457a802714be 0x932013c51711b2 0xedc1c545178dea)))) (q (q (q (w 0x9e01388da8deb 0x9c46e8515160d 0x11e436c402795ea 0x143428888dd1096) (w 0x10ac46d84a514bf 0x9e5728027082e 0x1e6636087990c01 0x10d2572c59511c5)) (q (w 0x11e446c884b0db2 0x236c252850f0a22 0x22aa57acb03004e 0x1a4c55e4b0786ce) (w 0x2bf426e4abd8d2a 0x10c452f84de9617 0x212c1d28a031616 0x2374013886d0a22))) (q (q (w 0x2bd428788d90a1a 0x24c251402791b6 0x212c4368a6913f6 0x9c28788d90a22) (w 0x29a44fd815509be 0x9c43685111096 0x128e5578582804f 0x150a436ca050f15)) (q (w 0x1a5434785e71392 0x9e0138b029393 0x236a4fdcabb0b0d 0x1ffc0074027804e) (w 0x280e3c785e68fff 0x1b0636087bb0ced 0xe0c0008a6b0e2d 0xa3c1488a6c8e2f))))) (q (q (q (q (w 0x29ae168864494bf 0x2af20dbc1b7001d 0x14843094aaf8406 0x27d64fa81b4957b) (w 0x225257ac4950cfd 0x1aac4754b038a1e 0xedc1d54b0b8d3a 0x141c1c48508961b)) (q (w 0x14260d087dc8a0f 0x1372587c75b0f29 0x1842588c4f907be 0x11c426d8b138932) (w 0x2c5e1f2842c962b 0x229a58cc3b70949 0xc9c3404b1b8d06 0x137c20184da963b))) (q (q (w 0x1a5c4c1864e963f 0x1f2a590c61f1307 0x1a5c2638b238e8a 0x143434e84e7164b) (w 0xf2c1e88716964f 0x2ca611d867e87a3 0x136c26b805707e1 0x2cb620785c29657)) (q (w 0x1b0626386c10e85 0x196c2e3859d0b05 0x7c1dd80388e87 0x2cc62b385f8965f) (w 0x17e42f882371659 0x1dec3c98748965b 0x1dee1e78589098e 0x29142f985bd0715)))) (q (q (q (w 0x2cd61d184a49667 0x2cde32e84e70995 0x163a578c05715e1 0x23c2194b398b66) (w 0x2c3e58787589677 0x178259ec2750bc5 0x2cf22acc559088e 0xa3430a4b3d8ac2)) (q (w 0x2cfe32782dd0c3a 0x1f725a0c1951121 0x15ac2a64b438326 0x2d1e0f581e2968b) (w 0x20925a4c18b1049 0x1f2c34b4b4b82f6 0x2d3e1aa8824969b 0x2d4627384e9114e))) (q (q (w 0x2c6e27084e71636 0x1f2e3de87bf0f95 0x2d563388b538d2e 0x492390c7210705) (w 0x1eec3394b57805e 0x17140eb8b4496b3 0x63c4224b458386 0x2d760838b5b9002)) (q (w 0x14fc34b8a090ed5 0x282645089630aae 0x20045afc19f1121 0x223a5b1c4a916c3) (w 0x225a5b2c8910682 0x1f2c33b4b6796c6 0x8544de47cb8d2e 0xaac004821696d3)))))) (q (q (q (q (q (w 0x2db635f87d296d7 0x18425b7c6970646 0x25dc2f04b71892a 0x22844b1855712fe) (w 0x1c5437c4977913a 0x1a5c16e87d30df3 0x2dce21b842c8e2b 0x2dd621880250859)) (q (w 0x2c141d280210869 0x21141b18b6496ef 0x2de624984d696cb 0x25de450843f12ed) (w 0x2c3e2f08b0f0a3d 0x2dc219ac335042d 0x18745aa4b7b8a56 0x34c0c58b4a96fb))) (q (q (w 0x23c007884501ba 0x112419c87dd010a 0x1d443dd851f0cee 0x219434b87c70f92) (w 0x2d2e4b188a10d36 0x2dfe3ee808f1089 0x1e4c5c0c7cf0d2d 0x2ddc5a584309707)) (q (w 0x2e163a8851e9697 0x2e1e34b87c70f92 0x10fc4b188a10d36 0x22845a58b89912a) (w 0x10b45ba83ae9697 0x2d2e5a58896875f 0x2145a1cb431089 0x2d2a5c5c00f0126)))) (q (q (q (w 0x2d2e273850d0cba 0x18525c6cb411089 0x10142cd8b4b16fa 0x1a6c209840b081e) (w 0x19742d789631142 0x16cc45384e70a1a 0x17925a5cb670716 0x29ec3264b7d887e)) (q (w 0x2e464c7897e971f 0xcd25c9c13716dd 0x135c44c433580aa 0xe2c20784051696) (w 0x2da45b54b4b96ce 0x152c2a6802b03aa 0xb240e186450ade 0x14ac308861b0b32))) (q (q (w 0x10142d985b71696 0x2d2e4328b670716 0x2dd41d7847b1715 0x2d2c5c488650862) (w 0xd9c5c64b6b9142 0x2e260ca884496eb 0x229c32e84e716d5 0x2dae28685b30816)) (q (w 0xe2c5c5c46d112d 0x2dae5a58b6b172b 0x2e523c8cb830f21 0x2d2c5b58b838b5e) (w 0x2dac2028b9496d7 0x11dc44b4b6b9696 0x2dae5a58b6b1132 0x1e925cac49d0859))))) (q (q (q (q (w 0xe0c314871f0e9e 0x192c3288445057e 0x1e2c3d585590bc2 0x14fa5cbc5570d4e) (w 0x16dc0e14b998aae 0x2e6e24886310716 0x2e762b781d50a99 0x2e7e318829d0c25)) (q (w 0x1f72573c5b315cd 0x1d4c28f84490182 0x139c33887bd0f7e 0x13723dec50d0cba) (w 0x1ef444c847d143a 0x16640eb81ed03d6 0x103c20584130a9a 0xe2c453856f080a))) (q (q (w 0x1874248862d1736 0x14ac5a5859b10ca 0x12742a547bd96d6 0x172c21f8b0f0aaa) (w 0x101420589f7112a 0x3842cd838b08fe 0x2dac29587bd0c26 0x14342738b8b1696)) (q (w 0x1efe4508b4b0976 0x16dc2cc833509b9 0x11c41c58405081e 0x1efc30988990a56) (w 0x22845b5852b0f7a 0x21945a58ae7114e 0x1c6e38d8382866b 0x152c2a6802b0755)))) (q (q (q (w 0x152c4cd85528f7b 0x225c24e8b4a8f7f 0xcd45b5852b0f7e 0x229a19acb4b1706) (w 0x2d2c19a8ae70d3a 0x266e09b8b64866b 0x287628081971049 0x1f42573c62d0cfd)) (q (w 0x2e1a5a5c7590eb6 0x102457388a709ce 0x223c218866b086e 0x1654286821500a2) (w 0x12bc4004b6b87b6 0x1f740478845031e 0x147c21b84490862 0x1a5c3e387c90ea2))) (q (q (w 0x258c45084e70cba 0x273c10b4b838a1a 0x2e0c453862d163a 0x16544b1886516d6) (w 0x43c5ae4b1d87b6 0x29a407e8b5a821f 0x2242534c865001e 0x2dae3ee8b5d8342)) (q (w 0x2e1a58ec3351639 0x14344b184e70cba 0x2e0e4508895087e 0x2e0c4538a1d15cd) (w 0xcd458e84af1002 0x65c4004a1d8716 0x135c27d8825095e 0xe2c50e889907be)))))))) (q (q (q (q (q (q (q (w 0x223c09b8322943b 0x2c7609b84ca8647 0x22843538a1d112d 0x10b4226896e943b) (w 0x1da429f838d133a 0x2ddc34b87cd0f62 0x129408184b892df 0x1ec43b4853f071a)) (q (w 0x16544b786970f9a 0xe2c1ed858f0a42 0x41c25c496f866a 0x19744b74b83894a) (w 0x22942ab86a10a1a 0x18540e0864492df 0x3c0ac80dd042e 0x25bc44c8b1f00aa))) (q (q (w 0x21941ed8b770b2a 0x25be336838b066a 0xe3c38fc71f0705 0x148436b853f0e9e) (w 0x189c0f38611036a 0x19442f3861d0c4a 0x1ecc3b6879512fe 0x147c2d287590eb6)) (q (w 0x10fc2ab86a1161e 0x22641ef84d68eb3 0x2c0c3ac84e109ce 0x218c449896f112a) (w 0xe2c1fb889d1136 0x287445289631142 0x1e5629086108eb3 0x1da44bf853f0c3a)))) (q (q (q (w 0x1f343e487b10f56 0x1f362ab86a10f8e 0x184430d82c90c89 0x263e4c7865092df) (w 0x2e3a3acc759112d 0x2da430a835f0c3a 0x223c33586969607 0x1e4c3d587cf1606)) (q (w 0x1dae3b2876b0f92 0x113402881030139 0x129421684350972 0x14843b5853f071a) (w 0xf6c5bb85950b1e 0x1434452838b066a 0x147c2608956813b 0x1f243d887510e6a))) (q (q (w 0x10fc28687650ed2 0x1ec41138a028983 0x25dc3c087af0b52 0x1d7c30e87b70c96) (w 0x224c29085290c22 0x16042fe889b10c6 0x22742ab86a112c6 0x1a5a2d4c8a1087e)) (q (w 0x258c3e6853f0982 0x143444e85570d42 0x138454d44c19142 0x1d443d5851f12fe) (w 0x8542ca47358d42 0x1f1c34b866b111e 0x3c1f187350f92 0xe34252810501fa))))) (q (q (q (q (w 0x10fc25c85a90982 0x2194286809d112a 0x258c1c583f7066a 0x287445285570d42) (w 0x1d64453889d1142 0x13061ef8aa6813b 0x130444c809d112d 0x2761c58759114e)) (q (w 0x2d82260c227134d 0x2dfa2d4c897095e 0x79239ac1950342 0x2741c583350896) (w 0x10dc5c347598b52 0x175404e833503ca 0x139c3ac889d112a 0x229434c865d0a1a))) (q (q (w 0x15d40e147598b52 0x10241628a490be2 0x2b9c30a86810806 0x11545b547658c5a) (w 0x1d64453876503ca 0x2741c5833510ca 0x4ac5a7888e8eb3 0x8ac2fb4765826e)) (q (w 0xccc02a8409042e 0xe0a3b5cb1f09ae 0x66c448479395ae 0x1654432876a8f5f) (w 0x2743ac889907be 0x1d2a04ec3350716 0x2db434b47598eb6 0x1ec63d788248ed7)))) (q (q (q (w 0x1f1e45089631721 0x22723e6ca091139 0xcbc19147c78f8e 0x272191c28d03f6) (w 0x2d9418e409d96c6 0x7ec1978323111e 0x225a191c65d051a 0x13d433f409d813a)) (q (w 0x163c02c83ee8f9f 0x1dac18f49778b22 0x22844b18b988ed7 0x26cc3b449a7913a) (w 0x22844d3876992ae 0x280e33f88a69367 0x1322504c4e109ce 0x85a50ec6971646))) (q (q (w 0x2cda56bc32b045a 0x1eec3a586751336 0x1bfc38387c90eb6 0x14341978323111e) (w 0x272191c65d09ce 0xc8c45346ff96f6 0x1c1e54886748647 0x100c44c86850645)) (q (w 0x187437f838b07be 0x16456b83c90c22 0x287c295861b0b1e 0xc8e4328335013a) (w 0x228437fc5670be1 0x1a14453896f0d36 0x2dc41c584030802 0x219430d805915ae)))))) (q (q (q (q (q (w 0x14ac50f858f0646 0x14b204ec335013a 0x6c415843238366 0x77e0d681de8563) (w 0xaba296c1b30a61 0x6bc10b42af8362 0x8660d78218842f 0xab2159c1b10565)) (q (w 0x6c415542ad8362 0x86e0d7821a8557 0x26a298c1b11399 0x6c456b409b8126) (w 0x1d6e350897e8e97 0x18a22b1c5350ac5 0x197c4e146298a72 0xe561bb83948f93))) (q (q (w 0xf521ebc37907ad 0x69c10343d586f2 0x159629a8564840f 0xa6a315c5390c55) (w 0x6a414b429b8352 0x16ae29b85aa852f 0x119a2d3c5370b4d 0xdec234446786f6)) (q (w 0xe4e1bb839288d3 0x1492293c1ab0a4d 0x6ac29445258356 0x21963518a8a8a53) (w 0x271a4bfc50d166d 0x1a844c2499b8d42 0xa660d48298930b 0x2c9a4e1c65f14a1)))) (q (q (q (w 0xde41e849c78cba 0x1b0632e86c087a3 0x2d124e6c6a7161d 0x1acc0004a51800e) (w 0x1ad635a80008d67 0x6d2000c6b10001 0x1b440da46b18d9e 0x1b4636981b48d9f)) (q (w 0x6d2369c6d50369 0x1c641c141b58dae 0xe0e38e83828dab 0x1d7a34bc7d30d2d) (w 0x1edc39146d78f6e 0x1b0e3db86c28e33 0x1b6a364c7b70d91 0x1ee436746db8f6e))) (q (q (w 0x1b563dc86d48d9f 0x1b4238ec7a90f45 0x1ea438d46d18f52 0x63c480008e37) (w 0xe0a369c7890da5 0x1d3c36343838f12 0x1c8e3a787268d8f 0x1d02393c74f0e59)) (q (w 0x1d3c359472d8e9e 0x1c7e3a7871e8d67 0x1ad2375c70d0dd5 0x6b400746b58e1a) (w 0x6ee0dd800e835b 0x3a0d9c1b3001d 0x6bc00741a38346 0x6c60d8800e835f))))) (q (q (q (q (w 0x3a0dcc1b9001d 0x210c007470d90f2 0x1d3e43d800e8e83 0x3a3afc887001d) (w 0x208c00747899106 0x1ea6444800e8f47 0x3a3dbc87f001d 0x1c0e1400f8fb6)) (q (w 0x2e00581c2800f 0x149a006c00d0385 0xdf429241c386fa 0x149e1be85288a4b) (w 0x14920e1c5330385 0x14cc29345258a66 0x14a62058ac88a4f 0x2702299c5cd1335))) (q (q (w 0x77415547b98d3e 0x6f42be85f88fa7 0x6c23edc5c3046e 0x17da411c00b000e) (w 0x26043874843881e 0x21ee3c885e490f3 0x211243fc3150b0d 0x1acc377488386ce)) (q (w 0x221e37c82dc8ddf 0x2c4a444c5b903c9 0x124430d499b891e 0x14c1f949c18c26) (w 0x2b26219842d1517 0x17c42fc82370b85 0x1d0c55d8b808b87 0x2b5e44f88a1148e)))) (q (q (q (w 0x132a2e0c23b0b81 0x13ac096867713de 0x11843ca49ef868a 0x36e06d847e8f2b) (w 0x11fa581c5210e85 0x148430d4b0f81c2 0x2c8e02882189627 0x2252581cabb1605)) (q (w 0x2c9e1e483cf13ee 0x2c00680071461 0x2d162308614966f 0x140b04b4f851a) (w 0xa342308b1296c7 0x2af61468abc9627 0x2284523859d0f95 0x159c59647cb913e))) (q (q (w 0x21ee2ce887a96db 0x12945b8c3a91461 0x2dfe1d484a496f7 0x19d25c5c46507a1) (w 0xf3c3604b8f96a6 0x126c0bb46c18b3a 0x1d940958683104a 0x12443414765824e)) (q (w 0x2e461aa86828923 0x16645ccc2310b89 0x158411289f49737 0x179433987c90abe) (w 0x1f263c587bb0bc2 0x2e862d3871f0f09 0x1dc42b14ba38452 0x1d6c5268742974b))))))) (q (q (q (q (q (q (w 0x2272526c61f0a46 0x14b456b87bf0a46 0x26541e48427113e 0x2e9e451865909ae) (w 0x27d62d285a313e9 0x280a5d4c59d0bc1 0x190a501c61d0c3e 0x294c3a34bab85a2)) (q (w 0x5e406880ec975b 0x942524baf82fa 0x192c2aa85f09763 0x1d1e3a389751767) (w 0x2eac3424bb5898e 0xcd42e04bab8cfe 0x18cc2708a090d06 0x1c941ca45c18716))) (q (q (w 0x10842af80150daa 0x25d439c864b12ae 0x10fc2e589f90fa2 0x2f40378420976f) (w 0x22441308adb079e 0x16cc20585e5113e 0x147c504859b0826 0x260439c89df0f16)) (q (w 0x228421f85cb0fa2 0x17c422a850895b7 0x2ee603784248a13 0x2ed61e484011769) (w 0x16242c182230b55 0x2eee28087b08447 0x11a25dec5b90cfe 0x102454e47938f26)))) (q (q (q (w 0x2efe295860903ca 0x2d462708b510d09 0x14ac10a8b710f7d 0x27423d8335143e) (w 0x15ac31a8b3696e3 0x8340f285f1153a 0x163c2c884010806 0x116a5e0c33512ee)) (q (w 0x15ac2f985f1050e 0x17441e78b249787 0x2f1600a8394964b 0x10fc2e5842112ae) (w 0xce410f8320978f 0x2c6c34181b5111e 0x218c44d861d0c46 0x180258dc4e10cc6))) (q (q (w 0x130c2928b1b097a 0x1c943b08bc7079e 0x15842af86d50e3e 0x226c2f085e50aae) (w 0x10fc27184e51126 0x27e452986970d7e 0x26043c587d10e72 0x153258dc6630b96)) (q (w 0x19444df8555038a 0x29ec448888f0526 0x21141b38363111a 0xfc03d8716978f) (w 0xe3420f84250876 0x17fc32585550a96 0x2f1c3b284cd08ca 0x161c1c58523113a))))) (q (q (q (q (w 0x226c2cd85b90b06 0xf3c33188631126 0x1c5e2fe85810a5a 0xe241ac8bc3166d) (w 0x277c28f463d8c7a 0x172c21f8b868ecb 0x2f0e0f48562970f 0x17fc5e3c9830c96)) (q (w 0x88c4fc89750a46 0x1b5438d87710f06 0x2b1c1e78b2508c6 0x160a111c663169a) (w 0x16b444f83cf0a46 0x14041c545ff8b36 0x198c2ff4bc989fe 0x163c1e484c68bff))) (q (q (w 0x2f2e04e852b08c2 0x85c2fb82330d09 0x163c1f184010806 0xcd44bb8bc10b22) (w 0x2274450889f0a56 0x22542ea85cb0ba2 0x2f3e33187d0979b 0x22825e8c4610949)) (q (w 0x79c4d44bd3970e 0x19442f38227057e 0x22743ad8557139a 0xe2c25a83f716e2) (w 0x223c44f809d091a 0x228c5e9866b0cce 0x277c35d8975179e 0x226c28f87570eaa)))) (q (q (q (w 0x10fc2e588a510c6 0x2c6c45249a99142 0x2eaa5e9c8951142 0x166c5048bd5892a) (w 0x2f4e27085fd17a6 0x2b6c5cb861d176d 0x229c449889b1302 0x199c1e788a10b96)) (q (w 0x22942cd8335113e 0x7ec50f4adb9146 0xf3c261889f0642 0x226c34b8bb70d7e) (w 0x138c27285cb1126 0x19ac3e3853b0cd6 0x1a14447861d0672 0x170456d8b511412))) (q (q (w 0x13942718bd31146 0x229445089a909c2 0x1c5a261c8a7112a 0x25d4563851f0872) (w 0x1ce43ac89df0df2 0x2f3c34b89f9169a 0x227c24284930ba2 0x229c2dc85ad0716)) (q (w 0x1a022e0c663114a 0x66c30e882506ae 0x155459b88910c96 0x17dc2f88287050a) (w 0x147c21b84410fba 0x2f3c4fc89df12ea 0x2bd24d4c663114e 0x2eec5d54adb8926)))))) (q (q (q (q (q (w 0x17f42e08adb0716 0x25f45b045c1914e 0x16e45cbc89715eb 0x2eee5e581e4976f) (w 0x12940c3838d1771 0x2c942658461024e 0x40c5dd889f079e 0x2d0428f8845086e)) (q (w 0x1f443a2873913be 0xa1459b4bb9969a 0x2edc5dc4bd3850e 0x2f045df809c9773) (w 0x19ac333888f113e 0xe2c25c84b51772 0x228c5e68bb715b6 0x130c45388950b82))) (q (q (w 0x174438b45c19132 0x25d456385ad113e 0x2d3439c87590df2 0x17445e7869713f2) (w 0x1c5e33185ad113e 0x1c5c5dccadb1755 0x229a38bc8a50bfa 0x15542844bb7976e)) (q (w 0x22444fc89750c96 0x223c30e838b0cd6 0x2edc5a88a0915b6 0x138c38b88a3179a) (w 0x130c2e084e109ca 0x229c44c8895114a 0x10ec21c82228987 0x1932111c5d10a3e)))) (q (q (q (w 0x14262b085e703ce 0x130a2e0c4e7170d 0x1c5e2e084bb082e 0x17f45d5859b1635) (w 0x2e1c2708717070e 0x170645285c1114e 0x19c436582290b4d 0x169e3c185a68e2f)) (q (w 0x28261ce85690a95 0x26a645385ad1351 0x19c4568c55515a1 0x25d44d4861f0c96) (w 0x10dc5a68a1313f2 0x26a65e789df0a3e 0xaf40f485a10369 0x1c7c32586710d96))) (q (q (w 0x88c231861f1642 0x10e44d4889f164a 0x25d4509851f0876 0x2f3c4fc8b4d13be) (w 0x229443188931136 0x130a111c5c11142 0x2d8425d8417095a 0x1b545d249a9912e)) (q (w 0x192c327846303d2 0x1f044f18975098e 0x118c26347c18f76 0x166c3c187470e36) (w 0x10e43e086710e2e 0x175421b841b0876 0x1c5a20dc61f0ba2 0x1dcc3c3856306fe))))) (q (q (q (q (w 0x8a40f482bd0d6e 0x19c4365864b0c9e 0x1d4c3aa8a1312ea 0x26a430f841b0a3e) (w 0x229443188931136 0x17442ea85c11142 0x282426142238446 0x16b42ff852d113a)) (q (w 0x229c2fe84bb082e 0x130c1c38baa8837 0x12ec20d8417114e 0x2d3456388970bfa) (w 0x228411184e709c2 0xe1c31e441b8b82 0x16b45d5867f0d0a 0x17542e8889d113e))) (q (q (w 0x13a445388250836 0x228411184e109ce 0x88e20b85fd0b82 0x282220dc38512ed) (w 0x33423445638a56 0xee41da85f08b83 0x17dc1df85f28bff 0x1d1e2b183348c7b)) (q (w 0x70c234872d0ec1 0x25fc2e084c688d3 0x10845e2841e8b83 0x6d41a388908f83) (w 0x149c20c853f0aba 0x1c7c39f87610b82 0x189c31284390706 0x277c33886770a3e)))) (q (q (q (w 0x1f4457687451426 0xec42ea89f9169a 0x1d1c19a88a7113a 0x224c44d85810b5a) (w 0x10662cd88a310c6 0xe2c33885b9114d 0x15762cd84850912 0x2d7c2e0c4ad1001)) (q (w 0x10e43c9855d0e7f 0x132c28f80cd0876 0x1f443a28a1313be 0x17441e78b25169a) (w 0x224c44d8419113e 0x147c21b8bba8833 0x2d343e8874513be 0x8c00e80b88abb))) (q (q (w 0xea422085530fba 0x10043a98a310a3e 0x163c3a283e3080e 0x175444e852b1796) (w 0x11b423d838b0aba 0x228c4528419013a 0x15765c388a10446 0x10dc3a3c3c30be1)) (q (w 0x17543e889df0a3e 0x228c2ae8563113a 0x88c5c388a10832 0x12245d9455d914a) (w 0x10dc21d84390f26 0x277c265851f019a 0x2d343e889750e8a 0x17441e78b2513f2))))))))) (q (q (q (q (q (q (q (q (w 0x226c20c855d113e 0x228411188a51126 0x14ac4b74223970e 0x88e11188968833) (w 0x18a22aec52b0b1d 0x1842314c651057e 0x192a4d4c63308da 0x170426146298c52)) (q (w 0x225c11184e716be 0x116a111c4170976 0xe242f885f317a6 0x192c2aa8bab070e) (w 0x1a1433f861d05a2 0x25d45e344c3914a 0x50c26e45c193f2 0x1b543b885c09637))) (q (q (w 0x192c5e1864e8b83 0x85a3b8c6d50ee2 0x14842c8822b06c6 0x137423083eb0c02) (w 0x2d04422814309b6 0x8943394b618be6 0xadc0da85a50bca 0x1c7c3b085250c06)) (q (w 0x2c84284864b0abe 0x27e44ba8a530c3e 0x2e0435d8b4d1426 0xaf4112834a856f) (w 0x2c8433987c906e6 0x51c51842bd8c3e 0x1c6c3a684f28697 0x1426230861089e7)))) (q (q (q (w 0x180c30080cf08cd 0x1dc43d58a570e9b 0x1dc650a873d0c3e 0x1f2623b85630139) (w 0x1c7c3b887610a49 0x135c1ef897c8ec3 0x16bc1ef858e8ee3 0x18041c58521174b)) (q (w 0x20043b8846108d6 0x2ece3d58a5716be 0x28c41d48af90aa1 0x135c26d83eb028e) (w 0x1f7422a85f4976f 0x211410b81930456 0x137402a8143029a 0xe2c2d783df0b2a))) (q (q (w 0x192c2aa8bb708d6 0x20943b083b11766 0x226c27884ef0c3e 0x1f2445184e11126) (w 0x172c45085d1113e 0x1d8644c85d5113a 0x2ece2d68bd51539 0x2ecc45384ed0ec1)) (q (w 0x2274450889f0f92 0x22942ea85cb0ba2 0x225c27082231132 0x2edc2d78a668ec3) (w 0x52c5184a6796c2 0xea426b84dd08f2 0xf24533852d0a96 0x10ec2aa83b3083e))))) (q (q (q (q (w 0x187c2e0864b0762 0x294c449889b0bfa 0x1f4439c89f912ea 0x1292533c53b0bb6) (w 0x12e41d48b61820a 0xe241f081471462 0x2cac26b84db070a 0x299c45184770f92)) (q (w 0x225c27088a5082e 0x13bc3b082231132 0x299e278882509da 0x108c20f804107ad) (w 0x1d3429e852307af 0x2854395873d0a3a 0x187c325855b0e36 0x25d452988931136))) (q (q (w 0x13bc3e8873913f2 0x101c05c455b89da 0xe345b088008e57 0x28c428e841f031e) (w 0x50c02b8147108a 0x11dc26b84db0792 0x1cf6278882509c2 0x10ec21f855b0b81)) (q (w 0x13b427788931136 0x156c44e45c18c3e 0x1cf445188a514ce 0x225c3b087d10e72) (w 0x17922adc2231132 0x1c6c2ce870b057a 0x22843ad855f056e 0x187c32585c10ab6)))) (q (q (q (w 0x13bc276873d1146 0x218c449889b09e2 0x225c1118899114a 0x284c4fc89751302) (w 0x1aec3e88739169a 0x13ca15bc7611702 0x160c31083cd0f5e 0x282444e85230c02)) (q (w 0x1184235838b0762 0x16e444f852d1656 0x226c261859b0b5a 0x138445284171126) (w 0x27e44ba8a53112e 0x229c3b08b4d158e 0x17f41118899056e 0x17941b98890857b))) (q (q (w 0x1ebc27983ff079b 0x226c4c1864b0abe 0x1aec4fc89751126 0x1c8c3e044c39702) (w 0x224413981b50aae 0x157c3d784f307f2 0x166c2f085e50ac2 0x226c26186231406)) (q (w 0x1ce427088631126 0x1f4421f8b810d76 0x2eac2cd83cc87f3 0x10fc1fc848514e2) (w 0x22942fe82bd1142 0x1aec4fc897509c2 0xadc45387611702 0x4145ad42b78446)))))) (q (q (q (q (q (w 0x129415eca69021a 0x107c1fcc38d079b 0x136c1e480570a3a 0xadc451847709ae) (w 0x13843b087d10e72 0xade1118899112e 0x17444508bb3113d 0xffc26044c38b96)) (q (w 0xffe2ab85e10bce 0x2242260c6b70ee5 0x284c4c1867506de 0x220c53d44f3969a) (w 0x17064c1855b9682 0x2d922adc55b0c9d 0x1eb450986cb1682 0x1f24451861f0ab6))) (q (q (w 0x175444e85d1113e 0x274a2adc8991142 0x130c5088569077a 0x227c3e4855b114e) (w 0x22942ea85d1113a 0x2dea261c8a11132 0x136c1f080dd057a 0x2e22adcb2b09ae)) (q (w 0x47458f8411009e 0x151c252897d057a 0x2d7c400855b165a 0x142a2adc4770f92) (w 0x1dc4311cae90296 0x2d7c15e880107d6 0x2741c283871632 0x184430a855b0646)))) (q (q (q (w 0x187430f88a308ee 0x147c21b866d09e6 0x1ec2279c7d113be 0x2ef44be455b89fa) (w 0x2d7c40085c10c3a 0x11043ee84f3114e 0x130c3e889df0a3e 0x229420b8b871142)) (q (w 0x88c44c8897056e 0x10641c3809c8447 0xe741e1897a856f 0xe1c31144c3813a) (w 0x11dc04e83eb070a 0x1706116821689e7 0x2ba2311cb491089 0x21c0c3470b8296))) (q (q (w 0x20943ee80ff0286 0x2d7c0cd81a11002 0x153238dc891108a 0x1a12391c5530772) (w 0x16410c43298652 0x55c311473d8462 0x26b454e4623829a 0x106c5e0474d8b5a)) (q (w 0x106e2d68a9d0c12 0x14ac2ae840312ed 0x223c1b18b888ec3 0x88c45188910cca) (w 0x2741db83cc8ee3 0x223a3b9c669113e 0x135c02b87730c46 0x88c3b8847709b6))))) (q (q (q (q (w 0xe043144623912e 0x1adc3c387a712a6 0x194411381e7057e 0x1aec4ba85e70eb6) (w 0x147c4e687570eaa 0x156c45342278aae 0xf0c4e943818cbe 0x188a3b8c3bd0eaf)) (q (w 0x228c32c88a70ab6 0x17fc1e6455b8446 0x142c0a68ae90b16 0x13cc1c2838712de) (w 0x229c32d889f013a 0x1cfc50843cd88ee 0x26ca1e6c3cd0bff 0x53457483c907f2))) (q (q (w 0xe1c4b7850b0a42 0x27426184f3070a 0x2294453865b113e 0x156c1e685ff08ee) (w 0x88c3118381111e 0x25d43144381912e 0xffc38f878f0f4a 0x155c11384e509c6)) (q (w 0x2274450843f079b 0x27426183b10ee2 0x226443188931136 0xfe6451889f114e) (w 0x218c44d8b51044d 0x223c33386630d22 0x10fc32e88a70cd6 0x22845b88335113a)))) (q (q (q (w 0x1a4444b83f90836 0x229c333889f114a 0x223c33188a30cba 0x88c1c088990cd6) (w 0xa843094335882e 0x15c42da8b370c6a 0x14ac1ce897b12ee 0xf3444e44c3870a)) (q (w 0x10fc19a83b10986 0x226c1fc841b1142 0x229420b88631126 0x19ac44788970d22) (w 0x197445386631146 0xe0444c8667113e 0x2efc1c543358446 0x16b404e8bc108da))) (q (q (w 0x89c44e43b18ee2 0x218c44d8b71079b 0x1384451889f114a 0x130c1e643f99142) (w 0x2294431889b07f2 0x227c1d888a109c2 0x228421f88a3114e 0x223c34884170762)) (q (w 0x227c32e88a70cd6 0x226433188a30cce 0xcd444b82230702 0x41407e8a308447) (w 0xe0607280e2866b 0xec626e80df0901 0x1ee21e6c3c30b85 0x11fa1fcc27505f2))))))) (q (q (q (q (q (q (w 0xdd220dc3ef0012 0x18944fa82f904ea 0x130e33b86750c4e 0x16642c7820d0b89) (w 0x156e2d185e089cb 0xe2a2b8c6651301 0x2e622e1c4fb09ee 0x17fe2c78599081e)) (q (w 0xf24300866f0b05 0x50c26d84dd08c2 0x77a311c4f1104a 0x16e433f46298056) (w 0x11841e484a28e3f 0x152a251c4db09ba 0x17c2314c54d0c52 0x163a39fc5af08aa))) (q (q (w 0x15cc1c547738b5e 0x12ac253838a8f1f 0x1ec602a82168f4b 0x16de2c785990b6e) (w 0x1f062a583b70f79 0x1f2625984b10715 0x135a199c3330f61 0x292434243b18762)) (q (w 0x16cc1c547b18b6a 0x16624a9c6851107 0xcce26e87b10666 0x2ce23d8c14709b5) (w 0x294c30049ad87be 0x15542a549b393f2 0x28262aa8542939b 0x16d4533c3590d09)))) (q (q (q (w 0x29c6115828894d3 0x2cde1ab8359166d 0x88a59cc4631715 0x10dc2fb42238b52) (w 0x2d465088ae69693 0x135a5adc2850bf5 0x2b9a5b2c40f080a 0x2d943d24b7189f2)) (q (w 0x10241c54b6588ee 0x2e2621f8ba896f7 0x2d963d28b6516e1 0x2b9a5b8c5bb0d01) (w 0x11c4508838b0b72 0x184458786129717 0x2e6606286b2961f 0x258a5d4c5210b2d))) (q (q (w 0xf6c4fb852f0ee6 0x2ede2d7838a9767 0xf4a5ddc3a30a95 0x2eec44b4045808a) (w 0x10b41db83ae87a7 0x2ef62468994875f 0x12cc25883db0715 0x2efe11882168963)) (q (w 0x10c439ac7351121 0x22c0428a309783 0x285439483d49787 0x181c15d862a87ab) (w 0x170c26e47298c02 0x27dc1ed8af4978b 0x225c5e3c223112a 0x192c2ee86709797))))) (q (q (q (q (w 0x16cc5d545dd8c3e 0x229c5b38bcd8716 0x260450989750bba 0x147c3a887530eaa) (w 0x198c45283bd15fa 0x2f2c21b88a11146 0x2f022eec8990b52 0x20043a9c97d07b6)) (q (w 0x147c21b889716be 0x2f3c4ef8223112a 0x22642ee88a312c6 0x2d9e5d98af48bbb) (w 0x147c40084370ea5 0x22545e789df16be 0x2bd23a9c8a30446 0x2d9e5b38bb38896))) (q (q (w 0x1d4e11188950ea6 0x16645e0c0510861 0x1d4c44c4bcb87d2 0x1e622eec5dd112e) (w 0x1efc23087510a42 0xef457e8ba70a3e 0x1f1c1d189f7086e 0x187c32c8223112a)) (q (w 0x22541f288a51146 0x12345e647538446 0x1e661de8afd132a 0x14bc1cb8a110665) (w 0x1e641f289f7085a 0x88c44a8753114e 0x1d4e2498bbc8667 0x17742d48333112d)))) (q (q (q (w 0x1d4c4be89788667 0x22541f289f70896 0x2d9c4c047998446 0x196430f86710f76) (w 0x163c2cd85ad114e 0x16a445287990a5e 0x22542ee83e51146 0xcce44b83330446)) (q (w 0x2ed22eec3db0ee5 0x100c5c184611406 0xfcc0ef8389080a 0xf0c02980230f7e) (w 0x16a445289f70866 0x7bc451889f0cc2 0x14b45dd83a30aa6 0x226411188950666))) (q (q (w 0x1efc2298b6a87e7 0xfcc1df85a90746 0x2254199852d1776 0x42c59a43f38446) (w 0xe2c51881df08d6 0xf0c1ec83e70046 0x7bc1d189f70866 0x187c56d88a68ee7)) (q (w 0x112c4ba838b0c96 0x147c3df87550bd2 0xfcc3b98437077e 0xe8c5dd85530aaa) (w 0x14b445185a9114a 0xfce11188950666 0x135a2f4c61f0d95 0xfcc44b4773884e)))))) (q (q (q (q (q (w 0x1e661df87be87e7 0x1b5400d87250725 0x111c22286210a82 0x22843e687c70aae) (w 0x227411188931136 0x2f421c9c9f915da 0xf2402984c7057a 0x2daa15ec42d0866)) (q (w 0xf244228431011e 0x7942cd85831682 0x173c15e86d5872e 0x225428f8393113a) (w 0x26043a885230446 0x2d3456387d10eb2 0x1984452889d0b9e 0x25f2392c8a31132))) (q (q (w 0x200421687cd87b2 0xe4c36a897996be 0x148c11188950a3e 0x2d3456389810ea2) (w 0x1984452889d0b9e 0x147a1c9c8a30e4a 0x1d441c986d5886e 0x198444e85cf1302)) (q (w 0xfcc44f88971146 0x1412199c5a90666 0x9d435b4393870e 0xf24218427384e6) (w 0x118423d89c71786 0x9d615e8397013a 0x28c404e84750715 0x22921d3c3a70732)))) (q (q (q (w 0xd8c5c643f38b52 0x1c962018afa8b53 0x12b43a48b030f7d 0x10dc4008b27057a) (w 0xe8c5a5851f16be 0x191c4508223112a 0x25ec3cc8bc6914b 0x88c44a83a30a56)) (q (w 0x147c21b82bc8f33 0x26043e887510eb2 0x227c52388a49407 0x229c323865d0f32) (w 0x25e23ccc33307e6 0x26043a886d58daa 0xadc44f8a470cb6 0xe8c3cc889908ee))) (q (q (w 0x229c1f986470666 0xade44b8223112a 0x178c11281e704f1 0x227c3e5859d06de) (w 0x1f7439082750dd6 0x10dc2248445088e 0x1eac3ac851f0ca2 0x1f4431287510f16)) (q (w 0x226c32e87c71302 0x258c11188951126 0x896450889d0aae 0xe1c279834b0a15) (w 0x26545bb84df070a 0x9d623b83e5013a 0x196c308861d0f8d 0x11dc13a889f0646))))) (q (q (q (q (w 0x88c44a82251132 0xadc19983f3114e 0xf0c3df4225912e 0xe8c295897b04eb) (w 0xe8c3338a0284f3 0x2cfa15bc223112a 0x1d5437c897514f6 0x43c36a888d0eba)) (q (w 0x226423b8b3501de 0x9e444f8a47056e 0xccc1f986470746 0x1ec2087c223112a) (w 0x21140c5882509fa 0x9e65e1808f08fa 0x185415bc0dd09b5 0x43e08788968697))) (q (q (w 0x26043d58a7b0ca1 0x2dd42d4888f0cd6 0x228444e855712c6 0xe345b9822689e7) (w 0xc8c4d3858107ca 0x1d6c30e86110a42 0x1d443aa896512ea 0x22842fe88631136)) (q (w 0x10c2113c89d12c6 0x20043ee82790f9a 0x147c5af84370892 0x11dc33688a1044e) (w 0x88c44a84f31132 0x1f443ac84ca844f 0x43c113889684f3 0x43e19983f3044a)))) (q (q (q (w 0x1842112c3e90861 0x25c2113c46d0c5e 0x10142f844f387b6 0x142e225856713ee) (w 0x1b561ed8b950139 0x2a12375c3db0859 0x11c430847558896 0x1dc456d838a8f33)) (q (w 0x8c2a947c78b5a 0x2a2c21947cb9462 0x2d0a3e6c3a313ee 0x11ec04dc09b1786) (w 0x26741ee8335166a 0xcd61c483a313ee 0x11dc3a282bd1131 0x173c4b78b4d093a))) (q (q (w 0x196c19a889d0646 0xe2436a84b9113e 0x88c44a8333070a 0x2bd445383f30c8e) (w 0x88c44a810f1766 0xe141c484b4857b 0x1b562cd85f4866b 0x2b2215ec2bd112d)) (q (w 0x10143ed4863872e 0x11d43e584328fb7 0x17745e5838b074e 0xaaa04ec09d0a56) (w 0x1f6c0f243a7858a 0x1f2e30e861488eb 0x16e419189a90715 0x16b404e81e48fb7)))))))) (q (q (q (q (q (q (q (w 0x11ec07e84a4813b 0x792447c4331786 0x27444783a30fb6 0x20043ee889708a6) (w 0x22543238b5f16ba 0x16b431e409d8446 0x113c39a84328fb7 0x223c1cb8896911f)) (q (w 0x43c1f982bd013a 0x2761998223112a 0x1a0c30c832d09b5 0x184a087c63308e2) (w 0x156402242bd851a 0x2b5c56386bb0b0a 0x226c2918b4d1702 0x291c32c82231126))) (q (q (w 0x11644f88a10b3a 0x188a196c47309b5 0x173c5a68ac70f36 0xf9444f86590a46) (w 0x13c4412814309ba 0x274273889909c2 0x1ec2199c223112a 0x123424143f388fa)) (q (w 0x37c06b8b3488e7 0x9d613a854a8c33 0x2eaa311c61d0c09 0x77a3d8c3890b72) (w 0xe6c219488f83d6 0x17842aa83d28737 0x291c2ce89810f16 0x225c1d1897887a7)))) (q (q (q (w 0x225404e84e71132 0xf4a44dc8a70446 0xe2c3a9889f0a5a 0x2d743ee844d08a2) (w 0x27427388990a3a 0x228c32c8223112a 0xf4e450889b114e 0x226c44e83331719)) (q (w 0x112199c8a71146 0xf4c1c5889d0ea6 0xccc229844d08a2 0x88c44a8b5d0fba) (w 0x139c44c84ef09da 0x116451809d114e 0xcce226897d112d 0xf9c51883a5112d))) (q (q (w 0xfcc04d84310866 0x22642788825008a 0x27427088a709ce 0x1f72022c223112a) (w 0x22545af88010666 0x1165ae80450446 0x61a04dc44d172d 0x7cc59b4333827e)) (q (w 0x101c34280bd0172 0xe5c254838b080a 0x1cd42188433112e 0x20942708b5f1002) (w 0x2254022809d09d2 0x225444c809b0446 0x155c2f340458446 0x1160228b6a8137))))) (q (q (q (q (w 0x28c21e9c44d12f9 0x1c6c26e80f907ce 0xdac0ca8143030e 0x20042d48b751122) (w 0x114111889516be 0x225439a809d09c2 0x1163d788250446 0x2b2204ec9e90641)) (q (w 0x88e1c283b70ee2 0x19fa276c6ab1121 0x1ce43be44ef95fa 0x11627680448b53) (w 0x2caa276c6bf0641 0x17c238dc38b091a 0x1cd62dc867f0ca6 0x1ebe1e181f50afd))) (q (q (w 0x1f76313862513e9 0x1efa412c12d0991 0xd0445448958a56 0x227609f88669137) (w 0x277244fc6151175 0x137a450c5cb0b9a 0x229623c84a50856 0x166217dc2fb1179)) (q (w 0x21e43dc48a78a56 0x25c621988ae90f3 0x2c141d284d50869 0xe94246899c92f3) (w 0x171c5754995960a 0x22760a0889c934f 0x227e30e861f113d 0x2b7a4f4c65f1151)))) (q (q (q (w 0x114c2184a038cb6 0x9a43584a31810a 0x19ac58e4a7b84c6 0x4c409a86b2950b) (w 0x289622a8a248263 0x219a545c3db12e5 0x25c256bc00d0016 0x211a4b8c5cb1142)) (q (w 0x22344018369031e 0x22c41c2897d0bb2 0x211c0ca88aa95bf 0x2bd60c987de95d7) (w 0x2774581c091108e 0x8c12d888e93bb 0x2284581888c84b7 0x96c2fc88b90b9a))) (q (q (w 0x10cc45a8551115e 0xf0c56f88af077a 0x27744ce425b876e 0x2b7c45783b7070e) (w 0x96e12d85d7111a 0x124c24a848d0695 0x11ec59a434b9592 0x12d625c84b501fa)) (q (w 0x12d41a5c3890695 0x22344ee8432896b 0x22dc2e888af0ba6 0x22860038ad6911f) (w 0x22324e6c5211399 0x175c2c889dd84ae 0x17dc2b388b50a5e 0x1e944584ac98be2)))))) (q (q (q (q (q (w 0x2b264478ac90b5e 0x2b5e401819f1155 0x223c2d788b112fa 0xa5c1a088aa95bf) (w 0x180430184650572 0x1e0436b86ed0a4a 0x1b2c28f83fd0e2e 0x284c4ef84e70ce2)) (q (w 0x1eac3d687b314ae 0x1a44346861f0c96 0x176c44785810d2a 0x14ec2f885551176) (w 0x2b2445e8adf03ca 0x17644ee429784b6 0x100c2168595115e 0xa5c45f87c70f62))) (q (q (w 0x223c5648adf0bee 0xda40c88846852f 0x17dc14188ab0fbe 0x22aa0c8c5d9111a) (w 0x166c33983611136 0x192c3d68a130322 0x2234348868d0c3e 0x1ec20c8c5550bb2)) (q (w 0x1542365c7c71422 0x159c38bc5f904b2 0x22fc0c887168f5b 0x22343d688bd0d96) (w 0x22bc2ea85d9116a 0x22ec14b88b3162e 0x18420c8c88f04b6 0x17da14bc495091a)))) (q (q (q (w 0x1234308825d0b16 0x10cc1ed838b092a 0x223c0c8825b085a 0x175c44685d5115e) (w 0x1764446425d916a 0x17dc50f88af04aa 0xa5c1c585af0bba 0x64412e852b0aa6)) (q (w 0x2bd20c8c88f04b6 0x22bc2e6888d0122 0x10cc4b888470b96 0x64445c85cb115e) (w 0x9560ca88468323 0x1764446836915d5 0x97653a87de84b7 0x96c457819108a6))) (q (q (w 0x1b2e1b4888c8323 0x6460c888b90b9a 0x2baa38bc52b052d 0x123423f41918322) (w 0x1ece1d188b08f5b 0x22d2447c2c50d05 0x226e45b85cf0f66 0x16bc2ca82570bed)) (q (w 0x175c45c888d0896 0x1ecc1ed88b50b92 0x63c401444b8322 0x112e22588b112fa) (w 0xe8c45a85d70d95 0x112c42388b10322 0x185e15186168897 0x6460c8844b1135))))) (q (q (q (q (w 0x6460c8825b115d 0x36a12dc59b1691 0x7cc59740db891a 0x5f2225c0b9017a) (w 0x2e6a365c17901a2 0xe2a3d9c55d0a56 0x18c4309489b8786 0x1e543a148b58542)) (q (w 0x25c611985f68f2b 0xe2a4eec40f03c9 0x2b6a1ccc9fd0732 0x2aec2c1899d0b36) (w 0xb7437986f714e6 0xe9458280ef0042 0x65c40f81471476 0xf2434986950526))) (q (q (w 0x217c17a84d507ce 0xf644be8a9f0f4a 0x144451989b9133e 0x1bce54c8ab90a46) (w 0x1bcc424814d1505 0x267c1ec897d153e 0x1bce2888a331372 0x2c143da80ef110d)) (q (w 0x37430e8a3b10ca 0x217430d8611051a 0x2a6429d83230de6 0x217c17a84d507ce) (w 0xf644be8a9f0f4a 0x144451989b9133e 0x194435786148de7 0x26742968555092a)))) (q (q (q (w 0x2be401085530aa2 0x18641d180ef1476 0xbd43798857166a 0x1e944be885f153e) (w 0x2a641ec83e709aa 0x26e44cf8a330d1e 0x2bf43b942f58a22 0x11ac5bc4651894a)) (q (w 0x1abe51989b90716 0xbd451d81111545 0xf9c57e84db01ae 0x11ac4cf86510d5e) (w 0x11444dc8a330716 0x2612328c99f089a 0x1abe42f852314e6 0x1bce4dc8b790715))) (q (q (w 0x2aba37bc4d71371 0x842174773868a 0x1dca443c3a5160a 0x374424861b1472) (w 0x160409389b902b2 0x270c5488a028ee7 0x28ec0ad8849068a 0x16042ce83230ee6)) (q (w 0x49c51a89b90d1e 0xc8430e87068ee7 0x3744248615068a 0x14bc0fd81af02b2) (w 0x2ae42ff859515e2 0x207c26f81270ee6 0x1bdc27085c3081e 0x218437989731566))))))) (q (q (q (q (q (w 0x26e4349868f154e 0x1944443885b13ee 0x28cc5808a33133e 0x10c22ffc651133e) (w 0x1a3e328899f010a 0x1bce1d2808b085d 0x17d237bc4df1371 0x93c29f82610aaa)) (q (w 0x186c4ff898b1472 0x80c4e183230e0a 0x17d651a86950b02 0x18744c387bb150d) (w 0x14bc0fd86150642 0x17d455c85b70b2a 0x135c249838b081e 0x51c424881f068a))) (q (q (w 0x1bdc093815901ba 0x2445538ab310c2 0x10c41c6839700de 0x1a4c23c85ff085a) (w 0x19444cf89f71372 0x1a3c51d41599466 0x267c51986f302b2 0x22c21941598ca2)) (q (w 0x1b422545b7874a 0x11d434181e50476 0x134c0a387a5092a 0xe2c2548a990746) (w 0x28ec1ec8433072e 0xf9c51986510b6e 0x1b64cf89b902b2 0x2a0a23aca1109b5)))) (q (q (q (w 0x12a454f84db0b86 0xe5c03683d90716 0x16dc51d84790866 0x267c0ac83e70ca2) (w 0x2c22036c9b91466 0x6fc32245f587b2 0x154429681df0c2a 0xf342fa45ff8a96)) (q (w 0x12941ec80d71532 0x28ec23c806d0856 0xf9c51986510b6e 0xf364cf89b902b2) (w 0xdac10c867d066d 0x29141e182850be2 0x42c1e6847509b6 0x24425280d701b2))) (q (q (w 0x28ec23c806d0856 0x2a643288a330b6e 0x267c4dc815907ce 0x136c27e8a8280db) (w 0xf364dc815905ea 0x28cc08581111475 0x17d60cf80268857 0x2a7c21583cd1545)) (q (w 0x5641f384a5095a 0x28cc4cf83971372 0x1a3e2158aa2879b 0x11e4379c5b71475) (w 0xf9c3288a33079a 0xf360ac899f1372 0x28cc25282f50d1d 0x1a3e4cf89b907ce))))) (q (q (q (w 0x162410183651565 0x155c29f8767158e 0x14ec19189a91472 0x28cc55c86930d2a) (w 0x1a4c1d188568d27 0x129c17a885f1546 0xe9451d8ab71092 0x11ac26d868f071a)) (q (w 0x28cc1e6838b1422 0xf9c1ec8a990792 0x216c4cf89b902b2 0x1abc42e42f580da) (w 0x11e406e861b0f4a 0x217425386ae879b 0x28ec1c583cd162a 0xe941cb8a350646))) (q (q (w 0xf64519838d0746 0xbd44cf89b907ce 0x2a6455c806d10b6 0x186c42e43cd82b2) (w 0x1e9406c885f149a 0xc8c3798479094a 0xf243288a330a76 0x267c4dc83e707b2)) (w 0x216c0ac8a991572 0xf3417a886100da 0xd1f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(19,778304),(34,11677712430),(54,1085454381346447390),(77,911162559004888583535002779696),(78,12802589859298276622362),(109,119861130453143),(135,76473524226179594905624763),(152,122407096840658888262115334),(172,909813995878998046),(174,981886983952629915),(175,117661569892447),(200,12214722614),(209,80273610948643),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(225,194621209362531),(239,819750800968704134),(240,1035927981531660455),(241,1035923583082487942),(242,9150670557827942711496),(259,10994736881380184383498),(267,837765199746654346),(268,1053937981860438154),(269,1053944579064422538),(273,9335137988667957174473),(274,1058460275534053515),(275,1121529913046393045),(298,100066161860662),(301,132502963200081),(302,12214992950),(313,123616834470152191827386402),(314,1117024664487215302),(315,95667176218673),(316,316949526353262681728720912410),(331,16309305557),(332,282280554095039643588122443794),(333,11289920815357093109778),(341,837769598330101906),(342,1089973376620331187),(343,1089971177462849682),(344,1089973376486105234),(345,1089973376620322962),(347,990912328639078547),(350,134156727894067),(378,1139497576874893342),(381,9150404751430072582169),(401,15705358563),(404,1139540462862295195),(406,990912328840200339),(409,716158662482223246),(410,16644751565),(421,73450877577196302165917843),(448,63475173277808086433841299),(449,14794739153262386675778),(457,995415378108162204),(458,1468229558448218118),(460,76473081472792229632860314),(461,936862535436583047),(467,851282596369686674),(471,1035945575999725770),(472,8929215044004330766538),(486,896303196996886558),(488,2028466290842674116885172300431366),(489,968388832742547601),(490,2150183031385254387290908018622474),(491,55501962291568291390370549320192196678),(505,1094495670428213395),(508,96718677800186443045756969),(511,275381985895248969211676247904023964546144418740633666),(524,76171477315286115515269330),(525,65894353330339971014951115),(533,824245603361964127),(549,7674741834561635860620),(563,1522266157712302098),(564,4206317070399232958482),(569,133055538421906),(570,1139531116342476954),(584,1139531666299707580),(593,503678055741792582904572271426138526277730),(600,1121525513724715161),(602,5030639291295390740032915196395667),(608,13318999609771288756258),(609,284378990019264943986674732126636339133730541925793826),(626,76171182131347189529133243),(630,15975429839976319500314),(631,139104597410001),(633,1058459725644046478),(643,138553297944732),(644,134156727894099),(645,9187564043225576104141),(651,11474370236197785387046),(658,194620672491619),(659,194621209395299),(660,1067481768574460076),(662,16242262243),(663,16242229475),(664,837771247731761298),(665,13577348635934796931113),(684,111225898279995991999176777),(685,911162559152462536124746301517),(686,1094504467595583690),(689,8966203116541158547657),(690,13282196222757367775272),(696,15237587128865694400571),(723,14610325769466728251436),(724,2974031),(725,13429788193594314162220),(731,968388282986668167),(736,851282595832750218),(737,121510733349021),(750,1085496717980852429),(756,114852675792889122835365948),(762,778265),(767,2810231494007469054518471606748564240708518022),(779,9003105606938620502163),(780,1040449725315375251),(785,13651694063531701452850),(788,8560329705972183711912),(789,13724936103172250435636),(798,132506990485680),(808,114909569491039),(839,711648462630543390),(843,1945625415956414558),(854,14351864145614343323654),(856,14315123789751604543522),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(860,3449143),(861,3481969),(862,3514655),(863,3547451),(864,21270183513565901537836806884918157372),(865,3186967),(867,3318039),(868,3186971),(869,990895282651816076),(870,3547423),(871,14499591230488700059682),(872,14647165183078376472610),(873,14794739135668052885538),(874,1085495067505197165),(875,3187043),(876,716152614697943104),(877,3186987),(879,3383599),(880,2973999),(882,1364661064025620574),(883,2744623),(884,3547439),(885,1058460275534569670),(886,3186995),(887,11326598117525976858630),(888,3121521),(890,14228750535),(892,3547447),(895,1121528814205984976),(896,3416379),(900,114856697196610189892747324),(901,8966104026352293486731),(902,80273610948709),(905,3547457),(906,316949526353262661935095496726),(907,133606435250389),(908,3187015),(909,8634067138824441004232),(910,3252597),(911,1139544862318362829),(912,15052993570294320398402),(913,127008761258150),(914,14832722120),(915,3318091),(916,7545972485668694533214476157222994),(917,7674768884196946591880),(918,3318099),(920,3023183),(922,9335174030110165172429),(923,3481935),(924,3514703),(926,1067481768171782315),(927,1085496718383489169),(928,711649014735487006),(929,13356005721448725102666),(930,3416411),(931,132506990543049),(933,851278747542053002),(934,76473524293741835720483018),(935,1035908187906162790),(937,129207314849999),(938,132505379938511),(939,1139543212648169673),(940,3514715),(941,1693419988130340967),(943,1089951383434608754),(944,73450951463264434129682638),(946,1932114615195107408),(948,1616854393935183942),(949,316949526353262664134387187738),(952,139104396075209),(954,3383659),(955,11437445227251558137903),(957,20272958265725159303583896166506029098),(964,1080944184179867760),(966,1116976274834137143),(967,1121528814004502732),(968,1661898639432073310),(969,282280555201983913344918634514),(970,896342341883292443312474710090),(972,1099011914909573333),(973,3416435),(974,2474741208495294084009736333312074),(977,702641815480746012),(978,16711868620),(980,1116972981198831736),(982,119861130453138),(983,136355549880497),(984,9335169527061703000269),(985,76171292834334579537576138),(987,1053922586415644778),(988,11806479192865622130736),(990,8560329705974331457736),(991,9150666051479267770566),(992,1044962122311319758),(995,139104396075212),(996,16711778457),(997,133604757094517),(998,70730683825120790760251596),(999,1139544861982810325),(1000,1927611017446932574),(1001,69822329082286605218234503),(1005,1139543212648112304),(1006,20771641895413477735266988153133924386),(1023,684627416971264024),(1037,9150422825756194070571),(1041,810746350761476242),(1042,856691382891383663476418764829),(1057,1085489020191482032),(1073,70730204196260227071967433),(1074,1693419988129865753),(1075,819735405792378934),(1076,837749804301860922),(1078,3023159),(1079,927821796849270862),(1081,117659825176744),(1083,981864992377716826),(1084,2596457951153531364650481936171056),(1085,2596457951153642117195610324598832),(1087,7342534367140935344304050072412187),(1089,1139541013624946888),(1092,76473708761179823231574216),(1093,1134987379708313724),(1095,1139544860908757171),(1098,74962367014719950362837190),(1101,15638102220),(1102,6715331001493094449206),(1103,63475320946320323218677814),(1104,819754099772031030),(1106,66196621656182437750923407),(1107,1094503917571096746),(1114,1121529913046163637),(1193,9335110968169972957372),(1194,12322920481182758551622),(1195,1504264403250921542),(1196,126457662546031),(1197,1612349146718330947),(1198,1612349146718330915),(1199,14228791499),(1200,113813011112078),(1201,131956831797359),(1202,3383655),(1203,131951999451201),(1204,126454441230401),(1205,128657491705979),(1206,136350046027841),(1207,9298276039463033012434),(1208,1085497266528559277),(1209,932357836364963985),(1210,3449209),(1211,8707921672962785788108),(1212,66196621656182987506696327),(1213,1094503917638443206),(1214,14430077081),(1215,1558314196654440474),(1216,1860057023036375134),(1217,38690127778221452690178104),(1219,3383611),(1220,131951059927105),(1221,3481959),(1222,15680227915243555700774),(1223,38690127778218153752641592),(1224,38690127778221452891578462),(1225,14362591297),(1226,968387729405624455),(1227,14362542145),(1228,128653061865537),(1229,133605831188693),(1230,116562125701262),(1231,13825720415),(1232,128652524994625),(1233,116562259992721),(1234,129758144512043),(1235,111225898334040836727767088),(1236,1139544311555875029),(1237,91277958128501720202207274),(1238,1139539913509396685),(1239,2596428236965737314730351614279694),(1240,8855139778499468304443),(1241,316949526574718196101484888146),(1242,131956831281259),(1243,14631485535),(1244,14631026783),(1245,91277958146518317734944782),(1246,1094477525801844870),(1247,11437526296992653131814),(1248,133605831123122),(1250,132506722082992),(1251,563010432668418122),(1252,279805884750263087619675389990),(1253,8892366588004559020166),(1254,127006881423459),(1255,139104596893867),(1256,11843359167465380003882),(1257,1139543212648366288),(1258,14161682635),(1259,1139547611231568050),(1260,851266649557827642),(1261,117657543196806),(1262,74962293182699961126068424),(1263,3514721),(1264,707150362641645626),(1265,3383643),(1266,2892123),(1267,1135026965348048954),(1268,837769594638655542),(1269,12483305530),(1270,14630789210),(1271,2596457951153457577688481755783197),(1272,80273610948672),(1273,6862904954082770862138),(1274,20771479616325677961960456857401491490),(1275,1040449725382910154),(1276,1891582220427968606),(1277,128452869835063674763034666),(1279,3481903),(1280,5866753749205350662239),(1281,114852675792884724251983932),(1282,3383607),(1283,11585361489697134043162),(1284,13208918155969268596774),(1285,316949526353262657536512016398),(1286,15975375790182915948558),(1287,136353804632121),(1288,139103053766856),(1289,3416445),(1290,14315123807345938333762),(1291,1080977170870689822),(1292,11474424285991188971562),(1293,1139547611231699122),(1294,316949526353262681728720977946),(1295,1094504467595583658),(1296,3383631),(1297,1121524414682103910),(1298,1139543210634641553),(1299,2031745),(1300,1035941174596984862),(1301,1053955573106466846),(1302,1134992872366907451),(1303,113261375512640),(1304,1085481323206942859),(1305,14362591327),(1306,126454441230431),(1307,8929278060856559296542),(1309,711649014735487071),(1310,8080597228530393317516),(1311,596757225119548087985425981574),(1312,132505111175335),(1313,131957099716711),(1314,16174882992),(1315,131957100232815),(1316,129206173802669),(1317,1135039063399211180),(1318,37783396492999086157127754),(1319,1040445877024571527),(1320,623993417178057513059625566343),(1321,3449203),(1322,792727552393306248),(1324,9298244509318241452204),(1325,136351858475181),(1326,14362574913),(1327,16616688732438838669006218255830958086),(1328,8043712748681001910337),(1329,14362476609),(1330,14630912090),(1331,1139540462862180509),(1332,1139539913106366621),(1333,1135043461982617789),(1334,2028404384168011861222355525255174),(1335,13873000952519625441336),(1336,797232803033186448),(1337,9298275992726473170974),(1339,91277958146518317667762190),(1340,1117021357562339383),(1341,117269494144196338226946082),(1342,113260167282753),(1343,13825704014),(1344,14631419999),(1346,104575551798932479471476767),(1348,129758144315491),(1349,1058459725644292241),(1350,108202919603130169624551471),(1351,927810247950049339),(1353,129207784136843),(1354,129207784038539),(1355,1139543212648317098),(1356,129206240657503),(1357,139104060407925),(1358,1139544862318485724),(1360,711635265403674654),(1362,111830139837875022511693879),(1363,1139531116342493384),(1364,14362984543),(1365,136355885498548),(1366,10604478494),(1368,10603446289),(1370,139102986403957),(1373,3481963),(1374,134156726853683),(1375,139104060407989),(1376,94905178363249321801343002),(1377,896305464738883709021490470959),(1378,2474726351099091641508165759352858),(1379,3416427),(1381,139102986403949),(1382,15975429839976319565866),(1383,14362476569),(1384,132505110683753),(1385,126458467762271),(1386,1139545411738575036),(1387,12215058486),(1388,1058466323049865370),(1389,16980476117),(1390,1080943079768596527),(1392,16443343048),(1393,1116927895785627673),(1394,1062960574143217728),(1395,1139547611231781084),(1396,1094495120404332698),(1397,12215107638),(1398,3449191),(1399,1040449725315760270),(1400,114363102093451),(1401,968390482010407111),(1403,702630265642000443),(1405,14832730312),(1406,1810641),(1407,126457663250566),(1411,10670833718),(1412,986403780806901914),(1413,2064513),(1414,117661570228358),(1415,9003105606939157643476),(1416,1139539913039519898),(1417,133597307232307),(1419,1058466322915647686),(1420,118211594494102),(1421,990912328102043805),(1423,120410617782426),(1424,316950433490470860305229135928),(1425,1053937981860438159),(1426,316949526242582217286463668303),(1428,1139544860908822701),(1430,9298244509318241820880),(1431,109412682498185),(1432,1121528813870252208),(1433,1085495067773632685),(1434,1040449725517127830),(1436,2332724719933924086383570313297926),(1437,936862535235395729),(1438,911162559004888583535338201129),(1442,134156727500883),(1443,1035925232752582790),(1446,1873567821918486622),(1447,134156726722611),(1448,9335174031210750632136),(1449,1715941834960519262),(1450,316950433490448339558178996316),(1451,6789090952341408063623),(1452,124524082349806706056069180),(1453,8892393620597372199057),(1455,11677319193),(1456,968389381894381703),(1457,8043618171440365387911),(1458,1139547611231641815),(1460,8966176068551625236614),(1462,76171514199766513923891408),(1463,316949526353262663584027328538),(1464,1139544862318100653),(1469,121510263660744),(1470,111225898279995991998980144),(1471,1040449725516660871),(1472,1909596618937450590),(1473,74961333870937287085834423),(1474,1855553421529808976),(1475,4722915984152900370511),(1476,911162559152462536124947824719),(1477,76473745663681217957617864),(1479,316950433490448339557239455804),(1480,1139544860908806301),(1481,2596450519885927884200488290566175),(1484,122406174359336165880971270),(1486,1121523315976364201),(1487,1121529913046130869),(1488,2271899778577775247328590166507564),(1489,2271899778577775247328590166507581),(1490,1085496717980950733),(1492,1062978718233084003),(1493,9335169527061367455956),(1494,3039579),(1495,66498742345067553988214924),(1496,968389378673074311),(1499,1085497818096500936),(1500,1139547061408858332),(1501,1044962122311327951),(1503,1067455377946534026),(1504,936862535503929483),(1506,986399382491603098),(1508,139103053611165),(1509,1058470171206344843),(1511,15790989451076980949083)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2c25a83c30bfd 0x10ac06c82750a5a 0x24423c84a50f4a 0x28cc2db84331476) (w 0x28d21a5c9b9133e 0xbd41e6834b0d1e 0x2a641ec83e700da 0x26e44cf865102b2)) (q (w 0x5660d0802680db 0x1f6217ac2c9055d 0x1b6288806d02b2 0x116a0acc6e9049d) (w 0x3640d8434b8802 0x13742478b7a879b 0xb24155442b89be 0x10ca25ac61b0c22))) (q (q (w 0x2bfc252451193aa 0x186a328c4790bff 0xb2430d468f88ee 0x29b2349c4770c22) (w 0xaac30d46958442 0x2c22349c4770d26 0xda403646af963e 0x43408488768de7)) (q (w 0x154c0f781de8def 0x29844ce47058a96 0xe8c0368b35091a 0x203a383c9b71502) (w 0x1c1c0818773833e 0x1c1e4db806d004e 0x10cc200897d0ee5 0x221e0138a61086a)))) (q (q (q (w 0x272c0f284050861 0x9bc28c89c8930b 0x29844c289250aae 0x25f425484af1252) (w 0xe5c1d2838d039a 0xd9c45980270ee6 0x26dc540806d110e 0x1c1c56986f31132)) (q (w 0x1466101824c874b 0x1aba1d2c50d0749 0x1c1e23c86f39632 0x163a443c4ad0b85) (w 0x161a4c2c599177e 0x684007499f8dc2 0x25c0478093136f 0x67c40549b980da))) (q (q (w 0x27260c2806c9387 0x1f9a4e5c3c30aa1 0x9c04389d58342 0x27524fec50f00da) (w 0xe9423c886f0102 0x143c036802711fe 0x23fc1d286f313fa 0x1f9a4e4c9c90a1e)) (q (w 0x21bc4058081033a 0x272401081090206 0x2726287806d11fe 0x25c047819d001d) (w 0x275603689c90126 0x23c4ea8109159d 0x1ffa4eac06d1392 0x154a4fec80d0212))))) (q (q (q (q (w 0x28044fe4a338746 0x272404b809313aa 0x26e401349d580da 0x229453149b99392) (w 0xe944dc8151004e 0x275403689c9011e 0x1e8e0cd87a2914b 0x143c3d1897914f9)) (q (w 0xe940c381550286 0x297403688a5004e 0x1b40c38143004e 0x2032013c8a5074a) (w 0x1b407f89798bea 0x10c41da842a9373 0xf9c0aa842b886a 0xf9c4dc89da87cf))) (q (q (w 0x22941d2806d1552 0x17d44fe49b9804e 0xf9e08683e70206 0x40c1f385f51015) (w 0xe9403680271372 0x25e2013c8a50a1e 0x5440c3810901f2 0xe9403688a5004e)) (q (w 0x1b61d18704804f 0xe960e781c914d9 0x1a0c340840f0a09 0x17d636d86b087cf) (w 0x932302c79b0c09 0xa4c16d46db8dd2 0x2bbc2888b34914b 0x281416d45118746)))) (q (q (q (w 0x9457f49798e1e 0x942a949b9894a 0xe7435749c98046 0xef443146af894a) (w 0x13f426e4863870a 0x10dc2f249d58286 0x240894a018b36 0x11c423a41138006)) (q (w 0x124423a4a358716 0xc72248c38709ea 0x2eda51cc28f0686 0x15cc2f84a3b948a) (w 0x133c3d28b0e94af 0xcbc19285990d06 0x133e31686110c26 0x226e298889b0cad))) (q (q (w 0x184c30880e1099e 0xcac15544cf8c5a 0x1a0420182c50b2e 0x133a195c5b30cfe) (w 0x1844070832b052e 0x1712195c62d0c26 0xc2c0de81f10bf2 0xe2c4af83c30cae)) (q (w 0x22d42c885990f92 0x384195889b065e 0xc2e14b86130c22 0x133e2c884050b31) (w 0x76c2a983a9096d 0xaac0e081af042e 0xeaa2cbc0e1065e 0x84c5e58705093a)))))) (q (q (q (q (q (w 0x4942cb489b8006 0x7c01482c70a62 0x85c0d781db0aa6 0x38419782ab0382) (w 0x102c2d7857b1136 0xcbc15581bf070a 0x15ea2cbc0e1099e 0x95c12f85f70aa6)) (q (w 0x10045878217093a 0x165c2c783df07c6 0x14c40df81c10cae 0xe14267832f0556) (w 0x184c30880e10616 0x1fc3ec430b852e 0x1c43f3457b80ea 0x20aa2cbc57b109e))) (q (q (w 0x65446c489b832e 0x64c3f14a5d909e 0x112530c84b0327 0x16c42c847778eee) (w 0x29d621f842094c7 0xd0453ecacd0d2d 0x1fc4254a818cbe 0x1c3af4a8391b2)) (q (w 0x1c4344a878016 0x120a548c00d0016 0x1d0254cc4d1091e 0x2a7e00680070016) (w 0x1c005800d13e1 0x53c0a989f09547 0x20ac0cc87e2829f 0x2aa639183aa8333)))) (q (q (q (w 0x1532557c52b0aa5 0x123c23f4ab38a56 0x190456a8642956f 0x110422489068c83) (w 0x139c274883e9573 0x15f61e1857c9593 0x70a566c5ad0be5 0x107a3b1c6b70ec6)) (q (w 0x11ec2ff4acf879e 0x20c4278892a95a7 0x18b43404ac99592 0x2b7e0298ae895ab) (w 0xdd257ac61d1689 0x8c454f497992f2 0x1024508850495f3 0x137224cc4991792))) (q (q (w 0x2c061f58aff8296 0x117a581c5cd0bcd 0x184a22ec45d070a 0x178a22fc2cd0586) (w 0x175c1378b058aae 0x152c1da8a409613 0x2a7a2a5c5770a9a 0x1ac258ac285050e)) (q (w 0x126434247198e32 0x159c2f944998d02 0x2ac655887d8963b 0xd645564b2788ae) (w 0x2c9e2dd8b270932 0x1a02412c66b1049 0x181a1a7c63b069e 0x67c4254b2b94a6))))) (q (q (q (q (w 0x67c3fd4b378ff6 0x16e43d288508ff7 0x1a241ab8aac967f 0x2ab25a0c653167e) (w 0x15cc54f8b411792 0x2cfc2f84aad8aea 0x2ac25a0caad15fa 0x2cfc2f94ab1962a)) (q (w 0x19fa556caad1562 0x2ab459f8ab18c76 0xf3c2654aad9682 0x2d0622b838a967f) (w 0x3845a1c7a50f59 0x2d162c584050c26 0x287c2ae80590e95 0x2d2610185848e97))) (q (q (w 0x215a5a5c4e710a5 0x216c50b85c9166a 0xf0c1db897a96bb 0x255e39b895696cf) (w 0xf2433585131702 0x16cc4d6855d10a6 0x1c5c42f896f0d42 0x133c30d8b691092)) (q (w 0x244c24b6b8a56 0x2dce0ea81d30556 0x2dd640f833902f5 0x2a7c2b58b730a99) (w 0x16643d9823116d2 0x207a5b9c52b0aba 0x27bc11e823b02f6 0x218432e859b0b8a)))) (q (q (q (w 0x8242bf862893df 0xe8c4284b77837a 0x12ec5b583ee96f3 0x2dae5bc884f071a) (w 0x2d745b586af10a5 0x1c8c2b583ab10b6 0x2a7c10b81d30a9a 0x2d7602c8b790a56)) (q (w 0xfbc342838912dd 0xee41d586af0ec2 0x6f411682090c52 0xa9c06e80d916ba) (w 0x14ac00280e10546 0xee602c858d16f2 0x1d045aec3a910a1 0x26f21dcc0590772))) (q (q (w 0xee602c83b916ba 0x11fe1d5800508fd 0x2d761d4847b0e81 0x2dae1c583df08fd) (w 0xe844bb847d0e81 0x27045ae8b6b070a 0x163402c83b90c36 0x1d021dccb790a56)) (q (w 0x106e20d847d07d6 0x9dc21286e704a1 0x2a5402680bb0af6 0xadc3a04b7b8792) (w 0x74c4228b7b07de 0x216c50b8a9f03d6 0xb242d685b50cf2 0x106c308861b12de))))))) (q (q (q (q (q (q (w 0xeec391815f038a 0xe1c1da839d0742 0x16445bc884f071a 0x57e29583b9099e) (w 0x37406c86af0755 0x298c2bf42b7800a 0xea452887bd037a 0x18dc31982b70e82)) (q (w 0x2de41f584710c22 0x57c1c589c10b22 0xade29583b9099e 0x21241b082a50c51) (w 0x2a7c531857f13de 0xe2c4e0899b0b22 0x218434c852b099e 0x13ac5ba43a190be))) (q (q (w 0x26043dd86710ce6 0x15340e988450bb2 0xe840de85c50ad6 0x18dc24d86990cba) (w 0x26a430888610c3a 0x13402b83ab08da 0x214c1f785130006 0x57c1c5899b056e)) (q (w 0xee42c884cf0b36 0x2de4427852b0792 0x18dc5b9415f90be 0x270423689a90c22) (w 0x25ba15bc52b0712 0xadc1c585b3093a 0x15745bc80030756 0x25ba1d0c52b02be)))) (q (q (q (w 0xea45ae82b71106 0x21440af855d0a56 0x98405d415f8742 0xade129824d0b2e) (w 0x108c22185f910b5 0x176405d87d90af6 0xee632f8b808743 0x57c1ddc39d10a1)) (q (w 0x15742b78af882bf 0xe2c5b587bd099e 0x2de42958b5d076e 0x15ee0af86310c5e) (w 0xac0e98b69042d 0x14ac54f856f0a9a 0xa9c3a0467982be 0x194c2a686290056))) (q (q (w 0x133c33c81bd0412 0x57c318862f0716 0x15ec1dd852b0c36 0x18445ae88508777) (w 0x287a1ddc52b0776 0x2e7454f85b5139e 0x18b41958613053a 0x2d14308457b8a56)) (q (w 0x83c2c8859907d6 0x19e6295815f0776 0x133c33c862f0de9 0xa745ce8a9f041e) (w 0x19e6295815f0776 0xaac5b484cf0de9 0xc295862f0c62 0x19e40af83bb0012))))) (q (q (q (q (w 0x57c29586790616 0xe8437382b68cf3 0x292c42281eb03da 0x8c4109804b153e) (w 0x71450b884f03f6 0xe2c1ce841a856f 0xc5bc8599099e 0x19e44e0861b0776)) (q (w 0x9c15b43a18a56 0x157454a8b79071a 0x2a7c2b7854d00b2 0x15ec1dd83a1041e) (w 0x57c33c86130c62 0x29141c542b78a56 0x7ac51d82b68837 0x157454f856f0a9a))) (q (q (w 0x18c41d08059041e 0xeec33c86131382 0xe2a0afc52b02be 0x1eca15bc5af0ad2) (w 0x18d415b857f070a 0x184c4e086310743 0x15743828a9f053a 0xc02c8213041e)) (q (w 0x25ec295855303de 0x76c3a043bb82be 0x1844309821701c2 0x85a33cc631116a) (w 0x384150874103b6 0xe8237ac6110c26 0x2a7c33c86f50c6e 0x154c0f782310b1a)))) (q (q (q (w 0xeec0af897b0a56 0x7641af82168743 0x213c3aa8a4e8b1b 0x9342e685d910b6) (w 0x31c14d86ed14f6 0x1ba437c82df05b6 0x212c178864d0f6a 0x272418788551082)) (q (w 0x17f44228705042e 0x7ec0e2897b0aaa 0x218434c861d056a 0x18dc2c6884710be) (w 0x70433c86f50c6a 0x14ac0af85530776 0x1bb623d88508b1b 0x25bc2c681db0e82))) (q (q (w 0x19e437a86370c6a 0x57c29585530382 0x1f4c3a0458d8776 0x191237ac0e10cf3) (w 0x1bd430989c10ca6 0x2a7c336820d0776 0x14ac2a981ef0b1a 0x1c1237ac15f12f6)) (q (w 0x154c33c8005054e 0x19e4376861a8cf3 0x2a7c10683bb0412 0x14ac2a981ef0b1a) (w 0x17da376c15f12f6 0x11242f347b3964e 0x9c412686df0f16 0x1d044e480bb0fb2)))))) (q (q (q (q (q (w 0x1a842e683bf078e 0x1ecc42d857f0dda 0x1bd4430862d10be 0x211433c86130c36) (w 0x8ac1178209041a 0xeec1d0858d153e 0x7bc0e2855503f6 0x57c4bd852b0aa6)) (q (w 0x15ec2d682748413 0x14ac104859102be 0x7641b082aa841b 0x9c44d741d98382) (w 0xfa405d87d90b2e 0x25ec2aa8679152a 0x16640af8553038a 0x14ac10485910b36))) (q (q (w 0x17d2117c8450b9a 0xfc10382eb05e6 0x1be4126825105b6 0x9c42f187970dd2) (w 0x1c144e480bb0fb2 0x8bc18782a5108e 0xa340ec88450b9a 0xefc1e386450c26)) (q (w 0x210442f857f070e 0x7142aa858110aa 0x57c4bd855303de 0x218442d869b0b36) (w 0x8f411b821d0382 0x164410684cf0b8a 0x21420ecc52b0412 0x7642b6838b044e)))) (q (q (q (w 0x824267815f12f6 0x11b442841d98a56 0xadc54f86370c22 0x154c0f781d914c6) (w 0x8242c8815f12f6 0xa8c4e041d98a56 0x7bc53182b7153e 0x16440af897b0aa6)) (q (w 0x8360ec852b0412 0x89e1c3862f1129 0x89c4b7856d0715 0xa8c3088a9f0b6a) (w 0x25ec2a981ef01c2 0x824267859102be 0x76610681d90a56 0x89e54f85b50c89))) (q (q (w 0x89c0e086350b89 0x184c4e0838b0ada 0x1644267820d03b2 0x25ec2a981ef0412) (w 0x58a0afc52b02be 0xf9421841d980ae 0x1a74351895083df 0x148c4c68b808413)) (q (w 0x4b413c420d8cc2 0x183407082b0844f 0x1e2c2f0422f8592 0x195c24a8a3a84f3) (w 0xd9c42442b794b2 0x6843ec43a186be 0x19c4be43bb832a 0x15b62d98684877f))))) (q (q (q (q (w 0x15ee200840b0b29 0x2b822c6c5d31375 0x2bf424c86830816 0x3fc4334597877a) (w 0x8dc29445b581f2 0x36e24f80da8a53 0x29822f0c0df1531 0x4042da43bb8776)) (q (w 0x16d631987ce8203 0x269a2fac5151509 0x34411460d8d36 0x18de32f8a388c5f) (w 0x17a2227c44f14ad 0x1a6c50145e98d32 0x15662e485588cf3 0x112111c3bd0445))) (q (q (w 0x172c53a46ed804e 0x1ef63348b488deb 0x1e4a3e7c6a11611 0x1a9c5c4479386f6) (w 0xf561bc83d48fa7 0x2c823ecc6a11321 0x144c3bd48238d32 0x21163538b868ef7)) (q (w 0x27d245ac6671649 0x13d4087498d8a6e 0x13d629b87dc821f 0x8321d2c1a50749) (w 0x19ac113420d8b9e 0xffe2e483fe844f 0x28a251c6610945 0x1562050c0a10006)))) (q (q (q (w 0x143c37a40a38d4e 0x1bd62e987bc8ab3 0x208a3dec5d10fa5 0x17443bd47d38cb2) (w 0x1f7628788448ef7 0x2a02411c5131169 0x1a841ff48458d3e 0x2704322861287ff)) (q (w 0x860108bb08c8b 0x10aa45ac00316c5 0x10041f7499187ca 0x1534391857e934f) (w 0x1b3c37d82fc935f 0x24f42ab89508d9f 0x163c02c82168df7 0x8ac10b493d8b22))) (q (q (w 0x26ee50f855d00b2 0x1712260c4c10ac9 0x1ea22b2c591099e 0x1716003800b001a) (w 0x2b924e7caa90aa5 0x13324f7c3c9079e 0xf3c2c449f5879e 0x1ece2dd87b29407)) (q (w 0x2dc21e3c3c70071 0x6ca320c5bb0c82 0x285e003800b001a 0x183251cc14d09b9) (w 0x2bea306c6790de2 0x17a2378c4a5076e 0x28ee34c865916a6 0x292e2648af50ce9)))))))) (q (q (q (q (q (q (q (w 0x1f444c087590f76 0x19745c74a518cba 0xb7614982dc94af 0xc061808305142d) (w 0xeac4e7854b03bd 0x73450643ab8e0a 0x273e08689fc8a97 0x1c005800d0ffd)) (q (w 0x29865948682941b 0x3400580070f6d 0x3400381ae94c7 0x175c2e9893694eb) (w 0x93437086f49503 0x80c4cf858c8dc3 0x195a4cfc5d30cd2 0x174c5624a858c5a))) (q (q (w 0xc8254cc6690406 0x19844664aa98cd2 0x4dc40f4ac58cca 0x17445674ae5825a) (w 0x2bd6351851e959f 0x1082543c00d150d 0x1a5a373c24f0dce 0x2be60e686db8db6)) (q (w 0x1bca584c4530bf1 0x1a6c1dc4b2188ee 0x93401f86948773 0x187455e469584a2) (w 0x2bb432689bf0a82 0x93255ec9750d72 0xa441704b2583f6 0x18ec5134b27818a)))) (q (q (q (w 0x19c281463b9616 0x274a594c17702e6 0x1a0a31fc63f0eaa 0x243c4178b4589fa) (w 0x9dc4724b49923a 0x73449b427795ba 0x2b76128858d116e 0x2d764a287b911c5)) (q (w 0x2d8e2ec85d31209 0xa2a43cc69f10f1 0x241554b6983e2 0x2e40f9828a96d7) (w 0x2742654b73817a 0x8dc05e4b758cd6 0x13840bc423d847a 0x2dee312879296f3))) (q (q (w 0xaf22adc4450ab5 0x189c3b142bd8c3a 0x192433947638c3e 0x1740b945e38bc6) (w 0x293e0458a4e8c93 0x21ee32d85c710f5 0x195a099c1330d59 0x1b442d34b878ace)) (q (w 0x13b627686968b4f 0x1b462d783db0b29 0x236a2d8c5b110e5 0x2e261b488739326) (w 0x292e50987451495 0x2f2207ac0f50d59 0x2e362dd86850c7a 0x2842537c61d14dd))))) (q (q (q (q (w 0x13a44124b8f8c7a 0x18ae244862a972b 0x2e5e06e80d302ed 0x2e5c25a4b9b8566) (w 0x2e6c341860b045e 0x182e09d8b6e845f 0x1a0a560c6651581 0xf3c47f4b978c5a)) (q (w 0x2e9e33289189737 0x2e1c15b84951665 0x244c48b8a23163a 0x2cce5c4836a856f) (w 0x26140aa8a950855 0x3e41994b8787ca 0x23c21883e913b6 0x20343f48453149e))) (q (q (w 0x66c0cf81a1105e 0x245c48a891311fe 0x17342e985d70bb2 0x80c29349db912e) (w 0x4c00c82530a8a 0x29ec36b86c301ee 0xb7c452828f0522 0x2462293c1cd05b6)) (q (w 0x139c33b4bb18fa6 0x2e1c2fb890f0b36 0x2e1e463865f08a6 0x11840a189c7121d) (w 0x261425a81870792 0xc002808701fe 0x2e242958b870756 0x9844c087bb1762)))) (q (q (q (w 0x9b43f4826f122e 0x244c0cd882f101a 0x2bb41a0819f0a4e 0x1a5c37486f913f2) (w 0x247432f88790d3e 0x2444438817f004e 0x2ccc48d8a0f13b6 0x22c45c4889711b6)) (q (w 0x114c5cd40ff918e 0x166c02185f7027a 0x1b240e186f50b12 0xa4c1488a7b0dae) (w 0x80c42286371552 0x66c29380ff122a 0x9b40cf89170fd2 0x2bb4563826104de))) (q (q (w 0x21e437486f90d7e 0x276c34b89f9169a 0x22c44388911141e 0x1a7c32f8b89112e) (w 0x247446388db0682 0x3fe0138b3302fe 0x243c41783e51635 0x4f627084e709e2)) (q (w 0x20343f4873f0f91 0x2454511819f0342 0x17342e985d7122e 0xdcc29343ab912e) (w 0x17c41c68a0889e3 0x1652364c4530866 0x9bc12681fb0962 0x1fa404786c9122e)))))) (q (q (q (q (q (w 0x166c0cf81a1101a 0x1ba41a0813d0cee 0x2bb44c087bb0d2e 0x4f634f865f13f2) (w 0x1be41488b270ed5 0x1f453644b18d2e 0xbb4174820103fa 0x1ba443c824d04a2)) (q (w 0xd040e684b10d2e 0x67c278865f0d3e 0x2444477813d11fe 0x1ba40e6817f10e2) (w 0x27e457686970df2 0x4f634f865f1226 0x23fc2a185551611 0x1fa4356807d002a))) (q (q (w 0x9b453d803d122e 0x2aa4129826104de 0x2454101824d0c6e 0x1afc57684b1027a) (w 0x73434b89f90dd2 0x21c448888ef1226 0x561a0869f0cbe 0x203404784f30f91)) (q (w 0xf60d087e9033e 0x1f242d784550dfd 0x139c1eb413d922e 0x130439783b30a3e) (w 0x17942d285a30d6e 0xba409e843f0bce 0x21c4488887905da 0x277c39c853b0c8e)))) (q (q (q (w 0x197c4c0878b0fa2 0x16c209ec5810d3e 0xadc58e8309060e 0x4f4130826f122e) (w 0x67c406803d11fe 0x5429d81a10fd2 0xb5c126403d923a 0x197c34b86e910f2)) (q (w 0x1bd209ec8450d3e 0x1b5c58e81c30b36 0x9841378a7b122e 0x211431b8293027a) (w 0x2b1c01e89150406 0x244434b8b4d0d7e 0x14ec34f865f10e2 0x1f1200ac91d002a))) (q (q (w 0xeac00a403d8eca 0x22c4463802701fe 0x2ccc46d8b89112e 0x2914207838a802b) (w 0x286416d40ff8bee 0xbcc0e382da827b 0x4be0978132856f 0x3d2099cb670715)) (q (w 0x80c53e40f381e6 0x1b5c29240f58ba6 0x149c1ba42f38d62 0x1be45768307833e) (w 0x1a5c4fc87130dd2 0x149a184c5d70d56 0x259412683ab833e 0x175c38786df140a))))) (q (q (q (q (w 0x24444388195039a 0x18f45888a348983 0x245c41785ad0286 0xdd4130826f0336) (w 0xc6c4df44f18d56 0x13c438784c1140a 0x199448a890f1232 0x214418486690cd6)) (q (w 0x244448d8a0f032a 0x73446d802710e2 0x1aac18343099162 0xa3407a43078bae) (w 0x13061958a1b122a 0x195c2aa85410a42 0x27e457681cd0c5a 0x245a293c8b10bae))) (q (q (w 0x9841378555159a 0x4c00c82510a86 0x8040fe81b50d66 0x3d418e82e1122a) (w 0xba429389190526 0x2bb418382e705da 0x1c0438986e90df2 0x65434b89f90962)) (q (w 0x21c448888ef169a 0x7342eb86ab004e 0x15cc56640199162 0x98413789171716) (w 0x15541738a84860f 0x2bb4387854109e2 0xc1c12686e30dbe 0xa3418d861510e6)))) (q (q (q (w 0x243c45881cd0bae 0xcac290862d0cd6 0x199448c8669122a 0x5446d83090032) (w 0xc1e4638b89112e 0x16b4566857316a1 0x149e130826f122e 0x12cc3e485b316a1)) (q (w 0x149c4bc82ef101a 0x24544878919060e 0x64334866b0cca 0x22c446381cd0612) (w 0x1aac00a8b89112e 0x1d2c4e0401991b6 0x17dc31e87550932 0x23fc2d6852b1376))) (q (q (w 0x174c2ec8917122a 0x545c488970b9a 0x24542d68a1e860f 0x4c12981fb0406) (w 0x245c0da86c701ee 0x9bc1348263051e 0x67c1ba89bf05be 0x12c438986e90df2)) (q (w 0x24441838697032a 0x225c45888c710e2 0x1aac01380151712 0x1be412286968613) (w 0xa4c4528979027a 0x22c446383091232 0x1aac0138b89112e 0x13c42c48914827b))))))) (q (q (q (q (q (q (w 0x10c36b890f0386 0xa3c52f8a7b0276 0x98c121831d0642 0x2b1c389885106ea) (w 0x2d3434b81950e02 0x244447785fd060e 0x9c00a88c710e2 0x71c0e589130d56)) (q (w 0x9165c488971162 0x91c12589d106e9 0x92e1218374848f 0x1a5c3808713063a) (w 0x24641498247169a 0x22c4463813d048a 0x1aac0138b89112e 0x1b0c07b413d9226))) (q (q (w 0xb7c4328a7b0026 0x28144ba824d04a6 0x13c438787110dbe 0x184c439861d02fe) (w 0xa3414782910636 0x225c45888711222 0x243c34880151712 0x19a448a852b0cd6)) (q (w 0x4f433289191226 0x236c00c891b141e 0x13c44c94247918e 0x22c412389be851f) (w 0x2464147870f140a 0x2454335890f0cca 0x6448d813d0cd2 0x225c00a88db141e)))) (q (q (q (w 0x1e62123c8c71712 0x714391838b0c66 0x246429589ad048e 0x19ac3328915121e) (w 0x246c507813d0cd2 0x244c46d8015118e 0x2c7448b413d8032 0x9342cd826104de)) (q (w 0x14ac48a82030b0a 0x2b1c37484c10a42 0x91e4898b4d0d2e 0x1f2448a85b3143d) (w 0xc7440680f503f6 0x91438082ef05ae 0xc1c12388b1169a 0x5401386ab1226))) (q (q (w 0x9164638b89112e 0x1bfc27786390ea9 0x176448b88ff0b5a 0x181a123c9130b9a) (w 0x1494147c6030c56 0x1ac435b86d70f4e 0xb6a148c2ed05d2 0xc740fe82910496)) (q (w 0x1c043cd87130df2 0x24541238b4d0d2e 0x91448c829301ea 0x22c446388711222) (w 0x543368b89112e 0x91632386ab004e 0x2464125c52b0655 0x9143348665122a))))) (q (q (q (q (w 0x231c00c8913027a 0xeaa00cc8db002a 0x4c1348a5f00ee 0xb7c1888253049a) (w 0x1ba437c8aed137e 0x175c0e6869713f2 0x932009c33d0d56 0x1de4df831106e2)) (q (w 0x14ac3098a6f0a99 0x16ac137858c827b 0x16242c283fb0082 0xc4452f813d122a) (w 0x1adc3c388ef051a 0xcec438833d1222 0x1c8c5e4822e8083 0xce4355852b027a))) (q (q (w 0x231c00c833f105e 0x54507891b11b6 0x2dbc0218b98827b 0x4f448a82030b12) (w 0x1b5c0e180410e2a 0x72c0e381b50d62 0x1be44ba8077038a 0x1a5c4fc8ac70dd2)) (q (w 0x1aac2fe8307169a 0x4c489833b067a 0x236c00c891b141e 0x225c00a866d004e) (w 0x21c446388b11712 0x18fa020c8ef1222 0x1a0427f8bc90ad2 0x245447f85ad0d0a)))) (q (q (q (w 0x17342e985d9122e 0x1acc100860a80ef 0x181c31080c908ce 0x1cb45a6879b0c06) (w 0x3140cf80f68193 0x14941018b6f025e 0x1ac436386d70192 0x229415b81cb036a)) (q (w 0x1dc34b87150df2 0x244c02089190526 0x21c448888ef0026 0x545c488971162) (w 0xcf419c86ab004e 0x6419f882f0676 0x283c48d88db118e 0x1f3c43689be8027))) (q (q (w 0x145c4df4041839a 0x244c2958723038a 0x245c1c5826f0082 0x18cc2cd85ad0b66) (w 0x246427e86830d0a 0xc4c18b8915121e 0x1a44334866b0cca 0x225c458891b0026)) (q (w 0x20bc19c80151712 0x236c4638019067e 0x14043e489968027 0xdbc4524041972e) (w 0x1a5c37c80411232 0x1aac01385d7039a 0x1de19f882f0672 0x3162e982471229)))))) (q (q (q (q (q (w 0xb6c1b685190521 0x2b2a064c293067a 0x10c487858709fa 0x188c5a4413d8276) (w 0x4f43598139019a 0xa3c292820316de 0x1ac435b86d70f4e 0x3240e581c7036a)) (q (w 0x2b1c3cd86e90df2 0xa4c0628b4d0d2e 0x23bc03b80411232 0x9c33688711222) (w 0xcec19e83390d56 0x106323833f105e 0x19945a4862d1231 0xcfc00980410cd6))) (q (q (w 0x231c46d80190672 0x19b45c488971162 0x7f41264013802a 0x662d685f6802b) (w 0x292a020c49301fd 0x1de32f84e7026e 0x2142062c3670025 0x31442840c986ce)) (q (w 0x2a5402a842a818b 0x281c03b40ff8b32 0x93203bc65f026e 0x4f614c83a504d2) (w 0x70e11582370b29 0x17dc2fc85bd0f1d 0x91622a8b40845f 0x80c18e422f845e)))) (q (q (q (w 0xa4603280bc848f 0xa6616682cb0d01 0xc1e27083390d11 0x176433583cf1585) (w 0x236c0ca80c48613 0x236c0ca80c8818b 0x26d452189368193 0x196c32e89228623)) (q (w 0xc5e17888268627 0xa6a195c659124d 0x15ac584429b8dde 0x6a4065829a867b) (w 0x139c32e86748197 0xcae32e832a8537 0x57e515815f1451 0xcfe11d82331639))) (q (q (w 0xdb62e885c7120d 0x2ae43f3843f0fe1 0x24ac331894e874b 0x175c481432b8656) (w 0x139c52b43ab8bb2 0x15d414385f887f7 0xbec401442b88a6 0x2b8c40342fb8f1a)) (q (w 0x2c53a44678f1a 0x198c33389408963 0x13063c88b028967 0x13be2eb81cd1415) (w 0x13c62ec85cd120d 0x145e3fa82f10fbd 0x1f8a28cc26f16f9 0x1faa292c8d900ea))))) (q (q (q (q (w 0x116a293c7f709ce 0x2d2c43045438812 0x168e35687808ad3 0xdec478882311e9) (w 0x16f635588da8b63 0x20b2305c28d0ed5 0x24aa310c901025a 0x14d432546238cbe)) (q (w 0x7ac2f945358a72 0x19d41fe8ba28c57 0xa1414843fd8ce2 0x248c33089268523) (w 0x1940bc44b38966 0xc00281628c7f 0x1b0e22982908d6f 0x76231fc3590c7d))) (q (q (w 0x5d2363c4150d96 0x13de27b86c981d6 0x49236bc06f016d 0xd5c0bb46df81d2) (w 0x19ac31146ef81d2 0x1c4640d89428c47 0xcf2396c1eb017d 0x17405c433d850e)) (q (w 0x1b1e36381788e5f 0x20c239fc2930ed5 0x198442e474b8336 0x66c0d087d68ecb) (w 0x1e3629085448f0f 0x13223c7c43b0a3d 0x25123c8c4cb1672 0xc4e189892b0cce)))) (q (q (q (w 0x1e66482859d120d 0x20f23e2cafd02e9 0xbc44854317862e 0xbc42e247d7915e) (w 0x66c41345c59142 0xd641ab8a908fbf 0x98403780bc8fd3 0x20b614287f49037)) (q (w 0x20be1ae823902e9 0x219609c813b0d65 0x2e4a436c9d91055 0xa3415288c10406) (w 0x62c41542a58cce 0x21ce274882a90e3 0x27c243cc6651181 0x8ac25848978292))) (q (q (w 0x19a4531422b83ea 0x19a44a048b19522 0x181a47fcac511a2 0xce4342490f898a) (w 0x216433488489223 0x24560ef89ae9227 0x235248dc65f1199 0x24fa48ec6690cb6)) (q (w 0x21824a0c8cf0406 0x1cfa4bcc8590cb6 0x199442e473f8cca 0x188e31189e69327) (w 0x265e424866b10a5 0x26be332865f129d 0x26bc46a865911a1 0x100401a8458935f))))))))) (q (q (q (q (q (q (q (q (w 0x19e24dac0bd016e 0x67c47249bb8f76 0x19ac46849c1902e 0x63c40349d18cc6) (w 0x199449349db832a 0x1fea4f3c9d11192 0x19ac40247fb832a 0xd5c5514a05901e)) (q (w 0x1d963b28858940f 0x3b2504c667167d 0x1d43f54a0b81a6 0x15444654a0f9202) (w 0x24343cc86769433 0x246e48e891a9447 0x12da514c62f1435 0x12de54282970af2))) (q (q (w 0x25122bcc5ad1279 0x16a48dc91d1236 0xf1401c491d8806 0x28d61c484b89457) (w 0x263a521c2150b31 0xedc25c4a4b8aaa 0x155c4c74a57894a 0x29be1d1899c94db)) (q (w 0x1f744c0866f04f1 0x9e621f85570fb2 0xa601484a11619 0x2c0a0f4c1e90d9d) (w 0x9c62ab844904e2 0x28a015c02b03c5 0x1bf436983830b4a 0x263c312862705fa)))) (q (q (q (w 0x155c2ad87ab0eb6 0x1302051c9810f16 0x39409242fd8aae 0x11265d388c68707) (w 0x2d52251c5230945 0x19e449244c18b3a 0x19be0aa8b208ab7 0x2dc05e83c10071)) (q (w 0xf1e0fc83c68783 0x273a13bc24104ed 0xd543f446d38206 0x1d6e2898ace8dfb) (w 0x1dea3f4c50d1729 0x1a84582477b8cce 0x1e3e351878e918f 0x9c2123c669048d))) (q (q (w 0x70432042718d42 0x273e29b8ba08c83 0x3d23b1c1ab0ec5 0x14dc2d340f58cd2) (w 0x14662ec85188b4f 0x297a373c5d90dcd 0x1a741fd41a98352 0x1e46331879087f7)) (q (w 0xa9203bc50d00ed 0x1aa426142a58ba6 0x231e2e488c68987 0xa6a287c50f0f1d) (w 0x144c504429b8d3a 0x1d8e29c87628f1f 0x2b7228cc6a90a31 0x1a6c43d46a99502))))) (q (q (q (q (w 0x8be142822e90f7 0x2e321fdc50d07f5 0x144c3c8450d86b2 0x1de34e80768a27) (w 0x1082152c5150549 0x11cc01045158882 0x8c611884b08d3b 0x192a3c8c12d106d)) (q (w 0x1994402453d8a7a 0x19a44024a099032 0x19ac3f54a5f902a 0x175448347eb8fc2) (w 0x29b24acc9591272 0x2d3c41245c98b92 0x29b64c389e3063e 0x25ba53ac47709ad))) (q (q (w 0x17444814a7d9336 0x217c3ec88569523 0x264c4244a9590b6 0x2ae633288ce9327) (w 0x25364a6866511a5 0x2cda2b2c1af0ac9 0x7b40f149db93b6 0x2b0e0ce87e283db)) (q (w 0x2012562c36713b5 0xfea402c8c1033e 0xd9c42d4acb8c3e 0x259c4724acd832a) (w 0x7ec2908590959f 0x1674126854111c6 0x14cc0e4826b0b36 0x28c35d89ff1316)))) (q (q (q (w 0x23042ab865f0772 0x237c43588e111d6 0x111c27a40a391ae 0x25743ec88c70bce) (w 0x26043c5855712b6 0x215a0e4c9f915da 0xd9c43044f586ce 0x172417c81c90a67)) (q (w 0x28c137819509ea 0x72602282d5022a 0x6541d0865f0a65 0x258c02280a30392) (w 0x2b141af811505aa 0x2b3447240a386ca 0x19e2051c0a30393 0x199c46e43a189ce))) (q (q (w 0x20ac0a2889689eb 0x53e0a7884b0316 0x18fa112c0850449 0x2dcc01a85339792) (w 0x1b241c548978172 0x225c228844d1792 0xffa228c05d010a 0xe3c1e7851f09c6)) (q (w 0x236421f84230ab2 0x62c41584511506 0x1f8c1b389db1096 0x1d443c5873904e2) (w 0x237433589810fa2 0x235c46f88e11182 0xffe02289630cda 0x213c21f82fd10ad)))))) (q (q (q (q (q (w 0xeec40f899708a2 0x66c0ca836713b6 0x1144b183ff04de 0x1b26561880687ff) (w 0x238c130866905f9 0x14c1f589b5087e 0x17422884dd11b2 0x212c0c5882b09fa)) (q (w 0x23041b389db0776 0xffc022896311c2 0x10fc48982fc912f 0x114426e884f07d6) (w 0xeec42b881f09fa 0x66c0ca836713b6 0x28c1ff889704de 0xffe1af804512c6))) (q (q (w 0x2f2431f8a0702ed 0x5ca228c033006a 0xc0c006806506b2 0x394228812505fe) (w 0x212c07d818b1056 0x27c41b389db0776 0x21da44bc3ff0146 0x26124dac8690cd6)) (q (w 0xd9c3a049ff87ca 0x5dc1ab800c940f 0xcc01a8bc90c7e 0x207c07d838301ca) (w 0x281c1b389db0776 0x2b162ab898f05ce 0xfca566c367132d 0xd9c566899309fa)))) (q (q (q (w 0x2b345628856959b 0x6545038367103e 0x28c1ff88970336 0x1a1a1ffc35f12c6) (w 0x2dcc11980351792 0x10dc2cd80bd0172 0x1e2c02282fd118e 0x99c36746879302)) (q (w 0xafc30e868704d6 0x237c16a898f0fb2 0x1f8c08a855710d6 0x258c4c0878b04e2) (w 0x62c41588e1008a 0x20ac0a588dd0cd6 0xd9c4ed884b0316 0x99e4608049009e))) (q (q (w 0x5741c181ed05c9 0x35c06e836713b6 0xafe438884a84d7 0x9aa367c151028e) (w 0x2374335898f05ce 0x155c13389f10d9e 0x99e4b188e11182 0x2ee5a381ed0175)) (q (w 0x215c54a861d0d0d 0xd9c4ed83bb02ba 0x654022826f12c6 0x124051835f04ce) (w 0x207a135c3ff009e 0x9ac1b386878296 0xffc13381950336 0xf52135c35f0146))))) (q (q (q (q (w 0xf5626584c90912 0x1d0440f814710a5 0x13b4100820307aa 0x10fc22284470eb2) (w 0xbf43e8836f0a3a 0x212442a8a950b92 0x258c135836710ae 0x66c022826f024e)) (q (w 0xd7c1ff8267032a 0x1a1c4cb426b8146 0x51c40f43d586ce 0xf541b389970e82) (w 0x99c0cd819504d6 0x7241af80a307fe 0x238c33088e68147 0x230433588dc8393))) (q (q (w 0x9ae43988dc84cf 0xafc0cd8195103d 0xb1c1b38649057f 0x136a158c2b1058a) (w 0x14cc55143d589fa 0x11164b488e087ff 0x238c46e89f511b1 0x12260ca8740888f)) (q (w 0x53e15f814f028a 0x99a244c48913e1 0x19ac4924533832a 0xd405c4649919e) (w 0x28e1b280a28d0f 0x217a0bdc2c702f5 0x28c474819506ce 0x23842e788e28147)))) (q (q (q (w 0x1d0602c8bc08d9f 0x207e3a785cf0f6d 0x212a42bc4730bfd 0xe2a152c8e3054a) (w 0x21ce43188719112 0x15e454b822d0c81 0x2a5c11685789113 0x19cc2aa86d4912f)) (q (w 0x128c47146738c96 0x231e33e8b8e8dab 0x258e46585d51189 0x223a0f1ca4103c5) (w 0x1b5447342c98592 0x2a4449b46d591c2 0x25a63aa842c911f 0x223c2e785d51209))) (q (q (w 0x37406f861a911f 0x10a621483ee93eb 0x1f560d0819f0fa9 0x2124539834107f5) (w 0x214c42e884b10c2 0x29ce0ca8aa2940f 0xb92548c3bb162a 0x2a441af82ff0562)) (q (w 0x2e405e80bb0066 0x17422980850d86 0xafc1dd848910ae 0x2ee1b389db020e) (w 0x239c46e8acb11d5 0x281c59481950672 0x792158c2bf0776 0xf3c427886308a6))))))) (q (q (q (q (q (q (w 0x1bd4101859b0b12 0x214c51b88591092 0xffa259c4b30bae 0xe0c17f8303095a) (w 0xffe072810708a2 0x6545a68ac70965 0xac41ff89e71112 0x2ec1af80e50952)) (q (w 0xafc22285d70192 0x1141b389db0776 0x53a05dc52f0146 0x314064c2bf0292) (w 0x215c2298af0829f 0x276c08383bb0912 0x2c2451f8a908563 0xb9417f83030afa))) (q (q (w 0x17fc58c845303c6 0x37406f84a9094a 0xeec0a781070562 0x28c05d836713b6) (w 0x53e29989968177 0xf242308a310bfd 0x78e273897f0992 0x13b4264833916f1)) (q (w 0x238c30d820308c2 0x2d343a28323054a 0x892158c84b026e 0xf243a6430388a6) (w 0x118426484cd09c2 0x23ac15883030bfe 0x2374425813703c6 0x1745a687451182)))) (q (q (q (w 0x3d42d0813c8563 0x4f61a085d70406 0x73c1c8878d0b1d 0x143c26383d10792) (w 0xc0c2ff884f08c2 0x18942cd813d10b2 0xfec33b81390c4e 0x15a4430834103c6)) (q (w 0x26043dd87510bfa 0x1a5c37489f915da 0xec2eb8b4d0e8a 0x2104426885510a6) (w 0xffe2298872827b 0x19fc20f861d0a79 0x16242cd84e10a3a 0x11841e783091046))) (q (q (w 0x80c1ff85ff109e 0x2b1c4c087ab10b2 0x175c5c08737169a 0x1d5c438441f90a6) (w 0x4f4254841f048a 0x41c15881951092 0x28c16a8489018a 0x175c15f83bb13b6)) (q (w 0xac61b3814f088a 0x394071847b0189 0xd7c15882a701f6 0xd9c02289db057e) (w 0x118422342b18176 0xc8c15283ff0c36 0x16b42ca42a591ba 0x23ac25482a507ff))))) (q (q (q (q (w 0x41c05188dd03c6 0x12a41ff841e83c7 0x78c0ca8849027a 0x76402a80c5020e) (w 0x49c05182d50912 0x2d343a283bb13b6 0x3240a784450bae 0xb9c3e5864e827b)) (q (w 0xb940f6812483b3 0x35c06880df03b2 0x26043d5813d01ba 0x32402285d7029e) (w 0xac41b389db088a 0xf845e240bb8176 0x314256897d0193 0x12241af82bf13b6))) (q (q (w 0x1b52068c0bb06ce 0x35e29784fd1112 0xce405980b10ce5 0xd42e1817702ea) (w 0x187c3e982e70706 0x294c56380d711d6 0x27e45a687ab0f76 0x230447386650ae2)) (q (w 0x11422285d70776 0xafc4ed80e501f6 0x2ec068835f06ce 0x128c42c40b18146) (w 0x2ce42e84fd1112 0x13842ff83d909b1 0x31451d847912fa 0x2b1c05988610682)))) (q (q (q (w 0x264c4fc8b4d14a6 0x2c40ca885d1092 0x14bc06880fb06be 0x175c15f89db0146) (w 0x2ec1b38045088a 0xfac191896e8163 0x2ce26d84df09fa 0x13dc05984770189)) (q (w 0xafc1dd89db00ba 0xa9c07d83808167 0xd7c059848908fa 0xd9c15f89db0162) (w 0x51c24440b18176 0xafc05880b38296 0x140a058c0bb06ce 0x1e1c0cc40bb9336))) (q (q (w 0x2c61b280b081a3 0x1de380834100ed 0x35e2ca81c3042d 0x186a07dc0050d39) (w 0xcb209ec2a708f6 0x42c328414b82a2 0x5660ac87a08333 0x7664fb84030f99)) (q (w 0x1592049c093030d 0x6a20f1c1b30372 0x22aa0f6c20103fa 0x1a644a542a588ce) (w 0x1e3c49542a78d42 0x24fa158c945121a 0x248a196c36d0b96 0x1a6c4a443818ab6)))))) (q (q (q (q (q (w 0x208c42c43d98d32 0x13221ffc853109e 0x238a20fc027026e 0x68446c44519332) (w 0x684475447d8fce 0x24dc03f84ee8947 0x12ce0138859116e 0x237227bc19511c5)) (q (w 0x1dcc46e4533832a 0x156e0ca88ea8a7b 0x14cc429456590c2 0x15c627b88588a67) (w 0x2dd22bec1951091 0xf3c013812d068a 0x1e3c18a8678868b 0x2aec3ac87bb0b0e))) (q (q (w 0x1a6c1dc87d11302 0xe022c3c0270b3a 0xf21c0c8dd0682 0x9c4928381087e) (w 0x10fc01e86788703 0x9c1a0819510b6 0x17d44f2851e807b 0xf4472884b087e)) (q (w 0xe042b88027079e 0xf3c43f878e807b 0x29422fac77513c6 0x140a305c0270c16) (w 0x131a328c385070e 0x80c12385891626 0x1dd44f18987079e 0x128c3fb4673804e)))) (q (q (q (w 0x73437282528d3b 0x167c3c946c3804e 0x103c05d459f8a1e 0x210a05dc7610a56) (w 0x175447046d58812 0x167c33b46e591b2 0x284c4ef81390c4a 0x1f441ff860b07f6)) (q (w 0x216442a85fd169a 0x27420f43ff804e 0x174427b409d826e 0x29f20afc15f14ba) (w 0x10244ee441f8a42 0x1b5237ac5030b3f 0x288a0e1c4030386 0x238a3abc8d90682))) (q (q (w 0x1d14305878f0682 0x161a3b9c027169a 0x161e47288e3079e 0x2a3a360c0270d81) (w 0x19d23b9c60b0ee6 0x241215ec31f057a 0x130a196c36d065a 0x21f449f89430a1e)) (q (w 0xdb61ec86770a6e 0x2484393838f07ad 0x16943138761036a 0x19d41bf843d0b36) (w 0x1ce41fc84c30cee 0x2d343e887131426 0x23c42c084e10d2e 0x24042e58875123e))))) (q (q (q (q (w 0xc3c31180270682 0xdfe494892507b2 0x16742fa843f1709 0xd0446c88e511c6) (w 0xe344e643d7804e 0x1aec3ad85830f7a 0x1eec3e18a210eea 0xf3c33c859d087e)) (q (w 0xa9e153895087f3 0x263a261c1e512b1 0xd9c02287d716c6 0x17c42aa8a5d06d2) (w 0x242c46c830f0c46 0x2d4c3ab45a5804e 0x188c27085a5065a 0x140c2078409061e))) (q (q (w 0x9c05d8b0b0926 0x22dc1788b5c8b4b 0x1bc2c688e31286 0xd9c0818187008a) (w 0xffa2fac02706d2 0x17d4425885f0682 0x1c4c3748127026e 0xc3c31186970ee6)) (q (w 0x2ec27080271616 0x9842d286510972 0x124c28184090082 0x19e61b4804487ff) (w 0x2ec1ff85d902be 0x16220afc0270b4a 0x80c13489490ec6 0x17d42ce85a1079e)))) (q (q (q (w 0x49c33a867706da 0x284c4ef87130dd2 0x16c43b98341158e 0x161c5a687d10d2e) (w 0xcb429d8b0b0c46 0x9c1878369008a 0x13842d2815f007a 0x124c25c80bb1616)) (q (w 0x25b4474415f8ca2 0xffe178898e86db 0x155429983671166 0x9c46e89290be2) (w 0x240449183810ba2 0xc3c31184e102be 0x124c281840f0812 0x23620afc0bb1616))) (q (q (w 0x26ec4e045879386 0xcb41eb84510ce6 0x161c01e83810cf2 0x2ec0af84af16da) (w 0x1024187862309c2 0x9c58584930a06 0x284c0f28756807b 0x2c2c1878623169a)) (q (w 0x24da0afc027111e 0x208c013893f04f2 0x250c1a086c08703 0x7941c0894911d2) (w 0x223c585830f0c46 0x20404381b08703 0x49c30e81870c26 0x14cc53282bd0cea)))))))) (q (q (q (q (q (q (w 0xd045a687011426 0x11ec0af838111ba 0x223c4b7846101b6 0x2c2c18786230646) (w 0x11ec0f1415f804e 0x26e404080870b3e 0x182c093847d030e 0x23641a08b0b09c2)) (q (w 0x103c20481030986 0x85c2ca42bd94ba 0x273c1b48081043a 0x19dc28781870fe2) (w 0x277c09381a10c4a 0x182c1fd88f71426 0xc3c3ee8b4d0fa2 0x238210ec0270b02))) (q (q (w 0x8741c0c8e504f2 0xe0210ec0271616 0x9c585821d0682 0xe063ee8948843b) (w 0x7941c089590439 0x124c25c84e10206 0x239403b885a843b 0x7942228279169a)) (q (w 0x1de0138b0b06da 0x87403b85d50889 0x103c20483f7057a 0x1de24984b90806) (w 0x1dc46e81e506fd 0xc3c31184e102be 0x140c20784090ca2 0x208a03bc03d0926)))) (q (q (q (w 0xfec40a861d0a12 0x57e1918341033e 0x18743088461138d 0xf3c33987bb0cea) (w 0x186c1638a0a843b 0x49c23087e31652 0x2c2c3b98823033a 0x238c403830f0c46)) (q (w 0x57c471821d0672 0x223c5858369008a 0xc3c31183230b0e 0xf42498507004e) (w 0x14f42708077095e 0x12bc4ed8077095e 0x2be4401415f80ee 0x16541b3826103f6))) (q (q (w 0x87601388130082 0x87415ec7dd1381 0x13840cf8369008a 0x11210ec027095e) (w 0x17642ca804104ae 0x22aa163c02712b2 0xd9c13081fb15f2 0x9c47080410b2a)) (q (w 0x8741b48045057a 0x2c2c2578587058e 0x1dc0af84e10c46 0x10242078403007a) (w 0x9c18784930a06 0xf603b84af13b6 0x205c03bc18f10b5 0x63e1e7874282bf))))) (q (q (q (q (w 0x17c445f855507fd 0x876013895106ce 0x188c10e87dd1295 0x65443085d1061e) (w 0x23ac585890d128a 0x1f740f2894a843b 0x188c270821d0176 0x194457e890d061e)) (q (w 0xf42498503081e 0x12bc0cf881c843b 0xf601e88eb043a 0x9c4118825106d) (w 0x8760138b4d0e8a 0x22aa15ec74b11b9 0xb1e01382a50e2a 0xdfe25a80d90c35))) (q (q (w 0x14ac20789a90a09 0xe141c943d78ec2 0xffe13783748727 0x130e35386ab11c9) (w 0xc7a284c7d50d91 0xafa2d0c66b15ca 0x20b431745a586d2 0x186c30e86350c96)) (q (w 0x15542b585470c22 0x124c02088710be2 0x110423084a515fa 0x1eac28f8a7f043a) (w 0x289c3e8898113be 0x2d8c3358505081e 0x40c27085a5008a 0xf424983930972)))) (q (q (q (w 0x167a10ec2bf004e 0xaf21c9c39307ae 0x124c2828393043a 0xdfc378421d807a) (w 0x208c2c484610a42 0x11441018587079e 0x2b1c270830f12fa 0x9c3358b63169a)) (q (w 0x289c1b4804506ce 0x14044be89db004e 0x14f21bfc21d007a 0x1f1c1bf839392fa) (w 0x87601e821d0a02 0x20e21bfc26106e9 0x167e47283d78336 0x20da2d8ca7f0fba))) (q (q (w 0x23922fac8e30336 0x13842d8460b9362 0x16c615e866b043a 0x25f44e087dd0b0d) (w 0x16c4280821d09c2 0x14041c9866b007a 0x10210ec03d0b62 0x286c162835b0466)) (q (w 0xf9c18786ff0646 0x103c204803d0c5a 0xe4e10e84930a0a 0x1afc33986210641) (w 0xc86101875d0ea2 0x29fc2c3c43f1381 0x16c601384c30a3e 0xc3c4b583210be9)))))) (q (q (q (q (q (w 0x2d3c2644321865a 0x1d7435f8ae50b42 0xda4013875113c6 0xe4c2d88321008a) (w 0xce4187896b095e 0x874316849307ce 0xc8601384e1007a 0x20c21c9c12d14d9)) (q (w 0x12bc0cbc80f032e 0xf45e4821d0642 0x61a190c21d0956 0xa2410b808100aa) (w 0x36c04e8aad04ae 0x7ec162861508c2 0x163c2ca8a49142e 0xc3c4e980190aea))) (q (q (w 0x27633583390c5a 0x36e013866b0725 0x36c3fc819f1055 0x18b404e85b10ea2) (w 0x65c04ec339095e 0xf9c204840f0806 0x18b424984e10a0a 0xc8410e84af007a)) (q (w 0xf410e84ab1792 0x2b1c30e8794807b 0xf3c5a684c11046 0xf6415340db804e) (w 0x238436188aa832f 0xda4424421d9506 0xf446082a7832a 0x292c596432186c2)))) (q (q (q (w 0xd9c45482f115fa 0x234c2e881951092 0x2c2c46288cd1182 0xd8c52e4393804e) (w 0x260c1fb8b7a87b3 0x1e3c28780cd12fa 0x260441187450ea2 0x215442382f1169a)) (q (w 0x654430885910be 0x2ca2260c02713b6 0x189408d829b0672 0xe343c984a5090a) (w 0x109409380cd0872 0x11843c7850f0842 0x1d1450987510e6e 0x2d344c08b811046))) (q (q (w 0x23a44718a83079e 0x276c26088eb11be 0x1145b183630776 0xf6458585fd09c2) (w 0xc8401e83130726 0xe4c1af80270a0e 0x14ca066c03d0626 0x233214dc8c906c6)) (q (w 0x2012190c8c51046 0x33401e8393895e 0x12bc4ed43d986c6 0xa6c1ec80cd0873) (w 0x2cf43b140cd807a 0x2aec3dd818f0ce2 0xd1c3a489e30d76 0x16741e786c1098e))))) (q (q (q (q (w 0x277c57a4347804e 0xf66013843f0efa 0x11841ec841f031d 0x230446788d3068e) (w 0x138446288cd11aa 0x63e104853b065a 0x23ac47180db11c9 0x297426083478412)) (q (w 0xcb42fe84e106c6 0xc4c066818f0412 0x3340c7835f007a 0x154a0c7c03d0626) (w 0x276a0edc3a903b6 0xe4c1ecc4af06c6 0xf414d803d031e 0x65c2708320831f))) (q (q (w 0x25bc23083610643 0x3340c783231336 0x1f3c4814393807a 0x23644858799120e) (w 0x9bc49f441f921a 0x107c41183470966 0xd7c02289810f16 0x65c19684e10726)) (q (w 0x25bc230832106c6 0x3340c783231336 0xc86013803d0626 0x1fc13784ef1165) (w 0xd84429889906be 0x65c18988dd06c6 0x23240138921124a 0x33401e83211202)))) (q (q (w 0x1a6c06d418f831e 0x231446688d5119e 0x63c1ec832d09c2 0x36e066803d0626) (w 0x240418984e10fb9 0x33606d80cd124a 0x1bd206dc5211309 0x33405d86510926)) (q (w 0x23041b3857c831f 0xc4e3ee88ce832f 0x140c204840f03ca 0x188c32880bb0926) (w 0x33401e84e1118a 0x643 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,14362820790),(10,91277957930339488240082982),(12,1139543212648169648),(16,118211594018951),(19,95),(20,13826056343),(21,1035937327380496551),(30,8966113035201688485947),(32,132505983910064),(34,11677712430),(54,69823804979453883109982342),(59,131951999451161),(73,932332544376094859),(77,911162559004888583535002779696),(78,1551071833476207491608048556397635560640159851410656813115),(80,927837191354318991),(81,74962256289190918019350622),(88,74961887142613322904313950),(89,986375190350094470),(93,76171292811814381706494158),(98,1753274),(100,8080597252170094690443),(101,282270278373146871828672757766),(102,76171292807305284319633614),(104,1278096),(107,71335294236807155986841738),(109,8670879544034477555811),(121,117570471175457090184601610),(122,38689574254271261716135983),(125,1089990971020664967),(127,8670987648569691422859),(128,716156463526002742),(135,9335147000265996673211),(137,963870386017198219),(151,117570471193471488694116358),(152,122407096840658888262115334),(153,1094503917571178700),(158,1094498968694874259),(165,990912328840241299),(167,119859250970747),(172,13687979525042931580942),(174,981886983952629915),(175,131951999778928),(189,66497856869826268782346380),(199,623996742166850874401695129806),(200,12214722614),(201,9664200735),(203,12483747898),(204,69521315270132644193656966),(209,80273610948643),(212,2028404386284037923462673126735878),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(225,1085496717645291693),(228,133056611442752),(236,70730683838633239379574991),(237,1040455773166362759),(239,819750800968704134),(240,1035927981531660455),(241,9298240006262598221958),(242,9150670557827942711496),(244,2129900615736198756450881027457048),(246,2028404386284037923464322595749894),(247,1058466322915647630),(259,10994736881380184383498),(260,16913465473),(262,38689869460746878073749542),(267,837765199746654346),(268,1053937981860438154),(269,1053944579064422538),(270,38219483505852615182760966534126231594),(273,1139543211507310793),(274,1058460275534078091),(275,316945898985499019732339613725),(277,128105185681579),(279,1121528812594897041),(280,130304208887976),(286,1067467472507117710),(290,132505379938449),(291,11585037196439035723823),(293,9335174031210683621558),(298,100066161860662),(301,132502963200081),(302,12214992950),(307,119859250683968),(309,119857237172288),(312,13577348635934461386769),(313,123616834470152191827386402),(314,1117024664487215302),(315,131951059410991),(316,2596457951153937278613238431072335),(327,7545972485668694533214476156960818),(328,8892267487368790024334),(331,16309305557),(332,139104060121269),(333,14630469690),(338,1116992773347082297),(339,102266325966906),(341,837769598330101906),(342,1089973376620331187),(343,1089971177462849682),(344,856730678146176996341057290266),(345,1089973376620322962),(347,11437526291494759424041),(350,14631010394),(351,1294492),(355,5030488237823818204897391858302998),(356,139102986346675),(366,11437499272096421175318),(377,262474119626695491017844785186),(378,1103514961828012178),(381,1116992773347090489),(382,21270122686145945190466392989052043311),(384,1121521114201645228),(385,1085496716705276043),(387,1139544861981777981),(388,109411771653779054783848495),(389,9187577560622870315190),(392,131957100691567),(393,8855274891987659644986),(395,9150404801458388541468),(400,623996742166760800759678877882),(401,15705358563),(404,1139540462862295195),(405,138554707230843),(409,716158662482223246),(410,16644751565),(414,1085494517682217105),(415,1121528813870096557),(418,309517351981630540618521722909),(421,941365585442832528),(423,1139547610761617589),(438,16644292728),(447,11806713414681264357432),(448,9150665991548769632335),(449,6789108968389319221384),(458,1468229558448218118),(460,76473081472792229632860314),(461,936862535436583047),(464,14020088508102268903484),(466,131955220938833),(467,851282596369686674),(469,126457662529583),(471,1035945575999725770),(472,8929215044004330766538),(476,15643401986588910796859),(477,1294480),(479,968360241816281229),(480,53198934853679317580349574),(483,128103306305670),(486,98416425255046),(488,2028466290842674116885172300431366),(489,968388832742547601),(490,1139531116342124698),(491,131951865233473),(492,16711868603),(499,9335151499467107565724),(505,1094495670428213395),(508,38383993981581428087702954581449891900),(509,563013732478443580),(510,34712091304463106807660369394347935324742397526082),(511,96718788444595699669467183),(524,76171477315286115515269330),(525,132505379897520),(532,8043721780623295242378),(533,1121528812259319953),(540,16711868574),(546,15436333158),(547,7018293144695921301700897181007898),(548,133055269781627),(549,7674741834561635860620),(551,1121528814205788361),(552,15704719466),(558,131955422773392),(559,133605830893749),(563,136349642858551),(564,4206317070399232958482),(569,133055538421906),(570,1139531116342476954),(574,13825605710),(575,65894353330339971014918343),(580,86871217619078),(584,1139531116543705242),(588,1139540462124204220),(593,16912449553),(600,98967590625448),(602,8966135548799832473746),(603,626472924476808980763803721880),(609,1966209),(615,129207784546474),(626,76171182131347189529133243),(630,316949526353262664134387122202),(631,316949526095008244352936173582),(632,131955220668463),(633,1058459725644046478),(634,119855022694464),(635,15704342559),(644,1245328),(645,9187564043225576104141),(646,1139543208688459933),(647,1585333595462557769),(648,1040449725315334286),(649,57491443542417847953778846112267059206),(650,100949364644899552837640206),(651,9150404794861318774800),(652,13577312604387052888111),(658,927820692370874383),(659,1135026962529230864),(660,130307833077937),(662,16242262243),(663,16242229475),(664,837771247731761298),(665,14631026778),(666,206716776947813),(670,14630977626),(673,995410430440046736),(677,130870278720880825673834510),(684,1504264403250921486),(685,16912449567),(686,1094504467595583690),(689,8966203116541158547657),(690,16912728188),(692,1135026963468754974),(694,1139539913106628796),(696,15704768618),(700,76473450479738993033724076),(701,129206643695786),(702,102265185116218),(707,131951596544079),(710,11142315338119512449038),(715,16980254908),(719,16107405424),(721,13466420430076284846086),(722,1433756),(723,277331515939561726010775109666),(724,2974031),(725,13429788193594314162220),(730,1139544312226996437),(731,968388282986668167),(734,1753217),(736,851282595832750218),(737,121510733349021),(738,74960116241692341310070841),(740,38690127778219802952974392),(750,1085496717980852429),(752,133055739748507),(753,4237642504635109554163058745624980222785298480),(756,14020088512500852293692),(762,15704752234),(767,8486470663288824971398),(770,15385134060407697850418),(773,1080949679992578107),(774,37783101309053563100954672),(779,9003105606938620502163),(780,1040449725315375251),(785,138553096355963),(788,8560329705972183711912),(789,1085497268139008167),(791,98968060395688),(795,11585118260682304167978),(797,16443154561),(798,132506990485680),(799,9335043388333347782801),(800,9335169527061702738093),(802,9298276039463032750258),(804,1080983769819603056),(808,138553297944777),(823,8966104026349407748235),(835,7674750842310646415500),(839,1094498968963571890),(841,73450582456316567458594962),(842,27587070081730625902063692719007721929571882385414),(843,1945625415956414558),(846,16912613500),(852,747786514375139103323181146126),(854,14351864145614343323654),(855,8523382168583801094294),(856,14315123789751604543522),(857,14942159955973048975366),(858,15089733908562725388294),(859,981886983952621703),(860,3449143),(861,3481969),(862,3514655),(863,3547451),(864,2596457948433337581060219975884860),(865,316949526353303193781449080846),(867,39216688545572550453213186462703657100),(869,990895282651816076),(870,3547423),(871,128658296397888),(872,1085496716705767594),(873,968361341193633816),(874,132505983885488),(875,792713258406576143),(876,716152614697943104),(877,316949526353262657536512049190),(879,6789217056979600720008),(880,2231332483792550891042122796187686),(882,126457662529600),(883,232756908816962640674497576974),(884,3547439),(885,1058460275534569670),(886,1425454),(887,9335043392731394293913),(888,995413729243398294),(889,986406529988247702),(891,8043748777478558138458),(892,3547447),(893,9298276032309361516649),(894,1139514620849135674),(895,1121528814205984976),(896,3416379),(898,8523413684433464967302),(899,986406526230118547),(900,114856697196610189892747324),(901,8966104026352293486731),(902,80273610948709),(904,9150639005139001606187),(905,3547457),(906,316949526353262661935095496726),(907,133606435250389),(908,12064621012759039246370),(909,8634067138824441004232),(910,3252597),(911,1139544862318362829),(912,15052993570294320398402),(913,127008761258150),(914,14832722120),(916,7545972485668694533214476157222994),(917,7674768884196946591880),(918,7674606734819151954056),(919,7674552679528794251400),(920,3023183),(922,9335174030110165172429),(923,3481935),(924,3514703),(926,1067481768171782315),(927,316947410733078338533331492890),(928,114363102224523),(930,3416411),(931,132506990543049),(934,76473524293741835720483018),(935,1035908187906162790),(937,129207314849999),(938,132505379938511),(940,3514715),(941,12322906976431257542726),(943,1089951383434608754),(946,1089999763288317982),(948,1616854393935183942),(949,316949526353262664134387187738),(952,139104396075209),(955,93698170950993854387904562),(957,32342381650910976496230442),(964,1080944184179867760),(967,12765628834750780792858),(968,8633778846318163615771),(973,3416435),(974,2474741208495294084009736333312074),(977,702641815480746049),(978,16711868620),(980,1116972981198831736),(982,119861130453138),(983,136355549880497),(984,9335169527061703000269),(985,9335137965575863779358),(987,1053922586415644778),(988,11806479192865622130736),(991,9150666051479267770566),(992,1044962122311319758),(994,941338644119191692),(995,139104396075212),(996,16711778457),(1000,1927611017446932574),(1001,4612231017211601076280),(1002,10201727041),(1004,4501550553319300980830),(1005,1139543212648112304),(1006,67077793349711),(1007,100066027642934),(1012,1558295504352665629),(1013,981886983012835344),(1021,10604445761),(1023,684627416971264024),(1026,12483493946),(1037,936828446481719311),(1039,8634112134683976319087),(1041,4722848418613416312911),(1047,623988277693617491513252724884),(1058,37782990570027480871485482),(1067,599232500292500697545736077446),(1074,122407096840672632358789126),(1075,819735405792378934),(1076,837749804301860922),(1078,851248503589388316),(1079,927821796849270862),(1080,76473708761179823500034248),(1083,981864992377716826),(1084,102262836715584),(1085,4612194984015461744688),(1089,1139541013624946888),(1091,995415928601813145),(1093,1134987379708313724),(1098,74962367014719950362837190),(1099,76473450479738993235148974),(1101,10469507097),(1102,6715331001493094449206),(1103,63475320946320323218677814),(1104,819754099772031030),(1106,11437499272096421175334),(1107,1094503917571096746),(1112,8633913994994351669371),(1114,981886983818403975),(1123,9335137990317962666160),(1151,133056611958907),(1159,916112505551872189364672282651),(1160,139104060407869),(1161,1053944577990287390),(1162,614090803558139169737283010694),(1165,138554170097787),(1166,66800715464475091397607563),(1182,8707921672960638042284),(1184,8855491099955487432747),(1190,1117025760978100344),(1193,9335110968169972957372),(1194,12322920481182758551622),(1195,1914091969341636678),(1196,131956832059503),(1197,1612349146718330947),(1198,1612349146718330915),(1199,14228791499),(1200,113813011112078),(1201,1035941176476033082),(1202,3383655),(1203,131951999451201),(1204,1085484072322023622),(1205,128657491705979),(1208,1085497266528559277),(1209,932357836364963985),(1210,3449209),(1211,8707921672962785788108),(1212,1135035759562022942),(1213,1094503917638443206),(1214,14430077081),(1216,1860057023036375134),(1217,38690127778221452690178104),(1218,8670987639222433071242),(1220,131951059927105),(1221,3481959),(1222,2535581007851665260734022372622370),(1223,38690127778218153752641592),(1224,1058466322848104590),(1225,1089973375009251358),(1226,968387729405624455),(1230,116562125701262),(1231,32644945066125572801159182),(1232,128652524994625),(1233,116562259992721),(1234,129758144512043),(1235,981899631557959818),(1237,91277958128501720202207274),(1238,1139539913509396685),(1239,138554706968699),(1241,316949526574718196101484888146),(1242,8043618165941666365563),(1243,657604719695413313),(1244,8486470663288824971407),(1246,1094477525801844870),(1247,11437526296992653131814),(1248,16107372656),(1250,132506722082992),(1251,563010432668418122),(1252,127008760782983),(1253,127007083511974),(1256,133053390217307),(1257,1139543212648366288),(1258,1139531115805270173),(1259,1139547611231568050),(1260,851266649557827642),(1261,1294488),(1263,3514721),(1264,707150362641645626),(1267,133055538217083),(1268,837769594638655542),(1269,12483305530),(1270,14630789210),(1271,8707628864760642625600),(1272,80273610948672),(1273,6862904954082770862138),(1274,133605830647955),(1275,1040449725382910154),(1276,1891582220427968606),(1277,128452869835063674763034666),(1278,5866749245605387747352),(1279,71032730817082911062605962),(1280,111229920102559520849248304),(1281,896305464738879200475201789994),(1282,981886983549706264),(1284,1089973374606598168),(1286,810742502202212376),(1287,8043708236831480209423),(1288,139103053766856),(1289,3416445),(1290,14315123807345938333762),(1291,124806650757288),(1292,8560181065193173598266),(1294,316949526353262681728720977946),(1295,1094504467595583658),(1298,1139543210634641553),(1299,2031745),(1300,76473745663672969002844328),(1301,92369178402950),(1302,1134992872366907451),(1303,113261375512640),(1305,1040455773166624934),(1306,136353200799896),(1308,990912328102273181),(1309,37783396492997436017180732),(1310,8080597228530393317516),(1312,132505111175335),(1313,1058470170803527819),(1314,16174882992),(1315,131957100232815),(1318,37783396492999086157127754),(1319,1040445877024596103),(1321,3449203),(1322,792727552393306248),(1323,9150553451042148909206),(1324,9298244509318241452204),(1325,136351858475181),(1326,13825720398),(1327,1053944577587634200),(1328,139104597278893),(1329,1053941280395296874),(1330,14630912090),(1331,1139540462862180509),(1332,1139539913106366621),(1333,1135043461982617789),(1335,1040449725651345550),(1336,797232803033186448),(1337,98967590600735),(1338,1094495670428688586),(1339,91277958146518317667762190),(1340,1117021357562339383),(1341,117269494144196338226946082),(1343,13825704014),(1344,128658296397871),(1345,927828388952268815),(1346,1139547611231748280),(1347,1089970077414260850),(1348,129758144315491),(1349,1058459725644292241),(1350,108202919603130169624551471),(1353,129207784136843),(1355,1139543212648317098),(1356,32644945066126123295170586),(1357,139104060407925),(1358,1139544862318485724),(1359,810742502202261534),(1360,711635265403674654),(1361,98967590600768),(1362,111830139837875022511693879),(1363,1139531116342493384),(1364,11585037196439035658266),(1365,136355885498548),(1367,1094503917571063974),(1368,1139547610761887925),(1369,1094503917638443174),(1370,139102986403957),(1371,995415378779332754),(1372,1080966173405634672),(1373,3481963),(1374,573075883791680383298180594422460832997414),(1375,139104060407989),(1376,11585073225236054728730),(1377,9664200729),(1379,3416427),(1380,138553096110173),(1383,16107421808),(1384,132505110683753),(1385,73450730012249808406995078),(1386,1139547611231781052),(1387,12215058486),(1388,1058466323049865370),(1389,16980476117),(1391,8966104026349072146571),(1392,16443343048),(1395,1139547611231781084),(1396,1094495120404332698),(1397,12215107638),(1398,3449191),(1399,1040449725315760270),(1400,114363102093451),(1401,968390482010407111),(1403,702630265642000443),(1405,14832730312),(1406,1810641),(1407,990912328102027403),(1408,1058466873409249419),(1409,111225898279992691584794671),(1411,10670833718),(1413,2064513),(1415,9003105606939157643476),(1416,1139539913039519898),(1419,1058466322915647686),(1420,118211594494102),(1422,1121528814205984944),(1423,120410617782426),(1424,1094495120403939478),(1425,1053937981860438159),(1426,11142603596533210669094),(1429,15532708012446477598770),(1431,109412682498185),(1432,1121528813870252208),(1434,1040449725517127830),(1437,936862535235395729),(1441,1121516168144322706),(1442,1139544860841705629),(1446,1873567821918486622),(1450,316950433490448339558178996316),(1451,6789090952341408063623),(1452,124524082349806706056069180),(1453,8892393620597372199057),(1455,11677319193),(1456,968389381894381703),(1457,128656685785135),(1458,1139547611231641815),(1459,133606435250377),(1460,1080965627274182828),(1461,837769598330101899),(1463,316949526353262663584027328538),(1464,1139544862318100653),(1465,72543223806133316550246540),(1467,5030631863957386563715866889134251),(1468,846763051944345693),(1471,1040449725516660871),(1472,1909596618937450590),(1473,74961333870937287085834423),(1480,1139544860908806301),(1483,1139547611231649980),(1486,1121523315976364201),(1487,1121529913046130869),(1490,1085496717980950733),(1492,1062978718233084003),(1493,9335169527061367455956),(1494,3039579),(1495,66498742345067553988214924),(1500,1139547061408858332),(1501,1044962122311327951),(1506,986399382491603098),(1508,139103053611165),(1509,1058470171206344843),(1511,15790989451076980949083)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc82196c65d0ac9 0xbc455e434786c2 0x9c3bb84448727 0x10c00880ca883f) (w 0x131c26481e306f2 0xaec30a846108f6 0x10e01385fd0c3a 0x107a065c3811215)) (q (w 0x32c17889830086 0x9542ca8215065e 0x2d343a2836309c2 0x256410489f90d72) (w 0x2ea42a04043804e 0x8742ab81cd03f6 0x239447088e91156 0x8244fc8aed0086))) (q (q (w 0x9c1b1804512b2 0x103c2018363065a 0xc8401e84930a06 0xd1c0c780cd0176) (w 0x2c92021c32106be 0x103c36a859504c2 0x1140e683130806 0x258c46284e1054e)) (q (w 0x1ba401388cb1182 0x188c4b188a90d2e 0x2ec2498503007a 0x1160138b0b019a) (w 0x10e02283d90085 0x65a022c57d1181 0x10c1af8043007a 0x10c01e829a8087)))) (q (q (q (w 0x2ee0c488488087 0x25f2065c19b1181 0x201406588290a02 0x23040cd88288197) (w 0xf40658042819b 0x6261b182be8197 0x12b44ed418f8196 0x32c1b18bc9032f)) (q (w 0x2872021c043031e 0x285c51440cb804e 0x82605b83ba831f 0x132a0c1c0270305) (w 0x9c263421d804e 0xa9e013851e8537 0x108215dc0270999 0x9c2114313804e))) (q (q (w 0xcb601384248643 0x1c52197c0270fa5 0x9c4c04347804e 0xf6601389828703) (w 0x27e220fc0270d2d 0x9c5a64421804e 0x109601387d08847 0x2dba242c0271701)) (q (w 0x9c5e744b3804e 0x131e01387768983 0x89a264c0271089 0x9c1064227804e) (w 0x132e01389b2841b 0x1b9a266c0270fb1 0x9c5aa4507804e 0x154e0138a3a8a3f))))) (q (q (q (q (w 0xee22bec0270ed5 0x9c07a43b9804e 0x1686013887a81eb 0x13ba2d8c0270db5) (w 0x9c27644ef804e 0x1886013873e89db 0x9e22e4c0270b91 0x9c28a4279804e)) (q (w 0x18d6013898e8a2b 0x111a058c0270161 0x9c0514447804e 0x9e01382fc8147) (w 0x267a171c2e30a61 0x1740ba42fd879e 0xf3c10185068ce3 0x19d61b286ec8ce7))) (q (q (w 0xc8233cc0850865 0x11e459a469780fe 0x1b6e2dd89708d93 0x1b9e37f82371661) (w 0x6d4174833b06e9 0x72c0fe82010d66 0x1ba4128824f038e 0x1f6c4a346b38e26)) (q (w 0xf241c580a90ab2 0x27540a58b1102ea 0x279c4d788ff09fa 0x4fc1b1873b083e) (w 0x23c48485d900de 0x2a1a0a5c3691146 0xd5c1c185f903ee 0x5d40bb80a70156)))) (q (q (q (w 0x29142868bc901ca 0xd7416583828a1b 0x5d40bb8065014e 0x1b5457d46f581ca) (w 0x251c522850d0dea 0x52c359826104de 0x1bc04789090bb2 0x30c072813f030e)) (q (w 0x1aac44288f91266 0xd8c46883671176 0x6843f983691146 0x67c40c819b1076) (w 0x1d7a0a5c19510ba 0x2e2286c0870102 0xe020b6c16d15fa 0xa9c48487510bb2))) (q (q (w 0x4a37ac43708a6 0x1bd405c806712fa 0x91405c40138d56 0x4a37ac0eb02ce) (w 0xb34341401389ce 0x2e4143816b150e 0x2da38ac0bf0522 0x2b6c3e3816b0a52)) (q (w 0x1c5412284550b2e 0x1bd40928013129e 0x2da405f401382da 0xce40be859700ca) (w 0x14a609282e706ea 0x5a405c8a010d09 0x5b60b6852902ce 0x13b42be82ed03d9)))))) (q (q (q (q (q (w 0x5b44a783410f72 0x107c1c087130f16 0x4c4a3826f0b9a 0x249c008802f13ce) (w 0x49c0a081430ebe 0x228c0a5850d030e 0x24cc1b1836911a2 0xd9c45d86ab11f2)) (q (w 0x66c41d81a10fe6 0x65442e819f1032 0x4c08189188027 0x6540cf885d1032) (w 0x52e57e80c08027 0x5f2009c01311cd 0x1b3420f40b5816a 0x284c211416d8306))) (q (q (w 0x5d409080c083db 0xda4376450d80ce 0x1740a081748a53 0x1c560df857e8deb) (w 0xcdc1af82f50d05 0x5241958355042a 0xbd60048b0113ce 0x10a2195c2030965)) (q (w 0xedc58b44298802 0x2240c94727877a 0x181c5d682ba8327 0x1cc639883128e7f) (w 0x1d0e086810913e1 0x1d2609b812b10d9 0x8e611982390181 0x1d2e346868b0f39)))) (q (q (q (w 0xfba2d1c5a30b55 0x1aac55147578806 0xa2436d8b708ebb 0xeec329857506d2) (w 0x1d542dc85f70be2 0x130c2538b0b0f4a 0x1a041a9875c8513 0x289a3afcb0b069e)) (q (w 0x15d43af42898512 0x1d8635588e08ebf 0x16f23b1c6ab11c5 0xb2c3ae42898512) (w 0x22aa3b5cb0b0db6 0x1b6c3ae47738d56 0x1dd65858685157e 0x1e423bbc6ab11cd))) (q (q (w 0x16f2123c923048e 0x1dd43c3c5b90f4a 0xa24261842b1616 0x114c2614775944e) (w 0xa7c19b478d8512 0x2c8c0dd899f13d6 0xf24269806f0116 0x88c4b4899d0cf2)) (q (w 0x19f41c58763076e 0x2c2c2cd85b90b5a 0x124c117875d04c2 0xa0c3768a270856) (w 0xa243c687750082 0xb941b542238986 0x10c4250802b011e 0x1c9416283af085a))))) (q (q (q (q (w 0x1bfc14c834f0d02 0x1d7431d8223089e 0x124c020822f0506 0x2c2c51384c30856) (w 0xae3c687750512 0x88e01586ab11b1 0xa3c18c851b0f1d 0x9f438e875d056a)) (q (w 0x80c2d586ed0f06 0x1e6c3ad8a0303fe 0x1d9c39c8759158e 0x1a34345853f0eda) (w 0x289c3238b0b0cda 0x148c11184c30bb6 0x219423282ba845f 0x16ac3c087850d5a))) (q (q (w 0x280c0d3820503fe 0x1db43b38759158e 0xa5439f4289879e 0x168a147c68b08ca) (w 0x1e3a0ffc20503fe 0x1d6414acaa9060e 0x280c3bf877d0d7e 0x1a34345828f03fe)) (q (w 0x180214cc3cf0cda 0x1de43bd8a530916 0x7fc50a8a0308c6 0xa6409d81390d5a) (w 0xe3c1c8828912ba 0x1a2c29b822f06ee 0x176c585866d0d1a 0x7fe29182230986)))) (q (q (q (w 0x12fc394848b0e95 0x1a2c2c1877914a6 0x1aac46f422f8d1a 0x4ec10282948513) (w 0x81609c828e8277 0x118c15d822f0535 0x81435a87a70e42 0x14fc00d838f0276)) (q (w 0x1d644ad895d0a82 0x1de43be86bf15da 0x15d40ff85830efe 0x17dc2f885550ca6) (w 0x16f43d283f70b72 0x19b4346868b0a46 0x289c32384c31616 0x6e11183cf0512))) (q (q (w 0x2c3c3d2803d0e3d 0x6c3bb862d052e 0x289c0158b0b13da 0x1e1c2f8401b8986) (w 0xf65858a270986 0x4ee50887350e35 0x6c09d83c30079 0xac58587630646)) (q (w 0x6e3b084c3144e 0x1854004809d0f59 0xb1412b82170a5e 0xd6c2ca858f13da) (w 0x100c50881c30d02 0x1cd432984e10a02 0x1f1c2d689d30032 0x2c2c187801b0ee2))))))) (q (q (q (q (q (q (w 0x6e2618a270056 0x289c2f886530ebd 0x6c4f587870986 0x6e2618a271616) (w 0xcdc4f582030dc1 0x1410c87ad09a2 0x96437681df0006 0xe2c1db8551038a)) (q (w 0x1a0c16184930c2a 0x7c4180876b0eba 0x1484296862d150a 0x16e43b187a50f82) (w 0x1b9c4e982610b36 0x6c2b38b310dfe 0x289c0158b0b0d1a 0x1aac292401b8986))) (q (q (w 0xd9c1dd403d8056 0x1d842a5873a813b 0x14b41e7854d0626 0xc9c4f685950ec6) (w 0x1d7419481eb09ba 0x88c34684990466 0x2ac45738261086e 0x17bc5858afd0bda)) (q (w 0xef41a58a270986 0x2743b9802b0036 0x7ec0ac86028277 0x1d8c2bc85950a42) (w 0xdac4ea89ed0ce6 0x19fc119861d06b6 0x4ec4f582930932 0x1a2c1a5809d0ee6)))) (q (q (q (w 0x10dc111802b0d1a 0x2ac41308241077a 0x130c2f68ae70eee 0x6c57e8b0b144e) (w 0xa1c142875c813b 0x2c2c2f68ab1013a 0x6c57e84c3144e 0x91425385bc813b)) (q (w 0x4ee00d84c3144e 0x102c33f86530be5 0x2c2c04e813b08b6 0x2bf42618a270056) (w 0xf204ec01b077a 0x1d7201ec09d0276 0x2c2c13e82811562 0x1c7a04ec4c3144e))) (q (q (w 0x102c04e85f30ca6 0xf4376813b08b6 0x130c00d8afd077a 0x6e0158b0b144e) (w 0x27a015c2fb0549 0x299a01ec18706d2 0x13bc454409d8b76 0xeea09dc6a91196)) (q (w 0x16b424c415988a6 0x163c200897683ff 0x70c1168684840b 0x10820e1c5bb152e) (w 0x121210cc60314a6 0x181421142238d76 0x90603f8182845f 0x214212bc4530bed))))) (q (q (q (q (w 0x236c0ca80c506c6 0x9664fd8484818b 0xc3213ec3cf0a29 0x1f12140c655059a) (w 0x115406042898156 0x3940ba428f80ce 0x6fc0e0828a852b 0xa7e55d84848533)) (q (w 0x167434d838116b1 0x13a410e42a58cb6 0xb3639c84248587 0x174433383cf04b1) (w 0xbee2eb89aa84b3 0x19da180c3cf0575 0x4b416141ed83da 0xd0432f81ec8587))) (q (q (w 0x196430f851e83db 0x10cc1db8724860f 0x4443c443198862 0x6c21141118216) (w 0xa7e14f85888653 0xd2e46982f11181 0xd3e0dc81b70515 0x23d21b5c2930965)) (q (w 0xebe1bc837d0b06 0x179207fc3e501fd 0x1004395442b8e62 0x116e0ca8992889f) (w 0x254a245c46b0891 0x125434144a189fa 0x279c27e88ff0942 0x122e24583d48943)))) (q (q (q (w 0x19b44ec814308b5 0x12844f3848b13ce 0x492245c0130cca 0x28240fc81f7020a) (w 0x14bc0c683a90aa2 0x264c10b81d1135a 0x50c0b483b10b2a 0x16cc58883df13c2)) (q (w 0x276437e848b0716 0x274433684a106b2 0x19944f384fd11fe 0x63450441d18026) (w 0x264c224838512fa 0x27644f381d10286 0x63600986650cda 0x12021d8c3850f91))) (q (q (w 0x12061c383850f4a 0x2eac24084790891 0x7440c683d5070e 0x5da0c6c9e709fa) (w 0x1a1222dc45b0286 0x6364f384fd031a 0x13f4460845b13cd 0x19ec009866513ce)) (q (w 0xe1c32182d3031a 0xf944b042d383a2 0xb4c255844888b7 0x2d144f342d383a2) (w 0x6544ec42d385a6 0x4c332866d05a6 0xdd417881008903 0xec43898187129a)))))) (q (q (q (q (q (w 0x10ac402879700de 0xda4376826f0a32 0xb4c19c89d9087e 0x27541e483e5118a) (w 0x233c24089930286 0x7440c6859b0b5a 0x279c47f80130cca 0x63633686910d16)) (q (w 0x74609283c515f5 0x5ca169c0530851 0xd8c4f343b1828a 0x10ae03f832c8853) (w 0x4c33184290a65 0x10657e80408853 0xf0210cc5230431 0x6c21243c180be))) (q (q (w 0x122e1f185948903 0xafc1dd81490ce1 0x2bbc1f4852c8943 0xc1e044c39466) (w 0x10d420084328783 0x239c0e482188867 0x72600d88e311c2 0x8661c3846b08e9)) (q (w 0x23fc1b184f70ec9 0x1cf21c3c0130cc2 0x238a235c33706c2 0x185223ac8c10cd2) (w 0xafa268c63308e2 0x65423a44d387aa 0x1f8433487ee89d3 0x257c53a80c48a2b)))) (q (q (q (w 0x246c26883868a37 0x146c1c344d192d6 0x20da268c4d112d6 0x11d228dc8290cd2) (w 0x13f4268451f8336 0x25ac48d851f0a36 0x6dc047839a89a3 0x19c02e838b07e2)) (q (w 0x21c040834e8737 0x30405c827f050e 0x1bbc45880330736 0x275426d863f08e2) (w 0xfcc27489130286 0x147c28d84fd070e 0x11d21cdc96b1236 0xe6e1cd85150342))) (q (q (w 0xe6c52f819f08e9 0x11ac26e43f189a2 0xd540a684fd0d0a 0x15c20c4c3f10312) (w 0xfc41b185330cce 0x196c2ad41898312 0x13e43d8446b89ee 0x666002819888e3)) (q (w 0xb0a23ac5d90d2d 0x176421542c38cd6 0x2c635180b08857 0xd12268c6671405) (w 0xe144be434589d6 0xf060de83c089bb 0x1b02274c5d70d85 0x1a8401344eb8d36))))) (q (q (q (q (w 0x9e63538278804f 0xe4a163c01b058d 0x199c1fc43938d4a 0x2c632380b087f3) (w 0x1722268c5d109a1 0x1a6418344f78d42 0x7b634f81ec860f 0x9a152c5c70549)) (q (w 0x1b3c0e440278b9a 0x9e62e582788393 0x25e21fcc4e707f1 0x6241f8836308d6) (w 0xfc627a88e28313 0x11ae47a86691185 0x214a27acaa1108d 0x6ca28ac8590cce))) (q (q (w 0x2c8425281510752 0x9d228dc4770cde 0x2724537451f8752 0x29042a8454180da) (w 0xa6c0938b788a97 0x10041f6455b8576 0x17dc11585f087db 0x8ae26785af040a)) (q (w 0x58c0ae804902f9 0x15d6417817682bb 0x15e62b5862b0a99 0x85a180c1370601) (w 0xaa430d458996d6 0x19406042a988f6 0x13e02781628b47 0xafa2d5c05307e9)))) (q (q (q (w 0x13d442f45bd82f2 0xd2e1a588a889eb 0x22e447282f11291 0x2e5c11d8ae68b8f) (w 0x160c2d483128b93 0xe0e07e83828b53 0x176e2fb81f50be1 0x23522f6c0fd01c5)) (q (w 0xd2651688290692 0x14520aec15d02ed 0xfc44b5819506c6 0x163c11885988a2b) (w 0x5540a889f08463 0xcae2e9832a8b33 0x154116818d06b5 0x2c442ca8685157e))) (q (q (w 0x10a41ef85b309f2 0x112227cc9af070e 0x632224c4f90f4a 0xe1c21484fd05ea) (w 0x17042ca418d935e 0x17064f488be85eb 0x20c42f7c19b04cd 0x18065088bc90cd6)) (q (w 0x2f2430085ef1051 0x161c15345ef9422 0x180625580c48b0f 0x10fc46c45ef8bde) (w 0xfac385460591ca 0x20fc0cd88ea8c57 0x180431185c30cbe 0x170c066463b8bde)))))))) (q (q (q (q (q (q (q (w 0x18042f786230c76 0x29d41ef87a48bdf 0x188c2f78449018a 0x102c1cd46019236) (w 0x18042f78ae70f92 0xc8c25b439b8892 0x18bc5b28a850ade 0x25ac2e481890592)) (q (w 0xe6c22486010bde 0x14c41f9835a8737 0xb24317839b060a 0x2e5c2e4896b0312) (w 0xc1630085ef0892 0xd6e133819f1409 0xc142d987a50189 0x17bc224860115ce))) (q (q (w 0x9ec13f8a9e860b 0xec607283b08737 0x2394470809b11d1 0xf3c189409b8036) (w 0xfce10184ec8627 0x10a224c26f0bc9 0x6843fa44b795d2 0x17260028ad28adf)) (q (w 0xbb453d80150d61 0x1e4274401585d2 0xa840c442e98402 0x14ac4fa42a1870e) (w 0x8ae5d2822a8bdf 0x16c438782d70f71 0xd04101838101ea 0x132416b85b08c03)))) (q (q (q (w 0xb5e1c0870f0f72 0x201a31dc19f1135 0x18ec323c7f90336 0x195610182fa8c77) (w 0xe2a238c4710f8d 0xcb232cc7530e4e 0x1d0c59046618e72 0x11dc010859915be)) (q (w 0xd8c133459991b6 0xb4c00c46638b32 0xf244e342d38e9a 0x674403467991ba) (w 0x19e42ca85af12fa 0x98413b82d311d6 0x1bc27484ef03f6 0x8c55788e10036))) (q (q (w 0x1f8c04a8a2f0dda 0x25c2cc8043010e 0x198c0108461004a 0x81a04ac8db160e) (w 0x4d409881370dba 0x13a4277816d043e 0xd7c46041318bae 0x4c40c188ab026e)) (q (w 0x107c366886b11ae 0x1bb2098c5d70036 0x23842eb86e50132 0x2540c9884a8133) (w 0x19740c08130826b 0x16f20c9c8dd0e92 0x64c0cec9db077e 0x1bc093812b1056))))) (q (q (q (q (w 0x237442580110b02 0x4d404a80a10dda 0x2abc47088db0086 0x15b2095c023004a) (w 0x139c065419386aa 0x25f40c988eb0cba 0x6c09582bf13b6 0x264010846111ba)) (q (w 0x2540118025155e 0xf42095c8db0086 0x138c15d8321071e 0x31c3a287390a3a) (w 0x108c21281310196 0xafc0ce83390afa 0x238443588df0036 0x99c35b884b026e))) (q (q (w 0x284021812b1182 0x442c0806f11b2 0x8423088dd012a 0x94557809911b6) (w 0x26609a86ed0046 0x25404c808b0775 0x26623b8020812b 0x5e2050c7170265)) (q (w 0x2402e80ed059e 0x4ae09b82ba81db 0x4c62e682231605 0x1b7a099c23906b9) (w 0x103c0bc413585fe 0x176a035c06b047e 0x16a0c9c5b50eaa 0x2bc41ee80610e82)))) (q (q (q (w 0x19ac4184061810a 0x5440ab8692833b 0x61a103cb210a36 0x144211cc1410102) (w 0x10cc1c542d3811e 0x7645b3872485ff 0x2bf402183a3085a 0xe3e23d861683b3)) (q (w 0x5ee15583a702f5 0x129217fc3a305fd 0x184430a854701b2 0x10dc56843a78ca6) (w 0x6ac268887c87a3 0xda442f4423834e 0x6ac2c2442d8e22 0x2b6421441ab834e))) (q (q (w 0x3fc4ff44e3870e 0x146e4638a9c81ff 0x25520ffc7db03fd 0x7fc00c456d897a) (w 0x7d40f5855083ff 0x7d61b2889083d7 0x9d2096c12d1055 0x187c15242758a42)) (q (w 0x1744166875a854b 0x188425f822e859b 0x197c30f82930aa6 0x17c42c5854c897f) (w 0x151c2f585908b0b 0xd8c05f82170b0a 0xd9c19e8b2f03be 0x293c04784310522)))))) (q (q (q (q (q (w 0xa462298b3b0606 0x205c409880b102a 0x17342eb85d90ba6 0x4a181c3691002) (w 0x147410e433d955e 0xdc42d8454792aa 0x15b4153458589da 0x12d428980128adb)) (q (w 0x15b4290843b0a3a 0x12940e6838d0a8a 0xd8c0c38803024e 0x14086808706ce) (w 0x15b623088110ffa 0xb8400a80cf0d59 0x3bc0e682e905be 0xd9c2ff88051006))) (q (q (w 0x204440487fd06c6 0x1ba429d841708c2 0x191c181841f0df2 0x15b435587d50ff6) (w 0x277c3ac8739101a 0xc0c242898b0902 0x1aac3ea87fb0c8e 0x1654384881c802b)) (q (w 0x7ec40a85870032 0x12f421b826106e2 0x94412983c9079e 0x73c1c8832d0642) (w 0x1ba43dd801500fa 0x107c1c0873913be 0x191c18186ab0902 0x200200ac7d50ff6)))) (q (q (q (w 0x563fd801506d2 0x1bd2067c6d31019 0x105c01441cf81da 0x191c3ea87fb0472) (w 0x1bd424b80ec85d3 0x7ac51540ed8282 0x3b457e80b9017a 0xc040805d05d2)) (q (w 0x1f5432380151026 0x13142be41eb8ff6 0x1ce4359832d06e2 0xba61498481083e) (w 0xf3c40a852b1309 0x120439c832d0792 0x61c03782e90026 0xea43ff80c3027e))) (q (q (w 0x7ac36984a5071a 0xd9c40288011006 0x20243fe836306d2 0x191c18186ab1022) (w 0x204c23087d50ff6 0x44c11c4015802a 0x5600a880c8227 0x7ae3fd836306b5)) (q (w 0x2054411851d0625 0x984137881703fe 0x20243fe841f0d66 0x109439c86ab1022) (w 0x30c4fe818700de 0xba63fd86ab0ffe 0xba404380cf030d 0xda440083671006))))) (q (q (q (q (w 0x119c1a340cf8ff6 0x2f2400984ab0526 0x44c07781790086 0x1aac067823900ba) (w 0x12ec3fd83671006 0x146440b40cf882e 0x1a14400859b0b5a 0xaec1e7881506d2)) (q (w 0x32c3c5875909c2 0x1fec3558381084a 0x8ba067c0cf024e 0x19fc009861d0526) (w 0xdd42cd802b15ce 0x107c389826f0a32 0x44e35583810f16 0xba631e8ae10cfd))) (q (q (w 0x166c2d683091029 0x205c1438a2505d2 0x121455d88030226 0x119c1bf41138d56) (w 0xef401b84ab0182 0x200c0898bc902e2 0xd641ab8a0d0672 0x2034355841f0e26)) (q (w 0x1fec1b383691002 0xc0c1b18805019e 0x191c25d81eb002a 0x169a01bc7d50ff6) (w 0x18dc137826304d2 0x166c2ca81fb05ae 0x1afc1e483cb102a 0x107c4e3882303da)))) (q (q (q (w 0x200427386ab0ffa 0x20741b18369100a 0x200c1818015006e 0x1f543fd864706ce) (w 0x112a00ac4bb03d6 0x1134219803780ce 0xe8c5468812819f 0x2bf40764113871a)) (q (w 0x44c2528b3b0da6 0x200c23682970a42 0x5c61b4880106ce 0x268c1c583971675) (w 0x1b4c19987fe83db 0x2cec2db844b00ba 0x163c40a4263811e 0x109c409852f0a46))) (q (q (w 0x44e00983a30226 0x195417d89a51029 0x144216bcbbb1026 0x14b429783e90da6) (w 0x166c089843505ae 0x9bc09884490aaa 0x98c21b8453102e 0x1ba440181ed02e2)) (q (w 0x262c1c0878b083e 0xda44008367090a 0x2014406808f019e 0xc0c00a880b06c6) (w 0x1aac3ea87fb0c8e 0xc7200ac4bb03d6 0x33e14988a50486 0x61c23c80870ffd))))))) (q (q (q (q (q (q (w 0x1322089c6d30de6 0x4c0fd881d0526 0x18ac1f5805b09fa 0xf1c52c41319602) (w 0x9bc1e080b7102e 0xc40e860104c2 0x8640e74171902a 0x4c452f817109fa)) (q (w 0x2014089808100ba 0xda4400880d06c6 0x200c00a880f0286 0x1fec323830306ce) (w 0x4a089c7d50d56 0x12bc06241318d1e 0x7ae30d801282e3 0x2b9a10cc9d70025))) (q (q (w 0x66c41e42638086 0xf3c19642d791d2 0xc0e2e4801285d3 0x10f42f383730c69) (w 0x6c1c0878b0abe 0xbe44c685e286ff 0x9cc00d837505ee 0xd8437642738e42)) (q (w 0x44e089880685ef 0xe6a17cc9b713e1 0xe4613d827f14e6 0x179a1cbc01b07fd) (w 0x88e00d85cb0446 0xe6e11a8233175d 0x4a1e0c0750fc1 0x11dc00943c7943e)))) (q (q (q (w 0xa7614e80128797 0x4a151c2a30025 0x184c00943e98c62 0xffe30a801287d7) (w 0x190a212c52b0025 0x26f400944278bfa 0x10d62fe852c8867 0x4a21ec60f0025)) (q (w 0x6c1ba44498c12 0xabe2fe82ae86eb 0x4a226c5fd0905 0x18cc00944678c5a) (w 0x120e00d864e88ef 0x193224bc01b0c95 0x11b400944ab8036 0x11ee23d801288db))) (q (q (w 0x19da25ec01b0bc9 0x6c15344c58036 0xace2fe82b2854f 0x4a156c5fd0559) (w 0x17f4297451195d2 0x14762fe8aaa8a33 0x4a1a3c01b068d 0x17f45d544198832)) (q (w 0x14b62b180128a57 0xe02297c97b0025 0x6c1ec43818036 0x107e00d841e87b3) (w 0x1212210c01b0841 0x6c41144858036 0x12ce00d84b28abf 0x13022b1c5b50025))))) (q (q (q (q (w 0x157400944c18036 0x15b62fe8bb88abb 0x4a2c5c5fd0f61 0xa5c009458f912a) (w 0x164638b8012852f 0x4a087c10f0025 0xc2c00945998d26 0x169e2fe85e08617)) (q (w 0x832113c01b044d 0x6c265420d8036 0x117e22f80128997 0x19022dac6450025) (w 0x2b5400945b78bfa 0x176e54280128b93 0x15f225ac4b50025 0x2c84009457d8036))) (q (q (w 0x3d600d80f48bc3 0x4a2f1cb9f0025 0x229c009424b8496 0x16c600d85b08bcb) (w 0x13ba29ac01b0a69 0x6c1fe44ef8036 0x13b600d84ec87fb 0x18d22f3c01b0c41)) (q (w 0x19bc00946098036 0x28e00d80a28c1f 0x3ea09ec13d0025 0x17f442b40fb8bfa) (w 0x184e4fa80128c23 0x13a2021c0430025 0x29d400944e98036 0xe4e1c980128c2b)))) (q (q (q (w 0x1aca065c01b0195 0x6c09d46178036 0xdae00d836a8277 0xa7a30dcab30025) (w 0x6c12c429f8036 0x5b600d816c84b3 0x11ca0e4c5fd0391 0x17f421444738bfa)) (q (w 0xe1e2fe83868853 0x130a117c01b045d 0x17f427c44c38bfa 0x161e00d858689f3) (w 0x4a0c7c18f0025 0x6c19544b7896e 0x6362fe818c8657 0x4a310c62b0025))) (q (q (w 0x76400942a98552 0x64e0c9801283b3 0x4a315cb670025 0x6c1f9438f871e) (w 0x81e103801287e7 0x4a2f7c5ef0025 0x25400940a18142 0x180600d8600812b)) (q (w 0x11c2271c5fd09c5 0xe9c00944718bfa 0x26604c8012874f 0x12fa166c01b0599) (w 0x6c2c244bf8036 0x4e13180128037 0x233a131c5170fc5 0x67c56145178c16)))))) (q (q (q (q (q (w 0x12741e2802c8b0b 0x26a25cca570972 0x148c26845fd8c0a 0x9fc13d800a89a3) (w 0x54423c86ae84ff 0x18b627089108c17 0x20aa318c5d30dd9 0xd1647188d9068a)) (q (w 0x18ce365816302f1 0x72200ac19f0029 0xb320e4c8ab0526 0x181600a88d90c0a) (w 0xbbc31ac293068d 0x18de47288171172 0x60a31ec2930655 0x143c289407b80f6))) (q (q (w 0x60e260875913be 0x22aa287c3851469 0x48405c45138fbe 0x2f2425680c48c83) (w 0x19160cd88aa8c87 0x61c05c805d0201 0x191432188268c8f 0xa54433464395ae)) (q (w 0x2ac0408087113a 0x61c08180c48157 0x165a325c0ab0c8b 0x492325c64b02d2) (w 0xd6408088a103e2 0x192c0be86f506ae 0x165a325c0ab016e 0x174080818702d6)))) (q (q (q (w 0xa02055c0ab0c96 0x404092868303e2 0x191c02e816702d6 0x2ae05580bf0172) (w 0x19c0b3c97d0189 0x219c072817502d7 0x2ac0408087113a 0x18fc37788a08157)) (q (w 0x2ac0178033113a 0x2b5c289864315d6 0x173429440ab84ba 0x144c0b580b88503) (w 0x165e206816682d7 0x22ac12a86f50201 0x18fe289812515fa 0xe2c45b840b01ad))) (q (q (w 0xda427383bd0c1a 0x5040a188b3134e 0xd8c45483410c8a 0x91445c88ab04aa) (w 0x98431f80eb1346 0x5ac21b8597016e 0x5ae28980ab117e 0x165e040808710cd)) (q (w 0x2baa31fc0e515d6 0x2baa080c1250202 0x18fc0b581010102 0x2da2080c51302d6) (w 0x5ae05b80b9048a 0x5cc14482cb0265 0x47c1b1813f030e 0x2ac12a81338246))))) (q (q (q (q (w 0x18fe45581010a26 0x5ac57e82330169 0xda42cb80b70172 0x144c1c4863f04aa) (w 0x18fe45581010246 0x5ac1ec848d113d 0x4cc2cb85c10a62 0x22f452d836906c6)) (q (w 0x22fc31f87c904aa 0x64417385130156 0x227a099c8ab0202 0xb14071416b8a62) (w 0x5ac09f857502ee 0x2ac45f8493091a 0x144c08f83630246 0xe5c13088b90836))) (q (q (w 0xe041ec870f06ea 0x223445485c10682 0x95445e836906c6 0x22ac09980670f92) (w 0xb9c28980ab117e 0xd72080c1010322 0xf8420a411f8466 0x39411d838b10ce)) (q (w 0x5d40bc88b301d6 0x2ac45f84e109ce 0x10c0ba41238a26 0x40c2cb85e101ca) (w 0xce42a988ab04aa 0x4ce28980ab117e 0xe2c433805100d5 0x144c0b980eb01ca)))) (q (q (q (w 0x4ce099833480d7 0x23c0ba81d10502 0x17dc07c80e51172 0x22ac18682550b2e) (w 0x704091806b0476 0x4ca035c8bd0a26 0x223445781d10bb2 0x165c046808f01f2)) (q (w 0xb2c27088ab04aa 0x2284074817302ea 0x1ae45e851300d6 0x144c035889d15d5) (w 0x2bc019802f006a 0x5c408080a7015a 0x29e165830c80d7 0x22ac12a889d0c89))) (q (q (w 0x1ac080802f0a26 0xa341ff406b84ba 0x1ae0358ad6815b 0x342057c3df1471) (w 0xa140684101848a 0xf0c091c3bd0bf6 0x4ce27e85bb1422 0x1a1404e81010db5)) (q (w 0x4ce2dd85630266 0x48a0b5c45716b5 0x13f42dd8a110ae6 0x48c3298a608247) (w 0x5c408085fa82e3 0x27453082330c72 0x4062dd81230d0a 0x1c4417880cf06e9))))))))) (q (q (q (q (q (q (q (q (w 0xc7437c87130dda 0x48e1c382930d7e 0xb740c083690f65 0x16dc19c85e70466) (w 0x4cc20f86f90202 0xc5c094842c82e3 0xc74091817105e2 0xb5420f85e70d7e)) (q (w 0x16dc1ac83530672 0x4cc14983870202 0x16dc1ac85a48253 0x12aa0b8c1330202) (w 0xbc453081818c3a 0x18c43da8943118e 0xce409481710246 0x16ec2f9855506a6))) (q (q (w 0x4cc08085b70466 0x3d42d286ec8247 0xce4149812311c6 0x4cc08085b706b2) (w 0x16dc1ac8353019a 0x40423881330202 0x15bc47441018266 0x99c0d087ea8247)) (q (w 0x4ce03784ee8253 0x25c422a897d0c75 0x5c61ac85bb01a2 0x11dc3aa874703c9) (w 0x1a14340804303b2 0x3140b885bb0b6e 0xd424c41718202 0x20402f80b7017a)))) (q (q (q (w 0x31202fc5bb050a 0x3d412341918026 0x146414985e7112e 0x107c35f80cd0322) (w 0xda453f86ed0bb2 0x4042dd80d104ae 0x8cc1ac833f0672 0xafc0b88353060a)) (q (w 0x1a40b3419186b2 0x17c1b1821b047e 0x7fc31d82bf06d2 0x16ec0c880d1050a) (w 0x1a62b9816a80bf 0x16ec0348bc90139 0x49c195852880d3 0x14043e4416782f2))) (q (q (w 0x67c089809d02d7 0x44a04ec17100be 0x17c034858502d6 0x8d458e416b82e2) (w 0x187447181c902ce 0xa4c0b5868914d2 0x10a416a809d1182 0xeec1b185bb0b92)) (q (w 0x5c40c8805f00d2 0x21940da405f8202 0x6940e588d711ba 0x93c53b826d03ce) (w 0x2372034c2030ba6 0xa142d1409d825a 0x4b61db89ca8203 0x157c30380db11c5))))) (q (q (q (q (w 0x1d5c3a18b1908c2 0x294c46c88dd09c2 0x10a41b48a2f0842 0x59e1e280b881b7) (w 0xa4c06d808100ba 0x7b41b383bd0156 0xe2c2c28363100a 0x13f427f89db0226)) (q (w 0x33a055c0c50a02 0x67c05540cf86e2 0x20d2055c63b0226 0xfc206dc8e10336) (w 0x17820b5c429012a 0x1664098861301b2 0x2b630e80ac81b3 0x299429384e70945))) (q (q (w 0x5c616282ac8263 0x27c20c8ca530841 0x1c4c1ba41b58f46 0x2bdc47541c9883e) (w 0x1cdc24241d18692 0x86e13084ee83b3 0x8d61dd80850911 0x8fe04289a3085d)) (q (w 0x91e026805702e9 0x7460e883491181 0x2caa123c247057d 0x21a429184210526) (w 0x9563db881f0e9e 0xf7402686870715 0x1364d18085047e 0x952042c49f0189)))) (q (q (q (w 0x219c1b183eb0e0a 0xaaa11fc1890366 0x9760c4891b0592 0x5e2140c44d0085) (w 0x18d2031c063123a 0x13ec14042ad831a 0x177411542c98712 0xb2e22083208457)) (q (w 0x1bb43188203053d 0x1604235837d06f2 0x96c1d742dd9186 0xca439c8ac712aa) (w 0xddc1b0846b0902 0x96e2e8858106f2 0x213424080730cc1 0xddc1b0836908d6))) (q (q (w 0x96c14187e506f2 0x2132039c5d10b02 0xc36215825b86c6 0xddc24082dd0e72) (w 0x1cc37685d106f2 0x10f4269431d91da 0x1fc12881c50a9a 0x2134215873b0dd2)) (q (w 0x1f92195c37906ee 0x98413685f9048a 0xcc419284910656 0x18bc2b588d706c6) (w 0xa8447e88f100be 0x196c0c483870cce 0x1cc376831d08d6 0x1ce2c088ed0ba2)))))) (q (q (q (q (q (w 0x12443aa83990a95 0x18bc19883250ad6 0xa8447e88f100be 0x11ac32d81890cce) (w 0x17c218ec0730b02 0x166c2b3815982b2 0x1cc1948ac7075e 0xc962c08631063a)) (q (w 0xbc40ac85550c11 0x166c46b832511f6 0x1cc1948ac7075e 0xd8c2c08631063a) (w 0x65446b407386c2 0x5641b4884c82b3 0x1ce03982dd032b 0x2a9218ec75312d1))) (q (q (w 0xc961bd837d0cca 0x4ae1bd83790255 0xcae0fd86d10cb1 0xc761f283a30639) (w 0x96a198c97d13b5 0x70449e425b82b2 0xa5c1c585af0456 0x564426852d06d2)) (q (w 0x96c03988f5084a 0x142c2b6422b91de 0x23f219ac5ad0f8e 0xa6c270833509ce) (w 0x1764476831d11e2 0xde447783691126 0x213403988f506f6 0xca43cf875902b2)))) (q (q (q (w 0x8ac33283250f36 0x1cc1b188c280e7 0x4aa039c159109a 0x15540c0412b8cd6) (w 0x9842f981ff0a36 0x23f4478824d0b5a 0x197c335831b11f6 0x21320c0c8c3060a)) (q (w 0x26443f2815700e2 0x10dc4aa88ed08a6 0x1c6037837906ee 0x7bc0abc30d11d9) (w 0xde41bb806f00e2 0x94c19588ec80e3 0x1ce41bc8071065a 0x1be416d81810eda))) (q (q (w 0x25943d5898b090a 0xdf42a2876f0dd2 0x224c2eb81cd06ee 0x1c603988f3032a) (w 0x197447e86d10f8d 0x262c242807111e2 0xddc1be85d70a8a 0x23cc0ca8893039a)) (q (w 0x1ce41bc815700e6 0x1be416d81810eda 0x1dbc37489650f56 0x7342a2898b090a) (w 0x224c2eb837706fa 0x55e03988f3032a 0x23b413682570fc9 0x6421b895511ae))))) (q (q (q (q (w 0x55c0fd824d04c2 0x23c432e88fd0b5a 0x1ba439c848500e2 0x15143b7876d1316) (w 0x65444985d7039a 0x23cc1be837906ee 0x12bc477407180e6 0x1ce41bc830c82af)) (q (w 0x175c0e685450eda 0x23cc1bb837d1126 0xbc446b418180e6 0x55c03881ef91f6) (w 0x202417788d682af 0x160a038c07102ae 0x2aec29f895507a2 0x10842428aed0e6e))) (q (q (w 0x173c1be837906ee 0x55c1b0846a82af 0x1c447a807311e6 0x114c0d087e482af) (w 0x2bb429f85550be2 0x160c2cd83770842 0x11ac1be84851576 0x1c447a85cf06c2)) (q (w 0x23b41bc807311e6 0x7ba0abc8d702ae 0x16e41c585770bb6 0x6044768193021e) (w 0x17c16d862f05ce 0xa8447e828d11e2 0x121432d81890cce 0x15143b7898b0df2)))) (q (q (q (w 0x224c16e81cd041a 0x23d419185cf02ae 0xddc03988f300e2 0xddc546405f86fa) (w 0x17c47b85cd06fa 0x19ac4ab848480e3 0x17341bc837711e2 0x23cc3b4807080e7)) (q (w 0xddc03980d9084a 0x23dc44982d506f2 0xb7447a88c300be 0x19940c8407384b6) (w 0x1734039810f864a 0x230c02f88f71126 0x1734087407384b6 0x230c02f88f71126))) (q (q (w 0x1cc477410f84b6 0x23f44e388f080e7 0x23cc212824b01fe 0xc142108aed00e2) (w 0x173416a837b06f2 0x23b402f88f71126 0xb7447a810f00e6 0x147c03640ff84b6)) (q (w 0x116c5534157884a 0x23c404783cb07ca 0x9c433588fd0fca 0x262c3c584850772) (w 0x55c479807112ca 0x23d407f88fb11de 0x173416a82dd021e 0x230c02f88f71126))))))) (q (q (q (q (q (q (w 0x3fe03988ed04b6 0x55e21282970a81 0xf2c1f28727154d 0xee409588fd11e2) (w 0x1c43b6898b0eb2 0x23d4477815711e6 0x3fc42682dd021e 0x96c461807311da)) (q (w 0x23dc16a88930b9a 0x213202fc19500be 0x1c7c3d2407186ce 0x564038407388ce) (w 0x27da02fc05f115a 0x102c272407195fa 0xc2a07fc4250aba 0x127423f410f8ca6))) (q (q (w 0x6fc14e86288257 0x7541554157884a 0x109430d81570462 0x89c31683f282af) (w 0x19ac25d882b013a 0xd1447585d9079e 0x56620b85810406 0x1df43ac81650439)) (q (w 0x5642cd83091532 0x27441583cf0cd6 0x199406641598976 0x140c24786f082cb) (w 0x6464c488e48303 0x14036810b0d91 0x64e0cf88ea8217 0x56c02b8aa71235)))) (q (q (q (w 0x129406e83a90362 0x6241e585e11632 0x26b405040dd8a2a 0x29c42fb415b884a) (w 0x16bc2ae8205089e 0x43c21284cf0b1e 0x77400e81d70796 0x29bc297833d094a)) (q (w 0x76c31585910142 0x7621283a91392 0x2ddc49e81d30961 0x2dda087c54913a6) (w 0x4920c4c3850386 0x62425881f903ee 0xa8c069810f0c36 0xaa409e81eb094a))) (q (q (w 0x4c0d7850f08f6 0x157420083db07c6 0x2841c284cf0b66 0x4e00e842502b6) (w 0x109423d82970831 0xaac38a8156821f 0x16d40df8914824b 0x133c2028213024a)) (q (w 0x78c21280a1070a 0x1014521801d021e 0x28421285af03c6 0x16f2092c01d021e) (w 0x29ac2de415786ba 0xd9c0ab829d07d6 0x2f2c02584b7024a 0x83c10a855d0816))))) (q (q (q (q (w 0x43c0d7805500b2 0x2842678389003a 0x178c005404b884a 0x12d202cc425173a) (w 0x85402c8705093a 0x740048213041e 0x12c21280a1099e 0x6f42c440598026)) (q (w 0x186c151825f03be 0xaa409e83a703d6 0x12c02c81af08f6 0x109405084cf003a) (w 0x102403040138026 0x89200ec0430a0a 0x76423a404b9346 0x62c42d40598bb2))) (q (q (w 0x5440a380a19072 0x42407e815e821f 0x49648b810f0bc2 0xf3408786f3122d) (w 0x38607080050012 0x245a09ec5d905ed 0x49456c84350216 0xda44b3410b821e)) (q (w 0x148c14f89410dda 0x24fc27189390622 0x2394092810f15b2 0x55c1b2810a82af) (w 0x43c26f83c906be 0x55e23c89168217 0x1324472410b8216 0x2b6452383d51296)))) (q (q (q (w 0x3d428b810f02ae 0x250408588b90526 0x2b6449f81250dda 0xda4467810f02ae) (w 0x3f4378410b959e 0x205c1b1807682b7 0x43c0858b1f12fa 0x2b3a03bc91702ae)) (q (w 0x984060410b86c6 0x1abc0cc4157886e 0x1dc08780090222 0x282088c91708f2) (w 0x43c0af85ed01ca 0x28648b847901c2 0x1bb430b8373019d 0x17c0c3836900de))) (q (q (w 0x24c444080c3019f 0xca438088cf083e 0x42c55c84210d72 0x28407c88e5024a) (w 0xd9c45c40e1821e 0x245a070c0a101c2 0x44431b80ef0e0e 0x2ae4467810f01c2)) (q (w 0x245a070c1250216 0x1dc07089590c16 0x42448b40778142 0x61a03bc0a100ee) (w 0xa2428640a1811e 0xf5c02180e512fa 0x1ae430b8261019e 0xca4210841f0e02)))))) (q (q (q (q (q (w 0x233c324806f013e 0x240028363030e 0x1dc49888810186 0x245c45c80f911ca) (w 0x17c1b486ed09e2 0x1dc050898880ef 0x1de1b380f911ca 0x1de03b813f0b3d)) (q (w 0x270204fc1090025 0x11ec2f6407780ee 0x602f800081c3 0x1a5207cc05f0d59) (w 0x17c079410f80be 0x44602f81a881e7 0xff2092c05f025d 0x17c30b412f80be))) (q (q (w 0x17e02f827282bf 0x2b61ec80ad068d 0x2ada0c4c5d10625 0x7041cd418b8502) (w 0x6662e885a8832b 0x22aa0d4c5cb07f1 0x136a0dfc8c10bce 0xbc22741c38796)) (q (w 0x756214838083a7 0x7420edcafd0dd5 0x276a0a9c1530282 0x276a0efc11506d2) (w 0xa4447041e3822a 0x28bc31d88e508a2 0x1734318819f022a 0x77c0f186ed0bae)))) (q (q (q (w 0x1e220efc1150a12 0x2d20f1c86f0b96 0x2d615f839106ae 0x7ae46e81371181) (w 0xeea0f7c4e7060d 0x45c17041f784f6 0xab208bc293114a 0x14e435841f9861e)) (q (w 0x7f4100860301f2 0x44207cc1a70526 0xc7c27681fd0402 0x5b20ffc41f0d7e) (w 0x4145ab40f381e6 0x83e30e83d8841b 0x180a112c293045d 0x3ca113c2b705e6))) (q (q (w 0x71c0e586b1024a 0x93c128820103fa 0x111a079c41f0dd2 0x1c641ca4125812a) (w 0x7241d982c10442 0x6940e3860907b2 0x14d4128824f05e2 0x1eac3748321024a)) (q (w 0xe0420f87390eb2 0x1bc00884ef0902 0x7fc3f041a58bb2 0x806136826906e2) (w 0x15442f885af0275 0x6942aa8437074a 0x49417882010c12 0x94011806f0022))))) (q (q (q (q (w 0x107c37484810eb2 0x4a41c087ab0a6a 0x48c035847d0bb2 0xc542aa8a18824b) (w 0x69617881c90c12 0x230404a858d11c5 0x1bc277824f034a 0x107c37480250046)) (q (w 0x25413e88e2834b 0x25603788dd0fc6 0xbc430485551389 0x6941308277012a) (w 0x3ec2408739024a 0x48c01084610252 0x25623e85d900d6 0x156419785f70b8d))) (q (q (w 0x1ce434e80e9023e 0x12042b6817502f2 0xf24202840712be 0x2542f08bc5031a) (w 0x34409185d90592 0x25f401084a908fa 0xd9c0c2836309ba 0x1bc0438097095e)) (q (w 0xda4376810d000a 0x25e23984a4812b 0xbc413185250595 0x72404d41258bb2) (w 0x1a0c13b83a50672 0x187434e8bc90b16 0x48c09283d9065e 0xe341d484af12fa)))) (q (q (q (w 0xe0439c878b012e 0xd9c03580050902 0x265423e85d909ba 0x50c09483690dda) (w 0x2541b1818701a2 0x1b7c155409b821a 0x4941ec41a585c6 0xffc257861d0246)) (q (w 0x1764240873900d6 0x149c065422188fa 0x8ae2ec8a0f00ea 0x7c0d2812b0441) (w 0x4a40688005071a 0x4ea095c4dd0952 0x17e411585af04c2 0x10dc1d2887103ca))) (q (q (w 0x176420f86e90716 0x1c7c27b8190834b 0xc8403a822b0fda 0x18242aa838b034a) (w 0x1ce409283d90c3a 0x11f42ec806b0902 0xf0203ac1230252 0x8042d882510406)) (q (w 0x154422389a1038a 0x18242aa80750026 0x10c0358011024a 0x1d6439c84a508c2) (w 0x14d420f86e90902 0x176409483810f56 0x94203ac12308fa 0x154434181c50456)))))))) (q (q (q (q (q (q (w 0x7242aa861d0672 0xbc4100860907b2 0x11840218013088e 0x1ba42408759094a) (w 0xe043d58535083e 0x64623e85d90252 0x69647081a10fd9 0x111c15d85af13dd)) (q (w 0x9dc10081fb11ba 0x12043ac84ef09d2 0x107415d41e58bb2 0x6440d281e5141e) (w 0x1d643d5853500ea 0x118409184810702 0xe2c09584a5095e 0x50c094809b0952))) (q (q (w 0x4423e80d10bb2 0xd9c03583690dda 0x13740c3812706c6 0x1d60868095132a) (w 0x24e433f87b90df5 0x102c20482610c3a 0x2dc2418609048a 0x232c03382f10172)) (q (w 0x1c3c49d80db11c2 0x3da04dc3810f56 0xb7c06380010d8a 0x4ae37681cd098e) (w 0xdbc176893503fd 0x16bc2fe419185e2 0x19540c88a790b2a 0x7ec01f812b0696)))) (q (q (q (w 0x1e2c27782fb034e 0x107c37c86e90702 0xfe37683ab00d6 0x2de05f840d016d) (w 0x1ac008803f0135 0x98422786ed0756 0x35c12e403f816e 0x14001840b0812)) (q (w 0x104430a88b48137 0x13e404d80b900ce 0x25f422780b7007e 0x4540bf84af0952) (w 0x49c1b1836706d2 0x265403a802f030e 0x37201fc10d012a 0x2fe27c809b8026))) (q (q (w 0xae40638561021d 0x18244a082df0392 0x111c29a82f1137e 0x1be40d38711048a) (w 0x2e43ac87ab0dd2 0x12041c0841f0b62 0x4c0b08b6300ce 0x440028003040e)) (q (w 0x61c09383690dda 0xd9c03584af0952 0xb40e284a508c2 0xbc05b82610752) (w 0x25f405f899500ea 0x43404a8363007e 0xce455a81d08023 0x176414985e7045e))))) (q (q (q (q (w 0x169c0a18a7f019a 0x118405f8011012e 0xfc1d4897d094a 0x1ac1b18127132a) (w 0x1bb404a8367030e 0x46086800506d2 0xfe0c381430c75 0xfc03ac0870a11)) (q (w 0x4341d480970022 0x110c339403f800a 0x1f8c47288dd11c6 0x9dc03786d91182) (w 0x111c3a28328812b 0x44c5b1819f018f 0x6144ca86ed01af 0x1184008812706d2))) (q (q (w 0xea425283cb0026 0x61a01fc03f021a 0x44086803f00ea 0x19941b18804807f) (w 0x44086803f0136 0x1d60088074807f 0xe1c402863d08a1 0xd8c1b3806b0022)) (q (w 0xda43768187024e 0x142206ec10d00ea 0xdc1f7410f8022 0x18ec0a18097134e) (w 0x265406e8985021e 0x1d40c3836906c6 0x43400280030a32 0x14f201bc03f0022)))) (q (q (q (w 0x112c25284610576 0xf244d383ef00ce 0x12043ac81270006 0x4431d814306b6) (w 0x26541d58363030e 0xda4376810d010e 0x117c32b4075807e 0xfa42d785eb0646)) (q (w 0xc40ca80070516 0x143c05c80bd082a 0x1cb40f0403180ce 0x2d0c1c584b9078a) (w 0xd9c01f80050062 0x18ec0a1804306d2 0x21c4ca81870022 0xdc252848d00ea))) (q (q (w 0x7045d74031821a 0x35c2ca8217045a 0xef422c80670816 0x11842468031048a) (w 0xda43768003094a 0x50c021835b024e 0x61c00883630c76 0xdc0868087132a)) (q (w 0xfcc228403180ea 0x85c5d785950672 0x102c05b81950532 0x1bb422c838900ce) (w 0x57a06bc8050c76 0x90c49688e101e2 0x131c1a381a70492 0xffc14684b305b6)))))) (q (q (q (q (q (w 0x11b4253802b092a 0x37620f86f90dda 0x19c05c824501ad 0x7c1cf80dd0716) (w 0xd6c02180750062 0x44c31d88050286 0x265437681270756 0xda41b1818700d6)) (q (w 0x434001808706ce 0x142401b803f0022 0x74c4be40118022 0x4430a89db0776) (w 0x65c2e1401f8132 0x4415f801f0063 0x276c44382be803f 0x10fc25e40378022))) (q (q (w 0x8426a84150b36 0x4ec09a8006807f 0x14645678985050e 0x4140018551007e) (w 0xe043c580250046 0x8426a8415046e 0x29742ec841f0dd2 0x53400f818d0116)) (q (w 0x1bc13080890dda 0x19c06080370172 0x276c01782bf12fa 0x1eba01fc0110776) (w 0x135420a803f0bd6 0x30425780370042 0xafc4be80670172 0x441dd89db005e)))) (q (q (q (w 0x15c41528564807f 0xafc05783550216 0x2b3a03ac3390022 0x1ce45e283c90ab2) (w 0xa1c03a818d0902 0x5e40748233000e 0x29742ec803f147a 0x1bc044808b0dda)) (q (w 0xdb403380b90182 0x7c25784ad12fa 0xeec01782bf006e 0x1a00fc01113b6) (w 0x3040bc81f10466 0x834053817c806f 0xa1c00380e9026a 0x30425781050202))) (q (q (w 0xafc4be8067005e 0x11201fc0110776 0x10f4267857101ea 0x8cc1728217051a) (w 0x58c31980370672 0x8c002800306be 0x22406082990dda 0xeec15f80670172)) (q (w 0x9441c986e2806f 0x155c27781cd02d6 0x2e44022407580de 0x1ba411b85bf0b1a) (w 0xfd420f8449082a 0x4c04d854f0ae2 0xdc0358075088a 0xb2401f87af159e))))) (q (q (q (q (w 0x14001802101f6 0x12bc1b68105003e 0x984012802300de 0x22437685d90182) (w 0xbc05c808b14ba 0xeec15f897d00ce 0x7e00889db0022 0x276a010c0110775)) (q (w 0x860088021005e 0x88c33f84d70c45 0x2dc22282610aae 0x10dc01283a9093a) (w 0x12bc1b68afd0042 0x29744be840b12be 0x12a41228acf1346 0x4400f83bb13b6))) (q (q (w 0x445b089da804b 0x13e41e58622805f 0xdb44be856504f2 0x2b3c4d18a5d095e) (w 0xeec4ed84a9048a 0x14ca01bc011003e 0x153c2908199079e 0x6f403780230afe)) (q (w 0x167408f835d016e 0x4c0ba857101d2 0x8421b844d02c6 0x103425783bd057e) (w 0x91456789a314ba 0xc2b283bb0952 0x19fc01b8445017e 0x1400f8afd0816)))) (w 0x4144be8025005e 0x11c01113b6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,14429708423),(9,1058472920454709362),(10,10201292865),(12,1139543212648169648),(13,302090617444014657179289436186),(14,547235391754361879383183024242),(15,14430109831),(16,14429528199),(17,9002993010899213041799),(18,1098996519934574727),(19,36876702119275415650828335),(20,13826056343),(21,136351656902713),(23,118211594469511),(24,995415928601821341),(27,9298127403080458756199),(30,62265546468405657786728582),(32,16175046832),(33,995415378846400626),(34,12483543098),(37,1058462474557333643),(38,7822351841237635571851),(39,8043618172539877081231),(44,4501365885390727536671),(47,19084645348475511712807257684449959421792433208489828447322146),(48,936862535705043083),(49,61964384996719718646792331),(52,27588274331504902007929260826122971378877003341838),(53,1490998),(54,69823804979453883109982342),(56,1040453024387555530),(57,9335174030110165229682),(59,131952066846832),(61,10551893411576601034759),(66,1728663),(73,932332544376094859),(74,39881586497192808723753515737521061935),(75,8043748798918967836787),(77,1040449721489907826),(78,981870484969185307),(79,8671010164365583343730),(80,932332544376094865),(81,1117024664419754118),(85,139103053217907),(86,519971693201983498319590514710),(88,126456119214201),(89,986375190350094470),(90,626464158510017479866074693777),(93,837756396472057885),(95,8523364148686122827899),(98,214),(99,579421832443335023944329068570),(100,8080597252170094690443),(101,4501501000527783804954),(102,12483526714),(103,2654517267793317259445401568721459130641633983758694891538),(104,1278096),(108,8338914727845095194738),(109,15436316774),(112,64986330538815023928729714),(118,8117283551094819135627),(121,166076073970747066677830650324384831758350),(122,481918149437308975),(124,4125803938632862960797150828309796983362699270),(127,623994324020018697369575448690),(133,16107659376),(136,247605841542286926641138581510),(137,1245208),(139,11437499272096353927193),(143,1135011022429913265),(145,16644178040),(146,454658452452870151631466453316253363134511),(148,119859250856059),(150,15503794342),(151,517249969382001811363295634590735041962056),(152,138553096011869),(153,5276318300864011173935),(157,6125867125761287662359525789655054),(158,12550266959),(165,995392284404056200),(167,119859250970747),(169,1134994527674785853),(171,653098920910135345),(172,47152054978073312753049647),(173,8154429269961918849171),(174,544759510679549846363074363538),(178,102265051373683),(179,936859233143603340),(182,4501500966988316590094),(184,851282596369686643),(189,544749839051600474697813344396),(192,9298154428528460398742),(193,20106906185728307702653642489452511238),(196,12322906976431257542670),(197,8154442781860782784658),(198,102265118482547),(199,9335173996571838972018),(201,16912449561),(206,981870488928608284),(209,80273610948643),(210,15436218470),(212,69820078277728850099691580),(213,13355992209000642732067),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,85771705991302),(219,92918531571846),(220,95117554827398),(221,99515601338502),(223,56221765744897521483218970),(225,990912328974418034),(228,4501500985682296242224),(231,544757696220778661555605741707),(232,138550948626493),(234,227063781810286),(236,22482468974),(237,1058467422360150214),(239,909337),(241,8855364977177434046575),(244,2129900615736198756450881027457048),(245,981886977643372571),(246,7933054828629254725777),(247,4612231017211601191003),(250,12281446446),(251,97318524526750),(252,47454581666439546666410006),(258,8707921672962785812686),(260,792720405366407304),(263,1103448987036139576),(268,1139547609016713330),(269,6530696897876260675598),(270,12765696388745191309338),(273,4501514517922997461040),(274,36876517660845726235058231),(275,2268325381166692008924304796985109273558725959021574324258),(279,4501528034771206815794),(282,932331994083352710),(284,716158662482206859),(286,1067467472507117710),(287,332154474050080414630485831512801571553362),(288,10551893420373029634070),(290,132505379938449),(291,990903529056141451),(298,38884584291475454665116174380178227255),(300,486447589735653418),(305,1116992772810154000),(307,119859250683968),(309,119857237172288),(314,1117024664486985827),(315,131951059410991),(316,4612235524109964730447),(319,810745251450986635),(327,8892253978219175354504),(330,8117274542246364078220),(331,15168348274),(338,4612231017211802509372),(339,23623073872),(343,819754100241612915),(344,856730678146176996341057290266),(345,837769598262722675),(349,12765696388194831515674),(350,14631010394),(351,1294492),(353,1558295503815794717),(355,614073271218700780017092542486),(358,4501487489178407657542),(361,8523364149783822516369),(363,16644276344),(372,100949364703452945399201806),(378,71335294236808805858263178),(380,80274013634694),(382,267427390608980068933149515790),(383,8523364152535823220878),(384,856691383370994500845236084767),(385,8486470661086043594866),(387,4612231017211601191004),(388,109411771653779054783848495),(395,9150404801458388541468),(396,121509995208846),(400,12322920481182758518798),(401,15705358563),(404,27918286958),(406,12322920480632667160590),(407,563016481593212984),(408,14430077086),(409,716158662482223246),(421,1116994974383554617),(423,8855234388181939994758),(429,119859250921595),(437,36876480744811541320515610),(438,16644292728),(447,36876702119279263874621505),(448,27716960366),(449,7932928700348475007112),(455,9003029039695694815346),(464,14020088508102268903484),(466,131955220938833),(472,6936818031167041331340),(477,1294480),(479,968360241816281229),(483,1062978720179241074),(485,120410953375858),(489,968388832742547601),(492,549505682778210360),(499,9335151499467107565724),(501,134155586650226),(502,1053962173599563979),(505,36876296263860555367178266),(509,563013732478443580),(511,134154512908402),(525,132505379897520),(527,28992028782),(528,28186722414),(529,1630431714076123171),(530,129208120270962),(531,1117027411990839411),(537,842271545871089778),(538,15705333875),(540,16711868574),(546,15436333158),(548,134705409843314),(550,981901281160478835),(552,15704719466),(558,131955422773392),(564,4206317070399232958482),(566,118211795902578),(569,119860928594035),(573,118211661160562),(574,13825605710),(576,28723593326),(578,28455157870),(580,86871217619078),(581,1062978718434410635),(587,206716307144808),(592,990894732963119243),(607,309521584070634994201329623095),(608,235303206764635),(609,69823399115032921807872115),(610,14020088513050138345532),(613,4501528034771206946898),(614,549505682778234983),(615,129207784546474),(616,109412029908202684592807978),(617,1139531116342132890),(628,4501469454986473979918),(629,309519165923766794971811274812),(630,4501500982933449949210),(631,4501469454986541129742),(632,131955220668463),(633,1058459725644046478),(634,1116992773749678110),(635,549505682576826424),(643,24181431311148993462222862),(644,1245328),(646,544756488992145071750031548561),(647,16644677784),(648,986406529451376754),(650,15705260155),(652,15436898419),(654,136355884990579),(661,9335169523761758765171),(665,14631026778),(666,25233924197),(670,14630977626),(673,995410430440046736),(675,7018540703686016792522789256478746),(681,4612231017211601059900),(684,1504264403250921486),(685,856711332491913247970353102922),(687,481935743771099215),(690,16912728188),(692,1135026963468754974),(694,1139547061006073971),(696,15704768618),(698,76170444040882567483965588),(700,1085497268072366249),(701,129206643695786),(702,4501500982933450014746),(707,1585399020431048783),(711,74962256311735308865028210),(720,563012083009585200),(725,1053962173398212751),(734,990895282718982284),(737,121510733349021),(738,74960116241692341310070841),(752,986406526230118514),(754,1058472919582457970),(755,4243246565901516333082),(756,14020088512500852293692),(758,64987511238522682488291475),(759,1058472916428152946),(762,15704752234),(767,8486470663288824971398),(768,2535603291075452371180973009010735),(770,72543149920050339568640070),(772,549505682375508024),(774,37783101309053563100954672),(775,8080642265625910141042),(776,569518312461471699435135221875),(777,124255217016946),(778,990912328974811250),(780,1040449725315375251),(784,8670956121169920614514),(793,544759510679549846363074297994),(797,1278104),(798,36876480731300742438445082),(800,7674534667329509376140),(808,138553297944777),(810,91277847448039477437923375),(824,8117274542246028517515),(825,264946674421302480245042307086),(826,1499182),(846,16912613500),(862,3514655),(863,3547451),(867,39216688545572550453213186462703657100),(869,990895282651816076),(873,968361341193633816),(874,132505983885488),(875,792713258406576143),(884,3547439),(885,1058460275534569670),(886,1425454),(888,995413729243398294),(889,986406529988247702),(890,8117283551094550700171),(891,8043748777478558138458),(892,3547447),(895,1121528814205984976),(899,986406526230118547),(902,80273610948709),(911,1139544862318362829),(913,127008761258150),(914,14832722120),(919,7674552679528794251400),(924,3514703),(929,968361341193633856),(935,1035908187906162790),(939,995415378242396298),(940,3514715),(964,1080944184179867760),(967,12765628834750780792858),(973,3416435),(978,16711868620),(980,1116972981198831736),(987,1053922586415644778),(991,9150666051479267770566),(994,941338644119191692),(1006,67077793349711),(1012,1558295504352665629),(1026,12483493946),(1037,936828446481719311),(1076,837749804301860922),(1079,927821796849270862),(1083,981864992377716826),(1084,102262836715584),(1089,1139541013624946888),(1091,995415928601813145),(1093,1134987379708313724),(1106,11437499272096421175334),(1159,916112505551872189364672282651),(1182,8707921672960638042284),(1194,12322920481182758551622),(1199,14228791499),(1209,932357836364963985),(1210,3449209),(1214,14430077081),(1218,8670987639222433071242),(1233,116562259992721),(1242,8043618165941666365563),(1244,8486470663288824971407),(1261,1294488),(1272,80273610948672),(1273,6862904954082770862138),(1275,1040449725382910154),(1289,3416445),(1308,990912328102273181),(1318,37783396492999086157127754),(1321,3449203),(1322,792727552393306248),(1323,9150553451042148909206),(1326,13825720398),(1329,1053941280395296874),(1333,1135043461982617789),(1339,91277958146518317667762190),(1340,1117021357562339383),(1343,13825704014),(1344,128658296397871),(1345,927828388952268815),(1348,129758144315491),(1349,1058459725644292241),(1353,129207784136843),(1356,32644945066126123295170586),(1357,139104060407925),(1373,3481963),(1376,11585073225236054728730),(1379,3416427),(1380,138553096110173),(1383,16107421808),(1398,3449191),(1401,968390482010407111),(1406,1810641),(1407,990912328102027403),(1420,118211594494102),(1423,120410617782426),(1429,15532708012446477598770),(1434,1040449725517127830),(1455,11677319193),(1457,128656685785135),(1465,72543223806133316550246540),(1471,1040449725516660871),(1473,74961333870937287085834423),(1490,1085496717980950733),(1506,986399382491603098),(1508,139103053611165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x185430f82750995 0xdc22280bf0046 0xbc230867f0aca 0xdb457e8105004a) (w 0x25f4205895f095e 0x29741228acf0b96 0xeec4ed84a91346 0x125a011c011003e)) (q (w 0x153c2aa83810f56 0x25f408280bf03ae 0x2b3c2e584af06da 0x12a44d18a5d048a) (w 0x4400f83bb13b6 0x11141d484a50892 0x1854003814f099a 0xb44535842706b2))) (q (q (w 0x41415f80230c3a 0x257c257836d15fa 0x276c2548245159e 0x8e008801f0776) (w 0x1ce4137818911b9 0x1bb403784810b42 0x75c1b08571005a 0x9e422283a901fe)) (q (w 0x12bc1b68021086e 0x29741228acf0b96 0x2bf451c83bb1346 0x159400f84a912be) (w 0x1c4ed810506aa 0xafc011834d06a2 0x11cc5bf40078022 0x197413c8007088a)))) (q (q (q (w 0x28e41aa85650a66 0x41415f80050046 0x257c257836d15fa 0x91456789a314ba) (w 0x7c1dd89db0952 0x1d642ad40078022 0x3fc2b883cf0902 0xea42528461089a)) (q (w 0x14cc32e8279088a 0x143428a390aca 0x257c257836d020a 0x91456785cb0816) (w 0xeec25489a314ba 0x25f42068afd000e 0x444ed82bf003e 0x1ac112834a800b))) (q (q (w 0x154401781dd08c2 0x125c22285550752 0x1eac197861f04f2 0x63434483810aca) (w 0x1431986150a3a 0x172c003817d01d2 0x10342058a5d159e 0xdb412289a312be)) (q (w 0x2bf425784a912fa 0x7c4ed82bf0776 0x1362001c0030022 0x1222002c479028e) (w 0xafc001800515fe 0x1592002c2bf0062 0xafc23c814709a6 0x461f0897c800f))))) (q (q (q (q (w 0x276c00180070912 0x3a408f401f800a 0x8602e867102f2 0x15d2008c01113b5) (w 0x17b44438177058a 0x4424480e508f2 0x19b415f89db0006 0xafc002801f0166)) (q (w 0x54438340058006 0x2e9411f40118212 0x15641c6878912fa 0x17641b381b3065a) (w 0x1c8c12a401f8dda 0x7c1e48bc5130a 0x120411787390c3a 0x1bc23085d9035a))) (q (q (w 0x61c37986ed10de 0x1b4c14983690142 0x1ac159800f0226 0xd9c0d0819f01b2) (w 0xc4f881b310d2 0x2f12007c0050022 0x40c0c38053095a 0x4b42e180ec803f)) (q (w 0x45c0e281cd11c2 0x7e420f82ef0df2 0x77c284823901de 0x8e1b486ed0226) (w 0x70c2e183bd02cd 0x20402e806b0046 0x7c284880506ce 0x6d2007c005001e)))) (q (q (q (w 0x34408181870102 0x44001800f0c76 0x50c0da400f800a 0x440078155003f) (w 0x942002c003000a 0x1ce4374832102ae 0x3e2ec8481083e 0xaf419683cf0be9)) (q (w 0xc5c056883c8047 0x238a012c06b0336 0x1b1407b802502b2 0x8c03e80790002) (w 0x37c06185ef0846 0x120439c838d057a 0x62ec84851576 0x187421382b5044d))) (q (q (w 0x74416b83e70a6a 0x179c0d381fd0672 0x41b582930c7a 0x10843d586f914a6) (w 0x176429d8381083e 0x140018a7f0bfe 0x1ac0938115019a 0x37c252863b0952)) (q (w 0x15b40e885e68003 0xc642028a810c26 0x268c21884f30646 0xe2c257800105a6) (w 0xd9c0358b190952 0x1bb4066817f030a 0x18ec08180d106d2 0x140b080df024e)))))) (q (q (q (q (q (w 0x27c1c680228003 0x8e23d8303094a 0x66c4108833019d 0x220a012c6bf0df2) (w 0x238c0fd85951632 0xdac0e883c908c2 0x6fc16187e90f1e 0x94415826b013a)) (q (w 0x107c39c87590046 0xaf406184a90902 0x29fc03785d9036a 0xd9c050818700d6) (w 0x33400280030002 0x40c06883690dda 0x16cc4be40018c76 0x181a011c8e30b2a))) (q (q (w 0x72c29080f908ca 0x20dc4528a93038e 0x8c0cd833b06de 0x10840a986f914a6) (w 0x15c2f3836b083e 0x49c31e829300aa 0x29fc16980da8047 0xda437685d90bae)) (q (w 0x9631d810301a2 0xac2016c9a30861 0x2b243dd8759098a 0x16e41c0848103a2) (w 0x166c11e8b730b5e 0x2e401a838b082a 0xc61f985f4805f 0xc201bc6850672)))) (q (q (q (w 0x102c2ca803703a2 0xb401783bd0716 0x9401184a9003a 0x1bb40668005057a) (w 0x49c1b3806b06d2 0x61c02a804900ae 0x40c06880010102 0xba446c40018c76)) (q (w 0xe3429e8451002a 0x33a00ec4a50952 0x21a43db863d0272 0x21dc4f8870d0346) (w 0x1afc00e846f08da 0x120420f87390df2 0x1bb45b180050006 0x760c3806f06d2))) (q (q (w 0x6cc3db863d052d 0x74093813f13e6 0x1ac00183690dda 0x1d0a00ec00106ce) (w 0x8e08186f7002a 0x1bc404f817102ed 0x11bc07380e31372 0x544f88333027e)) (q (w 0x8c00e84a90a7a 0x41b380050006 0x1e94163401d8712 0x961c4806b0526) (w 0x1bd40bd849b07fd 0x77c012804308da 0x14f40898805002a 0x8e402e80ef0206))))) (q (q (q (q (w 0x1400e80090282 0x23a200ec00106ce 0x96253802b015a 0x7140e684c311c1) (w 0x107c37c8025022e 0xda400a81df0dda 0x8c29e8113100a 0x140778103010a)) (q (w 0x74047836700d6 0x27c42548014804b 0x9411c833310ee 0x14001801d011e) (w 0x13cc3db401d8002 0x175c00d81ed0406 0x27cc4f886ed039a 0xccc1b4874f024e))) (q (q (w 0xc11c82d3030e 0x6e047836700d6 0x8c4d1806103d9 0xe200dc0050036) (w 0x9605c80bd03e6 0x92015c141039d 0x2ac28186510812 0x20402e802b0086)) (q (w 0x8e00181030046 0xae52b86ff0b0d 0x157c3038a8908a1 0x734470802b08c2) (w 0x1d4437c8a53022e 0xa4c1c0841f0842 0x13843ab8043081e 0x5446c811303be)))) (q (q (q (w 0x764196402b8a7a 0x1142016c06f0792 0xd742d985b90c0a 0xe3401684150476) (w 0x5d416780d5094a 0x2345af802b02f2 0x77c4f888d9030a 0x44c4028015004a)) (q (w 0xd9c03580030a7a 0x7400d80230472 0x40338385000a 0xae09f8294804b) (w 0xfac3d485c5041d 0xce41ae85e7031e 0x1ac0ba817d024e 0x21a40d989f106ce))) (q (q (w 0x166c12c402d8006 0xfd43db84150406 0x6bc434886f099e 0xc01588770366) (w 0x19c11c801b000a 0x1eda017c3690dda 0x164c149834101ea 0x6cc0d788691116)) (q (w 0x1afc067403193e2 0x21f4497841f0df2 0xa4c07a8b6311c6 0x23242af88cc806f) (w 0x118417a8037118a 0x5cc19c81710bda 0xc4061813f01ca 0x1d5c0218501081e))))))) (q (q (q (q (q (q (w 0xda4376802f09c2 0xd9c0358003004a 0x7400d80230472 0x960008067000a) (w 0xbe434802b1009 0xce417a80370dd9 0x30c09f86cb06d2 0xd3c36b81888063)) (q (w 0x12041b481210e72 0x542c9802d14c6 0x6c40dc81b703c6 0x6cc0d7886f0376) (w 0xc018887713e2 0x6c1b3806b000a 0x5a434240318472 0x1804037888b030e))) (q (q (w 0xda4376826f0ce6 0x78c2c9802d14c6 0x6c40dc81b70f12 0x6cc0d7886f0376) (w 0x14001887713e2 0xb611c836700d6 0x236410c81a911d5 0x5428780d308a2)) (q (w 0x5d419c82f50a7a 0x1dc23d830306d2 0xb409f86cb0056 0x914205802f0062) (w 0x9421b84090802 0x8c11c800300ce 0x4002801d0036 0x10842908b2a804b)))) (q (q (q (w 0x17e401b84f1130a 0x5d40bb80a90672 0x118423d80d50526 0x2c641de83c30dda) (w 0xccc09f838b06d2 0xfbc1b3806b0186 0x52016c239000a 0xb443b89f112fa)) (q (w 0x8e400d80050006 0x544be8804802b 0x1400e801b0046 0x2aa00ac0250002) (w 0x54021850312fa 0x4002801b004a 0x5040494015803a 0x10d40ed897c8037))) (q (q (w 0x2cd403683a308f6 0xc16a84ef034a 0x106a00ec6ed0a12 0x7413082770daa) (w 0x4fc0c384a900de 0x6c1b3806b05f2 0x40c00183690dda 0x4fc01e401d8a12)) (q (w 0x40c00182f90006 0x187c1ec40238a12 0xe9437f8123024a 0x1a740c08321081e) (w 0x12042a18bc90e72 0x184404b838d073a 0x61c2ec806b00de 0xda40a086ed06ce))))) (q (q (q (q (w 0x10c23e80230012 0x14240818003003a 0x48c17881c8803b 0x16e413b8095095e) (w 0x2411d835d0b66 0x11f41b486ed0bb2 0xb3c19c836700d6 0x61c023817502f2)) (q (w 0x1400e85090206 0x400a80230282 0x99403483f2804b 0xd2c1758a790276) (w 0x14d41ec857904c6 0xc841c684a50892 0x107c3d587390dd2 0x48c30e83810902))) (q (q (w 0xd64039871f0016 0x11f41b486ed0bb2 0xce4037836700d6 0x16540ba8179059e) (w 0x105422e843700a2 0x61c0238053004a 0x8c28481030282 0x540028001003a)) (q (w 0x1d4409882a6805b 0x1bb423e85d90702 0x9420a843706d2 0x5040c3804700a6) (w 0x7401185090206 0xbe00a80050002 0x1c7c01684af0a39 0x9420a845d005e)))) (q (q (q (w 0x5d40bc82cf00a6 0x14240818187008e 0x8c0a08005003a 0x14244be8001002a) (w 0x17dc13b4023802a 0x4cc218402584c2 0x10344fb81a5004a 0xbe401584070826)) (q (w 0x1bb41b3806b12fa 0x7401183690036 0x400a85090206 0x20a2000c0050006) (w 0xa5422640158176 0x6e1c48409081a 0x761ac83570015 0x1429984370599))) (q (q (w 0x8e000838d14ba 0x187c56785cb07f5 0x4c2b685650682 0x102c1b680230ae2) (w 0x12a44be84af048a 0xeec4ed810715fa 0x29740028533008a 0xed400183ad0002)) (q (w 0x15c425f80128047 0xdb456782cd0b96 0x12a42578029048a 0x29741dd89db086e) (w 0xed400183ad071a 0x37c22640258aca 0xd04012401b8036 0x1429980450aca)))))) (q (q (q (q (q (w 0x96011806b0002 0x1162014c5cb159d 0x2552015c40b0b5a 0xdac39c8a53121e) (w 0x7ec01484810842 0x12a44be82450af6 0x81429084250526 0x9416685710056)) (q (w 0xed41d6802300d6 0x276c21b8003071a 0x1429980450776 0x17a011c00114ba) (w 0x1eec55d85710356 0x18942ef870f0f16 0xdfc00985390c4e 0x18240e48381090a))) (q (q (w 0xdb417884bf07b2 0x961a089db095e 0x15a409b8a990ce9 0x15c41e7859d09d6) (w 0x159423085330026 0x9e4222802500d6 0x14cc2b28341159e 0x964ed84af06da)) (q (w 0xae1788a9b07b1 0x276c25780030145 0x19fc22487be805b 0x94015806b005a) (w 0x12b415f84a50036 0x91457e84af06da 0x102c1fb84a90776 0x82200dc9db12fa)))) (q (q (q (w 0xce402781c904c2 0x1ac0ae817505e2 0x47408380fd0236 0x11415f80050036) (w 0x12bc1b6802314ba 0x276c4be840d15fa 0xeec12280290002 0x44ed84a914ba)) (q (w 0x8e1e385708037 0x960df805903e9 0x942f782cd0ae1 0x10dc001838d075a) (w 0x140f58a5d0a66 0x5d4256801b1096 0x103457e817d0672 0xafc4ed80e512fa))) (q (q (w 0x5d406f84a50002 0x3944be8afd081a 0x172c15f89db01fa 0x6c1dd824511ca) (w 0x109a012c00114ba 0xce40ae868901d2 0x2e0c27381bf0aca 0x14cc15f84730fba)) (q (w 0x172c425800503d6 0x44ed84af095a 0x19cc01184448057 0x9fc3768a83004e) (w 0x13c02a820904c2 0x5742de80e90242 0x2974299804513b6 0x8e1dd82bf00ba))))) (q (q (q (q (w 0x23942e5858f018d 0x1ec088402794ba 0x79c16c86bd043e 0x12042be84ed0446) (w 0x28c2ab84f700d6 0xb61b685cb088a 0x1bc2b280b50411 0xfcc0b684e70dda)) (q (w 0x3bc08e811b0fba 0x9c2b88461094a 0x8c19c802d0b1e 0x14cc02284370056) (w 0x212c00281eb11be 0x6c12288e50b96 0x122402e803b14ba 0xeec15f8003004a))) (q (q (w 0x12bc1b68afd095a 0x44ed897d0816 0x1bb4109857a8047 0xe3416680590ae2) (w 0x276c21b897d0046 0x212c52e80050a66 0x401284890036 0x44ed84a90006)) (q (w 0x276c1e983ba8037 0x2c200dc01b0002 0x8e000836d0006 0x15140fd8521099d) (w 0x1bac037838d09d2 0x175c2108aed09e6 0x206c53b4025839a 0x73401285710caa)))) (q (q (q (w 0x107c374802300d6 0x111402286ed0bae 0x12b4254838b00ce 0x415f801b0776) (w 0x15945268ace8047 0x341ab82d1071e 0xcc14181f70c66 0xc642b883230792)) (q (w 0x2a2c4b980b9017a 0x18424480230122 0xdb422280050006 0x12b4254838b00ce) (w 0x415f801b0776 0x276a011c00113b6 0xd9403540258002 0x180c10182930dda))) (q (q (w 0x2b1c2b8852309a2 0x187c2ea83290f36 0xa1449e402786da 0x155456785fb0506) (w 0x146400d8497099a 0x9c2cd861f0776 0x1eac2b2836d03de 0x297422285d503aa)) (q (w 0x11400285330046 0x9fc05e40278002 0x10541ab85ab07ea 0x80c2cd86ed0d8e) (w 0x148c1e784d10b06 0x175429980450ae2 0xafc1dd806714ba 0xac2d9852a8057)))))))) (q (q (q (q (q (q (w 0x12a4256897d1792 0x17541948ac7004e 0x1415f8a5d088a 0x94011801b0002) (w 0xae07e8302804f 0x16bc2b28279159d 0xdb41f184150b66 0x13d413081c8805b)) (q (w 0xce409380b10a1a 0xc042ad82bb1096 0x25f40168571079e 0x175424087590006) (w 0xeec02e836d088a 0x10c00d85ff08c2 0x29740028533008a 0x8c012802b0912))) (q (q (w 0x401382bf0006 0x1bc27786ec805b 0x30405c826104fe 0xbe02e80e90232) (w 0x5d4027811d0171 0xb4083806b005e 0xeec222848900ba 0x415f801b0006)) (q (w 0x9c01580050086 0x10e2011c023004a 0x102011c0230002 0x13843ee8acf0506) (w 0x7a2012c07114ba 0x21ac541849701e6 0xd0c1a087ab1096 0xe0413085370452)))) (q (q (q (w 0x2f419783070aa6 0x9437680a50bb2 0x10c257836d0c3e 0x19c201807114ba) (w 0x2f241c580450aca 0x6c00080050006 0x8c2548009022a 0x121c234402789c2)) (q (w 0x2b1c10e82bb0b06 0x166c24083290eb2 0xfd42e883cf082a 0x2429d85ef0ae2) (w 0x297429981270186 0xa42d78570805b 0x16e45b9402f8ba2 0xd940f780a50aca))) (q (q (w 0x8ec01785e700d6 0x297419c80030b36 0x1ce43ac85468063 0x125a01bc5d90982) (w 0x17ec2b285550c3e 0xa44ba82830032 0x1ac56085e70e06 0xfd401b86ed06ca)) (q (w 0xb401884150792 0xdb42528a5d071a 0x186419c80450a66 0x5f4257812701be) (w 0xe2c013806702ea 0x6c0008005095a 0x8c25480fd0012 0xafc00083bb01ca))))) (q (q (q (q (w 0xa0c37640198002 0x13c32040279532 0xeec15f85bd02fa 0x10fc21d812e8053) (w 0x284c231884b00b2 0x32c1e785370682 0xdc18385530652 0xe3409386ed0bb2)) (q (w 0x4842528173004a 0x297427083bb023a 0x159430f872500e2 0xdb415f84ad1792) (w 0x5c007402d895e 0x21ac0f582410306 0x1af41a0838d1096 0x13042a984a50a6e))) (q (q (w 0x5cc2ec811b060e 0x1bc041804f0dda 0x10c0c5802d0172 0x2f24038856514ba) (w 0x6c01484e10e4a 0x11425684a90046 0x12bc1b680050a66 0xc00c848900ba)) (q (w 0x3e00083bb057e 0x13845e485e90ac9 0xc242b84017857e 0x1434010859b0b66) (w 0x2b1c5098017082a 0xafc02e80450652 0xbf200bc5d90776 0x14342b8859b04c2)))) (q (q (q (w 0x5c02185e5082a 0x20c0278a5d0dda 0x1bc11a805300a2 0x14cc02280230036) (w 0x12a4256838b000a 0x122402e84af06da 0xeec15f80030032 0x8600783390002)) (q (w 0xf3c2cd80270b7d 0x91c2b88127082a 0x14cc02180130ce2 0x29741dd82bf00ba) (w 0x166c01781ee8027 0x1741238414804f 0x1bb2014c3bb057e 0x1c940b78025002e))) (q (q (w 0x159400980270052 0x4740908233003a 0x2e405e8a5d0066 0x3c19c802105fe) (w 0x12241c5836d00ba 0xafc1dd80450a66 0x6425484ad095e 0x6c00080050006)) (q (w 0x600089db0046 0x197c0e184fd0325 0x18ec4028143031a 0x44ed835b0226) (w 0x1784307801e800b 0x7b2007c0030022 0x332008c08f09e6 0xac4da8239033a)))))) (q (q (q (q (q (w 0x99c0cd81290022 0x12a404d800f0a2a 0x1408180010006 0x140c68164800b) (w 0x5443c40058002 0x1222007c18d0cca 0x19a400385710c42 0xafc022814f0cbe)) (q (w 0xc0008005001e 0xef4029872e8003 0x56c2e18489006a 0xf2c0e18511163e) (w 0xafc4ed8003029a 0x5e2002c0010776 0x524025805d0086 0x39407040078002))) (q (q (w 0xc2448433028a 0x3e15f89db0002 0x1bc222821b0181 0x165402d85e50816) (w 0xd84376833107c6 0xd7c035821500ba 0xd542b2865d0292 0xd3400580330a66)) (q (w 0x14007800706a2 0xeec4ed8001057e 0x25f2003c9db0952 0x16c11a8043082a) (w 0x52400280090006 0x415f800f00ba 0xe82008c3bb13b6 0x10dc0c487331426)))) (q (q (q (w 0x14cc08585bf0022 0x297403780070ae2 0xd542b283510672 0x16c11a80430b7a) (w 0x52400280090006 0x41dd800f00ba 0xa1c0604011857e 0x2c0198011048a)) (q (w 0x12841a8834d01d6 0x16c11a80430b7a 0x2400289db0006 0x3c02e80010292) (w 0x5ca008c3bb057e 0x1592009c0e9069a 0xce41aa85690c1a 0xf3c28385bd00fe))) (q (q (w 0x3ac4d18a5d0086 0xa1c21b810b0f8a 0xcc52a80b904c2 0x84402886ed0016) (w 0x1429981fb0416 0x17400980070ae2 0xafc00781490776 0x1f1200ac00113b6)) (q (w 0x2e41f689a301d6 0x2bcc02640178066 0x5cc031804301d6 0x5c005835102f2) (w 0x4c00a801100a6 0x3c0a4805d000e 0xafc4ed8001000a 0xabc19b40058776))))) (q (q (q (w 0x524105800786be 0x1941a883b10912 0x276c00080030382 0x3e00283bb057e) (w 0x1e0008013000d 0x7ba008c287051d 0x2974299859b027a 0x15c402580c90916)) (q (w 0xdb4008810b054a 0x12a425684af12fa 0x2c0198149000a 0xce41dd89db001e) (w 0xafc00083550aca 0x4c0048005000e 0x44ed82bf0292 0x102419385bc800b))) (q (q (w 0x1f1407583bd0716 0xcc00280510172 0x40a480130016 0x3c1dd82bf13b6) (w 0xe0c0f8814a800b 0x4c0ba800d0066 0x14244814501ca 0xafc4ed80010006)) (w 0xeec1df800f0776 0x41b189db057e 0x18a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h16 h43 h48 h59 h95 h96 h97 h108 h112 h114
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3922,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1037,(R u98 Z1932 98),(R Z2933 u59 59)⟩,⟨⟨Z328,Z4009,Z328,Z328⟩,Z1215,(R Z2114 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z544,Z4104,Z544,Z544⟩,Z1424,Z2375,Z3591⟩,⟨(R u16 Z725 16),(R u34 Z1723 34),Z2700,Z3810⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3941,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1081 18),Z1982,Z2968⟩,⟨⟨Z350,Z4030,Z350,Z350⟩,Z1268,(R u108 Z2205 108),(R u63 Z3269 63)⟩,⟨⟨(R u108 Z606 108),Z4127,(R u108 Z606 108),(R u108 Z606 108)⟩,(R Z1471 u31 31),Z2488,Z3641⟩,⟨(R u48 (R u16 Z797 16) 48),Z1782,Z2762,Z3841⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3961,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1129,(R u48 Z2020 48),(R Z3013 u114 114)⟩,⟨⟨(R Z405 u80 80),(R Z4050 u96 96),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u18 Z1306 18),Z2284,Z3341⟩,⟨⟨Z646,Z4159,Z646,Z646⟩,Z1504,(R Z2616 u59 59),Z3704⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),(R Z2802 u114 114),Z3876⟩⟩,⟨⟨⟨Z277,Z3980,Z277,Z277⟩,Z1182,Z2064,(R u63 Z3135 63)⟩,⟨⟨(R u65 Z452 65),(R Z4073 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1367 u31 31) u59 59),Z2329,Z3538⟩,⟨Z669,(R u127 (R u95 Z1594 95) 127),Z2665,Z3773⟩,⟨Z965,Z1887,Z2880,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3926,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1053,(R u98 Z1942 98),Z2946⟩,⟨⟨Z332,Z4014,Z332,Z332⟩,(R Z1229 u96 96),(R u34 Z2125 34),(R Z3229 u128 128)⟩,⟨⟨Z551,Z4111,Z551,Z551⟩,Z1440,(R Z2379 u112 112),Z3596⟩,⟨(R u16 Z780 16),(R u98 Z1739 98),Z2726,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3945,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1094 18),Z1988,Z2990⟩,⟨⟨Z382,Z4034,Z382,Z382⟩,Z1280,(R u108 Z2253 108),(R u63 Z3273 63)⟩,⟨⟨Z621,Z4131,Z621,Z621⟩,(R u95 Z1476 95),Z2513,Z3661⟩,⟨(R u18 (R u1 Z838 1) 18),Z1792,Z2778,Z3854⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3965,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1141,(R u48 Z2031 48),Z3086⟩,⟨⟨(R u1 Z421 1),Z4055,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1323 82),Z2299,Z3441⟩,⟨⟨Z652,Z4163,Z652,Z652⟩,Z1516,Z2630,Z3738⟩,⟨Z924,Z1852,(R u63 Z2811 63),Z3881⟩⟩,⟨⟨⟨Z289,Z3986,Z289,Z289⟩,Z1187,(R Z2088 u43 43),(R u63 Z3139 63)⟩,⟨⟨Z497,(R Z4077 u96 96),Z497,Z497⟩,Z1395,(R u48 Z2333 48),Z3543⟩,⟨Z703,(R u127 (R u95 Z1599 95) 127),Z2679,Z3787⟩,⟨(R u18 Z985 18),Z1894,Z2897,(R Z3907 u43 43)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3932,Z88,Z88⟩,Z1063,(R u98 Z1949 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z336,(R Z4019 u96 96),Z336,Z336⟩,Z1247,(R u98 Z2151 98),(R u63 Z3238 63)⟩,⟨⟨Z558,(R Z4116 u43 43),Z558,Z558⟩,Z1452,(R u63 (R u48 Z2392 48) 63),Z3616⟩,⟨(R u16 Z785 16),Z1765,(R (R Z2748 u119 119) u125 125),Z3829⟩⟩,⟨⟨⟨Z173,Z3951,Z173,Z173⟩,(R u82 Z1109 82),(R (R Z2008 u111 111) u119 119),Z2995⟩,⟨⟨Z391,(R Z4039 u43 43),Z391,Z391⟩,Z1286,(R u108 Z2265 108),Z3323⟩,⟨⟨Z631,Z4145,Z631,Z631⟩,(R u95 Z1485 95),(R (R Z2539 u97 97) u114 114),Z3680⟩,⟨(R u82 (R u65 Z864 65) 82),Z1799,Z2783,Z3861⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3970 u43 43),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1154 u31 31),Z2044,(R (R Z3096 u44 44) u59 59)⟩,⟨⟨(R u65 Z437 65),Z4062,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1332 82),Z2309,Z3489⟩,⟨⟨Z657,Z4167,Z657,Z657⟩,Z1534,(R (R Z2645 u119 119) u123 123),Z3758⟩,⟨Z949,Z1867,(R u63 Z2820 63),Z3885⟩⟩,⟨⟨⟨Z308,(R Z3995 u43 43),Z308,Z308⟩,Z1192,Z2096,Z3198⟩,⟨⟨Z515,Z4083,Z515,Z515⟩,Z1401,(R u48 Z2345 48),Z3572⟩,⟨Z717,(R u16 Z1620 16),Z2683,Z3794⟩,⟨(R u82 Z1007 82),(R Z1901 u97 97),(R (R Z2906 u119 119) u128 128),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3937,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1072,Z1959,(R Z2963 u125 125)⟩,⟨⟨Z345,Z4024,Z345,Z345⟩,Z1259,(R u98 Z2160 98),(R u63 Z3265 63)⟩,⟨⟨Z593,(R Z4121 u43 43),Z593,Z593⟩,Z1464,(R u48 (R u16 Z2444 16) 48),Z3633⟩,⟨(R u48 (R u16 Z792 16) 48),Z1778,(R (R Z2752 u119 119) u125 125),Z3833⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3957,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1119 82),(R u48 Z2013 48),Z3003⟩,⟨⟨(R Z401 u80 80),Z4046,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u18 Z1293 18),(R (R u108 Z2275 108) u112 112),Z3333⟩,⟨⟨Z637,Z4154,Z637,Z637⟩,Z1500,(R u34 (R u18 Z2561 18) 34),Z3686⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),Z2793,Z3868⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3976,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u95 Z1160 95),(R Z2058 u112 112),(R u63 Z3125 63)⟩,⟨⟨(R u65 Z446 65),(R Z4067 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1344,(R Z2324 u111 111),Z3496⟩,⟨Z663,Z1546,Z2653,Z3762⟩,⟨Z961,Z1880,(R u63 Z2826 63),Z3897⟩⟩,⟨⟨⟨Z316,Z4003,Z316,Z316⟩,Z1203,Z2103,Z3220⟩,⟨⟨Z539,Z4097,Z539,Z539⟩,Z1412,Z2363,Z3579⟩,⟨(R Z721 u80 80),(R u34 (R u1 Z1666 1) 34),Z2693,Z3805⟩,⟨(R u82 Z1012 82),(R u34 Z1910 34),(R (R Z2910 u119 119) u128 128),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3923,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1038,(R u98 Z1936 98),(R Z2934 u59 59)⟩,⟨⟨Z329,Z4010,Z329,Z329⟩,Z1218,(R Z2115 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z545,Z4108,Z545,Z545⟩,Z1428,(R Z2376 u112 112),Z3593⟩,⟨(R Z750 u31 31),(R u34 (R Z1729 u2 2) 34),Z2721,Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3942,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1083 18),Z1983,Z2969⟩,⟨⟨Z351,Z4031,Z351,Z351⟩,Z1271,Z2211,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u108 Z607 108),Z4128,(R u108 Z607 108),(R u108 Z607 108)⟩,(R Z1473 u31 31),Z2499,Z3642⟩,⟨Z830,Z1789,Z2767,Z3845⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3962,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1130,Z2021,(R Z3015 u114 114)⟩,⟨⟨Z406,Z4051,Z406,Z406⟩,(R u82 Z1316 82),Z2285,Z3422⟩,⟨⟨Z648,Z4160,Z648,Z648⟩,Z1507,(R Z2619 u59 59),Z3733⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u108 (R u98 Z1839 98) 108),(R Z2804 u114 114),Z3877⟩⟩,⟨⟨⟨Z282,Z3981,Z282,Z282⟩,Z1184,Z2070,(R u63 Z3136 63)⟩,⟨⟨Z455,(R Z4074 u96 96),Z455,Z455⟩,(R u95 Z1368 95),(R u48 Z2330 48),Z3539⟩,⟨Z670,(R u127 (R u95 Z1595 95) 127),Z2670,Z3774⟩,⟨Z966,Z1888,Z2881,(R Z3903 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3928,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1057,(R u98 Z1943 98),Z2947⟩,⟨⟨Z333,Z4016,Z333,Z333⟩,(R Z1230 u96 96),(R u34 Z2134 34),(R u63 Z3232 63)⟩,⟨⟨Z554,Z4112,Z554,Z554⟩,(R Z1441 u96 96),(R Z2381 u112 112),Z3601⟩,⟨(R u48 (R u16 Z781 16) 48),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2732,Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3946 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1103 82),Z1997,Z2991⟩,⟨⟨Z383,(R Z4035 u96 96),Z383,Z383⟩,Z1282,(R u108 Z2257 108),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z622,Z4132,Z622,Z622⟩,Z1478,Z2525,Z3665⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1794 u97 97),Z2779,Z3858⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3966 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1142,Z2040,(R (R Z3092 u44 44) u59 59)⟩,⟨⟨(R u1 Z423 1),Z4059,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1325 82),Z2300,Z3465⟩,⟨⟨Z653,Z4164,Z653,Z653⟩,Z1521,(R (R Z2641 u119 119) u123 123),Z3739⟩,⟨Z934,Z1854,(R u63 Z2814 63),Z3882⟩⟩,⟨⟨⟨Z293,(R Z3987 u96 96),Z293,Z293⟩,Z1189,Z2091,(R u63 Z3140 63)⟩,⟨⟨Z498,(R Z4078 u96 96),Z498,Z498⟩,Z1398,Z2339,Z3551⟩,⟨Z705,(R (R u95 Z1600 95) u96 96),Z2680,Z3789⟩,⟨(R u82 Z997 82),Z1898,Z2898,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3934,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1065,(R u98 Z1950 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z341,Z4020,Z341,Z341⟩,Z1248,(R u108 (R u98 Z2154 98) 108),(R u63 Z3239 63)⟩,⟨⟨Z562,(R Z4118 u43 43),Z562,Z562⟩,Z1454,(R u63 Z2396 63),Z3619⟩,⟨(R u48 (R u16 Z786 16) 48),(R Z1768 u43 43),(R Z2749 u119 119),Z3830⟩⟩,⟨⟨⟨Z184,Z3953,Z184,Z184⟩,(R u82 Z1113 82),(R (R Z2009 u111 111) u119 119),Z2997⟩,⟨⟨Z392,Z4040,Z392,Z392⟩,Z1287,(R u108 Z2269 108),Z3325⟩,⟨⟨Z632,Z4147,Z632,Z632⟩,(R u95 Z1487 95),(R u34 (R u18 Z2551 18) 34),Z3682⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),Z2787,Z3863⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3971,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1155 u31 31),Z2047,(R u108 Z3111 108)⟩,⟨⟨(R u65 Z440 65),Z4063,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1334 82),Z2311,Z3491⟩,⟨Z658,Z1535,(R (R Z2646 u119 119) u123 123),Z3759⟩,⟨Z950,Z1874,(R u63 Z2821 63),Z3886⟩⟩,⟨⟨⟨Z309,(R Z3996 u43 43),Z309,Z309⟩,Z1197,Z2097,Z3199⟩,⟨⟨Z524,Z4091,Z524,Z524⟩,Z1403,Z2354,Z3574⟩,⟨(R Z718 u80 80),(R u16 Z1623 16),Z2690,Z3800⟩,⟨(R u82 Z1008 82),(R Z1903 u97 97),(R (R Z2907 u119 119) u128 128),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3938,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1075,Z1961,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z346,Z4026,Z346,Z346⟩,Z1260,(R u98 Z2163 98),(R u63 Z3266 63)⟩,⟨⟨(R u108 Z595 108),(R Z4122 u43 43),(R u108 Z595 108),(R u108 Z595 108)⟩,Z1465,(R u48 Z2449 48),Z3635⟩,⟨(R u48 (R u16 Z793 16) 48),Z1779,Z2753,Z3835⟩⟩,⟨⟨⟨Z194,Z3958,Z194,Z194⟩,(R u82 Z1120 82),(R u48 Z2016 48),Z3004⟩,⟨⟨Z402,Z4047,Z402,Z402⟩,(R u18 Z1297 18),Z2276,Z3335⟩,⟨⟨Z638,Z4156,Z638,Z638⟩,Z1501,Z2594,Z3688⟩,⟨(R u82 Z903 82),(R u98 Z1829 98),Z2794,Z3873⟩⟩,⟨⟨⟨Z244,Z3977,Z244,Z244⟩,Z1161,(R Z2059 u112 112),(R u63 Z3126 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z4068 u43 43) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3517⟩,⟨Z664,(R Z1547 u96 96),Z2655,Z3763⟩,⟨Z962,Z1881,Z2859,Z3899⟩⟩,⟨⟨⟨Z318,Z4006,Z318,Z318⟩,Z1211,Z2106,Z3221⟩,⟨⟨Z541,Z4099,Z541,Z541⟩,Z1413,Z2364,Z3582⟩,⟨Z722,(R u34 (R u1 Z1668 1) 34),(R Z2696 u114 114),Z3806⟩,⟨Z1023,(R u34 Z1911 34),(R Z2911 u128 128),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1043,(R u98 Z1937 98),(R Z2935 u59 59)⟩,⟨⟨Z330,Z4011,Z330,Z330⟩,Z1224,Z2117,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z547,Z4109,Z547,Z547⟩,Z1429,(R Z2377 u112 112),Z3594⟩,⟨(R u95 Z764 95),(R u98 Z1735 98),Z2722,Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3943,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1087 18),Z1984,Z2977⟩,⟨⟨Z352,Z4032,Z352,Z352⟩,Z1274,(R (R Z2222 u111 111) u123 123),(R u63 Z3271 63)⟩,⟨⟨(R Z612 u80 80),Z4129,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u95 Z1474 95),Z2511,Z3644⟩,⟨(R u18 (R u1 Z833 1) 18),Z1790,Z2768,Z3848⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3963,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1133,(R u48 Z2025 48),(R Z3017 u114 114)⟩,⟨⟨(R u1 Z417 1),Z4053,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1319 82),Z2294,Z3427⟩,⟨⟨Z650,Z4161,Z650,Z650⟩,Z1510,(R Z2620 u59 59),Z3735⟩,⟨Z917,(R u108 (R u98 Z1840 98) 108),(R Z2805 u114 114),Z3878⟩⟩,⟨⟨⟨Z287,Z3982,Z287,Z287⟩,Z1185,Z2083,(R u63 Z3137 63)⟩,⟨⟨Z486,(R Z4075 u96 96),Z486,Z486⟩,(R Z1391 u123 123),(R u48 Z2331 48),Z3540⟩,⟨(R u16 Z687 16),(R u127 (R u95 Z1597 95) 127),Z2671,Z3784⟩,⟨Z969,Z1892,Z2883,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3929 u43 43),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1058,(R u98 Z1944 98),Z2948⟩,⟨⟨Z334,Z4017,Z334,Z334⟩,Z1235,(R u108 (R u98 Z2145 98) 108),(R u63 Z3234 63)⟩,⟨⟨Z556,Z4113,Z556,Z556⟩,(R Z1442 u96 96),(R u63 (R u48 Z2385 48) 63),Z3613⟩,⟨(R u16 Z783 16),Z1746,Z2736,Z3827⟩⟩,⟨⟨⟨Z139,Z3949,Z139,Z139⟩,(R u82 Z1107 82),(R (R Z2005 u111 111) u119 119),Z2992⟩,⟨⟨Z385,Z4036,Z385,Z385⟩,Z1283,(R u108 Z2258 108),Z3317⟩,⟨⟨Z628,Z4141,Z628,Z628⟩,Z1479,(R (R Z2537 u97 97) u114 114),Z3668⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1795 u97 97),Z2781,Z3859⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3967,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1151 u31 31),Z2041,(R Z3093 u59 59)⟩,⟨⟨(R u1 Z424 1),Z4060,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1329 82),Z2302,Z3467⟩,⟨⟨Z654,Z4165,Z654,Z654⟩,Z1532,(R (R Z2642 u119 119) u123 123),Z3745⟩,⟨Z935,Z1855,(R u63 Z2815 63),Z3883⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z3988 u96 96),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1190,Z2093,Z3177⟩,⟨⟨(R Z509 u66 66),Z4079,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1399,(R u48 Z2341 48),Z3553⟩,⟨Z706,Z1617,Z2681,Z3791⟩,⟨(R u82 Z999 82),(R Z1899 u97 97),Z2901,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3935,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1069,Z1955,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z343,Z4022,Z343,Z343⟩,Z1254,(R u108 (R u98 Z2157 98) 108),(R u63 Z3244 63)⟩,⟨⟨Z565,(R Z4119 u43 43),Z565,Z565⟩,Z1455,(R u63 Z2398 63),Z3620⟩,⟨(R u48 (R u16 Z787 16) 48),(R Z1770 u43 43),(R (R Z2750 u119 119) u125 125),Z3831⟩⟩,⟨⟨⟨Z185,Z3955,Z185,Z185⟩,(R u82 Z1114 82),(R (R Z2010 u111 111) u119 119),Z2998⟩,⟨⟨Z395,Z4044,Z395,Z395⟩,Z1288,(R (R u108 Z2270 108) u112 112),Z3327⟩,⟨⟨Z633,Z4149,Z633,Z633⟩,Z1490,(R u34 (R u18 Z2557 18) 34),Z3683⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2788,Z3864⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3973,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1156,Z2053,(R u108 Z3113 108)⟩,⟨⟨(R u65 Z441 65),Z4064,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1341,Z2320,Z3493⟩,⟨Z659,Z1536,Z2647,Z3760⟩,⟨Z952,Z1875,(R u63 Z2823 63),Z3895⟩⟩,⟨⟨⟨Z310,Z3997,Z310,Z310⟩,Z1200,Z2100,Z3200⟩,⟨⟨Z529,Z4093,Z529,Z529⟩,Z1404,Z2361,Z3575⟩,⟨(R Z719 u80 80),(R Z1628 u31 31),Z2691,Z3801⟩,⟨(R u82 Z1009 82),(R Z1904 u97 97),(R Z2908 u119 119),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3939,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,Z1971,Z2965⟩,⟨⟨Z347,Z4028,Z347,Z347⟩,Z1265,(R u108 Z2198 108),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u108 Z600 108),(R Z4123 u43 43),(R u108 Z600 108),(R u108 Z600 108)⟩,(R Z1469 u31 31),(R u48 (R u16 Z2450 16) 48),Z3637⟩,⟨(R u48 (R u16 Z795 16) 48),Z1780,Z2755,Z3837⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3959,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1121 82),Z2017,Z3010⟩,⟨⟨(R Z403 u80 80),Z4048,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u18 Z1299 18),Z2281,Z3337⟩,⟨⟨Z640,Z4157,Z640,Z640⟩,Z1502,Z2597,Z3697⟩,⟨(R u82 Z906 82),(R u108 (R u98 Z1836 98) 108),Z2795,Z3874⟩⟩,⟨⟨⟨Z275,Z3978,Z275,Z275⟩,(R u95 Z1163 95),(R Z2061 u112 112),(R u63 Z3127 63)⟩,⟨⟨(R u65 Z449 65),(R Z4069 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3524⟩,⟨Z667,(R Z1548 u96 96),Z2656,Z3764⟩,⟨Z963,Z1882,Z2860,Z3900⟩⟩,⟨⟨⟨Z319,Z4007,Z319,Z319⟩,Z1212,Z2109,Z3223⟩,⟨⟨Z542,Z4101,Z542,Z542⟩,Z1415,Z2365,Z3585⟩,⟨(R Z723 u80 80),(R u34 (R u1 Z1669 1) 34),(R Z2697 u114 114),Z3808⟩,⟨Z1025,(R u34 Z1917 34),Z2912,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3925 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1048,(R u98 Z1938 98),(R Z2938 u59 59)⟩,⟨⟨Z331,Z4012,Z331,Z331⟩,Z1227,(R u34 Z2122 34),(R Z3228 u125 125)⟩,⟨⟨Z548,Z4110,Z548,Z548⟩,Z1436,(R Z2378 u112 112),Z3595⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1736 98),Z2724,Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3944,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1089 18),Z1985,Z2978⟩,⟨⟨Z380,Z4033,Z380,Z380⟩,Z1277,(R u108 Z2252 108),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z618,Z4130,Z618,Z618⟩,(R u95 Z1475 95),Z2512,Z3649⟩,⟨(R u18 (R u1 Z836 1) 18),Z1791,Z2776,Z3849⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3964,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1136,(R u48 Z2028 48),Z3071⟩,⟨⟨(R u1 Z420 1),(R Z4054 u43 43),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1322 82),Z2297,Z3428⟩,⟨⟨Z651,Z4162,Z651,Z651⟩,Z1515,Z2623,Z3737⟩,⟨Z922,(R u98 Z1841 98),(R u63 Z2808 63),Z3880⟩⟩,⟨⟨⟨Z288,Z3984,Z288,Z288⟩,Z1186,(R Z2086 u43 43),(R u63 Z3138 63)⟩,⟨⟨Z492,(R Z4076 u96 96),Z492,Z492⟩,Z1394,(R u48 Z2332 48),Z3542⟩,⟨Z702,(R u127 (R u95 Z1598 95) 127),Z2678,Z3786⟩,⟨(R u18 Z981 18),Z1893,Z2884,Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3930,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1059,(R u98 Z1948 98),Z2958⟩,⟨⟨Z335,Z4018,Z335,Z335⟩,Z1236,(R u98 Z2148 98),(R u63 Z3235 63)⟩,⟨⟨Z557,(R Z4114 u43 43),Z557,Z557⟩,Z1447,(R u63 (R u48 Z2390 48) 63),Z3614⟩,⟨(R u48 (R u16 Z784 16) 48),Z1752,(R (R Z2747 u119 119) u125 125),Z3828⟩⟩,⟨⟨⟨Z172,(R Z3950 u43 43),Z172,Z172⟩,(R u82 Z1108 82),(R Z2006 u111 111),Z2994⟩,⟨⟨Z386,Z4038,Z386,Z386⟩,Z1285,(R u108 Z2259 108),Z3318⟩,⟨⟨Z630,Z4143,Z630,Z630⟩,(R u95 Z1484 95),(R (R Z2538 u97 97) u114 114),Z3670⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1796 u97 97),Z2782,Z3860⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3969,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1153 u31 31),Z2043,(R (R Z3094 u44 44) u59 59)⟩,⟨⟨(R u1 Z426 1),Z4061,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1331 82),Z2307,Z3488⟩,⟨⟨Z656,Z4166,Z656,Z656⟩,Z1533,(R Z2644 u123 123),Z3756⟩,⟨Z936,Z1866,(R u63 Z2817 63),Z3884⟩⟩,⟨⟨⟨Z300,Z3994,Z300,Z300⟩,Z1191,Z2094,Z3194⟩,⟨⟨Z512,(R Z4081 u43 43),Z512,Z512⟩,Z1400,(R u48 Z2343 48),Z3560⟩,⟨Z707,(R u16 Z1618 16),Z2682,Z3792⟩,⟨(R u82 Z1000 82),(R Z1900 u97 97),Z2904,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3936,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1070,Z1958,(R Z2962 u123 123)⟩,⟨⟨Z344,(R Z4023 u43 43),Z344,Z344⟩,Z1256,(R u108 (R u98 Z2158 98) 108),(R u63 (R (R Z3247 u31 31) u59 59) 63)⟩,⟨⟨(R u16 Z571 16),(R Z4120 u43 43),(R u16 Z571 16),(R u16 Z571 16)⟩,Z1456,(R u63 Z2402 63),Z3632⟩,⟨(R u48 (R u16 Z790 16) 48),Z1777,(R Z2751 u125 125),Z3832⟩⟩,⟨⟨⟨Z186,Z3956,Z186,Z186⟩,(R u82 Z1115 82),Z2011,Z3001⟩,⟨⟨(R Z400 u80 80),Z4045,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u18 Z1290 18),(R (R u108 Z2271 108) u112 112),Z3328⟩,⟨⟨Z634,Z4153,Z634,Z634⟩,(R Z1498 u125 125),(R u34 (R u18 Z2560 18) 34),Z3684⟩,⟨(R u82 Z901 82),(R u108 (R u98 Z1827 98) 108),Z2789,Z3866⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3975,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u95 Z1157 95),Z2056,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),(R Z4065 u96 96),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1343,(R (R Z2323 u111 111) u125 125),Z3495⟩,⟨Z660,Z1545,Z2652,Z3761⟩,⟨Z953,Z1877,(R u63 Z2824 63),Z3896⟩⟩,⟨⟨⟨Z314,Z3998,Z314,Z314⟩,Z1202,Z2102,Z3201⟩,⟨⟨(R Z534 u43 43),Z4095,(R Z534 u43 43),(R Z534 u43 43)⟩,Z1407,Z2362,Z3577⟩,⟨(R Z720 u80 80),(R u34 (R u1 Z1663 1) 34),Z2692,Z3803⟩,⟨(R u82 Z1011 82),Z1905,(R (R Z2909 u119 119) u128 128),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3940,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1077 18),Z1979,Z2966⟩,⟨⟨Z349,Z4029,Z349,Z349⟩,Z1267,(R u108 Z2200 108),(R u63 Z3268 63)⟩,⟨⟨(R u108 Z601 108),Z4125,(R u108 Z601 108),(R u108 Z601 108)⟩,(R Z1470 u31 31),(R u48 (R Z2456 u44 44) 48),Z3639⟩,⟨(R u48 (R u16 Z796 16) 48),Z1781,Z2761,Z3840⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3960,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1126,(R u48 Z2019 48),(R Z3012 u114 114)⟩,⟨⟨(R Z404 u80 80),Z4049,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u18 Z1303 18),Z2283,Z3339⟩,⟨⟨Z645,Z4158,Z645,Z645⟩,Z1503,(R Z2615 u59 59),Z3703⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),(R Z2801 u114 114),Z3875⟩⟩,⟨⟨⟨Z276,Z3979,Z276,Z276⟩,(R u95 Z1166 95),(R Z2062 u112 112),(R u63 Z3128 63)⟩,⟨⟨(R u65 Z450 65),(R Z4071 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3536⟩,⟨Z668,(R u127 (R u95 Z1592 95) 127),Z2664,Z3765⟩,⟨Z964,Z1886,Z2872,Z3901⟩⟩,⟨⟨⟨Z320,Z4008,Z320,Z320⟩,Z1214,(R Z2112 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z543,(R Z4103 u43 43),Z543,Z543⟩,Z1423,Z2374,Z3589⟩,⟨Z724,(R u34 Z1719 34),(R Z2699 u114 114),Z3809⟩,⟨Z1032,(R u34 Z1922 34),Z2920,Z3921⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
