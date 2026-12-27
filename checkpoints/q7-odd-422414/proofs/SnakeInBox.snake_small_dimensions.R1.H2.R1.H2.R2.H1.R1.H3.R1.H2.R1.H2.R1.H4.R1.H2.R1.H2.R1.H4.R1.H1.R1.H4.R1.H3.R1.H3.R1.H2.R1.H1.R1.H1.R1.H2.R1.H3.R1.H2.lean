import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1425443) (lf 155655) (lf 155655)) (lf 1368103) (lf 15638077641) (lf 1099011914909499570)) (node (node (lf 9731956875) (lf 133053390143546) (lf 9731956875) (lf 9731956875)) (lf 11745419407) (lf 6241820755) (lf 3547567)) (node (node (lf 47830836371463) (lf 138554572243056) (lf 47830836371463) (lf 47830836371463)) (lf 31339772698647) (lf 68725987057741) (lf 3342663)) (node (lf 8117414155484147122316) (lf 106115557138589) (lf 136904835915945) (lf 83572547584016))) (node (node (node (lf 2617434119) (lf 15435874339) (lf 2617434119) (lf 2617434119)) (lf 3825606697) (lf 14027415751) (lf 136905641320629)) (node (node (lf 44533509398537) (lf 15033172035) (lf 44533509398537) (lf 44533509398537)) (lf 132503030849681) (lf 188022327492678) (lf 3359007)) (node (lf 10330428900450345598996) (lf 35737953558569) (lf 1135028616763703452) (lf 3539291)) (node (lf 53328528793629) (lf 1499311) (lf 129207851638955) (lf 85772107743256))) (node (node (node (lf 900812294115631238) (lf 14362722390) (lf 900812294115631238) (lf 900812294115631238)) (lf 10994736873683535806474) (lf 14027399313) (lf 16712114409)) (node (node (lf 1812111379) (lf 123159932829786) (lf 1812111379) (lf 1812111379)) (lf 92484965266054652776169490) (lf 15101239449) (lf 3309867)) (node (lf 50031738740763) (lf 7084382990303170461848) (lf 827491) (lf 3178861)) (node (lf 123705863954589) (lf 614467) (lf 925799) (lf 86871887822876))) (node (node (node (lf 11476787339) (lf 12214640694) (lf 11476787339) (lf 11476787339)) (lf 15906218155) (lf 102158438002440724053245970) (lf 139104597409980)) (node (node (lf 10182981059645284720658) (lf 15704342629) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 3557187605) (lf 120410684874907) (lf 3522875)) (node (lf 120409073868939) (lf 35738222026805) (lf 127558852821158) (lf 3252619)) (node (lf 319523) (lf 14430036103) (lf 132506990543024) (lf 10940039198)))) (node (node (node (node (lf 1335431) (lf 12482723875) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 58829979607051) (lf 68727597867123)) (node (node (lf 10671497359) (lf 117660629778496) (lf 10671497359) (lf 10671497359)) (lf 62126769446957) (lf 6241820693) (lf 3244303)) (node (lf 118207768879251) (lf 1396146674501828630) (lf 105181121531399715324264476) (lf 3162451)) (node (lf 1288047087694594062) (lf 139101174472861) (lf 1117020816129196200) (lf 100065222246416))) (node (node (node (lf 11208351879) (lf 16107044899) (lf 11208351879) (lf 11208351879)) (lf 89464347826477860678582280) (lf 13960298694) (lf 139104933028053)) (node (node (lf 97317584773263) (lf 16241279043) (lf 97317584773263) (lf 97317584773263)) (lf 106114751733905) (lf 14430134471) (lf 3522847)) (node (lf 12416393353) (lf 66524279136281) (lf 193520556802080) (lf 3375457)) (node (lf 35736342749201) (lf 1581121) (lf 129207784521898) (lf 102264782405656))) (node (node (node (lf 2885787659) (lf 15436464230) (lf 2885787659) (lf 2885787659)) (lf 129204361715851) (lf 132506252353737) (lf 2072701)) (node (node (lf 5570224147) (lf 131956025983066) (lf 5570224147) (lf 5570224147)) (lf 133603213615283) (lf 16711950489) (lf 3277107)) (node (lf 87421711769747) (lf 33539064487979) (lf 1892455) (lf 3162479)) (node (lf 106113677893785) (lf 630857) (lf 7584194665) (lf 105563585773596))) (node (node (node (lf 13624500363) (lf 133053121708086) (lf 13624500363) (lf 13624500363)) (lf 12684992653) (lf 118211795902611) (lf 1139544861982818492)) (node (node (lf 117108525670547) (lf 16912449637) (lf 117108525670547) (lf 117108525670547)) (lf 12416622771) (lf 120960977551514) (lf 3440961)) (node (lf 51131384569877) (lf 68723570860085) (lf 1908841) (lf 3449251)) (node (lf 1368227) (lf 1646665) (lf 64329148424243) (lf 105563719991326)))) (node (node (node (node (lf 89070240874630) (lf 548899) (lf 89070240874630) (lf 89070240874630)) (lf 127005875298439) (lf 15772246155) (lf 68727329415221)) (node (node (lf 10671480967) (lf 126456722931776) (lf 10671480967) (lf 10671480967)) (lf 11216124826914660876304) (lf 16443416787) (lf 3375385)) (node (lf 118208171532435) (lf 12416639143) (lf 139103053766869) (lf 3408215)) (node (lf 10805829775) (lf 9298023808194401697964) (lf 7315742795) (lf 117657408552976))) (node (node (node (lf 13356032135) (lf 16643981347) (lf 13356032135) (lf 13356032135)) (lf 12416589993) (lf 1712209) (lf 1117027414004367540)) (node (node (lf 114910844690577) (lf 123159664394326) (lf 114910844690577) (lf 114910844690577)) (lf 7084346957107568115856) (lf 16711868629) (lf 3260709)) (node (lf 50029859676187) (lf 66524816023577) (lf 15101206689) (lf 3514795)) (node (lf 35736342732825) (lf 1441187618913452064) (lf 139104396091627) (lf 119856968712216))) (node (node (node (lf 2885902347) (lf 16644423800) (lf 2885902347) (lf 2885902347)) (lf 4094009387) (lf 1080987069898621072) (lf 1711436585663037500)) (node (node (lf 12013707411) (lf 15033213024) (lf 12013707411) (lf 12013707411)) (lf 133603213598867) (lf 1117010369560772760) (lf 3408183)) (node (lf 102814874558603) (lf 1414163272302936090) (lf 6913024071) (lf 3359091)) (node (lf 123708011454621) (lf 1736904) (lf 7584161841) (lf 123155772080156))) (node (node (node (lf 86321394720907) (lf 12482797626) (lf 86321394720907) (lf 86321394720907)) (lf 97318524510375) (lf 133605361377491) (lf 3227907)) (node (node (lf 17044108140563) (lf 136354877866086) (lf 17044108140563) (lf 17044108140563)) (lf 12685090997) (lf 53332555817037) (lf 3178821)) (node (lf 103914386186381) (lf 68723839311925) (lf 66528037642313) (lf 3219847)) (node (lf 368681) (lf 5436416009) (lf 1666395090623021106) (lf 123155906297886)))) (node (node (node (node (lf 4764803079) (lf 14630469667) (lf 4764803079) (lf 4764803079)) (lf 1384489) (lf 6241755211) (lf 112434676543674628493180980)) (node (node (lf 1187857) (lf 136352327729216) (lf 1187857) (lf 1187857)) (lf 97318524493969) (lf 16443482325) (lf 3244315)) (node (lf 118209782145159) (lf 828762948696850582) (lf 139103322218653) (lf 3359067)) (node (lf 1318945) (lf 1581215) (lf 7181262891) (lf 128652524994576))) (node (node (node (lf 9740205152083657170950) (lf 12215238710) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8560118009301034123400) (lf 53331750363153) (lf 206716307144808)) (node (node (lf 7674638256168252850316) (lf 131955757547606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225878454323) (lf 16711868617) (lf 3211559)) (node (lf 32437673615379) (lf 136902151184565) (lf 133606435250403) (lf 3309923)) (node (lf 35736342700049) (lf 12953559201) (lf 131957302050988) (lf 131951596797976))) (node (node (node (lf 10403029131) (lf 12214362166) (lf 10403029131) (lf 10403029131)) (lf 3288702989) (lf 63228026216531) (lf 139104664527037)) (node (node (lf 12013756563) (lf 133055940280416) (lf 12013756563) (lf 12013756563)) (lf 8929061901273685835922) (lf 1558296054712647754) (lf 3359035)) (node (lf 120407194820755) (lf 12550824107) (lf 128108608643239) (lf 3539315)) (node (lf 123708011454609) (lf 15503794375) (lf 132507057660081) (lf 133051376877596))) (node (node (node (lf 17043571204107) (lf 12483076154) (lf 17043571204107) (lf 17043571204107)) (lf 97318524477583) (lf 981902380739747986) (lf 3326211)) (node (node (lf 47832447000599) (lf 136355146301546) (lf 47832447000599) (lf 47832447000599)) (lf 16443154581) (lf 68725718605901) (lf 3293509)) (node (lf 6936696433977169445004) (lf 139101174472891) (lf 136905372803303) (lf 3441021)) (node (lf 1417385) (lf 1646791) (lf 133605898215603) (lf 131951999451166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1425571) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540153895) (lf 1908937) (lf 1099011914909499570)) (node (node (lf 87420906365063) (lf 136351925076026) (lf 87420906365063) (lf 87420906365063)) (lf 792729753094504590) (lf 7852433491) (lf 3383707)) (node (node (lf 47832447049751) (lf 136355683172466) (lf 47832447049751) (lf 47832447049751)) (lf 30239992635415) (lf 53332555702301) (lf 3424585)) (node (lf 8117414157133615890572) (lf 139101174472885) (lf 136905372803273) (lf 85771570872336))) (node (node (node (lf 4764917767) (lf 15436374118) (lf 4764917767) (lf 4764917767)) (lf 3288670217) (lf 14027415695) (lf 139104664576213)) (node (node (lf 82209907429036952849072136) (lf 15435874371) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751766673) (lf 188022327492630) (lf 3408159)) (node (lf 10330428900450345598984) (lf 35737953558553) (lf 1135030266232471708) (lf 3244381)) (node (lf 18144022437905) (lf 1499295) (lf 129758144512202) (lf 86871619387416))) (node (node (node (lf 900812294652502150) (lf 14631157850) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204361732267) (lf 16175079633) (lf 136905641238713)) (node (node (lf 3422724115) (lf 14630559834) (lf 3422724115) (lf 3422724115)) (lf 92487031301390908245950482) (lf 16711852185) (lf 3326251)) (node (lf 50031738707987) (lf 9150449853405433594008) (lf 860261) (lf 3244397)) (node (lf 123705863954585) (lf 680003) (lf 876647) (lf 11678220316))) (node (node (node (lf 13624270987) (lf 126456051843126) (lf 13624270987) (lf 13624270987)) (lf 12685025453) (lf 102158438020455122562727954) (lf 139104597278908)) (node (node (lf 10182981059645553156114) (lf 16107044965) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7852171315) (lf 120960977617098) (lf 3350935)) (node (lf 6862900449933387776138) (lf 35738222026797) (lf 1044962122311188646) (lf 3375481)) (node (lf 352291) (lf 15503777927) (lf 132506722107568) (lf 11678236702)))) (node (node (node (node (lf 1204363) (lf 12483584058) (lf 1204363) (lf 1204363)) (lf 127005875314855) (lf 12175328511995280900106) (lf 66528306159701)) (node (node (lf 11745239183) (lf 119859653066816) (lf 11745239183) (lf 11745239183)) (lf 35737416572945) (lf 7852433429) (lf 3522833)) (node (lf 87421443301511) (lf 1396146674501730326) (lf 123709890978005) (lf 3293523)) (node (lf 1288047087694561294) (lf 139100905971869) (lf 1117024664621220008) (lf 102264245534736))) (node (node (node (lf 13355835527) (lf 16107462768) (lf 13355835527) (lf 13355835527)) (lf 11879653543) (lf 13960298638) (lf 139104933028021)) (node (node (lf 114909770817679) (lf 16643981379) (lf 114909770817679) (lf 114909770817679)) (lf 132504104607913) (lf 14430036119) (lf 3178789)) (node (lf 6789122479188201341064) (lf 35737953542169) (lf 1585320401323032608) (lf 3408225)) (node (lf 53328528793617) (lf 35738222010417) (lf 1941613) (lf 105563317338136))) (node (node (node (lf 1812062219) (lf 15704899690) (lf 1812062219) (lf 1812062219)) (lf 6862972516324592599178) (lf 123709085524113) (lf 68727329366109)) (node (node (lf 3422773267) (lf 133055537627226) (lf 3422773267) (lf 3422773267)) (lf 133602810945683) (lf 16711753881) (lf 3309875)) (node (lf 120407194837147) (lf 33539064487963) (lf 7047274595) (lf 3211631)) (node (lf 123705863938201) (lf 696393) (lf 7584194641) (lf 10469531676))) (node (node (node (lf 7453250302387237781643) (lf 136351656640566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906349229) (lf 133605361361107) (lf 3162371)) (node (node (lf 99516339658901) (lf 128658296356966) (lf 99516339658901) (lf 99516339658901)) (lf 12685058227) (lf 120410617757850) (lf 3506497)) (node (lf 85837127663781805736280084) (lf 33539064438813) (lf 66528037642343) (lf 3506553)) (node (lf 1400995) (lf 5436416071) (lf 1666395641519816786) (lf 10603749406)))) (node (node (node (node (lf 1105927) (lf 1335363) (lf 1105927) (lf 1105927)) (lf 6715398561535624495238) (lf 129207314768011) (lf 68727597867093)) (node (node (lf 11745222791) (lf 128655746220096) (lf 11745222791) (lf 11745222791)) (lf 106114751783085) (lf 1810645) (lf 3424537)) (node (lf 118209782145171) (lf 12282388647) (lf 121510733455517) (lf 3424599)) (node (lf 10671579279) (lf 1581243) (lf 7315742763) (lf 119856431841296))) (node (node (node (lf 7305658333200028598407) (lf 16644333688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653513) (lf 62128917192781) (lf 1135041812513849524)) (node (node (lf 6493974569610265067656) (lf 14362124374) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855301943827363070096) (lf 14430150809) (lf 3309861)) (node (lf 32437539397651) (lf 136901614297269) (lf 123709823778976) (lf 3539297)) (node (lf 35736342732817) (lf 1441187618913386528) (lf 132507057873069) (lf 123155503644696))) (node (node (node (lf 5033385995) (lf 16912859260) (lf 5033385995) (lf 5033385995)) (lf 3020251149) (lf 1728595) (lf 1711436585662906428)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 6863008549520194945170) (lf 1117015867118911640) (lf 3424567)) (node (lf 120407060603019) (lf 1414162721943142426) (lf 6913024039) (lf 3391859)) (node (lf 106113677861009) (lf 1630279) (lf 7583965233) (lf 126454307012636))) (node (node (node (lf 95118293082253) (lf 117660227125306) (lf 95118293082253) (lf 95118293082253)) (lf 11879702699) (lf 120410953375891) (lf 3260675)) (node (node (lf 17044108140551) (lf 138553901154406) (lf 17044108140551) (lf 17044108140551)) (lf 12416622741) (lf 68725987057755) (lf 3195205)) (node (lf 103914654638221) (lf 68723839311917) (lf 66527500509225) (lf 3375485)) (node (lf 10773348927599370633250) (lf 7047028745) (lf 134706483716307) (lf 10604027934)))) (node (node (node (node (lf 1543626759) (lf 14631067738) (lf 1543626759) (lf 1543626759)) (lf 3288670247) (lf 7315497035) (lf 112434676557187076642734132)) (node (node (lf 9346855575561) (lf 138551351017536) (lf 9346855575561) (lf 9346855575561)) (lf 132503030849705) (lf 16443416725) (lf 3391773)) (node (lf 6715326495144419672198) (lf 1515577) (lf 139103053717661) (lf 3391835)) (node (lf 18144022470681) (lf 1532087) (lf 130307900334283) (lf 131951059927056))) (node (node (node (lf 84122371432583) (lf 12483674170) (lf 84122371432583) (lf 84122371432583)) (lf 1400875) (lf 62128917192721) (lf 1693419988130267192)) (node (node (lf 7674638256168252850312) (lf 133055269191766) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32439284424723) (lf 14430052505) (lf 3309863)) (node (lf 50029859659795) (lf 136901614280857) (lf 128658297348258) (lf 3342691)) (node (lf 53328528744465) (lf 12953526449) (lf 138554371817644) (lf 133051108442136))) (node (node (node (lf 11476770955) (lf 117659958689846) (lf 11476770955) (lf 11476770955)) (lf 7315267629) (lf 63227757748243) (lf 139104664395965)) (node (node (lf 14161240211) (lf 136354475212896) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 1558296054712647706) (lf 3391803)) (node (lf 102815008776331) (lf 12550824091) (lf 128108608413863) (lf 3277173)) (node (lf 7084274890716363292816) (lf 13490512007) (lf 132506789224625) (lf 136349911810076))) (node (node (node (lf 17043571204103) (lf 126456320278586) (lf 17043571204103) (lf 17043571204103)) (lf 11879702671) (lf 1089988771796639890) (lf 3350935)) (node (node (lf 30238650327059) (lf 138554169589866) (lf 30238650327059) (lf 30238650327059)) (lf 9002857885867424759956) (lf 68725718605853) (lf 3342661)) (node (lf 8117288054694580748428) (lf 139100906021045) (lf 132506789404873) (lf 3506557)) (node (lf 1482921) (lf 15638012103) (lf 134156727894226) (lf 133051511095326))))) (node (node (node (node (node (lf 1138823) (lf 12214255651) (lf 1138823) (lf 1138823)) (lf 56628540137479) (lf 1646729) (lf 133605831098546)) (node (node (lf 96216999387271) (lf 138550948364346) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 5704933397) (lf 3326217)) (node (node (lf 47832446984199) (lf 138554706460786) (lf 47832446984199) (lf 47832446984199)) (lf 11437233557518980268054) (lf 68725987057693) (lf 3260747)) (node (lf 1302559) (lf 106115557073053) (lf 136905372803241) (lf 86871082516496))) (node (node (node (lf 4765048839) (lf 15704342563) (lf 4765048839) (lf 4765048839)) (lf 7046832169) (lf 14027382927) (lf 139104664576181)) (node (node (lf 79724190736521) (lf 15704342595) (lf 79724190736521) (lf 79724190736521)) (lf 132504104607917) (lf 188022327394326) (lf 3440927)) (node (lf 10805780629) (lf 66524816023607) (lf 1843297) (lf 3277149)) (node (lf 35736342749209) (lf 1433759) (lf 129758144512170) (lf 11678187544))) (node (node (node (lf 1138699) (lf 15033811040) (lf 1138699) (lf 1138699)) (lf 129204227498123) (lf 15101206673) (lf 16712114361)) (node (node (lf 1812127763) (lf 126458467762266) (lf 1812127763) (lf 1812127763)) (lf 92487031319405306755432466) (lf 16711950537) (lf 3211569)) (node (lf 50031738707979) (lf 9150449853405433495704) (lf 893029) (lf 3309933)) (node (lf 123708011454623) (lf 811075) (lf 201218144944230) (lf 100066027552796))) (node (node (node (lf 11476885643) (lf 128655075131446) (lf 11476885643) (lf 11476885643)) (lf 11879686285) (lf 120410953392339) (lf 139104060407996)) (node (node (lf 86321931657363) (lf 16241279077) (lf 86321931657363) (lf 86321931657363)) (lf 7852204085) (lf 990912328639266970) (lf 3375425)) (node (lf 8043618172539877081226) (lf 35738222026781) (lf 127558852591782) (lf 3408249)) (node (lf 417827) (lf 127008023044231) (lf 1085497268139327664) (lf 100066161770526)))) (node (node (node (node (lf 1335435) (lf 12885426211) (lf 1335435) (lf 1335435)) (lf 127005875364007) (lf 15772377291) (lf 66528306159669)) (node (node (lf 10671480971) (lf 123158187999296) (lf 10671480971) (lf 10671480971)) (lf 62126769446953) (lf 1745107) (lf 3178773)) (node (lf 118207768879239) (lf 1396146124410372118) (lf 139103322218715) (lf 3342675)) (node (lf 1288046537603203086) (lf 139100905906333) (lf 1925227) (lf 105562780467216))) (node (node (node (lf 11208417415) (lf 16241279011) (lf 11208417415) (lf 11208417415)) (lf 12416524455) (lf 13960265870) (lf 139104664330421)) (node (node (lf 97317584773261) (lf 16912449603) (lf 97317584773261) (lf 97317584773261)) (lf 132503030800529) (lf 118211594469526) (lf 3195173)) (node (lf 1269787) (lf 66524816023605) (lf 193520556703776) (lf 3440993)) (node (lf 53330676293663) (lf 11806208974138999439392) (lf 68726792233005) (lf 10201096216))) (node (node (node (lf 2885804043) (lf 16107552880) (lf 2885804043) (lf 2885804043)) (lf 8633913990596238000266) (lf 132505178546321) (lf 68727329235005)) (node (node (lf 5570256915) (lf 136354072559706) (lf 5570256915) (lf 5570256915)) (lf 133603213631667) (lf 1117015867253227720) (lf 3326259)) (node (lf 102814874558611) (lf 1414163272303001642) (lf 7047274567) (lf 3244399)) (node (lf 106113677893777) (lf 11953940565911115726914) (lf 7584194609) (lf 117658213859356))) (node (node (node (lf 1155085) (lf 138550679928886) (lf 1155085) (lf 1155085)) (lf 15906218125) (lf 120410819158163) (lf 3187075)) (node (node (lf 117108525703317) (lf 131956831289446) (lf 117108525703317) (lf 117108525703317)) (lf 12148170901) (lf 1810525) (lf 3522881)) (node (lf 85837127663781805736280076) (lf 68723570860077) (lf 66527500755017) (lf 3539321)) (node (lf 1466531) (lf 7047028807) (lf 1666395641519816754) (lf 117658348077086)))) (node (node (node (node (lf 1006706695) (lf 14362001443) (lf 1006706695) (lf 1006706695)) (lf 8486285992611741450374) (lf 128657491845258) (lf 68727597867061)) (node (node (lf 11745353871) (lf 131954281152576) (lf 11745353871) (lf 11745353871)) (lf 97318524526737) (lf 2007253) (lf 3490073)) (node (lf 118208171532423) (lf 12282388631) (lf 139103053766813) (lf 3490135)) (node (lf 10671546511) (lf 1581239) (lf 7181459531) (lf 123154966773776))) (node (node (node (lf 40133852274697) (lf 16912449571) (lf 40133852274697) (lf 40133852274697)) (lf 15637815465) (lf 53331750395921) (lf 1135043461982617780)) (node (node (lf 7674566190327676371080) (lf 126458199326806) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 15101255881) (lf 3326245)) (node (lf 32437539397643) (lf 136901614297257) (lf 1859683) (lf 3162467)) (node (lf 53328528777233) (lf 1441187618644951072) (lf 139104127639725) (lf 126454038577176))) (node (node (node (lf 5033517067) (lf 102266795671606) (lf 5033517067) (lf 5033517067)) (lf 7315234859) (lf 63227757764691) (lf 1711436585126035516)) (node (node (lf 12013723795) (lf 128657893703776) (lf 12013723795) (lf 12013723795)) (lf 8929061901273753084066) (lf 1794139) (lf 3506487)) (node (lf 120409073885339) (lf 12685107379) (lf 6912794663) (lf 3424627)) (node (lf 123705863905425) (lf 12027736542807803314182) (lf 132507057856721) (lf 128653330300956))) (node (node (node (lf 94567664820362) (lf 119859250413626) (lf 94567664820362) (lf 94567664820362)) (lf 97318524510351) (lf 133605092909203) (lf 3285391)) (node (node (lf 30238650343447) (lf 131957099724906) (lf 30238650343447) (lf 30238650343447)) (lf 16443187381) (lf 53332555816989) (lf 3227973)) (node (lf 103914386137229) (lf 68723839311901) (lf 108807751488355205487820872) (lf 3391869)) (node (lf 1417379) (lf 12101532530700077023240) (lf 134706483716275) (lf 126454441230366)))) (node (node (node (node (lf 2617368583) (lf 15033172003) (lf 2617368583) (lf 2617368583)) (lf 3825541159) (lf 6241787981) (lf 139104933028083)) (node (node (lf 44531361898505) (lf 14362001475) (lf 44531361898505) (lf 44531361898505)) (lf 106114751783057) (lf 1761367) (lf 3490077)) (node (lf 7896026205551422750854) (lf 35737953558581) (lf 1135030266232520916) (lf 3440987)) (node (lf 18144022470673) (lf 1532079) (lf 130307900334251) (lf 133050571571216))) (node (node (node (lf 92919001391241) (lf 12886327360) (lf 92919001391241) (lf 92919001391241)) (lf 58827831877675) (lf 15101206729) (lf 206716307144760)) (node (node (lf 7674638256168252833928) (lf 136353804124246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878470707) (lf 16711868569) (lf 3424553)) (node (lf 32437673615371) (lf 106115288604825) (lf 133056343859362) (lf 3178857)) (node (lf 53330676293657) (lf 869298094524989600) (lf 138554573168812) (lf 136349643374616))) (node (node (node (lf 13624254603) (lf 119858981978166) (lf 13624254603) (lf 13624254603)) (lf 7315365933) (lf 63228026183699) (lf 139104127525053)) (node (node (lf 14161436819) (lf 138553498501216) (lf 14161436819) (lf 14161436819)) (lf 3825639475) (lf 1558296054712582170) (lf 3440955)) (node (lf 120407194820747) (lf 12550758555) (lf 127008828350631) (lf 3309941)) (node (lf 8265006124671624773776) (lf 127008023060679) (lf 132506990739664) (lf 138548935098396))) (node (node (node (lf 1215980696489771014) (lf 128655343566906) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 11745452199) (lf 1089990970819895442) (lf 3449251)) (node (node (lf 47830836371475) (lf 133057014022256) (lf 47830836371475) (lf 47830836371475)) (lf 1499191) (lf 68725987057749) (lf 3162439)) (node (lf 8117414157133615939732) (lf 139100906021037) (lf 132506789404841) (lf 3539325)) (node (lf 1482925) (lf 13490512009) (lf 134156727894194) (lf 136350046027806))))) (node (node (node (node (node (lf 1204359) (lf 12215148598) (lf 1204359) (lf 1204359)) (lf 10847144904496058220550) (lf 1663051) (lf 2007157)) (node (node (lf 9731956871) (lf 12885450816) (lf 9731956871) (lf 9731956871)) (lf 35737416605713) (lf 7852499029) (lf 3211535)) (node (node (lf 87421443301523) (lf 138555109113976) (lf 87421443301523) (lf 87421443301523)) (lf 1396146674501828646) (lf 105181121517887267174711324) (lf 3342667)) (node (lf 1288047087694594070) (lf 139101174472877) (lf 132506789159081) (lf 11678122000))) (node (node (node (lf 10134610055) (lf 15704809578) (lf 10134610055) (lf 10134610055)) (lf 7046897705) (lf 13624729743) (lf 134706483601589)) (node (node (lf 114908697059469) (lf 16107044931) (lf 114908697059469) (lf 114908697059469)) (lf 132503030833297) (lf 1540278906820018198) (lf 3490079)) (node (lf 101715094446217) (lf 66524279136297) (lf 193520556802128) (lf 3318163)) (node (lf 53328528793625) (lf 864793395251757214) (lf 129758144315562) (lf 100065759117336))) (node (node (node (lf 1006739467) (lf 1425509) (lf 1006739467) (lf 1006739467)) (lf 129205167055019) (lf 16174948497) (lf 136905574121656)) (node (node (lf 3422740499) (lf 128657491050586) (lf 3422740499) (lf 3422740499)) (lf 133602945179827) (lf 15101141145) (lf 3162419)) (node (lf 85232590957988797898440714) (lf 1531963) (lf 958565) (lf 3342701)) (node (lf 88521223381137) (lf 598083) (lf 1974385) (lf 102265050841116))) (node (node (node (lf 13624369291) (lf 131953610063926) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 133605092925651) (lf 1139544861982818492)) (node (node (lf 117108257235091) (lf 16643981413) (lf 117108257235091) (lf 117108257235091)) (lf 4094074901) (lf 120960977617050) (lf 3408193)) (node (lf 1286173) (lf 68723839311931) (lf 127008761233574) (lf 3424633)) (node (lf 811043) (lf 1035945575462789254) (lf 1990771) (lf 102265185058846)))) (node (node (node (node (lf 1335443) (lf 12886237248) (lf 1335443) (lf 1335443)) (lf 127005338427527) (lf 14698504331) (lf 68727329415253)) (node (node (lf 11745222795) (lf 12885729344) (lf 11745222795) (lf 11745222795)) (lf 62126769446929) (lf 14832804051) (lf 3277077)) (node (lf 118209782161559) (lf 12416639155) (lf 123709890977949) (lf 3359063)) (node (lf 10805829787) (lf 7084401006900703232156) (lf 7315742819) (lf 9664225296))) (node (node (node (lf 13355901063) (lf 16241680498) (lf 13355901063) (lf 13355901063)) (lf 15637749927) (lf 13557612686) (lf 1135043461982863540)) (node (node (lf 114910844559501) (lf 119861129461846) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607889) (lf 15101255893) (lf 3227941)) (node (lf 32437673631771) (lf 66524816023593) (lf 1585320401323032608) (lf 3490145)) (node (lf 18143888220177) (lf 1441187618913452080) (lf 110016382146554406048989228) (lf 117657945423896))) (node (node (node (lf 5033287691) (lf 16241770610) (lf 5033287691) (lf 5033287691)) (lf 3288703019) (lf 132506252353681) (lf 1711436585663037532)) (node (node (lf 5570453523) (lf 138553095848026) (lf 5570453523) (lf 5570453523)) (lf 133602945163411) (lf 1008923978503880856) (lf 3359031)) (node (lf 120407060603027) (lf 1414163272303001626) (lf 7047274535) (lf 3285391)) (node (lf 123705863938193) (lf 1745097) (lf 7584161873) (lf 119857237147676))) (node (node (node (lf 42333143965709) (lf 105565599039546) (lf 42333143965709) (lf 42333143965709)) (lf 8707709976289488486540) (lf 133604958691475) (lf 3195139)) (node (node (lf 1237015) (lf 133056342933606) (lf 1237015) (lf 1237015)) (lf 16443154611) (lf 53332555817045) (lf 3547567)) (node (lf 103914654638235) (lf 68723570860061) (lf 66527500754985) (lf 3187075)) (node (lf 1859747) (lf 7047094345) (lf 1666395641519685682) (lf 119857371365406)))) (node (node (node (node (lf 2617319431) (lf 14362632278) (lf 2617319431) (lf 2617319431)) (lf 8486322021408760414342) (lf 5436448843) (lf 112434528969722038816768052)) (node (node (lf 6420178585566483398790) (lf 133053792796736) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132503030849709) (lf 1745045) (lf 3522841)) (node (lf 118209782210711) (lf 12282290327) (lf 139103322218709) (lf 3539287)) (node (lf 720663361889681550) (lf 1581231) (lf 7181459499) (lf 126453501706256))) (node (node (node (lf 40134926016521) (lf 16912769148) (lf 40134926016521) (lf 40134926016521)) (lf 15637881001) (lf 62128917192777) (lf 2039929)) (node (node (lf 7674638247921714299016) (lf 128657222615126) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32439284441139) (lf 15101255833) (lf 3162407)) (node (lf 50031738724379) (lf 106115288703129) (lf 106993846205060452603936802) (lf 3195235)) (node (lf 53330676293661) (lf 12953559225) (lf 139104396091565) (lf 128653061865496))) (node (node (node (lf 9597722763) (lf 105565330604086) (lf 9597722763) (lf 9597722763)) (lf 4094042157) (lf 63228026200147) (lf 139104664527069)) (node (node (lf 14161207443) (lf 131956428636256) (lf 14161207443) (lf 14161207443)) (lf 8929061900174174208146) (lf 51133398278171) (lf 3522871)) (node (lf 102815008776339) (lf 12685107355) (lf 128108608643271) (lf 3506547)) (node (lf 123708011454617) (lf 14430052551) (lf 132507057856689) (lf 131951865233436))) (node (node (node (lf 1171471) (lf 123157785346106) (lf 1171471) (lf 1171471)) (lf 11879702695) (lf 133605361344659) (lf 3293443)) (node (node (lf 47830836387863) (lf 133056611369066) (lf 47830836387863) (lf 47830836387863)) (lf 16443220149) (lf 68725718605909) (lf 3260741)) (node (lf 121508719730829) (lf 106115557187741) (lf 108807456308923179341512744) (lf 3416479)) (node (lf 1482915) (lf 14027399367) (lf 134706483585203) (lf 128653464518686)))) (node (node (node (node (lf 4764852231) (lf 15033720928) (lf 4764852231) (lf 4764852231)) (lf 7046766631) (lf 7315529805) (lf 136905641320661)) (node (node (lf 44533509398543) (lf 14630469699) (lf 44533509398543) (lf 44533509398543)) (lf 132504104607919) (lf 47834326425623) (lf 3522845)) (node (lf 1253401) (lf 66524279136309) (lf 1008927827197329564) (lf 3490139)) (node (lf 35736342749213) (lf 1532063) (lf 130307900137643) (lf 136349106503696))) (node (node (node (lf 110511187435657) (lf 1425475) (lf 110511187435657) (lf 110511187435657)) (lf 58827831861259) (lf 16174948553) (lf 206716307046456)) (node (node (lf 1204243) (lf 138552827412566) (lf 1204243) (lf 1204243)) (lf 63225610002451) (lf 16711950549) (lf 3244331)) (node (lf 50029859659787) (lf 136902151184553) (lf 133056612294818) (lf 3211625)) (node (lf 53330676293649) (lf 581699) (lf 925803) (lf 138548666662936))) (node (node (node (lf 10403045515) (lf 123157516910646) (lf 10403045515) (lf 10403045515)) (lf 12684992683) (lf 102157552558725185994768402) (lf 139104597410012)) (node (node (lf 7748434236364146507923) (lf 15435874405) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094074931) (lf 1558295504352788506) (lf 3506491)) (node (lf 120409073868947) (lf 1548349) (lf 127558852821190) (lf 3342709)) (node (lf 8265006124671624741008) (lf 15503909063) (lf 132506990739632) (lf 10603487262))) (node (node (node (lf 87420906365067) (lf 131953878499386) (lf 87420906365067) (lf 87420906365067)) (lf 11745452175) (lf 1744981) (lf 3514795)) (node (node (lf 30238650327047) (lf 136355548954736) (lf 30238650327047) (lf 30238650327047)) (lf 31339772796951) (lf 53332555767837) (lf 3211591)) (node (lf 8117414157133615939724) (lf 139100906021021) (lf 136904835915977) (lf 3383707)) (node (lf 98967590600866) (lf 1712329) (lf 134156727763122) (lf 138549069316126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1c484c28f1079 0x24361ff83d09217 0x243e21783f70855 0x244642485c11099) (w 0x1b94489c77f0d41 0x1b9248bc187122b 0x5040c349198efe 0x1bb634086ec9237)) (q (w 0x19fc375491d876a 0x1d9a48fc6a7076a 0x248e37489218ed2 0x249e1da89258c76) (w 0x134a494c14110ed 0x14e42af492b87fe 0x24be25d83d0925b 0x1cb2498c9130ec5))) (q (q (w 0x1d9e3b389338ed2 0x24de31e89358a5a 0x21ea49cc1ad0a59 0x1ca249dc8c50282) (w 0x1dfc3b1493d9226 0x25063bf8728927f 0x1ca436cc77f0db1 0x24fe49f86ce9287)) (q (w 0x162a4a2c40d09c5 0x24342164947845e 0x252e22083d09293 0x1f5a354c6810d51) (w 0x10ba4a6c8c909ea 0x40c48d494f87a6 0x1f5a4a9c1ad12a3 0xf4c216495586ca)))) (q (q (q (w 0x25661e984a092af 0x91e3f182470fcd 0x256e21d81bb0a59 0x25762df85c311d9) (w 0x6b44afc1410311 0x6b40d4879492c3 0x1e441ef879692c7 0x7b4168801092cb)) (q (w 0x25a6222842c92cf 0x1aac363c76f0d8d 0xc1a4b5c1f30586 0x156c2c4496d864a) (w 0xd9c1d7496f87f6 0x18541b4865092e3 0x69c07a818a92e7 0x25de17482d292eb))) (q (q (w 0xd344bcc6d90dc9 0x6b41b383b112f7 0x2234286889a92fb 0x16c42ee497f9116) (w 0x260e30e85fe9303 0x62a4c2c5b10b45 0x1caa4c3c3b3122a 0x1f8a4c4c7750eee)) (q (w 0x1fc24c5c399072e 0x205c008498d8396 0x264604a8838931f 0x1cba4c9c6830ee5) (w 0x265e37589958e62 0x19f436949998a56 0x1b4e49e852a8cfb 0x266e3ba87770dcd))))) (q (q (q (q (w 0x54c008499d8766 0x1dfc38c499f829e 0x1b7a4d1c7291343 0x1ddc36d49a58cfe) (w 0x1c7a4d3c6a30db7 0x267c43a49a5934a 0x206c00849a99016 0x5540a681511037)) (q (w 0x26843b949a99352 0x26b628a88dc9357 0x4241bc8370021 0x207c008480f901e) (w 0x202e4058010903f 0x1ad41e6867b0df5 0x26c621e83d0935f 0xf424d9c3df0851))) (q (q (w 0xf424dac4c70982 0x12cc49749b78a2e 0x26e63bf86ce925f 0x1b924ddc9230c79) (w 0xad41a749bd9372 0x270633f86d4937f 0x1c4a4e1c6a70616 0x271e35289c58ed2)) (q (w 0x1dfc38749c9894a 0x1a924e6c7631397 0x34c08e49cf8cfa 0x201e403801093a3) (w 0x222442d83251179 0x27564e5872893a7 0x1a9a3bac7770ee9 0x2464387467f8cfe)))) (q (q (q (w 0x223419288da8d4f 0x19d4364491990be 0x7fa33ac6b1058a 0x1bc41e646b1902e) (w 0x7cc33d86b4902f 0x1ad638784a48cf7 0xeca387c0d709cd 0x1b6c36849d7932e)) (q (w 0x17f24ecc30d069e 0x14e42d249db8c3a 0x277e22489b693bb 0x1c444f0c7770e35) (w 0x10b24f2c4db13c7 0x110c48049e787ae 0x22e42bc88b493d3 0x27b62be856493d7))) (q (q (w 0x18c04b49ef8412 0x62a04bc42d0852 0x27c63f188411392 0x1fda4f9c40f09c5) (w 0x23124fac7f90b7e 0xd943ee49f788b2 0xd943e949f986ce 0xd9444049fb90f6)) (q (w 0xdd442949fd8fb2 0x247c0c549ff8f86 0x280e40180109403 0x178a10ac1e90429) (w 0x1622502c22b045e 0x281e2f085df0802 0x28262e185c111e9 0x21ec3fa812f0fa5)))))) (q (q (q (q (q (w 0xffc20185e29417 0x10b41ff8450941b 0x21342df884a941f 0x237427d88c09423) (w 0x9ac2d34a138fa2 0xf3c228425f84be 0x285e1f1842c942b 0xd0e1a281fb0685)) (q (w 0x1b741a2c7690ea9 0x28663bf87508eab 0x16ac2ef4a1b8dca 0x287e4cd83b0943b) (w 0x1d42510c46507a1 0xf8421749939326 0x14be3b3852e9447 0x10b2512c7630c7d))) (q (q (w 0x1dd43b24a278862 0x28ae4bc834e9453 0x1aac516c76f0cd5 0x18ea517c1f30006) (w 0x182c31e4a318ad2 0x28d630487fc9467 0x18f23a9c7770ea5 0xa142f04a378ec6)) (q (w 0x1a0c3a885ec9473 0x28f620280409477 0xa51aca350ffd 0xf9a335c66d0cd6) (w 0xbc216466d87ee 0x28fe30485ee805f 0x2906185893f0c7d 0x19b6217866d0855)))) (q (q (q (w 0x290e19183250f79 0x20f2522c97906a1 0x2152523c839064a 0x10fc1e84a498646) (w 0x1a0634086e09497 0x14bc370c3290c79 0x14f60f7853c8a5f 0x16a2526c6d90ee5)) (q (w 0x10ba527c06500ce 0x18c2d44a51881a 0xc941da4a5380c2 0x28962b58a2494ab) (w 0x17b252bc5b10b49 0x181c32f4a598c0e 0x181c1af866294b7 0x297e2d8865e94bb))) (q (q (w 0x17c2530c3250fd1 0x14441e84a63857a 0x18c2533c4e314cb 0x26f41844a69892a) (w 0x13b4303866294d7 0x29be0af84e694db 0x29c633282f70cbd 0x138a539c2bd069d)) (q (w 0x124423d4a7588d6 0x29e62ec85b894ef 0x158a53dc57b0bb9 0x16ac2ee4a7d8402) (w 0x2a0614285e294ff 0x1c22541c4990cc9 0x181c31e47098ede 0x2a1e28589b0950b))))) (q (q (q (q (w 0x24604880951405 0x198a544c40d09d5 0xfec11c4a8b8c52 0x25441e423987fa) (w 0x2a36100830a87fb 0x20f2547c3291131 0xf642164a91874a 0xf5c25783d09527)) (q (w 0x12341e84a95895a 0x2a6623884ea952f 0x10aa54dc3df085d 0xf5c1e84a9d80be) (w 0x2a861b787c8953f 0xb601680310959 0xffc551c49307a1 0x2a9e04a842a954b))) (q (q (w 0x1fa2554c3d70851 0x8d42c44aab9522 0xf42556c5dd0bc2 0x10141e84aaf892a) (w 0x12d41e84ab1892a 0xf842564ab3895e 0x2ade0e08532956b 0x2ae61e8849309cd)) (q (w 0xf4255dc4c507a1 0xff43f44abd87f2 0x1a0c3a885ea87fb 0x2afe24783d08ea3) (w 0x10a2285c50b07a1 0x1dcc32a4ac18886 0x28b437846838d06 0x28ba378c3cd0006)))) (q (q (q (w 0x18d2516c2b70576 0xf4232dc65b05ee 0x26bc0f94ac38892 0x2b161ff8532935f) (w 0x1e92563c4950cbd 0x14a2564c8390646 0x10ec29649d793ae 0x65c033842e9597)) (q (w 0x12642fd4acd811a 0x2b462068428959f 0x12b2569c50d0cc5 0x26f41da4ad587f2) (w 0x20f44288a470612 0x198c4294ad79072 0x19d633a81f295b3 0x16e256dc9c70945))) (q (q (w 0x197c2fd826b0b36 0x24f42944add8cc6 0x13b4570c18715bf 0x2a642718ae3825a) (w 0x3dc0c34ae588e2 0x2ba63bb86a295cf 0xd3c575c9a70311 0x1592576c3670352)) (q (w 0x17ea577c40107ee 0x269c1a84af18a72 0x2bd6135865e95e7 0x2bde18489cf0315) (w 0xec257cc3750761 0x1a0c38c4afb9376 0x116442d468389b2 0x2bfe2bc85e295fb))))))) (q (q (q (q (q (q (w 0x2c0625289d50a59 0x246c38dcae90e35 0x178a574c14109ba 0x18fc581c2850ad2) (w 0x2aea582c331076a 0x99c2dd4abb897e 0x14b2583c5e30bba 0x2c2e0c48b09927a)) (q (w 0x2722586c12f030d 0x1e82587cae701ee 0x12b2588c781033a 0x13cc26e4b1387be) (w 0x10b40148096962b 0x2a760338a9c812f 0x136c58bc9a30a51 0x17ac39887569633))) (q (q (w 0x1b8c3834b1b8e3e 0x2c76001840b0cf2 0x1c5258fc2b50bfd 0x2c8618489c19382) (w 0x61c591c9cf0611 0x2c9e2d88852964b 0x1c4e38989330a51 0x1cc436a85550619)) (q (w 0x62a499c1030e5e 0x61a594c4a3138e 0x27240c34b2b9612 0xd4a596c1031393) (w 0x1954161836d0482 0x1cc436f877b12e6 0x214c27985290e5e 0x1b0436589110b62)))) (q (q (q (w 0x3f400186770e4e 0x1634400883f0202 0x1f0a4b9c1410b56 0x2c9c4884b2f8342) (w 0x14a4598c4f3164f 0x246c350877f0e52 0x1f0a350c7e31076 0x13d44298b3386fe)) (q (w 0x1dfc35a4b3589e6 0x2b6235ac7291266 0x24ce27684f3166a 0x1ad608186b50a51) (w 0x1a8237dc6fb0799 0x2c6256cc7e3034e 0x1b8c38684611662 0x3cc07880030cf2))) (q (q (w 0x12cc3d28ad9034e 0x127423f8801107e 0xe8c41d87e30282 0xc5454a40f3808a) (w 0x1184079884488c3 0x17fc16782cd0022 0x3ce2f38803092a 0x14a4230c9410d9d)) (q (w 0x3d40d386cf8612 0x2a564cd86549283 0x2cc61b381bd0762 0x2cc459bc98b1079) (w 0x25043f1839f1076 0x24442d8885309e6 0x1e9419482b50b56 0x12542ff88390966))))) (q (q (q (q (w 0x291c0d686ce9283 0x1b3e1c98839107a 0x3cc258894110a1 0x2acc42240f39086) (w 0x24cc35a40f381e6 0x21243f18ad9034e 0x2cc441e494181f2 0x191c1cc84f30636)) (q (w 0x11442d885d510a6 0x25041cf80891076 0x187c2d584c30f4a 0x20e44208525056a) (w 0x175418786469283 0xb3c008808108a2 0x17fc25f88451282 0x10a421788030c3e))) (q (q (w 0x2624327494187ce 0x188c42984f30a4e 0x6ac35a4ad98c0e 0x2ce61b3883a9663) (w 0x262c1cf8b3b907a 0x19545988b3d8fc6 0x149c39787310ef6 0x111c429878709e6)) (q (w 0x21242d589110b62 0x210441c82b50862 0x6ac4b986a0967f 0x23404087e30f0e) (w 0xb34008883b008a 0x17fc59f82fd059e 0x214442085e71006 0x10bc2d5843115b2)))) (q (q (q (w 0x1a864a083e70852 0x24424a0c3290c7d 0xf9c35088451582 0x1e92079c84301e6) (w 0x1cc438a46a18986 0xd3c52686548e2b 0x440b0883b06de 0x1f0c09682b501b2)) (q (w 0x214c2ff8803133e 0x138c27685110932 0x3ce2d580f309d6 0x17ea401c39f0fc5) (w 0x267e2cd8973892a 0x1bb457c40f381e6 0x1bbc36b4b3f8e66 0x2d0621884288daf))) (q (q (w 0xac2144b4387a6 0x9c2174b458856 0x2cea5a3cab507c2 0x20e459dc39b072a) (w 0x1dec32a8b3d1662 0x17fc39782b50e62 0x21042798ad90a4e 0x111c4228787168e)) (q (w 0x24445a284310886 0x210c07988490b56 0x138a079c99f164e 0x267c0798ad98926) (w 0x267e2218b4481e7 0x3ce079853912e5 0x2c9e3c380890fc5 0x2cc62148b4507cd)))))) (q (q (q (q (q (w 0xf425a4c3951079 0x268c29540f381e6 0x5040d684db1697 0xe5441d87e3107a) (w 0x1f8a5a6c39b0746 0x2a5c0794b4f835a 0x1e1c0d587e281e7 0x2d4e081818696a3)) (q (w 0x186437c87270eb9 0x27142514b55879a 0x11ac1e84b578e5a 0x1bd637a83cc96b3) (w 0x159a5adc3e30acd 0x10b24a3c55f128e 0x75c3d24b5d8052 0x2d7e41c8a470652))) (q (q (w 0xd341a981411679 0x2d8e30e865e96c3 0x2d960d581bf166d 0x5041a94b678f0e) (w 0x3dc3d24b699076 0x2db60a084dc96d7 0x2dbe25289d50a4d 0x18d237cc6f90799)) (q (w 0x2dc62fd860505de 0xec25b9c7670c71 0x6f459b4b75948e 0x6fc5934b77834e) (w 0x6fc1d84b27835a 0x2de61d1883d148e 0x5040988b331075 0x20ec1cd88389667)))) (q (q (q (w 0x1ad60a086b516f7 0x2cf45bec3b31079 0x1c6458a86b51316 0x1ca4398877f0dd6) (w 0x2dfe27985290e5e 0x6ac41e82af0f0d 0x6f43504b81835a 0x2dfc5c0898b107a)) (q (w 0x17845988285080e 0x21244208911056a 0x2d8441d46a181e6 0x2d8615a823b06b2) (w 0x20f41d884c31591 0x1f8c4c58b3d0746 0x101c58a84f30d6a 0x1b7c38c8b610b4e))) (q (q (w 0x1ca4398877f0dd6 0x1e1c5b2852b0e5e 0xad43508431088e 0x3cc42488411222) (w 0x1cc438f46a189e6 0x2dfe2498b628e3f 0x3cc5bf86a110a5 0x17fc2588abb108a)) (q (w 0x13aa350c3d10c3e 0x200c41d4b7f82c2 0x210c2068ad89707 0xc22350c3d10d42) (w 0x25144214ad98206 0x8ec1ac8b68970b 0x1b3c41d4359856a 0x12b40a080ef062a))))) (q (q (q (q (w 0x169c2038421162a 0xd6627982b506b2 0xe8c367cb751079 0xd643f1898b167a) (w 0x1dfc37586df0e32 0x1cbc3948aad0e62 0x214427985291222 0x21143d28b77170a)) (q (w 0x17fc35084af125e 0xf44249865f10a6 0x1ad21acc0f3155e 0x2cf45bc46b58356) (w 0x2c5435a87e31316 0x1c645b085a7080e 0x1cc43bf86eb0dbe 0x149c3c3872f0e52))) (q (q (w 0x24445568431088e 0x214442480f309e6 0x2ab235ac841056a 0x1ad442289110886) (w 0xd642ff89451086 0x3cc249865f10a6 0xd661e886a1155e 0x1a8609881371705)) (q (w 0xd3a35ac5110cbd 0x1c660a085291286 0x2cfc294472f835a 0x18fc49183b08eff) (w 0x2cfe28b865e9287 0x197c4294b618c46 0x2dd627684f316d3 0x14ca5bcc1031071)))) (q (q (q (w 0x15a42ef4b838926 0xed431f8285170b 0x2e1e41e8a47037e 0xf425c4caed1079) (w 0xd661ac853912e6 0x194a5c5c5690c71 0x15e42ee4b8d949a 0x2e460cd8ae6971f)) (q (w 0x14ea350c6a10f85 0x7b416b453b83de 0x84e0f4821285af 0x92a29fc1ef0a7d) (w 0x7ac126424b83d6 0x85e0f48216849b 0xb5216cc1ed05b1 0x7b416942d583da))) (q (q (w 0x25de0f6897685a7 0x196a048c08d0121 0x78c120465b8932 0x15d62a185748483) (w 0x18622bbc5430aed 0xf0420546198a8e 0x186e2a3861a8817 0xb1230bc5470c2d)) (q (w 0x79416142c583ca 0xb060f282c08587 0x118a2d7c5450b5d 0xf0c22f44638786) (w 0x81e0f0820688bf 0x14da1eac3bf07a9 0x7944b5453783ce 0x2c761e08b1c92d7)))))))) (q (q (q (q (q (q (q (w 0xa33bc6770005 0x19bc00146798cf2 0x19c633880028cdf 0x7ca001c6730005) (w 0x1ab40f946738d56 0x1ab635781f28d57 0x8a20f9c6b303e5 0x1bcc1e642298d7a)) (q (w 0xf3637b83cc8d5f 0x17121fac70307e9 0x1d2c2e246b38e9a 0x17163a485c48d7b) (w 0x1a4a34dc7770d35 0x1da411446938ed2 0xfd63b483f48453 0x1a7234ac7310d29))) (q (q (w 0x1bbc345469d8e62 0x1a5e37786968d17 0x1cd234fc6ef0d3d 0x1dbc37e46ef8ede) (w 0x1ade3b786b68de7 0x1cda2e2c76f0b89 0x1dc433746f78ee2 0x1aae3b886aa8cdf)) (q (w 0x19c2357c7710d5d 0x1d8435646718ec2 0x1bd63b086f48d5b 0xa37ec74f0e09) (w 0x1d3c1e640038e9e 0x1c0e393870a879b 0x1be233bc7270ced 0x1b8c34246f98e4e)))) (q (q (q (w 0x1b0e37186c28d0b 0x19e2366c6e30d99 0x7a400846798dc6 0x7de0fb801083d3) (w 0x420f7c1ef0021 0x7b400841eb83d6 0x7d60fa801083db 0x42371c8130021)) (q (w 0x208c00847058fc2 0x1c9e41780108e17 0x42398c82b0021 0x209c00847359066) (w 0x2600481fe8023 0x7fa006c00d03fd 0xf1429b400f801e 0x8bc4b741ff8a82))) (q (q (w 0x1cde0d38b0e8a6f 0x10a23a4ca9706b1 0x1b6c1a7474b87a6 0x7e42c485e28e9b) (w 0x17ea3a7c5bb04ce 0x240f647618a76 0x5045734769801a 0x72c0e087a50fc6)) (q (w 0xd941d8476f8332 0x1dde2e1884a8ee3 0x2be23f0c8490e92 0x3742fe48138662) (w 0x248431c482388f2 0xed2415c779104f 0x15bc4d7482f8662 0x1bb41d9456d8ada))))) (q (q (q (q (w 0x20ce1d187e28adf 0x25be3f183a31071 0x128c07b89af81f2 0x2e4e2e18848961f) (w 0x19dc3654b959096 0x2e661b3834e972f 0x2e6e31e89cd0945 0xd945cec12f069d)) (q (w 0x1d363a686a2973f 0x2d4a5d0c6d70611 0x123c5674ba38262 0x17f42488604959f) (w 0x2e9e4f184de974b 0x1f8a5d4c3951071 0x18c20a4bab8312 0x2ebe2168429175b))) (q (q (w 0x110c5d8cb070aae 0x2ece26a86491422 0xcc41d889150edd 0x6641dc883d071e) (w 0x20ec2dc84430a66 0xd7c1aa826b05d6 0x2ecc4298b3f0cc6 0x2aec42087a510a2)) (q (w 0xf4424984af0982 0xee63f085ff0e92 0x58c3c381d11711 0x63c03b80870fc6) (w 0x28442218533085a 0x58a0c7c83b025a 0xb4c29983a302de 0x198c56e82eb0886)))) (q (q (q (w 0x7b41f1818f10a6 0x139c4f9835b01b2 0xad41dc884309c6 0x1d241e884930bfe) (w 0x25cc1e884950fc2 0x9ac2dc416f87a2 0xd6e59f818f8cc6 0x5be1e8848d02dd)) (q (w 0x62c08080fd0cf1 0x1dbe1b9867a8773 0xec23f0c3e31405 0xeca4b9c3670662) (w 0xe6c59c4add952a 0x2cfe22989589673 0x2e261da89230c7d 0x17842ee82850ad2))) (q (q (w 0x3c0048a029767 0x114c2ff4bb5801a 0x15925dcc2b5176f 0xec25ddc5690402) (w 0x4c45734925924a 0x75c0e887a50f86 0x15e45834bbd8332 0x16ac1428adc977f)) (q (w 0x2b762bc85dd0bc6 0x2de64c5839516f1 0x280a5e0c4530945 0x20ea08cc1130232) (w 0xec43e1836702aa 0x2b9c3d24af995f2 0x16ac3274bc38fc6 0x2f1e37683b0978b)))))) (q (q (q (q (q (w 0x136a5cdc0f91735 0x4c45738bc98e36 0x7140eb87e30f4a 0xf9c2164bcb8332) (w 0xed25e6c063000a 0xcc407b84a30d4e 0x242c41e87a50fc6 0x73c0e881cb0382)) (q (w 0x25644a346a78332 0x1f0c24d817c92b3 0x4b459981310cc6 0x2f4615e8b24979f) (w 0x13ec1ba899d0ca5 0x61c3f1499d8c12 0x2f561bf866297a7 0x2f5e2d482610b79))) (q (q (w 0x204c3d24bd98b46 0x242c3be81d50dda 0x13ec1ba899d0ca6 0x204e0cc8609107a) (w 0x11645de80f715b5 0x75c3d281c50fc6 0x267607c84a283af 0x2c825dec02903d1)) (q (w 0x128c1948b21857a 0xe4c5bc88391076 0x6e41da4bdb872a 0x1bb422287871216) (w 0xcc4304863d0eda 0x272c5874bdd907a 0x242c1d78b0f8dca 0x214c331835f088a)))) (q (q (q (w 0x2f6c41e833117ba 0x12544268aa30a66 0x210422c84c10f4a 0x5bc42783d1095e) (w 0xca45cd4bdb90a2 0xd7c58783b09737 0x20f442983310cc6 0x1f0c0cc81d71026)) (q (w 0x2f6c42684590d4e 0x130424a88410f4a 0x214455183d1095e 0x2ca2353c16f109e) (w 0x2c3e07b88138346 0x20e25edca5f10a5 0x18245cd8afb1672 0x110c2994b398662))) (q (q (w 0x2f7e3538bdd9546 0x1d8c1d88a5d0c79 0x2f8638b89cb0dda 0x2f8e355873f0aed) (w 0x2f9625085510bd5 0x10b43f1808d0829 0x128c1e980f71582 0x214c5f085b10942)) (q (w 0x20f41988bb31672 0x21043d2845903ae 0x66425784c10a62 0xf4426a86a717be) (w 0x5bc42788511546 0x75e03b8956811b 0x251450846a7894a 0x2a745a28a0292af))))) (q (q (q (q (w 0x17a431e44e189c2 0x20e45af8b398612 0x2f7e0818b7a96bf 0x128a5f3c1a315cd) (w 0x2714490839516be 0x3dc57386a50cfa 0x2d7e0cc81c50fc6 0x244c49086e51609)) (q (w 0x285c5014be98d4a 0x1f8c0ac809117d7 0x170c4248be915ce 0x212c0cc8b5f107a) (w 0x255c22189450a66 0x139c3d2812d00ce 0x1234260884109c6 0xf440468843095e))) (q (q (w 0x5bc42788511546 0x2d7e20d8b1c811b 0x280a5f6c38902f9 0x21020aec15d02b2) (w 0x1c041ea4bef88b2 0x63e0c7865e97e3 0x4b42734bf38c52 0x2fde09684e897eb)) (q (w 0x2345fcc4bf07a1 0x2f662068bd8811b 0x136a5fdc12d16a5 0x2da25fec13109f6) (w 0x1e925b4c6070c12 0x72c41e890b105e 0x1992485c19903a2 0xbdc3184bff85ee)))) (q (q (q (w 0x242e0e7890a9803 0x1992601c3450e39 0x275a600c65f1802 0x2cd43324c05836e) (w 0x89c2bb4c0789da 0x20ec15e8838844f 0x291c31f45778746 0x302e1d8883c9813)) (q (w 0x1994606c51b07a1 0x6b43e1883d0712 0x114c26c4c0f8342 0x304e20384d89823) (w 0xd6429c84530b46 0x2b1e2498ac6982b 0x2ddc2944c1787a2 0x306e5638c009833))) (q (q (w 0x16ba60ec1bd0761 0x976327865304ba 0x157a3a1c7430b5d 0x29fa60fc3dd0af6) (w 0x308631c864f0ad2 0x157a611c45309b5 0x14e460f43dd87ba 0xfec1fb85dc984b)) (q (w 0x178420085de984f 0x30ae61280f29853 0xf42616c2af0bc5 0x30c61ac8c2f88ce) (w 0x168a619c53916e1 0xb9430c4c358a72 0x119c2fd4c378c7e 0x30ee10585649873))))))) (q (q (q (q (q (q (w 0x18e261cc6231871 0x18942fe4c37986e 0x30cc59f892c987b 0x2cfe1e7857b160e) (w 0x128425280c908c5 0x6840db8b36987f 0xf4423583589883 0x18e4113863c9887)) (q (w 0x2ea65d4883c844f 0x1cfe357873f044d 0x141a622c14f1405 0x157a283c6f50e46) (w 0x1e9237ac5eb0a6a 0x280a391cb77125e 0x138c274847302a6 0x9741e48226988f))) (q (q (w 0x20ce4198a46844f 0x15a42f18c2d1702 0x148a624c6390c7a 0x1772625ca9902a6) (w 0x26242944c4d8cae 0x265c2944c4f8ca6 0xd62629c3b118a3 0x97262acc33079e)) (q (w 0x312a3a2c6f90e8a 0x11c41ac8413079e 0x315e35d82069897 0x2f5e29c8bd71869) (w 0x42c0a58083032d 0x6fc3d287c30f0e 0x1f8c0cc8b77036e 0x1582041c98b107a)))) (q (q (q (w 0x14a2085c56707f6 0xd946024b5796ae 0x31663698186980b 0x316e1ff84031301) (w 0x1b5c62ec2b50611 0x31861c9883c98bf 0x318e41c83290611 0x11ea632c2b5059a)) (q (w 0xeca633c4e901b6 0xe8c41e87e3033e 0x2b0c2994c69872a 0xaf40a0896e98d7) (w 0x17fc09689be92df 0x157c4244c6d89ce 0x31c61fc892c98df 0x3042639c0f70949))) (q (q (w 0x30465eb8c55080e 0xca45d4c3311751 0x31de2bd8b0698eb 0x308263cc4530bdd) (w 0x17aa610c7751242 0x2dac2514c7b83fe 0x16c45d94b6b898e 0x31fe26183d098fb)) (q (w 0x31fa640c9950a55 0x32163d28c838996 0xa1450e4c8796ee 0x1bb43ba83b30caa) (w 0x10c429587330e56 0x144c1e84a1d95ba 0x1ab435f82408a27 0x28762bc8a1c8d7f))))) (q (q (q (q (w 0x177a56ec365069d 0x7e41158c898b76 0x15841d180310426 0x1952645c5790abe) (w 0x323629589899312 0x2814647c0310425 0x15e42b0855f0746 0x15de1cf85769923)) (q (w 0x323e2b08c8f0abd 0xf42649c1111405 0xc6c3234c958962 0x326625c8c94992f) (w 0x157a64dc0650495 0x15fc1ee4c9d8afe 0xd761ae8c9a87bb 0x138a64dc12f06a1))) (q (q (w 0x97c3324c6798ce 0xd742d4425f8b6a 0xec212fc4e904be 0x327e41e835d86ce) (w 0xeca650c14f09cd 0xccc3234ca386ce 0xdec3314ca58c56 0x1ae4103437b8c56)) (q (w 0x329e1c686648d73 0x15a44c04ca98b6a 0x32b63158bb49957 0x168a657c3cf0119) (w 0x2b0c4c04cb18a7a 0xe2c1c68bb49967 0x3bc08b8bd2996b 0x32de1b389d697a7)))) (q (q (q (w 0x13d43e18cb50cc5 0x32a43e14cb989da 0x19ca65dc4ed09ea 0x32d43344cbd86c6) (w 0x2e0421885e0997f 0x194a5c0c5290a4e 0x11dc3024a1f943e 0x3cc5328b629983)) (q (w 0x331615385e49987 0x31da663c3671439 0x3d40c34cc987fe 0x33362768bf69997) (w 0x149c327843114fd 0x29fe27987290ee6 0x1982401c1ad1005 0x208c2fd4ccf8b6e))) (q (q (w 0xf7629c83dc9047 0x128426c84070e95 0x1e923a5c9cb1342 0x14a4668cb7718fe) (w 0x100c669c74b0e52 0xb0266ac84108b2 0x1e942f880f90696 0xf5426186110aa2)) (q (w 0x1b2c1e8864f0caa 0x19dc1e4841b0e02 0x3140298b1d0cf2 0x128c26c84db0046) (w 0x268450c87750942 0x149c394872b1396 0x116466a84310c23 0x200441f8c991082)))))) (q (q (q (q (q (w 0x33562c68403109e 0x10a42bc855717b1 0x319a66bc40d1662 0x33665528945091a) (w 0x210c2068c9919ae 0x3356201885319aa 0x170c50885791091 0x211466a8cd79096)) (q (w 0x321e643852899ab 0x116466dc74b0e52 0x10c41ff861099bb 0x3264420845919ba) (w 0x16344278801107e 0x4b40c98baa8c23 0x272c250845309d6 0x14a439987290d52))) (q (q (w 0xfe46688cdd80ee 0x2104214842b07a6 0x103464c8cd919a3 0x157a308c6111086) (w 0x10c45834cd987be 0x2714396852719bf 0x2f0a670c4590942 0xf44096815d0986)) (q (w 0x2c1c552842109ca 0x1aa44e584a108a6 0x332429487330e52 0x28425e1c3e307a6) (w 0x214c3088ce3960e 0x130c0dd87a499cb 0x339422383d10f0e 0x210467088431786)))) (q (q (q (w 0x33242af8cd907a6 0x14fc2e18a111092 0x211466a86111096 0x2cc2308c853109e) (w 0x25125e1c42907f2 0x2a9432f4cd5891a 0x136c65a86a099c3 0x1ca448889a10b02)) (q (w 0x2a942938a5f0cc6 0x190466b8cd30862 0x297c48846a18806 0xf441ea84950a92) (w 0x334e2c68b1d0792 0x14fc637c5c318dd 0x19e43808cd31096 0xf4c0118053018a))) (q (q (w 0x128425184d909b6 0x149c39489cb1342 0x336c21883ff154a 0x326442084590d42) (w 0x213c4228801107e 0x2445d546a18c22 0x10346684cd380ee 0xf4c63987e299a3)) (q (w 0x170c424855f1922 0x212c29f8cd71422 0x1ca44e5884119a2 0x31ba648cb770a52) (w 0x14fc21085b90baa 0x2514271826b1096 0x12542468ac70cc6 0x32441ff8aa5099e))))) (q (q (q (q (w 0x210c64c8c830f4a 0x184630888450d42 0x2c7438083c907a9 0x14c1e4c0c50cf2) (w 0x128426c84db0046 0x5745d546a18946 0x128422984eb025a 0x10ac5a283d300ee)) (q (w 0x9841254bab8852 0x324664987e298df 0xa4614886ab0d89 0x1b1604380811405) (w 0x17ac2f882e30c35 0x1be43ad873903fe 0x2c9c41e475b879a 0x128c01183c89927))) (q (q (w 0x2512029c0530942 0x84a1e4c4990922 0x11b436243118622 0x12462158c6709c6) (w 0x1f8a5f9cbf307a1 0x4b46694cd18316 0x336e28984e899af 0x3bc013818b1921)) (q (w 0x136422984ad1923 0x1ca435489a119cb 0x1e945bb85290e66 0x101c2088077125e) (w 0x339e1ef89b3085a 0x2de43548bcf0319 0x20f43f187170926 0x2c9c04484a1099a)))) (q (q (q (w 0x10ac1e983f900ee 0x66442088450852 0x128401183d499d3 0x1c744e28ceb8946) (w 0x1bfc674840709b2 0x182430588530d5e 0x10cc2e787870c72 0x14a4293843b086e)) (q (w 0x11643a587290ec6 0x20fc4238ce71082 0x213c3088851108a 0x5040c644338a92) (w 0x2de41c986a91076 0x128441e87e30e2e 0xf4c03b8b270112 0x193a674c4290856))) (q (q (w 0x172630486390b92 0x1dc077819519a1 0x166c5bb842f032b 0x251c25987a5095a) (w 0x1a82668c48d07be 0x334442086a188b2 0x172442983d1158e 0x272c4d087751242)) (q (w 0x1ca4395872d0d52 0x20fc1ff85270e66 0x213c2c688511002 0x10cc2188549109a) (w 0x21344218611108a 0x182411344339222 0x1cf43a08bdb044f 0x12543ba89210b8a))))))))) (q (q (q (q (q (q (q (q (w 0x149c1e8872b0e5a 0x339c21883ff154a 0x210c2a485c70b1a 0x2e2c53f4bdb909e) (w 0x1cac610872c94ff 0x2ddc610c5291717 0x213c304892f0f4a 0x16c462d8aac99a3)) (q (w 0x339e4288cd110a6 0x182431e852f1751 0x248452f8b7710a6 0x24bc39684950f4a) (w 0xffc552852707a2 0x213c4288ce70862 0x186030842a8a5f 0x14ba5d4c4110b52))) (q (q (w 0x29fa297c85117b6 0x28645f24a7f8ec6 0x11643048a7f1396 0x286437b8c7a97b7) (w 0x18245ed8a7f0d7a 0x291a5f2c4590b8e 0x18fc3f1898b0746 0x1ca43b185691702)) (q (w 0x31ee2d8874b1302 0x14c20385491961 0x272c4d08b1909b2 0x149c3c3872916ca) (w 0x16c463d8431088e 0x210422c8be510a6 0x20fc42184330a5e 0x184442888451002)))) (q (q (q (w 0x1d42029c58d109e 0x251c22987290a6a 0xffc55289570a4e 0x24441ef89b30862) (w 0x1034428884f0c12 0x2a9454b89448867 0x299412f452f87fe 0x26cc214853d07ae)) (q (w 0x10cc429852f081a 0x14be2498cd48867 0x2cba3a8c3d90851 0x20f4248898b0a26) (w 0x33745b28b270f0e 0x10a421583d307b2 0x24842e449579082 0x149c395872d0eea))) (q (q (w 0x24444ab8431165f 0x253a5f2c84d109e 0x36c50a84a10d8a 0x251427483d108a6) (w 0x1f8a63dc40d14ca 0x127c275818b0326 0xe224fc07708a6 0x28c3428331065e)) (q (w 0x20f44848701076a 0x128c0118b7907aa 0x1dc5b28cdd093e 0xf64220842f0f0e) (w 0x1a2c4e58c7b07d2 0x1ccc39486ed0d52 0x15244ab84310a4e 0x2f944298841109a))))) (q (q (q (q (w 0x21143088851081a 0x184442284331222 0x24bc495403980a6 0x28e20689b30a5e) (w 0x10c42238b670a55 0x193c3bd899519a2 0x16ac2d888530c12 0x2114051853d0b46)) (q (w 0x1034427861110a2 0x297a051c03900a6 0x1d04113885314ca 0x1dd449085c50e7a) (w 0xf44395872d0792 0x255c218843f0a4e 0x10342c6884f0a92 0x31243c342278b8e))) (q (q (w 0x149c294843116ca 0x1dec3bc89951242 0x16c442986090c9e 0x89c29e85a30b56) (w 0x14c20680390146 0x213c3088851108a 0x2c4c077818a8073 0x2241e884690fc6)) (q (w 0xed2029c0770d8a 0x335a051c63f0ba2 0x10344a284e908e6 0x10ce06d84e0844f) (w 0x11a6206894509d2 0x36c2508cd3129d 0x25142748453025a 0x2eb4216449f881a)))) (q (q (q (w 0x17161ef89b309c3 0x2b1c42946858072 0x15a4345c6390c12 0x149c396892119b2) (w 0x10c44278851108a 0xf7c4a383d10baa 0x336434284010c22 0x2c4a342c0390a7e)) (q (w 0x280c10984650226 0x100c207802907a2 0x8bc1ef89b3085a 0x248434583d08e03) (w 0x149c4a3872d0baa 0x1a1438084310802 0xf7c66c85670ad2 0x213c3088851108a))) (q (q (w 0x1382342c0390a7e 0x1c744e284a107a6 0x138622c840709b2 0x14a42708ce916cd) (w 0x210c22c874b0e52 0xbf44b782c089c3 0xa430686cb0426 0x17ac2f88677045e)) (q (w 0x3142b3855f085e 0x8c20385950812 0x128c26c84db07a6 0x272c4d08a190942) (w 0x138421885270e52 0x200441f884308b2 0x21044ab80c59096 0x84a270c84f0a7e)))))) (q (q (q (q (q (w 0x8bc0148b271692 0x16562b3855f085a 0x1e9409680e701bd 0x20f43f18b050312) (w 0xe8c37686a91242 0x11b418b8313072a 0x280c10987330e5a 0x1dc014852907a2)) (q (w 0x10b42ca822f0af6 0x2cf2073c5670abe 0x193c32985ab1702 0x2e2c31c87650eea) (w 0x214c58386090ad2 0x9640238a2e862f 0x5b41d882210572 0x20f41b28c05069e))) (q (q (w 0x61c0c48b790202 0x1bb4354869f0d02 0x1f8c0d085290e66 0x57c0ac87c31076) (w 0x2994273812d029e 0xf4405f846d062e 0x39c1f183d91406 0x211c270840f1422)) (q (w 0x21040628801107e 0x214a073c84f0a7e 0x18e43048b6914ca 0x194a15cc5690baa) (w 0x214c4ff83178c12 0x138a270ca650a26 0x114c41e84e10842 0xf4c5b784a116f2)))) (q (q (q (w 0x284421f82b90abe 0x1cb44e587751242 0x10c429387290e56 0x1a1442080c501ce) (w 0x14fc3088851108a 0x14a2062c84f0072 0x1abc37f40e78ece 0xe40628b9489c3)) (q (w 0xe1c1c18bb48073 0x18461e7851e818b 0x1a16144828d0cf5 0x172c2e7882b0c9d) (w 0x622345c609165e 0x62a34fc7e3025a 0xe2433146cb8206 0x1d2a3b3c7c30a2a))) (q (q (w 0xf4c37a477b88b2 0x31433146f58942 0x24262cb85f09057 0x3cc60a494f88a6) (w 0x25be16e896a92af 0x114c1ac857f18e1 0x101c206884309b2 0x268401c891117ae)) (q (w 0x200c6304b2f8e52 0x2d26203842a9007 0x2dbe1ac846f07a1 0x2e061f183d91406) (w 0x10b42bf8b6f0d89 0x14e45d48b81125a 0xe8c5a7883c96df 0x2dbc4884b4f872a))))) (q (q (q (q (w 0x10c4426843b0f0e 0xe44228b2f0a4e 0xf42597c8511422 0x14e41ee8b6f9872) (w 0x208c5678b6287bb 0x24b42bf8cc301e6 0xf7442084a107a6 0x187429c8af108a6)) (q (w 0x321c39489cb1222 0x12c40ca8948959f 0xe9a5d6c3df1626 0x1d9e0c281a10ece) (w 0x21445978acf1421 0x2b92567c039108a 0x1e9420787e316ee 0x3bc0878119022e))) (q (q (w 0x193c3038822821f 0x2b962068bd68233 0x148a597c8431422 0x13ac1e78c4b188a) (w 0x10341ac8945168e 0x100c4a3452388e2 0xf7c29c892d17cb 0x2b3c31b8a111893)) (q (w 0xf3c4ac4c4b8072 0x208e2fd882308a6 0x15a449683d912ad 0x248441186070c72) (w 0x1ca439689cb1342 0x14e426a86371082 0x2ea45c085949047 0x208c29485270862)))) (q (q (q (w 0x10a2411ca110a72 0x310c1ec892d0802 0x2eec31f4957881a 0x20e4523896d12b3) (w 0x2eee41e82b5059a 0x6843e185151941 0x1b1404484770fc6 0x31ee06c84e698c3)) (q (w 0x2842658c46b0bfe 0x208c421895792ae 0xe456788451896 0xc6c18348239222) (w 0x280c208842a959f 0x187c2fd4c4b8d8a 0x10b41ed8c4a9987 0x310e62186c50882))) (q (q (w 0xf4c18d8a8d0ac9 0x3e430f84a50c8e 0x2a3642087a5099e 0x6ec3c38447160d) (w 0xd62668c8450f4a 0xf643a44cd5891a 0xc3c2ff4cd7925a 0x187c24688390c8e)) (q (w 0x1ccc36b84cf151a 0x14a463f87291396 0xe42bc88451932 0x31fc668430f9046) (w 0xe466b8cc9061e 0x1e92187c8230af2 0x16ac08c4a8d820e 0x2f0c2ee840d0b36))))))) (q (q (q (q (q (q (w 0x1d241e7843f0b06 0x1ddc643872b0eea 0x211418788491932 0x46642988230072) (w 0xf4421f8583160d 0x1d2621f8aa8861f 0x305a08cc11910a1 0x1cca554c5b118b6)) (q (w 0x306441e891d923a 0x1e9418d83bb16ee 0x28342658647050a 0x8c42f143bb8b06) (w 0x2ed42bc8647182f 0x17ec2db82eb0a76 0x123456386630bfe 0x187455483d10926))) (q (q (w 0xc6c1db8c0a9833 0x17541af86ed0c8e 0x2d8c331873316ca 0x111c55285270f0e) (w 0x18741dd8c190862 0x297c2478358876f 0x21441db81188777 0x4664118039108a)) (q (w 0xede50180290acd 0x30ac6128c151085 0x32445894c0b8a46 0x18c60585c508e2) (w 0xf7c4d9842d00ee 0x18c2038ce49817 0xfe44a4842900ee 0x148c4218c31079e)))) (q (q (q (w 0x211449787a516ee 0x268460588490eee 0x14a439987290d52 0x211449787a516ee) (w 0xc2a291c8230072 0x45c41c832912b2 0x2c4c077891b0fc6 0x43c631411787be)) (q (w 0x319441d81171086 0x14ec15a8b1301de 0x24845bb85fb0bfe 0x119c24a86a90dae) (w 0x30c4399872d0f4a 0x10fc293892f07a2 0xe442285230862 0x1ae2291c1191046))) (q (q (w 0x25b41da866f0436 0x20e45238045020a 0x200441f839b12ce 0x2ec2022c83d056a) (w 0x334c5f546b989aa 0x27cc273812d01b2 0x17fc62a86b91086 0x1254249848d0bf6)) (q (w 0x2cfc26646b98c6e 0x210441180390d72 0x1aa408c86370a46 0x14a439489cb0e66) (w 0x166c2ee46b9908a 0xd641e7840316e2 0x1034421874b08a6 0x1ae44248bc30eee))))) (q (q (q (q (w 0xe442285290e52 0x18dc29188411046 0x100c26646b98232 0x256662a8cd7091a) (w 0x10b45d78c7b0d89 0x12342ff85fb0aae 0x13324b3c4950926 0x2d943c389671992)) (q (w 0x25664228959160e 0x2d9a4b3ccd50999 0x10b4593883d185a 0x1d8259fc3f90806) (w 0x13344b38495091a 0x211435c8959167e 0x46431b88230072 0xe4c5dd46b98a46))) (q (q (w 0x262c5bc891a8ec3 0xe8c39787e292b3 0x20f4523836712cf 0x2d4c41c4bb192b2) (w 0x31b40968b3b167a 0x2ec464f4b3b89ce 0xad459d884312b2 0x2b643f149598bfe)) (q (w 0xe4c1cf8839148e 0xad44ac883b059a 0x164c1a642cd8bfe 0xb321cfc3670caa) (w 0x1aa436b868116ca 0x1ccc24a848d0dda 0x2a942938787099a 0x1ae42188447087e)))) (q (q (q (w 0xe442285231082 0x214c08c86371046 0x148e1eb8bae859b 0x2e0423783b70859) (w 0xd6429c8ba907a2 0xbac16943b7955a 0x1d3e3a78aac8d73 0x1f0c229851309cd)) (q (w 0x2c34251812d1086 0x2de45a9883b12a2 0xe5441c83931316 0x291c54285fe92b3) (w 0x62a3b0c39b0ec2 0x1a9e4c58b790d4e 0x62c421814117bd 0x10a403b840d0312))) (q (q (w 0x30bc2564b3b885a 0x14a439986a9032a 0x14ec5b74b3d885a 0xf7c55680f316df) (w 0x1e9259ec637167a 0x24bc077831518c6 0x17fc29d82b51626 0x188c2338c390dae)) (q (w 0x14ac1e88c310e66 0xeda18acb3d0862 0x36466943b78b62 0x299427385ff025a) (w 0x188c2168baf08d6 0x146c3314b3d87a2 0x30141af87c31753 0x114142883b0766)))))) (q (q (q (q (q (w 0x155c2a483e30bc6 0x3242fd85ff0a76 0xf4c25084a508a6 0xedc1e88623167a) (w 0x1bb442086a7107a 0x272c39986d70d52 0x18dc18a85290e52 0x210c1af8966967b)) (q (w 0x188c35a8661170e 0x25b441c4967907a 0x17542b282010626 0x1d8415a883b12ce) (w 0x188c22387870bfe 0x2d345234313907a 0x198c421835f0762 0xc4c229848f08d6))) (q (q (w 0x1bb44208959107a 0x272c39986d70d52 0x14a439689210e52 0xf443118431062a) (w 0x1cbc4194313967a 0x138c1af88430762 0x14a439986ed0cc6 0x4dc56e4761907a)) (q (w 0x299428d88430f86 0xad4022883b0ec2 0x129422980c90bfe 0xf4c21083e30942) (w 0x15244ac8313107a 0xf4431183bb172a 0x1b5c34089cb167a 0x1ccc39486ed0d52)))) (q (q (q (w 0x11618a88410a52 0x1b1423a81090959 0xf7c5b74313885a 0xc4e22383b70626) (w 0x111c2168c61175d 0x1f0c1758ba8862b 0x16dc1568c41176a 0x17ec2ab85dd0bc6)) (q (w 0x304a1ddc6230bfe 0x210c388842b13c2 0x11bc23584a10d8a 0xeec29d476188a6) (w 0xf4431187610bf6 0xc4c420831507a6 0x1e943c38447076e 0x18dc0228b7716ca))) (q (q (w 0x2aa42388bae808b 0x1ccc354819515aa 0x10fc1eb842d0a52 0x2cec4194195808a) (w 0x17fa189c83d18fa 0x2ed450186250596 0x15942db8a050052 0x2e4c18ac57b0bba)) (q (w 0x10fc216842900c6 0x170c5f843b79096 0xe6c41d813d0772 0x8c3f181031072) (w 0x1284251809119a6 0x2ebc1db845308ee 0x10b403b83131096 0x1a9c1f48801107e))))) (q (q (q (q (w 0x1ccc35487291396 0x2104022843f0a52 0x26043bb4195832a 0x6541ec83fb1092) (w 0x30a20cac045087e 0x2cfc0ca43138b62 0x4641668045087e 0xe601c88451046)) (q (w 0x1161af83790d9d 0x1ca44e589a10d41 0x304448841198a52 0x15e466c41959342) (w 0x18e42188934859b 0xede66f8b0086f3 0x89a1dcc3d3144d 0xf84399842f0d52))) (q (q (w 0x10342188c470a5a 0x14143e184ed08d2 0x211401c84f31086 0x10ba1ddc8531422) (w 0x280c36286cf87c6 0x14f406d8153142a 0x10345ec84e918ce 0xeec5088469128a)) (q (w 0x1f0c279884309da 0x214c42280390a0a 0x1aa44e5849e8777 0x211429687330e52) (w 0xe427684690862 0x10fc29783d0893f 0x210c27684690ec3 0x208e422803909e6)))) (q (q (q (w 0x2144380860906f1 0x336416685670ad2 0x13cc4218b9307be 0x212c42988450072) (w 0x3dc64242cd9082 0x15e42af83d3076e 0xfbc39f43798a7e 0x1d8c29683b78c72)) (q (w 0x3114273473f8e52 0x1bd41f1845313e6 0x1bd631c85690abe 0x280c096846d09cd) (w 0x1dc01483d10312 0x157c21685670af6 0x280c2298ca09067 0x20cc1e983e30942))) (q (q (w 0x14b42188bab081e 0x13b437a876b132a 0x13cc42185050f86 0x1cfc50c89cb1226) (w 0x14042e385490c12 0x20fc422803909fa 0x21141bc8851108e 0x214c411853f059a)) (q (w 0x212c5c9884f0776 0xb361dd88531046 0x1cfc50c85770bdd 0x152464588510c12) (w 0x171c29f883f108e 0x103427384531422 0x210c276814b09d2 0x1f0c42782cd0fc6)))))))) (q (q (q (q (q (q (q (w 0x13cc27e85010a0a 0xde642288530072 0x52c274840d0eed 0x210c27685050f86) (w 0xeee422803909e6 0x1f8c1dd83791091 0x2caa166c853059a 0x9c0778379944e)) (q (w 0x1f8c50183e1156a 0x139c096814b029e 0x1f0c276847113e6 0x13cc42182cd0a0a) (w 0xeee422803910a6 0x15922bbc4771941 0x2d742b246f587c6 0xf441f1843f0af6))) (q (q (w 0x139c207846b1406 0x1934636482389d2 0x15e4428873f0c0e 0x1a8c48985650db6) (w 0x10b42198cd30052 0x171c2a4883f108e 0xf8c0aa883b025a 0x284441181531406)) (q (w 0x14041dd8841093e 0x1f0c166857709fa 0x214c27988430a0a 0x259e01c84ed108a) (w 0x1b241a782dd0585 0x20f4001836715f2 0x272c0c4895900f2 0x3f437686a90d02)))) (q (q (q (w 0x1e1c39987290206 0x111c21f852d1656 0x1f8c00989670862 0x54c0a5883b1406) (w 0x2844411812d02aa 0x179c400883f093e 0xb342bb83bb1082 0x13cc42185050f86)) (q (w 0xe4276884510a6 0x55624f87768027 0xeec42080131092 0x211442984f31086) (w 0x123423e40138072 0x18c50180271626 0xb361ef89b3085a 0xeee5d684b108f9))) (q (q (w 0x6040bf812509a5 0x15c1ff8b33142a 0x10442178cd30d8a 0x15e16683df1086) (w 0x45c3338b351075 0x251c24684950b36 0x1aa427683ff1292 0x1cb449087330dae)) (q (w 0x1e941ef842f10a2 0xeec1668125925e 0x210c01c87330d52 0x2d1a258c013108a) (w 0x1b142118a1508fa 0xb3402b8a030962 0x1f0c39986a90776 0x210c01c84ed09ea))))) (q (q (q (q (w 0x24aa02bc013108a 0x4544978b13091a 0x24421784111406 0xb341dd80570fc6) (w 0x15e39986a907be 0xeee4af897516f5 0x100c66c859b1801 0x444589848d07a2)) (q (w 0x32643d283bb0fc6 0x26cc216892f00ee 0x4c01c84ed108a 0x28541e8447d87be) (w 0x32641ff812500a6 0x1ccc354805708fa 0x4c42188410072 0x31d431f4053908a))) (q (q (w 0xeec35289210b9e 0x326449788510f4a 0x10b404480770fc6 0x14b456584310f0e) (w 0x21041ef884d00a6 0x14e50888451086 0x15f42ef822b0ac9 0x15e2d88665196a)) (q (w 0x17541e884950cd1 0x307c1178cb50b8a 0x15c29f85670abe 0x1f0c00984ed00a6) (w 0x211401c884309ea 0x2c4a029c84107be 0x49223ec0db01a6 0x19c20a8c9900ae)))) (q (q (q (w 0x1ccc3548cd3085e 0x11f416684310a5a 0x13b41ef8053025a 0x210c27a87c30026) (w 0x14e42088450072 0x2ccc07281c702f9 0x1f8c1dd81890f4a 0x92a02bc0770112)) (q (w 0x301c2d185a50822 0x1ddc092c5b11976 0x212429e8911059b 0x4c422884300a6) (w 0x190465c40538072 0x2f1c3ac43bb8b02 0x82c41e85eb1592 0xd7c65a83890c0e))) (q (q (w 0x14d42cd866516ea 0x320c1dd855f0aca 0xeee27a87c309da 0x18e2258cbe50abd) (w 0x32e44e586070ec6 0x1bcc2b4822f19d6 0x166c40b85670abe 0x211c1e88c0107d2)) (q (w 0x13bc27884ed107e 0x21442a4884f08b2 0xecc2e886388ccf 0x1d643a986ed0eca) (w 0xd7c1c485eb107a 0x14d42cd866516d2 0x13b433383cf128e 0x211401c84f50f86)))))) (q (q (q (q (q (w 0x210c427805308b2 0x199e428884d0026 0x14c22c84290776 0xe4009884f1086) (w 0x2dcc296492b908a 0x5ea4b3c4370ae2 0x29c04484970d3e 0x1dc22883d10156)) (q (w 0x13d43e184ed085e 0x1d6c1f483bb108a 0x192441f88470c6e 0xe427784f10026) (w 0x29e2a4858d108a 0x1b14044869f00ad 0x1bcc675405780ee 0x199c21740ab902e))) (q (q (w 0x13b41e88a1500ae 0xfa400984f50f86 0x13bc2a489cb0156 0x211c41f803909e2) (w 0x1aa43948a19014e 0x210c02984590e66 0x24ac218852d109e 0xe245be4057908a)) (q (w 0x181c33180a786be 0x173c2e9875b0c72 0x1cb43b1852d086e 0x27144e586ed0ea6) (w 0xf4c25087170e22 0x13b441f884700ae 0x1f0c27784f10c92 0x1164422803909ea)))) (q (q (q (w 0x1634421884f00a6 0x15e42685490026 0x29a1ddc7150ead 0x1d642ef86ed050a) (w 0x181c65a85eb0afa 0x16c452f85350cca 0x1f0c2768057024a 0x1164422803909ea)) (q (w 0x4c421884f00a6 0x14f4092891080af 0x211401c801300ae 0x329410940579086) (w 0x17741158267176a 0x1cb429684310bc6 0xf4c1f184a1138a 0x10de2bc855f0ac2))) (q (q (w 0x32e4053857d1501 0x1bb439f86070cc6 0xf4c25087171396 0x13b441f8847175e) (w 0x21442e384f50f86 0x13bc2a48a11086e 0x15c29f803909e2 0x14c427884308b2)) (q (w 0x32fa333c8450026 0x159c2af820b0baa 0x18e43038b79148e 0x2ac1e983ed0c7e) (w 0x272c49084a30942 0x10c429687290e5a 0x21442a4883f108e 0x16dc5da420b886e))))) (q (q (q (q (w 0x32e41e886650c5a 0x13b42be857b196a 0x199a34fc4f50f86 0x4c2768a110416) (w 0x13d43e184ef09e2 0x14c22c88450072 0x15c29f8843109e 0x14e02b884b1726)) (q (w 0x10c42178b09044d 0x13b44228469081a 0x84a02bc3df0072 0x2c4c016812d17a6) (w 0x10045848a2109ce 0x159c380822f0862 0xf7c02b853f19b2 0x14c01c84ed108a))) (q (q (w 0x210424f8052805b 0xf6464e4057805a 0x108450283108417 0x157c2b0864707c6) (w 0x2fcc1e885790c52 0x15c50842278416 0x1cfc2f4834e8623 0x244c1b285030db6)) (q (w 0x20f441d87c30d46 0xe541cd814f0312 0x64c1098a030fc6 0x20fc42380770052) (w 0x210422a8549108a 0x4b44f9884f005a 0x138c113885109ce 0x171c01c84ed08a6)))) (q (q (q (w 0x8bc02980130622 0x15c29f855f0ace 0x10c449a82b88327 0x157c2bd8193085a) (w 0x89c428884f108a 0x15c29f845309c6 0x4c188803909da 0x8fc517419380a6)) (q (w 0xd4411082dd049e 0xd941d983b1069e 0x1a9c0c3883d0202 0x1bb435486811396) (w 0x20fc42387330e52 0x17a457d449f9002 0xd9418c834f0636 0x272c353883d074e))) (q (q (w 0x199e41d89130db2 0x198c18c80c5074d 0x1cfc31f86070636 0x15a429b86670ec6) (w 0x11542a4883f108e 0x4b4427802d1082 0x15c29f822710a2 0x138c21083110b8e)) (q (w 0x364069815f02ba 0x280c0a787c30a06 0x139c4f9819307c6 0x14c00984ed08a6) (w 0xeda062c039108a 0x1b64490834f0bd2 0xd9463486e50dd2 0x323c1428395107a))))))) (q (q (q (q (w 0x20fc42380c50bc6 0x89c42884550a92 0x140c18885c70a7e 0x57c41d849f0a5a) (w 0x27cc501814f0f86 0x10841f1815d0fc6 0x139c09684e30326 0x4c01c84ed08a6)) (q (w 0x213c02b884b08b6 0x2114029802d1082 0x15f45028560818b 0xc440c98421018a) (w 0x114c27180570a7e 0x31601c84ed00a6 0x14b41f5841d0155 0x2714394847f0942))) (q (q (w 0x15ec352891307a2 0xe8c3f18a111066 0x157c11780290426 0x211441f88470ace) (w 0x21042a4803909da 0x31402b853f005a 0x14c214840f085a 0x64e115821282bb)) (q (w 0x20ec15e89090699 0x11641c835f008a 0xbac58680ef0631 0x15f465a8bb50f86) (w 0xa1418d85e30a6e 0x20ec41e83b30762 0xe8c1cd83950fc6 0x198c2db835f008a)))) (q (q (q (w 0x11fc39f860716d2 0x107421b885107a2 0x1cb42968a110b7e 0x1bb435486810ea6) (w 0x1c5c38889c51396 0x5741e983d90942 0x13b4422883f108e 0x21042a480130072)) (q (w 0x15c425853f005a 0x157a022c0c5109e 0x10dc21f88510572 0x24842508a1107a6) (w 0x14b4394872d1396 0x14c42280450862 0x14fc01688410026 0xb6062884f00ae))) (w 0x13b43bb840d04bd 0x14f402980130072 0x16c02d1092 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(9,138553498910752),(22,133055940771872),(23,114359343890567),(28,15033811036),(48,114362766680203),(65,8080457604843490779166),(70,15101132974),(72,10671505551),(75,7674737343058112921744),(81,113650833504979998216749088),(83,96723400472947628630736928),(85,6936836654443241104748047967518786),(115,207264452149280),(121,1094505017351143598),(133,127008761258150),(135,73450324183867544023785569),(139,4192962094983325732610287530205351051645943833),(140,19109802627395240610011180698907721760),(146,626470506330021824330029834331),(170,8265127729004697804832),(183,133605763907758),(199,1139544862251368668),(201,819752450638798982),(202,8377259163050306731468710476480603),(235,13959225359),(244,91819019944070),(245,94018043199622),(246,98416089710726),(247,124804368777350),(249,14905419600110310195234),(250,95117554827398),(251,99515601338502),(255,194620672491619),(259,1324114368224616454),(261,136904701657289),(265,819750800968704134),(266,1035923583082487942),(267,1035927981128999046),(276,127243279689435022388150280),(284,7416487435123968778406),(288,1342130966025822218),(291,1058439931279917086),(293,837765199746654346),(294,1053944578930204810),(302,940944446718682437742161002572),(328,277328793864097631546246447120),(352,11289668611578937106450),(353,11289920813158069854226),(354,11289920815357093109778),(358,626470505997746204789971853403),(361,837769598330101906),(362,1089973376620331187),(363,1089973376486105234),(364,1089973376620322962),(391,1135044011470176468),(393,1139543212648112304),(394,344406135512994398099057254353779677061258),(395,14020088512500852293692),(417,1116998273120780440),(418,3449203),(428,1094503916161794222),(429,76473561182725834092019925),(430,11806479192865622130720),(444,59847067383107835782184982),(445,1139547609687875765),(463,940929335145896711482962829362),(476,9530122311),(477,3039575),(484,134705946779861),(486,14794739153262386675778),(490,1468229558448218118),(494,9335174031210683621591),(506,15532626928410053623816),(510,105562713358366),(517,1486246156249423882),(537,986404330830938267),(559,12470404365078758055954),(560,2892087),(561,12470512453668838203410),(564,1058466873409667246),(574,127008022683795),(584,599229478014840646623592562833),(600,1117024664487215302),(624,12064621030353373036610),(643,2515266406971510306941989988876316),(645,123709890977992),(649,121510733349021),(657,1053962174002233545),(663,15772377301),(669,15705358563),(670,16242229475),(671,16242262243),(694,20106703344301110340738612848971055138),(695,1950094376806252576),(698,13282196226605860044872),(699,1094495670428213395),(714,69823804947923737378562081),(727,13429734148749316948012),(738,1053969321029198032),(740,114861825377949682773139548),(776,1008927827197239452),(779,13724918087124272185396),(780,13724936101522781667380),(781,13724936103172250435636),(813,136355885326525),(821,14351864145614343323654),(822,1035945575596540038),(823,14499438098204019736582),(824,14647012050793696149510),(825,14315123789751604543522),(826,2312442300355490579888528234397714),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,3449143),(831,3514655),(832,3547451),(833,37782916774058281973399612),(834,123616834470152191827386402),(837,4612231017211802427484),(841,3449113),(842,3514649),(843,3547417),(845,3416349),(846,3514653),(847,626470506256257366033328480347),(848,57496047686540309707782068453077696546),(852,3547423),(853,14499591230488700059682),(854,14647165183078376472610),(855,14499591248083033849922),(856,963869287847886934),(857,217710819360870),(858,1139544861982810325),(859,3186983),(860,851282596369686674),(862,215511796105318),(863,262473513392650549699564290058),(865,3350827),(866,95667310698639),(867,3186995),(869,10551929453568162258958),(870,3350835),(871,127007150162055),(873,1292586425543950368),(875,3547447),(876,3383611),(877,3416379),(880,1693419988129865753),(881,80273610948675),(886,3547457),(887,3187043),(888,2028448957264014187361744988487686),(889,3187015),(890,127558852329607),(891,3219811),(892,14942313105852063088706),(893,15052993570294320398402),(894,3285323),(897,3318099),(898,711649014735487006),(900,3187027),(901,1035908187906162790),(903,990912324880752787),(905,188572754477088),(906,3514711),(908,240188176272792579633177690143),(909,2842911),(911,3514715),(913,118209177722913),(915,1089951383434608754),(919,240188176272815098181674483743),(920,1080944184179867760),(922,1116972981198831736),(923,3579060201952221806617),(929,14610325769466728251436),(930,517249969260297448407461202620828462153794),(932,132505581207753),(933,15237947404190225195090),(934,1292566082363998234),(935,76171477306278366437572808),(936,127007553306825),(937,3416435),(938,3039547),(944,132506923524305),(947,5132053810658595515279968819224607),(948,810746350761476242),(951,1012672734756945604285477224482),(952,11806208973589243494429),(954,3416445),(955,15704899687),(957,15237947416834676056151),(959,37782510945674364966928413),(1008,1040440927007686794),(1025,102816014934049),(1027,819735405792378934),(1029,837749804301860922),(1031,864771402066083904),(1033,26297161982271606736691214),(1035,14315123807345938333762),(1037,981864992377716826),(1039,1008886590141939808),(1041,601711705396713269388786221202),(1043,231455318769768),(1045,9335151500565344010408),(1047,11806461178466374254617),(1051,1134987379708313724),(1157,96722367387718359660306545),(1158,1736913),(1159,13557637262),(1160,16108011694),(1161,3383583),(1162,2629919),(1163,1445673074652561430),(1164,9150593972441799458873),(1165,10551947470165694996502),(1166,1589806406348177440),(1167,1292568830941724704),(1168,3449209),(1169,3088705),(1170,36574286156377732552261664),(1171,36574286156377732283760672),(1172,8264979067335235330075),(1174,1094503917638443206),(1175,1761433),(1176,3088671),(1177,9002853376764601409627),(1179,4464634536726169583648),(1180,1585320400517603359),(1181,8486484160886587252763),(1182,2892063),(1183,3088695),(1184,1693419987324559385),(1185,4464580475937112916000),(1186,129207382008018),(1187,9150666051479267770566),(1188,14228701326),(1189,14228791441),(1190,8855419025868775497821),(1191,13651540937295543025707),(1192,86441553801713007995387935),(1193,708131022280062442320593084447),(1194,8855139778499468304443),(1195,1094506666350305454),(1196,103373710015486996324737056),(1197,1585329197751148561),(1198,16108011627),(1199,10551947470165694996494),(1200,86441775180659589822799886),(1201,1008885485730537503),(1202,896295497529737232),(1203,4464634545523403595808),(1204,123708346867854),(1205,282280554095039643588122443794),(1206,11437526296992653131814),(1207,282280554205729115229634494482),(1208,11806479192865622130736),(1209,96718677800160054363815961),(1210,10551974489564368805902),(1211,837771247731761298),(1212,2629947),(1213,1445688469694595114),(1214,309514328670813196232205615135),(1215,8154325639884241059904),(1216,1139543212648366288),(1217,1139547611231568050),(1218,1139543212648317130),(1219,19647258394216945615552526),(1220,1589839395187032124),(1221,1581086),(1222,5940563246797531381790),(1223,963850593868234838),(1224,100066229608502),(1225,3121523),(1226,3514721),(1227,2892097),(1228,1445708812874547232),(1229,3121473),(1230,1540278906819895321),(1231,132506252296327),(1232,3383643),(1233,2892123),(1234,2842939),(1235,2580767),(1236,707150362641645626),(1237,3121499),(1238,8265136760946588352608),(1239,783674165931745303),(1240,15101231313),(1241,127008023118026),(1242,1843353),(1243,139103322218696),(1244,3383607),(1245,176479737380920),(1246,2629943),(1247,1414228693312036890),(1248,2810167),(1249,1292563883072208918),(1250,3449175),(1251,2810143),(1252,3210048738393644548118),(1253,3383639),(1254,3088727),(1255,2547999),(1256,7896026205551691227270),(1257,9150548936445525671993),(1258,2892119),(1259,3579082717203525926944),(1260,18136064257745605194104854),(1261,1139547611231699122),(1262,1094504467595583658),(1263,1139543211977187537),(1264,3416411),(1265,2842967),(1266,1544785255830536218),(1267,118211460276366),(1268,1135030815182258288),(1269,9187528005075795230806),(1270,1085494517078237350),(1271,1085494517078286505),(1272,64683951527927537949917198),(1273,120960977617035),(1274,131957100101662),(1275,8486484121853924925523),(1276,1134992872366907451),(1277,8486340029205837258813),(1278,8929061886975671803965),(1279,1135002774078496829),(1280,19647110820264355939139598),(1281,95667310641286),(1282,132505111175335),(1283,9150670557827942449320),(1284,16108044391),(1285,8486340030308973068315),(1286,16174882992),(1287,1080987069159964814),(1288,16108044462),(1289,9298167939323382202461),(1291,127007552815239),(1292,3383667),(1293,3039553),(1294,5050916748228279694518374927663136),(1295,37783211921949166198521888),(1297,118211057139847),(1298,1855549574514270264),(1299,13288718417),(1300,3121529),(1301,1445688469694595098),(1302,16616688732438838669006218255830958086),(1303,2028404384168011861222355525255174),(1304,1693481561117065272),(1305,1693419988063002680),(1306,9298275992726473170974),(1307,226507516444728),(1308,132506990542897),(1309,1860050425496748082),(1310,92368641532038),(1311,13651153631026661179442),(1312,4464580470988974899222),(1313,1116976274834137143),(1314,1445688469694529562),(1315,864791195691196473),(1316,6863008486290155315225),(1317,16174973137),(1318,3121467),(1319,129207784136843),(1320,129207314727054),(1321,129207784038539),(1322,11806461178466844147744),(1323,1139543212648317098),(1324,1666466560019808306),(1325,139104060407925),(1326,139102985822269),(1327,1139544862318485724),(1328,7084261359569871495198),(1329,13651108582383788974135),(1330,139103053766856),(1331,1139531116342493384),(1332,136355885498548),(1333,1445686270402904086),(1334,139100838338653),(1335,990912328639144083),(1336,139104060407989),(1337,11585073225236054728730),(1338,1094495670428672202),(1339,1103514963975757970),(1340,1067481768574460076),(1341,1085497268072218825),(1342,1044962122311188519),(1343,124528251313966814658830427),(1344,132506722107441),(1345,1139545411738575036),(1346,206724628684856),(1347,123709890978001),(1348,129207314825370),(1349,1139547609688088764),(1350,783713756471517208),(1351,9150449786876590481433),(1352,12886204480),(1353,127007553298574),(1354,1445724207111176252),(1355,1728712),(1356,1094495120404332698),(1357,127008023068814),(1358,13959913611),(1359,14430142663),(1360,7084252354570109820987),(1361,1810632),(1362,1810641),(1363,114362766712991),(1364,16980517099),(1365,12885426206),(1366,9150670557827942711496),(1367,2007240),(1368,2007177),(1369,1843415),(1370,118211594076295),(1371,1013430876397363357),(1372,120410617741466),(1373,2040033),(1374,1736903),(1375,14832787656),(1376,132506252296390),(1377,132506252378321),(1378,123709823721632),(1379,16980476117),(1381,1585329197751205905),(1382,891800697821118603),(1383,1396217593001820198),(1384,129207314809030),(1385,1139544861244612796),(1386,118211594494102),(1387,614076294640288615206802948118),(1388,11437373169657520209951),(1389,157785757728790),(1391,157786428899360),(1392,3579082699059637731350),(1393,8154158991850325925910),(1394,9298253519816232853723),(1395,10551929440923711389721),(1396,27808651491856696322809878),(1397,1418651476888338446),(1398,309504657042854804172140847118),(1399,127007620407462),(1400,1099011915513651410),(1401,1292566082363932698),(1402,1139544860908822701),(1403,16926990841650492131688462),(1405,4464634519132641361952),(1406,7896026181907895705654),(1407,1121528813870252208),(1408,3579060207452397240342),(1409,132505110650929),(1410,931027632500442595833430671385),(1411,1135039612953886928),(1413,3579028655864109285390),(1414,10551803340134145040406),(1415,3210102781039014453262),(1416,5756068777307792465944),(1417,127008023134358),(1418,12765709902292852490266),(1419,190771777732640),(1420,3579082731498653351962),(1421,1562812850090295378),(1422,32039338462675541940060166),(1423,134156727762995),(1424,12654984380961251581974),(1425,1292563883072307222),(1426,16926990841650492131721238),(1427,783704956753944609),(1428,3210102781589172961294),(1429,3579028655864109285398),(1430,3210048751038095417370),(1431,9298253519815963951194),(1432,1035945575999684808),(1435,11677466654),(1436,931024605758256125913531342870),(1440,13557612625),(1441,13556654151),(1442,13960298631),(1444,13959807051),(1445,1562802403186180128),(1447,100616991678497),(1448,783713206245531681),(1449,10551929453568162258970),(1450,2515308503280075497729613917339700),(1451,3579082729299630096406),(1452,133605361344712),(1453,127008760971399),(1455,32947139632030936394186758),(1456,1139544312227045589),(1457,1139547611231781084),(1458,95664021446673),(1459,95667176087585),(1461,103371459517203152187834399),(1462,12765561280205473407007),(1464,9298276039463033012434),(1467,95664021446681),(1468,106114549735447),(1471,986403780672577675),(1472,8966176092742223249546),(1473,123709354016928),(1474,132506990280809),(1476,4464580475936844415008),(1477,106696595848452002762621020),(1478,1418702609883824188),(1479,1121528814205984976),(1480,10551929440373821358105),(1481,15436464235),(1482,15705358510),(1483,11326598117525976858630),(1484,11585118263981107462170),(1485,4464634531228745654297),(1486,11584825526706189361181),(1487,11584848044704326213661),(1488,1950089428668399638),(1489,86441553801710807428620317),(1490,133605831123122),(1491,1544784705470677018),(1495,128657491886278),(1497,72846488431799445993488416),(1498,98967724851368),(1499,134156727500883),(1500,134156726722611),(1502,91819019985034),(1503,9298280541963685781712),(1504,188030649032726),(1505,126458200195274),(1506,1711498158918238300),(1508,1292583676697788442),(1509,4564020058271003421383545512935453),(1510,8486466158589485056139),(1511,626464158657577913406034534427),(1512,284744042757759830836367278102),(1514,1139544860908806301),(1515,9298253519816232853706),(1516,1135039063265132763),(1517,596724882332046286089305677911),(1518,132506252279968),(1520,103674724075314191601696800),(1521,2271889873848535090615370251567138),(1523,10551929440373620023313),(1524,86749319824808418597928985),(1526,76472675527300427052957844),(1527,963865985487167571),(1528,1837524727892598790),(1529,9335174029561348980936),(1530,120960977616923),(1531,120960977551387),(1532,16711950536),(1533,10552235715936553009183),(1534,12765709898993713274909),(1535,1139545411738632373),(1536,9335169527061367455956),(1537,3039579),(1538,3579082717203458818077),(1540,13872816334625274011752),(1542,139103053611165),(1543,76473265854643675704074271),(1547,1085495067505270953),(1549,1139547061408858332),(1550,11806353092076122865689),(1551,1085494518957662409),(1552,596749967690404270978947055648),(1553,1558361475721682970),(1555,132506990485703),(1556,132506990485680),(1558,1085495067505336465),(1561,76171477315286115515269330),(1562,1094504467595583690),(1563,113652751979878864227467348),(1564,1139544311555875029),(1565,1044962120432017577),(1566,1139544311555596466),(1567,103375628089504463476916294),(1568,95664021446685),(1569,8966176086143475531921),(1572,9150679567226556440791),(1573,8670906559033293021318),(1574,9335156015712461103312),(1575,4612208489316651335712),(1576,176478126571552),(1577,3579082717203525992480),(1579,1819510327235371014),(1580,29319845686869884500394006),(1581,139104396075209),(1582,1396214294534086678),(1583,1950157048700657686),(1587,8929215044004330766538),(1589,1085491220020101280),(1590,777500098112323837167787278395),(1591,1067455377946534026),(1592,1094503917638443209),(1593,1540278906014392345),(1595,9298244509318174605513),(1596,1666447868389384242),(1600,1932097572630560800),(1601,2039961),(1604,9298244509318241452204),(1606,37782916796576829731733536),(1607,8560329705972183711912),(1609,864786795564113953),(1610,16711868616),(1611,136905574121529),(1612,2040023),(1613,11584825526705652490269),(1616,990912328638898323),(1617,11806479192865622065184),(1619,1139540462862180509),(1620,1139539913106366621),(1621,1139543212648169577),(1622,9335174032306101125288),(1623,15101239470),(1624,9003105603640689860755),(1625,9335137998015416770772),(1626,1139514621251879069),(1627,37782510945674365168386080),(1628,76473560885451966210875483),(1629,76473228844061388218015835),(1630,960671696029296940649682370594),(1632,1094498968963268755),(1633,1121529913046376658),(1634,8892393620597372199057),(1635,5050916748228279694518374927654944),(1636,1135039612953878729),(1637,10551785325735635533849),(1638,120410079993883),(1639,1139544862318100653),(1644,127558852821207),(1645,986399382491603098),(1648,139104597410001),(1649,1135035764528775342),(1653,12619041175976788246600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ed2022c3dd1891 0x42c177855f045e 0xd6430285fb07b2 0x82c07940538a72) (w 0x14b202bc53916c6 0x1cb43b18c370b9e 0x1be44e289cb0eba 0x3cc52d40ab8156)) (q (w 0x214405583e912ce 0x2104029845300ae 0x14e4092884d008a 0x13b441f88470a92) (w 0x13bc27885e70c92 0x211442180391976 0x2602022c013005a 0x32d41ac8587087e))) (q (q (w 0x16c452f86650be6 0x13d43e184ed024a 0x15c022891080af 0xe4009802d1086) (w 0x45c41d4045908a 0x1aa436b89211266 0x1ccc396862308ce 0x14b41e887a510a2)) (q (w 0x10c421f892f1932 0xe40228a110b8a 0x21144218013005a 0x135c4df85fe8157) (w 0x1b644e584a108a6 0xd7c053883b0dca 0xf4431186631266 0x178c1e983d9050a)))) (q (q (q (w 0x13d43e184ed175e 0xb40228a110d3e 0x211401c80131086 0x19aa062c0ab1082) (w 0x257c08080fd00f2 0x19cc1d187e31236 0x191c428832d148e 0x20f41d882870636)) (q (w 0x200441f884712b2 0x29c10c883b0d52 0x198c65c893306be 0x1ca431186ed1396) (w 0x14b43c383d10e66 0x3142188447087e 0x284434f80ab1082 0x1f0c009802d09da))) (q (q (w 0x211401c884309ea 0x148c1e840a7808a 0x1052055c53b1872 0x2ae0558b31179a) (w 0x11442580a71725 0x9c1bc87e2808b 0x11f40778a03022a 0x29e09683df1626)) (q (w 0x20e40c389310dc1 0x454077810f0fc6 0x3641eb8a03095a 0x17ec30284d30c0e) (w 0x1e94053853b1872 0x2514428812d125e 0x11c464c89f309ce 0xb401c84ed108a))))) (q (q (q (q (w 0xb2053c0450026 0x27b2062c04512ae 0xb4c5da83e30422 0xd5c06c82eb1406) (w 0x43e4f984e70bfe 0xf44411843f0865 0x16dc087846b08ee 0xc52087c65f0cc6)) (q (w 0x10b42af840f0be6 0xf441ec857b0852 0x188c52581158c46 0xe427680c5021e) (w 0x4e01680450026 0x11405381551081 0x10b2009c0131092 0x11a4508402d87b6))) (q (q (w 0x210c053c4ed008b 0x316422803909e6 0x45e1e8846d1941 0x1e1c248840f1406) (w 0x1c8c2ca8b6507c6 0x31463b84690a7e 0x14143e184ed08d2 0x214c27988430026)) (q (w 0x2842062c8450072 0x49622083d10a5e 0x13b423480c51729 0xe442984f31086) (w 0x111c09240c5908a 0x4c5b28787018a 0xe442984f31086 0x103c3f040c5908a)))) (q (q (q (w 0x2cba092c42b085a 0x314422803909e6 0x2445a8415590a6 0x111c5b340918d8a) (w 0x15dc048812502aa 0x210c28287c3018a 0xe4276885309e6 0x1dda0aac8450026)) (q (w 0x4c5b287871886 0x13b428287c30aee 0x214c2798843018a 0x55442488450072) (w 0x55622c84a2818b 0x101c1ef8bef09bd 0x28420aec42b085a 0x24421683e31896))) (q (q (w 0x2a32108c8450026 0x2f3c3f1819716ee 0x1c444f0815d025a 0x21041e884590942) (w 0x10b41e983df07b2 0xcdc53442278332 0x294095825f9906 0x3940be818301a6)) (q (w 0xe240d386630f4a 0x2c9c044883d0fc6 0x6642768211044e 0x13d43e180c50026) (w 0x213c42280391086 0x296422801316ce 0x5f40c1807102c9 0x1e9441e80ed0712)))))) (q (q (q (q (q (w 0x6640c281a7035a 0x80436b8ace8423 0xec01987210256 0x101c0968a0309be) (w 0x3bc2178197159a 0x89e25084a307a6 0x1be442885711811 0x17c40ff87391906)) (q (w 0x1c444e587530ec6 0x24bc4208459044e 0x3b415e87e31316 0x20e43d2883b0422) (w 0x16fc5a78b771006 0x66441f88470122 0x213c42684ef09e2 0x11041e8854909da))) (q (q (w 0x210c27a87c3014a 0x211400980c50072 0xe9c0a481968123 0x16a20a4c0ef16f2) (w 0x80429a85670842 0x1b5c3a9830d0be2 0x84625187170e22 0x8445bc8c930291)) (q (w 0x11645088cbb0496 0x20ec25982bd1082 0x2ddc40188390f4a 0x664048800b169e) (w 0x29422083d1109e 0xe442184f50f86 0x2d9c4228013018a 0x32d2048c8450026)))) (q (q (q (w 0x5fc05c80b50466 0x1282052ca9d00e2 0x12cc1e8414988b2 0x2104113c3d70423) (w 0xae621683d30292 0x2842048c0911221 0x66421680a51702 0xe427680c50026)) (q (w 0x3cc1c685b88623 0xf44311865f0cc6 0x14c2dc40f38882 0x5f40c180db04da) (w 0x20f407283890cca 0x1e941888b270d8a 0x3cc009819916ee 0x31442284f50f86))) (q (q (w 0x2d9c488803909da 0x211442180130122 0x1f8c083819680a7 0x574501812d0282) (w 0xb32048c42d07c6 0x278404888490a7a 0x66415c80a50e22 0x111c4278b770f4a)) (q (w 0x1f0c02988031076 0x13b4062884309ea 0x24642280130072 0xabc331825f0779) (w 0x244593883d0712 0x13d43e1819909da 0x2ddc3d280391086 0x21140298013018a))))) (q (q (q (q (w 0x10ac05284148123 0xfec34f80aa814b 0x294593883d185a 0x111c0488057175e) (w 0x1f0c0298b650f0e 0x664276884309ea 0x31442280390026 0xf6408b812480a7)) (q (w 0x29c01c4057885a 0x9b42dc409180a6 0x303c3b381830792 0x2d3c0cc898b0712) (w 0x2ddc3d283d101da 0x41c2078a02814b 0x52c0cb808309d2 0x29441e83a7035a))) (q (q (w 0x2d3c0cc80910882 0x14c5bb87a51006 0x4c01c84ed018a 0x3945f64083908a) (w 0x2c9c362883d029e 0xe427680830123 0x2ddc3d280c50332 0x1f0c42280530026)) (q (w 0x20e42280131882 0x11a442580571725 0x1e940cc809080af 0x15c62087c316ee) (w 0x31043e18083088e 0x13b400980c500a6 0x21145b388450072 0x15344a040138026)))) (q (q (q (w 0x30cc1cd88491072 0x13642298459109e 0x1a8c35289e11242 0x2ba40c589f11076) (w 0x3dc4288013195e 0x172201cc8410fc6 0x26c43bd87630ee6 0x14e4268013195e)) (q (w 0x213c02bc92d1221 0x69441e8c2d00a6 0x22420387e30072 0x2ebc216842900ee) (w 0x21443d288411086 0x13b4287840307f2 0x23455d89b51566 0x214c65789b10a66))) (q (q (w 0x2bea029c013039e 0xfe404640838c12 0x4c65789b1085a 0x3dc22c8b288123) (w 0x2945598840814b 0x2fa448840a78026 0x2ebc07b892d0316 0x100c1fc88511082)) (q (w 0x213c0b784c5096a 0x210c0488077014e 0x1e940098caf1362 0xa14506808c8123) (w 0x1bb448583b5109a 0xcc4304863d0eda 0x20f40cc8abb10a2 0x14cc0e587a503a2))))))) (q (q (q (q (q (q (w 0x338a053ccaf1362 0x213c0b784690806 0x20f43f18091014e 0x6640e881c10396) (w 0x4c65789b10a66 0x11645cd409190a6 0x2892055c609014f 0x316428884d032a)) (q (w 0x1d2a079c1851315 0x18d4372860308a6 0x20f40fd82b5076a 0xa1407982b115ae) (w 0x17742f185b30b36 0x213c4968849018a 0x20e407c83290156 0x13b402980390746))) (q (q (w 0x214420188531086 0x2acc42089b50f4a 0x1dc2878baf1576 0xfe42148407085a) (w 0x32bc4d88091011a 0x68c59b40918026 0x26d43d280910372 0x14e00980530f0e)) (q (w 0x24626c89e3094d 0x32bc4d885210a65 0x4a055c0530026 0x2aec42840c59566) (w 0x1dcc4ff86530c12 0x11645e5874b107a 0x32bc4d880c51082 0x214c42184fb0026)))) (q (q (q (w 0x2ae05580530f86 0x2842062c9a506a1 0xfe4079c429081a 0x4c65789b1011a) (w 0x2b4458341078156 0x26c4046840307f2 0x4c0838117995e 0x64401c40ab8156)) (q (w 0x10b42148077080e 0xfe40cc87a5175e 0x14cc26284b5098e 0x26c4421852109f6) (w 0x14c3e18853195e 0x4c055884f02de 0xfe408b80f28073 0x213c0b78caf1362))) (q (q (w 0xe601c80130156 0x14e05281910fc5 0x14a055cabb0025 0x131c3d285330332) (w 0x10b403b84b51082 0x4c65789b107f2 0x128c5b589ae80a7 0x13b426c871d138a)) (q (w 0x10a422c840700a6 0x131c1fc88410f4a 0x32bc4d883d1096a 0x14e421884f0026) (w 0x3ce1fc8c5b175d 0x32bc4d88057175d 0x14c0b783f90806 0x14c0b780f30026))))) (q (q (q (q (w 0x4c01c8caf1362 0x14c286804480a7 0x4c65789b10072 0x15e2b18b92808b) (w 0x11a4425853f012e 0xfe421680a90806 0x14cc022808d141a 0x26c401c80530a1a)) (q (w 0x15a04bc013195e 0x25c0e282b10456 0xfe4506842d0152 0x300404685b70806) (w 0x14cc29f80450156 0x14c28684691096 0x4c65789b10072 0x212408a810e808b))) (q (q (w 0x11a44258a110b86 0xe4029850d008a 0x4e0098caf1362 0xe62c286411055) (w 0x124c022c40307a1 0x15e26289b680a7 0x3d457b408d8a66 0x2a63128662812f)) (q (w 0x18ca01cc0530071 0x4dc26d40ab892a 0x43e29c8946820f 0x1dfa08ac4f3196d) (w 0xcc443541178a0a 0x13cc4cc8ca2824b 0x57629c85a88297 0x19520b7c415085d)))) (q (q (q (w 0x12344a4419186de 0x65e55a83e1032b 0x328a0e2c5e912d5 0xcc4629425f952a) (w 0x4e409e86788573 0xcb41b883b0859b 0xec417286528623 0x13d460242e586e2)) (q (w 0xd8419583b0862b 0xd5e28d8a8a8657 0xd66007800d100d 0x13821bcc9910859) (w 0x1a8467584f909ee 0xede22c89a11396 0x64a1edc2811071 0x1592014c02904f2))) (q (q (w 0xffc216886307b6 0x178a0c9c3f90806 0x100c1e7894904f6 0x170443383ff07f2) (w 0x32c20c9c1931072 0xf6e5d78493092a 0x20e421682810acd 0x14fc43285c310c6)) (q (w 0x10ce13d85e087bb 0x201c1ee83db07a1 0x10a421680630126 0x30821edc8390326) (w 0xd621eec60909e6 0x2243c444378012 0x14a40d381bb0fca 0x13cc216877b0e52)))))) (q (q (q (q (q (w 0x326442f87a710b6 0x2aa44368abb1906 0xeda234c86907b6 0xede3048a7f17b6) (w 0x6f43c48c2d10ad 0x216c49787a70376 0x18e42b483ef076e 0x193c29387791242)) (q (w 0x216427983dd1716 0xede3048861100a 0x1246327877b0ee5 0x1f9405280770859) (w 0x124427d87c50382 0x14cc3d3885b0332 0xedc42f89b51566 0xf4443684930c12))) (q (q (w 0x16340c985ab0b62 0x1f92052c86907b6 0x4fc42f87c5156e 0x137c27684f309f6) (w 0x1ce4203867709b2 0x14d40ff80c70b46 0x128c2f585ef0046 0x201442c84590292)) (q (w 0x20bc42b40238b1a 0x12dc0e881990f4e 0x13ec42f87c50a66 0x215a063c4ed09e6) (w 0x10e41b38789055e 0x115c16f87450582 0x7fc2f585ed08ba 0x9743a086ef0d8e)))) (q (q (q (w 0x2acc42f8527083e 0x216c063864f0ca6 0x28643ba89950046 0x1dac37689cb1342) (w 0x18e43b687630eca 0x163443088590c12 0x15a443485c707b6 0x15242f082850bba)) (q (w 0x11a443580a5155a 0x2aa443640238326 0x8e1ed8023014b 0x1f9442a81a91945) (w 0x2172063c3a5073a 0x8e1ed802315a2 0x70624a848d0bf5 0x178212ec53907a2))) (q (q (w 0x12342fd827b0b36 0x10a421683d1092a 0x20e41ed80230326 0x1b94063886c8047) (w 0x257c2cd8913158e 0x21542b3828f0352 0xe5c1ce828110ae 0x14bc42e85c110c6)) (q (w 0x20e4045878900ee 0x10a421683790fca 0xf6c011886707a2 0x26d442f40238326) (w 0xe943f240c78f4e 0xcc41cb885686f3 0xe9441c43db8c7a 0x115e29c81c0883f))))) (q (q (q (q (w 0x20e2234c19307a1 0x17c06d88070126 0x10344a284e91292 0x12460118aa50a5e) (w 0x127e22c8adb1235 0x115c1ce886910aa 0x68c07b88631072 0x1e2442d87a70b82)) (q (w 0x111425784c110ce 0x2c4c57e44b58886 0x2cac4d080ef09be 0x24e420381410e52) (w 0x215c2178855035a 0xe5c045839d10d2 0x1704431883908ae 0x10c40c9886708a2))) (q (q (w 0x11a425a885f091a 0x107c3f2849110ba 0x3240e244c58046 0xa2c58c872f0ca6) (w 0x5041b3891b050e 0x215c42a8ca305ca 0x6ac4308397073a 0x1dd441c80c989e6)) (q (w 0x1ccc39586ed0d52 0x1e2443681ab0a5a 0x217c262844714be 0x21742348495096a) (w 0x10c420f87e50922 0x14fa0e2c023154a 0xd7c2af834f163e 0x50456386630baa)))) (q (q (q (w 0xe74064885510da 0x170c4318839154a 0x64c1e8848d092a 0x1ccc34086a90dda) (w 0x6ac296872b0eea 0x110c42f84470f12 0x71443285bf10ce 0x18e2234c0230862)) (q (w 0x15a42bc886b0c12 0x219c434853f0abe 0x21942e188630b7e 0x20e423483788923) (w 0x8ec1a9885486f3 0x15942ed8283073a 0x36415a8807041e 0x139c2ff8423025a))) (q (q (w 0x1754563446989c6 0x14fc248855f10da 0x1ccc340883908d2 0x6ac296872d1242) (w 0x111c3c4841f0fca 0x2174218844310be 0xf4424a848d06f2 0x219c2e188630326)) (q (w 0x2a940e288650b7e 0x23c21740238046 0x2174011840f038b 0x27ca011c83906f2) (w 0x2a940c983d1091a 0x24e21bcc08f0856 0x272c42f84698e52 0x5243f284b510ae)))))))) (q (q (q (q (q (q (q (w 0x14e443483a5072e 0xf7c42d843107a6 0x9241e885a90046 0x17042df886310ca) (w 0xde442e819310ce 0x12d635c86628923 0x324434886d0bfe 0x1bb435487750292)) (q (w 0x1ccc395872d138a 0xe743f288571272 0xf7c42d83a5072e 0x2174005802307a6) (w 0x110c42f8aa50862 0x123424a84470f12 0x21b2262c19307a2 0xe9452f87e50192))) (q (q (w 0x1cac37686a90eea 0x1e9c0dd852d0e66 0xf9c2e1892f10ca 0xf4424a84c510c6) (w 0x110c223885f0f12 0x10ac2188aa50922 0x23c00280230326 0x2c1a064c37910ba)) (q (w 0x14fc2ff839d096a 0x11645d341bb8aae 0x215443481410292 0xe941ce81c10fca) (w 0x6ec1bcc02307a6 0x124c203800b0046 0x64c1e8848d092a 0x170c43185bf10ce)))) (q (q (q (w 0x218c1ef885b10ca 0x104442e88650b86 0x8c0648421081e 0x46427980a48193) (w 0x2194402885910d2 0x3260648838814b 0x215a0ddc4f30a4d 0x66443587a712e6)) (q (w 0x14cc25f84c103a2 0x9fc21544918926 0x11644f244b58b4e 0x275449c44c58292) (w 0x136420384b489c3 0x12d60dd84f30862 0x21ac3d3860907b5 0x12d442f8abb136a))) (q (q (w 0x1ca438889e108b2 0x21740a489cb0ec6 0x21b401183d30a5e 0x20e40c983d1158e) (w 0x101c1bc43db90d2 0xf9c01588390856 0x14bc42e80230a7a 0xae42d819307a2)) (q (w 0x217c3d381a70149 0xb02052c4bf0986 0xb7439d84910d9a 0x17ac31e885f03fe) (w 0x21ac30483b70bde 0xf8c40380bf014a 0x1634064802b0a92 0x1d8c3a987170dda))))) (q (q (q (q (w 0x1f141ed85ab1396 0x1c444f0845917fa 0xf4c434885b0292 0xf44297885d0046) (w 0x6ec42f402b8326 0x1ca401584310886 0x217442d81491396 0x21a40c983d10a5e)) (q (w 0x2c72015c02307a6 0x2fc27c8101009e 0x131426f81870312 0xf8c0968199100e) (w 0x9ac43181810306 0x219c2de85c104da 0x19245fe87c50056 0x124c2c680c9100a))) (q (q (w 0x1c5c3548459092e 0x21740a4871113c2 0x21a40c983d10a5e 0x216c1ed802307a6) (w 0x246c0d685088057 0x2c7437e81010e4a 0xd4420c80550816 0x215c0a084c509be)) (q (w 0x59c1bf838910aa 0x1a043548459100a 0x52438889e10e2e 0x1e9a052c35f10da) (w 0x13d442f89b51722 0x2943e28131098a 0x218c1f18807017e 0x2aa433188670b82)))) (q (q (q (w 0x1c5c354802b10da 0x8c1e9885b0292 0x124c23f858d0192 0xf44297885d092a) (w 0xae2015c8690326 0x215c42a84f306ce 0x2aa41cb839d10da 0x17040d388671072)) (q (w 0x218c42f87a710d6 0xf7c559892f1932 0x14bc42e80230056 0x1f92015c19307a2) (w 0x1e9a015c02b083e 0x2acc4da885b18e6 0x1cba052c02307a6 0x1c54052885f09e6))) (q (q (w 0xd9c0a0834f0dbe 0x1f9442b8855056a 0xe941cb839d0bfe 0x64c1e8848d092a) (w 0x20e4554886d0573 0x115c43185c110ce 0xf44297885d0056 0x271c573402b8326)) (q (w 0x4b40ac87e5014a 0x1e9c29984e70332 0xf444da8493091a 0x201c1ef885b0326) (w 0x8c2e1886307c6 0x16fc43384430192 0x1942160c02b10ca 0x182443442dd8b26)))))) (q (q (q (q (q (w 0x155c29486011716 0xde64368b070a0a 0xdfe2ad85d70505 0x77402082f10255) (w 0xa6c14f82a106b2 0x16dc126837f0bc6 0x21ac1bc8ac70cc6 0x1cdc0d087a71906)) (q (w 0x3644e887e50f8a 0x139c0968159029e 0x16fc433883907a6 0xf8c40383df10b6) (w 0xac43285c310c6 0x109c160885f0192 0x125424b80230842 0x29bc0c983d1091a))) (q (q (w 0x201c0c983d1091a 0x21942e1886307c6 0x10606480230056 0x77627480db09c5) (w 0x218c1f188070082 0x8c01588650b86 0x2efc26640418192 0x1042498aa514ca)) (q (w 0x16fc43381930582 0x21942e1886307be 0x2a8a020c0230056 0x1d8c58242c18326) (w 0x272c3d386ed06f3 0x219c05289b50e2e 0x105455387e50b7e 0x219441c80410192)))) (q (q (q (w 0xe2c33140a58056 0x1f142db835906ff 0xede27984f510da 0x272c0a481c110d1) (w 0x155c1db85290e52 0xa141dbc5e30afa 0x16fc43383d30766 0x218c1ef885b07c6)) (q (w 0x8c01588650b86 0x1254160804110ba 0xb441a7885487b7 0x21a426b85ff056a) (w 0x26540a484a10a52 0x1b9437586d91396 0xecc1ed8a38883f 0xf4c052885f083e))) (q (q (w 0xf7c42d85bf10ce 0x170c43183e3100e 0x324011802b10ca 0x123424a804110ba) (w 0xeda1edc19307a2 0xf8c2df886707a6 0x170c43183df10b6 0x2174011802b10ca)) (q (w 0xede24a82c10082 0xedc14b86630b75 0x64c1e884950582 0x219441c85bf10ce) (w 0xb2c43443b78056 0x21b41ac82fb07ba 0x19a42be82970636 0xedc2ee85e11766))))) (q (q (q (q (w 0x2941ed885f06be 0x10442e83e3100e 0xf4424a84970582 0x218c1cb88570326) (w 0x20e42df88670b86 0x8c064802b10ca 0x6940d680c6814b 0x1f941cb8857014a)) (q (w 0x20e40648415154e 0x29643580410056 0x52443482b91071 0x10c40dd87291396) (w 0x16fc433844310be 0x10442e83df10b6 0x170c431802307a6 0x31e436802b10ca))) (q (q (w 0xe742ae824d0505 0x197c2ec85b70382 0xe643f241bb892a 0x14b40df81ab10ae) (w 0x21a40a489cb0e52 0x217c3c480c70376 0x1094221844707a2 0x3241e981930862)) (q (w 0x216c2df88671072 0x21942e1886307be 0x10442e80230056 0x6fc1db40418582) (w 0x2aec323885f05e2 0xa6c1ac8b8f0c56 0x215c14b802307c6 0x178c1508789053e)))) (q (q (q (w 0x2942e188630af2 0x16fc43388390082 0x15e4583802b10ca 0x219c4318041014a) (w 0xac43285bf0b86 0xae10485608047 0x10b2020c3670105 0x268c26c40a5812a)) (q (w 0x278c25040c78a52 0x111429940c989be 0x98c13386648327 0x85e11782168377) (w 0xae616486210bf9 0x1d2160c2630bc1 0x9a60bd817d04d2 0xf421acc1310311))) (q (q (w 0x6d43e043b787b2 0xf84043842c836b 0xf7653284e687b7 0x10bc552805f09c9) (w 0x17b220fc40f0852 0x10fc214447f857a 0x15a41008a408923 0x281a25ac55f0ace)) (q (w 0xeca262c1f9052e 0x3540f644cd948a 0x13ac55f84e889af 0x17ec17782d28a13) (w 0x11c430245218c0a 0x17ec17786048a47 0xb4c302452788e2 0x84a293c4710a4e))))))) (q (q (q (q (q (q (w 0x84e2af8567045e 0x14de1b281b30765 0x15c62d48c6f0b45 0x2ae22cac4030ac9) (w 0xf7c2b345bb95aa 0x10ac1fb85088b93 0x10342d44601885e 0x18ce3aa85ee8c07)) (q (w 0x169a333c2bd0bdd 0xc1a334c4070b56 0x6545894679857a 0x12a44a4419587be) (w 0x150451744a9891a 0xf7c2b2469f878a 0x11ec24784e88d43 0x2bbc228447b96fe))) (q (q (w 0x1b362188b488d4f 0xf7237eca290ca1 0x10b2380c3d108d6 0x1c8e21f8b0707f6) (w 0x1652392c5790ac1 0xf644db459587b2 0xfee1fd83e68e5f 0x1e3239bc1030945)) (q (w 0x1ce644687e90356 0x21fc3fc812f0fad 0x1d0628285288e7f 0x2bda3a2c5b30b49) (w 0x24405474b8206 0x1c123aac00f001a 0x1d6e0078009001a 0x203a37ec6fd0c75)))) (q (q (q (w 0x1d9e004800d001e 0x203a073c0e70c79 0x159a0abc15702b6 0x14e42b0415b8a72) (w 0x18c654186308eef 0x16923bdc5b70989 0x18ba3bfc2430b6a 0x13d43ee462f8c62)) (q (w 0x2b0c2f1463189e6 0x21dc27a87c68f0f 0x1f862d885de8f87 0x18c43e78505119d) (w 0x200630e86608c63 0x2eda389c71302a9 0x18c450948038c0e 0x208e2dc86608c63))) (q (q (w 0x1d6a225c44b07a1 0x147a415c29b052e 0x126460689b714ca 0x20ce1218744905f) (w 0x20604080870e09 0xa9e15382ad0eb5 0x20e61e78ac318ed 0x20ee2d88bff14bd)) (q (w 0x20be330882f0cc9 0xb02421c5790bbd 0x247429442c18b6e 0xce43d187e9037a) (w 0x18ac3238c830636 0x161460b484789da 0x31343234849954a 0x21262c28aa51092))))) (q (q (q (q (w 0x1fda425c5b10cc1 0x190452f884d8b86 0x160c55185790fea 0x178c142884690a3) (w 0x211e5528abb0fe2 0x214442388490eb5 0x20ae41587e2908f 0x325c1d848498bc6)) (q (w 0x6f429687330dda 0x1fa419f864690a7 0x18a4331835f10a6 0x2aec1e887a30fe2) (w 0x21241ff84311906 0x212642388510eb6 0x18ac33182f10c8d 0x211e42888471092))) (q (q (w 0x31c2424c4f30fdd 0x16042b048518806 0x1d6c12187e290a7 0x11dc20987049213) (w 0x9761fc825c8827 0x2f5c485c57b07a1 0x17f45d2891d8c4a 0x914109875b058e)) (q (w 0x8bc00280690492 0x97449685390ace 0x37410787048427 0xae42fd85fd0496) (w 0x83c12542458c42 0x17f406e82c90e0a 0x189c48e42b98bf6 0x9842cf875b0572)))) (q (q (q (w 0x24b429c8567045e 0x92a163c21304ba 0x5f2106c20d0736 0x13b427987c1131a) (w 0xb2626f84d9026e 0xb2448ec8270e39 0x1fbc3f68b9b0f46 0x1c14209847501b6)) (q (w 0x1f943f1820f048e 0x2dc43ff8453041a 0x189c17b82f90c4a 0x91415c87fd0c0e) (w 0x15a429c856703fa 0x101c109825d125a 0x8bc48482c7186a 0x97449685390ace))) (q (q (w 0x83c2088704841b 0x16a412e85670fc6 0x2e92109c539041a 0x1d14485875b0596) (w 0x9744968567045e 0x9161098539041a 0x43e1e7861f021d 0x43c5b8857f07a1)) (q (w 0xb2c2fd875b0b6a 0x24b42b3822f01ba 0x14e410685a504ba 0x18d2087c2450426) (w 0x16f2109c75b0b6a 0x15fc10981fd0c4a 0x43c2fe8ba507a2 0x8bc10685a5048a)))))) (q (q (q (q (q (w 0x14e412e892d0ace 0x836206842a821f 0x84e222808b0855 0xbbc2fb80dd05ad) (w 0x60c02c8074848b 0x43c3fd405982fa 0x5541dd85f0848f 0x1054487425d88b2)) (q (w 0xb1e0cd8cca8573 0x1fc2164c6c30e0d 0x6fe4b18785037e 0xb5e331862d07a1) (w 0xffc5528aaf0cc5 0x104e201858885f3 0x1d22c4c26714f1 0x22c36245f780ba))) (q (q (w 0x6fe0df87388d8b 0x1ad2040c0890101 0x3c3b440898c46 0x3ce1ff80f28d6b) (w 0x15b20f3c1e70d3d 0x1a2403e456d8a86 0x18d42fe46898ce2 0x1c0b1469f974a)) (q (w 0x10341094707800a 0x1d1627684e68e73 0x85a3b4c40d0c01 0x932018c0310ab6) (w 0x156e2cf806904c2 0x10ac1e984070191 0x1584085858a8193 0xbde17b86468b17)))) (q (q (q (w 0x1f8e049808f0e09 0x1cd2484c5bd0b49 0x24ae004800d001e 0x24c645d8609117d) (w 0x17aa499c59d0bbd 0x18bc667493588b2 0x3c0f749418b6e 0x7a24a3c009001a)) (q (w 0x18244354957801e 0x258e2988bc292b3 0x1982367c0930d9d 0xfe4551462f8c5e) (w 0x17b24b9c4ad12cf 0x114c3a2498b8ea6 0x26464c98316931b 0x200e26d88030ca5))) (q (q (w 0x2cc24c9c5c10fe9 0x43c3fb49a3881a 0xaf418449af8ff6 0xccc19a894693a3) (w 0xcd657a86628667 0x4b4229863306a5 0x42319c4e909c6 0x27b6007800d0012)) (q (w 0x27c6007800903d5 0x27fe32386590bbd 0x1614501c2f90bc5 0xe45014a138556) (w 0x175c3234039872e 0x4bc3e745d78cc2 0x175e2eb80389407 0x175a50ac579191d))))) (q (q (q (q (w 0xa945098397195a 0xe5c5da40398072 0xe41c183870baf 0x28861a286a49427) (w 0x280a512c61d0c8d 0x16144ff4a038282 0xe601c8a130556 0xcfc19c85b70bad)) (q (w 0xce42eb42ab8072 0x333a19fc039067e 0xa9401c85df0c86 0xe6155833f070e) (w 0xaae08180f50f5d 0x340078009103d 0x4dc0a087c0867f 0x1f9c07b88728baf))) (q (q (w 0x3dc42d46438f52 0x1c2a4ffc2ab0f4e 0x284e006800f0012 0x16ea514c4470bc5) (w 0x14c2734a3988e2 0x40c185405388e2 0x291609782c69483 0xec2523c91516a5)) (q (w 0x90252dc323034a 0x29be1a6834f00a2 0x235453cc5bf11ad 0x147628e817c94ff) (w 0x1fd2333c4590ccd 0x1342541c7b5034a 0x31426e4a8b892a 0x2a36349872c818b)))) (q (q (q (w 0x2a5642d89ff17a1 0x2a9e45b85bf1171 0x2b0255acca90b6e 0xdc43b74ab7957a) (w 0x18fc49183ae86e3 0x140427e86fa875f 0x2ae61078b5a8edf 0x8453781f1040d)) (q (w 0x26e44e882bd0cf2 0x841034abd8db2 0xc9c18f867a957f 0x22ec498847e9593) (w 0x2b3629c88b488ff 0x81a043c087142d 0x84567c6730d6e 0x2b6e12189dc95af))) (q (q (w 0x141445785770f99 0x77256ec4ed09e6 0x2d144c74af5881a 0x2be60fe869e95ef) (w 0x14a257ec40d1689 0x5041a886df132a 0x2c260d6836709e6 0x22d258fc13d0cd5)) (q (w 0x1e1a593c5390b82 0xa1422184131706 0x1b941d889710332 0x13a2209c3670db2) (w 0x22bc287812d081a 0xd9c20983510282 0x10344cf4b2f8476 0x2cce2bc8646933f))))))))) (q (q (q (q (q (q (q (q (w 0x281c59ac5c11171 0x2a5a59bc8b503f6 0x2cde59b86470806 0x25f459dcc8313a5) (w 0x1b643728a5b0f5e 0x216c4448367069a 0x274c498863c967b 0x13262648649117a)) (q (w 0x1b744908b3d1162 0x1b643728a5b0f5e 0xd9c45d82bd069a 0x180259fc85b1112) (w 0x22bc1a8812d04fe 0xec43728b090db2 0x2d160d6823b06ce 0x2d1418d8273166d))) (q (q (w 0x16842ce85ff1112 0x2cde45b85fd0a72 0x274c32385851669 0x2cdc3588b450636) (w 0x17f42d08539116a 0x2cde44488b70486 0x2d1645e89d315f5 0x2d1e44481ad06ce)) (q (w 0x14e4429c20910a5 0x2d3648783d09693 0x2c24457840d04fe 0x2d1c30f88b70476) (w 0x2c264448b370c0e 0x2cf23a1c6ad0e85 0x216c58488bb057a 0x4b43004b098476)))) (q (q (q (w 0x244c48d8187115e 0x27fc0d28a5b0dca 0x9fc4da885b0f5e 0x22241b385fd0b42) (w 0x1f322d0c8b70fda 0x22e459784131936 0x8ec1b388b50b82 0x242c2c54413916e)) (q (w 0x104c29c827d0ac2 0x188431389d3116e 0x104e3f6888903f6 0x2cbe29c8b490d3d) (w 0x192459bc4950c69 0x8dc3c38b349693 0x10b411c83d0846f 0x2d2430f82371362))) (q (q (w 0x1ac413e827304fe 0x2cbc45a88b70486 0x90c32484130d62 0x1fb458488b10b42) (w 0x24842644237916e 0x1b9452d87af0dba 0x22ec15e834d0db2 0x8dc42d888906ce)) (q (w 0x8ec3f68b091162 0x22bc3918b58846f 0xd442df81411172 0xec4372827f0db2) (w 0x8ec1b3864913a6 0x8e644481ad0b1a 0x27ac42182611911 0x1ac2209c5491172))))) (q (q (q (q (w 0x332424684cf0676 0x104c599829b052e 0x149411c85bf1172 0x10b211cc58d0c92) (w 0x110c2f184c98aae 0x163429d827304fe 0x22c42d0c5bf1172 0x163429d87ed0472)) (q (w 0x2c2613984128473 0x8dc2fe82390bfd 0x170c45a423990e6 0xa6c14b86b0965f) (w 0x2cbc2df88b90826 0x16343248b470c42 0x67c3e646218c0e 0x13a4276850f143e))) (q (q (w 0x2c034806508f2 0x181434f81fd049a 0x21cc1b38649174a 0x163444489d30b42) (w 0x8e431088b10c0e 0x8e643987ed046e 0x8e459785bf1611 0x21cc11b858d0c92)) (q (w 0x24c42c786508473 0xd9c32488bd08fe 0x15822c7c85b1112 0x22d44f5841304e2) (w 0x16fc2c686490b86 0x1b641a287730b1e 0x14fc15e834d0dba 0x8dc2c682391176)))) (q (q (q (w 0x22241b3885b0476 0x50458a423790e6 0x8e6203840d115e 0x2b74274815315ed) (w 0x54e27988af09da 0x10cc5568c270859 0x11ac525815284e3 0x14142ff88af0f9a)) (q (w 0x194432a860709e6 0x1dd411c85a70b56 0xec437286e71342 0x2ada0a9c367035a) (w 0x104e2218b31079e 0x50426f89ab0ca1 0x1814457860708a6 0x101c2cd840d0bfa))) (q (q (w 0x110c13885ab0826 0x9c61b381531162 0x1bb42f1828512e1 0x24b43be83f70827) (w 0x181c1e8890b0ca2 0x14e42d585fd174a 0x1fb4138836713ba 0x2c9c57c890884e3)) (q (w 0x19244e982711172 0x2aec45842719112 0x22d42e088b902a6 0xc8c64187ae82a7) (w 0x22dc3f6815307ef 0x2e9410583d082a7 0x216c13881530a72 0x1eba0a9c8b71112)))))) (q (q (q (q (q (w 0x9c63728a5b136a 0x1c7c11c88b106ce 0x5041a786df0db2 0x14f42d4840d115e) (w 0x8e645d82bd06ce 0x840ff82cd0e75 0x25b44e8834f08fe 0x22744dc86d91432)) (q (w 0xaf41b38649102a 0x274c4988a371176 0x216c4448649117a 0x1aec3608abc88ff) (w 0x8407d80510cee 0xc1c4e8858f869e 0xec437289b90db2 0xaf41b381ad12fa))) (q (q (w 0x27442c7834c8b43 0xaf44dc86d9060e 0x22742d088b104e2 0x152445d8367102a) (w 0x24e2138c8b70472 0xfdc138458f8ba6 0x222411c854908fe 0x1fb411cc85b116e)) (q (w 0x10cc264415382a6 0x192c29584310bba 0x22d42df88b90b56 0xf42138c1ad0b86) (w 0x11ac1fbca4b18ee 0x9c432a84f3115e 0xd9c32486070bfe 0x22d42df88b90b1a)))) (q (q (q (w 0x9c630385fd0b86 0x1bac3ba8995168e 0xd9c0d683b10dce 0x15a420944339112) (w 0x181c32886fd0efa 0xd9c2d58a970bfe 0xeba209c443117a 0x17842ee82850ad2)) (q (w 0x22c441c84430826 0x22241b386490866 0x22d42df88b90b1a 0x2f721d7c8bd0b86) (w 0x6640d688b11072 0x4b423584e68827 0x164c5c783511496 0x9c432844338b56))) (q (q (w 0x13b427988af0866 0x22d42098367143a 0x16342df88b90b86 0xc3a138c6d90c92) (w 0x265413888b1097e 0x1b9c37583af0eea 0x104c1b383b10dca 0x16fc45c85c3116a)) (q (w 0x9c632488890b1a 0x274c599861f061d 0x22e445a82710636 0x163432485bf0b86) (w 0x117a138c1530fda 0x17b42f8870d0c1e 0x3fc2cb8141059a 0x27441a6834f01f6))))) (q (q (q (q (w 0x1b944dc86d91432 0xebe15e83670762 0x2ac0fe82771911 0x274c4f58b330ac2) (w 0x22e420983af0636 0x192440a889d0b7e 0x14fc42d88bb1112 0x2ae59785490b1a)) (q (w 0x21cc11b815304e2 0x26d445841538fda 0x6943d781ad046f 0x18145d2847884e3) (w 0x54e1d28152875f 0x104e3ba89e11005 0x13c20b85911639 0x14ac32a80fb01fe))) (q (q (w 0x1dcc48d895f162a 0x1b6433f871f132a 0x13cc0a0834f0dbe 0x54e1cb81528867) (w 0x16ac45b840d0b4d 0xe7e1b38655073e 0x5f40c080ad0bed 0xb4c0fe82eb05da)) (q (w 0xe7c276857709d2 0x4b4373877504e6 0x4bc3e68141115e 0xecc37286d9069e) (w 0x22241b3828504e2 0x2b64398153056a 0x8e4055c0ab0fd9 0x1b641a680ad0476)))) (q (q (q (w 0xa1413883b30dca 0x22241b38153056a 0x250a056c7ed10e6 0x15a44f588bd13a6) (w 0xd9c32485c71912 0x9ce45b85c31112 0x27fc1918a6b14b5 0x22221cfc85b0f5e)) (q (w 0x2834289447984e2 0x8ec2d485f9128a 0x11fe20682b5167a 0x21ca264c14f1511) (w 0x9ca23fc15308fe 0x3324289427383fa 0x22d413982d30aee 0x192423f88b70b86))) (q (q (w 0x22241b38433115e 0x216c0a982b508f2 0x22d2139c81510e6 0x16fc2e088b715ca) (w 0x22bc32482731172 0x11e444483670866 0x21cc42d8153056a 0x2b63f680ad102a)) (q (w 0xd3c36f89950e81 0x2b43e68273825e 0x1fb423c888906ce 0x8dc4398153056a) (w 0x22241b387ed073e 0x2b64398153056a 0x2ac11c823b167d 0x2ae3f68873015a))))))) (q (q (q (q (q (q (w 0xa0a056c0ff0cd5 0x1dc10081538476 0x1b640c58305069a 0x8e637289131372) (w 0x9ca055c3a50155 0x13cc62c427386de 0xe5c05543058282 0x22dc3bb88b48157)) (q (w 0x8ac45c85bf0b82 0x1ac2115c29b046a 0x22e21cfc38b071a 0x15f43f044338b0a) (w 0x19946148c0c88f3 0x16d456d447f8b6e 0x16fc2e088b7116a 0x28c22d0c47f1172))) (q (q (w 0x177c45e89d30c0e 0x17fa2fbcb630cbe 0x50437289a11846 0x145418d88af076a) (w 0x3ac33182fb09da 0xa1414b86b10c4a 0x5e22fcc22b073e 0x292c2f1460f84ca)) (q (w 0x82429c810a8c43 0x26403e410b916a 0x2666148a6480fb 0x192e45f822b073d) (w 0x181c30e86e11179 0x22bc28a864b0cc6 0x1ba448989211236 0xc8c45f83b50dca)))) (q (q (q (w 0x276c2c5464b850a 0x170445b88b50a72 0x8ac2fc88b90b7e 0x2ac45f887304ee) (w 0x16e22c5c7ed1112 0x17f42cd83d1141a 0xac45a45b98cbe 0x18ec45c85690ad6)) (q (w 0x19642f988bd0bee 0x11ac2dc86070c3a 0x50445784e909ce 0x170c45b45b9825a) (w 0x22d42e088b90fc2 0x54a117c209045e 0x244c0c4835100ee 0x145445741538db2))) (q (q (w 0x24840a981410b72 0x22241d886e50dd2 0x2cec1cf822f071a 0x170c20688b68b73) (w 0x139c2f98561116a 0x4b40a088af09d2 0x18ec117856902a6 0x187431288bd0d62)) (q (w 0x14a22f9c6630c0e 0x26542f985f789da 0x1b9437486eb1242 0x30322f9c5a10762) (w 0x274c30e86630996 0x16e644485b90be6 0x170c2f18aef1169 0x16c41e888b70b0e))))) (q (q (q (q (w 0x22dc08583d08b0f 0x161c45c85bf0b82 0x188c31286b1045e 0x2ea2f9c6630cca) (w 0x42c45b45f9807e 0x30a445c85bf0b82 0x42e31286570d62 0x42c2ff84531631)) (q (w 0x145460688af0282 0xd7c2d085f309da 0x22ba085c2370b72 0x16e6096814109d2) (w 0x1fb4439858b0215 0x1ac2085c0ab117e 0xb2054c39f0152 0x11ac1e8898f1362))) (q (q (w 0x162e27484e7081e 0x2a60dd822b0151 0x192e42d864b0fd9 0xa0c034840d0499) (w 0x246c2dc8077115e 0x1b94489815312ea 0xe341cf8a5b045e 0x2ac45f887306be)) (q (w 0x1bf642d87af13fe 0x162a2d0c5a10be5 0x4b445780770aee 0x244c0a9891b0316) (w 0x296c11788b10dca 0x16841af839f0dfa 0x2ac45f885b10e6 0x27fc32589ff0f5e)))) (q (q (q (w 0x21cc05587af0fda 0x22c456f891a8b17 0x13b428a8519115e 0x42c4ff858b0be7) (w 0x22fc3f6888910e6 0xf6454b410b8156 0x297c2ec853b085a 0x19bc343807d0566)) (q (w 0xd4407d80ff009a 0x1b642ff8b0d0312 0x189461e8a711226 0x8ac1d986b10dca) (w 0x22241b28815113a 0xa143f687cd025e 0x2d120ddc1bb04f6 0x216a115c6070c3a))) (q (q (w 0x42c05588bf0376 0x13d408341bb90e6 0xf442bd86208567 0x22da2c5ca5f0a76) (w 0x17662df85c1159a 0x1b9445789a10565 0x2cec2c583b108d6 0x17f422985d91172)) (q (w 0x8ac44483650bfe 0x1f3411b888906ca 0x6ec43980ab117e 0x15d411441bb8216) (w 0x170c3c88afb0136 0x1f41e5848b0b7e 0x1b0434380e10482 0x19bc346873d0ce6)))))) (q (q (q (q (q (w 0xbfc129866b0cee 0x3fc181804d056e 0xd440b6816b01f6 0x1a6c5868189069e) (w 0x1b9c37489130db2 0x22cc44e83b30dca 0xa140978365102a 0x13b43f6888910b6)) (q (w 0x143429488b080fb 0x26844ca8107115e 0x2cec1d886e50dd6 0x22241b285ff08a6) (w 0x1b4137409b89da 0x9f4117816d0d62 0x1b9437381530d36 0x196c32b89d30762))) (q (q (w 0xd9404d861d0c4a 0x1b6276812f1112 0x26da04dc4cb13a5 0x1f403640e1898e) (w 0x2ac45f811f0376 0x21cc08587cd0fda 0x1f617c853280db 0x41e0978913058d)) (q (w 0xd9408386e514b5 0x22243f687cd0f5e 0x216c439810b00da 0x41e2cb85ec80db) (w 0x22fa085c4830c35 0x2b5a0b5c35f0cc6 0x25b44e8854f043e 0x22cc45e89d30c76)))) (q (q (q (w 0x216c45d82bd102a 0x6ee444836106c6 0x1ac42df8ca9116d 0x22d42b0823513d6) (w 0x8a629a82010aa6 0x4f41a9804d0311 0x79e07d80ff03ce 0x8a433c830d0642)) (q (w 0x181c2f681bb0c56 0x1b6450c892102d6 0x1b9437489131372 0x216c45d82bd117e) (w 0x5ae444836106c6 0x17b411481e70619 0x244c4dc86d91432 0x1e420f3c8bb057a))) (q (q (w 0xa6c14c88b91596 0x32a455342299162 0x8a4358422b852e 0x18ac0f387290456) (w 0x274c19086630c0e 0x22fc42d816b076a 0xd841b1835f050a 0x1fb44da816b9112)) (q (w 0x139c4a788b683cf 0x5042dc88af081a 0xd3c114c34d025a 0xecc37286d91432) (w 0x1fb444481e7050a 0x79e42d88bb057a 0xe7c32c85850bbd 0x286411481528457))))) (q (q (q (q (w 0x54e45d82bd0db2 0x274c323858f0865 0x1ca41d883b30636 0xe7c11781530dca) (w 0x54e444885b0cc6 0x50422984e7115d 0x28641a785ef025a 0x8bc2c342298db2)) (q (w 0x8ac332847f0d62 0x18ac314858f1172 0x1ca41d883b313a6 0x54c30382290dca) (w 0xaf444480ab117e 0x8dc439885b1176 0x1d8c0ff8a3a82a7 0x1744342863b0e76))) (q (q (w 0x22cc45e89d3076a 0x17042df8889102a 0x16fc2e081fe8453 0x19cc2c386ef1172) (w 0x18a43588219045e 0x24842f681bb0c56 0x1b9437489b91432 0x22ec15e88151166)) (q (w 0x22241b0836310b6 0x86c56741bb8c0e 0xaf44b689d10042 0x16e2115c36106c6) (w 0xd4c2f1855f0842 0x17b431d85970ad2 0x26e436d87530ec6 0x170c45a822b0da2)))) (q (q (q (w 0x22e42d888b70a7e 0x22f44e98229076a 0x22ec15e88151166 0x1994444836110b6) (w 0x320c1af86630c0e 0x198c3328ab50376 0x22fc439815306be 0x2ac43981e70156)) (q (w 0x7fa0ddc06d0fda 0x2cec1d842298e76 0x8ae1a786d90dca 0x4bc42d88bb057a) (w 0x21cc44487cd06ca 0x6ee03687ed0376 0x4bc3e680a903cd 0xecc37286d9069e))) (q (q (w 0x1fb444488bf050a 0x15dc1c582d28153 0xd3c0a088af0b42 0x274c1d886e50db2) (w 0x222405588bf10e6 0x54e0a98c83056a 0x54c3e6812f0455 0x222405588730152)) (q (w 0x2a60dd82b50fda 0x54e17582ef0cc5 0x5f40c081c700e9 0x2c06c80d103fa) (w 0x1d20f3c2d905aa 0x5f40c081c704da 0x148400580d901a2 0x198c33285f5048a)))))))) (q (q (q (q (q (w 0xd7c1b287cd03ce 0x22fc43981bb0152 0x22ea054c8890156 0x21cc15a82bd00da) (w 0x29ac1d6406d90b6 0xc8c3f689ff050a 0x296a0ddc85b0f5e 0x216c4ff83230472)) (q (w 0x6ee3f681bb0f5e 0x79e097874d1489 0x2b4c273860718f1 0x4b40a08753115e) (w 0x5ac4e88a950da2 0x27fc45f864b1176 0x216c3d783230fda 0x6ec1b287cd06be))) (q (q (w 0x168445f416b9112 0x6ec1b287cd06be 0x1b4054816b1112 0x2a520b5c8730156) (w 0x181c2f7845317ea 0x1d4c48d88af0cc6 0x274436a86d10cfe 0x6ec1af816b1176)) (q (w 0x2a43d789ff0646 0x2ac45f885b10e6 0x2a603687ed1112 0x146445787191161) (w 0x5ae27687ed0a2a 0x19aa0ddc12f1455 0x62407d80ff008e 0x964339812f161a)))) (q (q (q (w 0x1b7c34e867f02da 0xec4190831d069e 0x2054459889d0766 0x4bc276888910b6) (w 0x1fb40b587cd0376 0xd4c4d28b6c808f 0x3fc335804d009e 0x5040c3818901f6)) (q (w 0x71c22685f8809f 0xa2c14687911172 0x62402780770ce6 0x50440a88b3113a) (w 0x26c1da8adf050a 0x146445788b118a2 0xd843e68515181a 0x216c023836306ca))) (q (q (w 0x11e27687ed1112 0x17cc3e6836503cd 0x2a402387af13fe 0x22fc42d887300da) (w 0x9c43f688890156 0x31aa023c8890fda 0x181c52f404f897e 0x14cc260844a80db)) (q (w 0x2a630e86628137 0x29ca023c3a5008d 0x10aa055c6e50db2 0x29ca0b5c90f08a2) (w 0x11a0ddc7330d02 0x28341e84047872e 0x8ae09c8b1e83cf 0x2102056c0fb0159))))) (q (q (q (q (w 0x42c2f84047808e 0x1bbc3af81ff0bda 0xb4a085c6730cf6 0x188c331422f81ba) (w 0x8e62d885e0846f 0x64a122c9ff0fd9 0x124c0f341d983b2 0x9be22185e284b3)) (q (w 0xace27981410825 0xb6642083a1008d 0x16a452980650c01 0x5044df82b28607) (w 0xd34065896e8567 0x100c606439f86a2 0x178a1d6ca250152 0x33021e5c57b089a))) (q (q (w 0x75404d4413859e 0x1fb41d288408137 0x2824475427184e2 0xc943e2443392ba) (w 0x11465cb82c48897 0x12fe48384f31199 0x1d8c1d8864d0c79 0x19c434c81468983)) (q (w 0xefc1e184a6828f 0x79406584508aeb 0x114614583b48197 0x43c4c945878642) (w 0x2d4a087c9f50ff2 0x194a2c5c1031646 0x272c39b458f89e6 0x9ac13188428b43)))) (q (w 0x176656f86ca8b73 0x2b822f7c5bf1191 0x16042b245f38262 0x124c20184ce8beb) (w 0xab42f144cf8c8e 0x1e9a156c4470b0a 0x92ca43024a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(9,174),(17,1490998),(20,100067437764751),(21,1044962122311000233),(22,114362699333767),(23,114359343890567),(24,128106460790951),(28,139104932995265),(32,37783396492972694656450592),(34,1908948),(35,117660227911766),(39,1121528813467697312),(41,1094502817254269082),(43,139104932864221),(44,66497856829283426775498896),(48,114362766680203),(54,1139543212648267893),(62,1139534415548350624),(64,80274080784414),(65,37783396492972694723559456),(67,127007552839815),(68,1139544312226996437),(70,1139547610023592096),(72,27808651550416138681237526),(75,16926990841650492131713038),(76,9335137998564434337968),(77,123709823328401),(81,113650833504979998216749088),(82,114362498277535),(83,36574286205931623916429337),(84,1139547611231649980),(85,11843327642267988451354),(86,117570471175457090184601610),(98,27808651491857247890653210),(99,3579082731498653696032),(100,62871485063663234191081498),(101,282270278373146871828672757766),(112,139103322218649),(115,4464634536726974890016),(121,139104395935945),(131,13651113095330942828587),(133,4125806661722910743014263376384913609589063714),(135,133606770196510),(138,37782510941170765541015584),(139,4612122903329129103389),(140,19109802627395240610011180698907721760),(146,1116992773347090489),(163,1825580289944514897476308764278790),(164,1540294300586926150),(165,309514329630138468605683433504),(169,139102986346675),(170,1540294300586926102),(171,7084391984856363483200),(173,1094503917571063974),(174,1094503917571096746),(181,1080987069428400270),(183,1053962172860842122),(199,1139544862251368668),(200,14020088505352482938909),(201,123709823385745),(202,127008022642830),(203,118207567478919),(218,5829873742162616893457),(221,13023919262985399754778),(223,1008911880251637793),(224,16309305557),(226,111063963394187),(235,13959225359),(236,123709823656081),(238,120960977551507),(243,16174973104),(244,91819019944070),(245,94018043199622),(246,98416089710726),(247,124804368777350),(249,14905419600110310195234),(250,95117554827398),(251,99515601338502),(255,194620672491619),(259,1324114368224616454),(261,136904701657289),(262,129207314808974),(264,14430044313),(265,123708615549073),(266,1035923583082487942),(267,1049465169229701254),(275,14430036121),(276,224307486441571),(277,117570471193471488694116358),(279,950361788171845811),(283,1139544311153205436),(284,1139543212648169648),(288,1342130966025822218),(290,7896026205551489368087),(291,1058472916629209118),(293,837765199746654346),(294,1053944578930204810),(300,16175046832),(302,4243192539750297124886),(303,309517654212968340240143351840),(308,66496823744058005491155082),(311,132506722246832),(312,117653516066849),(313,37782510797047329315872797),(328,277328793864097631546246447120),(339,8892141388778314014750),(341,963853886832238615),(342,136905372278929),(345,8458542304514273450104985848602655),(348,1053962173062168714),(352,1139543210836074669),(353,11289920813158069854226),(354,11289920815357093109778),(355,10551785325185745502233),(356,2711851),(358,123615100291544634567647238),(361,837769598330101906),(362,1089973376620331187),(363,1139531665427103925),(364,14362820694),(366,14020088509751536091179),(370,114859759342597481028821024),(379,1121523863249158325),(380,16980254908),(385,1058470171944501387),(386,309514329630138465305336471574),(391,1135044011470176468),(392,11806479223652350337056),(393,1139543212648112304),(394,3579078213603831447581),(395,14020088512500852293692),(405,11806208973589042167833),(409,1121521114201645228),(410,139104597278893),(415,1008905284121591904),(417,1116998273120780440),(418,3449203),(427,1139547609218121885),(428,10551947455322220896270),(429,76473561182725834092019925),(430,11806479192865622130720),(440,123617277192009961460531234),(444,1020159315328989975626167615513),(445,1139547609687875765),(447,1139544860908757149),(463,52174511276858908223245567086349860904),(470,9335174031207529119901),(471,8966135553199758000274),(475,15503884487),(476,9530122311),(477,3039575),(484,134705946779861),(485,1085494517279621265),(486,14794739153262386675778),(490,1468229558448218118),(493,118211459817607),(494,1139531116342476954),(506,15532626928410053623816),(507,1135039612953878740),(509,1049465171377447046),(510,105562713358366),(517,1486246156249423882),(521,1094498968963309715),(527,120410617725067),(537,16108044518),(539,819754099772031030),(549,6715317470896962609180),(552,11806208971938969419793),(555,133606435250389),(559,12470404365078758055954),(560,2892087),(561,12470512453668838203410),(564,1855536378159833119),(572,9335137998015349260457),(573,599229175598864247485581377675),(574,127008022683795),(575,9335137972173134995613),(584,132504708784326),(591,34759975013187609233186838),(596,14430134414),(600,1117024664487215302),(602,69823804902845401987997718),(607,9298276025712023183453),(608,1020159311048953521964807815200),(610,9150670557827942441133),(612,1058466323049455763),(614,19647258443765338347929626),(615,75264635291046463315312792),(619,98416425255046),(624,1544788003871268895),(643,2515266406971510306941989988876316),(644,120410080870554),(645,123709890977992),(649,121510733349021),(654,5111721883152100232447106416328852),(656,8966135548799832473746),(657,1094498968963571890),(659,73450582456316567458594962),(663,15772377301),(667,11806208973588706598929),(669,15705358563),(670,16242229475),(671,16242262243),(685,130305752514731),(694,2454431560583041301546289728946210),(695,1950094376806252576),(696,8670987639222433071242),(698,188022327369750),(699,1094495670428213395),(707,11806208971389213605905),(708,130307833077937),(709,26296202859679909463449626),(711,14020088509750865256508),(714,15503794342),(720,1860034480363200543),(727,13429734148749316948012),(732,1121528813870096557),(733,986406529988247702),(738,1053969321029198032),(740,127008761372838),(747,711654509138894875),(748,29319845718407726342856718),(759,131956025942106),(761,29319845736409480401494038),(762,1121523314097201318),(763,193528878342176),(768,120410080493710),(769,129207784661162),(775,56826044448500371395133588),(776,1008927827197239452),(779,13724918087124272185396),(780,13724936101522781667380),(791,9335169527061367193780),(792,1135030266030686301),(793,544759813427198308464242081834),(801,7896044219949998620695),(819,111829918476942290041921591),(820,129204025663563),(821,14351864145614343323654),(822,1035945575596540038),(823,14499438098204019736582),(825,14315123789751604543522),(826,2312442300355490579888528234397714),(827,14942159955973048975366),(828,11437499272096421175334),(829,15089887040847405711394),(830,3449143),(831,3514655),(832,3547451),(833,37782916774058281973399612),(834,123616834470152191827386402),(836,19948530483311984024567814),(837,4612231017211802427484),(841,3449113),(842,3514649),(843,3547417),(845,3416349),(847,9298276039463032750258),(848,127558852731046),(851,8855477610053836783760),(852,3547423),(853,14499591230488700059682),(854,14647165183078376472610),(855,14499591248083033849922),(857,217710819360870),(858,98968060395688),(859,3186983),(860,851282596369686674),(862,215511796105318),(863,262473513392650549699564290058),(865,3350827),(866,9799082127),(867,3186995),(869,10551929453568162258958),(870,9530122315),(871,127007150432391),(873,1292586425543950368),(875,3547447),(876,3383611),(877,3416379),(880,1693419988129865753),(881,80273610948675),(886,3547457),(888,2028448957264014187361744988487686),(889,3187015),(890,127558852329607),(891,3219811),(892,14942313105852063088706),(893,15052993570294320398402),(896,1139544311085990042),(897,3318099),(898,711649014735487006),(899,837756402579759239),(900,3187027),(901,1035908187906162790),(903,990912324880752787),(905,34760196396652087761698838),(906,3514711),(909,2842911),(911,3514715),(913,1135039612953632910),(914,1121528813870399654),(915,1089951383434608754),(919,1139537714419048647),(920,1080944184179867760),(922,1116972981198831736),(923,1540278906819895327),(924,1058469622188466321),(927,8855274911783164182555),(928,1585335794820972573),(929,2271899778577775211286597128749090),(930,120410617364573),(932,132505581207753),(933,26296202859679909463449614),(935,76171477306278366437572808),(936,127007553306825),(937,3416435),(938,837768498281513018),(941,810742502202261534),(944,132506923524305),(947,864790096045736000),(948,129207314366606),(951,123315045737123898500644930),(952,11806208973589243494429),(954,3416445),(957,9335169526511208620205),(959,1139539913509036205),(963,1085495068646342832),(993,8264979100320718872634),(1009,788216806007496734),(1024,1139547611231781052),(1027,819735405792378934),(1029,837749804301860922),(1031,864771402066083904),(1033,26297161982271606736691214),(1035,14315123807345938333762),(1037,981864992377716826),(1039,1008886590141939808),(1041,9335151511563211866284),(1043,231455318769768),(1045,1085466478122352670),(1047,139104060244156),(1049,1085496717980590253),(1051,1134987379708313724),(1052,9298244509318174744777),(1053,1139543212648267957),(1057,1121528814205984944),(1059,9335174030106943537182),(1060,8043492053604476100638),(1061,1139544862318485692),(1062,128653464494110),(1064,133606435250377),(1065,1121523315976298665),(1156,9298240006267967209642),(1158,1736913),(1159,13557637262),(1160,16108011694),(1161,3383583),(1162,2629919),(1163,1445673074652561430),(1164,9150593972441799458873),(1165,10551947470165694996502),(1166,190773388542056),(1167,1292568830941724704),(1168,3449209),(1169,3088705),(1170,36574286156377732552261664),(1171,36574286156377732283760672),(1172,8264979067335235330075),(1173,1116991675178483832),(1175,1761433),(1177,8892389116999019921579),(1178,13651113095330339184727),(1179,4464634536726169583648),(1180,1585320400517603359),(1181,8486484160886587252763),(1182,2892063),(1183,3088695),(1184,76473708765689468830515373),(1185,4464580475937112916000),(1186,129207382008018),(1187,124806650757288),(1188,14228701326),(1189,14228791441),(1190,8855419025868775497821),(1192,86441553801713007995387935),(1193,708131022280062442320593084447),(1194,8855139778499468304443),(1195,6641602578041531351174),(1196,9150404784419448447030),(1197,1585329197751148561),(1199,10551947470165694996494),(1200,86441775180659589822799886),(1201,1035951623716290721),(1202,896295497529737232),(1203,1810631),(1204,123708346867854),(1205,282280554095039643588122443794),(1206,11437526296992653131814),(1208,11806479192865622130736),(1209,121510464995478),(1210,10551974489564368805902),(1211,837771247731761298),(1212,2629947),(1213,1445688469694595114),(1214,309514328670813196232205615135),(1215,8154325639884241059904),(1216,1139543212648366288),(1217,1139547611231568050),(1218,1139543212648317130),(1219,19647258394216945615552526),(1220,1589839395187032124),(1221,1878064824006230066),(1222,120406858768467),(1224,13688047119174080364604),(1225,126454441320478),(1226,3514721),(1227,2892097),(1228,1445708812874547232),(1229,3121473),(1230,1540278906819895321),(1231,1085496717913841799),(1232,3383643),(1233,8671005662968670716104),(1234,2842939),(1235,2580767),(1236,707150362641645626),(1238,8265136760946588352608),(1239,1040418382992457758),(1240,15101231313),(1241,127008023118026),(1242,1843353),(1243,139103322218696),(1244,3383607),(1245,176479737380920),(1246,2629943),(1248,2810167),(1249,1292563883072208918),(1250,3449175),(1251,2810143),(1252,3210048738393644548118),(1253,3383639),(1254,3088727),(1255,2547999),(1256,11437499272096421175318),(1258,2892119),(1259,3579082717203525926944),(1260,18136064257745605194104854),(1261,1139547611231699122),(1263,1139543211977187537),(1264,3416411),(1265,2842967),(1266,1544785255830536218),(1267,118211460276366),(1268,1135030815182258288),(1270,1053941280395296874),(1271,1085494517078286505),(1272,810742502403670154),(1273,120960977617035),(1274,131957100101662),(1275,8486484121853924925523),(1276,1134992872366907451),(1277,8486340029205837258813),(1278,8929061886975671803965),(1279,963870386016215063),(1280,19647110820264355939139598),(1281,981870484633411611),(1282,132505111175335),(1283,9150670557827942449320),(1284,16108044391),(1285,8486340030308973068315),(1286,16174882992),(1287,1080987069159964814),(1288,16108044462),(1289,1035926881885814886),(1290,75264524642109965081100456),(1291,127007552815239),(1292,3383667),(1293,3039553),(1294,5050916748228279694518374927663136),(1295,37783211921949166198521888),(1296,3039519),(1297,118211057139847),(1298,1139547611231748280),(1299,13288718417),(1300,132506721845393),(1302,16616688732438838669006218255830958086),(1303,2028404384168011861222355525255174),(1304,1693481561117065272),(1305,1693419988063002680),(1306,9298275992726473170974),(1308,1094495120403939478),(1310,92368641532038),(1311,13651153631026661179442),(1312,11437373169657520111647),(1313,1116976274834137143),(1315,11843201538727830872090),(1316,6863008486290155315225),(1317,16174973137),(1318,3121467),(1319,129207784136843),(1320,129207314727054),(1321,129207784038539),(1322,11806461178466844147744),(1323,1139543212648317098),(1324,1666466560019808306),(1325,11806208974138932191257),(1326,139102985822269),(1327,1139544862318485724),(1328,7084261359569871495198),(1329,13651108582383788974135),(1330,139103053766856),(1331,1139531116342493384),(1332,136355885498548),(1334,139100838338653),(1335,94911671576630870917136428),(1336,139104060407989),(1337,11585073225236054728730),(1338,1094495670428672202),(1339,1103514963975757970),(1340,131956428595296),(1341,1085497268072218825),(1342,1044962122311188519),(1343,131957100642400),(1344,132506722107441),(1345,8486213926217247629345),(1346,206724628684856),(1347,123709890978001),(1348,129207314825370),(1349,1117027412125221016),(1350,2892057),(1351,9150449786876590481433),(1352,12886204480),(1353,127007553298574),(1355,1728712),(1356,1094495120404332698),(1357,127008023068814),(1358,13959913611),(1359,14430142663),(1360,7084252354570109820987),(1361,1810632),(1362,1810641),(1364,16980517099),(1365,12885426206),(1367,2007240),(1368,2007177),(1369,1843415),(1372,127008761045127),(1373,2040033),(1375,1324114368224616471),(1376,132506252296390),(1377,132506252378321),(1378,123709823721632),(1379,16980476117),(1380,123617129618052973334986786),(1381,1585329197751205905),(1384,129207314809030),(1385,1139544861244612796),(1386,118211594494102),(1388,11437373169657520209951),(1391,157786428899360),(1393,8154158991850325925910),(1395,10551929440923711389721),(1396,27808651491856696322809878),(1397,1418651476888338446),(1398,309504657042854804172140847118),(1400,1099011915513651410),(1401,1292566082363932698),(1402,129207382007955),(1405,4464634519132641361952),(1406,129207314808967),(1407,1121528813870252208),(1408,3579060207452397240342),(1409,132505110650929),(1410,931027632500442595833430671385),(1411,1135039612953886928),(1413,3579028655864109285390),(1414,10551803340134145040406),(1415,3210102781039014453262),(1416,5756068777307792465944),(1417,127008023134358),(1418,12765709902292852490266),(1419,190771777732640),(1420,3579082731498653351962),(1421,1562812850090295378),(1424,12654984380961251581974),(1426,16926990841650492131721238),(1428,3210102781589172961294),(1429,3579028655864109285398),(1430,3210048751038095417370),(1432,1035945575999684808),(1433,1121530463808970936),(1435,138555110105268),(1436,931024605758256125913531342870),(1440,13557612625),(1441,13556654151),(1445,1562802403186180128),(1446,14228734094),(1449,10551929453568162258970),(1450,2515308503280075497729613917339700),(1451,3579082729299630096406),(1455,32947139632030936394186758),(1456,1139544312227045589),(1457,1139547611231781084),(1462,12765561280205473407007),(1473,123709354016928),(1474,132506990280809),(1476,4464580475936844415008),(1478,1418702609883824188),(1479,1121528814205984976),(1484,11585118263981107462170),(1486,11584825526706189361181),(1487,11584848044704326213661),(1488,1950089428668399638),(1489,86441553801710807428620317),(1490,133605831123122),(1495,128657491886278),(1497,72846488431799445993488416),(1500,134156726722611),(1502,91819019985034),(1503,9298280541963685781712),(1504,188030649032726),(1506,1711498158918238300),(1508,1292583676697788442),(1510,8486466158589485056139),(1512,284744042757759830836367278102),(1514,1139544860908806301),(1516,1135039063265132763),(1520,103674724075314191601696800),(1521,2271889873848535090615370251567138),(1523,10551929440373620023313),(1524,86749319824808418597928985),(1528,1837524727892598790),(1529,9335174029561348980936),(1531,120960977551387),(1532,16711950536),(1533,10552235715936553009183),(1537,3039579),(1542,139103053611165),(1549,1139547061408858332),(1550,11806353092076122865689),(1551,1085494518957662409),(1555,132506990485703),(1556,132506990485680),(1561,76171477315286115515269330),(1564,1139544311555875029),(1565,1044962120432017577),(1566,1139544311555596466),(1567,103375628089504463476916294),(1575,4612208489316651335712),(1576,176478126571552),(1577,3579082717203525992480),(1579,1819510327235371014),(1580,29319845686869884500394006),(1582,1396214294534086678),(1583,1950157048700657686),(1587,8929215044004330766538),(1590,777500098112323837167787278395),(1595,9298244509318174605513),(1600,1932097572630560800),(1601,2039961),(1606,37782916796576829731733536),(1610,16711868616),(1612,2040023),(1617,11806479192865622065184),(1619,1139540462862180509),(1620,1139539913106366621),(1621,1139543212648169577),(1625,9335137998015416770772),(1630,960671696029296940649682370594),(1633,1121529913046376658),(1634,8892393620597372199057),(1635,5050916748228279694518374927654944),(1636,1135039612953878729),(1638,120410079993883),(1639,1139544862318100653),(1644,127558852821207),(1645,986399382491603098),(1648,139104597410001),(1653,12619041175976788246600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e65218a8f0f55 0x12744ff80f90f45 0x188600689f08c37 0x192e5d184f515bd) (w 0x1ffa2f9c4f50be5 0x4c4464464d9092 0x230c28346578fae 0x140c27f86fa8cb3)) (q (w 0x19c635483588cb7 0x18e22ecc5d90045 0x2252343c5470a86 0x40c42e46999956) (w 0x1cc0bf469d915e 0x1ac60a0885482ff 0x5f20bfc38d02fd 0x178a075c0eb0716))) (q (q (w 0xc9431f46ef8afa 0x5ee552817a8df7 0x24aa225c44b0fb5 0x1cc221bc437064a) (w 0x1bf60068009001e 0x1c3615e84590be1 0x1c6647d84f3118d 0x19da39dc0dd12ed)) (q (w 0x1bc20a1c143028a 0x6843e4414588aa 0x1cf627a87c888ab 0x1c823a6c151101d) (w 0x6ac3c146718ce2 0xe0c41147778342 0x1ad41d7438383fa 0x22144af87fe875f)))) (q (q (q (w 0x1ddc0da87848f23 0x1dde0d08b0c836b 0x192a3d3c19d0fa1 0x69c3d5464b8342) (w 0x6f43d147af835a 0x251c1d747cd835a 0x2440d43af801e 0x1bf23f0c00f001a)) (q (w 0xef2401c2a3055e 0x15c240ac1cd0546 0x1dc300481b881a 0x1e444674841825a) (w 0x20561c288148f23 0x21264428141119d 0x12c2210c42109c9 0x244ab485b87be))) (q (q (w 0xf7c4a44009801a 0x1f0e3e18874801b 0x21ce586891b0f9d 0x1f8a457c1eb0b51) (w 0xbf430d47e3812a 0x200e15488028c37 0x25021adc51706b5 0x15143a148b783fa)) (q (w 0x196644f86588e87 0x28b2139c1a104e5 0x188c1ad41e583ca 0x17ce0d085f286b7) (w 0x11fa08bc1b7022d 0x2e0c268447f871a 0x22fe0d18782917b 0x1f5a475cb110f45))))) (q (q (q (q (w 0x14ca485c7f90336 0x66c45f490d921a 0x15d444e48bf91d6 0x24c62868532925b) (w 0x250647b85c311dd 0x253e47d85c311e5 0x6d43ca87a70fe1 0x21f42e1887a836b)) (q (w 0x1f4c2e187d48f4f 0x23142e188c692af 0x242e48587b892bb 0x9d62d382750855) (w 0x2e724b7c47109c5 0x6bc3c2497786de 0x6be45f88eb0f82 0x22fe43f85c110f5))) (q (q (w 0x23ae46b85c111a5 0x263e22984ed1289 0x1fba4d5c4f51199 0x2b2a4dfc5d71406) (w 0x170447849d38356 0x1f343f449dd91fe 0x5cc05b49eb8f5e 0xe8400940b78176)) (q (w 0x1cc42e0870a82e7 0x1f240a6874c93e3 0x55e0ab87e90342 0x13a422984ed16ad) (w 0x71c095474d89d6 0xe2c0074a2b81ca 0xfc606817f02fa 0x1fa20bfc0e5007a)))) (q (q (q (w 0x119c2ff445588aa 0x1bb449080a2945b 0x2e22051c7330e5a 0x28c29685d30b9e) (w 0x1cf639e888a8147 0x6de0db81ad0f81 0x1454273445588aa 0x22440d687f4946f)) (q (w 0x28f651e812a9477 0x534521c1ad0e09 0x203a0a6c45502ae 0xbb40c041579486) (w 0x22442e1889285db 0x18603480609487 0x1a638585c30021 0x1a7a228c32f08a1))) (q (q (w 0x7ac0fb81ed14ae 0x101c5a041f783de 0x1c2e3048c4e8d3f 0x309a04cc65d0131) (w 0x292c214465d8b56 0x226c28287c8948b 0x29ae1d2801294af 0x162426c84d0fe9)) (q (w 0x36c3024a8f83be 0x6b43b34a9581b2 0x11540a8814c954f 0x5460a78156829b) (w 0x512556c03f07cd 0xe3c331414588b6 0x10342844ab5866a 0x15c41f1853c956f)))))) (q (q (q (q (q (w 0x2af6002840d14a2 0x10b2516c6231459 0x58423d406380c6 0x29a456941618016) (w 0x143460d81fd04d6 0x586207816088f7 0x912565c27f0b51 0xd6c4d842458c36)) (q (w 0x3bc5894acd8886 0xdd43048a1e959f 0x2b5e2fc885695a7 0x1e0e0d4819f0f05) (w 0x1c6c56dc14109b5 0x6b44494add9236 0x6b44454ae191aa 0x2b843fb4ae58fde))) (q (q (w 0x1eac0cd87e895c3 0xa84009419b8f92 0x2bde0d287a095df 0x245e52d80f5122d) (w 0x4a57ccae51181 0x80c1854b09872e 0x1fc0084b11864e 0x2c76147879680ff)) (q (w 0x1a8c159c6db0565 0x6b45a58b6c963f 0x2bde0cf8af69647 0x2c5e0d68b1716d9) (w 0x22343e8819f0fe1 0x270c0c34b2788aa 0x2cbe15083ca9387 0xd3a59ac32d0ce5)))) (q (q (q (w 0x255444a4b3b8bae 0x2cec5dc84da92ab 0x268439986810bae 0x16fc43f4b3b8e52) (w 0x6c43e04b3d90fa 0x66e0cd8af70f46 0x17d20d8c39d0025 0x83c2b345f58412)) (q (w 0x6cc3c24af787ca 0x6b43fe41b38f82 0x16c44174b3f91b6 0x6ce3c181b29683) (w 0xc5e1a78a4d062d 0xa1403b82010505 0x1b5c1da818b0616 0x213a3c1c6ed0d52))) (q (q (w 0x2d1644b8a4d872e 0x1f925a3c7150949 0x4a122c9ff048a 0x4dc06249ff852e) (w 0x271e4e384a6818b 0x22d43fa874b10c5 0x2d26431887b057a 0x4a5a5c395008d)) (q (w 0xe943fd4b4f8506 0x1fec1d2884e96a3 0x257c48a835c96af 0x2d6e3728ca296b3) (w 0x1bc25aec12f0311 0x1bc2066c481019a 0x2c4a244c4890182 0x99c57f46f188e6))))) (q (q (q (q (w 0x16cc4214267971e 0x8ac33f818696cb 0x484060818696cf 0x6b45ab40c181e2) (w 0x2a9405e40f1968a 0x2da61e984a496af 0x14ca057c0af0305 0x146403e4b6b84b2)) (q (w 0x3c44da88d880fb 0x1eec0d28b5081e3 0x213c526889701e2 0x2936354818a81e3) (w 0x290230cc75d0c31 0x1c9a3aec6a50cfa 0xfe45684b518126 0x86c1b84b6f87fe))) (q (q (w 0x2dc60d187aa86e3 0x55430489cd0c79 0x2dd6097858a96e7 0xaf42c54b77857a) (w 0x2dee38a814896f3 0x198a5bec45909bd 0xeec2534b7f85e2 0x2e0642387fc8777)) (q (w 0x2eba38dc71b09bd 0x5042c5472f8e5e 0x269c5a94b83857a 0x2e2613d8012970f) (w 0xeba5c5c0950025 0x2a42ff85b905d6 0x157c2b2853f045a 0x9a2116cb330af2)))) (q (q (q (w 0xb4c06c838f0016 0x2b5e0928ad6871f 0x1c425c8c4ed09b1 0x27fc614498b9316) (w 0x2e562c185e29727 0x198a5cbc5b7194d 0x1dc43e84b9b94ca 0x23525cec88d10ee)) (q (w 0x69448b4ba38b86 0x2e9e1c582fa922f 0xb2620582c90481 0x137c12880550832) (w 0x1c7c1a9834f15b6 0x17c43ac87570d02 0x69457342518282 0x106622385e08817))) (q (q (w 0x216042803b0175 0x9c444483931695 0x2226279852884e3 0x11a17bc2f105ed) (w 0xedc21640478362 0x38404d4b4b9296 0xb7e16f867481c3 0x208e0fe862b1045)) (q (w 0x26dc28b857b0f0d 0x1e1e1128be28a2f 0x17741428569124d 0xa421649278bc2) (w 0x79a2b1c5630053 0x28942ff8231091a 0x13725d4c61d0b0a 0x1cda2c8c6550b22))))))) (q (q (q (q (q (q (w 0x2eae22c871d138a 0x5521bcc6e506f1 0x28ba4eac52d13aa 0x88c00a825705ce) (w 0x48c1da80c10242 0xa2c59a42238316 0x95e1d983b1050e 0xb9e21a8439102d)) (q (w 0x137221ac9670859 0x13b428688c90cae 0x1dc24b3c6a313c2 0x88c1d84a2f833e) (w 0x2cd604584348447 0x2eb62228533088a 0x524252869d0fdd 0x220c192886e9763))) (q (q (w 0x2eb65d68012976b 0x21a43fd80f10d95 0x23240a0887e976f 0x1ebe3d7888c9773) (w 0x1b6c3ba82dd0699 0x7e42db8a0685bb 0x25de4d38976940f 0x3e45ddcb210949)) (q (w 0x27444de835c9787 0x111405188d8978f 0x170447783df085a 0x22c0788903064a) (w 0xe844348397112e 0x167c12648979932 0x186141806104c2 0x178c2f083df042e)))) (q (q (q (w 0xa841ed842b085a 0xe7444b88fd088e 0x316210bc08b0742 0x9860a08ae90d3e) (w 0x3d445d84bb0f75 0xe8443482610206 0x170442788ef07b2 0x303428a88d91196)) (q (w 0x27f41b389050a32 0x220453587fb01e2 0x65445d426189da 0x2544077807707b7) (w 0x1fec078891b12be 0x2a944d9459f94d6 0x2d4c4208bb68d3f 0x232c206869f1176))) (q (q (w 0x244c1d088690b3e 0x1b9442788f711de 0x9841d985bf0b82 0x220453587fb01e2) (w 0xf4c4e3818684c3 0x138c217812d08a6 0x16fc47b44e389d2 0x40c2718841881a)) (q (w 0x1fec07883a110d2 0x138e130801314d6 0x24c393884103b9 0x984271884f011e) (w 0x2a6c0e28b5089c7 0x23bc20683df03ba 0x16fc2e0884f11ee 0x98613084e31176))))) (q (q (q (q (w 0xc943dd8c831205 0xed4420c32309c7 0x167c48986e5112f 0x213c47783a110d2) (w 0x232c44080f10b82 0x24e446c426184c2 0x23be1b081f28b3f 0x4b40a087691195)) (q (w 0x11a249cca6b0ff6 0x11a653587fb1226 0x23642228b690859 0x2d4c35289c508d2) (w 0x22c45d81031272 0x174c2df88f7042e 0x213c3ce83a110d2 0x1fec0788261051e))) (q (q (w 0x18210bc88114d6 0x1064215842d0062 0xe84150808b1452 0x23f40098031888e) (w 0x40c1ed4061842e 0x18fc481426181de 0xf6e2b085690af2 0x19f4420830b0402)) (q (w 0x9840c586a51242 0x250453587fb01e2 0x225a234c53f11fa 0x129445d489781e2) (w 0x8042b385c907a6 0x26e44e588410616 0x236653587fb04c2 0xd8436a8b670ce5)))) (q (q (q (w 0x21040f283b10612 0x1b942c38897050e 0x1e44a0826111b2 0x2394454846900f6) (w 0x29ac3fd80f1105a 0x8ac0c442618a7e 0xf6c4a0446981fe 0x11a43c143db8a7e)) (q (w 0xd843b686730d52 0xed41d883db050e 0x239445485871082 0x29ac3fd80f1105a) (w 0x22ea1edc3a110d2 0x244c5db89410b92 0x9fc14083db0dca 0xe84434826100ee))) (q (q (w 0x2204535853f0026 0x1843ce821711fa 0x16ac1b3865484c3 0x14542488c27120a) (w 0x1f642748cdb09da 0x232c096812f081a 0x1fec078895f0312 0x1dd4372891314d6)) (q (w 0x24bc3dd43db8dce 0x40c234c0f51176 0x213c0c383a110d2 0x244c1ed80771272) (w 0x29ac3fd80f10dca 0x104412485a887b7 0x61c5a984688fb3 0x21a453587fb01e2)))))) (q (q (q (q (q (w 0xcac65e44698742 0x12cc33587bb122e 0x22a41f08727017e 0x1fec078882d11ca) (w 0x40c252432b94d6 0xcac416c8bb0e4f 0x29ac3fd83d10fb2 0x1a944e283a110d2)) (q (w 0xcae1e9893908d2 0x225c14289330505 0x21a429e855d0aae 0xf5c41645578742) (w 0x1fec1e985570656 0x27141d0886914d6 0xcae49c84690d4a 0x10b421884430b3d))) (q (q (w 0x244c394832b0aaf 0xe84434858708d2 0x3c403d8079109e 0x24e41ed8a6b0ff6) (w 0x29ac2ab87fa8657 0x1a944e2872688d3 0x11a41e983a110d2 0x24e40c489130e52)) (q (w 0x155e0788a6b0ff6 0xd741af8b411209 0x12cc3dd8323122e 0x155c45d83d707a2) (w 0xf6c1d0886908d2 0xcac0c489130e52 0x85c47e80610f3a 0x1fec44082611272)))) (q (q (q (w 0x18600980f114d6 0x16c411c84230b4d 0xd7452d84e28657 0x21a4195890506ce) (w 0x4c1d0827b04fe 0x3c413083db00c2 0x23f44408a6b0ff6 0xd241d84061842e)) (q (w 0x3c610d8221060e 0x297a030c0611689 0x10fc5258a650792 0x9862068302842f) (w 0x260213fc0d30e1d 0x243a11ac239046a 0xcae03b8303881a 0xd2619180f51401))) (q (q (w 0xf6e19181a5012d 0x101609584051545 0x2a4a057c0b1015d 0x74c05e40b19296) (w 0x40c4e386ca88d3 0x155e14b86b489c7 0x1fc42aec1a50f5d 0x163a2cfc9eb0f66)) (q (w 0x283a387c3b31336 0x1fc2298c42d0a62 0x90c009464d8c9a 0x1c9e07c84a48487) (w 0xb64d8802d07a1 0x26da3cec9771619 0x110c498853301e6 0x2b6c2f4858e8f5f))))) (q (q (q (q (w 0x27843ba834f0b1f 0x257c0a086a30db6 0x22c21647bb89e6 0x128622984a08ff7) (w 0xf7c23a81130959 0xf3c23283dc905b 0x16162c285e288cb 0x4a420c4951219)) (q (w 0x11ac2ff48698126 0x28dc59348818c46 0x168622985a0912f 0x22a6154833d0779) (w 0x1f243f4819d0f19 0x18742fd41b38366 0x157608f855c9177 0x2eb20e9c1d31151))) (q (q (w 0x6941a441d583aa 0x22a65e68b308693 0x1e1a35fc1e30d7d 0xca45e145438a86) (w 0x2c61e780b08f0f 0x2ec2066c3c30199 0xf0c0a248cb893a 0xe3e175838e828b)) (q (w 0x129a116ca5f0459 0x2f8425148d987a6 0x1f9653087e491ef 0x23f63f48c530fe1) (w 0x1f1a481c1370fa1 0x13b428284e91352 0x54c35a490d89aa 0x24e62be802a9267)))) (q (q (q (w 0x25061b38b1f12c1 0x25de3d880f510b9 0x266e3d483311105 0x18120b2ca4f02c9) (w 0x2262168c47505a2 0x1f943fe49fd967e 0x293e5da88549403 0x219c44a832511fd)) (q (w 0x2a41358b6294c3 0x2c7e192835c9527 0x223459fc367122d 0x1f1c1ba8884968b) (w 0x18941bf49f993f2 0x1efc1bc890096a3 0x155e14d855696c7 0x9e613c85590bc5))) (q (q (w 0x29d212fc36704bd 0x2b4420689b1150e 0x1dd45e285a68ab3 0x7e4279872b0496) (w 0x854303889b1112 0x17fc4c183a10b3e 0xb3c1d181130632 0x11d4003839b105a)) (q (w 0xd4a10ac88b111a 0x116415e84df134a 0xc344e084a68497 0x13cc52f889a8633) (w 0x170444843a389da 0x170447944a7912a 0x241253ac901105b 0xd441a98367057a)))))))) (q (q (q (q (q (q (q (w 0x218c08187f4920b 0x1dfe3bf801296cf 0x16125d6ca6b0b3d 0x3644c145858536) (w 0x2a5c2ff4bb181b6 0xf425dac62502a6 0x2ed435a8947174a 0x14412786be8d6b)) (q (w 0x1d22028c34f069a 0x18e1eb8a4b00c6 0x2ed614a82990eb5 0x4a5dbc3970b3d) (w 0x170458e4bc58fc6 0x10f459a8910963b 0xe844334b35936e 0x2f361fc89b69797))) (q (q (w 0x1fd4098867109b9 0x8e2338c8c50fa6 0x110c5d7842d1712 0xd625e7cbcd0a1a) (w 0x1f5c46487f912ce 0x146427686710b82 0x101c48880a50a1a 0x10f421680770852)) (q (w 0x19c65e78bcd136e 0x29433889b5035d 0x24444db8b35087a 0x29628c8bcd179e) (w 0x224c4328a5511f1 0x4c42eb87c6835f 0x61a098ca0310ea 0x2974333443d9792)))) (q (q (q (w 0x175e3a986db14e6 0x19c644c8a5b0f79 0x259e3d883231115 0x11e2358c6b110b9) (w 0x67c3eb44798536 0x1bcc3464a038ff2 0xb8401a80e307aa 0x1a4c0908123090a)) (q (w 0x62c58786a5019e 0x643498122806b 0x25c0c580350d4a 0x2dfa00cc32901ea) (w 0x292c5ca403585ea 0x14e454a42e187a2 0x22642fc8c1c85eb 0x146c11b44858f7a))) (q (q (w 0x217c2c587f0846f 0x14bc5b783d08bf3 0x29561ce886e8de7 0x18fa52ec6a91236) (w 0x1ccc3b6852d0b9e 0x4c44c8ad714ba 0x10c434c889a8b9f 0x14b4444863f0b9e)) (q (w 0x226452e87330eda 0x3d4292855d15ae 0x51a2e7c7ab10ae 0xc2c4e8801d0096) (w 0x1b5c4ba81870182 0x18f43b686a90d2e 0x260444d86090e82 0x2034443852d0862))))) (q (q (q (q (w 0x1a6607a85250aba 0x3d436b89d114a9 0x1e340ee86c48e83 0x22544ad840d041a) (w 0x10c427685690d32 0x1db429685290c7e 0x173c44587410e66 0x157456b88571132)) (q (w 0x12222aec7ab0a4a 0x157400945cf87e2 0x424086880e8abb 0x1d060d8886e8d33) (w 0x203a4adcb8d06a1 0x21a4544805f029e 0x2976047801294ab 0x21a452a8477101e))) (q (q (w 0x131e263850a94ab 0x297440784771511 0x26d40cd4b0f90d2 0x19740c84b35964e) (w 0x22344bf85590a16 0x1dd439484a70a52 0x2cd45ae86a31226 0x57c437894509da)) (q (w 0x2c3c02f880f08ee 0x21a403b8a550f92 0x152454887e909aa 0x11dc17a8a8880bf) (w 0x224429c8a53101e 0xb8202fc86900be 0x1b8444c861f04f6 0x1a9449086070f56)))) (q (q (q (w 0x222c4378141031a 0x4c3f4807700be 0x17fc42b81b1094e 0x44434c84d70226) (w 0x21a4407847501de 0x14a455783a28227 0x129c0c8cab3111a 0x9ee25683d70346)) (q (w 0x1e341d1c08b0025 0x634489872904f6 0x21a4407847500ee 0x21bc02f888b0282) (w 0x191410a418d8f56 0x11d416785ff09a6 0x37c2ff849b1566 0x63407a8857059e))) (q (q (w 0x12b421383d70f56 0x21a440784750226 0x6c41fe892f00be 0x1ca40c888948227) (w 0x62458589130876 0x1e343f4888d037e 0x25404583f91566 0x36c069812d095a)) (q (w 0x1dc047880f0226 0x4c02f888b10d2 0x320c55d84ce8227 0x26d45b8418d8c3a) (w 0x26d43c041918f1a 0x6460c881a50352 0x85622c8bab15b5 0x199a0e2c4110389)))))) (q (q (q (q (q (w 0x21441e8427b8c12 0x144c4a243d788ae 0xf3c3b4846b0e0e 0x10ee0a084de87fb) (w 0x115e3db85c30f69 0x230c47289351165 0x246a24dc5470a82 0x2b9a267c35d122a)) (q (w 0x134e3df87ff1092 0x2eba017c027005d 0xe8448845419496 0xf4c03b84e28ab3) (w 0x272c37684c08c8b 0x174c64644c18e2e 0x265c1ae465d8b9a 0x22ce53587fc8e0f))) (q (q (w 0x23963cc828f1125 0x24d600489470e49 0x33642e485db0051 0x8ec1a9402987be) (w 0x17144288aa292ff 0x29ac51d4851954a 0x295607a891a94a7 0xbb616986b905d9)) (q (w 0x3e1c08385001d 0x23e2548c71f09b1 0x1ec1154aaf8b7e 0x182587c18b030e) (w 0x98440d4061873a 0x206e038841484c3 0xc2a030c061109d 0x1b0c3a3484f8652)))) (q (q (q (w 0x164c120c2410b5e 0x1954129804900de 0x1bc16445af82da 0xd4426e82530092) (w 0x1a6c36d89e102da 0x1be1898b408093 0x10341f08093085d 0x94e1ec849082db)) (q (w 0x1ca425283b90a59 0xb263528913138a 0x265427e82e70a59 0x328c1b386eb13ae) (w 0x15420d824085cf 0x268412f84dd04aa 0x942120cca30dca 0xe8441e425588b2))) (q (q (w 0x16e41c843b9872a 0xf8609b87c88723 0x18a27ec17315ad 0xa845144063879e) (w 0x56e0ad80608d87 0x1d1e27784f1102d 0x1e943d983a50f99 0x148e29180608f4b)) (q (w 0x1cba159c2b300c1 0x1434273472f8a1a 0x20f62218b6a8f9b 0x1824ebc4430855) (w 0x30a441746058c0a 0x175c2768adc905f 0x260e4c180608baf 0x2252155cab30555))))) (q (q (q (q (w 0x2dc64498a298b7e 0x16425bfc2a116d5 0x1eaa2c8c9e10eea 0x2a9c5da47a58f4a) (w 0x224214cc2950532 0x1f9a553c7970352 0x25c63f487ff12e2 0x16212dc25b0e85)) (q (w 0x1e02179c2f305e2 0x1e8a3c0c785034a 0x6e63c081b90352 0x2bc23c0c1411731) (w 0x1425c6cc330c4e 0x2e5611082bd063a 0x182238c47100c1 0x189c03042cb8596))) (q (q (w 0x189631280608c4f 0x1822fec5fd00c1 0x17fc03045fb8bf6 0x14e629c80608bff) (w 0x18229fc5e70a7d 0x188c030461d8c3a 0x119e23380608c47 0x182235c46b00c1)) (q (w 0x11dc030446f88de 0x11d623a806088ef 0x18216ac5e705a9 0xb3c030461f8c3e) (w 0x2a6654c8060859f 0x14f253bc5e714ed 0x179c534453d8bce 0x2d865b0806094d3)))) (q (q (q (w 0x1821adc35b00c1 0x2e940304b999872 0x2260448060974b 0x319a5dacc6d00c1) (w 0x179c60d4bc98bce 0x7060e08060979b 0x1822bbc57700c1 0x1c0403045278a4e)) (q (w 0x276e4ed80608e03 0x18245bc5e7116d 0x30f403048019002 0x18be2f3862e979f) (w 0x182512ca2500c1 0x14c03045218a42 0x28e651c806080a7 0x182054c0a900c1))) (q (q (w 0x57403043ad875a 0x43e087806082bb 0x182578caf100c1 0x28b403044138826) (w 0x7de0fb8060945b 0x11ea55ec5e71579 0x179c0b0447b8bce 0x2a5654a806082c3)) (q (w 0x1824b7c96f00c1 0xebc0304b3b9676 0x22ee45d8060875f 0x1825d4cba900c1) (w 0x330c03048819102 0x2a4e549806097a7 0x1825d8cbb100c1 0x179c4824b5196a2))))))) (q (q (q (q (q (q (w 0xb461688060920b 0x18235ac6b500c1 0x214403049419282 0x8de11b806090a3) (w 0x1820c6c18d00c1 0xf5c03042f585ea 0x17e02f806087af 0x18224dc5e70935)) (q (w 0xff403045e7959a 0x44e089806087fb 0x26a030cb8d00c1 0x255443f409b898e) (w 0x26ae4d588da898f 0x2742566c32515a5 0x2e363728ad39372 0x219a2f7c5ef118d))) (q (q (w 0x1fda5ebc8650b7e 0x218a5edc7d50342 0x3642ff4bdd8b82 0x198c5628a8a97bf) (w 0xec2562c1d10712 0x16ac12f4be386be 0xd7c0374be5850a 0x17362e6865097d7)) (q (w 0xb4a5f6c3671946 0xd560a9866306aa 0x21dc5f7ca4f01cd 0x16dc5c94bf59106) (w 0x292c1604b9394ca 0x16dc0448b930cca 0x11362268cc48113 0xcd25fec6410bbd)))) (q (q (q (w 0x98c2ef8b930c82 0x19062db8b930cca 0x98c2db80991799 0x2660448641116e) (w 0x22da320ca6b164d 0xf4420185e504c6 0xcd42db8aa50926 0x18ba19ac1fd14d2)) (q (w 0x20ba201c1fd06fa 0x6fa152c5b7054a 0x1dec00945e594d6 0x188c07983d08c5f) (w 0xcd404c85b70cc2 0xe1c5358b34866b 0x23219ac335071a 0x13e0cc804f13be))) (q (q (w 0x23619a80390c81 0x2e5a226c5830899 0x17942db844d181a 0x13c19a8039011a) (w 0xa5c50a404f866a 0x11fa046c1f91086 0xe1c152433593fe 0x21dc32587e6854b)) (q (w 0xbf402387c710ea 0x2ff467085e0870f 0x16dc0098297098a 0x11fe48c8b9c889b) (w 0x18421f0c3e11115 0x14fc5a086650892 0x16dc0468b8f0b72 0x145c29588768893))))) (q (q (q (q (w 0x18ec303865f09da 0x1ba43758921132a 0x220c527886f0762 0x2302262c5df0ad2) (w 0x29cc29585839206 0x1b9437586d9132a 0x14ac09b81ba8c23 0xec45ce888b0f92)) (q (w 0x4dc46641bb8c22 0x29cc1f0844b064a 0x246429587330d02 0x13b428b82fd0376) (w 0x98c1608431098a 0x112420188b706be 0xa942268099066a 0x2f3417e85b7009e))) (q (q (w 0x16dc17e844d0892 0x249209bc3350132 0x96454941bb864a 0xe943118b3a8807) (w 0x11260098a4b0a56 0x10c43ed88cd1356 0x222c39e8448889b 0x13c04c844d0376)) (q (w 0x177c2b482a5066a 0x4dc2db85e10862 0x236c0dd888c8893 0x16dc2ef85690892) (w 0x2002224c2a5009e 0xb0655285b70582 0x27fc09b84491526 0x6ec4ff8b848893)))) (q (q (q (w 0x13c2db81b11106 0x112415287410892 0x100e13184028893 0x4dc2db84491002) (w 0xec421889988893 0x21dc2018a4f0bc2 0x98c1be85b710de 0xd3c37d83e086fb)) (q (w 0x1cb422686811242 0x13b41be852b0e66 0xad4218804f054a 0x177c2b4848f0bfe) (w 0x98c19a85e10a3e 0x2642db865f199e 0xbf409b84490c0e 0x160c53585f887c3))) (q (q (w 0x214402383e11232 0x123c2ff82b5140e 0x2641be82630a3e 0x16dc32f84ed066a) (w 0x4dc2248607199e 0x13e17e804f054a 0x13c2db82c10cbd 0x13e09b84490c0e)) (q (w 0x281a02bc0571525 0x4dc02780570a2e 0x2b0c2f0405793fe 0x2d8402b866504c6) (w 0x13e09b804f0b6e 0x26dc5618a7b0c5d 0x198424c81371002 0x16dc027835f0cca)))))) (q (q (q (q (q (w 0x199433084990a3e 0x26419a804f06be 0x16b432a404f8b6e 0x1bfc35786ab06da) (w 0x87c1f6802507aa 0xc2455f830680af 0x234c1d28a3a826f 0x1ed2131c1990f5e)) (q (w 0xc8c47882a59906 0xea413142c1864a 0xc1e1d0886284c7 0x2f8c5cd42c18582) (w 0x275439988c50dda 0x75c5dd43358a5a 0xdec1d2887b1692 0xcd421885851426))) (q (q (w 0xe84431804f01f2 0x123446982c11176 0x2aec3da88b50c52 0x28346418c9905c2) (w 0x4c131853b04b2 0x3d41d287f48583 0x274415a8bce866b 0x4c29d83350612)) (q (w 0x13b41bd830710f6 0x1bac4dc89950a52 0xa1413183b50dca 0xb0414b829b1426) (w 0x98e00980391122 0xe44488323060d 0x234a01cc0130866 0x10cc01c82631576)))) (q (q (q (w 0x170c4314039854a 0x303428a80f284c7 0x6d415782588583 0x2bbc50641b5964e) (w 0x146c58481bf07a2 0x27940aa41b5836a 0x1f3444b430788b2 0x2a5406a8a38866b)) (q (w 0xb521bdc5270a46 0x264413d437d85d6 0xfb6640875687c3 0x236a201c4591339) (w 0xc941d84449897e 0x23ec32e88d4889b 0x1824518448f8b7e 0x27e4550889a897f))) (q (q (w 0x145e628844c898b 0x28a28dc9b90cf1 0x55c40f451f864a 0x160e4e6863e8a4f) (w 0x50438d45858946 0x2e8c46945ad9236 0x18460d688948b6f 0x131626289f910dd)) (q (w 0x18a646485c11189 0x1fa2270c4e10945 0xe74438455d8aba 0x19061ce8a108c5f) (w 0x12ae25584b31291 0x17fa332c0f9109d 0x245458646ab8c0e 0x67c0818a2f0e37))))) (q (q (q (q (w 0x1cf653587f0833f 0x217a3a0c4531305 0xccc10080f71386 0x22c410585950f66) (w 0x2a8c64181410636 0x2ccc6678851036a 0x16fc53588d70fe2 0x2354460861d0152)) (q (w 0x17d41a0433390ee 0x132c1fc8013072e 0xab40ef838e8997 0xcfc64184971752) (w 0x235c55185b907a2 0x4c2df8a6b072e 0xbc41a384cb11aa 0x22340cf873c855b))) (q (q (w 0x29943e884cb0672 0xab405483330a2a 0xab61a3831b10be 0x14ec2fd873b0bf9) (w 0xab630e8347055a 0x107409085cf0245 0x2dcc56287fe85e3 0x18dc2998443021e)) (q (w 0x2daa199c1d1093a 0x43c009843f053e 0x2a8c28c87ff16e6 0x1732199c1d10666) (w 0x19243f4897106ce 0xce63f387790dd2 0xe544da82450665 0x182424e81b10672)))) (q (q (q (w 0x2acc3f643338ff2 0x13ec32687c10666 0xce2199c64909aa 0xf8c3828161072e) (w 0x7743f1842f1536 0x182419987ef081a 0x17043fa89f509da 0x24b20b0c7f90026)) (q (w 0x1faa199c89d0206 0x15d40818339874a 0xaf42f887570e2a 0x2b621a3c3c3078a) (w 0x296c205838f8696 0xd2c1d8440b8646 0x26d445081ad16a6 0x221c20587ad15b2))) (q (q (w 0x289424a83f68697 0xc9445585791666 0x1aa436b834b0636 0x40c2ba87170dda) (w 0x16341a38a6b0fd6 0x4c4388b09110e 0x18fc455434b8362 0x1a9464c85431242)) (q (w 0x25d43c782b7050e 0x1dc04583db0692 0x15242e383c71022 0x24bc3d683230026) (w 0x6c4438834b113a 0x1f2a1a4cb09110e 0x77c096812f04d2 0x125c21884471656))))))))) (q (q (q (q (q (q (q (q (w 0x2524216841f0926 0xf7c45083490952 0x3d42d6889f030a 0x1eb40d283c30782) (w 0x21c41a5889d125e 0x2acc58488870362 0x4c19c834b113a 0xe741ae88708693)) (q (w 0xf1e1cb88868697 0xed4226828517d5 0x1b40dd43db864a 0xc4c2b4835f181a) (w 0x1b62d885df00de 0x1be1e183c514c5 0xf7c206852f1489 0x94444e889f07ef))) (q (q (w 0xf141eb82bd068e 0x18bc1a488a50786 0xf0c1e0843a8693 0x167c27980c6878b) (w 0x24bc55988ad1142 0x31e1e183c11552 0x20fa1a4c349107d 0xd261a487eb074a)) (q (w 0x10344a287490a25 0x254444f43c188e2 0x4b41ce876910e2 0xefc271818700ee) (w 0x292a1dfc1030786 0x1034106866d07fa 0xe7443883c5113e 0xa7c41e43c38fd6)))) (q (q (q (w 0x6a40d588871142 0x6641e1808b0f1e 0x1c4435489e1077e 0x1fac081892d0e2e) (w 0xa7e44e8349074a 0xefe2388aa51289 0xe5c1df80c7113d 0xa1411c88ac818f)) (q (w 0x1e3c0d483b50696 0xf1439086ed0062 0x8e643888870fd6 0x2a740b180d312e5) (w 0x11c41e08a89128a 0x31c11c889f0697 0xa7c1d28397073a 0x1034565820c818f))) (q (q (w 0xa7e1e283388473 0x1c7c11c83bf913e 0x31c29e806f0eae 0x25fa11cc62f0692) (w 0x103428485a9025a 0x10fc14f889f0787 0x1d643ab86810e3e 0xe7443882bd00de)) (q (w 0xd24063853d0472 0xe7441f40c7907e 0x22ac19283c68473 0xf1a1e2cc83018e) (w 0x31c1e287ad0646 0x170c45240c7907e 0x31e1a488a3018e 0x11c42068b6f14cd))))) (q (q (q (q (w 0x65e04981968693 0x20fc19cc3330671 0x229c2e088a2878b 0x11dc54443c7818e) (w 0x278c199441f85ea 0x35444f8b13053e 0x278414f443b9512 0x11dc199889f0e22)) (q (w 0x1812199c83f08ea 0xe943f583330876 0x1f6455c86e305ea 0xf1c41f806f0a72) (w 0x229c2df88a50eae 0x1be41f862f018e 0x24c1f18a51077d 0xd1c44e4333914a))) (q (q (w 0x1b8c04784111536 0x21c42df88a50666 0x20fc06388a70472 0x8e6037871f078e) (w 0xcce03787150789 0x21c43f581a714a9 0x4443d6889f1142 0x12ac5288ab3073a)) (q (w 0x1bc33f883f032a 0xd1e1e3833307be 0x1e3c4e98ab31141 0xd1c04a808b0fd6) (w 0x265441f80c7114e 0x12c204ac33300de 0xf7c04a853f1932 0xf1c06382390666)))) (q (q (q (w 0x227c1bd8338812b 0x1bc38f8715053e 0x2541ce88710a72 0x1be17e883f078e) (w 0x229c03785bf1149 0xe8442c406f818e 0x2f4a037c83f00de 0x12bc4a4409588d6)) (q (w 0x83c00940c787be 0x61c48a83b08473 0xcce48f8188853f 0x18fc31e860d0a85) (w 0x13a40ee81628673 0xefe23a8ad4868f 0x61a1e2c40d1531 0x68c3f443c795e6))) (q (q (w 0x10ee0dc87ab0f1a 0x1ea224ec141078d 0x1bb408a83b51492 0x2d52257c8890e66) (w 0x12c603784f109de 0x219c47f8b1f10fd 0x2c62265c901112a 0x13ee446888b09e6)) (q (w 0x2bc2284c3ad1201 0x2a6a030c0610c4a 0x12f442d452f882a 0x15d61ce89108a87) (w 0x67446b80e10f35 0x1f5c3fc890b0342 0x173e0b988668b9b 0x245a2efc6f10865)))))) (q (q (q (q (q (w 0xe5c2fec895098e 0x12f453046058ff2 0x1b945a98a2f1172 0x2e7c36f86d90cfe) (w 0x1ee41cb88951406 0x5643fc812d0c0a 0x21fc15e814f0fae 0x22e2306c86702be)) (q (w 0x1dc575462f96a6 0x16a411d8b4d06a6 0x10344a285cd0a22 0x36c096843317b2) (w 0xaf40ac87f9029e 0x5cc433815f10fe 0x1bcc29d45cd8a7a 0x1e6a371c0d90a46))) (q (q (w 0x6840ce88d70136 0x6763eb87f91216 0x1a8c34d87750b5d 0x40c5a981a1878e) (w 0x1e6c1df836f1172 0x143439c850b1202 0x21fc3fc80d3025a 0x5cc43387d702be)) (q (w 0x36c4a284ed1222 0x53c2e6819d0866 0x2b7c46b43bf82b2 0x2d4c37188b88b5f) (w 0x251427683bf0b5e 0x219c2e6819d0866 0x1fe406d812d02e6 0x11321dfc14f02b2)))) (q (q (q (w 0xe5c47f8895098e 0x219c0a7815f1762 0x164c1a845af8742 0x16bc480836f0ca2) (w 0x244c36d87750dca 0x181c4338b530d46 0x177c2ff83a11172 0x4b417a88f51422)) (q (w 0x1fe406d80d901a6 0x1f5c0af887f02b2 0x18320afc3bf029e 0x6740af80130742) (w 0xe7a0acc159029e 0x1a041d983b10442 0x29ac3fc415f8dda 0xca40d380e68443))) (q (q (w 0x12e455988ff11ae 0x143c46b439f89da 0xefe3fc819d034e 0x181c24c839f07a1) (w 0x3543fc87b90bfe 0x139c51c81110212 0x2842088c47702b2 0x102c44a8a89072e)) (q (w 0x1ccc36b86a90dda 0x13b43dc85290442 0x21fc23b815909ce 0x320c43381111172) (w 0x181c329439f91ae 0x1a8c15a87750bfe 0xdbc0818b0d0f3a 0xe7e55d839e86df))))) (q (q (q (q (w 0xefc205cc830f71 0x564273839f14d6 0x1cc5ab439f88ee 0xcdc19e88030dfa) (w 0x2cdc2ff44b9839a 0xef414e80128b5f 0x3542d783810b9b 0x39401f84b9080a)) (q (w 0x155402b41cd839a 0x248433284a50c7e 0x185436b89cb0eea 0x1ca4395872d0c26) (w 0xca429480e70e66 0x13b44718829077e 0x15e03787f90206 0x129403d82cd17e1))) (q (q (w 0x272c5048b530d96 0x1ccc3948a890d52 0x7343cd81ab0a52 0x24041f480570f72) (w 0x13b44148a370a26 0x21fc23b815909ce 0x22e43fc810311fe 0x736037811111ae)) (q (w 0x1f5c0ce8adf1619 0x139c27688d7039a 0x40c43f847702b2 0x73608888b90ff2) (w 0x1f5c0ce836f1201 0x21fc276850f0f9a 0x28dc480436f8ff2 0x6b428b84c706ce)))) (q (q (q (w 0xdbc46b81cd112a 0x56427384ed0ff2 0x44445c887f08ee 0x28dc263411191fe) (w 0x219c44a84cb0a2e 0x23fc29487330dda 0xe7c5358110839b 0x4460d8817310ce)) (q (w 0xdbe56c893f0c79 0xe7e3eb819d0f39 0x1c00584d70b75 0x10ca1dfc15901ba) (w 0x12e60ac80dd1512 0x131e51b8383098d 0x15c3dc81c90809 0x143c10588d711fe))) (q (q (w 0x1fe202bc8b90a26 0x6b40e6439f873e 0x15c10588d7112a 0x21fc1cf85130a1e) (w 0x1fe408184e709da 0x15e45c817310ce 0x1cfc44a8a61053d 0x208c1c184c7066a)) (q (w 0x40c02b8901146e 0xba400983a50ff2 0x5cc433837d05aa 0x135c06882b50972) (w 0x2a2429f80070016 0x22e408880dd02b2 0x40c5944057877e 0x6ac4da88d681a3))))))) (q (q (q (q (q (q (w 0x11cc45c845301a2 0x3463cd83a50ff2 0x34445c88130f71 0x1fe408184530f36) (w 0x34623988b9074a 0x22c3b48b4b0865 0x56423680d1039b 0xc642008a7c81a3)) (q (w 0xfa41ec83d5085a 0x10cc50486ff07a2 0x1e43b4866f0a7e 0x1e6c068807700f6) (w 0x44441480bf039a 0x1fe4081846d08a6 0x11cc45c8159074a 0x21fa068cbcb00de))) (q (q (w 0xe8443382bd073a 0x346009811101a2 0x7363b4864515a1 0x2984105851304fd) (w 0x19f413fc9d10866 0x344544853f0dba 0x44443f82fd02b2 0x1b4413f433581de)) (q (w 0x5640688a890a7e 0x3bc088887f05fa 0x164c3a2865484ff 0x28dc480889506ce) (w 0x1dd443f8a8911ea 0xaf419a834d04fe 0x240444a83670222 0x21fc0ac80d1146e)))) (q (q (q (w 0x3d40d28bc684ff 0x15c17782d4866b 0xc8c19a40578222 0x37c07287b905df) (w 0x21fc088889504fe 0xbf402b8a6b0ff2 0x5640688a371202 0x181202bc013072e)) (q (w 0x19fc31740df8e7e 0x2e7c21986df0a86 0x37c3dc8397112a 0x15c3eb819d0e7e) (w 0x14fc15e8a6b0ff2 0x4440ac80d11512 0xe742e7801310fe 0x2c2444a40578026))) (q (q (w 0xf4206fc1ad01a3 0x44628984e708da 0x5663bb89a7173d 0x67619e83370df9) (w 0x244213fcb8d0ee1 0x2ee219aca1107ae 0x2454365437d8726 0x1f44804383889a)) (q (w 0x15d41eb86408727 0x111421a81d8873f 0x6940d188950f36 0xefe1cb833483b3) (w 0x245c1ae835f0725 0x1b941df88950646 0x1ee40ec8a551226 0xe7c5dc887f1192))))) (q (q (q (q (w 0x26d402b8a6b0ff2 0x19942aa801883b3 0x2acc47f88b90e4e 0x1a9433e89c51576) (w 0x1ee415581a30316 0x1dc045879b136a 0x29ac3fc833503b2 0x12542ff401982ce)) (q (w 0xb3c29989b108de 0xa7a0b3c01910ce 0x22e41b3833101ee 0x2aec559890111fe) (w 0x22540d281670a32 0xe6c5dc887f072a 0x29ac3fc801910ce 0x664da87b900ae))) (q (q (w 0x198c5dc835f122d 0x1ee428c861d17aa 0x59e0e888950396 0x76643f8bb9167d) (w 0x4c0b38901073a 0x1fe402b817310ce 0x22540e587b914d6 0xd0a0b3c01903a2)) (q (w 0x7440e5816702e6 0xd9c28441678032 0x2a1433142cf86be 0x146449088ff0687) (w 0x2404352835f059e 0x2ee40ec8a55122e 0x219c19181b110fe 0x1ee444a816702e6)))) (q (q (q (w 0x640cc81cb03a2 0x29ac3fc80571192 0x2b740d8887e8033 0x5cc43382ab09da) (w 0x26d43dc879b0346 0x22e422c8a6b0ff2 0x15c46480191566 0x4b4074826882cf)) (q (w 0x1aa42998be71362 0x22e40b381550e2e 0x2324005879b1566 0xaac3dc801900ae) (w 0x219c53587f9136a 0x6c45dc40e982e6 0xdf20b3c7f915ce 0x68e53587f900ae))) (q (q (w 0x68c18384ed0325 0x1aa40b381a5112a 0x1fe415581550e2e 0x5cc43380e914d6) (w 0x232400c89b50f72 0x2acc45c40e980ae 0x2ee45e840e981d2 0xc8c0d8816790fe)) (q (w 0x6643dc81d1112a 0x219c4da82ab01d2 0x29ac3fc801902e6 0x2554539401980ae) (w 0x195c1ce887f072e 0x15c53587f90032 0x195c0c386a30db6 0x29ac3fc80570032)))))) (q (q (q (q (q (w 0x280c06840e98026 0x346535801901d2 0x40c45c84b70555 0x34653587f901a2) (w 0x164435140e98b9e 0x746081829e8347 0xe84433839d0bf9 0xefc3dc8657066a)) (q (w 0x3a402b87f9136a 0x74200cca6b0032 0x3a644a886714c2 0xd3c39b82b50e81) (w 0x2a45ea835f10fe 0x253427989010c3a 0x1a8c36d88c909da 0x1ca429486a5138a))) (q (q (w 0x22e446b8b531226 0x235c02b80df03a3 0x1fe40b988670032 0x3542d740df94d6) (w 0xf41c48a2b01ae 0x1620fdc1fb03a6 0x222427689010712 0x2d4c48987290a52)) (q (w 0x192c3eb879b0356 0x34c5588a2a80b3 0xbec31286270a3a 0x7ec00786fd0596) (w 0x1f5c0e480e500b2 0x6446b80df0c96 0x5cc43380571192 0x16653587f91172)))) (q (q (q (w 0x28f41de80d30c1d 0x1640fc8815070a 0x1f5c0e480e5000e 0x232400c88d70c96) (w 0x22e40b9886700ae 0x12c2003ca6b0ff2 0x18f4294888905c6 0x244c1f589210e52)) (q (w 0x2cb4595858b0d4a 0x18d202cc10316a6 0x17fc01f8499181a 0x5e406c80db16ae) (w 0x1e6c15180730306 0x67400780590356 0x1c18d833d066e 0x39447f88e30392))) (q (q (w 0x235c06f864b0fae 0x219c02b88c90032 0x29ac3fc88b902e6 0x29840d68058800f) (w 0x23fc43388e3112a 0x69c1948058801f 0x23fc00780070f72 0x232447188b901be)) (q (w 0x235c53587f900ae 0x1e0b988670032 0x222417183ef0961 0x1ca431e863f0a52) (w 0x2c9435289131242 0x1ee201fc1871656 0xfc07a80db925e 0x232400c88d711fe))))) (q (q (q (q (w 0x29ac3fc88e300ae 0x37e003817310ce 0x219c06f832901b5 0x37e0b988ff000e) (w 0x69c3dc892f000d 0x6446b8a6b0ff2 0x245c44a40df81be 0x2404054835f0712)) (q (w 0x1ca4294888909da 0x61c2f989130fae 0x1ee20bcc1a701ea 0x1c06f8179097a) (w 0x15c464817310ce 0x6446b8a6b0ff2 0xe0378002800f 0x141a06fc06f0ced))) (q (q (w 0x1bc1e6417980de 0x72603786f8833b 0x1aba0fdc06f102d 0x1bc335426980de) (w 0x4660378118859f 0x15b2166c06f0599 0x1bc3b742fb80de 0x2b603780ac860f)) (q (w 0x8aa0f2c06f03c9 0x1bc32d422b80de 0x51e0378146866b 0x50a065c06f0195) (w 0x1bc244414380de 0x88e037822286fb 0x2c3a1c9c06f0d11 0x1bc173439780de)))) (q (q (q (w 0xe6e037874685cf 0x17fa037c06f05e1 0xbc6303873318be 0x1ca409081690a51) (w 0xb1c35289130d26 0x6b419180f5122e 0x11d452e873082d3 0x1cc2163c1951626)) (q (w 0xe74018439f811e 0x4c60c281308063 0x6fa0fec1fd05e5 0x2a944f942f38322) (w 0x271c5a943bf891a 0xefc1e843cd8206 0x103c047842b121e 0xefe50088fc811f))) (q (q (w 0xf564fa810317ad 0x1b4a200c5bf0fa9 0x7360e686cb0862 0x22ba047c08f0025) (w 0x23c0f7808f15ea 0x11c427341dd83ba 0xafc16781fa880b 0xdea15fc3091466)) (q (w 0xc9459c42d185a2 0x122621a8532881f 0x328a24cc4911661 0x26d43dc44b992f6) (w 0x1fe40d681a511ae 0x2ac1d944c7912a 0xc8c07a81668157 0x3bc0ca82d88997)))))))) (q (q (q (q (q (q (q (w 0xaf40b3858b09af 0x1afa283cbb910fe 0x132c2054509809a 0xea61d482fd14c2) (w 0x1ee429f85430865 0x2ee42c582d90996 0xec228ec87f057a 0x29cc36c86e50752)) (q (w 0x2b22a1cbb910fe 0x2634294456d80f2 0x1bac4e589950946 0x540a345758dca) (w 0x30602581230182 0xfc400a84f106f9 0x48c09085290a5a 0x12c36a8695132a))) (q (q (w 0x69c04b8309164a 0x4fc037409781ea 0x25d4294852d002a 0x19fc4ca8123030e) (w 0x5607a81a70d2a 0x4fc27885e91631 0x1b1c167819d058a 0x122c071868d0d1e)) (q (w 0x4841f980170186 0x5e17181a70246 0x13c41f782bf0195 0x14a4296813f003a) (w 0x244c399818712ea 0xb8c00b86910d2e 0x1b54370863f0616 0x3d404b80150ed6)))) (q (q (q (w 0xb3c3394015834e 0x1be20681dc802f 0xe945db409795fa 0x30e009811f0a4a) (w 0x38e2928b090bc9 0x14e438684590775 0x18443fc411f8a6a 0x159c29a825c8243)) (q (w 0x2b94077810d04e2 0x8c5288033057a 0x5cc1f1803b041e 0x91c29280c30f4a) (w 0x38c009839d0fce 0x2dec3ab414794d6 0x8c0b285350e1a 0xe84572806b04e2))) (q (q (w 0x23c20883d307be 0x1c140e2824900e2 0x91c1ce87e7028e 0x38c535801308aa) (w 0x21bc08f85a8828f 0x40c572806b029a 0x924038808f0822 0xf8c1ef815704e2)) (q (w 0x29ac22a80e307a6 0x954138406b835a 0x21bc0868535057a 0xe740ad80330ace) (w 0x55c572803b041e 0x8c03581c514a2 0x1e940a381ad0772 0x4c2c685250186))))) (q (q (q (q (w 0x38c3628a6b01c6 0x21bc0d687e68067 0x1ffc0d6889a8077 0xd43168ba680d7) (w 0xd610480091266 0x115414c838b015d 0xd42e08a3a80e3 0x115465489eb01da)) (q (w 0x188c2ce865e806b 0x2be15a82bd174a 0x28ec2e4814904e1 0x1b7c57287150b82) (w 0xf4c0b8834d0ed2 0xf45d2842f0166 0x18842ce855b06be 0x6641bf865f0cc6))) (q (q (w 0x115465489eb0116 0xec057827d0476 0xe84011839d074a 0x37416a85fa815f) (w 0x197c057859d06aa 0xe741d0849506fe 0xa0a057c3a508aa 0x3b403880af006a)) (q (w 0x27ac22a894b181a 0x111c04583a5098e 0x111c05d40358882 0x27ac29281bf007a) (w 0x6fa038c29b0332 0x1c603885250116 0x2c92057c4f30e25 0xaf419480c381ea)))) (q (q (q (w 0x29cc4bc844c81bb 0xe2c60682d6821b 0x222c0a0886e828f 0xa5414981be8293) (w 0x55e23984c8829b 0x6520b2cab30f65 0x534009419d8956 0x71623a8bde829b)) (q (w 0x92626d8c03147d 0x21da12eca3b11a5 0x2acc2cf403b8076 0x9f65358b09125e) (w 0x6ca035c06b11b9 0x10a04dc19b0136 0x10e05a80b90466 0x4a05ac0d10e61))) (q (q (w 0xa6400940b98062 0x66e25484ac81a3 0x1600283e302dd 0x5be2928a6b15c1) (w 0x39451580d302f5 0x9c03f811c81a7 0x4ac076894a804f 0x2cc05e80d3004e)) (q (w 0xaa401e827d072a 0xe141c089ed067a 0xf8203fc19902de 0x139c2ff88c70e32) (w 0xffc1e8848d0167 0x9c435c8027016e 0xd7c1ca886504fa 0xe2447d837710fa)))))) (q (q (q (q (q (w 0xe141c089ed0552 0x35c059402782de 0x23e459b802701aa 0x5d40b8812b1906) (w 0xcf401e807f02ee 0xe1443e88fb13da 0xd7c1bb83890702 0x219413e82710332)) (q (w 0x1732013c16f072a 0x66403989ed066e 0xf60b7802703a6 0xef414e82af1421) (w 0x1ce0b780270332 0x60c552812908d1 0x27b4151803d0332 0x9c0e98073066e))) (q (q (w 0x252c05e407f82de 0xa8c03f80ed024e 0x664039833713da 0xf40b7802703a6) (w 0xf61cc87f6804f 0x5bc01387b7034e 0x1e640d5803c804f 0x2f6a013c16f004e)) (q (w 0x9e0b780270732 0x2eea01ecadf16a5 0x1ce218842d07a6 0x14b41f5801f0199) (w 0x12c0818bbb0e6e 0x265438a858b0e96 0x1fe15e8ad90daa 0x2ce03b80270591)))) (q (q (q (w 0xc1c25283eb0a59 0x1b2c00e830c816f 0x2f608189131372 0x39a069cc5d0bfd) (w 0x48a06ac52905e2 0xf4c39340d7951a 0x198c1af844c823b 0x1ccc30386ed024f)) (q (w 0x2c0a094c52d126e 0x14b40d7863f0862 0x26e44ca86e50ec6 0x18dc17e89d10daa) (w 0x224c01380a311ea 0x10c4296412b9612 0x5c615e830c82df 0x5d64a88a2104f5))) (q (q (w 0x9420bbc5f50025 0x5e20bdc3cd0aa2 0x15744464183883a 0x1aa434b8222834f) (w 0x2cac399813d0dda 0x10c45d941ab8a5a 0x74e59081548367 0x3065a980c10d95)) (q (w 0x18fa119c7071111 0x2484343427b9242 0x246c0a086a5007e 0xa56007810e8527) (w 0xa662698b7310e9 0x9ee2b4827b0d49 0x19f44e2840f0945 0x2bc442429d9242))))) (q (q (q (q (w 0x13cc56e40af90ea 0x4fc11142a388b2 0x1aa434b832315ce 0x21bc40488790dda) (w 0x55424f871710aa 0x1b9411142a981ee 0x26e409e86950cfe 0xaf44e88b250daa)) (q (w 0x222c42e88750646 0x3dc15488191186 0x30fc38481fa8447 0xabe05788768553) (w 0xafe10380df0d75 0x2e52162c9291181 0xb5e4e882d58756 0x2c2a171c3d31601))) (q (q (w 0x2f416642f1825a 0x1a1465180ab0dca 0x328a166c367057a 0x1bb436b868105ae) (w 0xcde41d875a85af 0x15a431f893f0cf1 0xdde2bc86c2867b 0x1fe20b8c10302e1)) (q (w 0x1fa43fe8a010146 0xe062eb86a286fb 0x23e21c2c103093d 0x21921c4c8f10b86) (w 0x21345b381030b86 0x224c4a9887c872b 0x22121ccc8c710ca 0xe76467886d12a2)))) (q (q (q (w 0xe961b3810d0045 0x1f6a1d5cbdd10cd 0xeee081844b0526 0x1f3c4668325033d) (w 0x10043eb43bd90ba 0x3542d0872887e3 0xfce56f895081ab 0xc9402c440189e6)) (q (w 0xfac01280cc881f 0x129439b830b0a5a 0x140409e89b9132a 0xa7c37286eb0982) (w 0xc941b38b1f0a2e 0xfac2408182819b 0x24042df88fa8307 0x112e2df88d48823))) (q (q (w 0x1fa41b284f5077d 0xe2c42543bf8fe2 0x262429444558c4a 0x11d63ae86ca88d3) (w 0x432245c68711cd 0xd9c539449586ca 0x127e44c886b120e 0x12a615584b705b1)) (q (w 0x432255c9b50f61 0x2acc16c44c986ce 0x136e4da87b689a7 0x4a22a8c9b50f79) (w 0x3d401f455b8862 0x233a01fc8e90f7e 0x15bc3ac455d8082 0x8fc07880168acf))))))) (q (q (q (q (q (w 0x1b6c33e86e506a6 0xccc35186a51226 0x2c9407f80fb12be 0x15be49787a881e3) (w 0x12d61ef84b501ea 0xed22c9c8551106 0x1ba421885691502 0x21dc14e84e10b0a)) (q (w 0x138616c81031106 0x138411189b50f51 0x293c2c982d908b2 0x14fc0b9886f10aa) (w 0x3d43de44e19552 0x161646d8b2b125e 0x1754004825914e1 0x8c2e2857d009e))) (q (q (w 0x14fc01485c919b2 0xa6064842c8013 0x95c228836311dd 0x8a064c2cf01be) (w 0x138400482d9070a 0x266a004c1731552 0x21dc27980e7125e 0x46212bc8831566)) (q (w 0x202443b825989e6 0x190c5b944e185b2 0xb6427089b51336 0x15240c2858d04ae) (w 0xaba12bc8830c12 0x29c08187a9136a 0x182429f859305b2 0x2154527888504ae)))) (q (q (q (w 0x5cc004886f1106 0x95e03b84d6814f 0x19fc4af891b12a2 0x504435849f0dbe) (w 0x138649787be89af 0x1384264892f0f55 0x162a270c02301ba 0xe9443682bd064a)) (q (w 0x5d444d43a58282 0x5d616c83a510ae 0x29c0a084d709c2 0x251a004c00902e6) (w 0x30ea053cb9716a2 0x2d443aa43a58afa 0x114c56744e1972e 0x1f0c3e38b190be6))) (q (q (w 0x21dc1d284e10262 0xe9642883df1566 0x21544f7804f0d69 0x214407983a5074e) (w 0xe96004818507be 0x21da2c9c0f31819 0xa6c13785e30ab6 0x220c2c984e10afa)) (q (w 0x26d40ed44e190aa 0x13841c387af03b7 0xe9c42a8a4f0062 0x61443783a502e6) (w 0x9ac56343878012 0x171452582f90d6a 0x214407983d713de 0xb2c5e7426b87be))))) (q (q (q (q (w 0x1f6455c83af03ee 0x9ac29c84791066 0xbe659688648597 0x11fc1a883650775) (w 0x2ba436d86e50b32 0x254408186a31226 0xa1c0af43a58282 0xd9418a85990e66)) (q (w 0x1f520afcb170a52 0xc5643288d50c96 0x1b9423f84f50775 0xe964a883a51226) (w 0x1e243e284f502bd 0xb641d2885f10c2 0xe9614d86ee82bf 0xe1c0a08b2d0045))) (q (q (w 0x2ebc1e9826b05b2 0x6140b983a70596 0x57c18a43bb8012 0x1c54250415f85b2) (w 0x2c17686df0bfe 0x934032805b06a2 0xf4c21282830476 0xd7c2c4820913de)) (q (w 0x2e5c11b865f075e 0x188c0af8593028e 0xeec221843f1496 0xb6401883870282) (w 0x6141d382cb04d6 0x2cb202dc00902e6 0x2232032cbaf07a6 0x19421884430a5a)))) (w 0x215c4a889130e52 0x9ac16c82cb00b6 0xe1c0a08173074e 0x2dc009030a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(2,1053969321028599943),(3,1080944732324888602),(4,41210956502041063803992331512851988511),(6,127008023150734),(7,337599988720117791765793691190697895649306),(8,1053922586415644778),(9,174),(10,164713282907300581937537245383196120678425),(11,247603725516224686323537100806),(12,131956496031856),(17,1490998),(19,128649974784033),(20,7674485095843878289434),(21,1044962122311000233),(22,123709286367367),(23,13959880839),(24,16174669969),(25,8671010151720326799393),(26,626468691981908588719017566241),(28,1139547610627752038),(29,8265006138415519318049),(30,29319845718407726342856730),(31,2810100807299434834927172881997329784052637722),(32,37783396492972694656450592),(33,515043508537341656271311437958),(34,1908948),(35,14362787926),(36,69288159443515199456957103638206169105),(39,139104395567159),(40,6368939089060312379133258705018920),(41,1049459124130234482),(43,131956093378672),(44,164715609117155299606522977349097404751898),(45,42041866001036592540129284062410178591),(47,8670956108524597166144),(48,9150643533480057020530),(49,132505581199499),(52,1053968766440915078),(53,9298167925029865488417),(54,5132046387853694033956232042569760),(55,129207382007942),(56,72844864969728566370246689),(57,351609730984460211494754639894),(62,1139534413400637597),(63,1282428977981055134433472318025219496625831967),(64,80274080784414),(65,37783396492972694723559456),(66,62870636662092568835793031),(67,127007552839815),(68,1139543211574141042),(70,75264524664630714949877933),(71,1794187),(72,27808651550416138681237526),(74,1121520566727778418),(75,129207382008016),(76,139104395944109),(77,8302021227051413110817),(81,4464621025926280839200),(82,139103657795805),(83,76473450443706896271777906),(84,1139547609687883890),(85,284745856294081232413839851546),(86,14351814606019314769930),(87,5111707018196643172748769666269206),(88,127007083077774),(89,86749061111011032009195535),(90,72543850833281343355224119),(91,67797768039999964398932169738355474454),(92,1974417),(94,124824800856404757194203143),(96,26127463994133792572641112112475806934302799896598),(97,16926990841650492131721241),(98,27808651491857247890653213),(99,127008694263950),(100,435581536260639390488881671462789463490566),(101,34456525915544701768908806),(102,1393961288191071237026515345867653634431639574),(104,58035080966592741019230241),(105,93700753977060328970051606),(106,480498808978236240255278244715874861965334),(107,13023653535211940134920),(109,131955824656408),(110,299616248301339463385859964953),(111,1823976541990764550),(112,139103321661585),(113,9664471073),(115,4464634536726974890016),(116,41210936123061253803760776063729524762),(117,76472675473257231524511897),(120,655982928687447190461191453792585667787646144423154368526),(121,139104395935945),(131,13651113095330942828587),(133,4125806661722910743014263376384913609589063714),(134,299616248522722925113529073690),(135,131951999467550),(136,986398280094269587),(137,71032878373012853006155840),(138,37782510941170765541015584),(139,563003284097794077),(140,2332739578539458082276755456147488),(142,1540340479806595097),(143,4766938253766190357717882698653718),(144,8855301933377975492641),(146,1116992773347090489),(147,792358098703735967643838373920),(148,5131994359914743256596150453985312),(149,4746383463504526401776000793239574),(152,981886983817388059),(155,93702598165047054264844328),(161,14942272559708702466054),(162,2332724718724998253256490438705158),(164,8043645209524696244251),(165,309514329630138468605683433504),(166,1008903634921177121),(168,4442323119933164259420824033566753),(169,139102986346675),(170,1540294300586926102),(171,1058466323385000083),(172,29318849468124207614500886),(173,1058472919313989746),(174,1058472919582457970),(176,8519206292509740666384859980562462),(178,118207701319704),(179,39881261899389527615064919489227513878),(180,29318849450099363610312729),(181,1080987069428400270),(182,1058466323385147527),(183,193528073035808),(184,93695994163116321102151711),(185,183),(186,343040186599876430277006086485673624469535),(187,136904701427881),(188,307039356319764441765379637276),(189,1282437145754741668977888429077720854991986714),(191,626446022704158281875865084041),(193,307039356319764441215959359516),(198,9335174019114646044786),(199,1139544862251368668),(200,1013415478938574879),(201,123709823385745),(202,127008022642830),(203,118209245266055),(205,118210788769934),(206,127008022667406),(207,26296534919090934823247901),(208,3200327095783662961285102984577254770002280465),(209,86745039725303814443991066),(211,5030619481231008661753662960197696),(213,136129065280577995821271562776847566708758),(215,792356587177400500631468638240),(216,187),(217,72846488039964288179699744),(218,9335137991967364071457),(219,711654509541597217),(220,711652313672458273),(221,36574286156377732552253472),(223,1008911880251637793),(224,15168348274),(226,1098996516981465202),(228,1824012830304206920),(230,319901815645798034866075435696049063452686),(232,338961118836927814842548535442753462722586),(233,34759975013187610843996182),(234,15100747921),(235,13959225359),(236,4868318102953192130084776423186457),(237,8301899612819043877008),(238,1058466873409618054),(242,247605841542286926641138581510),(243,16174973104),(244,91819019944070),(245,94018043199622),(246,98416089710726),(247,124804368777350),(249,14905419600110310195234),(250,95117554827398),(251,74962293205176722878677106),(253,1747451636638908488),(254,8117400657879807271056),(255,194620672491619),(259,1324114368224616454),(261,136904701657289),(262,129207314808974),(264,14430044313),(265,123708615549073),(266,34760011924705550136696863),(267,1139543212648259793),(272,16107044894),(273,4422040718792915483330936995831833),(275,14430036121),(276,224307486441571),(277,14351832620417824284678),(278,42041886290876859221802490538449584326),(279,950361788171845811),(281,37782510941170765541081120),(282,1139543212648169641),(283,1139527816330846322),(284,15503515783),(288,170159794802573447013674270624883251871770),(289,15772000427),(290,963870386419859479),(291,1058472916629209118),(292,309521584070553929409513275418),(293,284753715308100463677694885914),(294,1053944578930204810),(296,284758249185828961997027688479),(297,132506654949577),(298,284758249185828964745806757919),(299,1040433774275518479),(300,2535585958705792232934540560318496),(301,277331515939561726011110653986),(302,8486511185786645037089),(303,37782916774043986778521632),(304,1058470171944370350),(305,126456051884086),(307,1121528813870252205),(308,1769969634775760968),(309,76473450461720198423896178),(311,132506722246832),(312,14362001441),(313,4612122900030191558685),(314,8707921663066107158703),(316,72846304049974937956704399),(317,157795555942456),(318,1761313),(319,284745856257174233466464870422),(328,277328793864097631546246447120),(329,20106885871129541728826450433118822422),(330,337599988720117805064051561485206869958682),(332,26127151957942036232364127042569452776330891624470),(334,127243907144467348615258134),(335,19647258430245742634549270),(337,2535585955985303265378411156332566),(338,136904633532440),(339,8892141388778314014750),(340,6936866365004294647850986197549126),(341,1013393482733314071),(342,42041886266112918804089874116831273019),(343,5111721883151140672952361902407702),(345,1032479775902164654429017956383),(348,1053962173062168714),(351,30829084315358019092299782),(352,139104395960477),(353,11289920813158069854226),(354,8265123232001669980187),(355,72544072540996196545478768),(356,10589070662788521918486),(358,37361029557394780168056576227783341733437218488351),(359,1751918947952836614),(360,8338914727844826472562),(361,837769598330101906),(362,6368961373795884011951493940174897),(363,71947000857817277339220382600986361878),(364,14362820694),(366,126035128903319903525101618),(367,2312442301262406305528384630046738),(368,136905372631216),(369,7342241038334381260822),(370,114859759342597481028821024),(371,7869884441453393921042701894287377),(375,37783174906860529969782809),(376,5718927555996428787726),(377,864777999537676319),(378,1058472916428152946),(379,136904768463029),(380,579410948421452029559300153370),(381,299613227610234533879222730786),(385,129207314751630),(386,309514329630138465305336471574),(387,15053106169082507141192),(391,1135044011470176468),(392,11806479223652350337056),(393,1139543212648112304),(395,309521584070553912365539541018),(396,26297162157928486757777430),(405,129207314751503),(409,19647110820264355939172366),(410,15052993577442286829597),(411,626470506329994801637519245342),(412,62476170258213150600646983293805625378),(414,70424393622564383637299238),(415,1008905284121591904),(417,13873091075094204063800),(418,3449203),(419,66499000662538279307149450),(420,1139539913039601778),(421,596758131408097944531752960114),(426,9335151500564605853842),(427,1139547609218121885),(428,10551947455322220896270),(429,9335133493865563725938),(430,11806479192865622130720),(439,36574286079811590749044767),(440,1012672734756945604285275889698),(443,1121528813869981841),(444,124528251687765580307496985),(445,8338914727845095194738),(446,614090802119094960405025652766),(447,1139544860908757149),(448,3200501320853966764643850474150350518963355670),(449,299607786041985620508739362830),(450,34759975013187610776698911),(452,136355147202680),(455,767549120744280908782603853851),(456,623997044324473749823011897524),(457,1254459670602641915910),(458,8634112154476527411223),(459,963203790936997240536834424849),(460,47524647472957889377966116950988480543),(461,14315123814493904920648),(462,5801393134317497750423480742182943),(463,8855225365589321105520),(465,1187983),(466,1085494517749375145),(468,39881261899389527615105452986928988191),(469,131956831862838),(470,9335174000970690699378),(471,8043744285425212391538),(475,15503884487),(476,1499200),(478,5030577378574623272927198748041247),(479,41210611604507597074152461537741357085),(480,8892389109851388878962),(481,94909347827396959434924082),(482,1058466323384975474),(483,18136064199188913963876374),(484,134705946779861),(485,1085494517279621265),(486,26297162157928485549760538),(490,8855491097759551512599),(491,15772475506),(493,792358098593123057195991621664),(494,1139531116342476954),(496,2535600816705977789725482202652727),(502,1670888794243072032),(504,131957100085276),(505,240188176272914176823452237855),(506,15532626928410053623816),(507,1085496718316495063),(509,1049465171377447046),(510,581898015011903361951812608114),(512,309514329630169990504271577119),(513,12618090910408098897945),(514,990912328974418034),(517,136905304703000),(519,164715609117155299606523017881494051086362),(520,138554573144188),(521,1017933924591100018),(524,132506990280849),(527,1058472920723120242),(528,8117553796213345149082),(537,16108044518),(538,14832763022),(539,74960116241692341310070841),(541,864778000075456545),(542,27808651527870649867649046),(548,9298276029017134923869),(549,128657893761120),(550,11806461178467179749408),(552,11806461178465904492561),(554,9335137998011993661554),(555,128658296733720),(559,12470404365078758055954),(560,2892087),(561,12470512453668838203410),(562,1139531116678127770),(563,118211795902578),(564,4612172460519632371744),(565,120410819158130),(567,117112149532786),(568,120410953375858),(570,26296202859673312393682958),(571,120410684416114),(572,9335137998015349252265),(573,9335169517714377384051),(574,127008022683795),(575,6490985159134950370192605347315744),(578,792356585627693820369307140151),(580,123709018079374),(581,25234964581),(583,623992510224929416717212721184),(584,132504708784326),(586,299616248522718419313334919194),(588,8892366589104003563718),(589,1666451723256750181),(590,27505276271257128777539606),(591,6369300612286909530330409959120922),(592,188030649032774),(595,131956831944768),(596,8301872549982680375319),(597,123709688594456),(599,3772978842397303845547784043626528),(600,2515308503280075556285756197109812),(602,4685796232327918397865252052459551),(604,309504657079788835163043348512),(607,13873000950870357991480),(608,103670001262959565684015136),(610,1135012671697158205),(611,1080969474289303585),(612,309521584070432314625576140826),(613,39881261899389527615105451885873848345),(614,19647258443765338347929626),(615,309512515282083774287235506198),(617,15101018198),(619,2810231493508197148291308287473562170763247647),(621,128657960812568),(625,26297162157928485549760526),(637,554663031141132079786990239770),(638,136352327991353),(643,326709458124505064582457886336363513774111),(644,32040223802813787805122575),(645,123709890977992),(649,121510733349021),(651,36573585126059736060846112),(653,15237528551280588808230),(654,326709956585003475765550050731639445913631),(655,4464621025926280831008),(656,8338874179505261527154),(657,1017933926738837618),(659,67706930159792552986853409),(663,8634116677871189737610),(664,1080972773025775758),(667,11806208973588706598929),(668,129208120270962),(669,15705358563),(670,15436898419),(671,15705333875),(672,1085496167688208582),(673,39881261899389527615105454636196429855),(680,136354542321688),(683,1085466478256726191),(684,16108011703),(686,5111706998551598572473753625100320),(689,70126220951338424229871793),(691,1670871199909281824),(694,117570065252510226595323919),(695,118209982709784),(696,8670987639222433071242),(698,97024377391585950821515286),(699,990912325082046578),(705,188574365188152),(706,5030592243827404498684290466570266),(707,11806208971389213605905),(709,26296202859679909463449626),(711,517286689366230118061172669833153459150879),(712,126035128862779262621941786),(713,1139543211708727453),(714,15503794342),(719,1008911880251703329),(726,27506087995559712257204246),(731,128658297323616),(732,1121528813870096557),(733,986406529988247702),(738,1053969321029198032),(740,127008761372838),(748,55009703875194923723776014),(754,123158188392481),(755,1139539363686391922),(759,131957100593242),(763,193528878342176),(764,4543710409148386094868209466605594),(767,134154512908402),(768,120410080493710),(769,129207784661162),(779,13724918087124272185396),(780,14905527722240192970804),(781,711652309847171095),(782,139104933027954),(783,136905641074802),(784,98967590625448),(785,139104664330354),(786,139104664068210),(788,131956832157786),(792,1135030266030686301),(793,544759813427198308464242081834),(801,7896044219949998620695),(806,9298167939323516395550),(812,539779337260333621221463228444),(814,37783101264017565484982304),(818,11437526309087280939033),(819,111829918476942290041921591),(820,129204025663563),(822,1035945575596540038),(824,792356585627693820366824071199),(825,14315123789751604543522),(826,2312442300355490579888528234397714),(828,11437499272096421175334),(829,15089887040847405711394),(830,3449143),(831,3514655),(832,3547451),(833,37782916774058281973399612),(834,123616834470152191827386402),(837,4612231017211802427484),(841,3449113),(843,3547417),(844,7932964726946336424000),(846,8043744286519219970071),(847,127008425828554),(848,127558852731046),(851,8855477610053836783760),(852,3547423),(853,115460667252850),(854,14647165183078376472610),(856,8043618185727237677083),(857,217710819360870),(858,9335043403177761505394),(859,3186983),(862,215511796105318),(863,32040223802813787805122570),(869,10551929453568162258958),(870,9530122315),(871,127007150432391),(875,3547447),(876,3383611),(877,3416379),(881,8486488680432690946162),(886,3547457),(887,1085494517749383337),(888,1040451924875460755),(889,1925339),(890,127558852329607),(891,3219811),(893,1693419987324641335),(896,1139531115671011442),(897,3318099),(898,711649014735487006),(900,3187027),(901,37783396492990289057120288),(902,111829881506892948957519927),(903,309520072249192106574746091552),(906,3514711),(908,9298212975316300472413),(909,11843075425293813653526),(911,3514715),(913,1135039612953632910),(914,1121528813870399654),(915,1540278906014588953),(919,9335106470618532126928),(920,1080944184179867760),(922,1116972981198831736),(923,1540278906819895327),(924,1058469622188466321),(929,277331515939561726010775109666),(932,132505581207753),(933,26296202859679909463449614),(934,66196141802114400741752854),(935,76171477306278366437572808),(936,127007553306825),(937,3416435),(938,837768498281513018),(941,810742502202261534),(944,132506923524305),(947,864790096045736000),(948,129207314366606),(952,11806208973589243494429),(954,3416445),(955,10551974491763392094230),(957,9335169526511208620205),(959,139103993348269),(960,94905288935630121780789279),(961,8782716688776668839248514517295126),(963,36574249186331140179812377),(968,708177872841491411418101317646),(974,37781108803955435071840278),(978,1008911879848075288),(979,128658297012282),(983,139104395993248),(989,2535585955985303143781221217329166),(993,8265123232005697019962),(998,1139534415481421978),(1004,129207784300683),(1008,981883686357368922),(1010,7084369466306188484638),(1021,114362498277521),(1027,819735405792378934),(1029,837749804301860922),(1031,864771402066083904),(1037,8634058122825804423309),(1039,1008886590141939808),(1041,9335174029561348718773),(1043,231455318769768),(1045,1085466478122352670),(1046,138553901154417),(1049,1085496717980590253),(1051,1134987379708313724),(1052,9298244509318174744777),(1054,132506252083360),(1056,134705275699360),(1059,9335174030106943537182),(1060,9298140900131283918875),(1062,128658296782878),(1065,1121523315976298665),(1069,1117024664487215319),(1076,1171591),(1081,86446239585456102966550550),(1088,1139531116543623282),(1092,1585335794821455904),(1108,1035945575999668363),(1113,16643981342),(1117,1139547610090717298),(1118,74961702814824861019668632),(1119,131956831895610),(1125,103371201177208933120139334),(1132,1540340479806816278),(1138,8633940996796946661425),(1141,131956832206944),(1147,5131994359914374330721875517505558),(1154,777502511240898437642916806682),(1156,9298240006267967209642),(1158,542278794823679445675146977338),(1160,16108011694),(1161,3383583),(1163,2398346975798534291481),(1164,9150593972441799458873),(1165,10551947470165694996502),(1166,190773388542056),(1168,3449209),(1169,3088705),(1171,596758433233301089616807788576),(1173,1116991675178483832),(1175,1761433),(1176,1139534415481405600),(1177,1139531664017686696),(1178,9187564043223227007144),(1179,4464634536726169583648),(1180,1085494518957334697),(1181,8486484160886587252763),(1182,2892063),(1184,309519467786282299260091490318),(1185,4464580475937112916000),(1186,129207382008018),(1187,124806650757288),(1188,14228701326),(1189,14228791441),(1191,138554170458236),(1192,86441553801713007995387935),(1194,8855301932278463569979),(1195,128658296766492),(1196,9150404784419448447030),(1197,37783211921946417352228890),(1198,128658297274458),(1199,10551947470165694996494),(1200,86441775180659589822799886),(1201,1035951623716290721),(1202,896295497529737232),(1203,8043645190834743615543),(1204,123708346867854),(1205,282280554095039643588122443794),(1206,11437526296992653131814),(1207,990912328974811250),(1210,10551974489564368805902),(1211,8043600154838469697559),(1214,309514328670813196232205615135),(1216,1139543212648366288),(1217,1139547609016713330),(1218,1139543212648317130),(1219,19647258394216945615552526),(1221,1544798451580813362),(1223,129207313866835),(1225,126454441320478),(1226,3514721),(1227,2892097),(1229,9150422813657874776121),(1230,1540278906819895321),(1231,1085496717913841799),(1232,3383643),(1233,8671005662968670716104),(1234,2842939),(1235,2580767),(1236,707150362641645626),(1238,8265136760946588352608),(1239,1040418382992457758),(1240,15101231313),(1241,127008023118026),(1242,1843353),(1244,3383607),(1245,176479737380920),(1246,2629943),(1247,981871590654828571),(1248,2810167),(1249,16926990787607296603275286),(1250,3449175),(1252,3210048738393644548118),(1253,3383639),(1255,2547999),(1256,11437499272096421175318),(1257,1585329197751197713),(1259,132506252296334),(1260,18136064257745605194104854),(1261,1139547610090455154),(1262,136355549855864),(1264,3416411),(1267,118211460276366),(1268,1135030815182258288),(1270,1053941280395296874),(1271,1085494517078286505),(1272,1080990364205138054),(1273,120960977617035),(1274,131957100101662),(1275,8486484121853924925523),(1277,8486340029205837258813),(1278,9150593972440189042721),(1280,9150449851754554531870),(1282,132505111175335),(1285,8486340030308973068315),(1287,1080987069159964814),(1288,16108044462),(1291,127007552815239),(1292,3383667),(1293,3039553),(1294,5050916748228279694518374927663136),(1295,37783211921949166198521888),(1297,118211057139847),(1298,1139547610493157490),(1299,13288718417),(1300,131954281111616),(1302,1139528917520367730),(1306,9298275992726473170974),(1307,1139531116342124698),(1312,11437373169657520111647),(1313,128658297061440),(1315,11843201538727830872090),(1317,16174973137),(1318,1950076232918024206),(1319,9150449853955188408377),(1320,129207314727054),(1321,1035933474257379361),(1322,86441553675610017862246425),(1323,9298023790046486437952),(1324,1666466560019808306),(1325,11806208974138932191257),(1327,1139544862318485724),(1328,9150666030035837517881),(1330,139103053766856),(1331,1139531116342493384),(1333,159),(1334,139100838338653),(1335,94911671576630870917136428),(1337,11585073225236054728730),(1338,138554573111420),(1339,1103499570611110003),(1340,131956428595296),(1343,131957100642400),(1345,8486213926217247629345),(1347,123709890978001),(1348,129207314825370),(1349,1117027412125221016),(1351,37222846487516248754299395634682298512),(1352,1932094823784398922),(1355,1728712),(1359,14430142663),(1361,1810632),(1362,1810641),(1363,8486367044206531452959),(1364,16980517099),(1365,12885426206),(1366,69521130730605173451858054),(1367,136355146301553),(1369,1843415),(1370,76473561092630749182853276),(1371,129207314743450),(1372,127008761045127),(1373,2040033),(1374,71032472414028946530689139),(1376,132506252296390),(1380,123617129618052973334986786),(1382,309521584070553915114050027549),(1383,127008023134231),(1384,129207314809030),(1385,15237528551280588808214),(1387,1116998272919207993),(1388,11437373169657520209951),(1389,12765561280206010277919),(1390,27808651527885493341773846),(1391,157786428899360),(1392,8634085138376321482785),(1393,8154158991850325925910),(1395,10551929440923711389721),(1396,27808651491856696322809878),(1398,309504657042854804172140847118),(1399,16174686353),(1402,129207382007955),(1403,1040455773166362759),(1404,8265123235304366096417),(1405,4464634519132641361952),(1406,129207314808967),(1407,1121528813870252208),(1408,3579060207452397240342),(1409,132505110650929),(1410,931027632500442595833430671385),(1411,1135039612953886928),(1412,193),(1413,3579028655864109285390),(1416,11437526317883373985814),(1417,127008023134358),(1418,12765709902292852490266),(1419,29319845736432572427624479),(1421,1562812850090295378),(1422,1035907086716248113),(1423,96718677800160054364004384),(1425,240188176272882659873069162527),(1426,16926990841650492131721238),(1427,1008911880251736097),(1428,3210102781589172961294),(1429,3579028655864109285398),(1430,3210048751038095417370),(1431,1085494517279613073),(1433,1121530463808970936),(1434,105563720744993),(1438,131957100331066),(1441,13556654151),(1442,4543735157975533664551676160458777),(1443,235851083202582),(1445,127007821275278),(1446,14228734094),(1447,96768433111182),(1448,1139531664151781490),(1449,10551929453568162258970),(1452,309512515282083774287235506190),(1453,15200680102428179562528),(1454,10551803340134145040398),(1455,32947139632030936394186758),(1456,1139540463198052466),(1457,8356976741354039034996823241007136),(1458,9187564045425672847533),(1460,188029843726358),(1462,12765561280205473407007),(1463,15772377289),(1464,131957100380224),(1466,215419400557778545337688121373),(1467,284752505349182113926925770781),(1468,284752505349182113926925770778),(1469,1932107468168159302),(1470,12765664862997775466522),(1471,8892344067805116891281),(1472,9335137963375833579550),(1473,284753715308032908034016804895),(1475,11621840609843316252698),(1476,1450127),(1477,1302671),(1480,1558366973212639306),(1484,1139534964968824946),(1485,1139544860841803964),(1487,11584848044704326213661),(1488,1950089428668399638),(1490,124259109585010),(1493,12802558351145194414111),(1494,123158188458017),(1495,128657491886278),(1497,72846488431799445993488416),(1498,777500097263769101223275757627),(1500,8855419042361449373723),(1501,34759827362673827502284822),(1502,91819019985034),(1503,9298280541963685781712),(1504,188030649032726),(1505,34759827362673827502284825),(1506,9799065630),(1507,309519768837001462063827255318),(1508,8117553798412569755763),(1512,284744042757759830836367278102),(1515,131957100298294),(1516,1135039063265132763),(1520,103674724075314191601696800),(1522,71635385522569407101362208),(1524,86749319824808418597928985),(1526,940931148534666677368243314720),(1527,41209962552544998384327881357835845664),(1529,9335174029561348980936),(1530,5030592236878516465518603496013856),(1531,120960977551387),(1532,16711950536),(1533,10552235715936553009183),(1542,139103053611165),(1551,1085494518957662409),(1555,132506990485703),(1579,1819510327235371014),(1580,29319845686869884500394006),(1595,9298244509318174605513),(1601,2039961),(1610,16711868616),(1612,2040023),(1617,11806479192865622065184),(1620,1139539913106366621),(1625,9335137998015416770772),(1635,5050916748228279694518374927654944),(1636,1135039612953878729),(1638,120410079993883),(1644,127558852821207),(1645,986399382491603098),(1648,139104597410001),(1653,12619041175976788246600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ea2032c88910ed 0x542b7414786f2 0x57e4048879022e 0x57c104cab310ed) (w 0x220c4428855149e 0x133c46e415f90de 0x2b5c58980ef1656 0x10c4525892f08ce)) (q (w 0xb2e0a083d70b8a 0xf5c16584430b89 0x10c45678c588597 0x13ec2e284f308a6) (w 0xbb644d8141111a 0x2b5c583827b14a9 0x149422184b702ca 0xb2c42b889905da))) (q (q (w 0x16c00483d702be 0x89433a415f82e6 0xdcc1da8ad90df6 0x185437686d71242) (w 0x1ccc39685170276 0x194279805901ce 0x202443c82d910ee 0x110c5d740599106)) (q (w 0xde44e58726844b 0x8941e989b50f52 0x293c1eb80590886 0x21bc441888510aa) (w 0x5cc16c805b0012 0x56c140842c84f7 0xebc2ab86ee82b7 0xf442378ba500c2)))) (q (q (q (w 0x7dc419815b07b2 0x56e29c8ab90fb2 0x11bc0308939075d 0x2ae40fb815b1496) (w 0x18629c88330fb2 0x23a446e840f10d9 0x2d6458a891882b7 0x27845b6844902b6)) (q (w 0x1dc203895f0d46 0xb2e0a0842d0852 0x25420adc15b120d 0x50443584490346) (w 0x22242c8872a85db 0xc560a0885f09e6 0xc941c3c103099d 0x56c1b382ed062a))) (q (q (w 0x50416583d305f2 0x226c200888c8597 0x1efa165c2cb10ae 0xe744898379136a) (w 0x26d409242ed920e 0xbb40118103099e 0xbe61e98bae824b 0x27144da87ab0e4e)) (q (w 0x49442b89510d4a 0x5cc16c805b0596 0x240af806104f6 0xb2e18a8864824b) (w 0x40c26783051231 0x5040ad83670596 0x22340818b2a8597 0x10c422182cb10ae))))) (q (q (q (q (w 0x9ec0a08061024a 0x16c004815f05b2 0x18e2004c01302e6 0xa142b48ca31246) (w 0x16e30485e10bba 0x24846518b030c71 0x19443be87790dda 0x18241b3805b0b56)) (q (w 0x3364100833c80b7 0xfbc19c40618b92 0x206446086fb0a5a 0x1ec2092c8cd064a) (w 0x49422189b506f2 0x1d8c22683b506c6 0x1b544dc89950dca 0x14fc03082d915b2))) (q (q (w 0xc942e385491552 0x217415e888b119a 0x1574004887502e6 0x5cc42e832510ea) (w 0x496004888b119a 0xf4c2188b011181 0x27bc14d86ef04de 0x164c5a887e10afa)) (q (w 0x9ac16c869d077a 0x21d40c2804f074e 0x240b9885d1116 0x10c42e2415f824a) (w 0xf5c11288c10a5a 0x2da4112426b87be 0x1a7406688c107ae 0x272c4ca826b05b2)))) (q (q (q (w 0x233c58f86e50dd6 0x5cc42e812502be 0x230c43a888b119a 0xbca004c0091032) (w 0x240c281258172 0x57e49782d88013 0x2c2a03ec1cf00f9 0xa2c356426b80ee)) (q (w 0x16343cd83330d66 0xd8c1b0808b00ee 0x43400985070a3a 0x238c5dc88ff14c2) (w 0x1524433887f1052 0x21da13dc1730012 0xb2e4418a4f0146 0x1aa44af856d1235))) (q (q (w 0xaf4339810b0eb2 0x2c9412b8332862b 0xd8418a83210b16 0x152414780ab06c6) (w 0xb6212bc2bd0282 0x161218ac86b070a 0x22c18a83df144e 0x135c32482570f3e)) (q (w 0x16fc473883110d6 0x9ec16581410026 0xc94011431582e6 0xcf605187948673) (w 0xb6408189d310bd 0x265448d80ef032a 0x1b9437580771226 0xcf414783b50666)))))) (q (q (q (q (q (w 0xcf616581410672 0x65401180ef17a1 0xe14051885e873b 0x22c19c839d05b2) (w 0xb2c0a08315067a 0xc560b9827b0026 0x2324460851f10b9 0x5cc0048315119a)) (q (w 0x239c2df8256862b 0x95e43588831062 0x2b5c19ec2ab1649 0x192412b879f01c2) (w 0x21ac26b8141057a 0x116439b40e19106 0x1b944e58ab305b2 0x64a12bc28f076a))) (q (q (w 0x24409884ed039e 0xb6422c8103079a 0x10b4063840707a6 0x1e2c222808b0426) (w 0x2154527801304ae 0x2460b9831504f6 0xcf2070c33901c1 0x95e01184b7057a)) (q (w 0x95c16c8b790045 0x9ec048814101c2 0x2742048c31502e6 0x1b9455989b90d3a) (w 0x2174464828f076a 0xf4c3c384aa81c3 0x22c063896905b2 0xc9400980e10f26)))) (q (q (q (w 0x24443a88cd10ba 0x2460048173062a 0x1c5404588d9085d 0x137c36a8013080e) (w 0x24640818bab13a2 0xb1422c81730046 0x61401d8af9037e 0x24413e81ad04e2)) (q (w 0x1e2c0ea87a881c3 0x9ee4da843a84af 0x9ec222808b0051 0x116412b81410026) (w 0x6940d48271030a 0x12ac070809104fa 0x24604881a501c2 0x57a070c26b0339))) (q (q (w 0x215c06e87ab070a 0x21bc0a4888b02e6 0x6a604883b882bf 0x1ac2df80351125) (w 0x223404584f30856 0x84c13d4257837e 0x2df4009840704ae 0x6a40118bab042a)) (q (w 0x22540af827d04e2 0x222c0a4886f1132 0x24600481850122 0x46a0afc1030951) (w 0x6540ce852f0016 0xf5a002c08b000a 0x5cc19c400b8122 0x2c0048b3c8237))))) (q (q (q (q (w 0x3bc04982c6832b 0xf7c0028293141e 0x219c46b88ff030a 0x3c16c419d8026) (w 0x2446b8a61033a 0x50400581730122 0xc945eb400f832a 0x674051844a833b)) (q (w 0x5cc004800f155e 0x24c1cf400f8016 0x198c2ca8a8a8353 0x24041008519136a) (w 0xd7c4aa83671386 0x31c16c80e90206 0x219c53080130352 0x5cc0488009000e))) (q (q (w 0x3a600781950282 0x4c2df800511c9 0x31c0ce80770666 0xed2002c141030a) (w 0xd7c372807d11ca 0xa7c48983f111f6 0x25440cf85bf099e 0xb640ce8bd70206)) (q (w 0x3c0748aaf000a 0x2400581950282 0xf5c2f7400582e6 0x160488009000a) (w 0x225400585bf1125 0x160048005001f 0x61446b85bf15c1 0x206c021407d835a)))) (q (q (q (w 0x21c21681d507b2 0x64422282130116 0x1f40c28b350332 0x4c00480050016) (w 0xe5a002c009001e 0x19cc33f8009815a 0xa1c16a831d0dbe 0x5cc165400b8516)) (q (w 0x10c4178400f90fe 0x127a021cabd00ee 0x25c0968217170e 0x5643ed851319b6) (w 0xfdc15e82d90206 0x5cc441886b11b6 0x1f6002840d04a6 0xa743a686a517f5))) (q (q (w 0x21541fb82d90206 0x299404b4087881a 0x4b42c54091842e 0x21b466d82bd064a) (w 0x21b2074c367098a 0x3a6074870b0a2e 0x1b3c0ee84ed14ca 0x103412983f705b2)) (q (w 0x77402184e88323 0xb6407484ed012e 0x21c0c883f70122 0x14206825302e6) (w 0x40c5e3404380fa 0x24416c807d91ba 0x21dc42f891907ee 0x1420682530086))))))) (q (q (q (q (q (q (w 0x114c0e6404382e6 0x53c18184eb00ee 0x40c0ac87db0a26 0x774276869f05b2) (w 0xaf400986cf0e6a 0x1034441886b11b6 0x40c14e4087811e 0x2d741958a6481d3)) (q (w 0x1a2c43685150f8a 0x1aa4074885510ce 0xb6429487330e5a 0x64620684ed0d3e) (w 0x7740cac6cf0025 0x6462068191033b 0x2dd45e389ad0fa1 0x77434f82d90206))) (q (q (w 0x246415e80130d9e 0x21c0c8887710be 0x1420681730086 0x2ae420f81ea8087) (w 0x10c29c815d04c2 0x10e002840d011e 0x2adc218812d01c1 0x21e20689b30976)) (q (w 0x4b45958b431659 0x21c16c81030e9a 0x6140b98857034e 0x142068043111a) (w 0x1b3c17a880e810f 0x14e402f82610c02 0x10c206808f010e 0x2a1c3a84043800a)))) (q (q (q (w 0x10340ce80878a16 0x10a2021c0050086 0x2f22070c3d90882 0x3842898945091a) (w 0x2c9c13e8005081a 0xf5c0c28043037e 0x143c206819c81c3 0x3840c2809b02bb)) (q (w 0x21da021c0050086 0x114c39b409b8a52 0x8c192806081c3 0x2b5c5e389068323) (w 0x11f4077810907ba 0x2bdc0f486f108e6 0x21ac0478c1f0b92 0x15ec2b185e28213))) (q (q (w 0x11b452583d1076e 0x1cd20cec14f146e 0x23c29f819d1572 0x37c62b8170834f) (w 0x1b9409e89b9017a 0x84e15e83b30156 0x85614380310f3d 0x271439480b70a51)) (q (w 0xa441cb86a51226 0x171c10a867b0ce6 0x241c081883111ce 0x856435831d0642) (w 0x85405581390425 0xd9c43588310642 0x69c4838bc7120e 0xb6408181590fb6))))) (q (q (q (q (w 0x21ac00982bd0212 0x14fc2a4888311b6 0x426002804302e6 0x26c31e835f14d9) (w 0x1ba4396876d089a 0xb6408180e90f06 0x14fc04c824d096a 0xdc405b4099811e)) (q (w 0x12d416c81031482 0x1bb436b8995076a 0x39c3b6876b0982 0x221430480830c7a) (w 0x215452780130132 0x14fc43c880910ee 0x424002804302e6 0x67455c88068133))) (q (q (w 0x23c29f83650f8a 0x1ddc00d8b5c8137 0x8fc48981f301be 0xecc26686e5047a) (w 0x46c084401b825e 0x2194081812a81cf 0x17a4675411b91aa 0x5e41348b9f0dfe)) (q (w 0x14a429683ef083a 0x272c49089950c7e 0x1ba4375860b0db2 0x26c1d88afb0dca) (w 0x192426a854910c2 0x26e29f819105b2 0x1cb403b80730a59 0xaf408180e90e96)))) (q (q (q (w 0x64416c809b00e7 0x29dc093409b8a7e 0x14540ce8a370dca 0x2b643e8812d1372) (w 0x217c15e8b770bf2 0x4a093c191030a 0xb6407381270136 0x140b980990322)) (q (w 0x26e021853f0212 0x1ce020807310d9 0x39c039807d10bd 0x2640c882d90136) (w 0x10c0b9853f0212 0x23e42df88fe80fb 0x16fc02b87308133 0x2ae404c83250236))) (q (q (w 0x216c59e8a1105b2 0x14fc0b9807d17ae 0x1f6002808f0086 0x61404dc0b9037d) (w 0x2b840d68a7900fa 0x1f6021818500fa 0x184378869915ad 0x18642b8899011e)) (q (w 0x14a41b58ac90669 0xfac36d872914e6 0x2cb459586a31226 0x40c0978b770eee) (w 0x1ca405e822a81cf 0xf615e8529007a 0x139416484230bc1 0x11b41cb829704da)))))) (q (q (q (q (q (w 0x71c1e8878d00ea 0xc1c0c0817d07d2 0x2b24339803d09da 0x40c047835f06da) (w 0x39418f8327029e 0x203444780e70f92 0x7c1f78144807b 0x14b439b84a5027a)) (q (w 0x140431c8b530d96 0x1d94351872b0e22 0x40c15e82dd0e16 0xf456b401f8c12) (w 0x7c1b788571132 0x1f240ce889b0c12 0x203c03082d901ce 0x215c15e80131572))) (q (q (w 0x14047853f0772 0x2264437888f101a 0x1f444680431126 0x108200fc1850136) (w 0x7c514403d88da 0x7e021807d1126 0x4bc0b4892f0f79 0xe9c4f780a680c3)) (q (w 0x1bb433840758a2a 0x144c29484bb0e66 0x10c4017407d89da 0x1cd40968b2b005f) (w 0xd9c03e8577080a 0x1843ed8075120e 0xf7c2388b1301de 0x23c441818506f6)))) (q (q (q (w 0x2ca2030c86b000a 0x7cc03d870308c6 0x6c27f829103ca 0x2b7c190823d047e) (w 0x67c1e382bb056e 0x4bc1b281590eee 0xf8c4f7401b8206 0x15dc495873500fb)) (q (w 0x22428a8b51074e 0x8544c340bd811e 0x10b4100807708ea 0xf642bd843f0aca) (w 0x241c1b3886b0206 0x8ec09683c681cb 0x176c235828309ce 0xf8c50b85651496))) (q (q (w 0x15dc39a8093041e 0xd9c00980e50a26 0x6c3ed80bd120e 0x171c03082d90206) (w 0x20c447384d5030a 0x21ac02188f91106 0x5cc04c8005011e 0x10c0c289fd11b6)) (q (w 0x7bc2914061803e 0x14542bb89f303da 0xf9403a40e588e2 0x54a03ac37b01ca) (w 0x1e0c2ff87330bee 0x251c12680ef0c4a 0x27bc19280891626 0xdec1ef802308e2))))) (q (q (q (q (w 0x24cc2ff40e5811e 0x114c276860713de 0x128c294863d07a6 0x1c5c399876d094a) (w 0x224081824d0f06 0xe9c0218855149e 0xd52073c185000a 0x1c04440862301b2)) (q (w 0x60a06cca651496 0x129429685290916 0x1c5c399876d0e6e 0x40c0cf824d0f06) (w 0x39c01183250112 0x19241d380e505b2 0x23c0c2804309aa 0xbc0f740e5800a))) (q (q (w 0x3bc096847d1656 0x2a8c5528c76805f 0x11c4589802f080a 0x14a2073c08f06f6) (w 0x2d4a06ac10301aa 0x139c049812d0592 0x1cdc2bb84531016 0x221408b84c10f8e)) (q (w 0x13b40818325011e 0x24c2bb88368213 0xa7c16484c506ce 0x49e081808f16a6) (w 0x20dc0498a4b142d 0x139c1ae847708d6 0x424093812d0aea 0x13b40818325011e)))) (q (q (q (w 0x39c16c80d50026 0x10c0728023064a 0x1400f806102e6 0x1f44077871a81cb) (w 0x11c403a8b1308fe 0x5cc00f8005030a 0xcfa073c0e510ee 0x15dc5a8881f00fa)) (q (w 0xb640cf87d10a2a 0x61404483a701ce 0x21dc002808f003e 0x5cc072891910be) (w 0x3bc30380d280fb 0x34e2388b130c7a 0x1aec103821f0c7d 0x7409e813901be))) (q (q (w 0xb641c18b531482 0x244c4dc892101a6 0xd9c58f86e50dd2 0x217c48c807d11ba) (w 0x15240728877103a 0x1400f806102e6 0x14a4230830a80fb 0x101435084ed0402)) (q (w 0x2c4c077802f00a6 0xdec0118471064a 0x10c5eb40e5811e 0x4260b9807d01cf) (w 0x10c406681290821 0x15c39881a9142e 0x2cf428f882911c6 0x40c06a84ed1422)))))))) (q (q (q (q (q (q (q (w 0x39416c8109064a 0x1840b9808f0086 0x29fc03e8005003e 0x2112030c04300fa) (w 0x6b40c281bf0062 0x18457081ad14f2 0xee4030c1850086 0x2a9413c843480fb)) (q (w 0xbc02984050d42 0xdec1ef8471095a 0x16fc44a8013011e 0x1400f888d00fa) (w 0x14e03080431126 0x2524072c0770bb1 0x13b4532851107b2 0x1d9c31285fe8213))) (q (q (w 0x2cb41e989ef1266 0x22604484e7025a 0x203c5258077142d 0x114c23b846b1652) (w 0x4240444127811e 0x10fc289410990ae 0x1dc3e483d3085a 0x272c0c58777094a)) (q (w 0x14a439987290d52 0x15dc52b412b89da 0x1ca40498529101e 0x4b45a989130592) (w 0x49c084812b09ce 0x225402982d90206 0x21bc00f80130b7e 0x215c44680431126)))) (q (q (q (w 0x14047806100fa 0x16fc0188120803f 0x223400f81bf0026 0x10c0c280611126) (w 0x1ebc420818e803f 0x179c49840538a1a 0xf4413b859480c3 0x1db4582407d83ce)) (q (w 0x3a400986e90f06 0x1d2a084c8830f52 0xaf4095cbbb03ae 0x93456b82ab0212) (w 0x8c23d89b505b2 0x1404784431566 0x4260b9801f0086 0x6ba0a2c043167a))) (q (q (w 0x16fc0e786e511ca 0x274405a83f11372 0x28441928ab916ee 0x51401181030132) (w 0x14c084885b05b2 0x5cc002808f0a7e 0x2f02029c01f0086 0x2b5c155852117c2)) (q (w 0x15dc05380bd05b2 0x76c0118075136a 0x1842f38031074a 0xe9c02180050a1a) (w 0x5cc0c2801f00a6 0x29e0458b4a80eb 0xf642ca8bbd0a61 0x26d42bb8ab309a2))))) (q (q (q (q (w 0x1d41ad80a703b6 0x14340298061074e 0x5cc00f8043030a 0x302029c005011e) (w 0x1db435287a90d2e 0x18f40748103136a 0x20c30482d906ea 0x220c5278885096a)) (q (w 0x8c29f84d51012 0x7c00280530086 0xde43df406182e6 0xc245e389b9120e) (w 0xaf44da8ad70556 0x7c221802300c2 0x39a03ac17300a6 0x2aba041c07502e6))) (q (q (w 0x104205eca61064a 0x40c03080bd178e 0x1d442d82d90106 0x10c02981730a7e) (w 0x7bc0498a1680c3 0x72c2bb84d10382 0xc429981db1566 0x110c41c83a70a16)) (q (w 0x1845eb8031811e 0x10c00f817300a6 0xfc203ac185000a 0x131414f8b3d025e) (w 0x4b407084e68107 0xd9c372829f1396 0x2cf404c8411163e 0x40c05e80830a1e)))) (q (q (q (w 0xc403a8ab305b2 0x140c2805300c2 0x14e0b9801f0086 0xb6456b82ab0255) (w 0xaf42218ab3136a 0x5cc029885710de 0x10c4498a29003e 0x49c044406180a6)) (q (w 0x14341d38a290206 0x2acc16c8893030a 0xc4514407590ae 0x14c449806100ea) (w 0x7c0218005030a 0x64c21d405382e6 0x143c030c199136a 0x7c0298185166a))) (q (q (w 0x1f0c26e4005800a 0x31200fc8750262 0x1e9a029c4f506ca 0xe2203ac0051552) (w 0x98c4324083800a 0x2aa400281730113 0x2f63a482108133 0x50406e80c18f6e)) (q (w 0x12cc2138540818b 0xd4c101850881c3 0x39e4dc86d912da 0x19c074c0ed0301) (w 0x303420a83d100ba 0x17403182b880bb 0x1edc06280e100bb 0x504086835f01ba)))))) (q (q (q (q (q (w 0x15cc1fa86e880c7 0xe6c339803708a2 0x2c8c4b28079015a 0x10bc218844707a6) (w 0x1dc02e80770856 0x1ed446f882101e2 0x3741c280630b86 0xd7c15e8325164a)) (q (w 0xd944ab836306c2 0xde4ae8141021a 0x114202ec4070181 0x1b6433983930dca) (w 0x20841a980ad01e2 0x170c2cc840911be 0x3fc07d803700ba 0x2c9416c836106c6))) (q (q (w 0x5041c280dd021a 0x14041832512ba 0x1d404c82bd1552 0xde55480050b6e) (w 0x10b4239809300d1 0x255c5258a9f146e 0x23c096812f08ca 0x24bc3db405d8026)) (q (w 0x46c16c805d01ba 0xd4a031c089064a 0x19e36d8753020e 0x181c03387650c79) (w 0xd7c4fd85150cc6 0x170c19282bd021a 0x114c08188f680cf 0x282c51b82d90a2a)))) (q (q (q (w 0x170c033812d00ba 0x5cc044832500c6 0xdc0418005030a 0x3c01bcaa900ea) (w 0x50406e80da801f 0xe1416c80a30c52 0x18a40b983ab064a 0x1400789dd11d6)) (q (w 0x128416c400f806e 0x29445118a6707a6 0x15c0d487310606 0xf0a031c40d011e) (w 0x18c18187170d02 0xc9405180570352 0x24440b983ab057a 0x23ac29e89dd117e))) (q (q (w 0x3e01b8005001e 0x10ca031cb5305b1 0x3e0028037001e 0x19ca01bc3a110d5) (w 0x163c3c040678456 0x1b9c36c89a10eea 0x222203ac3670dca 0x127c04cc6df132a)) (q (w 0x241c46681410742 0x333432a40a39106 0x1b9c36c877506a2 0x4b403140c18dca) (w 0x13b40ee84e902da 0x1b6433f87730caa 0xe8443582d50dbe 0x8ec060835d1946))))) (q (q (q (q (w 0x10342d185a90b56 0x241c1b380130146 0x1429e88e71106 0x5cc5f740638b1a) (w 0x202a051c60909e6 0x316047815702da 0x2fd4260898f0945 0x293c42a82d90206)) (q (w 0x243456687c681b7 0x215406d816d018a 0x28c43a840d02e6 0x18c44286090026) (w 0x86c28440a3801e 0x1a044af896d120a 0xd8415e86a90dae 0x2f2062c10d06c6))) (q (q (w 0x3143908b6d080e 0x39c37240bd8b1a 0x36e1928333076a 0x13c427782fb0c7d) (w 0x36c06280bd0eda 0x3741b083630f7e 0x21b415e8325021a 0x23a441a817302ea)) (q (w 0x1446788f31092 0x28c00780630b1a 0xc4419786be817b 0x287c430804d049e) (w 0x1c3c264895b00ea 0x18240a084f30f76 0x153c28d407586ce 0xc9458f81bb0dca)))) (q (q (q (w 0xd9c30488c510ba 0x1405e817300ea 0x28c00780630b1a 0x1314096810c817b) (w 0x7ac23981571512 0xc9403982d902da 0x13b42344073811e 0x1a041a8812d09d2)) (q (w 0x25641b386510efa 0x5cc11d807310da 0x10342d185a90b56 0x18c05180bd0026) (w 0x18e00780050a7a 0x1324039c3a110bd 0x3c46e88db058a 0x28e031801310ee))) (q (q (w 0x3041ae83a11231 0x168c2d485ab0476 0xd9c00980a3081a 0x14f4031887711ba) (w 0x18a2031c00f000a 0x144ee817300ea 0x14f445f8a7517b2 0x18c2c6800f000a)) (q (w 0x4c0dd807280eb 0x2374304856b06ce 0x21dc46d88d311ae 0x3c002806300ea) (w 0x14007894f00c7 0x140318388801f 0x224192804080e7 0x1e9c007807302e6))))))) (q (q (q (q (q (q (w 0xe22007c00500c6 0x241c00280639552 0x1ed2039c00513ba 0xaac4e84075936a) (w 0x28c1d0886c8147 0x2d8c4da88851372 0x171c4da87bf0662 0x1cc55480130886)) (q (w 0x114c3e640a3801e 0x4b40a084a312ba 0x2fa457380f71396 0xb6422b844306f2) (w 0x1e9c55980bd936a 0x28c039800f000a 0x28e00280a3129e 0xe843dc84cb10cd))) (q (q (w 0x10cc3798911136a 0x3742ac83aa8183 0x1d2062c8bf0282 0x18a406280c10b82) (w 0x1405184330de6 0x1ba039c073001e 0xbbc01b406f8a1e 0x220c03980130f7a)) (q (w 0xa6201bc00f136a 0x2acc04b82d90c86 0x1aa43ba864f09da 0x15a431d876d0eca) (w 0x26ec1da828504de 0x19244cd89270b56 0x6144da84430c12 0x1d60398037001e)))) (q (q (q (w 0x1d44da84fd0081 0xde039800f006e 0x110c02d40758106 0x1401b80750f4e) (w 0x1d0a007c073001e 0xe841d540379052 0x10448889dd064a 0x1cc00789dd117e)) (q (w 0x2aa4521400f800a 0x129c007889b000a 0xb6202dc005001e 0x1d2442b83d309c6) (w 0x1dc66d81730922 0x1da420687c908a6 0x4b40a4812f1512 0x1452184a710de))) (q (q (w 0x1345af4073801e 0xd4c58a864f01fe 0x1c7c3b981870312 0x1d5c50c86a90d02) (w 0x1afa026c4f30eb2 0xd4c58a8055064e 0x1b5c34089a10cf2 0xdb41b487330e52)) (q (w 0x14a427982bd062e 0x117402685ed0aa6 0x5cc42b82bd0492 0x21bc447880d09e6) (w 0x13644885c30c12 0x13b436c87730c9d 0x215c15e863306a6 0x168c11d85ab02e6))))) (q (q (q (q (w 0x134445840d0b52 0x1824437853d00e6 0x3c521889900b6 0x1bc3e4404d800a) (w 0x21bc0a4812f133e 0x1ce22c84d280ab 0x226430487530bd6 0x1cc58d84de80eb)) (q (w 0x62403b89d7080e 0x16c30480750d46 0x13444680551132 0x3c00284a71486) (w 0x182441386a480eb 0x1cc48e84de8107 0x62403b89d7080e 0x182403a854b0106))) (q (q (w 0x154448889900b6 0x129c521804d111a 0x256a039c00f000a 0x16a427684c50476) (w 0x267c206809700de 0x110c02a80731116 0x129c521804d111a 0x226402d86490c12)) (q (w 0x1429e800f10de 0x136101896c801f 0x66a02ac3130e01 0x1ce259805b953e) (w 0x3d403b82d90f52 0x61c0c48b5301de 0x21541ed86e51226 0x1ea40b4801480eb)))) (q (q (q (w 0x56441880910f2 0x1502041c9e707a1 0x28e29d8b99153e 0x28a060c1970025) (w 0x1e406440a39552 0x13b42188096818b 0x236a064c5290a5a 0x246c35182b31566)) (q (w 0x19fc0c440db86ce 0x26d4221814681bb 0x110c391874e81c3 0x2c4416f830881cf) (w 0x32c026867281db 0x4ec07680ff015a 0x1514328404d827e 0xa6c3aa40cb8a8e))) (q (q (w 0xe8442a845500da 0x85c13a805481e3 0x4b40788131081a 0x16c43bd83a100ea) (w 0x1e9c45f8883001e 0x13202ac0050026 0x1b541d8831106e6 0x2acc032404d8dd6)) (q (w 0x4742164075932a 0x110c03b87a901e3 0xb6403286cb136a 0x19fc38a899500ea) (w 0x202443c8875009a 0x21ec00983a110aa 0x202a026c883117e 0x2a243b484770126)))))) (q (q (q (q (q (w 0x1e9c096804d011e 0x19f4076404d8026 0x10f43528373019e 0x1960c3829f164a) (w 0x1d648987291111 0x62402dc07700b5 0x19407784b300ea 0x202443c801509e6)) (q (w 0x38200ac2091106 0xb6402c8b531226 0x293c0268855002a 0x22fc43d80130742) (w 0x3c02a88851106 0x181c0e24015800a 0x58c4868059943e 0xf041e2816d098a))) (q (q (w 0x196206808f110a 0xb645a9893d0191 0xb62032c18500ca 0x1dc26280cf8706) (w 0x110c4eb806f0696 0x10340328877133e 0x293c026801510ea 0x15444283a110aa)) (q (w 0x220c45f87a70026 0x560078005030a 0x292c606862314bd 0x13614d82350626) (w 0x156483806313b9 0xd6429b809f0a55 0x12456f86e70e56 0x1f82031c36509ea)))) (q (q (q (w 0x1ac422a806d0536 0x1f12032c1410262 0x28a031c78900c6 0x1062051c005001e) (w 0x13421b40e18542 0x246442e806308aa 0x16c4070858d064a 0x20140628788809b)) (q (w 0x40c07e81010dda 0x2cac58587330a8e 0x2ecc218852d126e 0x217c52383da80c7) (w 0x194070804d00c6 0x3c00a81730b62 0x28c16c80050ef6 0xe541928292809b))) (q (q (w 0x1342db895d0112 0x5cc0c280a305b2 0x4c002800f002a 0x2d840228cb2809b) (w 0x10544b140458b62 0x3cc2998ab31152 0x13405280450886 0x27ea026c00f000a)) (q (w 0x2a7a031c9550b82 0x1dc15a819b145a 0x244c36c8189069e 0xec414f86e501de) (w 0x23b42e8863e80cb 0x6a40b78082818b 0xed406285c1000e 0x244c49086e50e52))))) (q (q (q (q (w 0x1e19289110d4a 0x61c0c480ef00b5 0xd7c0318237000e 0xeac192814100ca) (w 0xb6428f8294800f 0x1540c288eb000e 0x50400283ab001e 0x24841a14007802a)) (q (w 0x2d4c14f86a506be 0x29455982d90206 0xeac0a08325000e 0x1540b9804d0c52) (w 0x292a003c005002a 0x18fc2b485e30966 0x248437283b5050a 0x13619286a51226))) (q (q (w 0x61c03b80ef00e5 0x13442481850f22 0x240400983a110da 0xb62026c8f30b82) (w 0x237401f804d02b6 0x21b419288cf1092 0xfe02a80130742 0xfc4f482ed09a5)) (q (w 0x170448080130742 0x14007800711e6 0xfe0968574800f 0x24410b8c270931) (w 0x13620683490b62 0x18f416984530d55 0x1db42bb8b5111ee 0x67c3c184ed12ae)))) (q (q (q (w 0xc9416c839501aa 0x6140b9808906f6 0xdec05e405b8a76 0x93402d83a10b6e) (w 0x13429d80130ef6 0x1400a8055011e 0x10ca026c00f000e 0x1c002804d0de6)) (q (w 0x16e3718162809b 0x23c0c283c1078a 0x11341c78b5280c7 0x1b5c0b9886d064a) (w 0x32439986ed0d52 0x13141c1886c80cb 0x275c03783a100ee 0xb6403288dd133e))) (q (q (w 0x1034480801300c6 0x134479894f0b82 0x3c0028055000e 0x89c2424007802a) (w 0x3bc37380770336 0x36c159894110d6 0x54003836702e6 0x1952026c8cd001e)) (q (w 0x90412784170e86 0x2ba43ba8321063a 0x1a8c267849d18b2 0xe8443589510206) (w 0x504009804d05b2 0x20c446688db0892 0x5400383670c92 0x2222026c58d0b8e))))))))) (q (q (q (q (q (q (q (q (w 0xc9442e82b30e56 0x153c4a1405586ce 0x1b944dc830b00c7 0x25da032c36706ba) (w 0x21744628065125e 0x1541ae86e70566 0x1cc0b2405586ce 0x133c48b807701de)) (q (w 0xb1442f891916b2 0x1341d080551182 0x54003801306ce 0x1b9a02ac00f000a) (w 0x224032cb1f0566 0xe244ae85b702e6 0xd9c007800500aa 0x96a02ac015000e))) (q (q (w 0x4542348b170836 0xcb442e880509e6 0x1be1b3832f064a 0x230c42e869d0199) (w 0x1be03782331032 0x230442f8919070d 0x163402683a100de 0x171c00a80070026)) (q (w 0x222026c05505b2 0x16dc27981730a2e 0x14026838912ba 0x13600a800706ce) (w 0x21ac0a089170aa1 0x2b5a02ac367119a 0x26d4122406f936a 0x1be0c2806f099e)))) (q (q (q (w 0x1dc3d889cb01e1 0x2c7c1c189b50dca 0x2acc16c806f10ba 0x4c1b383a100aa) (w 0x1342218015000e 0xe8403283aa809b 0x1c009836711d6 0x1344ee8629002a)) (q (w 0x133a02ac00f000a 0xe841d5832502be 0x13431489dd00aa 0x1c00a80050026) (w 0x11dc0498734809b 0x1560478a890ed2 0x23c0c283c100b5 0x195433d80b680b7))) (q (q (w 0x169c65185ab049e 0x1dd44e286e50e52 0x244c190831d0476 0xa7c1e386a30d4a) (w 0x16c16c810316a6 0x15409683a110d6 0xe2446d840d0026 0x1561b388e71062)) (q (w 0x1da201fc03f053d 0x13b402c405b80ee 0x8c4b781f7064a 0x103404783c502da) (w 0x61c096874c80b3 0xc09e835080cb 0xb0c4b586c9049e 0x14403280fd0202))))) (q (q (q (q (w 0x1bb435486811946 0x218440280c90e66 0xcbc192832d1232 0xe206858d06ce) (w 0x1b2c028c12d00b5 0x2654064885f16a6 0xd7437286eb1226 0xe8402c82d90006)) (q (w 0x1c026805506ce 0x4c002800f002a 0xb641ca803e8007 0x2241bd8b1f064a) (w 0xc29d85b702e6 0xd9c002818500aa 0x3c0268015000e 0x9bc5f285dc8007))) (q (q (w 0x25c1a583fb09da 0x1034221899f1582 0x1340038015000a 0x1560018185001e) (w 0x104c16880cf0111 0x23c03b809300d2 0x14ec1c480e70026 0x3c002800300aa)) (q (w 0x5400383670c92 0x26540644003809a 0xeac58f80558dd6 0x1c00a88eb0742) (w 0xc4ee84331222 0x2d4a02cc04d000a 0x2acc16c838300a2 0xeac58f86e51226)))) (q (q (q (w 0x10cc4ee80590742 0xd9c02680031222 0xe0028015000e 0x153429484b10c71) (w 0x2484394831f07d6 0x244c1498b2d1656 0xb644a881030d4a 0x4c1d088570146)) (q (w 0x2264437888f001e 0x52444580051122 0x2232003c0031136 0x3c44d8007008a) (w 0x1b3457440078006 0x1eaa00ac4f3060a 0x3bc07a819b044e 0xb62022c113002a))) (q (q (w 0xe8442b804507e6 0x222c43784f30026 0x1eac2aa8664808b 0x1a9433e89b5165a) (w 0xe8416c885712a2 0x11444680131566 0x224444c886f000e 0xc0a4888b000a)) (q (w 0xc00284a7001e 0x1e00280031486 0xf2433681c5101d 0x1da4206808f07fa) (w 0x252c0b5404580be 0x103410680451496 0xc007805f030a 0x26c2026c007000a)))))) (q (q (q (q (q (w 0x13402f820d008a 0xc0078005030a 0x140018a43000e 0x21455687fa8007) (w 0xa84223808b0176 0x167c0df88eb0026 0x9f40cc8005030a 0x2a0a003c003035a)) (q (w 0x3e0c28aa703aa 0x10ec3dc844516fd 0x75417940458332 0x17040098045030a) (w 0x140c28007001e 0x1952003c003034a 0x129a007c4dd0cd2 0x140018007024a))) (q (q (w 0x9dc1584003830a 0x1e1338aff140a 0x8c42ca8aa30d69 0x28941338aff000e) (w 0xa341da40078af2 0x16fc41240458642 0x8740f082be809b 0xaf44e88139061a)) (q (w 0x2932025c04b003a 0x14a4006873300ee 0xbc20284ed0926 0x11c458980ef011e) (w 0xbe4ca89d2801b 0x144a028c6d702e1 0x9c46a405996de 0x17b4241845e804f)))) (q (q (q (w 0x14440ee405f8be2 0xb645a6816d0b7a 0x19fc0c48b5300ee 0x16a411d83530dbe) (w 0x103429e82bd0b46 0xf441fe83e680cb 0x732037c30314a2 0x1c9a039c45309da)) (q (w 0x220c3d483290b06 0x14f42b8408385b2 0x1da4040808b08ee 0x206047840d1512) (w 0x2442d88c2715a1 0x2ae43984085842e 0x276c11788ba8113 0x1efc20188ce8117))) (q (q (w 0x103404783468123 0x4a043c40d010e 0x1ce400940938502 0x28e3c18012812f) (w 0x4a052c8530025 0xac00940bd965e 0x3160b680128057 0x4a064cab90025)) (q (w 0xd400940cd86ee 0x1c60388012806b 0x4a067c4790025 0xe9400940d58352) (w 0x196032801281b7 0x4a044c0890025 0x29c009407d80fa 0x4e0708012814f))))) (q (q (q (q (w 0x199a070c27d04e1 0x1c3429c40e7946a 0x8044ec40ed8a6a 0x3ce2e087f881e3) (w 0x2c2400180f78fea 0xd8c0a181f281f7 0xd4c16d82050406 0x1b644158679069a)) (q (w 0x1f04372806d1372 0x1fbc0df805307b6 0x1fcc3ef80850026 0xaf42d887e90fe2) (w 0x26142d284070476 0x1fd43fe87e70a7a 0xbf458480031402 0x1062029c0fb0b62))) (q (q (w 0x6dc0df8455054e 0x3f62d887e90fe2 0x1b622a882b00d9 0x26fc27a83650091) (w 0x4c3c2806d0f82 0x1fbc07e83db0dce 0x1fc43f3858d010a 0x14c2d88b090fd2)) (q (w 0x2c2400187fd01f6 0x287c1f080e08027 0x1ffc1b387ef0c9a 0x280402a835c8093) (w 0x2c2400187e90fce 0x20457e815080a7 0x14c0db81bf088e 0xc3f487f1011e)))) (q (q (q (w 0x280411940539612 0x26c3f487f10fde 0x1fe43f387ff00a6 0x4c2e08b090006) (w 0x2c2400182fd0fea 0x6cc296401394d6 0x121c4e582a880a7 0x113428b8afb0dca)) (q (w 0x18c3324055864a 0x1fd455480f280c7 0x26d403187a280db 0x1b944dc8ab3008e) (w 0x1b43ff8367163e 0x1fa43fa87e70026 0xbf458480031402 0x26d457781b880c7))) (q (q (w 0x1fa44c987f9107a 0xc00980630332 0x1222009ca6b1612 0x22ca031c4431716) (w 0x4e0098b090006 0x1b2c096805b0291 0x129a036cb0916a6 0x16c49d40819612)) (q (w 0x16e2c5874b025a 0x1034032851517ed 0x61a032c53d0efe 0x24ec46289f70702) (w 0x11c08187d300ca 0x21617e80131932 0x1f5c03283a902cd 0x40c0ac80850b82))))))) (q (q (q (q (q (q (w 0x326402388bf057a 0x1ed2032c2fd0026 0x32640094085897a 0x7744348b4c8137) (w 0x3ce20685151102 0xa7c276835f0151 0x3cc314893b15ba 0x1f4c15a898308a6)) (q (w 0x22fc009819f00b6 0xc8c15240f38206 0xa7a079c01301e6 0x2a41af86f31772) (w 0x3ee5dc81d08153 0x67c3eb80a90a2a 0xbf40238103117e 0xc8c20540a98026))) (q (q (w 0x11c07985c10152 0x23ac07b80650136 0x196040801305fa 0x2a612e85c1098d) (w 0x1965358b0900ca 0x1b6584806d0fd1 0x19a079ca6b0fcd 0x5c45a9801d03c2)) (q (w 0x2aec00940678d96 0x11a032c06501fb 0x16c1778085810a 0x19400982fd11e6) (w 0x3dc58484a7057a 0x150c11d860280b7 0x1704480836712fa 0xaf429e806500b6)))) (q (q (q (w 0x2c2425388eb117e 0x1974055405b81ee 0x1704314893b09e6 0x20b458484a706ce) (w 0x3dc02d8bd90752 0x19458488eb094e 0x16e53588bf0a7a 0x197412f85cb0295)) (q (w 0x1704479836709e6 0x16c58480a88203 0x16e0098abb14d6 0xbf408180f50109) (w 0xf14571896e810b 0x1dc03940a9881a 0x10343b48a8909d2 0x197434280b680e7))) (q (q (w 0x1b94394831d1946 0x1a94489829f138a 0x11c039812d030e 0x208446f80850152) (w 0x2161b382fd0b82 0x27c406a80c500dd 0x4c047808500ae 0x19453a805b021e)) (q (w 0x2d4c4978046810b 0xacc0ec86a30f72 0x21431481010282 0x23ac0878a7506ce) (w 0xbf403288bf0102 0x2acc037408180b6 0x2161b3898700ee 0x3540f783fd0059))))) (q (q (q (q (w 0x57c0428b1d0032 0x20404b808f17b2 0x43c58484a7117e 0x660328a7500b6) (w 0x185c3288bed006d 0x13dc127867b0ebe 0x3c0658ca309f2 0x8ec4f087750dca)) (q (w 0x244c190831d03c6 0x246c267849d0d46 0x64314814102be 0x129c0878a7506ce) (w 0x18dc2c68b09117e 0x20402d80650026 0x29ac07b400f94d6 0x2c2447584a7035a))) (q (q (w 0x3e0098abb001e 0x665a9812d00e5 0xb941b9807b002d 0x1dd452d858712ea) (w 0x4fc09d86ed0d52 0x14ac62c87330e56 0xaba00bc0f509e6 0x26c02381030de6)) (q (w 0x3c55482fd0fce 0xde19180c2805b 0x233c424845902f5 0x16e15e87ff11e6) (w 0x19644682a31115 0x1ee4a889a70f01 0x169420385ab0d05 0x40c03240818b52)))) (q (q (q (w 0x320c3d840658fd2 0x21615e82ef00f6 0x2641a6823b0101 0x1fc432687ef08b2) (w 0x16c0328367010a 0x2c2404d80470de6 0x14f4554858d05fa 0xb415e8013001e)) (q (w 0x1ea407c82ae805b 0x2e8202dc2fd008e 0x1efc38b832301f2 0x29ac01640918122) (w 0x2e241e782e0805b 0x29ac3b0806f1346 0x270c2aa89c880df 0x320c3df40978206))) (q (q (w 0x23cc42480970646 0x4c584889b0ffe 0x4a04bc2fd008e 0x28406b409b9906) (w 0xc8c00b8889095e 0x1e2c081809b0f52 0x21dc43787e710ea 0x11c584880910f2)) (q (w 0x274091401785fa 0x1ba448986930d96 0x259c52d81ab0dca 0xd9c0818c830f62) (w 0x206446188c10f26 0x1b204dc88b0fde 0x4c64c804700ea 0x1dc00a406d85fa)))))) (q (q (q (q (q (w 0xc8c11940759282 0x320c12280750f46 0xbf464c8a6b00da 0x320c3d9406d8026) (w 0x1b43f882c5168a 0x1bc04b80170136 0x2aa45848a6b0172 0x3c0168c99008e)) (q (w 0x1792009c2fd0026 0x2c2400980178172 0x2f1a007c0fd001e 0x2b62009c32301f2) (w 0x1e72016c3b1137a 0x26d43d1406d8206 0x1d61be87f080df 0xbf4007804314d6))) (q (q (w 0x26e55980979612 0x14644da824511ed 0x2c7a04ec7fd008e 0x2743ff80e71436) (w 0x11c0ae87ef08b2 0x1f0204ec7fd05fa 0x27404389bf092a 0x1ff43f287e70fd2)) (q (w 0x25c584800f0086 0x21e53582fd0136 0x12202cc05915e9 0x2ea024c7fd146a) (w 0x4b4075817f01a2 0x2c401a8c0d0052 0x1643f784590092 0x2c9c3f880330746)))) (q (q (q (w 0x3840cc81bf0b3e 0xbf43fe87e5010e 0x3c02187e90fce 0xd140b040299612) (w 0x1ffc073836707c2 0x146403040358ffa 0x3840ae87ef006a 0x1fa417e87fd0fca)) (q (w 0x10c3f38029166a 0x29ac0438b09001e 0xd64cb80528053 0xf6a029c0410ffd) (w 0x1043ff85b1006a 0x1fa417e87fd0fca 0x6d419b40358fe2 0xf2c0884041809e))) (q (q (w 0xcc0208049029e 0x6fc593807115de 0x1ff43f287f1006a 0xcda019c7e905fa) (w 0x14c0278519019e 0x7c453740358ffa 0x37c35d86c1026e 0x26e436c896d0042)) (q (w 0x43437281350266 0x1f041b2877104fe 0x1ff42a4858d006a 0x22f2010c2bd0fbe) (w 0x6640dc844f017a 0x8401ac9b504fa 0x1f943f387e90066 0x3c02182fd0ffa))))) (q (q (q (q (w 0x8653580291612 0x2c240218a6b048d 0xc2a010c021001e 0x88c3d540299382) (w 0x326464186f3008e 0x1fa401082fd1612 0x326401040339612 0x1d545c187e08083)) (q (w 0x12664180208087 0x11c58482230f51 0x116022810a80a7 0x1d4c37288c31032) (w 0x1b444dc83630282 0xaf44e8802d0b16 0x10c16d804900a6 0x104023810302ce))) (q (q (w 0x18dc2a4858d05fa 0x3c01080a50c92 0x9140e940438efe 0x1fbc64c8c83008e) (w 0xcc37980430fce 0x1e8a021c2fd0042 0xe1402940619906 0x104023804912ce)) (q (w 0x1bcc03082fd1612 0xcc01080430646 0xd5c2cd8b4c8087 0xd7c09880770cc2) (w 0x84016858b0e96 0x14e641805280e3 0xe143e78c0d06fd 0x1c418d86470afe)))) (q (q (q (w 0x18ac02982bd02b2 0x1bcc02080470206 0x8400780330086 0x2e44654407785fa) (w 0x7e43a801f08b2 0x7c15e8a5900e1 0x14d405187210eb2 0x169c20380470206)) (q (w 0x10c02082430b6a 0x1c617e80330de6 0x7c38e89c502a9 0x11642d6401f90ea) (w 0x1c400f8c8312ce 0x16d412185a7080e 0x1bcc02080470206 0x7e17e8b090042))) (q (q (w 0x14e17e80530041 0xd8c1b087530215 0xb436888c31032 0x14c15e89d1023e) (w 0x192431b85490b1a 0xbf402080470206 0x840bb83d30432 0xaf44c54071801e)) (q (w 0x191c30380531196 0x5dc1e980710636 0x1dc00f89470b02 0x840078041008e) (w 0x10c29a803305fa 0x2674030401f8de6 0x3b422c87570e2a 0x1f9c3f78c99008e)))))))) (q (q (q (q (w 0x3c02186f3003e 0x159200fc2fd0042 0x15fc1ec83030126 0x10340ca81dd14ca) (w 0x1eca019c021001e 0x223416280370092 0xcc43b82bd1612 0x338200fc01f0fe2)) (q (w 0x33c4c089350c56 0x7c2bc804f0b62 0x7e535800f0042 0x2c245358c830b3d) (w 0x222a00fc01f0042 0x3c584886f01da 0x8455d801e8067 0xde1b3834c803f))) (q (q (w 0x2c243f3803b0031 0x174c1d9401990ee 0x1ca40a7852b098a 0xec48980730dca) (w 0x2c2443780190fce 0x29ac01d401990ee 0x221443a82590077 0x1634584880910ee)) (q (w 0x10e00f800f0a92 0x92a024c0651135 0x14e3ff88cf1092 0x1863f787df04b1) (w 0x2d4c5dc828900cd 0x19c03087f080cf 0x126c1ae8ca30642 0x19fc33e83450dca)))) (q (w 0xd3436f86dd0db2 0x2c24024805306ce 0x7c00785490b1a 0xbf40238043057a) (w 0x8ec31082db14d6 0x7c0108909014a 0x29c6f3001e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,136352328269855),(2,1117019714067316767),(3,626472924403044519169104150642),(4,7890565455356656166736593024065546),(5,10505725093935134790259932359498963096591505956874),(6,571996912770751058092400836639),(7,129208052826167),(8,1053922586415644778),(9,309519769648685224554079191065),(10,351612753667989165536545333270),(11,132506185105441),(12,2810213797662590388231452839502076674503557175),(13,85315159272417455037011896745006965187313896180146205),(15,1139539910824190007),(16,136355213951031),(17,1490998),(19,128657893703713),(20,1544765462204956694),(21,127558852821161),(22,215421214094086426220741001247),(23,1932106369058725905),(24,2810231495170584115653409639808364786073452658),(25,916146661838887459332689494071),(26,74962293187205756420104225),(27,11585118263981107462186),(28,1139547610627752038),(29,1008911882129981473),(30,66499000712090522343391379),(31,53339715418759613272375470605117677590),(32,129207046193207),(33,581899526353645297332184891447),(34,18582182823835661894283655779390607644306715955634799454208032),(35,14362787926),(36,343041848662228659143485667098133761810464),(37,51509917566327511716495674917269979151),(38,15704399907),(39,139104395567159),(40,130870463116266168224366623),(41,326710122900856339075877851502570409222176),(42,11053877410920335047891000441400446361432643526688),(43,131956093378672),(44,129207314391187),(45,41875225666782609493293474889108742176),(46,5132046387553455106687388921094171),(47,916177787546131378791088799762),(49,132506251952287),(50,304929226118659872957430184508468146659360),(52,1053968766440915078),(53,9298167925029865488417),(54,309511306134885213076501815325),(55,123705661571096),(57,581898012834786701848747442207),(58,614090803299731630316943835166),(61,2535526531840143661293822783258655),(62,16175128788),(63,1282428977981055134433472318025219496625831967),(64,581900129045392941349270601788),(65,614082943879771398753428652087),(66,41376643243618872256968639806085267487),(68,8855477611149120323696),(69,76473745587089785239273586),(70,75264524664630714949877933),(71,1794187),(72,5111707007921105828482542215815218),(74,1121520566727778418),(76,1418702608608747552),(82,136904701657257),(83,15503884433),(85,284745856294081232413839851546),(86,14351814606019314769930),(87,5111707018196643172748769666269206),(88,127007083077774),(89,86749061111011032009195535),(90,72543850833281343355224119),(91,67797768039999964398932169738355474454),(92,1974417),(96,14429634695),(99,127008694263950),(100,15503999111),(102,136905372786833),(105,7626953603620931740164171552456759),(106,131951194398832),(108,76473450407672054086549618),(109,132506654998697),(110,1932061834408574990),(112,704545),(113,9664471073),(114,55011400998170455609442335),(116,66498779238543056822280332),(118,916146661986501892092209881143),(120,50474866843942231130456086),(121,12482723870),(125,338961118836927814845204875627904517799967),(134,299616248522722925113529073690),(135,131951999467550),(139,563003284097794077),(140,2332739578539458082276755456147488),(144,8855301933377975492641),(148,5131994359914743256596150453985312),(164,8043645209524696244251),(166,1008903634921177121),(169,139102986346675),(172,29318849468124207614500886),(183,193528073035808),(184,93695994163116321102151711),(185,183),(198,9335174019114646044786),(199,1139544862251368668),(200,571996610391573586907226447931),(202,15503802503),(206,626470506182447896485069824147),(207,26296534919090934823247901),(208,3200327095783662961285102984577254770002280465),(209,86745039725303814443991066),(216,187),(223,1008911880251637793),(228,1824012830304206920),(236,4868318102953192130084776423186457),(238,1058466873409618054),(244,91819019944070),(250,95117554827398),(253,1747451636638908488),(254,8117400657879807271056),(255,194620672491619),(259,1324114368224616454),(261,136904701657289),(265,10505680474750054669412210551738883693013318754322),(272,16107044894),(274,1085496168158019782),(276,224307486441571),(277,14351832620417824284678),(278,42041886290876859221802490538449584326),(281,37782510941170765541081120),(284,15503515783),(288,170159794802573447013674270624883251871770),(289,15772000427),(290,963870386419859479),(293,284753715308100463677694885914),(296,284758249185828961997027688479),(298,284758249185828964745806757919),(303,37782916774043986778521632),(307,1121528813870252205),(313,4612122900030191558685),(319,284745856257174233466464870422),(342,42041886266112918804089874116831273019),(352,139104395960477),(354,8265123232001669980187),(358,37361029557394780168056576227783341733437218488351),(359,1751918947952836614),(362,6368961373795884011951493940174897),(363,71947000857817277339220382600986361878),(369,7342241038334381260822),(371,7869884441453393921042701894287377),(375,37783174906860529969782809),(379,136904768463029),(380,128657491886151),(391,1135044011470176468),(396,26297162157928486757777430),(430,11806479192865622130720),(444,124528251687765580307496985),(450,34759975013187610776698911),(456,623997044324473749823011897524),(458,8634112154476527411223),(459,963203790936997240536834424849),(460,47524647472957889377966116950988480543),(465,1187983),(470,9335174000970690699378),(479,41210611604507597074152461537741357085),(490,8855491097759551512599),(491,15772475506),(502,1670888794243072032),(504,131957100085276),(520,138554573144188),(528,8117553796213345149082),(537,16108044518),(549,128657893761120),(583,623992510224929416717212721184),(604,309504657079788835163043348512),(607,13873000950870357991480),(610,1135012671697158205),(621,128657960812568),(649,121510733349021),(651,36573585126059736060846112),(659,67706930159792552986853409),(669,15705358563),(671,15705333875),(691,1670871199909281824),(699,990912325082046578),(712,126035128862779262621941786),(713,1139543211708727453),(714,15503794342),(731,128658297323616),(732,1121528813870096557),(733,986406529988247702),(754,123158188392481),(759,131957100593242),(767,134154512908402),(780,14905527722240192970804),(781,711652309847171095),(782,139104933027954),(783,136905641074802),(786,139104664068210),(792,1135030266030686301),(806,9298167939323516395550),(812,539779337260333621221463228444),(814,37783101264017565484982304),(825,14315123789751604543522),(828,11437499272096421175334),(830,3449143),(831,3514655),(832,3547451),(846,8043744286519219970071),(851,8855477610053836783760),(859,3186983),(862,215511796105318),(863,32040223802813787805122570),(869,10551929453568162258958),(876,3383611),(889,1925339),(890,127558852329607),(891,3219811),(898,711649014735487006),(900,3187027),(902,111829881506892948957519927),(906,3514711),(908,9298212975316300472413),(914,1121528813870399654),(915,1540278906014588953),(919,9335106470618532126928),(920,1080944184179867760),(923,1540278906819895327),(937,3416435),(941,810742502202261534),(952,11806208973589243494429),(955,10551974491763392094230),(960,94905288935630121780789279),(978,1008911879848075288),(979,128658297012282),(983,139104395993248),(989,2535585955985303143781221217329166),(1029,837749804301860922),(1031,864771402066083904),(1041,9335174029561348718773),(1052,9298244509318174744777),(1059,9335174030106943537182),(1062,128658296782878),(1081,86446239585456102966550550),(1113,16643981342),(1125,103371201177208933120139334),(1138,8633940996796946661425),(1161,3383583),(1163,2398346975798534291481),(1165,10551947470165694996502),(1168,3449209),(1177,1139531664017686696),(1178,9187564043223227007144),(1181,8486484160886587252763),(1184,309519467786282299260091490318),(1191,138554170458236),(1192,86441553801713007995387935),(1198,128658297274458),(1200,86441775180659589822799886),(1217,1139547609016713330),(1219,19647258394216945615552526),(1226,3514721),(1234,2842939),(1236,707150362641645626),(1239,1040418382992457758),(1242,1843353),(1244,3383607),(1250,3449175),(1253,3383639),(1255,2547999),(1256,11437499272096421175318),(1261,1139547610090455154),(1270,1053941280395296874),(1274,131957100101662),(1280,9150449851754554531870),(1291,127007552815239),(1292,3383667),(1294,5050916748228279694518374927663136),(1298,1139547610493157490),(1312,11437373169657520111647),(1313,128658297061440),(1317,16174973137),(1321,1035933474257379361),(1323,9298023790046486437952),(1333,159),(1337,11585073225236054728730),(1343,131957100642400),(1351,37222846487516248754299395634682298512),(1352,1932094823784398922),(1355,1728712),(1361,1810632),(1362,1810641),(1365,12885426206),(1370,76473561092630749182853276),(1373,2040033),(1385,15237528551280588808214),(1388,11437373169657520209951),(1389,12765561280206010277919),(1398,309504657042854804172140847118),(1404,8265123235304366096417),(1405,4464634519132641361952),(1411,1135039612953886928),(1412,193),(1427,1008911880251736097),(1429,3579028655864109285398),(1433,1121530463808970936),(1438,131957100331066),(1443,235851083202582),(1447,96768433111182),(1448,1139531664151781490),(1449,10551929453568162258970),(1453,15200680102428179562528),(1458,9187564045425672847533),(1464,131957100380224),(1469,1932107468168159302),(1472,9335137963375833579550),(1477,1302671),(1485,1139544860841803964),(1494,123158188458017),(1498,777500097263769101223275757627),(1500,8855419042361449373723),(1503,9298280541963685781712),(1505,34759827362673827502284825),(1506,9799065630),(1507,309519768837001462063827255318),(1520,103674724075314191601696800),(1529,9335174029561348980936),(1532,16711950536),(1542,139103053611165),(1601,2039961),(1610,16711868616),(1612,2040023),(1617,11806479192865622065184),(1635,5050916748228279694518374927654944),(1636,1135039612953878729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1863ff8255119d 0x2dc22d865d0425 0x1ccc3ac82cd0be2 0xb5c18e83210e2e) (w 0x1fbc40c869d005a 0xbf402388c91186 0x159a033c367057a 0x13cc07687f90cba)) (q (w 0x15242c6806700f6 0x14d415e82fd008e 0x1ec460407186ce 0x12403080710fe2) (w 0xaf417e80470b1a 0x14c53580718a6a 0x10c007801f1612 0x1bcc17e8047080e))) (q (q (w 0x13644d2834c80a7 0x5043f4864d06ce 0x1de22c82bd0496 0x9443ab864d1521) (w 0x8ec2d2853501da 0x2be4035845900ee 0x14c53582bd0b1a 0x7c58484070086)) (q (w 0xbf4023800f0de6 0x3264021804680a7 0xda021c2fd0042 0x9443ac87e90d02) (w 0x1c457c845901da 0x10c15e8a6b00c2 0x168c2d385350476 0x2c2464c804700a6)))) (q (q (q (w 0x3c010858d05fa 0xde00f85bd0de6 0x206403382cd0451 0x232446188cf1182) (w 0x16a021c2fd008e 0x3264379801f1906 0x193466340538042 0x7fc03080850fe2)) (q (w 0x2c2402486bd0dee 0x1bcc00f85490b1a 0x8464c80470b8e 0xaf417e800f006e) (w 0x3342f28a6b00a6 0x8401b800f1612 0x16e2798cc6806f 0x1f22030c4bd008d))) (q (q (w 0xaf40398273029e 0x21bc446889b1556 0x6540fa801f1612 0x23c0078037081a) (w 0x6600f801880cf 0x40c0a781590fb9 0x1972035c7ff00e6 0x1ae035825f06ce)) (q (w 0x40c32a82d70ef9 0x234446e87f106ce 0x19c00c82bd00d6 0x774023805709da) (w 0x16ac64c8a6b03ea 0x23c20685a7032a 0x84007858d05fa 0x6601b8243003e))))) (q (q (q (q (w 0x1040238a6b0091 0x7c17e8b0910de 0x46402340498032 0x221443a84f31932) (w 0x163417e880910ee 0x7c010800f0a92 0xe143ff40678032 0xc74021406b919e)) (q (w 0x11c15e807b005a 0x202021c36705fa 0x10c3f7864d08b2 0x90c2a4806b06ce) (w 0x1c417e8047006e 0x104033858d0092 0x2c24007801f0032 0x13cc1f6401994d6))) (q (q (w 0x223444d888b0066 0x320c04840339612 0x3a43184041857a 0x10e663805b0f62) (w 0x2864021870d1181 0x328c05586e5025a 0xcc02083670026 0x11c551853500a6)) (q (w 0x292c046828504ca 0x16e464c843107fe 0x1bcc13385b316ca 0x3c01082fd0032) (w 0x149a00cc037003e 0x29ac0ca8b2700b2 0x103404780191612 0x2c2401d4033801e)))) (q (q (q (w 0x1c8410080508077 0x1fa41d18adb169e 0x13cc22c81bf029a 0x223444d888b14d6) (w 0x38400f8b0910de 0xdc12180330032 0x6f464187a48083 0xb140788b4e8087)) (q (w 0x5343f883a30206 0x90c0708b09037e 0x23741b38a6b0076 0x10401d82bd0086) (w 0xdc00f80211612 0x8455d80330032 0x1d2007c00f07ae 0x6617e8b090006))) (q (q (w 0x7e007847300d1 0x2d4a010c00f0865 0x5c408186cb0096 0x3c5848b708067) (w 0xee5358a00806f 0x2c240028a6b13e9 0x3252002c00f0042 0x112020c53f0416)) (q (w 0xd841b187530dca 0x2b6401686d11372 0x320c3db4043857a 0x209402180458646) (w 0x19242a485bf11c2 0x1402080470c6e 0xbf40108037167a 0x17ba021c00f13ea)))))) (q (q (q (q (q (w 0x30345f94049870a 0x10c46b815907e2 0x14fc10589f507aa 0xaf40028041008e) (w 0x3c0108037167a 0x122025ca6b05fa 0x27d402180b5011e 0x104023853f0192)) (q (w 0x3c0108b3d000a 0x10e535804b05fa 0xc0d68abb14fd 0x10c5358b0913ea) (w 0x123a021c00f006e 0x1c5c3998213016e 0x4416b82cd017e 0x1342df88e111aa))) (q (q (w 0xd9c0168321063a 0x15c0444011857a 0x136c008402d811e 0x17bc047802d0b7e) (w 0xbbc02383d500f6 0x27d400180c90082 0x842a4853f05fa 0x2cf415e80430822)) (q (w 0x29ac584800f16e2 0x235c53581208023 0xa020c0270b7e 0x2c2402089f51576) (w 0x46007801114d6 0x10e584800301e5 0x276c04582eb1045 0x126008800f05fa)))) (q (q (q (w 0x2aaa025c00f1679 0x62028cb090006 0x30340c7401994d6 0x9a029c3a30162) (w 0x88400780190b7e 0x1baa00ccb090006 0x27b2017c3b5005e 0xeb42c0838d0716)) (q (w 0x2394017831b144a 0x2c2402985bf0f32 0x3c024853b0c3a 0x174c595402f8022) (w 0x2d4c48986e50766 0x1edc25e80470206 0xfc40978365122e 0x12c17e802f0b7e))) (q (q (w 0x112c01b8019001e 0x130c053402f801e 0xbc535810e8093 0x14540c7402f8022) (w 0x326407d40538c3a 0x640178a6b0ff2 0x6c3eb40598022 0x12c02c84d500a6)) (q (w 0x11c47a88e31052 0x2c2444a88d71932 0x3c0178a6b0ff2 0x10417e80110032) (w 0x1ffa00dc00f1612 0x3c208402f94d6 0xfc1ae40538036 0x2cc1cb403f86ce))))) (q (q (q (q (w 0x23943cc898705ce 0x2c2447083670092 0x32640238103009a 0xdc01080530b7e) (w 0xbf4007804b0032 0x244c32e8b5a809b 0xbf458483990e32 0x1662df8367001e)) (q (w 0x1343db8323007d 0x11c00d810300b2 0xdc02985bf1932 0xbf4007804b0032) (w 0x6c53589ae8037 0x6e01080110b7e 0x8e450b80490d4d 0x15c04780d50e62))) (q (q (w 0x254427981a28093 0x11c02485ef1772 0x8400c82fd097a 0xdc025805306ce) (w 0x66007801b11ea 0xb401f800d008d 0x1ee419180f503b2 0x12c00882fd0032)) (q (w 0x6c0298021006e 0x3c53f801b0442 0x360078b090082 0x160068abb0009) (w 0xb3c31f83ef03f5 0x121c09a89210252 0x1ba408284ed0a06 0x9fc28b810d15f6)))) (q (q (q (w 0x6743e083650ee2 0x23c0648705017e 0x1fcc3ef8a01000a 0x3c29f8191008e) (w 0x2c2400187fd00a2 0xbe2006c2fd0086 0x2f8409488cb0862 0x11c50080050b26)) (q (w 0x144007853f0322 0x10c58480030ffa 0x3c426800d05fa 0xefc3e08b090006) (w 0x2e40df800d0fde 0xc17e87f1109a 0x10c00780051612 0x2b4c1bc400d94d6))) (q (q (w 0x6444da87a3048a 0x14028884d0886 0x34021800f0a7e 0xc3fe82fd1402) (w 0x6643d740119612 0x29ac00680050022 0x1d6c21880da801b 0xb040278b510252)) (q (w 0x72416d86188023 0x121c2818439156a 0x2654294852d09da 0x1dc457d86eb0c0e) (w 0x1e1400887c106ca 0x1ff43f9884d0172 0xbf43f387f11402 0x2c240018649001e))))))) (q (q (q (q (q (q (w 0x29ac006800500a2 0x460028b09002e 0x18942ff848d00f9 0x1cbc06d875b1266) (w 0xc027884d0886 0x3c008800d1612 0x632006ca6b000a 0x22c17481531932)) (q (w 0x29ac423401193b6 0x6e01980608033 0x18ac33c831b1665 0x2942b089350402) (w 0x862bc804f0a7e 0x3d402384bd0f6d 0xaf417e89d115b2 0x11c02e895c805b))) (q (q (w 0x27c03f818912c2 0x14a429683b5083a 0x26e433f89950dca 0x2c24521802d0daa) (w 0x1e6441288e10f4e 0xe42e180110172 0x14006800f0a76 0x34027801905fa)) (q (w 0x16dc2e18045000a 0x3c5848a430072 0xa43934011801a 0x1ec200cc7a901f2) (w 0x845e186d516f6 0x2e6c64c80470032 0x2ccc1fc831b0676 0xf4c49a862b05ee)))) (q (q (q (w 0x15842af802b0402 0x13c00782fd0a7e 0x66002800d0af2 0x123406c82e30459) (w 0x292c21f8aa50206 0x1c02387e70862 0x21dc05c8c9914d6 0x6430e82fd1612)) (q (w 0x86002800d0022 0x40c59580d90291 0x1c0238431087e 0x2c2444680b91932) (w 0x645358b8105fa 0x18dc002804f0022 0x165454b4007801a 0x290415a82011306))) (q (q (w 0x15e4512831b15b2 0xa617e8c99008e 0x13b420e84e70cb1 0x4b4229848107d6) (w 0x1cdc25285290a5a 0x1c544ca895116a6 0x67c01486d50cfe 0x29ac5c080070206)) (q (w 0xc6c31b804f0c92 0xbf464c8047055a 0x64512800f0042 0x3400280110af2) (w 0x1c55d800c800f 0x320c55d8bac800f 0x1e584800d000e 0xc006ca6b1099))))) (q (q (q (q (w 0x16ea008c00f1612 0x304096808f003e 0x1e040238a7312ba 0x3bc42683950db2) (w 0xd745e38a6b0dca 0x1c4a7836705fa 0x1e9c15e8b091486 0x241734019801e)) (q (w 0x2ac372813d1226 0x209447083671946 0x4f403c80dc8013 0x2416a800b0dbe) (w 0x2647088250f32 0x1b7433f867d0035 0xbf42cb834d0dbe 0x17a005c5c3057a))) (q (q (w 0x1d4c4e287bb094a 0x1a94000801d004a 0x1c241cb82070d46 0x12e2000c6730d6e) (w 0x6e1b3823d050e 0x615e83010001 0x2b4115807915d9 0x273c1cb401d81fe)) (q (w 0x19cc000801d061a 0x1ed43cb800b0036 0x242e1882111be 0xc8c18e82bd06ce) (w 0x2e400c800d0642 0x290c3d38011000a 0x3c003894f1612 0x294a000c00f0b6e)))) (q (q (q (w 0x401385b70b86 0x42000c00f1612 0xc3a000c0011576 0x14ec0038005012a) (w 0x26008800f0002 0xa2c35f80791281 0xadc1a88241049e 0x1c6404c87810282)) (q (w 0x23843cc800912ba 0x1c4a783670b8e 0x45848a430f4e 0x6002800f0172) (w 0x1e041ae82ff1235 0x164404c86e70d46 0x244ae893b09e6 0x253c1b380010b86))) (q (q (w 0x3c52187a7000e 0x2aec2db40019612 0x4400780010013 0x22000c00f001a) (w 0x4405c800101c6 0x1582000c005001e 0x19e410088b3097e 0x1b9437489b91242)) (q (w 0x2c24001800106ba 0xbf401d800f0a7e 0x1c0178b090006 0x10c0288b090006) (w 0x2c2400280170013 0xc003802e8017 0x2f14216400d9612 0x13b402a857707a6)))))) (q (q (q (q (q (w 0x11c218841d07de 0x18fc069852d0a52 0x24844ca87ef0f82 0x1bac11981171372) (w 0x1fc41ae86e50dd2 0xbf450087fd0fe6 0x2c58480030002 0x144021800d06ce)) (q (w 0x2c24002801714d6 0x2c1c2b480828017 0x18c06383d30386 0x1f9c5c58443085a) (w 0xc0008007001e 0x36002800b1612 0xf7c023872700dd 0x1b9411289cb07a6))) (q (q (w 0x1fa43ff835d0062 0x400382fd1402 0x2c5848003000a 0x29ac0068009001e) (w 0x29ac01a87e88013 0x2c240018001000a 0x2c1a001c0090016 0x53c18c84530842)) (q (w 0x7a41e98aa30f92 0x82c139808f0402 0x19439280c90abe 0x226c2bc853f057a) (w 0x11c3f48103111a 0x1bd2004c2fd1932 0x144c2bb400b8472 0x36047880f1992)))) (q (q (q (w 0x11c27980e50029 0x4bc0d040119932 0x131452b87c90eee 0x24008888b001a) (w 0x1fa4446878d0206 0x1c584886f1136 0x11c05c85c7001e 0x15e400582fd1932)) (q (w 0x2600080050006 0x202c187803d160d 0x157c26a808f1352 0x14fc1058aa30af2) (w 0x140018007001e 0x1f9c08180af0002 0x3264023800710ee 0x1b52006c00305fa))) (q (q (w 0x8040818171168e 0x14fc2af83d30e4a 0xf452540118af2 0x1fbc0478705029e) (w 0x443f887ff00b6 0x2c64c8047001a 0x2a8c2bc855f0012 0xc29f8bbf0416)) (q (w 0x3c00280070002 0x141450e400b85fa 0x1444288770f8e 0x1c26280030002) (w 0x40c0ac400d9612 0x4646e87ff0fba 0x560368c830f41 0x1fc43e08505198d))))) (q (q (q (w 0xaf40088013002a 0x11c003800b001a 0x400280031932 0x2a3a005c00905fa) (w 0x7f41c8834103f2 0x4003800505fa 0x4658481df0006 0x2ed40b788730fe1)) (q (w 0x1bac48986d9132a 0x131400683b10dca 0x2ccc30d831b0022 0x124c2618497091a) (w 0x2c5df8a4b0c3e 0x326405c80470012 0x3c00382fd1612 0x29ac00080050006))) (q (w 0x1458480168013 0x20e45fc40098012 0x1c00080030012 0x5cc011800f000a) (w 0x362 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h23 h55 h59 h61 h95 h97 h102 h103 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3981 u23 23),(R u1 Z9 1),(R u1 Z9 1)⟩,Z917,(R u98 Z1837 98),(R Z2962 u123 123)⟩,⟨⟨(R u103 Z330 103),Z4062,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u95 Z1172 95),(R u34 Z2122 34),Z3339⟩,⟨⟨Z530,Z4164,Z530,Z530⟩,Z1349,Z2343,Z3651⟩,⟨Z722,Z1538,Z2682,Z3895⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4005,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z981 18),(R u103 Z1985 103),Z2995⟩,⟨⟨Z372,Z4085,Z372,Z372⟩,Z1218,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3460⟩,⟨(R Z588 u44 44),Z1399,(R Z2380 u102 102),Z3741⟩,⟨Z781,(R u127 (R u95 Z1597 95) 127),Z2745,Z3918⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4023 u23 23),(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1046 u23 23),(R u103 Z2044 103),(R u108 Z3111 108)⟩,⟨⟨(R u1 Z411 1),Z4124,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1256,(R u108 Z2262 108),Z3524⟩,⟨Z634,Z1441,(R u34 (R u18 Z2551 18) 34),Z3810⟩,⟨Z807,(R u34 (R u1 Z1666 1) 34),(R u63 (R u55 Z2811 55) 63),Z3940⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4042,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1109 82),Z2088,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z483 u2 2),Z4143,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1296 18),Z2320,Z3596⟩,⟨Z664,Z1501,(R (R Z2642 u119 119) u123 123),Z3854⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z1790 103),(R (R Z2909 u119 119) u128 128),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3985,(R u65 Z26 65),(R u65 Z26 65)⟩,Z950,Z1872,Z2966⟩,⟨⟨(R u103 Z335 103),Z4068,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1197,(R u34 Z2135 34),Z3385⟩,⟨Z542,(R (R Z1364 u31 31) u59 59),Z2355,Z3697⟩,⟨(R (R Z748 u31 31) u47 47),Z1542,(R Z2697 u114 114),Z3901⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4009,(R u65 Z126 65),(R u65 Z126 65)⟩,Z995,(R (R (R u103 Z2005 103) u111 111) u119 119),Z3003⟩,⟨⟨Z387,Z4097,Z387,Z387⟩,Z1225,(R u108 Z2198 108),Z3467⟩,⟨(R u108 Z611 108),Z1404,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3758⟩,⟨Z785,Z1606,(R (R Z2752 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4028 u23 23),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1065,Z2054,Z3177⟩,⟨⟨(R u1 Z421 1),Z4129,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1268,(R u108 Z2268 108),Z3559⟩,⟨Z645,Z1452,Z2594,Z3818⟩,⟨Z815,(R u34 Z1719 34),(R u55 Z2860 55),Z3946⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4047,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1119 82),Z2094,(R Z3229 u128 128)⟩,⟨⟨Z492,Z4151,Z492,Z492⟩,(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),Z3616⟩,⟨Z690,Z1507,Z2647,Z3861⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,Z2922,Z3966⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3989,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z963,(R u103 Z1894 103),Z2972⟩,⟨⟨(R u103 Z344 103),Z4073,(R u103 Z344 103),(R u103 Z344 103)⟩,(R Z1205 u23 23),(R u98 Z2151 98),Z3432⟩,⟨Z551,(R u95 Z1372 95),Z2361,Z3718⟩,⟨(R u95 Z758 95),Z1548,(R u55 Z2703 55),Z3907⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4013,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1007 82),Z2011,(R Z3015 u114 114)⟩,⟨⟨Z399,Z4115,Z399,Z399⟩,Z1229,(R u108 Z2252 108),Z3493⟩,⟨Z622,Z1413,(R u108 Z2479 108),Z3763⟩,⟨Z789,(R (R Z1629 u31 31) u64 64),Z2781,Z3930⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4032 u23 23),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1081 18),(R Z2063 u102 102),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4133,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1280,(R u108 Z2273 108),Z3574⟩,⟨Z652,(R (R Z1471 u31 31) u61 61),(R u55 Z2606 55),Z3833⟩,⟨Z819,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),(R u55 Z2866 55),Z3952⟩⟩,⟨⟨⟨Z275,Z4051,Z275,Z275⟩,Z1156,Z2102,Z3321⟩,⟨⟨Z513,Z4156,Z513,Z513⟩,(R u82 Z1325 82),Z2331,Z3632⟩,⟨Z705,Z1513,Z2664,Z3868⟩,⟨(R u18 Z890 18),(R u34 Z1812 34),(R (R Z2938 u59 59) u61 61),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3997,(R u1 Z92 1),(R u1 Z92 1)⟩,Z970,(R u34 Z1910 34),Z2990⟩,⟨⟨Z353,Z4077,Z353,Z353⟩,Z1214,(R u98 Z2160 98),Z3445⟩,⟨Z558,(R Z1391 u123 123),Z2371,Z3733⟩,⟨Z777,(R u127 (R u95 Z1589 95) 127),(R u55 Z2716 55),Z3913⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4017 u23 23),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1021,Z2029,(R (R (R Z3092 u44 44) u59 59) u64 64)⟩,⟨⟨Z403,Z4120,Z403,Z403⟩,Z1242,(R u108 Z2257 108),Z3500⟩,⟨Z630,Z1433,Z2525,Z3773⟩,⟨Z794,(R u95 Z1635 95),(R (R Z2802 u102 102) u114 114),Z3936⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4036,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1088 18),Z2076,Z3221⟩,⟨⟨(R u65 Z449 65),Z4138,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1287,(R (R Z2297 u47 47) u61 61),Z3589⟩,⟨Z657,(R u95 Z1484 95),Z2624,Z3841⟩,⟨Z823,(R u103 Z1778 103),Z2901,Z3958⟩⟩,⟨⟨⟨Z302,Z4057,Z302,Z302⟩,Z1161,(R Z2112 u97 97),Z3327⟩,⟨⟨Z522,Z4160,Z522,Z522⟩,(R u82 Z1334 82),Z2337,Z3639⟩,⟨Z718,Z1530,Z2678,Z3876⟩,⟨(R u82 Z906 82),(R u108 (R u98 Z1827 98) 108),Z2958,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3982 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z926,(R u108 (R u98 Z1839 98) 108),(R Z2963 u125 125)⟩,⟨⟨Z331,Z4063,Z331,Z331⟩,(R Z1178 u119 119),(R u34 Z2125 34),Z3341⟩,⟨⟨Z531,Z4165,Z531,Z531⟩,Z1355,Z2344,Z3654⟩,⟨Z723,Z1539,Z2690,Z3896⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4006,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z982 18),(R u103 Z1988 103),Z2997⟩,⟨⟨Z378,Z4091,Z378,Z378⟩,Z1222,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3462⟩,⟨(R Z590 u44 44),Z1400,(R Z2381 u102 102),Z3745⟩,⟨Z782,(R u127 (R u95 Z1598 95) 127),(R (R Z2747 u119 119) u125 125),Z3919⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4024 u23 23),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1053,(R u103 Z2045 103),Z3112⟩,⟨⟨(R u1 Z414 1),Z4125,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1259,(R u108 Z2265 108),Z3525⟩,⟨Z637,Z1443,(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨Z810,(R u34 (R u1 Z1668 1) 34),(R u63 (R u55 Z2817 55) 63),(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4044,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1113 82),Z2089,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z484 u2 2),Z4145,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1297 18),(R (R Z2323 u111 111) u125 125),Z3613⟩,⟨Z665,Z1502,(R Z2643 u119 119),Z3858⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1791 103),(R (R Z2910 u119 119) u128 128),(R Z3963 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3986,(R u65 Z28 65),(R u65 Z28 65)⟩,Z952,(R Z1875 u39 39),Z2968⟩,⟨⟨(R u103 Z336 103),Z4069,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1199,(R u34 Z2137 34),Z3399⟩,⟨Z543,(R (R Z1366 u31 31) u59 59),Z2356,Z3704⟩,⟨(R (R Z749 u31 31) u47 47),Z1545,(R Z2699 u114 114),Z3902⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4010,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z997 82),(R (R (R u103 Z2008 103) u111 111) u119 119),Z3004⟩,⟨⟨Z388,Z4099,Z388,Z388⟩,Z1226,(R u108 Z2205 108),Z3488⟩,⟨Z612,Z1406,(R (R Z2459 u47 47) u64 64),Z3759⟩,⟨Z786,Z1617,Z2753,Z3925⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4029 u23 23),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1070,Z2055,Z3194⟩,⟨⟨(R u1 Z423 1),Z4130,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1271,(R u108 Z2269 108),Z3560⟩,⟨Z648,Z1453,(R u55 Z2595 55),Z3820⟩,⟨Z816,(R u34 Z1720 34),(R u55 Z2862 55),Z3947⟩⟩,⟨⟨⟨Z244,Z4048,Z244,Z244⟩,(R u82 Z1120 82),Z2096,Z3317⟩,⟨⟨Z497,Z4153,Z497,Z497⟩,(R u82 Z1319 82),(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨Z694,Z1508,Z2652,Z3863⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1800 34),(R (R Z2933 u59 59) u61 61),Z3967⟩⟩⟩,⟨⟨⟨⟨Z88,Z3991,Z88,Z88⟩,Z964,Z1898,Z2977⟩,⟨⟨(R u103 Z345 103),Z4074,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1210,(R u108 (R u98 Z2154 98) 108),Z3434⟩,⟨Z554,(R u95 Z1378 95),Z2362,Z3719⟩,⟨(R u95 Z764 95),(R u127 (R u95 Z1583 95) 127),(R u55 Z2704 55),Z3908⟩⟩,⟨⟨⟨Z139,Z4014,Z139,Z139⟩,(R u82 Z1008 82),Z2025,(R Z3016 u114 114)⟩,⟨⟨Z400,Z4116,Z400,Z400⟩,Z1234,(R u108 Z2253 108),Z3495⟩,⟨Z624,Z1424,(R (R Z2485 u111 111) u128 128),Z3764⟩,⟨Z791,(R (R Z1630 u31 31) u64 64),Z2783,Z3931⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4033 u23 23),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1082 18),Z2064,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4135,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1282,(R u108 Z2275 108),Z3575⟩,⟨Z653,(R (R Z1473 u31 31) u61 61),(R u55 Z2607 55),Z3835⟩,⟨Z820,Z1746,(R u55 Z2869 55),Z3955⟩⟩,⟨⟨⟨Z287,Z4054,Z287,Z287⟩,(R u95 Z1157 95),Z2103,Z3323⟩,⟨⟨Z517,Z4157,Z517,Z517⟩,(R u82 Z1328 82),Z2332,Z3633⟩,⟨Z711,Z1515,Z2667,Z3873⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1815 34),Z2946,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3998,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z971 18),(R u34 Z1911 34),Z2991⟩,⟨⟨Z354,Z4078,Z354,Z354⟩,Z1215,(R u98 Z2163 98),Z3452⟩,⟨Z559,Z1394,Z2374,Z3735⟩,⟨Z778,(R u127 (R u95 Z1592 95) 127),Z2732,Z3914⟩⟩,⟨⟨⟨Z172,(R Z4018 u23 23),Z172,Z172⟩,Z1023,Z2031,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z404,Z4121,Z404,Z404⟩,Z1247,(R u108 Z2258 108),Z3505⟩,⟨Z631,Z1436,(R (R Z2537 u97 97) u114 114),Z3774⟩,⟨Z795,(R u95 Z1637 95),(R (R Z2804 u102 102) u114 114),Z3937⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4039,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1089 18),Z2080,Z3222⟩,⟨⟨(R u65 Z450 65),Z4139,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,(R (R Z2299 u47 47) u61 61),Z3591⟩,⟨Z658,(R u95 Z1485 95),Z2630,Z3847⟩,⟨Z824,(R u103 Z1779 103),Z2904,Z3959⟩⟩,⟨⟨⟨Z305,Z4059,Z305,Z305⟩,(R u95 Z1163 95),(R Z2114 u97 97),Z3328⟩,⟨⟨Z524,Z4161,Z524,Z524⟩,Z1337,Z2339,Z3641⟩,⟨Z719,Z1533,Z2679,Z3878⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3983,(R u65 Z24 65),(R u65 Z24 65)⟩,Z937,(R u108 (R u98 Z1840 98) 108),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z332,Z4064,Z332,Z332⟩,Z1182,(R u34 Z2126 34),Z3359⟩,⟨⟨Z532,Z4166,Z532,Z532⟩,(R Z1362 u31 31),Z2345,Z3666⟩,⟨Z724,Z1540,Z2691,Z3897⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4007,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z983 18),(R u103 Z1991 103),Z2998⟩,⟨⟨Z380,Z4093,Z380,Z380⟩,Z1223,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3463⟩,⟨(R u108 Z604 108),Z1401,Z2435,Z3746⟩,⟨Z783,(R u127 (R u95 Z1599 95) 127),(R (R Z2748 u119 119) u125 125),(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z194,(R Z4025 u23 23),Z194,Z194⟩,Z1059,(R u103 Z2046 103),(R u108 Z3113 108)⟩,⟨⟨(R u1 Z417 1),Z4127,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1260,(R u108 Z2266 108),Z3546⟩,⟨Z638,Z1445,(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨Z813,(R u34 (R u1 Z1669 1) 34),(R u55 (R (R Z2829 u23 23) u39 39) 55),Z3944⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4045,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1114 82),Z2091,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z486,Z4147,Z486,Z486⟩,(R u18 Z1303 18),(R Z2324 u111 111),Z3614⟩,⟨Z670,Z1503,(R (R Z2645 u119 119) u123 123),Z3859⟩,⟨(R u18 (R u1 Z838 1) 18),Z1792,(R Z2911 u128 128),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3987,(R u65 Z29 65),(R u65 Z29 65)⟩,Z961,(R u103 Z1892 103),Z2969⟩,⟨⟨(R u103 Z341 103),Z4070,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1200,(R u108 (R u98 Z2145 98) 108),Z3412⟩,⟨Z547,(R (R Z1367 u31 31) u59 59),Z2358,Z3706⟩,⟨(R (R Z750 u31 31) u47 47),Z1546,Z2700,Z3903⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4011,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z998 82),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3010⟩,⟨⟨Z393,Z4101,Z393,Z393⟩,Z1227,(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨Z618,Z1407,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3760⟩,⟨Z787,(R Z1627 u31 31),Z2773,Z3926⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4030 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1074,Z2056,Z3196⟩,⟨⟨(R u1 Z424 1),Z4131,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1274,(R u108 Z2270 108),Z3561⟩,⟨Z650,(R (R Z1469 u31 31) u61 61),(R u55 Z2600 55),Z3821⟩,⟨Z817,(R u34 (R Z1729 u2 2) 34),(R u55 Z2863 55),Z3950⟩⟩,⟨⟨⟨Z247,Z4049,Z247,Z247⟩,(R u82 Z1121 82),Z2097,Z3318⟩,⟨⟨Z498,Z4154,Z498,Z498⟩,(R u82 Z1322 82),Z2329,Z3619⟩,⟨Z695,Z1509,Z2655,Z3864⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),(R (R Z2934 u59 59) u61 61),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3995,(R u1 Z89 1),(R u1 Z89 1)⟩,Z966,(R (R Z1903 u97 97) u102 102),Z2978⟩,⟨⟨(R u103 Z346 103),Z4075,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1211,(R u108 (R u98 Z2157 98) 108),Z3437⟩,⟨Z556,(R u95 Z1379 95),Z2365,Z3722⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1586 95) 127),(R u55 Z2712 55),Z3909⟩⟩,⟨⟨⟨Z159,Z4015,Z159,Z159⟩,(R u82 Z1009 82),Z2026,(R Z3017 u114 114)⟩,⟨⟨Z401,Z4118,Z401,Z401⟩,Z1235,(R u108 Z2254 108),Z3496⟩,⟨Z626,Z1429,Z2488,Z3765⟩,⟨Z792,(R (R Z1631 u31 31) u64 64),Z2788,Z3934⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4034,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1083 18),Z2067,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4136,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1283,Z2276,Z3578⟩,⟨Z654,(R u95 Z1474 95),(R u55 Z2613 55),Z3837⟩,⟨Z821,(R Z1769 u39 39),Z2897,Z3956⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),Z4055,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,Z1158,Z2106,Z3324⟩,⟨⟨Z518,Z4158,Z518,Z518⟩,(R u82 Z1329 82),Z2333,Z3635⟩,⟨Z714,Z1516,Z2668,Z3874⟩,⟨(R u82 Z902 82),(R Z1824 u44 44),Z2947,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3999,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z972 18),(R u34 Z1916 34),Z2992⟩,⟨⟨Z360,Z4081,Z360,Z360⟩,Z1216,Z2170,Z3456⟩,⟨Z564,Z1395,(R Z2376 u102 102),Z3737⟩,⟨Z779,(R u127 (R u95 Z1594 95) 127),Z2733,Z3915⟩⟩,⟨⟨⟨Z184,(R Z4019 u23 23),Z184,Z184⟩,Z1032,(R u103 Z2042 103),(R (R (R Z3094 u44 44) u59 59) u64 64)⟩,⟨⟨Z405,Z4122,Z405,Z405⟩,Z1248,(R u108 Z2259 108),Z3510⟩,⟨Z632,Z1437,(R (R Z2538 u97 97) u114 114),Z3793⟩,⟨Z796,(R Z1658 u128 128),(R (R Z2805 u102 102) u114 114),Z3938⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4040,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1094 18),Z2083,Z3223⟩,⟨⟨(R u65 Z452 65),Z4140,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1290 18),(R (R Z2300 u47 47) u61 61),Z3593⟩,⟨Z659,(R u95 Z1487 95),Z2636,Z3848⟩,⟨Z827,Z1780,(R (R Z2906 u119 119) u128 128),Z3960⟩⟩,⟨⟨⟨(R (R Z323 u23 23) u39 39),Z4060,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,(R u95 Z1166 95),(R Z2115 u97 97),Z3333⟩,⟨⟨Z525,Z4162,Z525,Z525⟩,Z1341,Z2341,Z3642⟩,⟨Z720,Z1535,Z2680,Z3879⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),(R (R Z2960 u123 123) u125 125),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z940 u23 23),Z1852,Z2965⟩,⟨⟨(R u103 Z333 103),Z4065,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1196,(R u34 Z2134 34),Z3384⟩,⟨⟨Z539,Z4167,Z539,Z539⟩,(R (R Z1363 u31 31) u59 59),Z2354,Z3670⟩,⟨(R (R Z747 u31 31) u47 47),Z1541,Z2692,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4008,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z985 18),(R u103 Z1997 103),Z3001⟩,⟨⟨Z383,Z4095,Z383,Z383⟩,Z1224,(R (R Z2196 u47 47) u59 59),Z3465⟩,⟨Z605,Z1403,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3756⟩,⟨Z784,(R u95 Z1600 95),(R (R Z2750 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4026 u23 23),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1064,(R u103 Z2047 103),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4128,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1265,(R u108 Z2267 108),Z3553⟩,⟨Z643,Z1447,(R u34 (R u18 Z2561 18) 34),Z3817⟩,⟨Z814,(R u34 Z1714 34),Z2859,Z3945⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4046,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),Z2093,(R Z3228 u125 125)⟩,⟨⟨Z489,Z4149,Z489,Z489⟩,(R u18 Z1305 18),(R (R Z2325 u111 111) u125 125),Z3615⟩,⟨Z671,Z1504,(R (R Z2646 u119 119) u123 123),Z3860⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1796 u97 97),Z2912,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3988,(R u65 Z31 65),(R u65 Z31 65)⟩,Z962,(R u103 Z1893 103),Z2971⟩,⟨⟨(R u103 Z342 103),Z4071,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1202,(R u98 Z2148 98),Z3417⟩,⟨Z548,(R u95 Z1368 95),Z2359,Z3716⟩,⟨(R u95 Z753 95),Z1547,(R u55 Z2701 55),Z3904⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4012,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1000 82),(R (R (R u103 Z2010 103) u111 111) u119 119),(R Z3013 u114 114)⟩,⟨⟨Z395,Z4114,Z395,Z395⟩,Z1228,(R u108 Z2250 108),Z3491⟩,⟨Z621,Z1412,(R (R Z2461 u44 44) u64 64),Z3762⟩,⟨Z788,(R (R Z1628 u31 31) u64 64),Z2776,Z3929⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4031 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1077 18),Z2057,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4132,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1277,(R u108 Z2271 108),Z3572⟩,⟨Z651,(R (R Z1470 u31 31) u61 61),(R u55 Z2601 55),Z3823⟩,⟨Z818,(R u98 Z1736 98),(R u55 Z2865 55),Z3951⟩⟩,⟨⟨⟨Z262,Z4050,Z262,Z262⟩,Z1126,Z2100,Z3319⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,(R u82 Z1323 82),Z2330,Z3620⟩,⟨Z700,Z1510,Z2656,Z3866⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1811 34),(R (R Z2935 u59 59) u61 61),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3996,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,(R u34 Z1906 34),Z2989⟩,⟨⟨Z347,Z4076,Z347,Z347⟩,Z1212,(R u108 (R u98 Z2158 98) 108),Z3439⟩,⟨Z557,(R u95 Z1384 95),Z2367,Z3724⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1588 95) 127),(R u55 Z2713 55),Z3912⟩⟩,⟨⟨⟨Z160,Z4016,Z160,Z160⟩,(R u82 Z1011 82),Z2028,Z3071⟩,⟨⟨Z402,Z4119,Z402,Z402⟩,Z1236,(R u108 Z2256 108),Z3498⟩,⟨Z628,Z1432,Z2511,Z3767⟩,⟨Z793,(R u95 Z1633 95),Z2794,Z3935⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4035,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1087 18),Z2070,Z3220⟩,⟨⟨(R u65 Z447 65),Z4137,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1286,Z2283,Z3579⟩,⟨Z656,(R u95 Z1476 95),Z2623,Z3840⟩,⟨Z822,(R u103 Z1777 103),Z2898,Z3957⟩⟩,⟨⟨⟨Z300,Z4056,Z300,Z300⟩,(R u95 Z1160 95),Z2109,Z3325⟩,⟨⟨Z519,Z4159,Z519,Z519⟩,(R u82 Z1332 82),Z2335,Z3637⟩,⟨Z717,Z1529,Z2670,Z3875⟩,⟨(R u82 Z903 82),(R u98 Z1826 98),Z2948,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4000,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z974 18),(R u34 Z1917 34),Z2994⟩,⟨⟨Z363,Z4083,Z363,Z363⟩,Z1217,Z2185,Z3458⟩,⟨Z565,Z1398,(R Z2377 u102 102),Z3739⟩,⟨Z780,(R u127 (R u95 Z1595 95) 127),Z2736,Z3916⟩⟩,⟨⟨⟨Z185,(R Z4020 u23 23),Z185,Z185⟩,Z1043,(R u103 Z2043 103),(R (R (R Z3096 u44 44) u59 59) u64 64)⟩,⟨⟨Z406,Z4123,Z406,Z406⟩,Z1251,(R u108 Z2261 108),Z3521⟩,⟨Z633,Z1438,(R (R Z2539 u97 97) u114 114),Z3794⟩,⟨Z797,(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2808 55) 63),Z3939⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4041,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1107 82),Z2086,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z455,Z4141,Z455,Z455⟩,(R u18 Z1293 18),(R (R Z2302 u47 47) u61 61),Z3595⟩,⟨Z663,Z1500,(R (R Z2641 u119 119) u123 123),Z3849⟩,⟨Z828,(R u103 Z1789 103),(R (R Z2907 u119 119) u128 128),Z3961⟩⟩,⟨⟨⟨Z328,Z4061,Z328,Z328⟩,(R u95 Z1169 95),Z2117,Z3337⟩,⟨⟨Z529,Z4163,Z529,Z529⟩,Z1344,Z2342,Z3644⟩,⟨Z721,Z1536,Z2681,Z3881⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u108 (R u98 Z1836 98) 108),(R (R Z2961 u123 123) u125 125),Z3980⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
