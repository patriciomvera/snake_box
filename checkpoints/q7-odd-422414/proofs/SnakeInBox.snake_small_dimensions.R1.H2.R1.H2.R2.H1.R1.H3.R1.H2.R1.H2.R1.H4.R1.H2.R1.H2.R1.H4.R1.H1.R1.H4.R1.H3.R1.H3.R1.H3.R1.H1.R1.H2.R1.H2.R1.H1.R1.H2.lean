import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2517182 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 15435874405) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 97318524510375) (lf 6107603027) (lf 3195173)) (node (lf 30238650327047) (lf 101167352037526) (lf 8265118743802991411352) (lf 3162467)) (node (lf 8117414157133615939732) (lf 139100905971869) (lf 958565) (lf 95667980976156)) (node (lf 56628540153895) (lf 13893214411) (lf 203416228479026) (lf 128655075131446))) (node (node (node (lf 1663147) (lf 138554169589866) (lf 1663147) (lf 1663147)) (lf 62126769446953) (lf 14832804051) (lf 3359031)) (node (lf 84122774184073) (lf 106115288719541) (lf 68725987057755) (lf 3375481)) (node (lf 53328528793629) (lf 12953526449) (lf 1908841) (lf 102265185058846)) (node (lf 89464347826477860678582280) (lf 7315496973) (lf 1693419988130267224) (lf 12885450816))) (node (node (lf 1187857) (lf 3959857203) (lf 118211661586583) (lf 3473729)) (node (lf 7969822190145161560200) (lf 1414163272302936090) (lf 139103053766813) (lf 86871082516496)) (node (lf 53330676293649) (lf 1630279) (lf 68727060930667) (lf 13825064995)) (node (lf 129204361732267) (lf 5302214671) (lf 2072825) (lf 117661569302606))) (node (node (lf 5570224147) (lf 12685090997) (lf 53332287234073) (lf 3424599)) (node (lf 14698143899) (lf 68723570860061) (lf 1585320401323032608) (lf 86871619387416)) (node (lf 123708011454621) (lf 5973352521) (lf 843855) (lf 11677769774)) (node (lf 12684992683) (lf 62128917192777) (lf 3482023) (lf 136353804124246)))) (node (node (node (node (lf 2617434119) (lf 917605) (lf 2617434119) (lf 2617434119)) (lf 11812593830) (lf 119861130461395) (lf 3326245)) (node (lf 118208171548823) (lf 66524279136309) (lf 1558296054712647706) (lf 3309933)) (node (lf 1288047087694594070) (lf 9298023808194401632412) (lf 2007269) (lf 113260167282716)) (node (lf 127005338443943) (lf 129207314800843) (lf 8121131061) (lf 105565599039546))) (node (node (lf 13758505101) (lf 97318524526737) (lf 14564368533) (lf 3522871)) (node (lf 101715094462601) (lf 106115288719513) (lf 68725718605853) (lf 3539321)) (node (lf 35736342749201) (lf 581699) (lf 136904835915945) (lf 119857371365406)) (node (lf 15637749927) (lf 14832771277) (lf 16712016057) (lf 123158187999296))) (node (node (lf 114910844690577) (lf 12215287987) (lf 118211594469526) (lf 3178821)) (node (lf 50031738724379) (lf 846779546229620890) (lf 123709890863261) (lf 105562780467216)) (node (lf 123705863954589) (lf 118211393167559) (lf 110016382146554406048989228) (lf 15704342563)) (node (lf 129205167055019) (lf 114363102478534) (lf 2040001) (lf 126457662455886))) (node (node (lf 99516339658901) (lf 16443154581) (lf 136903762043093) (lf 3359067)) (node (lf 51129237069845) (lf 106115557187765) (lf 15101304993) (lf 105563317338136)) (node (lf 319523) (lf 15638012103) (lf 7584194641) (lf 11677859886)) (node (lf 15906250925) (lf 114912858316945) (lf 3244303) (lf 15369715802)))) (node (node (node (node (lf 110511187435657) (lf 16912449637) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622121) (lf 6241820755) (lf 3326247)) (node (lf 117658348617879) (lf 66524279136297) (lf 120410684874907) (lf 3359091)) (node (lf 87971601793174) (lf 35738222010417) (lf 128108608643271) (lf 15369207836)) (node (lf 126455515512999) (lf 1679437) (lf 112434676557187076642734132) (lf 123157785346106))) (node (node (lf 112710479126669) (lf 106114751766673) (lf 1761367) (lf 3391803)) (node (lf 119307280490633) (lf 136901614297241) (lf 123709890978005) (lf 3391869)) (node (lf 35736342732825) (lf 630857) (lf 129207851638955) (lf 128653464518686)) (node (lf 12416524425) (lf 15906480269) (lf 1711436585663037532) (lf 128655746220096))) (node (node (lf 936845490254913676) (lf 3825639475) (lf 53332287348809) (lf 3162439)) (node (lf 50031738707987) (lf 102816283967642) (lf 9298154428528259072156) (lf 123154966773776)) (node (lf 106113677910161) (lf 117661570236615) (lf 1135037413527748780) (lf 100067235512366)) (node (lf 1417261) (lf 1712209) (lf 3187075) (lf 138552290541646))) (node (node (lf 116560313417877) (lf 1396146674501828630) (lf 123709622509721) (lf 3539291)) (node (lf 103914386186389) (lf 139100906021045) (lf 1013430876934635680) (lf 123155503644696)) (node (lf 368681) (lf 14027399305) (lf 7583965233) (lf 105565330604086)) (node (lf 1433647) (lf 123709085556881) (lf 3490077) (lf 136354072559706)))) (node (node (node (node (lf 1400973) (lf 136354877866086) (lf 1400973) (lf 1400973)) (lf 35737416605713) (lf 5973385237) (lf 3326251)) (node (lf 48930482233367) (lf 66524816023593) (lf 120410617757850) (lf 3539315)) (node (lf 1318945) (lf 1441187618644951072) (lf 127558852821158) (lf 136349911810076)) (node (lf 3288670247) (lf 6241787981) (lf 2039929) (lf 128655343566906))) (node (node (lf 25840603750407) (lf 864788446778294416) (lf 1540279456911376406) (lf 3350935)) (node (lf 7969714099905612644488) (lf 136901614182553) (lf 139103053766869) (lf 3539325)) (node (lf 53330676293661) (lf 1745101) (lf 129758144315562) (lf 11677319203)) (node (lf 32438747504683) (lf 5436465223) (lf 16980484317) (lf 13825065027))) (node (node (lf 1812111379) (lf 7852204085) (lf 66526426882073) (lf 3342667)) (node (lf 12550643867) (lf 35738222026781) (lf 53332555800609) (lf 9664593936)) (node (lf 106113677893785) (lf 5436416071) (lf 925743) (lf 113261375242286)) (node (lf 4094042157) (lf 53331750412305) (lf 3326211) (lf 15369683030))) (node (node (lf 47832447000599) (lf 100617327796375) (lf 123709622493337) (lf 3440993)) (node (lf 103914386137229) (lf 106115557138589) (lf 15705342179) (lf 136349643374616)) (node (lf 1876137) (lf 1663051) (lf 7852417075) (lf 119858981978166)) (node (lf 3288719399) (lf 1008921229322158224) (lf 3440927) (lf 128657893703776))))) (node (node (node (node (node (lf 1543626759) (lf 15436914790) (lf 1543626759) (lf 1543626759)) (lf 96768768688294) (lf 6107619411) (lf 3227941)) (node (lf 47832447049751) (lf 100617260679318) (lf 1794139) (lf 3260771)) (node (lf 8117414157133615939724) (lf 139100905906333) (lf 1876195) (lf 100066027552796)) (node (lf 30239724199943) (lf 129207314784459) (lf 2007157) (lf 12214730806))) (node (node (node (lf 111062084173964) (lf 16643981424) (lf 111062084173964) (lf 111062084173964)) (lf 62126769446929) (lf 14295916693) (lf 3408183)) (node (lf 101715094462613) (lf 101717107974297) (lf 53332555816989) (lf 3408249)) (node (lf 18144022437905) (lf 12953526433) (lf 66528037642313) (lf 105563719991326)) (node (lf 11879653543) (lf 14027432139) (lf 1693419988130267192) (lf 113262583201856))) (node (node (lf 114908697043081) (lf 3959873587) (lf 118761685926086) (lf 3506497)) (node (lf 1269787) (lf 1414162721943142426) (lf 139103322218709) (lf 95667175669776)) (node (lf 88521357631641) (lf 47834058006599) (lf 68727060930637) (lf 14362001443)) (node (lf 12550774955) (lf 5302181903) (lf 2072801) (lf 119860592590926))) (node (node (lf 3422773267) (lf 12416622741) (lf 66526963769369) (lf 3490135)) (node (lf 14698373275) (lf 68723839311925) (lf 1585320401054597152) (lf 95667712540696)) (node (lf 106113677861009) (lf 5436416009) (lf 843823) (lf 15369355310)) (node (lf 11611234445) (lf 53331750363153) (lf 3514795) (lf 138552827412566)))) (node (node (node (node (lf 4764917767) (lf 1876080) (lf 4764917767) (lf 4764917767)) (lf 11745444006) (lf 14363033811) (lf 3162407)) (node (lf 118209782161559) (lf 35737953558569) (lf 1558296054712582170) (lf 3285391)) (node (lf 1288047087694594062) (lf 9298010295745849426076) (lf 1892455) (lf 117658213859356)) (node (lf 127005875314855) (lf 14698537163) (lf 8389566549) (lf 113262180548666))) (node (node (lf 11611119757) (lf 106114751783081) (lf 16443482325) (lf 3211577)) (node (lf 119307280507017) (lf 136902151184567) (lf 68725987057749) (lf 3187075)) (node (lf 53328528793617) (lf 614467) (lf 1117020815994978472) (lf 123155906297886)) (node (lf 12416589993) (lf 15906513101) (lf 1121530463204868280) (lf 12885729344))) (node (node (lf 792721505079361672) (lf 12483723443) (lf 1777753) (lf 3260741)) (node (lf 32437673615379) (lf 103366643826858) (lf 139103053717661) (lf 113259361976336)) (node (lf 88521357598865) (lf 127007486189767) (lf 139104127639757) (lf 917539)) (node (lf 15772016811) (lf 13960339658) (lf 1843393) (lf 128656685744206))) (node (node (lf 117108525703317) (lf 9002857885867424759956) (lf 119311441764505) (lf 3391835)) (node (lf 51131384569877) (lf 106115557187757) (lf 15101272273) (lf 113259898847256)) (node (lf 352291) (lf 13490512009) (lf 7584194609) (lf 136351119769646)) (node (lf 15906349229) (lf 123709085573321) (lf 3277077) (lf 126458467762266)))) (node (node (node (node (lf 109962438246537) (lf 16913309820) (lf 109962438246537) (lf 109962438246537)) (lf 35737416622097) (lf 7852433491) (lf 3408169)) (node (lf 117659959230615) (lf 66524279136281) (lf 120960977617098) (lf 3391859)) (node (lf 10738720922) (lf 1441187618913452080) (lf 128108608643239) (lf 126454307012636)) (node (lf 126456052383911) (lf 5436448843) (lf 1135043461982748884) (lf 12483076154))) (node (node (lf 17043571204103) (lf 106114751733905) (lf 48934106587159) (lf 3440955)) (node (lf 119309428007061) (lf 106115288703129) (lf 123709890977997) (lf 3416479)) (node (lf 53328528777241) (lf 11953940565911115726914) (lf 129758144512202) (lf 10604118046)) (node (lf 15637881001) (lf 8707854109071898132620) (lf 1711436585663037500) (lf 12885819456))) (node (node (lf 936845490254913672) (lf 7852171315) (lf 66526963769431) (lf 3211591)) (node (lf 10671595675) (lf 1548349) (lf 9298167940976408625308) (lf 15369109520)) (node (lf 123705863954577) (lf 126457663258823) (lf 925803) (lf 102266258800686)) (node (lf 3288703019) (lf 53331750412365) (lf 3195139) (lf 119861129461846))) (node (node (lf 1237015) (lf 1396146674501730326) (lf 136903762043081) (lf 3318163)) (node (lf 103914386186381) (lf 103916399599773) (lf 1859683) (lf 126454038577176)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 62129722695729) (lf 12214362166)) (node (lf 26941189349415) (lf 123709085524113) (lf 3522845) (lf 138553095848026)))) (node (node (node (node (lf 1663117) (lf 138553901154406) (lf 1663117) (lf 1663117)) (lf 62126769446957) (lf 6241820693) (lf 3211569)) (node (lf 48932092846101) (lf 66524816023577) (lf 1810525) (lf 3277173)) (node (lf 18144022470681) (lf 12953559225) (lf 1044962122311188646) (lf 138548935098396)) (node (lf 3825541159) (lf 7315529805) (lf 66528306077785) (lf 12483166266))) (node (node (lf 43432789794823) (lf 1466419) (lf 1540278906820018198) (lf 3375425)) (node (lf 7969822190145161576596) (lf 1531963) (lf 121510733455517) (lf 3383707)) (node (lf 35736342700049) (lf 1876173) (lf 1062978719843958954) (lf 12214255651)) (node (lf 10994736874783114616866) (lf 44535523106831) (lf 16980484285) (lf 14362001475))) (node (node (lf 5570207763) (lf 12416622771) (lf 66526963769429) (lf 3359055)) (node (lf 14698127515) (lf 68723839311931) (lf 53332287299617) (lf 136349106503696)) (node (lf 123705863938201) (lf 5973286983) (lf 876647) (lf 117659421818926)) (node (lf 3288702989) (lf 62127843434513) (lf 3350935) (lf 126458199326806))) (node (node (lf 30238650327059) (lf 828762948696850582) (lf 136903762026649) (lf 3490145)) (node (lf 121508719730829) (lf 106115557073053) (lf 827491) (lf 138548666662936)) (node (lf 1482925) (lf 12175328513094859710530) (lf 203417436569682) (lf 123157516910646)) (node (lf 3288719375) (lf 1008921229187940496) (lf 3490079) (lf 15033303136))))) (node (node (node (node (node (lf 2617368583) (lf 15704342629) (lf 2617368583) (lf 2617368583)) (lf 96768768688294) (lf 5839151123) (lf 3260709)) (node (lf 47832446984199) (lf 1515577) (lf 51133398278171) (lf 3309923)) (node (lf 8117414157133615890572) (lf 9298023808194401697964) (lf 1908965) (lf 102265050841116)) (node (lf 88859811084653856798556166) (lf 14698520779) (lf 8389599349) (lf 136351656640566))) (node (node (node (lf 10537279629) (lf 16912449648) (lf 10537279629) (lf 10537279629)) (lf 91882494582086001678942224) (lf 14832836821) (lf 3424567)) (node (lf 119307280507029) (lf 136901614297269) (lf 68725718605909) (lf 3424633)) (node (lf 35736342749209) (lf 12953460897) (lf 66528037642281) (lf 113260301500446)) (node (lf 12416524455) (lf 14832738507) (lf 1693419988130136120) (lf 117660629778496))) (node (node (lf 114910844559501) (lf 92484965266054652776169490) (lf 118761685926038) (lf 3522881)) (node (lf 32437673631771) (lf 103916399648939) (lf 123709890928797) (lf 100065222246416)) (node (lf 88521357631633) (lf 43435608825863) (lf 68727060930605) (lf 14630469667)) (node (lf 129205167038635) (lf 12322785372643846045710) (lf 2072769) (lf 123159127523406))) (node (node (lf 5570256915) (lf 12685058197) (lf 103971162662587912732344344) (lf 3539287)) (node (lf 981886983952629915) (lf 68723839311917) (lf 15101305049) (lf 100065759117336)) (node (lf 123705863905425) (lf 14027399367) (lf 647215) (lf 126455514972206)) (node (lf 15906218155) (lf 62128917192721) (lf 3547567) (lf 123159932829786)))) (node (node (node (node (lf 4765048839) (lf 16643981413) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 14631469267) (lf 3211559)) (node (lf 118209782210711) (lf 35737953558553) (lf 1558295504352788506) (lf 3375473)) (node (lf 1288047087694561294) (lf 9298023808193998979228) (lf 6913024071) (lf 119857237147676)) (node (lf 127005875364007) (lf 15772278987) (lf 8389566517) (lf 117660227125306))) (node (node (lf 13758603405) (lf 97318524493969) (lf 14832803989) (lf 3277113)) (node (lf 119309428007063) (lf 101717107875993) (lf 68725987057741) (lf 3219847)) (node (lf 53330676293663) (lf 680003) (lf 1925227) (lf 15369224222)) (node (lf 11879653513) (lf 15906611405) (lf 2072701) (lf 15369502784))) (node (node (lf 936836693155217544) (lf 12483739827) (lf 53332287348821) (lf 3293509)) (node (lf 50029859659795) (lf 103366643826842) (lf 139103053652125) (lf 117657408552976)) (node (lf 106113677910169) (lf 127008023060679) (lf 130307900154029) (lf 16643981347)) (node (lf 15772115115) (lf 13960339654) (lf 138555109933248) (lf 13825343566))) (node (node (lf 117110136316053) (lf 1499191) (lf 123709622509769) (lf 3440987)) (node (lf 85837127663781805736280084) (lf 106115557187741) (lf 15101272225) (lf 117657945423896)) (node (lf 417827) (lf 14564335817) (lf 7584161873) (lf 138550143057966)) (node (lf 15906218125) (lf 114912858284177) (lf 3490073) (lf 128657491050586)))) (node (node (node (node (lf 109962438312073) (lf 128658296356966) (lf 109962438312073) (lf 109962438312073)) (lf 62126769446959) (lf 6241853525) (lf 3244331)) (node (lf 117659959279767) (lf 35737953542169) (lf 120960977617050) (lf 3424627)) (node (lf 10738720918) (lf 1441187618913452064) (lf 127008828350631) (lf 128653330300956)) (node (lf 126456052433063) (lf 6241755211) (lf 1117027413064843444) (lf 15369453626))) (node (node (lf 25840603766799) (lf 864788446912544936) (lf 1540279456911474758) (lf 3506491)) (node (lf 119309428007049) (lf 106115288604825) (lf 139103322218715) (lf 3441021)) (node (lf 35736342732817) (lf 1679561) (lf 129758144512170) (lf 136350046027806)) (node (lf 15637749897) (lf 1695823) (lf 1711436585662906428) (lf 136352327729216))) (node (node (lf 7674638256168252833928) (lf 4094107701) (lf 53332287348761) (lf 3342663)) (node (lf 102815008792731) (lf 35738222026805) (lf 1843297) (lf 126453501706256)) (node (lf 123708011454623) (lf 126458200129735) (lf 925799) (lf 105564793733166)) (node (lf 4094009387) (lf 53331750412361) (lf 3227907) (lf 123159664394326))) (node (node (lf 30238650343447) (lf 1396146124410372118) (lf 119311441666201) (lf 3375457)) (node (lf 103914654638221) (lf 139100906021037) (lf 106993846205060452603936802) (lf 128653061865496)) (node (lf 1417385) (lf 14564270217) (lf 13577312604388730732592) (lf 113261912113206)) (node (lf 3288719403) (lf 1008921229322191048) (lf 3359007) (lf 15369764960)))) (node (node (node (node (lf 1400987) (lf 15704391786) (lf 1400987) (lf 1400987)) (lf 62125695672337) (lf 7852433429) (lf 3277107)) (node (lf 84628054252200188107210772) (lf 94298575369917379513745432) (lf 53332555817045) (lf 3342709)) (node (lf 18144022470673) (lf 12953559217) (lf 127558852591782) (lf 95668115193886)) (node (lf 3825606697) (lf 5436448781) (lf 66528306077753) (lf 136351925076026))) (node (node (lf 43433863667727) (lf 32439284441139) (lf 119311441748119) (lf 3408193)) (node (lf 7969822186296669536392) (lf 1414163272303001642) (lf 139103053766861) (lf 83572547584016)) (node (lf 53328528744465) (lf 1876181) (lf 129207784521898) (lf 12482723875)) (node (lf 102816082665643) (lf 5436465167) (lf 139104664395965) (lf 15704342595))) (node (node (lf 1812127763) (lf 12685058227) (lf 53332287332377) (lf 3359063)) (node (lf 120409073885339) (lf 68723570860085) (lf 1585320401323098192) (lf 138548129792016)) (node (lf 106113677893777) (lf 7047028807) (lf 876623) (lf 119858445107246)) (node (lf 7315365933) (lf 62128917192781) (lf 3416479) (lf 128657222615126))) (node (node (lf 47830836371475) (lf 101167352135846) (lf 123709622395033) (lf 3514795)) (node (lf 6936696433977169445004) (lf 139101174472877) (lf 860261) (lf 86871887822876)) (node (lf 125356406571176) (lf 120410416455883) (lf 203417436569650) (lf 12214640694)) (node (lf 3154468879) (lf 1728595) (lf 3522847) (lf 136354475212896))))) (node (node (node (node (node (lf 4764852231) (lf 15705350250) (lf 4764852231) (lf 4764852231)) (lf 11812593834) (lf 120410953392339) (lf 3309861)) (node (lf 100615985504407) (lf 35737953558581) (lf 1558296054712647754) (lf 3342691)) (node (lf 1302559) (lf 9298023808194401697948) (lf 1941733) (lf 105563585773596)) (node (lf 100617059377319) (lf 15772262603) (lf 8121131093) (lf 138550679928886))) (node (node (node (lf 11611021453) (lf 138555109113976) (lf 11611021453) (lf 11611021453)) (lf 106114751783085) (lf 16443449557) (lf 3506487)) (node (lf 119307817394327) (lf 106115288719529) (lf 68725718605901) (lf 3449251)) (node (lf 53328528793625) (lf 869298094524989600) (lf 136904835915977) (lf 117658348077086)) (node (lf 11342766217) (lf 15906480331) (lf 1693419987324829752) (lf 119859653066816))) (node (node (lf 114910844559497) (lf 102816619602099) (lf 118761685827734) (lf 3547567)) (node (lf 50029859676187) (lf 103916399648923) (lf 139103322218701) (lf 102264245534736)) (node (lf 106113677910173) (lf 98531217785703672605851654) (lf 68726792233005) (lf 15435874339)) (node (lf 12550791339) (lf 114912858300615) (lf 2040033) (lf 13825253454))) (node (node (lf 10182981059645284720658) (lf 16443220149) (lf 123709622509781) (lf 3342681)) (node (lf 51129505521691) (lf 68723839311901) (lf 15101305041) (lf 102264782405656)) (node (lf 8265006124671490523280) (lf 14564270279) (lf 7584194665) (lf 128654538260526)) (node (lf 12685025453) (lf 123709085573325) (lf 3383707) (lf 14630559834)))) (node (node (node (node (lf 92919001391241) (lf 16644874360) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622125) (lf 14631485651) (lf 3309863)) (node (lf 100066162573463) (lf 66524816023607) (lf 121510733439131) (lf 3457393)) (node (lf 88521357615255) (lf 1581121) (lf 6913024039) (lf 123155772080156)) (node (lf 100067236446375) (lf 15772377291) (lf 68727597867061) (lf 119859250413626))) (node (node (lf 95118293082253) (lf 106114751783057) (lf 16443416725) (lf 3359035)) (node (lf 101715094446217) (lf 136901614297257) (lf 68725987057693) (lf 3375485)) (node (lf 18143888220177) (lf 811075) (lf 7181459531) (lf 126454441230366)) (node (lf 15637815465) (lf 14832738445) (lf 68727329366109) (lf 126456722931776))) (node (node (lf 936845489248239752) (lf 1482805) (lf 66526426882133) (lf 3342661)) (node (lf 50031738740763) (lf 103366643761306) (lf 9298167940976811344076) (lf 119856431841296)) (node (lf 123705863954585) (lf 127008023109831) (lf 1135037413930598572) (lf 16912449571)) (node (lf 1053944579064430763) (lf 13893189830) (lf 3162371) (lf 136353267253326))) (node (node (lf 116560313385109) (lf 1396146674501828646) (lf 136904298930391) (lf 3490139)) (node (lf 85837127663781805736280076) (lf 103916399665309) (lf 15101206689) (lf 119856968712216)) (node (lf 811043) (lf 15638077641) (lf 7584161841) (lf 102266795671606)) (node (lf 8707709976289488486540) (lf 123709085573265) (lf 3522841) (lf 14630649946)))) (node (node (node (node (lf 1269901) (lf 15435956326) (lf 1269901) (lf 1269901)) (lf 62125695688721) (lf 7852466261) (lf 3309867)) (node (lf 1253401) (lf 66524816023605) (lf 120960977551514) (lf 3506547)) (node (lf 10671571094) (lf 1441187618913386528) (lf 127558852821190) (lf 10469900316)) (node (lf 1384489) (lf 7315497035) (lf 1135041811574325428) (lf 126456320278586))) (node (node (lf 43432789811215) (lf 797232803100295312) (lf 1540279456911474710) (lf 3522875)) (node (lf 6789122479188201341064) (lf 136902151184537) (lf 123709890977949) (lf 3506557)) (node (lf 53328528777233) (lf 1745097) (lf 1062978719843958954) (lf 138549069316126)) (node (lf 1400875) (lf 5436465227) (lf 1711436585126035516) (lf 138551351017536))) (node (node (lf 1543675923) (lf 3825639445) (lf 66526426882121) (lf 3162443)) (node (lf 120407194837147) (lf 35738222026797) (lf 53332555800657) (lf 128652524994576)) (node (lf 88521223381137) (lf 1646665) (lf 925775) (lf 11677491246)) (node (lf 7315234859) (lf 62128917192783) (lf 3293443) (lf 14362124374))) (node (node (lf 47830836387863) (lf 101717107957911) (lf 136903762043033) (lf 3408225)) (node (lf 121506840682637) (lf 139100906021021) (lf 15436906723) (lf 10201464856)) (node (lf 1482921) (lf 15638012041) (lf 7852548147) (lf 117659958689846)) (node (lf 26941189316623) (lf 1008921229322190992) (lf 3408159) (lf 126458870415456)))) (node (node (node (node (lf 1663131) (lf 136355146301546) (lf 1663131) (lf 1663131)) (lf 35737416572945) (lf 14564368595) (lf 3326259)) (node (lf 84628054252200188107210760) (lf 94300641436780481642561560) (lf 53332555817037) (lf 3252619)) (node (lf 35736342749213) (lf 12953559201) (lf 127008761233574) (lf 100066161770526)) (node (lf 7046897705) (lf 7315628109) (lf 66528305946681) (lf 138550948364346))) (node (node (lf 9961593105863934074886) (lf 3691421747) (lf 119311441649815) (lf 3440961)) (node (lf 7969822190145161576584) (lf 1414163272303001626) (lf 121510733389981) (lf 85771570872336)) (node (lf 53330676293657) (lf 125358554317000) (lf 1941613) (lf 12885426211)) (node (lf 11745468587) (lf 5302214727) (lf 1139544861982818492) (lf 917571))) (node (node (lf 3422740499) (lf 12148170901) (lf 66526963769417) (lf 3408215)) (node (lf 12550660251) (lf 68723570860077) (lf 1585320401323098144) (lf 85772107743256)) (node (lf 123705863938193) (lf 4899528713) (lf 876591) (lf 123156980039726)) (node (lf 11879686315) (lf 53331750395921) (lf 3449251) (lf 14362214486))) (node (node (lf 47832446984211) (lf 101167352135830) (lf 136903761928345) (lf 3539297)) (node (lf 8117288054694580748428) (lf 139101174472861) (lf 893029) (lf 10469269532)) (node (lf 1368103) (lf 129206509478091) (lf 203417436438578) (lf 126456051843126)) (node (lf 3154436111) (lf 5839167571) (lf 3178789) (lf 138553498501216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85e10b82230ea9 0x85c36182150d91 0x15542ab87c8842f 0x20a61b6833e8f93) (w 0x20ae1e783650795 0x20b640b85590ec9 0x20b42aa85630ed1 0x17d635d85f4905b)) (q (w 0x20c6084882f8c76 0x18ea419c4630de5 0x118c37b48358d76 0x42241bc8230ff6) (w 0xfa41e54839819e 0x19162f286449077 0x20cc3fb483d8632 0x178c32148339032))) (q (q (w 0x1a9241fc5fb0632 0x210e31f88418d4e 0xcfa422c0cf0f21 0x1a9c33c484788ea) (w 0x138c352c6a51093 0x17d433a484b8b4a 0x213e35d862e909b 0xf9436a48518cea)) (q (w 0xf943604853902e 0x210c18c48558e66 0xe2424948578b4a 0x216e0d4852a90b3) (w 0xf3442ec3a31051 0xfa41f6833e90bf 0x17f62f285fc90c3 0x1c5a431c1c90415)))) (q (q (q (w 0x138a432c7ef0946 0xf3a433c3190ae2 0xb6438b48698682 0x1c740e4872090d7) (w 0x154c2ad881690db 0x21c6067810a90df 0x9f242fc85f079d 0x4a436848738366)) (q (w 0xfbc1e64875825a 0x21e60a9811490ef 0x9ba43dc08d022d 0xb6c189487d851e) (w 0x163c16e85b290ff 0xd941b684468b1f 0x49c03a810c9103 0x2216427863a9107))) (q (q (w 0x146242ec41f10b9 0x1acc33b4887831a 0x22408848898d62 0x223604481149117) (w 0x222e38e888b0eb5 0x19ea447c5e70d5d 0x2246321867b8cfa 0x177c312489389c2)) (q (w 0x1382312c2730bbf 0x1acc31e4895909a 0x226618b88978d62 0x19d444dc6bb0cd1) (w 0x227e2f18634913b 0x17dc318c6b30c61 0x227e44f866e9143 0xc5a451c89b0d5d))))) (q (q (q (q (w 0x1a2c30248a59126 0x19e03381730bd6 0x182419985db0c9d 0x18161a783c88bd7) (w 0x131e26384c3067d 0x229e25e837d092d 0xcfa423c46b108d 0x1aec31048a987ce)) (q (w 0x22b642185a49157 0x9cc457c8ab0c75 0x22ce2f186269163 0x198245ac5fb04e6) (w 0x22e62fc88b78d4e 0x1aec32e48bb8872 0x22fe2ef85f8917b 0x1e943bb828f0fc1))) (q (q (w 0x230e0c682829183 0x9d225ec4bd067d 0x114c3c248c58486 0x19d2463c77b0eee) (w 0x1acc35848c9917a 0x178e2f185fa9197 0x18ec2f3862f057d 0x197641a865c8c5f)) (q (w 0x1dec3d4828f0ff9 0x18ac3568600906b 0x37c08948cd82e6 0x23462e18786919f) (w 0xcca3ecc7d902f9 0x204c0be48d38c92 0x1ccc2ab87249027 0x235e2ab87a291ab)))) (q (q (q (w 0x176c30448d98f66 0x1a4c2bf45db82e6 0x125a304c65f0bba 0x170c41348db8716) (w 0xb3400e82ca91bb 0x2246448831691bf 0x1bea470c1c90a71 0x18c431148e38b8a)) (q (w 0x239e13a82bf11cb 0x196a474c243057d 0x1acc335465b8d76 0x1222476c65f11d7) (w 0x154c39848ef8806 0x63410548f18e66 0xf2c1aa802111e7 0xb6438d48f5879a))) (q (q (w 0x71c10548f785b6 0x1c04173876c91f3 0x23f641f810c91f7 0x81a038c25f00e1) (w 0x155440e48ff838e 0x91c16549018ab6 0xe8c1fd490385d2 0x24161e683cf06da)) (q (w 0x1da22f0c5e10d1d 0x1d9a347c81d0abe 0x1a3e34785590aa6 0x241e00f853909f1) (w 0x24263ad84530ed5 0x242e3af855f0ff1 0x1c3c3ff84a90fc9 0x7840f58538921b)))))) (q (q (q (q (q (w 0x141c1d58550921f 0xcdc19c83fa9223 0x1a5635386949227 0x1aec34846a78c66) (w 0x44248bc63b122b 0x16d248cc0890286 0x1774358891b8b0a 0x16d444b83148bbb)) (q (w 0x188a48ec2e70d63 0x1a4248fc6930d66 0xf441e64691911e 0x96c13082cc911f) (w 0x1a8e46586a29243 0x173a317c62f0629 0x161439a49238d56 0x1a4e3598692924b))) (q (q (w 0x4a493c2d30b65 0x249439b437586ea 0x17442e78000924b 0xd561b283548b9f) (w 0xf2a2e8c5850afd 0x9c21aac3cf06aa 0x179c31089298486 0xa3c37c45e78c76)) (q (w 0x22141604621851a 0x1d4414787549257 0x17962f28636925b 0x1aba27bc50309ed) (w 0x7c29e4637909e 0xe241e7492f803a 0x5fc0db820a9263 0x24d60e482069267)))) (q (q (q (w 0x44a49bc28f0e45 0x12e425e4939803a 0x81a25ec4930973 0x81a49dc1e103ce) (w 0x1aac32b493d8346 0x24fe2c287d08caf 0x146a4a0c3890931 0x84c36c451b8a42)) (q (w 0x7c410a82138ed2 0x84e10b82129287 0x111a4a2c2930f69 0xf3a4a3c46d0692) (w 0x12cc19f4949869e 0x253617087069297 0xcfa49cc939040d 0x5ec11c494f884a))) (q (q (w 0x217642e844692a3 0x254e233846d067d 0x44a4a5c4b11295 0x1084206495589d2) (w 0x25660e5820a92af 0x1922454c3eb1151 0x192619980011246 0x248e01582fb01f9)) (q (w 0xd422f5c5eb02e5 0x224426f435186ce 0x256e1f284e29123 0x137a4aec22f040d) (w 0x1dc084495f909a 0x258e28a84f692c3 0x11124b2c6b30bed 0x22fc086446f88de))))) (q (q (q (q (w 0xb9c18a496784e2 0x22b6456831492d3 0x138a4b5c36b0029 0x19aa464c4391192) (w 0x14bc246496592ca 0x1acc34b866b0af6 0x25b62fd85f70cfa 0x11f623e8479067d)) (q (w 0x42c4b7c84d09c5 0x4224b8c03707b2 0xd3c2244973818a 0x25de250848a92eb) (w 0xf2a49ec93d0415 0x227426f4979803e 0x7429e489d8912 0x16142bd84f312f7))) (q (q (w 0x170c2e388251046 0x1a3c2ac83790ff6 0x1acc34b866b091a 0x30c2fd85f70cfa) (w 0x15ec33e869692fb 0x1a1424684f50cde 0x175c1e5867306f2 0x208c00083ef0b0a)) (q (w 0x1efc40486d9104a 0x1fec2e185c70e96 0x100c2ac855f0ac6 0xd401c807d0186) (w 0x25f4061810b0212 0x24441e5497d8806 0xde4299853d03ca 0x19ac2bd848d09e6)))) (q (q (q (w 0x19f435987670d2e 0x30c2fd85f712da 0xc642b785a28bf7 0x15fc11d827f050a) (w 0x19f431d86a10d2e 0x19a6334866f0d76 0x2e405d81b10025 0x13ac1f784ef00d6)) (q (w 0xf2c41587011152 0x123424483790952 0x1cc04187510cd2 0x17ec4b081090dc6) (w 0x1da43b6876b0b0a 0x1d8c3af85c30b8e 0x6c6061840312fa 0xdec2ec86390cb1))) (q (q (w 0x52c08a44eb8002 0x19a61be883a8bf7 0x198a335c0d50225 0x22fc13846b39166) (w 0x198442484de8d77 0x10dc45c810c8cc3 0x21264b781088ecf 0x22ce04188bb0211)) (q (w 0xcca45dc3d509c5 0x2ec371464f8c9e 0x25f604586e292db 0x198a4bfc8970b6d) (w 0x53c04946638cfa 0x18a632386289303 0x260e1a083d10791 0xafa4c2c16307f5))))))) (q (q (q (q (q (q (w 0xd4c221498785c2 0x1384426810a86a7 0x2626096871c909b 0xa024c5c0830211) (w 0x22dc21b498d8356 0x62c28c498f8cf2 0x147a4c9c5291323 0xcca42dc51710b6)) (q (w 0x17143aa464d8c9a 0x1c740698700932b 0x46409681391116 0x19f4337488b8862) (w 0x265e07184988cdf 0x14ca4ccc08304e1 0x25f24cdc5350042 0x25f63aa892d0536))) (q (q (w 0x21624cec8430629 0xd3c221499f8962 0x268e31b85b49343 0x16522c9c5090b25) (w 0x14242cb45958a12 0x14ae282852a8a13 0x153a2a8c5070aa1 0xc3c109454f8a0e)) (q (w 0x6ee0b581ba8427 0x16421bdc32b06f5 0x5b412245918a02 0x91627f854882db) (w 0xd1a0c2c1690309 0x5bc27a43298652 0xd1e19584ea82df 0x2275c5d70001)))) (q (q (q (w 0x174c00044f58bb2 0x62ea80008a93 0x5ca2cbc5ff02e5 0x180c0b945d38c02) (w 0x5ce30381728bab 0xcca0d0c6130341 0x19f42f643338c96 0x176633e85f08baf)) (q (w 0x17ca2f6c6470bdd 0x1aac34045ef8c8e 0x17ce35586508be3 0x15222ffc6ab0c15) (w 0x1ab42e945498d5a 0x634f80008ba7 0x1a0a2eac69f0ba9 0x1a2c19946018d16))) (q (q (w 0x13ae33984ea8667 0x1842301c6730c99 0x18e430c46078c72 0x184631c861e8c17) (w 0x5ba27ac63909e9 0x13e20b7c4fb065e 0x7448344f98a06 0x186609589708c27)) (q (w 0x113e22b844f0c05 0xd041e4461f886a 0x191e06489868c73 0x25a2325c2d90629) (w 0xa6c18c464d8536 0x19ce32283168ca3 0x44a33ec0d50201 0xd3c1e6468181a6))))) (q (q (q (q (w 0x1a2e27a86868d07 0x1a7e18c88430b4d 0x1aae16d80dd0ea5 0x1ab64b483150e02) (w 0x10dc06183fd0929 0x241e04380ba9087 0x10da4b8c8a30911 0x1dc4c3c48911da)) (q (w 0x1d624d2c40308b2 0x159c2d149a78aae 0xd04039843a9353 0x13cc38e885b0222) (w 0x12242bd80c3018e 0x269a4d5c7630806 0x24544d5875b1342 0x16d435788bd1136))) (q (q (w 0x172c274875511f6 0x1dac2c287010936 0x108421287690eda 0x130c258875d098a) (w 0x171c4168763067e 0x3244b885b48963 0x24544d544c385c2 0x25c635788bd1136)) (q (w 0x16d432385790911 0x10dc32e8318934f 0x1c7422c829b00ee 0x52410b87550dc6) (w 0x4640af816102b6 0x26ae2ab87688cbb 0xd0430f49ad8eb2 0x13cc0b7885b0d0a)))) (q (q (q (w 0x1b8c06389a48c3f 0x54e0a981650e3a 0x12a417389710b69 0x1d924b8c76b0b0a) (w 0x1d543b489710aaa 0xf3c1a0843a8ecb 0xc6431d88bd12e3 0x1d543a8892d0106)) (q (w 0x1b8c0358100934b 0xc6418b829b05a6 0x13cc29f8532935f 0x121c2bd85b106f2) (w 0x18f444d89151196 0x6c44d749b18c76 0x3543a941b18252 0x26be18b89af05b6))) (q (q (w 0x21fc14289071259 0x1b8c035866b0ea6 0x6c438e89af0276 0x170c3b6875509aa) (w 0x172c27883ef0d86 0x155430f882c8363 0x22f448a84a70af6 0x1c040d8863b1362)) (q (w 0x26b41f782170eca 0xcfc3ab876109e2 0x14b43b484b10ec6 0x1db42c285cb0806) (w 0xc5a0d8c76b0b86 0x12a40a989b1042e 0x46432e870111f6 0x1d543b685850362)))))) (q (q (q (q (q (w 0x1dac20185cb0b86 0x22642da41538ed2 0x6c62c284a905ce 0x7942a8461f826a) (w 0x1d96299853d0cbb 0x110c4d083c709ee 0x25f414d896c9133 0x1c72483c755050a)) (q (w 0x4a416987530cfa 0x19f618c831310fe 0x20b4279834f10b5 0x19f431d89150af6) (w 0x22641fe8423120e 0x1b0c10b861f0e02 0xcfc27889ad07de 0x1d6c3b484b10ec6))) (q (q (w 0x16142e5875502a6 0x19f63b585c30eda 0x594322864d0dc5 0x6c42da82170d72) (w 0x16143aa84a905ce 0x1a0c41641b18232 0x1d6c33e84ef135a 0x10da0a9c68f02a6)) (q (w 0x4ec18c464d80f2 0x19141f786c3042e 0x16942ab86a90eb2 0x19f63aa829b0b0a) (w 0x1cc03b81150e39 0x169435088bd086e 0x1d543b6829b0b0a 0x112c3b585cb0b86)))) (q (q (q (w 0x1d6c20184790dc6 0x1d8c19f815308ce 0x1a220a9c15309da 0x5ba122c2450c06) (w 0x14342bd44798d16 0x14361c4849689db 0x9f2344c8590d1d 0x69c071868b8496)) (q (w 0x2266060801302ee 0x15ec001805f08f1 0x2454084810b0afe 0xa1418c863b0bea) (w 0x1ce43ab89a51132 0x17e2a980c30eaa 0x38438e81290aaa 0x1db42c287550922))) (q (q (w 0xfbc10b86c30b86 0xff42e584b109e2 0x1b8c3b1833f0846 0xe24347489988b2) (w 0x142c02f86e2920f 0x1c74416867d0252 0x241c24b80e11132 0x85c34483fd0846)) (q (w 0xcfc4d683ef0d86 0x172c3aa87690ec6 0x1dac2e1876d0b0a 0x54c3ae84b109e2) (w 0x124c00f849480bf 0x12441e5467d880e 0x124448384968923 0x26ac3ac88998d12))))) (q (q (q (q (w 0x19f43ad805f09de 0x1d742588763067e 0x1a244d6405f82a6 0x54c3ae805f083e) (w 0x17e2588763067e 0xd1a0a9c14f1119 0x12a42614397872e 0x15142a185ea8963)) (q (w 0x1a2606184968987 0x269a3b2c3890ec9 0x17a483c4a90192 0x12a4244405f8b8e) (w 0x1944371496d818e 0x5840ad8755042e 0x19b20b0c15f0232 0x129430146518d2a))) (q (q (w 0x4e444844a58d0a 0x8ec13f892c92fb 0x133419f49a5850a 0x13cc2c044cb8996) (w 0x4fc18a44cd8a66 0x222e44586e2934f 0x222a4d6c40d0885 0x4e44ca488b827e)) (q (w 0x26c617c817c935f 0x26ce2da888909bd 0x38c4dac38f092d 0x26e63078184936f) (w 0xda628f83690a31 0x25f24c7c98f09bd 0x974124497d85b2 0x26f616889bb859e)))) (q (q (q (w 0xb3a4dfc8950211 0x168a4e0c1cd01b2 0xff421a49c38ae6 0x71416749c5917a) (w 0x13cc2bd49c785d6 0xcdc1a689ac9393 0x12fc25d833e9397 0x14f41d6865c8977)) (q (w 0x18540dd44bf8a66 0x51408945d58baa 0x16da32ec0d70c2b 0xb84444c4e11112) (w 0x96c12549cd895e 0x23ea4e7c2830502 0xcfa355c3170d56 0x145a4e8c47308d2))) (q (q (w 0x11ec19f49d38a4e 0xea441449d588fe 0x102c2494829884a 0x276616d831493af) (w 0xb2a4edc2db062d 0x85c4ed49dd8492 0x99c28449df8eaa 0x278600780be84cf)) (q (w 0x278e19b833900bd 0x4224f2c4f70a65 0xe9c24949e780ea 0xea419f49e9875a) (w 0x27b6017804a93d7 0x241a31cc3790c71 0x1854380490785c2 0x30c06780c90e3a)))))))) (q (q (q (q (q (q (q (w 0x10d431c84868c2b 0x275a31cc8bd1136 0x27be3b284bf0672 0x275a4f8c3890795) (w 0x27ce4148859083e 0x275a4fac34f0a2d 0x7343a949f786fa 0xfa41d589df0a72)) (q (w 0xd3c1bf86450792 0x137c416868f0cfe 0x1d643b189d11116 0x1d543b4844b1356) (w 0x11ec1bf833e9117 0x4fc37183cb08fe 0x1d8c31c867509be 0xcc4194447f8896))) (q (q (w 0x17427a83470caa 0x121c244805d8016 0x226c198c437086a 0xf4426e8675117a) (w 0x154c2aa868f08fe 0x1d5c445875b0806 0x112c4d587590e72 0x20b223fc7550ed2)) (q (w 0x1d8c4e8837d1292 0xf2a32ac9ab0eb2 0x1954347838913e6 0x17243b6847f0eba) (w 0x26ac3ac87630b82 0x174c30d447f8ebe 0xe341e74225844a 0xdea32ac34f0c37)))) (q (q (q (w 0x164232bc8d30cae 0x5bc2bd858104a6 0xccc301869b0d0a 0x10d402e843684a7) (w 0x193622a864c80bb 0x1a3a34dc33913ed 0x26ac3ac882d0caa 0x277e1e587589117)) (q (w 0x27ce4d58759071a 0xc644fbc2850b55 0x277e4d589de93f3 0x1c724f9c9f30d1d) (w 0x4b438089fb8d02 0x13324fec1190272 0xb340e2823b0aa2 0xb4c16d8753059e))) (q (q (w 0x195c1c885430b6e 0x30c02e8451089a 0x245446584870912 0x19d433b88bd1136) (w 0x1d5c3b089fd09c2 0x100c3b687690e72 0x1d641c6852d0a16 0x26ac4f9868f07a2)) (q (w 0x20b42e085c90eaa 0x1d7c3ae888b0eb6 0x7161c4894880bb 0x26ac3ac882d0d1e) (w 0x150e1c489ee899b 0x1d4e4d589f10eb1 0x16da355c6ab0ed9 0x1ab4355856b0622))))) (q (q (q (q (w 0x85c4fc46ab8eda 0xcfc2c183ed0a4e 0xff421083a90af6 0x232c3558499092e) (w 0x19d433b8645122a 0x1d4c1e884e10cfe 0x150c27984f713fa 0x174266868f0712)) (q (w 0x17042e487690eaa 0x1d7c4d587590ec6 0x12ec24b405d88fe 0x10d4005832887db) (w 0x159c2d8400b886e 0xcc223fc5850b42 0xd244d643318806 0xe341e544cd866e))) (q (q (w 0xde428589e48a4f 0x232c420847e8d57 0x1ab626e86770cf2 0x1d4e2d3856f0631) (w 0x222e4d586550eb1 0x7143ac49e5905a 0x27f43aa41c59356 0x1da423f876d0b8a)) (q (w 0x19d435086af09be 0x26ac3ac84030c72 0x2164248849693df 0xe244ef44918712) (w 0x26ac3ac89ef0eba 0x21a421a49df8eb6 0x21a61c4885907fa 0x1db4434882b0971)))) (q (q (q (w 0x1d741c487630d5a 0x19d445e889b0662 0x14b428583d109ba 0x26ac3ac87570e72) (w 0x20b43ad89df0ed2 0x1dac3af89e51212 0xdcc42d405d80ba 0x1a9635284de8e73)) (q (w 0x176a02ec05d0d1d 0x16824efc21b0442 0x15a42b685b10d46 0x9c2356c5850d5a) (w 0x20c08649e58af2 0x18e6201863893df 0x100c19886ab090d 0x1aae44d88bd0a5a))) (q (q (w 0x253a4c4c9890ea9 0xdfc41d494f874a 0x27ce1bf83c89077 0x44a41ec83d0cfd) (w 0x27f61e789f9803e 0xcc24ffc0831071 0x137c33a88bd1136 0x137c35586748663)) (q (w 0x280611d85808d57 0x223a501c45309c5 0x36c24b4a058682 0x1d643478389140f) (w 0x12843ae849b1356 0x1d7c02e84af0e02 0x22f44344a098eda 0xf443af84e30cea)))))) (q (q (q (q (q (w 0x1d6402e849b0922 0x107c20648699356 0x222c3ad4a0b92ea 0x145a445c82d0d1e) (w 0x185436147398e72 0xa5c147806302da 0x219c246858112b6 0x191447586930cf2)) (q (w 0x2c332865f116e 0x18442f885f302de 0x1d5c3b0864f11a6 0x2692308c4031356) (w 0x10dc2c085a700e6 0x19e445e89151082 0x216c27184f30cea 0x18441ab83e10a46))) (q (q (w 0x127c3b185c50eaa 0x1da4285852d093a 0xf242e0876b06f2 0x222c20189ab0eb2) (w 0x1d7c02e8a090eba 0x219e2e08a088c2b 0x2e46985f30015 0x24b42798a0104fd)) (q (w 0x169c14285c510b6 0x1dac00583570a46 0x210421b807310ce 0x19d433c88bd122a) (w 0x1d8c30a83d109c6 0x127c50487570ec2 0x100c3af805d093a 0x142c4d5875d1116)))) (q (q (q (w 0x18443aa400b8ed2 0x94c1e583790b8a 0x19e427183d107c2 0x10d432f88b70d26) (w 0x1d5c3b0800b0682 0x17424e849f0b5a 0x1d7444584030ebe 0x28244d587590a5a)) (q (w 0x1a5a005c7690a16 0x2c41642538cc6 0x219c484400b8d1e 0x1d7c44584310016) (w 0xcfc1be83ce8017 0x27d4341836f0cfa 0x1d8c1a781c509f2 0x1d64005805d0936))) (q (q (w 0x170448441c59356 0x2824005875f10d2 0x274a005c1c50eb6 0x2c34741c58696) (w 0xeac19f400b905a 0x17ce201843686af 0x17143aa812d13f5 0x1d7425187010232)) (q (w 0x1d7c0058a0900ba 0x1b0c0a0899480bb 0x185620184348c23 0x1c042e2865d1311) (w 0x2c504805d135e 0x2c3af86110ebe 0xdfc347400b9412 0xf2c1b3805f00bb))))) (q (q (q (q (w 0x1d644f188a910ee 0x184600587631356 0x13c232ec5851159 0x1d8c4f188a90c22) (w 0x2c4d5875902be 0x21dc1a5882c8c23 0x17c00589ab0eb2 0x184600586110992)) (q (w 0x100c24388ed0875 0x254c02e86048cfb 0x26ac3ac89e31152 0x13e202ec00b0ec6) (w 0xcd442d83c906fe 0x5bc29184a48ebf 0x15ec2a985a108fe 0x22f434988cb0d42))) (q (q (w 0x1d7c1a086150cbe 0x100c28585850722 0x4ec14d88568723 0x1d6c1c8847d0dc6) (w 0x1d84225882d00ba 0x1d644f188a90eae 0x172c3aa87631356 0x171c3b585850ed2)) (q (w 0x22a41e643918016 0x26ac3ac800b13c6 0x17c416834b0ec6 0x22a41c884f10992) (w 0x1d8c4d5875913c6 0x172c3aa82130d86 0x1db4308875d0016 0x1164341875a8427)))) (q (q (q (w 0x22a42c285a5105a 0x1d8c4d5875913c6 0x1d542e3876b0536 0x18fc420800b0b96) (w 0x84c0ad81610dc6 0x171c3b587690eda 0x12dc44c415b8016 0x2c4f188a902b6)) (q (w 0x56e3b189ab0eb2 0x1d6a0b0c89f0581 0x22a4225805d0c72 0x1d8c4d5875913c6) (w 0x12fa02ec00b105a 0x1d6c1d284031392 0x174278868309a2 0x1a3c3578915105a))) (q (q (w 0x1d7425481b10b6a 0x26ac3ac89e31152 0x23ec3b487010ec6 0x16140ad85cb0eaa) (w 0x1db400585c70ed6 0x17c1a584f680bb 0xe2425983c9097e 0x22a402e868f0922)) (q (w 0x26ac3ac800b13c6 0x8ec13e405d8ec6 0x2c2e1805c80bf 0x17631482728017) (w 0x56e26f85dd0ced 0x6c625781371365 0x1222109c0870229 0x15a42db43918192))))))) (q (q (q (q (q (q (w 0x155c3c1447f89c2 0x1e0a252c7750923 0x81c3a844b387ae 0x12922eec20d042a) (w 0x10dc3bb8441079e 0x126c26f8675117a 0x1cc24c849707fa 0x1e042ae87748c23)) (q (w 0x45a31cc38f0716 0x184631c80e10c22 0x1e0431cc5530f05 0x1dd43acc38d0d87) (w 0x72c29c475d8922 0x1dfc2aa87828ebf 0x23243bb834f0ec3 0xf2c1e783d10682))) (q (q (w 0x1dd408b80730eba 0x834448475d8922 0x1dbc10384a305b2 0x34c06f801d0e06) (w 0x184630887790eba 0x1d443aec5590f05 0x19a308c6110ea3 0x26c20c825700b6)) (q (w 0x3b4244819d03b6 0x226c18a831701de 0x19fc33a86450bde 0x12cc3ba405b85b2) (w 0x16c27083d112f2 0x1dbc3bc84a30c22 0x34c06f80e10e06 0x19e3be873b0186)))) (q (q (q (w 0x4b438186810e3d 0x1e0204dc1190272 0x76e29f85410a72 0x95e17384af1121) (w 0x1e1220cc5850361 0x22437244b38536 0x1d8e0e482d08bdf 0x1dae250889313b5)) (q (w 0x35e38180d70ef1 0x16da3b6c01d040d 0x1d4242bc2e103b6 0x219e4be877112ba) (w 0x1e1446384630bdd 0x26c03345ef89aa 0x17bc2e488698ee2 0x34c38184a310ce))) (q (q (w 0x743b780e10ef2 0x23bc3bb486781be 0x276c09886e50112 0x1ae435786451136) (w 0x1e0c25481db0b6e 0x170c3b8878711ee 0x1de4433877b0b96 0x7c070876f0e06)) (q (w 0x30c06f80d3003a 0x219e2ab877483b7 0x8220edc1db0d89 0x742ee488b845e) (w 0x17762e587710f06 0x26c2f785c90ee1 0x14204dc4e109ba 0x1a043814899802e))))) (q (q (q (q (w 0xb842db48fb8946 0x1e1c42b87829213 0x7c3b788690b8a 0x1a0438180df003a) (w 0xf4404d86771196 0x1dec47d820d1132 0x1de204dc10f0bba 0x1b140ed809b01c2)) (q (w 0x54403387708137 0x46436288790ef6 0x35a04dc09b022a 0x130a06bc4af0942) (w 0x1aaa0edc5230a4a 0xfec1d58777118e 0x1dfc1e5882b1292 0x1e042ab85550eea))) (q (q (w 0x10439d87730aa6 0x122c1bc85c909aa 0x226c06180e10ef2 0x1e0c1f284e10cea) (w 0x17143c380d70136 0x276a033c0670ee2 0x187c38140d792fe 0x1e1c2e3878501a6)) (q (w 0x26c3c182230b86 0x19c3bd85cb0ee2 0x1dea033c0e10ef2 0x4dc3b885dd8b96) (w 0x19c0698703026a 0x106438140678136 0x1b142e28787028e 0x1dec2f7878502a2)))) (q (q (q (w 0x44c2e481170b96 0x154c3c0409b80ce 0x26a20cc2cf039a 0xc7c20c876f05c2) (w 0x1e1c0a387030f06 0x26e03381130b8a 0x219a30fc1cd05a1 0x13bc2a987810a4e)) (q (w 0x1aae03381130f06 0x18e631c85270f01 0x19c08981190c21 0x1aac3bd809b0ee2) (w 0x88c25788a490af 0x52c0a186c50e06 0x130c2db48678232 0xc5418b819d052a))) (q (q (w 0x19fc33b86451196 0x1df439d877309c2 0x1dec43386e50232 0x44c04d87710d56) (w 0x236c3bc429580ce 0x1dec033849b0942 0x117414a47738d56 0x44c43386e508c2)) (q (w 0x19c355877b0f06 0x1dba14ac09b0ee2 0xa5416982db0832 0x19c42b87830ee6) (w 0x18e41e8809b0ee2 0x17042f78610852b 0x46408b82950f0e 0x26c3b880670226)))))) (q (q (q (q (q (w 0x19e25286ab0ef6 0x16d204dc0cb09e9 0x8442cb429584b2 0x24ac4ed4419841e) (w 0x334275445d85b6 0x1324262833e8bdf 0x83c10881728c23 0xb3c12e82d0841f)) (q (w 0x18e6251889c8423 0x1dd2355c1c9059d 0x14f23b9c4910c36 0x1dcc361477d89ee) (w 0x1dcc28a820a8ee7 0x1dfc3c081cb0a7a 0x1dce3c185550aa6 0x1dfe33a88bd0c29))) (q (q (w 0x64e49e81930415 0x1d643b948578396 0x1dce033871e8eb3 0x1ab23a8c7590ea1) (w 0xb6c32e47598942 0x1d463a884a48cbb 0x219e24688ed0869 0x13402881ad12d5)) (q (w 0x22662cd85b090d3 0x17ca44ec1890409 0x1bf247dc675117a 0x12e424a492d826e) (w 0x24ae495831692d7 0xc360f3825d0619 0x27aa458c8b10631 0xd9424c84970842)))) (q (q (q (w 0x262600e820a92fb 0x241242ec85d0799 0x71c4de4995869e 0x26ae1068206934b) (w 0x64a4d7c18d0501 0xf341e5834f0042 0x22c614688b09367 0x145c28f81a9031d)) (q (w 0x274e121826e9393 0x9224f1c3210095 0x27ae16782d105d2 0x1542269c3ad09a5) (w 0xd3c28f49fb875a 0xf3c4be83ca9403 0x2826070811292fb 0x9fa4e4c34f1391))) (q (q (w 0x6440bb81a50496 0x90c2bf4191939e 0xde429f8538941b 0x14de27b8536941f) (w 0xfea508c5c902cd 0x27d44014a138752 0x25d2401c5030a0a 0x21761a7894910ba)) (q (w 0x8a50ac34f0a39 0x22ac13740f781ee 0x16f41334a178c76 0x7940f6802284cf) (w 0x16f60f5855083cb 0x102a50cc5850b45 0x287624b8a1b8842 0x287424c4a1f932e))))) (q (q (q (q (w 0x12fc4bd8496943b 0x1a8e35185b2897f 0x25ee11e82dd0579 0x288629a83a70a79) (w 0x152511c083086d 0x4ac3644a258062 0x1c5a513c7a90e46 0x28a63cd8733018a)) (q (w 0x259a515c4af09bd 0x16f41674a2d8106 0x5f22deca210a6a 0x5f2517c22b044e) (w 0x19ec34b47958f2a 0xb2612482c89463 0x81a519c0df059d 0x28d6396817d037a))) (q (q (w 0x5f2247c48f12ad 0x1a8c2d14a378e5a 0x28e63d6817c8d47 0x15f451dc6911235) (w 0x28fe2c284b0947b 0xb2a352c6a50b49 0x6941024a4184c2 0xbd44ee41a58356)) (q (w 0x6f449d82ce9487 0x290612d8a40948b 0x291e1ec83e50f99 0x292625084a30e35) (w 0x1b7a525c14f0229 0x1c12526c71908c6 0x1e42527c7910946 0x10342224a518b96)))) (q (q (q (w 0x1c3425787f294a7 0x161436e4a499492 0x198633085f294ab 0x134619a833709a1) (w 0x1e1a486ca491219 0x23c2224a578b8a 0xfc41f9833e94b3 0x281e1c78a0694b7)) (q (w 0xfde1fb833507f1 0x14aa1fcc01d0599 0x1284394437386e6 0x14a6294851894bb) (w 0xc2252fc3ef0795 0x14aa183c30702f6 0x1164378430986de 0x11543fe4a6188a6))) (q (q (w 0x1bb2530ca610df2 0x1b82531c7d508c6 0x100c2464a6588c6 0x298453187e094cf) (w 0x1a4634885b294c7 0x29a63fc84550de9 0x29ae17d82f9146d 0x1602536c1cb040d)) (q (w 0x29be20185f304a6 0x29c60d781a90411 0x19624f3c11b13cd 0x50439546598c16) (w 0x30243ac8750d82 0x4e44524a7380d2 0xce424048a585b2 0x10ac1334481866a))))))))) (q (q (q (q (q (q (q (q (w 0x21d643a8a2684cf 0x195a309c5030c25 0x4e412b432b8656 0x130e27f84c284af) (w 0x13320edc4fd03b5 0x32402d447388e6 0x42f4803e80b7 0x1ffc090871a8003)) (q (w 0x13361c4897c807f 0x219a183c30704d5 0x17a61e5834106f2 0x14aa32bc1330e0d) (w 0xa721b4c51906d2 0x1caa14ec5d30c56 0x62c345452b8b96 0x1b441ed87c48ba7))) (q (q (w 0x18ae170891a87b7 0x288629a8a210aa1 0xd52407c80f02f9 0x17cc3ea4a27871a) (w 0x16143f14a758fca 0x29e62e587fa94ef 0x228e4b688a30b69 0x5f253dc3770029)) (q (w 0x9aa53ec2eb05d2 0x22c13f4a7f8b26 0x2a0e201857a9503 0x5f2542c4c912a5) (w 0x91c0be4a878a06 0x2a2e2c288249513 0x81a546c01f059d 0x109c2c94325864a)))) (q (q (q (w 0x2a3e1c6853c884f 0x2a22548c38f132d 0x2a4e16882cf05e6 0x146a54aca4113b9) (w 0x91c284451b8682 0x28840f48534952f 0x2a6e0d783689533 0xf2a54ec18d04f9)) (q (w 0x62c5444a9f8042 0x1c72550c27f0502 0x1564436872f113a 0xc7439988f10aaa) (w 0x1c76115889c863b 0xba451b82bb0639 0x72438e42bb85d6 0x1a46348857c863b))) (q (q (w 0x69652081a5150d 0x5f2436c2f10599 0x157c40a4a41900e 0x3143864aa38ac6) (w 0x6dc1024aa5819e 0x1d43764aa782fe 0x4cc35e46ed8106 0x33c37e4aa9826e)) (q (w 0x1dc3bb4aab8192 0x1b42556c6ed0dca 0x5f2557c123024e 0x20c13947f58fea) (w 0x2ace10a83169563 0x154255ac1bb0579 0x198c53a43b18762 0x28362018a0c956f))))) (q (q (q (q (w 0xafc2bf84850b69 0x121631886931196 0x86c2d986371569 0x2ae616d85530ad6) (w 0x85e4a182170f65 0x2aee410887f0f61 0x8d24bfc97f10fd 0x8d6028804d035a)) (q (w 0x228e17384a91145 0x42a0b0c1610915 0x168a55ec0cf006a 0x12ac3014abf94ee) (w 0x269e14d89a69583 0x81a561c3890fa5 0x2b1e0e48ac59532 0x2b262d682db0f1a))) (q (q (w 0x4e439386810e15 0x1f7a565c119025a 0x19ac3854acd8aaa 0x171455f87e08cd7) (w 0x12b4255864e957f 0x176c14c85a28957 0x16cc12085670a8a 0x18fc46584851082)) (q (w 0x9062c282db0c7a 0x634345817706d1 0x90443f82851182 0x1d0c3eb85430fa6) (w 0x16b418787db09e6 0x2b340b786870fba 0x1f043c685c70fc2 0x2882120c7df0aae)))) (q (q (q (w 0xaf40e88485836e 0x15643ad4acf956a 0x9063ef824115a3 0x2b42569c38f0a79) (w 0x13cc1208ad5958e 0x9063ef87dd0b5a 0x150c2da84a10fa5 0x2b3c2d684f30aee)) (q (w 0x1f7c2ab85590f82 0x182c3ee85ad09e6 0x15de566816f0d0e 0x2b0245dc45f1175) (w 0x232c2bb4ac1895a 0x1f5431d863d109e 0x15643ef457785b6 0x276a56cc75b15af))) (q (q (w 0x9043ea85771596 0x13cc56342418f1a 0x2b6412087dd0b5a 0x4e433587268483) (w 0x163a335c119025a 0x277c2c282971386 0x15dc2e387df0fc2 0x5bc34387430fae)) (q (w 0x18f44658241159a 0x1d6a2bbc63f1082 0x1e343ef8ac7042a 0x16b427985771387) (w 0x2ae22bbc2410fba 0x2b2c18a825904a2 0x1f543ef821513be 0x182c3a187d70b8e)))))) (q (q (q (q (q (w 0x21cc3bb425185b6 0x2b3c4bd85190476 0x1aa43ec85e50312 0x14d42d181b70382) (w 0x1f6c279853f0ae6 0x1a1c30587dd0b5a 0x1f7c3ad8acd02de 0x8f43bb4259849e)) (q (w 0x14842f28887159e 0x9642c786a30d72 0x1f7c4ef8585052e 0x1f6c27987430fae) (w 0xb6c30587dd0b5a 0x9042bb82510fc2 0x1d6c566816f0d0e 0x94410a87de84a3))) (q (q (w 0x16b427989c30482 0x1f7a120c2410fba 0x90612082518aa6 0x119212cc18d0411) (w 0x63454d40998132 0x13cc232c259110e 0x15de2e08acd0fb6 0x116c22f839f0c05)) (q (w 0xe7e2b484e309c2 0x2455a81710309 0x22ac494824313a6 0x1ddc0f88171909e) (w 0x170418785771182 0x182c30382410fc6 0x18ec566816f0d0e 0xc3c2bb88c10632)))) (q (q (q (w 0x170c3ea8acb0b82 0x274a351c2410fc6 0x65c1b4887382fe 0x1a8c16b82d50bb6) (w 0x1f5c18c863b1156 0x2b2c3ed84f30e86 0x23043bb85c30faa 0x1f8c2e0830f0aee)) (q (w 0x2b340b786870482 0x1a8e0048184832f 0x18ec455887d04e2 0x277c16a823d062a) (w 0x1a1c30381970442 0x2b343a187d702de 0x2b2c0f887e10fbe 0x23043bb85c30faa))) (q (q (w 0x1f8c2e0830f0aee 0x1e343ef85530482 0x218a0cbc7df15a2 0x8ec43e823d82fe) (w 0x16ec31d82cb1156 0x1ddc46085350632 0x1f6c27984650392 0x17043f0830f159a)) (q (w 0x1f8c2e187d50cd6 0x65c3ef8ad10482 0x24d43ad42418fba 0x1f74120820d042a) (w 0x1f7c2a981970fbe 0x14645388368832f 0x274c3bb42418b92 0x13cc120817f031a))))) (q (q (q (q (w 0x1d6c4558acd0fb6 0x65c3d287df0ab2 0x2b3412087da8aef 0x90c567424189e6) (w 0xa4414485db05be 0x15dc120818d0eee 0x5bc3ad86870c16 0x213c2a985590fba)) (q (w 0x1f6c27987430fae 0x17243f087df159a 0x65c3d285c50fc6 0x16ee44c84dc8aef) (w 0x148c2b685671582 0x154c0b786851432 0x148443985188c0f 0x1f5c3dd86068a43))) (q (q (w 0x1f7c2e587d5159a 0x17143f185c90fc2 0x1a8433a81970f4a 0x1d6a303c5770d5e) (w 0x9063ef85590482 0x2b042ce83e10ae9 0xb7c2a285b70b66 0xa4414485da8b3b)) (q (w 0x9040c6875a8c17 0x1f7c56687db0ab2 0x1a1c2ce860b0eee 0x1f5c3dd816f0d0a) (w 0x172c3ea8acd0e86 0x1f843ef85c50fc6 0x1a340cb87a50b92 0x154c30385770d5e)))) (q (q (q (w 0x2b543ee42418fbe 0x1e943ef85c509e6 0x944120878d032e 0x9462e48abe8483) (w 0x128441d87650fa5 0x76410e891b0d9a 0x163c128819d0bb6 0x1e342bb86a10d5e)) (q (w 0x1d6c3e08687158e 0x15642ab87dd02de 0x1f5c2a9856b0ade 0x1f5456684f30e86) (w 0x1f7c2e287e30b96 0x65c3d285c90fc2 0x72c51041978482 0x6342d4868b02f6))) (q (q (w 0x2b1c2aa87db110e 0x154c3ee41d98b82 0x1f6a0ecc1d9043b 0x7660ec84650aaa) (w 0x15a4299876b1585 0x9062ab87c10a7e 0x16dc25085430fa5 0x1e342ab87c10482)) (q (w 0xc5c31e88cb0fc6 0x17043f18ac71592 0x8742e387d51596 0x14d40db897a8483) (w 0x149429f84150986 0x16cc2da85a50a46 0x232c4208a770b46 0x18ec31e863f109e))))))) (q (q (q (q (q (q (w 0x2b1c564878d0626 0x1f843bb87430f76 0x94610e85ad0482 0x126c2df82d302e1) (w 0x138430786170b06 0x159c2b4839f0b46 0x1e340b8c53f0aaa 0x1eec29f85350392)) (q (w 0x210431d81f10fae 0xc64321867b0c7e 0x1f8c2e187d51596 0xf44293439f8fba) (w 0x14842ab87c10aea 0x19042f0863b1156 0x1f6c3ee8acb0632 0x72454744c38aaa))) (q (q (w 0x155c3e084c30f1a 0xe7c3ee85c30faa 0x230412885530fc6 0x7643bb82410fc2) (w 0x37428641d98f4a 0x7660ec8ad08483 0x16bc42c83fd0af5 0x1dac27087d30936)) (q (w 0x155c3e081970ad2 0x9464ed86430cf6 0x232c42089a90b65 0xe7e189863d0c7e) (w 0x1f6c261c18d12b1 0x76a286c7dd0aaa 0x246c2d985a30822 0x18f431f88cb1082)))) (q (q (q (w 0x14343ad41db8626 0x128442c87d28a1b 0x18f446585b70936 0x1f54565825113b6) (w 0xff453b87e10b8e 0xb6c12185810afa 0x1f8c2ab87c1032e 0x1f4c120870a84a3)) (q (w 0x90624d84a1095e 0xb4c17389c10e15 0x138433f8645062e 0x218c4b18241111e) (w 0x155c3e087a51596 0xb4c1cf424183b2 0x29dc2be823b0596 0x1f542e387e11182))) (q (q (w 0x9443c681c90482 0x24543d281970fc6 0x166c2ba42418eee 0xf84324425189c6) (w 0x1842c3825107ba 0x5c42c0857d0012 0x1eec121892913a6 0x22ac0cb87430fae)) (q (w 0x1f842e187d5122a 0xbc43ec40098b82 0x21f411d82cb05ea 0x724431817f0312) (w 0x178433d80090f1a 0x18fc32086431082 0x1f844608acb0632 0x9042e185c10faa))))) (q (q (q (q (w 0x1f7445585550fb6 0x1e9428687770eb6 0xb2c16981da8013 0x15ec2be823b047e) (w 0x65c3a187bb14ee 0x156400440618fc6 0x5c629684f88013 0x1d6a004c1d90012)) (q (w 0x15542ac87db0986 0x21fc2e381979182 0x1f8c004863b0f4a 0x76c56587d483b7) (w 0x2431d87a513b6 0x36438541db8fc6 0xc5c16982e7059e 0x15643ad81c90cd6))) (q (q (w 0x9060c68862847f 0x199c20a809904e1 0xb2c2ed85b10476 0x14942b385230c52) (w 0x1a6416982e305ca 0xc4c18c85a30b4a 0x9043bb88c100c2 0x1f542e387e114ee)) (q (w 0x1f6c3ad81c9047e 0x1d0c3eb85550ab2 0x1abc350863b0f4a 0x76c3c687e30012) (w 0x65c18c40618fba 0x2431d87a51596 0x1842e085c30faa 0x260ec81710fba)))) (q (q (q (w 0x8543ad820d14d9 0x263ee87a50012 0x22030c83b0ec9 0x128427040098aa6) (w 0x154c53687dc8133 0x80454c821c82e3 0x1f6c0b8822b06d2 0x242e285c90aaa)) (q (w 0x5c6518857c8013 0x1f044ac85150c35 0x13dc10e80090aae 0xf2a004cad10012) (w 0xa1402f419787a2 0x243ef405f831a 0x7661c583ca8013 0x45a0edc1890a51))) (q (q (w 0xf9404c421d8186 0x5fc03988e68133 0x90604085ce847f 0x1922128c0110c21) (w 0x107402b800306c2 0x137c27085b5073a 0x3bc076810b0212 0x17642f1867b0d5e)) (q (w 0x12bc15f8635109e 0xe4202bc2e1018a 0x104c2c840ed8946 0xd862ff859685c7) (w 0x23a21cec68702dd 0x213c474439f8186 0x284c1e543dd8c76 0x32c2e743e19056)))))) (q (q (q (q (q (w 0x90603d82408827 0x5ba0d8c2e10361 0xb8c2c0441d8be2 0xb8e34e816f0afa) (w 0x14362cb85db0be2 0x1c9a171c68705c5 0x744be4521955a 0x7a429c45238a7a)) (q (w 0x6dc479452583be 0x6ce0d989908a53 0x9f20c3c1870d15 0x292a12ec25d04c2) (w 0x257c55e4261810e 0x240440a45758942 0x1c0a2c3c86f0aef 0xc34167458f851e))) (q (q (w 0x1646201857e861b 0x16da2cdc0d91525 0xa1c10786030736 0xe6e2c286b0841f) (w 0x7dc2cec2090015 0xc620fbc20d02fe 0x1aec4c545a9843e 0x12842da45af8106)) (q (w 0x181e2a685388bc3 0xd0c22883d51191 0x185e2a987ee8687 0x19062ae85530f99) (w 0x4a333c6ad0e65 0xf5c36c437786ee 0x1982335ca470d96 0x8a4103468b8942)))) (q (q (q (w 0x188425986e48d1b 0x18844a286e88967 0x2ab403c86e08d3b 0x157437a46bb8862) (w 0x1dc01e810c8d9b 0x1c0e3298328807b 0x27ba3a1c5590e65 0x15643e6475b9172)) (q (w 0xa3c36247658aca 0xe3c29c46c58db6 0x1e9652e87368eef 0x18ec16081f5062d) (w 0x7d62fb85f50c62 0x21c40fd81fd08b9 0x117616d80cf03ea 0x13f628084fd0b41))) (q (q (w 0x1eee3e980830ef1 0x4b418c88af1561 0x17e40fc86248fa7 0x5f4544886c8c4b) (w 0x1f6625088248fab 0x3fa3edc03101fd 0xab44f047e180d6 0x2056012804c855b)) (q (w 0x21b609c81410d7d 0x21ce14784530b4d 0x221e17982ef146d 0x1f3a2c7c58f0e31) (w 0x1c2244cc775051e 0x100c2c048c18272 0x25ee27989458486 0x1d2c40487bf0bd5))))) (q (q (q (q (w 0x213c357891a8bd7 0x208425087ec9323 0x34606884ea9353 0x1c1a466c8cd053d) (w 0x128c38349c38242 0x77e0ef817c93c3 0x1afa509c1210e09 0x1cda50cc1210256)) (q (w 0x24b4360403f807e 0x141c0be492d9432 0x28c6283899a9433 0x15d2523c11d0e1d) (w 0x4fc3d945758256 0x49c3744a4b8dee 0x4fc3704a5d825a 0x48436f4a71825a))) (q (q (w 0x4cc37e4a77824e 0x5f253bca770dc2 0xf5c4b74a9b9016 0x118c3e7403d807a) (w 0x1fa40be496f8dd6 0x2ad6231879c8fd3 0x1afa369c6d302f9 0x2aa655486df027a)) (q (w 0x2ae637d8463104d 0x1f8a55acab50dcd 0x2a6a3f1c6fb08aa 0x4f43704abd8462) (w 0x49c35e4abf8256 0x1c5a55fcabf0d82 0x1ba561c6f70266 0x2b2607e8103085a)))) (q (q (q (w 0x257e250895f1071 0x203a13fc09104fd 0x8c4193480f8b92 0x27c43474acb82ba) (w 0x2b363b281f107a2 0x17f403b884312c1 0x138c33a88bd0cfe 0x210e24d8acd0e86)) (q (w 0x210e42181270e85 0x10e41a089310d1d 0x137c33a88bd03e2 0x1d0c3b2884300ee) (w 0x1724333873492c3 0x199e4218961024e 0x49c3e8803d1049 0x210e2ac8824807b))) (q (q (w 0xbe43f446678cce 0x257c3e147e985f6 0x15643f7495f8f16 0x257a4b0c6670942) (w 0x49c333803d0aca 0xcc201ec07708aa 0x1fbc3df874b12c2 0x11543338127104a)) (q (w 0x157c2b1803d076a 0x22e441c403d8ab2 0x171401e46678be6 0x140c544827e807b) (w 0x9fc07189c684ff 0x30c0cb884884ff 0x9fc1508a87138e 0x1d9434783890a86)))))))) (q (q (q (q (q (q (q (w 0x10c4093809703e2 0xf601e807708aa 0x65e412868b0fdd 0x49c01e827f8ab2) (w 0xf62e2807708aa 0x1a2e0bb85d309ed 0x7c43b285430d1d 0xf4153868b0862)) (q (w 0x1dc22a812704fe 0x244550468b8b8a 0x5e40ba854309ee 0xa9c21880970d1e) (w 0x49c0f8876504fe 0x1a2c01e807708aa 0xbec565403d8b8a 0x9fe17d89b080ef))) (q (q (w 0x1812345c6550ec9 0x216c18489cb0716 0xd3c40189f50e72 0x1a2c34743098a16) (w 0x1a2e0f8882d03e2 0x174a01ec03d0012 0xba41fc45d382ee 0x16f21fcc2471206)) (q (w 0x145a42dc9c7150e 0x244429c45178a0a 0x257e0f8882c9207 0x208a4b0c34f088d) (w 0x2a262e489c78ab2 0x1e3a565c1cd0a79 0x5740804a4f949e 0xf601e8742959b)))) (q (q (q (w 0x1cca567c5550e5d 0x10fc1a84ad18aaa 0x2b562ac86f686a3 0xbec5438a191335) (w 0xe243f74a1985f2 0x8dc36c85250aea 0x1144f8423783e2 0x126c25081050fde)) (q (w 0xb7c0cf829c8aeb 0x210448d85a10b4a 0x137c33b86791196 0x2af412780690aea) (w 0x20244118a8b046e 0x1d94412879b0e96 0x174c50c83270ab2 0xf42e48ad502b2))) (q (q (w 0x240a0cfc26d061e 0x3f400f8979003a 0x2af403b8069004a 0x4ac2ac87650db2) (w 0x56450c8327033e 0x67e01e8ad50ba6 0x56e25782e102b5 0x1e6c41187170242)) (q (w 0x17240cf8559104a 0x2b520cfc1f10d1e 0x114c4e34237807a 0x1a4125429d8012) (w 0x15d60458a810176 0x15d400484531511 0x2f22bac44b02b2 0xd34125801304be))))) (q (q (q (q (w 0x240458a81088e 0x8dc22589c708a6 0x2f62e485d3033e 0x111405d842300e1) (w 0x58c14e808b1502 0x8dc2ba85c9017a 0x1bd2038c19f0896 0x7c434740bd8abe)) (q (w 0x1d0c038895e833f 0x1c41548ad480e3 0x146201ec5c5007a 0x1a3a038c18b035e) (w 0x62e0f882ed1382 0x25e4193882b1309 0x2a6c0f581e90a9a 0x7341fc853910b6))) (q (q (w 0x15643478765071a 0xaa401e84d503e2 0x286c548429d846e 0x15643478197136e) (w 0x1cc045800908a6 0xa740ba81791542 0xaa4544803d03e2 0x1c440be4179846e)) (q (w 0xbb40ac8326832f 0x5e60bc895e846f 0x4840c585590e2d 0x1d0c2e2803d02f2) (w 0x1bdc22a87de807b 0x62e53487dc82f3 0xa7636f84550e15 0x1efc3a583310fdd)))) (q (q (q (w 0xfe656b85650ab2 0xf42a6c1470d01 0x2a2c0d886d88aeb 0x1564412879b0e2e) (w 0x1c2e2e481b1938e 0x266c335853f1399 0xa042238515069e 0x293455a8a63011a)) (q (w 0x1354385844b1572 0x15d4554803d0b92 0x7c441681f10d1e 0x15d40a886808aeb) (w 0x1564561470b807a 0x216c2af83f890b7 0x282426a890d14c6 0x23408a43f982a2))) (q (q (w 0x216c2b183f890b7 0xf40a8870b0b92 0x53410943f98aea 0x521fcc03d07f2) (w 0xdc6025805106e2 0x442191c32307f1 0x1a040d8411181a6 0xf426a885b14c6)) (q (w 0xc8c1fc82ab0552 0xdc42ac8abc8363 0x6c40a88113002e 0xaa401e82a1054e) (w 0x6d453d41b187f2 0x7b60f683b08543 0x1aea10bc1f1042d 0x8cc55e42a784da)))))) (q (q (q (q (q (w 0x5160a286808553 0x15a122c4ff0489 0x53444640578242 0xc8e16d897e8557) (w 0xc7c16781cd0d1d 0x6c406f81f10362 0x6c401e88cf007a 0x1b3c25186be807b)) (q (w 0xf62e2803c8363 0xaf218fc0c90c71 0x32438d43b183ae 0x1e3c254870487f3) (w 0x15d62ac8a7889ff 0x15d231cc2f90fe9 0x7ac510403d807a 0xda60c683688aeb))) (q (q (w 0x1aee3fd85550fed 0x1c2e3c684530f21 0x1f2440b85610f99 0x1b44523872a8f1b) (w 0x128426f47c9925a 0x261608d870e92ff 0xc220c3c177030d 0x6a64fa8a010352)) (q (w 0xb84184c0c5057d 0x18ae254862a936f 0x1e5a50ccacf0e65 0x1fea3cbc79b0aaa) (w 0x286e41187df08a6 0x2a385c70b0f39 0x15643fd403d807a 0x291e095895a9443)))) (q (q (q (w 0x2a62403c553100d 0x171401e85870396 0x240c2934a4d89ee 0x155440c4903871a) (w 0x29b42c348199046 0x293601e8a4d14d3 0x1fea53dc553103d 0x256427c4a818aaa)) (q (w 0x293401e818d08ca 0x11962ab8822807b 0x78e10381e306e1 0x293652e8a710e45) (w 0x13a09ec13d0d91 0x173207ac05301ea 0x2442544c03d09aa 0x81c29b83cb03d2))) (q (q (w 0xfb2548c1cb071a 0xbd43ea4a9981b6 0x70c3ea4aa1859e 0x229c19f47d59542) (w 0x126c4c748a78692 0x263e24c849707fa 0x2209ec13d0dd1 0x2a862258453088a)) (q (w 0x2a824e1c9c30e45 0x2a3c3c64ab987fa 0x1141fd4a8f8b0e 0xf2c41580230a96) (w 0x72c1c68537040e 0x2b4a55ec5870f1a 0x135455e4acf8396 0x161a544c82d1512))))) (q (q (q (q (w 0x2a2400e801f0efa 0x2a260ab80fc8efb 0x19e432288410ea5 0x15b434f46798cfe) (w 0x19e633c84e30ae2 0x1bf234fc9e10f4d 0x1d4e4e18139025a 0x270e3d1812d0e49)) (q (w 0x27863d7812d0e5d 0xdd605d8375016d 0x260a55ec0110099 0x123421a84e306f2) (w 0x17d447588b70cea 0x2b4e43885f70bf2 0x2a56bc55b0f61 0x2b5c3d74ad99546))) (q (q (w 0x2b6e229800895af 0x2b122d4c2990b51 0x15843d14ac58396 0x4fc35e4add8f5e) (w 0x4b451c4adf8282 0x2b8606c87529473 0x21b438381370d91 0x2b8e09286ea90db)) (q (w 0x287a281c5031461 0x38446d4a1f81c6 0xce41d389d691b7 0x145e28b8738874f) (w 0x23a20d9c1b30ba5 0xe2c50f45d38d4e 0x23a435385808e73 0xa9e15385208d4f)))) (q (q (q (w 0x17ea290c1350d79 0x4ec35f45fb8112 0x148436f49d78262 0xe6e173839a8a43) (w 0x110a4dac0e11369 0x7b429b4a3186ca 0xcbe197847895cb 0x1dc223cc9d70a41)) (q (w 0xfe43f945218d3a 0x1a762ab881c87f3 0x47c35f49d78c82 0x33c24446bf8252) (w 0x2ba641c896515cf 0x2afc3788aaf0e55 0x270e4e187c4955f 0x2afe3fc812d0f61))) (q (q (w 0x1b5a575c12d0f4d 0x2bac3944aed8282 0x2afe55f873095d7 0x2bbe394811f0e19) (w 0x1c1c374811b0e45 0x2bc609286de8237 0x2bce19a8337099d 0x1b42576caed0ff1)) (q (w 0x2b7e56f86f10276 0x1f2a57acaeb0fc9 0x2bc257bc64113ae 0x4a43654af1823e) (w 0x1caa57cc7a30e4a 0x1d4c3d4870f023e 0x22d645a810895f7 0x4f656f813d0f51))))))) (q (q (q (q (q (q (w 0x1eca460c8c10f45 0x4c437e486b90d6 0x46e08d8af10dc2 0x25b6384896d0e49) (w 0x133a06ac0d51231 0x1b0219dc33b067a 0xc6248cc6fd026a 0x23043e249ab9356)) (q (w 0x1c5c09c87fa9183 0x1ff4096873495bf 0x1afe35f891895fb 0x191a48cc93f0f9d) (w 0x272a315c62b0c6e 0xafa31bc611150a 0xedc426493f9322 0xef427043b78782))) (q (q (w 0x226c2fe86750216 0xede1db848b0ce2 0xa0c142823b0c5d 0x2a141c18d135e) (w 0xa9c38f462f840e 0x52438342a7955a 0x264617088e6909b 0xe4245cc8b90875)) (q (w 0x23ac2444aff913e 0x100c4b64b018bee 0x1f063e087d10f86 0x14f24b6c0370219) (w 0x1812581c1c9151a 0x9407f4b0586fa 0x18de25b8636960f 0x83412cc2590015)))) (q (q (q (w 0x61a559c3171566 0x1943244b098356 0x16432440658822 0x11408240598836) (w 0x104606f861e808b 0x4121d5c3ab0a71 0x106e2a881ed03d6 0xc407f80b100a9)) (q (w 0xf3230fc4f108fa 0x255c222464992c6 0x1ea4254884c92af 0x23ac243484d8942) (w 0x1241fd465f8cbe 0x2c3612185ae9617 0x10ea587c6b30871 0x174c506425384a6))) (q (q (w 0x25964b2848c8ba7 0x2a588c2430f35 0x8450f4b138416 0x1ba403c8770962b) (w 0x7740eb82c0962f 0x12ce259852083bb 0x1f520e7cb15039d 0x19f43c7452181be)) (q (w 0x1d409288b0962b 0x26ae0e489aa9633 0x6ea44cc8990f45 0x7541ca837b0cb2) (w 0xb0c15f8ae7091a 0x1a6434b85e50cde 0x1a320ddc0cf0b02 0x47c384437b8382))))) (q (q (q (q (w 0x1a3606389e68cb3 0x1f6a4d5c9ab0015 0xbb416744c98992 0x6f411382068fb7) (w 0x279e1f284e0837b 0x187258dc4a30915 0x167c50646018c02 0x18a40418a231252)) (q (w 0x19b434a88b70ce2 0x1144327461d8806 0x23ec271466d889a 0x32458d48fb88aa) (w 0xf7c1f188d29637 0xf341b3894e87bf 0x172401e43678796 0xf8e4188314807b))) (q (q (w 0x94630f825100a5 0x20520b0c2db02c1 0x11f427886110022 0x8a454d80690992) (w 0x1c5c1f78251045a 0x49408f86d90dee 0x1ecc40581190252 0x1faa128c1130e66)) (q (w 0x1cc33e861f8aaa 0xd2c1a480b90012 0x126c30884b70022 0x1a4264847d09e2) (w 0xd0452f837902fa 0x134233ec3ef079a 0xb4418347eb8716 0x9e44d9809485a3)))) (q (q (q (w 0x1e9a168c0bb05a2 0x2aec3cc430795de 0x121c33886450aa6 0x26cc00483070806) (w 0xb4414289210546 0x5f4010838d0416 0x252c19f842b085a 0x126c1d283670fd6)) (q (w 0xfbc52f83790b86 0xd9e128867d0226 0x197e30a84030cbd 0x39c40ac5530e29) (w 0xc1c32f840310ce 0x11f4004866906fe 0xd9c278844b08e2 0xde408982510cfa))) (q (q (w 0xfbc1e6834114be 0x1c5408f87b081cf 0xd9e23e84f084a3 0x197e3ce828f0f11) (w 0x39e1f7897901cd 0x11f2334c3ef12f1 0x22d233eca5f0702 0x20c60418b15154a)) (q (w 0x1e043b785410645 0x20c43c188d10ee2 0xa8c4d9800911e2 0x10b416882851242) (w 0x44308833f0856 0x6c105804d02fe 0xd041bc85c3153e 0x126c33480e7079a)))))) (q (q (q (q (q (w 0x297c1f784f1074a 0x834117867d02fa 0xfbc293822d0452 0x12dc3f5894a81cf) (w 0xfbc1be847d09e2 0x27e407342a38b86 0x1a3a073ca5f0546 0x39e52f80e7071a)) (q (w 0xa8e3da811f0e31 0xb463f780cf0f35 0x2a191ca5d0f51 0x7344dd437d8ec6) (w 0x22844db43a58822 0x10e4359892888fb 0x24a445789d88cd3 0x1b9c03c88fa8cfb))) (q (q (w 0x10e23b1c78f0f22 0x72c29e43c38786 0xe2429147eb871a 0x20c61c4882a8a47) (w 0x22d6146807511f9 0x72410381a310c5 0x23460e68a3290c7 0x27ba022c0490089)) (q (w 0x10da490c0831172 0x49c37946098c12 0xc8a4d9c72f0fee 0x1bc43958323824a) (w 0x225c2f049b7949a 0xe8c1d549bb862e 0x27444ea80908757 0x29360bc87fa9467)))) (q (q (q (w 0x284601580271421 0x44c0b3830d009d 0x2a4a027c0df0542 0x59e0e180df0a0a) (w 0xf1c0b3803d009d 0x70c2e38a110046 0x264c282852102fa 0x44c2c3851f0a32)) (q (w 0x37c0438279048e 0x2a027caf709f2 0x243c48840878ab2 0x149c1c685c10a72) (w 0x73404387690eca 0x9e4027895911a2 0x59e1c38538809f 0x1caa186c3ab07e9))) (q (q (w 0x8544dd43878f4a 0x1cac39187370e52 0x1bf439b82e70e66 0x36458342158e46) (w 0xf1e08c8afb10ea 0x16aa1fac27911f1 0x9dc03580a5152e 0x10bc23485aa8a33)) (q (w 0x91c28c809100de 0x12a217c04f04ee 0x2a4c01281b5035e 0x46457d887501b2) (w 0xf6c3fd41af8a0a 0x1d9400543db8cd6 0x243228cc3f50a0b 0xf3a28fc0e301b2))))) (q (q (q (q (w 0xe3456584f70a22 0x14861fa85190d1e 0x160c10a89bf1441 0xf441d58a330b56) (w 0x270406189790a3e 0x14e42838073059e 0x8a10ac1cd071a 0xd3c50f8215058e)) (q (w 0x2b2c0f684f70a3a 0x9dc0e6838d0a72 0x17042e3851904f2 0x13c2e483f50016) (w 0x941fd41ed8a42 0x20ac1e58023005a 0xfd40f6868e842b 0xcec41485aa83db))) (q (q (w 0x10bc1c583c704ce 0xbcc0d78215046a 0xfd42e08277058a 0x9428c80d90232) (w 0x171c0f68afb10ea 0x133a0d7c5c9009e 0xea4045842d039e 0x2b2407e81c3153e)) (q (w 0x6bc16789c10206 0x2bec43a80d9004a 0x17041fa81ed0232 0x13c12385c90b8e) (w 0x24bc2de404f8a32 0x9e0138370835f 0x289a0e7c6610fdd 0x24e20f6c08d0986)))) (w 0x25e210ac151045e 0xf3211ac76d0092 0x123c3cf0746 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,193138595101796551330933891078),(4,1753174),(5,1425454),(19,6494033129051012661393),(30,1581239),(31,9298167906338033598497),(34,66498631664601462463430801),(39,1121499123834839191),(43,2535548817783202240660741470543901),(44,2028471240184721324206693776793606),(45,58654213782778251633642296189116481565),(46,1950089428668301334),(47,1040432130981044275),(48,9298217483321558556817),(50,2028471242300489109524074929020934),(51,12215115830),(56,1040455771018895529),(59,869295894763380881),(67,1425521),(76,106390084321065885076029457),(77,123615100291544634567647238),(94,128653061382168),(104,122407096840672632358789126),(106,968376734893449369),(107,309517654212968340240143351840),(115,68917073685209472639901841),(118,12765583798204147130397),(122,7674696811760307019912),(123,8154370701173644828826),(136,87971601817750),(141,864778000343957537),(158,1008911879848984609),(162,10671595665),(169,123709487833241),(173,37783396411920545747304477),(176,309512818472836928721450778650),(179,129758144340138),(182,11289668611578937106450),(183,194620672491619),(184,194071587733554),(185,14905419600110310195234),(188,963853890657984601),(194,10847144907794660253702),(195,837770698043023529),(197,8634085150470546735193),(200,1035930181158944918),(201,126456052441258),(203,810742502202245148),(207,1916975),(208,125732122414916735919767560),(210,8375664084311025746090),(212,1117019716349255887),(215,1135036313881764010),(216,8043483056850581823504),(217,1040455771220271273),(221,2150178081740865013046400839434271),(222,106115422871725),(226,1121523315976560841),(231,539775710630457739322631389206),(236,14698545359),(237,1121523315976298665),(238,1414190210337841178),(239,1026919682966642856),(241,53199193202684587280629905),(242,130305685299354),(246,8670902060383414247575),(250,86742825904327641916506138),(251,3288653839),(263,2329486767356351424437063343924869841002446768916767563810),(264,102816485294234),(265,100616052662425),(266,106114617434257),(267,105562780344367),(270,10671538203),(274,2271877479334687806636249575604240),(282,932341340938920081),(283,7121285486749087408281),(286,129205167054887),(287,50478224155869445255217178),(288,14351864157160289329175),(290,277331515939597768003812868140),(291,13893214406),(296,8633941003393546067999),(297,1670883296013762582),(299,4612122915974116933661),(300,127005875372078),(302,103916131229862),(304,123707340349593),(319,1026926830597505181),(321,4685689757393953241241532473016346),(330,14020088496554242416693),(334,7895909108658951888924),(336,15637610633),(337,9150449837458353037343),(339,963870386419859479),(340,869293696008462448),(341,118210453299353),(342,65288746528717261354746001),(349,869298644481982494),(356,6936818044912748806298),(360,981886980864598043),(369,1010270902270517678032560750642),(387,8043645194137707954209),(388,11584825526706189361181),(390,8670978635872811417770),(398,8671010152272834715817),(399,29319808829438023770046493),(401,8265006119715432816665),(402,106114617524385),(404,12027736546106405347334),(405,32040223946947669793529928),(407,3911169165216524156934),(408,144296673199045706213600313230392679481376),(409,14794739153262386675778),(417,3579060206902842753046),(419,32039412254177977467813894),(424,119310837670039),(425,8486475169637500305608),(426,126458200187082),(427,1067478470241165512),(432,10884029392041627942946),(435,68917073743773313178796185),(436,9150625516330956480680),(441,136355079987368),(442,55616786528941771532173456),(443,128104380104841),(445,129204361732241),(446,1058448728715903022),(451,9298167939323516395550),(456,12765561280206010277917),(459,32947139645564276338475014),(461,37783396389389903025405981),(462,224307486441571),(463,1414215499172503607),(466,1058448728984379546),(467,1067474072664457421),(469,129206643695786),(472,11585046203638290464813),(475,29319845736435318991872026),(481,12617969311018599497743),(493,123159127916625),(494,1445688469694636058),(495,117269494288329120636485649),(496,1008927826459050128),(497,19647258430245742634549270),(502,8412701696994047139994),(507,123159329751184),(508,9298140883638609731611),(520,129205167079583),(521,117570471193471488694116358),(524,117269494144196338226946082),(525,76171071383316655280201876),(526,213862125977699),(531,138555110105305),(551,122408203798455938494070850),(558,37782289463144991374442527),(562,16643981391),(567,1121520016703504534),(569,1121516168412782793),(572,702645114417717281),(574,10588994080701652656157),(575,940940819941210074808477777952),(576,1008925627905581208),(578,1135036313881641003),(583,14832787611),(584,12214460470),(594,13825916982),(597,123315045737123898500644930),(600,4612208486017445355549),(601,1116998272919207993),(604,1139536064883155144),(605,1026942225773822109),(606,9335079442422691348680),(607,1135036313882026186),(609,129208119910575),(611,1139536065151606984),(612,68009641239055374371422353),(613,1139536064882999453),(614,1058471271456170138),(616,1135028616763613340),(617,9298226489421435928732),(629,1823994135250616326),(630,1666395640714379335),(634,1842008533760098310),(635,1884387),(636,1917155),(638,206716307021912),(639,8043618171438351753274),(641,1925349),(642,1687726),(644,138554908508340),(646,503638508511075218679651362702857299361826),(651,1117019716349272262),(653,1040455769877454919),(657,1058471271926030543),(658,129206173704365),(659,15772287183),(660,127005875363883),(661,106113476067358),(667,1062978720112394410),(673,9298217483321558614223),(676,1769950939722170374),(678,12953313437),(679,138554371817644),(680,138554371571884),(698,9298226495469085237418),(699,15705358442),(707,1917158),(711,9150404801458388541468),(712,1666395639909113906),(713,138555110105300),(714,136355885252788),(715,14315123789751604543522),(717,8412557571358597644445),(718,11812519982),(724,11806461178465904492561),(727,26296202859679909463449626),(733,7708187196958688130282974519984208),(743,1751936541212688390),(744,1666400589724663858),(745,35062206468091818094813210),(746,262473513392659557448776220706),(747,3514649),(748,3514653),(749,15089887040847405711394),(750,106115086680118),(751,3449143),(752,14020088509750865256508),(753,3514655),(754,3547451),(755,1445687919737495574),(756,515045625596097268704669745178),(757,33853022344527157685223464),(758,3547417),(759,122407096840658888262115334),(760,3187043),(761,1540281106246066198),(762,3383583),(765,118208171548817),(766,3547423),(767,3186983),(768,2908467),(769,14942313105852063088706),(770,1040449725382910154),(771,1058458625931321514),(772,4280040989702083723286),(773,123617129618052973334986786),(776,1026944424931295389),(777,15839551643),(778,1540281106246066246),(779,14630608986),(780,3579064710499651502097),(781,15772278982),(782,104878779373510317423648799),(783,126458467852378),(784,1116976274834137143),(786,10588683330128273858582),(788,3547447),(789,4612231004014038630429),(791,11812552750),(792,3416379),(795,8523422706478744264861),(796,67706967192906584519057504),(800,1687659),(802,3547457),(803,11585118278274758623261),(804,124808530092199),(805,11806208973589243494429),(806,12618009843415447429145),(807,15052993570294320398402),(808,3039579),(810,129208120172751),(811,7084252339176946802713),(812,7600761162795520892959),(813,3383631),(814,37783396371375504717447200),(815,9150449853946866901047),(816,29319845736440270485192726),(817,3514711),(819,27506309415035391927640086),(820,26599578080275080573018134),(822,123314123386405015691821122),(823,3514715),(825,1950094376806252576),(828,36574175444400737622622240),(829,3514721),(830,37781330205429911982964758),(832,10738720925),(833,127008023118031),(836,120960977551387),(837,1761327),(838,10551947467966604615705),(839,1917102),(840,4612208495364367941682),(841,3416435),(842,3449203),(845,990912328907743437),(846,15704342607),(847,8043645193034236928064),(849,10847144907794660253719),(850,36574286124867380446691360),(851,29621708116834920073412634),(853,1058449279075868826),(854,4612231016111217016920),(856,37783211921949166198521888),(857,2810167),(861,15436873824),(863,711654512695713825),(865,15704965174),(866,9150404794861318774800),(870,128653061644312),(873,810742502202146832),(886,963853886832238615),(897,14462706763836066160646),(901,9150593984536695742522),(910,1040437628540108969),(924,120410886234299),(929,10603585566),(936,1490998),(937,864778000343506977),(940,4612231016111217008728),(941,12654858277971051143182),(942,12214255663),(943,129758144315567),(944,15436529718),(945,4543799549295761414899856572866592),(946,1687599),(947,26599578134303431016497166),(949,309514329630138468605683433504),(950,11812593819),(953,12214255646),(955,129758144454826),(958,136354878382177),(959,1589820702147141702),(966,1884366),(970,837768498281513018),(971,15436562490),(978,9298140884736309698590),(989,8043744286519219970071),(992,856730677555863171586124382286),(996,1008893188419747873),(1001,240186664156269352916145717279),(1002,9335079424828693086362),(1004,1134968685258842203),(1005,869297543829495962),(1008,66498779112442267255906444),(1009,9298122867041077305433),(1012,8043649714780571410522),(1013,129207784562863),(1018,1008905284121591904),(1025,125908511481958),(1027,15705350257),(1031,869293695673106552),(1033,1135006073687965820),(1034,128653330358300),(1036,16644882552),(1044,125359158403281),(1045,13893189833),(1046,1884334),(1047,2629919),(1048,129207314800841),(1049,9150621011629736509529),(1050,9150593972441799458873),(1051,1117015863091658841),(1052,10551947470165694996502),(1053,129206509478033),(1054,1589806406348177440),(1055,1292568830941724704),(1056,3449209),(1057,16912449583),(1058,8264979067335235330075),(1059,1026940026482163865),(1060,29319698112917294823981078),(1061,36574286124865180886564896),(1062,58034379909235001332031552),(1063,3383611),(1064,2892091),(1065,1035907085978312785),(1066,711647912471961630),(1067,129208052793519),(1068,1058466873409683663),(1069,118209782218911),(1070,1040456872678252694),(1071,1026940026280861894),(1072,1026937277300465809),(1073,129205167055017),(1074,981870488190722141),(1075,27506309415048039130251290),(1076,7674741838960152158348),(1077,864776897878794299),(1078,864776900026572833),(1079,1884267),(1080,10551947470165694996494),(1081,113643491624268673533354039),(1082,1008911880251637793),(1083,123708951281809),(1084,123705729663121),(1085,118209782210714),(1086,11437526296992653131814),(1087,11806479192865622130736),(1088,118211527385238),(1089,10551974489564368805902),(1090,2629947),(1091,6973711525362110013470),(1092,37782916796576829731733536),(1093,106114617491601),(1094,118208238706841),(1095,13893156945),(1096,29319845722916825407553568),(1097,1445708812874547232),(1098,1292586425543950368),(1099,3121473),(1100,9150512907648506642489),(1101,3383643),(1102,1040428282691272873),(1103,2842939),(1104,2580767),(1105,37783211917454912755327005),(1106,29319845686888028321480733),(1107,626466576730762747728709083290),(1108,1026944424327389391),(1109,3383607),(1110,36574286084320138514333728),(1111,2629943),(1112,19647073926779507122053142),(1113,26599578080272879938953242),(1114,19647073926776208520060942),(1115,3449175),(1116,1292580927314640918),(1117,12987052816778052313120),(1118,3383639),(1119,2547999),(1120,8265069192108703334433),(1121,1040432131183337622),(1122,1396148323769171990),(1123,9150593984536427307062),(1124,29319698144468883111936022),(1125,3416445),(1126,2434136759790973803798492227059736),(1127,12550668447),(1129,14315123807345938333762),(1130,13825720350),(1131,113262583488576),(1132,13825998912),(1133,120960977592479),(1134,136354542354552),(1135,12617998514),(1136,1062978718233223343),(1137,106113073643544),(1138,2580791),(1139,18136064257745605194104854),(1140,1414163272303042586),(1141,3416411),(1142,2842967),(1143,1558296054712688666),(1144,15704768542),(1145,127005875364010),(1146,7896143326083057901743),(1147,1134992872366907451),(1148,12550791334),(1149,29319808824933322819051542),(1150,19647110820264355939139598),(1151,12550799535),(1152,1917031),(1153,1135036312606572714),(1154,1008925627435761808),(1155,114860719424487787185266717),(1156,14020088505352482938909),(1157,128657894260832),(1158,1135030266030686301),(1160,138554371612844),(1161,123159598211216),(1162,3383667),(1163,3039553),(1164,1135043459364593742),(1165,1711436585998450748),(1166,37783211921949165929889821),(1167,3039543),(1168,26297162157928485549760526),(1169,7121222423158889595028),(1170,1135043456143368222),(1171,1711471770639171692),(1172,1396148323836420118),(1173,19647258443765338347929626),(1174,711654512695975969),(1175,15772434587),(1176,129207314800838),(1177,11744403495),(1178,129205167063215),(1179,7084261359569871495198),(1180,96768768606367),(1181,12685009069),(1182,11745444009),(1183,37783396389387154447810586),(1184,1058466323049865370),(1185,79169199677487),(1186,13651032017342168522807),(1187,1013428127551529110),(1188,127008023109834),(1189,1026944424931451080),(1190,7084252354570109820987),(1191,1026942225639629000),(1192,864790646137094288),(1193,1026944424662982860),(1194,123709890486426),(1195,995415378913583254),(1196,15772016806),(1197,12987016787981636993041),(1198,106114617524369),(1199,1884207),(1200,1040450275608486038),(1201,15235342503),(1202,1292583126337929242),(1203,16926990841650492131688462),(1204,11806479192865420607517),(1205,9335079442422691332250),(1206,10551893412126692392977),(1207,9150512885652569923662),(1208,12618505302596712546326),(1209,10551803340134145040406),(1210,1040449725517127830),(1211,12765709902292852490266),(1212,13960339611),(1213,13651612981694099316791),(1214,1026941125456904346),(1215,12987070831177367224352),(1216,8301998703555919470743),(1217,113813010128967),(1218,8264843959342521901081),(1219,27808651554922487624187926),(1220,11745411227),(1221,10551929453568162258970),(1222,824256049930616982),(1223,542278793642921171429886263318),(1224,309502843506551433487194472470),(1226,8523404687681785553040),(1227,120410617757883),(1228,11437373169657520209951),(1229,15839617250),(1230,1697892797673570336),(1231,8670983144970466771151),(1232,1040450275608510671),(1233,1418702609883824188),(1234,102816552444058),(1235,11806461196059701379097),(1236,9298212975316300472413),(1237,96722736381093845670412320),(1238,981903480452710598),(1239,1040432681274695830),(1240,8412584596255030968477),(1241,8486511167094544711713),(1242,129207382007967),(1243,1008911880251703329),(1244,14905428604010761609222),(1246,102816552403098),(1247,29319845686869884500394006),(1248,129205234262173),(1249,8265069192108837552161),(1250,1860102650487038022),(1251,16643981359),(1252,8523413693780991590574),(1253,1040451375187288265),(1254,37782916796570231252451357),(1255,102266863665302),(1256,1121521666105204940),(1257,1396148323836420134),(1258,1121521666105114777),(1259,15705161807),(1260,11806479192865622130720),(1261,11806479192865622065184),(1262,846779546498138282),(1263,123616834470152191827386402),(1264,8486367051903113371681),(1265,7121276466353612619912),(1266,11437508292489815449622),(1267,12987016787981905428497),(1268,130306826453197),(1269,869297544634908826),(1270,6494033124652764766344),(1271,10551929453568162258958),(1272,129207314809039),(1273,1058460275534569670),(1274,1044962122311327951),(1275,1121530463204868153),(1276,13624410271),(1277,138554371711148),(1278,113812742340767),(1279,86441553801713007995387935),(1280,1040455773166624934),(1281,12987052816778589241376),(1282,13892198471),(1283,129207382007965),(1284,14698152095),(1285,8523377666084021330070),(1286,13651113082135461191735),(1287,129204025663563),(1289,6862891410292029530143),(1290,1044962121573064870),(1291,1445686270402904102),(1292,15436333086),(1293,1117015867252408409),(1294,120410886193306),(1296,15033172015),(1297,12617969311018801094687),(1298,62871706577752443885592712),(1299,129208053055695),(1300,837756402579406875),(1301,12987070831177165439005),(1302,26296202859679909463449614),(1303,1026926829993599151),(1304,972895731106586825),(1306,56523923687580202316316702),(1307,810742502202261534),(1308,58035080944080237218766879),(1309,1670904189352116284),(1310,37783396497494438440304690),(1311,4612231004015582208029),(1312,1053941280395296874),(1313,9334894774494990540970),(1314,102816082665626),(1315,12987016787981636984849),(1316,1135026963334570077),(1317,864774698855833633),(1318,1008923974476628057),(1319,8265123232005697019962),(1320,106115355115578),(1321,981903480452710550),(1322,1134986279055695888),(1323,106115086909494),(1324,7969961829223346978968),(1325,1026944424327389329),(1327,123708951314577),(1328,1117015863091470423),(1329,1117015867252736089),(1330,5829855740962542395422),(1331,1558295504688332826),(1332,15436480687),(1333,7121294485151041167390),(1334,15772025007),(1335,3615971714397513334806),(1336,711652310518341665),(1337,65288783476248604570755208),(1338,103371422700298189270614038),(1339,711654513232846881),(1340,12952928352),(1341,136355146301553),(1342,1026926830597660840),(1343,623996741022914030708003848340),(1344,15033229408),(1345,1666395640378908759),(1346,8412728729038313152669),(1347,124806650757288),(1348,56825306493165181198278796),(1349,138546586230896),(1350,111613048217770),(1351,15436890282),(1352,1135036314150363311),(1354,846779546699481258),(1356,1026941125121343645),(1358,1040432681274720431),(1359,13960339627),(1360,945838393240854617),(1361,15705358383),(1362,981870484633411611),(1363,96768767647783),(1364,702645114417979425),(1365,711654509138894875),(1366,963870386016215063),(1367,1008893188151312417),(1368,11437373169657520111647),(1369,96722588789153246367678496),(1370,9150422813660022513722),(1371,129665559276916373820473366),(1372,675606471069343827),(1374,7674750846159474008204),(1375,8634085138376321482785),(1376,122408351372412926619615298),(1377,702645112270495777),(1378,138554237534383),(1379,1135036313881764015),(1382,66498041368780108440174737),(1383,129207784661167),(1384,10604044318),(1385,281769918545903117529011477497937288970254),(1386,10200932376),(1387,128658297061440),(1388,15705358510),(1389,117655865139289),(1390,126457663193152),(1391,1008892085954682913),(1392,7084391984306607366177),(1393,7600743148397011410975),(1394,9298217485519440658573),(1395,12765561280206010277919),(1396,27808651527885493341773846),(1397,8043645194133748531233),(1398,8634085111984552419361),(1400,702645109115854879),(1401,1135030266232520905),(1402,8265123235304366096417),(1403,1917134),(1404,7600923336367873310753),(1405,1008911880251736097),(1406,9150593953745940783137),(1407,11621863147636018077725),(1408,1292583676697788442),(1409,1058470169864003759),(1410,8523382168583667310797),(1411,8117288054694580748433),(1412,837770147884556457),(1413,8265082709507608813729),(1414,26296313544650700127199258),(1415,1400667868462891030),(1416,102262098026547),(1417,11409866798),(1419,7084369463005371957271),(1420,2398324453952576544793),(1421,12765583798203610259485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2517182,get4 s2517182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2517182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x452133c47d12e5 0x15e42f0427782a2 0x13c140427995ce 0xb1657187248503) (w 0x137a163c17b1485 0xa0413e42cf88a6 0xcdc203896a84fb 0x8cc15a83268503)) (q (w 0x1c8c08e86c88677 0x275a08ec6bf0e0e 0x25c1914371876a 0x58e0b1833a8647) (w 0x132219dca691059 0xeb41d3415f82be 0x39e0b280e68747 0x9a1d3c1251169))) (q (q (w 0xcf4140402782ea 0x5ae0b585d48503 0x78a032c32d00c9 0xc4410741e382ea) (w 0xcb62cc877c841f 0x2a1a0f1c22903c5 0x1c7a17ac2f505e2 0x22bc43e433d926e)) (q (w 0xfd60fb8ab0878f 0xf2a1fdc2930d49 0x1c3a1abc82b06ae 0x100c1c8442d8192) (w 0x11f620185d0885f 0x2732264c7290e6a 0x261437844cf8a82 0x31c1db450794ee)))) (q (q (q (w 0x147e00b81048a33 0x1dac39140e581ca 0x148639487210e6e 0x26322a0c1c1040d) (w 0x2bf43da41a38346 0x16f619e87348af3 0x208a2eac65f0edd 0x17863c187b3051e)) (q (w 0x1b0232fc28f13b1 0x148439187330446 0x19ae25087d08a43 0x23dc38282e70f3d) (w 0x39607281008d4b 0x35a335c66b0f85 0xe4c19540d785b6 0x1c961c58a988727))) (q (q (w 0x1da63d885530f65 0x90c246889f0585 0x145429e48b58806 0x7c00e89590326) (w 0x45408981ed13fa 0x9d4359843a91a3 0x243e08c86808d67 0x1ebe3d985550f5d)) (q (w 0x24f429b81e90471 0x6ac125827a83d3 0x704100823902ee 0xf408a804903d2) (w 0x20942aa881a83d3 0x64c04681e88403 0x74293838d144e 0x1e342c3876d01be))))) (q (q (q (q (w 0x29c08941e9905a 0x4d436840a7822e 0x4d6436870f0f52 0x92e3d983d70f45) (w 0x137c27183d50955 0xaf40e9816a84f7 0x8a41168a3687af 0x21b615d81628a6f)) (q (w 0x24d629b893511e1 0x1cac4db82ed14ed 0x46c1778934926f 0x23c249bc9370b96) (w 0x24de49b896b9382 0x24dc08d8a770a55 0xc9c1598a348a57 0xba41758a36926f))) (q (q (w 0x21b6117886d126e 0xfbc52f801b00a1 0x21b457d88d5126f 0x24d24b9c1190a56) (w 0x39c46a493582ee 0x21b43968afb12e6 0x25aa295c1190a56 0x21b62958935110e)) (q (w 0x1c8c37e811b12d1 0x221e39186e10536 0x14bc0b7860102d9 0x1224243857b00c6) (w 0x1ca420184c9147e 0x258446a40638e6a 0xa5c03187270116 0x245444d826d0a16)))) (q (q (q (w 0xb9c39a891b0d5e 0x1cca0b6c03d0e46 0x13262d183130ade 0x5b403184710e4d) (w 0x210444384c9052e 0x1ad4322889b122a 0x249448d86b90d5e 0x1c8c173826d0a16)) (q (w 0x1cd439b86fd007a 0x131c4a5849b0b8e 0x23a2031c72d0c22 0x90c315416d913e) (w 0x1564295800a852f 0xa5c48e87210d7e 0x1cd449287230b7a 0x126c39985c70b96))) (q (q (w 0x131c39b894b0e52 0x1c7c39686110dfa 0xc9a031ca1900c6 0x154c3cc44c78566) (w 0x98c05c44c98f36 0x2aac3824263817e 0x31e552878f018e 0x1e8a295cb010211)) (q (w 0x1b3a2b7c70905b2 0x1c5a300c7a70252 0x1e8a315c733023e 0x11943e742c5858a) (w 0x17cc4768390910f 0x4e437443918806 0x1c3a476c6df0de2 0x16bc395491d8262)))))) (q (q (q (q (q (w 0x8f43c449358ef6 0x18a441c8273047b 0x15b42d349698bfa 0x25a433f86a909c6) (w 0x2c3da87710966 0x1ed423187b30ab2 0x1dc403a84d50646 0x24a411e49698dd2)) (q (w 0x8f603a862904e6 0x138c1e889f10495 0x25a43d3823d0cfe 0x12cc3b887b508c6) (w 0x8f637484d50646 0x1aa42d3856d0f65 0xd8c02c424b88c6 0x27c04e8273000a))) (q (q (w 0x17b431488830212 0x137c1cc824b0bfa 0x1cfc3d087ab09c6 0x1d426a832308c6) (w 0x220c0ff827280b3 0x16433f85fd0c52 0x1ba403a823d0016 0x16625987710f6a)) (q (w 0x1eca04fc9a30581 0x6d41bb423d8ab2 0x1b640948732836b 0x1874573424b8f66) (w 0x161450643238806 0x16602c872286c7 0x9403782650205 0xdde2af800a80df)))) (q (q (q (w 0x1f5a2d3c41f0171 0x140427d87e71506 0x1b6c23e86dc8bdb 0x1804394447d8d9e) (w 0x1b6401a87328c03 0x27644178838806b 0x169e21185a68d53 0x1c423afc38d0ebd)) (q (w 0x1cb63d6872d023e 0xe040148a9f0045 0x6c1e547a192f2 0x1f5e1f780e700a2) (w 0x47408d8afb0232 0x1c22417c03d0e5a 0x1afc0738119126e 0xc3c57d8af10e22))) (q (q (w 0x1c5a35fc7090dfa 0x2562388c7150aa6 0x5dc4a848838a2a 0x256428a87ea926f) (w 0x155438087150e26 0x155c38485590aa6 0x1c062ab8709079e 0x1c24380838d1029)) (q (w 0x27ba380c7170aae 0x17f4314831907ea 0x24542e843f58c8a 0x1fae33e863b0866) (w 0x15ce18985730b65 0x22222bac5750a69 0xcfa40ac56b0ae2 0x28c41a94889848e))))) (q (q (q (q (w 0xd3c401888892a3 0x22262e4881e9007 0x154c411446388c6 0x424019841292d3) (w 0x114c5154413821a 0x96e12d88c292d7 0x14f2461c021079d 0x138a4b9c3cf12c6)) (q (w 0x22dc33a8439140a 0x27ca4c2c5f90bea 0x100c0dd498d87ce 0xf426187549327) (w 0x1ebc3aac03d0ed2 0x10ac2c949a38ab2 0x1bac2ab86f68857 0x1bcc32a86ea8b27))) (q (q (w 0x154c2aa85570dea 0x2b5437146f38dee 0x136421984889377 0x58625081608867) (w 0x275e24e849f11a5 0xfa4123803110d1 0xc3c34088ec940b 0x23b608c86f114e2)) (q (w 0x90c4e981f30579 0x12c11789ba83e7 0xc3436642a18542 0x1bac28e834d10d2) (w 0x239c17088e2861b 0x90c4a4830d02fe 0x2f2186c03d0dca 0x13dc10a86e30a7a)))) (q (q (q (w 0x7406189f9061a 0x37c373811500e6 0x29dc08980170542 0x23b437481190dbe) (w 0x4ac3fe40bd8de2 0x1e0a150c7350db6 0x137a186c6f700f2 0x29d20d8c95b0362)) (q (w 0x73a28ec6f100f2 0x73e3fd830d10ca 0xc3637680750de5 0x1ff2366c969103d) (w 0x1c6415181210b96 0x1b7e55084de8547 0x472213c42704d5 0x1e8c08c872d0fae))) (q (q (w 0x1ecc57d811b0aae 0x196632c87a28dc7 0x17f445e83c313dd 0xf0e041867f0cea) (w 0x14da372c8ed0dd1 0x14de114822d1472 0x6c52d801f0fc1 0x1cdc43f87208ddb)) (q (w 0x157440e46f18e46 0x1b0409286bc8abb 0x4ec09486e08d7b 0xb6c15f413b8d7a) (w 0xa1c1eb46bd819e 0x25b20cec19d0486 0xb0a1ebc3d9112a 0x299439a46c191ca))))))) (q (q (q (q (q (q (w 0x1b1636286c88dc3 0x1fea396c86b0f35 0xa3c1cd47d78aae 0x37c43d89a48737) (w 0x8b4114817c8fc3 0x1eb442e88d8845b 0x225657f86468f5b 0x14e421084e909a5)) (q (w 0x1e9c1c784970932 0x1e243db87070c8e 0x125a269c1cb0fc2 0x1e8a07bc38f01ee) (w 0x213427083d90caa 0x1b243d480f70f4e 0x43c26981450292 0x1c1a07bc1cb0f6e))) (q (q (w 0x44c34080c31322 0x188c33d863101ee 0x1eb403982750c4e 0x1f843c487b70486) (w 0x3de3b4895902fe 0x1eba087c8d115b9 0x34c08b43d981ee 0x43e0878ad689a7)) (q (w 0x44c00f894911b1 0x43e1ec8119021e 0xf664a48021040d 0x13a63f284530fe1) (w 0x128c18f805b09c1 0x1d343fe87b50e32 0x1fb202dc79d101a 0x155c3c546178c2e)))) (q (q (q (w 0x1cc2426c79b0f5b 0x12ca471c7150242 0x1320aac155029e 0x79c18240b18162) (w 0xc4021836691cb 0x16ca008c0110c22 0x3644de40438ad6 0x1c1409c879086cf)) (q (w 0x10b43f2456b8f12 0x23b606487f0885b 0x256e147899d0b45 0x16da476c8ed0e31) (w 0x1a8c13745478a8e 0x171457d426f84e2 0xacc15a817c8d47 0x25b63eb87c492d3))) (q (q (w 0x1ea248ec13f1239 0x195e372891d0cae 0x63a48eca770e55 0x261a4cec17714da) (w 0x4843f249878806 0x170c35149bb8e1a 0x40412f82488d47 0x5e40e742cd859a)) (q (w 0x26f603c892882f3 0x27e64e9891f1289 0x2692508ca3b06c5 0xc7c38b4a1f81be) (w 0x5b40764a318f36 0x19ec26f851c9467 0x100c326451d8cc6 0x28d614783148c9b))))) (q (q (q (q (w 0x10e40c585531499 0x62e18b863b117a 0x23e650f818d11f1 0x10e4332805d0d85) (w 0xf454a832680bb 0x23e647c800a943f 0x1eda51cc22f14d9 0x23ba4a6c6a5129a)) (q (w 0x114c33c4a3b8952 0x140c4034a3f851e 0x1d0c00545039016 0x23cc0e588f0900f) (w 0x2592405ca19100e 0xe340cf4965819e 0x259441c4a43879e 0x84479858692cb))) (q (q (w 0xf3c521800b071a 0x6c00f80fe9487 0x1f944b287908037 0x1cc344810894bb) (w 0x1c9441746898716 0x19942fe85030d12 0x102c19b84210876 0x202c1fe80730012)) (q (w 0x1a2652184410682 0x13c2392c157160d 0x1eca0b2c3ef02ca 0x1a24207480b825a) (w 0x103a344ca430882 0x1a2404a4a438882 0x2534352878894cb 0x102e489840a8d4b)))) (q (q (q (w 0x26fa30fc61f0fdd 0x1bba063ca5d018e 0x186a4a6c729024e 0xf3a52eca650882) (w 0x29a61c58a650882 0x185a538ca5d11e1 0x31e0638a4f12ca 0x26940cac9c90329)) (q (w 0x31c4ae8afa934b 0x7c3928195134a 0x244c1e783790042 0x1cc04783cd07a2) (w 0x13e4538868907fa 0x26b4210842314ba 0x29a4532843d0882 0x2b64461820a818f))) (q (q (w 0x29940638a010882 0x1a3a063ca5d09f2 0x65653284410c36 0x13e42e381a90325) (w 0x65430d83cf0042 0x1a245328441018e 0x31e46d840e8043 0x27f20cac0210112)) (q (w 0x13bc0ca80930882 0x140c45484210042 0x44c2208980832b 0x6540108979079a) (w 0xcdc47a868e832b 0x23429381d90812 0x1026010819503b3 0x140c4548421018d)))))) (q (q (q (q (q (w 0x11065848238887b 0x654046843d0811 0x133c3db41958042 0x1ea43d887b30f12) (w 0x108404680c68813 0x102c281802110c2 0x764010808d032a 0x2c2c089408d8042)) (q (w 0x27d44e4836f07b2 0x6542c3868309f2 0x7c1c08021011a 0x23404940c7871a) (w 0x22420740c7818e 0x31e1c58021018e 0x84070850312fa 0x50e0a186808043))) (q (q (w 0x31c1e780211485 0x31e08c8a088043 0x72c01089a10b0d 0x8401e89a10326) (w 0x10fc235885e832b 0x6560ca81d98a06 0x20b21b7c0210885 0x23c01089a1032a)) (q (w 0x2b921c0c03d012a 0x7641c043d98032 0xe0601e808f012a 0xea411989b101c9) (w 0xb403b804d0096 0x102e28180d901b6 0xecc17f82fb0a9d 0x13e428b43b381ca)))) (q (q (q (w 0x59e00e83ad02ce 0x1d94005818912b1 0xbfc17d8575150e 0x59c07283b305f2) (w 0x36c00f802d0f1a 0x102c1fb80d9003a 0x211c238847702b2 0x29b457b41678a06)) (q (w 0x5f41d9c5050456 0x56407e82f905f6 0x59c2818847005a 0xd4405280ad0156) (w 0xe0401e808f012a 0xe043b2859c805b 0x9fa052c1a7035a 0x130453f40ab8a06))) (q (q (w 0x2b601e89eb049a 0x2b42e285cb15e5 0x40400983370b92 0x640be802502b2) (w 0x29405580fd0056 0xf404781590152 0x248c4b4402b8a06 0x23c0ac802b0182)) (q (w 0xae281802d007a 0x56419382270a09 0x2b61158504814b 0x56419380a502fa) (w 0xac03480a30702 0xae281803d011e 0xac05583810765 0x6b410185048057))))) (q (q (q (q (w 0x3c44b480c1034e 0x740ac82fb0156 0x2b419340a58a06 0x4a056c159056a) (w 0x28bc1598a731396 0x1e343b2800b040e 0x254056850302b2 0x36c00e8381014a)) (q (w 0xf4047802d0056 0x934215826a81e3 0xc84050817d01ca 0x564028804d0462) (w 0x36405280ad002e 0xe04016802b01b6 0x17142e4803d011e 0x29cc0be40a18a06))) (q (q (w 0x5641938077008e 0x2a44f141678a06 0x5c0ac80a102ce 0xb401580a5015a) (w 0x3c401e808f0702 0x1d244d483308057 0xcfa016c7ed0f7a 0x140c42f40a18a06)) (q (w 0x2a62818846814b 0x22a2056c5030971 0x140c4a940f18a06 0x5f6281817c82cf) (w 0x20a2135c50313a1 0x140c25d427f8a06 0xcfe28189d4866f 0x21721a8c5030995)))) (q (q (q (w 0x140c4be43818a06 0xfde28184bc8767 0x253a205c50314b5 0x140c53e440f8a06) (w 0xfb628183ec8843 0x229a215c5030fa9 0x140c4a5443d8a06 0x12e62818a84887f)) (q (w 0x39a25dc5030c21 0x140c0ef40e78a06 0x12f6281886083bf 0x166a265c5030a45) (w 0x140c1ab44cf8a06 0x133628184cc86af 0x1bb228bc5030c6d 0x140c11645238a06))) (q (q (w 0x462818010845b 0x3f2281c50312d1 0x154c3fd454f80d2 0x15cc2d1459b8ff2) (w 0xb4c39186a10ae7 0x15ec35587db122a 0x72456384f301b2 0x2c47885850b5a)) (q (w 0x1ad431f87330ab2 0x1bc416d80428393 0x1ad431f85ad0e46 0x100c0e485cb0e42) (w 0x1c9a021c7330b0a 0xe1c37e80430caa 0x23542d684830952 0x1ccc2aa872f11e2)))))))) (q (q (q (q (q (q (q (w 0x252444185428087 0x10c3948389079e 0x1cbc47888d50b5a 0x1ccc2ac800b0aaa) (w 0xc9c44e8a6a8087 0xdd40ca80948393 0x8bc1138a3700d2 0xf40ac81c90456)) (q (w 0x26840108960832b 0x1d5a135c26b0393 0x2b1a308c7bf0ab2 0x25cc10546378b82) (w 0x1ef430881cb071a 0x59a308c7bf0aa6 0x155c3dc4683931a 0xc22308c7bf0c22))) (q (q (w 0x30c4a0430985b2 0x236039808d0212 0x18160e4827f0c09 0xd3c0e484670149) (w 0x1aae41f810a8d13 0x15543e289750fed 0x1c8a35ac7fb0aae 0x4ec37486c90246)) (q (w 0x4ee037815e8247 0x279a0afc8550a41 0x2b6a290c141107a 0x161c57b86ad0352) (w 0x197c3cd46ed89f2 0x20943d987831046 0x1c9e03983808de3 0x2ac413987578012)))) (q (q (q (w 0x7ec18c863b1156 0x85c41e427383fe 0x1fec1e884bd09c6 0x11c4054846b13e6) (w 0x244b0834f0896 0x1cc03a80830dee 0x23f23dcc783061e 0x9cc3dc810d0c4a)) (q (w 0x17843c181f10d1e 0x61a139c95f061e 0xf0c46a4187855e 0x22fc08442af89c6) (w 0x12f4293462584e2 0x72423b81a88f73 0x6be0e681ae8f7b 0x18ac0908a790f65))) (q (q (w 0xf7a3dfc7170e66 0xdf21efc6110826 0x208a1b8c3710aca 0x171c3fd437d9516) (w 0x1d4092867c8827 0x170c41247d5851a 0xef43ad84388fb7 0x20c15783b98772)) (q (w 0x179e2f3864a855f 0x2762325c4031129 0x20923adc4a11126 0x4402848298b82) (w 0x461f780e700a6 0x283241ec9010309 0x90c312483f8d26 0x21563cd82d1108f))))) (q (q (q (q (w 0x1e0c2f0808307c5 0x4b422e485d8f66 0x113e308844e90bf 0x13d2275c61109d5) (w 0x184419944f58c22 0x180e30886028667 0x193a430c61111a5 0x18442e7464f8c22)) (q (w 0x152630885488b9f 0xcc22f7c6110bdd 0x184404d43318c22 0x91630882448137) (w 0x12aa441c6111581 0x184402b44ab8c22 0x906308824080af 0x342107c611041d))) (q (q (w 0x184433640d18c22 0x630880008cdb 0x275a13dc61104f5 0x35439946118c22) (w 0x1ecc56f8a4b025a 0xf44d140d58ff6 0x247408385069127 0x20be083882e8a0f)) (q (w 0x14621ebc12b07ad 0x10c428e45198242 0x147650581c88863 0x24c244eca270b0d) (w 0x63434784cb0a2a 0x1ce4453c9cf113a 0x2a442c348a98fde 0x22a245fc01d11e6)))) (q (q (q (w 0x1a3c0fa8949011a 0x1e6c3998563102e 0x30c1c584830ab2 0x1a9445f800b01c2) (w 0x224c3d9408d807a 0x23601e808d03eb 0x46c1f780e700a1 0x23408c8afb023a)) (q (w 0x23601e801701c2 0xeca220c03d0881 0x23604684838716 0x120a0c8c0210321) (w 0xf22046c08d01b6 0x38c1d943c99102 0x20b2046c38b011a 0x840d1860511fe))) (q (q (w 0x38c4cb842b092e 0x10ae046838b0e72 0x84056843d0791 0x287424c84970502) (w 0x110a140c08d0716 0x2b41a483cd06da 0x64424943c9891e 0x2341c589490792)) (q (w 0x229a0c8c2810856 0x10ac0c884930042 0x20ac05640218716 0x86046838b0042) (w 0x7447984f7151d 0x861c580210766 0x2524010801d0325 0x2361c583b30716)))))) (q (q (q (q (q (w 0x20ac05083a90d35 0x2b61c5808d0796 0xa9c53084b300b9 0x242e683f70b4e) (w 0x24153818a80bb 0x62c19f82628317 0x1742e086a50812 0x11c116822f15f6)) (q (w 0x2b419c8913046a 0xf2c1e883411056 0x84070809501c6 0x1db410680db0e02) (w 0x82c28a84cb02fe 0x2341aa83cf003a 0x12cc1f1405d8716 0x23c42d38769155a))) (q (q (w 0x4c24986a5023a 0x3c42e185cb09de 0x17452f85c7087e 0x24f410585150996) (w 0xd541e5882b079e 0x36c00e80c30716 0x84070809501c6 0x22e44c5405d811a)) (q (w 0x1741d9408d8106 0x132c551405d8716 0x25602e800b09ee 0x1efa056c5c51041) (w 0x36c02e800b0ab2 0x201a0c5c48301c2 0x64624180e100ba 0x99a0c9c05d0d1d)))) (q (q (q (w 0x1c3c3c887ff0486 0x21644cf849b137e 0x20c04683fd07ee 0x20ac07180db0186) (w 0xf2c1e883cf0682 0x252400481910316 0x64c00e853906ae 0x1d7404a84830716)) (q (w 0x86010805d0016 0x1f4404ac5571049 0xa3c4f285a48317 0x25644b9818a8323) (w 0x20920c9c01f003a 0x64c11ac8210aa6 0x98e1ee83168327 0x99e146807510a9))) (q (q (w 0x90c42a85af0ead 0x20a2140c2d10f36 0x9b42f0879b05b6 0x1ec0004355861e) (w 0x178c08581090006 0x1d2c1aa88e90c6a 0x7c41da82d10f36 0x1ef457b40418082)) (q (w 0x99c37b84f90b0e 0x90c16885af0012 0x11bc35a43558f36 0x123417183fd02c2) (w 0x90c2b083c109ea 0x1ec039810b0006 0x1043e640038212 0x74c10c86d90006))))) (q (q (q (q (w 0x1a5433787ef0e96 0x262c0048a350c66 0xa1c187826d0bc2 0x2c427863b062a) (w 0x18d42f1810b03f6 0xb443cd826311d2 0xc12085968007 0x42418a828b050e)) (q (w 0x18d442785e30c76 0x1e6c3a5880911d2 0x7742db400385a2 0x159c2dd404185be) (w 0x16942d184db09b2 0x22ac33d88cb0d42 0x42e4e986270c46 0x2aa20b0c03d1339))) (q (q (w 0x74e04b81190d02 0x4fc09982150e0d 0x4ce08c81d30d02 0x23c209fc8d10f45) (w 0x6240f1817d02c2 0x26ca0b0c22f012e 0x2abc445816115a2 0x135408c8133136e)) (q (w 0x1f62099c127012e 0x1a0456141618b8a 0x2c2ac80970232 0x49e0938133100e) (w 0x4ac36c85570d95 0x1cca099c90f11aa 0xdd20e9c6d90256 0x1a415981dd8056)))) (q (q (q (w 0x42a0f1caaf0232 0xa140bf86dd14aa 0x70419386c7040a 0x1d4417d8227037a) (w 0x17142a986d7007a 0x2c09585c90542 0x243c08c81d30ab2 0x78c369410b89aa)) (q (w 0x78c1158a6c83c7 0x135409586d70216 0x74c2ac800b0aa6 0x72c0ca410b921e) (w 0x6541908a6c832b 0x2c08588f10e5e 0x4cc0e985590aaa 0x42e26a890f155e))) (q (q (w 0x2c36b88d10d95 0x1b642ac85530aae 0x4ce085892d0232 0x42c09981370e01) (w 0x2c09f87b08217 0x1ecc2ac85530aae 0x4d40a188748267 0x25142018252827f)) (q (w 0x4fc372419589e6 0x4fe26a810b024e 0x1a0456f85571181 0x74e26a81190266) (w 0x15640f1c8d10015 0x464099890f15be 0x1cca0e9c1d309aa 0x10cc30a42059016))))))) (q (q (q (q (q (q (w 0x251434b86630cde 0x30c29e84f3032a 0x2bac01180090ea2 0xe341a0834f11e6) (w 0x186c0e580250042 0x2c3a9886d0e42 0x4fc0e982050ab2 0x1e240ca853c8433)) (q (w 0x20c575802315c2 0x72c0128021071a 0x4fc1a0834f0012 0x186c09681d30ea6) (w 0x86409688930ea2 0x74c10285590016 0x6562ab82048047 0x74c26a80231386))) (q (q (w 0x1e2409687208047 0x1cdc09687b68433 0x14dc180804484a7 0xcfc06040458ea6) (w 0x227c47742b98572 0x1cc13a42c18582 0x72e0e5877685c7 0x27ea02ec05d15ed)) (q (w 0xe3c07081e50b72 0xdf20f2c9b50396 0x1e0a1bec9190aae 0xedc3d1438b9622) (w 0x1fba1d4c2db019e 0x18921d9c7c30aae 0x25433543c180ea 0xf0204ac3b30942)))) (q (q (q (w 0x96c4d743c18526 0x21f449982c284b7 0xf0612183c08793 0xf7647488851469) (w 0x22ec1f1c2410c21 0x12843a788110cf6 0x21f455382c28813 0x274a215c6270c6a)) (q (w 0x1e22219c1b70d82 0x21d221ec7a7019e 0x1c8221fc229044e 0x8bc043446f9426) (w 0x29b437a4483864e 0x1564005822f0aa6 0x1bdc09384d5155e 0x2f4554448f824e))) (q (q (w 0x51408540bd89aa 0x2f62478127017a 0x123e1178a6d0b35 0x123c249ca210015) (w 0x243c387812f0da2 0xc2a24cc0bd0de6 0xa5c38044d98b8a 0x12662e5849889b7)) (q (w 0x25240d48531040d 0x1f143fb8a0504d6 0x8bc3fd85570aaa 0x172c55785070b36) (w 0x124c24c80bd0232 0x1dc31c40bd817a 0x28543fb4077864e 0x124e2b285630f8a))))) (q (q (q (q (w 0x237a05ec5cb0179 0xbe401280fd04be 0x2a4018804a8933 0xac05f8507801e) (w 0x2f4119800f056a 0x27b428140bf8232 0x14de19380e5015e 0x14f617c82fb1025)) (q (w 0x2f405f85c50a6e 0x1fa429b45618232 0x1fd417d85368b4b 0x169425080770566) (w 0x46405e85cb0ac2 0x1de06d849b017e 0x284223836500a5 0x1ac05980af0146))) (q (q (w 0x1dc0818acd0062 0x126c08c80bd064e 0x2aa029c0bf0156 0x140c1934077817e) (w 0x28e05e811900ee 0xcdc057888100a9 0xac06d810301fa 0xc9c05e80a3005e)) (q (w 0x39203bc11900ee 0x9fc51240a392ae 0x39405180a9016a 0x1ac0598a528147) (w 0x2f401583270146 0x203a051c0770232 0x1e540678243127e 0xbec53587e90a7a)))) (q (q (q (w 0x28c16982ff05f2 0xf43a8805300ee 0x70c50f4053817e 0x8dc159817d05da) (w 0x2fc08c80bd00a6 0x1de118817c80a7 0x46403b80d90931 0x109a03bc053017e)) (q (w 0x11dc23a8351049a 0xac01280bb020a 0x28e01e82b300d2 0x28c05ac5590551) (w 0x2c08c80bd00ee 0x2d203bc053045e 0x8bc005807705f2 0x4843fa405380a6))) (q (q (w 0x1fe203bc197146e 0x15642a9800b06f6 0x1dc09080a38ff6 0x172c05e805302c6) (w 0x2a05ac0530e02 0x23c42ac80bb86f6 0x58c03b80b50e66 0x2d62e58053017a)) (q (w 0x2fe39a89251479 0x154c27985350e61 0x90c2e48733017e 0x7ac01f846f095e) (w 0x1d4417e82eb03c2 0x1cac05a82d3007a 0x65e02986fd0b96 0x2d402982bb09b1)))))) (q (q (q (q (q (w 0xc740434197832e 0x154c3fc85550fee 0xc2c38081210ff6 0x2d40cb80770b8a) (w 0x1c0203bc5cb00a6 0x28c0cb80530242 0x1c5a03bc5cb00ee 0x28e3fd87330242)) (q (w 0x235439484f300c1 0x1cd412184db017e 0xb8425785530e62 0xf43a8872b0e42) (w 0xfc2e487010146 0x18602985cb0b8a 0x4842ac848f0015 0x14c051870100c2))) (q (q (w 0xba424140618b96 0xacc03080a30232 0x172c02980bd00ee 0xe040ec81c880a7) (w 0xacc0bb81dc80c3 0x1f2405e811900d2 0x82203bc5cb00a6 0xdd405b822b034e)) (q (w 0xac3e440b58232 0x2f205fc5cb00a6 0x2d605f8053016a 0xc6c0bbc51f0201) (w 0x14c3e48119016a 0x4640bb41978b96 0x5de2e580530f92 0x69c0ecc13f0925)))) (q (q (q (w 0x65c00581b50156 0x172c02987c902ee 0x2ac18d80b68157 0x2f408c8177017e) (w 0x2e41b584468157 0x46419b8475017e 0x172c02987c9017a 0x171457941778156)) (q (w 0x2d40ec800a832f 0x65c00982b5034e 0x172c02980bd036a 0xf82009c1770156) (w 0x2ac05c8475081e 0x172c02980bf0026 0x2bda05ac119017a 0x1dc0be81ef0382))) (q (q (w 0x2c0c781d882ef 0xeb415a80b502ee 0x2e405483af007a 0x4c05b831b0156) (w 0x172c0298119017e 0xadc15a8373017a 0x46400980b9016e 0x2dc19080bd017e)) (q (w 0x2f408c80bf0026 0x2ae1a680a08027 0x1ffc36e812b0e6d 0x2de1c283ec816b) (w 0x2c05cc10b1441 0xbec08c8327087e 0x14c3e4807702fa 0x14c05c40778b96))))) (q (q (q (q (w 0x62419d40b98b96 0x2e4005822b0412 0x14c085407780ee 0x1fdc0e487c480a7) (w 0x14c3fd85550aae 0x172c05e80770166 0x46444640138026 0x4e05e801300a7)) (q (w 0x1de24486510ba1 0x11e4364812f0e0d 0x2e64f087f68167 0x77a05ec2190f21) (w 0x2fe104820b0356 0x65400987d71385 0x84095c0131386 0x5de12987fe825f))) (q (q (w 0x8425b8a0715ed 0x47c46a412f825e 0x4bc37180210e02 0x195a097c0c70026) (w 0xf2a029c01300a6 0x112c0e4418f897a 0x65e0a28052832b 0x13402881ad0029)) (q (w 0x22408c8110802b 0x14c0cb8013027a 0x4c05986f280a7 0x2ce029890f02a6) (w 0x4c08781310e01 0x51437985c30ea2 0x2cc282811910b6 0x22443c410f80a6)))) (q (q (q (w 0x2cc029810f0223 0x134400b8014821f 0x5200bc4f112aa 0x5c23681670052) (w 0x4642e18111028a 0x5c1f7810e802f 0x5e09780530166 0x3fc309899b15ed)) (q (w 0x46452c84230836 0xa600b80130236 0x14ec3b4812511e1 0x464211841b0c26) (w 0x5c00f80130236 0x23cc282401f803a 0x7e00e801f06a6 0x99418288e5004d))) (q (q (w 0x46400f810301fe 0x5c009811b004a 0x170c26280250052 0x5c009811b0de6) (w 0xfc40b3840b07e6 0x7429c8af6803f 0x1ac29187250836 0xfc42058119098a)) (q (w 0x196200fc01f0b86 0x18ac013c8d50aae 0x4c00f86e30053 0x155c125401f802e) (w 0x5c00f805395f2 0xc040be401f8026 0x8143fd40b38606 0x43e4e185570207))))))))) (q (q (q (q (q (q (q (q (w 0x7e00b801f0255 0x2a088c0230ff5 0x15943aa412b8406 0x65e0cd88cc82a7) (w 0x72405c85550409 0x72405c8a810026 0x26dc43a83e90152 0x69e00f80170026)) (q (w 0x92c09485550da9 0x4c09184710392 0x69c00f83ef002e 0x2c3af8730835b) (w 0x92c0d685590aa6 0x170c1f584bb0836 0xf9c08c80f100d6 0x4c1f78123023a))) (q (q (w 0x1ebc0d3801f002e 0xfbc09184710392 0x5c009801f034e 0x251c1a4836e803f) (w 0x6b627884bb034f 0x48c43a811d08e2 0x1c020dac0130232 0x12ec0ecc6e3023e)) (q (w 0x46427881a700c6 0x77600b801f0026 0x7c2ad8527157d 0x4c00b81dd0172) (w 0x11ac3d080a08173 0x2e400f81b508ea 0x59c0d640b9802e 0x2e44db811b140a)))) (q (q (q (w 0x5c0098119036a 0x1bc07f40b9803e 0x2e605c878c80df 0x18a0d6c0130b99) (w 0x76403141dd823e 0x46427889cb0a2e 0x7c00b812f0026 0x72408740638172)) (q (w 0x4c00b80630172 0x46405881048173 0x6b2058c87515f6 0x11dc57d847506a2) (w 0x7c058801308e2 0x11c443a8afb004a 0x2c600980170172 0x13400780b30359))) (q (q (w 0x2bec43a80250162 0x46405c847108ee 0x13600f80170026 0x59c23680310029) (w 0x26dc08d812300c6 0x46400b801f009a 0xbbc07e40158026 0x133c164401780d2)) (q (w 0x5d417980d90386 0x4c57d801502f6 0x22c0d18506803f 0x26dc57d88750232) (w 0xdc44e1404d8026 0x3542a98abf0f72 0x364235804d0492 0x21d44db801f02fa))))) (q (q (q (q (w 0x1360098afb002a 0x54009836715f5 0x18c04582ac80c7 0x26dc43a801f02fa) (w 0x5c02681190026 0x544db8afb01b2 0x35200bc0130232 0x5c0e68abf0aa6)) (q (w 0x21d40128013002a 0x1ba00bc01315f6 0x7e01284670972 0x13c407f84230815) (w 0x12dc262840c809b 0x139c434404d809a 0x9400f804d0886 0x48c00a811901b2))) (q (q (w 0x5c00980970236 0x25440a982c480c7 0x296403184f107de 0x364012801f009a) (w 0x46404b811b0246 0x7e0098017002a 0x1c94278806b0815 0x139c55e84ba809b)) (q (w 0x46406c8025009a 0x13600b8471002a 0x154c1288527004d 0x1bcc02687230f66) (w 0x5c2738013003e 0x59401387b280c7 0x1bcc238804d00c6 0x9e00b8013003e)))) (q (q (q (w 0x1ec2031c01300a6 0x6c07f855307b2 0x72407884e700d6 0x170c1258063036a) (w 0x11c4013811d01b2 0x4c08c801f0de6 0x21a00fc017002a 0xbbc00c817d127a)) (q (w 0x1ac08080ff05e6 0xfbc07881230496 0x6608c84bb09e2 0x47438081dd02c9) (w 0x4c0d380190236 0x6600b801f002a 0x59c08d813b0245 0x64238846709ca))) (q (q (w 0x6600b80130232 0x3644bc83ef0239 0x5c00a80130032 0x1b1409485bc802f) (w 0x5c00980528033 0x1bcc09288d4804f 0x5c00f8027009a 0x4c00f80170052)) (q (w 0x4c08c88ce8027 0x51438a4013802a 0x1ec455f8aed0272 0x3c025401589aa) (w 0xbec17c8a410466 0x284200bc119002a 0x107c24a87ed1352 0x2407a836d0142)))))) (q (q (q (q (q (w 0xb4c01e87810026 0xbfc41082ed0f32 0xbec17c8a410466 0x30415c881f002a) (w 0x3ec07c80f30062 0x290415a800f002e 0x5408c82f905f6 0x5e1e687ca801f)) (q (w 0x7e193822f0d1d 0x4640178a410566 0x9e00a800f02c6 0x7a014c5570f95) (w 0x7e00a800f0232 0x1cc43cc80831251 0xa143c080d301b2 0xf4426e867f0c52))) (q (q (w 0x2a24082849b00a2 0x114c013803d0232 0x4c00482b7103e 0x7c1598a410462) (w 0xbe00a800f02c6 0x2bc02a84bd15ed 0x2904118802f00d6 0x58c08c801f0566)) (q (w 0x3e0138015001e 0x4fc00781270de9 0x7e2298888801f 0x4dc36b82150d1d) (w 0x3c38a801511c6 0x207c0ad8820801f 0x5600785c90b8a 0x53400a86810e29)))) (q (q (q (w 0x9e00f87dc802b 0x1e6200ac0150556 0x560a68015119e 0x13e440e87bd0051) (w 0x7c33040298aee 0x20c00785c51352 0x54398803d0f02 0xbe01487dd0fda)) (q (w 0x9d416782dd032d 0x177c33a88e90082 0x17e42fa86311196 0x20c4c585af0bee) (w 0x151c19940418486 0xa7c466862d05be 0x12c12a82948097 0x137c0cd844d08a2))) (q (q (w 0x19d44948275059e 0x17e42fa88cb0bbe 0x1822025c2430bee 0x1361ff858b089a) (w 0x141de83df0001 0x19ec13a84e103fe 0x14635c86b70c52 0x5cc13a800509d5)) (q (w 0x246c33f82df0c52 0x222416782910512 0x32c02589ef00a2 0x13418780970082) (w 0x1e6412185c51042 0x1cc401487dd0106 0x3c01e8781002a 0x2222020c749100a))))) (q (q (q (q (w 0x2664313867b059e 0x1e64121800f0082 0x54398803d0f02 0x19a2020c0290fba) (w 0xf4426b83cd0682 0xd6400380648097 0x19a4511804d89c6 0x198c2d78a2d0106)) (q (w 0x90c4cc86270cf6 0x3c4028749003e 0x1cc401e87810f32 0x12b401487dd002a) (w 0x1462e288210082 0x5a013c029004d 0x138c1a083bb07a2 0x17d445b86750872))) (q (q (w 0x20f200bc00f0bf2 0x7fc00285490c1a 0x14e31382750336 0x19ec511804d0871) (w 0x262c06580530cc6 0x20c0078027002e 0x5439880290fba 0x1e6412188050e92)) (q (w 0x104256803d0f02 0x5e02885c51042 0x19b421c835909c5 0x10e2013c4ad0956) (w 0x1f74041800d003e 0x1cc401e87810052 0xb742ed401f802a 0x7c04d88e905be)))) (q (q (q (w 0x19d413a819b004e 0x17d431885df116e 0x5c4f785f70bf2 0x1714410804100a2) (w 0x20143a487990486 0xa43ee8083001e 0x54398803d0f02 0xb3424d82ce802f)) (q (w 0x172417680dd103e 0x1f7401e800f02b2 0x7e01780170052 0x7c38a896b1111) (w 0x3c4c585f50cea 0x1cc401e87810fba 0xa42e28821002a 0x27bc0028274802b))) (q (q (w 0x7e04185f51156 0x20842cc86ed1039 0xb32014c8890b8a 0x12bc38a815905da) (w 0x5406180290936 0xf400b85c51042 0x5423186f4802b 0x3c2d6802c802f)) (q (w 0x2b43ee890100ba 0x57400d40298d3a 0x29448284250852 0x161c0e4834f1292) (w 0x6e3e5802909aa 0x2c6c1bc89490b0d 0x1a3439887e10f32 0x19fc33a85fd1136))))))) (q (q (q (q (q (q (w 0x6c38a84a309be 0xf43c0800f0f96 0x1743f680150dea 0x5600b869d0052) (w 0x1a3a00bc62904e1 0x3ac4744015802a 0x175c318809d01d2 0x6e49486270c46)) (q (w 0x1e9c3f982570fc9 0x6f400540298e1a 0xbe522800a805b 0x232020c8630015) (w 0x100c0678965077e 0x1a12026c7f10f9e 0x1643d440518c06 0xcc4276861480a7))) (q (q (w 0x22f425084030b0a 0x1564bf8675122a 0x177c45b8191086d 0x128457440599082) (w 0x89c2a0405d8806 0x614275860e80c7 0x1a642287e480cb 0x24a4037c3110339)) (q (w 0x18ec00f809a810f 0x90c4ef89db04c6 0x114c53d408b85b6 0x6cc1b440979436) (w 0x2034308852a813b 0x11440418403019e 0x2446384e908a6 0x29651f87ee8143)))) (q (q (q (w 0x18a42f2808713b5 0x20c46240878c8a 0x16f433c8732815b 0x199a057c7230e6a) (w 0x152438140b18106 0x2e625d84f08167 0x136041804d0f39 0x26ba069c2db0ba5)) (q (w 0xd8413740d5817e 0x3a627e880c81bb 0x3560c6825b01a9 0x23a2075c2d907b9) (w 0x1ed43c2882705b6 0x3ce039828281e3 0x18c4354805f0d79 0x37202fc8390bee))) (q (q (w 0x189c18c89d30332 0xb5c16a84090c86 0x90c14783dd0c4a 0x12843a788110f0e) (w 0x3760678565076e 0x1dec07ac2db07b9 0x37606780dd0ffe 0x33c16d80f300bd)) (q (w 0x3ce27f839a80bf 0x1f4207cc1950011 0x1e2c3e787750cbe 0x19cc34c40fb8f46) (w 0x100c0678ad281fb 0x2a403a86f881ff 0x1d622587fd1092 0x114c121828f1269))))) (q (q (q (q (w 0x17a41e64101918e 0x48e22980b0821f 0x17e22e805f0015 0x178c41c89ff0ead) (w 0x33c3c280f10c6a 0x27426184f881e3 0x17aa097c505024f 0x1864355845f043e)) (q (w 0x108c0724037806e 0x3960ab8445081a 0x16fc08282690b29 0x2a4235854b0062) (w 0xdc36c815701ca 0xedc24d849d093e 0xb5c16a80730012 0x16bc37b82d310d6))) (q (q (w 0x99c1ee835510aa 0x41c3c185e10716 0x3742ab8465019e 0x1482018c50b08ca) (w 0x394365822307c6 0x117c03989cb06a2 0x15bc00487d10896 0x19e431286eb05a6)) (q (w 0xf041ee8a3f01ea 0x1f3c3ba88990486 0xc43e687c70e82 0x4bc42680cf020e) (w 0x1f6a018c3b312da 0x1f4201bc05f0aae 0xdc02f80a98b86 0x1f6a01bc031109a)))) (q (q (q (w 0x2134067878301ea 0x11942ab8031006e 0x1dd407a80a881bb 0x213406780dd0f9e) (w 0x1fca018c031006e 0xc41d940378b86 0x112c0e4870a8063 0x376261800a8153)) (q (w 0x3963cd85590992 0x27427c853111e5 0x130c40f40f594be 0x208c2ac85530016) (w 0x2450d80fe820b 0xa640d040ff8ff6 0x5cc1af835d11d6 0xb5c16a8a6710ce))) (q (q (w 0xd1c27585cf10c2 0x127424f807d1256 0x7ec0fe81ff0072 0x3fc20183310cce) (w 0xddc32a80091436 0x2024093800b0d1e 0xed428587fb0e96 0x724004407d819e)) (q (w 0x4be225845301ff 0x49e2ac81270015 0x394018810500fa 0x156406e861680fb) (w 0x1f6a03ec07d0fde 0x1f4072812700be 0x2a7414285a280bf 0x15f42d9823b0ace)))))) (q (q (q (q (q (w 0x18fc48a88cb1082 0x16144ed863b0c7a 0x1b3c3f9822305b6 0x27407a85c309e6) (w 0x1fc43f785590016 0xc4072807d00be 0x1e0c2f0828080bf 0x1e4203ec05f0062)) (q (w 0x2a43ce85d50cf2 0x17f4120883881cb 0x90c2cb850d0d32 0x16bc3ab862481eb) (w 0xb5c16a80f50516 0x33c285822304c6 0x107405040f58486 0x2420180b10376))) (q (q (w 0x2863c282430ffa 0x7241a7888f00e9 0x3d436d883b0142 0x1e14078881f0b5a) (w 0xed4285880d0e9a 0x39406785590aa6 0x1d6018805f00fa 0x19e2082c28f0ea1)) (q (w 0x1cc42340f981f2 0x1dea09bc3810ea2 0x2408080b10cf2 0x33c03a8105026e) (w 0xc4083807d01ca 0xa3c07c407580be 0x1fbc3f28779147e 0x17c01880750fe2)))) (q (q (q (w 0x3e6186862480eb 0x3c63ce85c301e1 0x4060e4834f0d05 0x10ec00684570165) (w 0x20c5588a23019a 0x40400484031316 0x18ec2fa88ab117a 0x142c11183190992)) (q (w 0x1992059c73d076a 0x100c041843b07ea 0xf3434483410012 0x175405986c707de) (w 0x1d403e80f10ede 0x3c203ec03100be 0x90c07c40b3820a 0x3c60e4875108e2))) (q (q (w 0x3c40048b0d0ea1 0xc403e80cf0166 0xda03ec07500be 0xa3c34487bb0cfa) (w 0x1f43c787f10ef2 0xc6018805f00ea 0x174c3a8876501b9 0x2094545855d05b6)) (q (w 0xb443f788230b86 0x243fd87cd0f36 0xde0188013025a 0xc408385571385) (w 0xa142b9405f806e 0x2a7432286a10d5e 0xb6c11d8699122a 0x24643e881bb0af6))))) (q (q (q (q (w 0x1f3c04e85c309e6 0x15642ab86410016 0x4c00484030f5a 0xecc02f80370062) (w 0x246406987d080eb 0x1eb406785570b86 0x1d441d980130012 0xc401b805f00ea)) (q (w 0x2c2618abe806f 0x1fec08385590aa6 0x198c4b8405f825a 0x24a4246862706f2) (w 0x1d4441a80830c3a 0x2bd4034840300be 0x2408380bd0af2 0xdc0188013025a))) (q (q (w 0x1d600886f680bf 0x20bc09381190496 0x17c01b8125020e 0x1d4315407d8062) (w 0x1b9a03ac1190496 0x11f2059c6c70022 0x642e18929123e 0x1d4412180130012)) (q (w 0x112c1a580b88033 0x641f7810f079a 0x20c35f80b3019e 0x41c201807d0ea2) (w 0x47c09480090232 0xed40188013024a 0x1bba00cc05f006e 0x6418386010022)))) (q (q (q (w 0x464092803700be 0x22008c1070062 0xf04374812300c2 0x1e9c3d488930ee2) (w 0x6646b8789087a 0x16bc2fb859f107d 0xc600480b113fe 0x90c2a987b10202)) (q (w 0x235c00c88930ee2 0x663c4843d0f4e 0x1ec201bc01103e9 0x1ac2a9804514da) (w 0x12841e5818f02ee 0x126c4db88750f52 0x26643058686808b 0xb7c0dd862902de))) (q (q (w 0xd8c2e985530d32 0x1142e187b70b0a 0x1564533800b06f2 0x1d44121861d0646) (w 0x100c46b83b5006e 0x6400980090dc6 0x10f43c487b50f66 0x4439f87ab0f4e)) (q (w 0x153a008c50b020e 0x74012809104ba 0x82447980d5045a 0x12b42704019831a) (w 0xd141e2402587a6 0x13ac441803b07aa 0xde42c0816f0d0a 0x126c24a849707fa)))))))) (q (q (q (q (q (q (w 0xf5412240378a5a 0x35c270841703ae 0x9401b88910b6a 0x2454465867b057a) (w 0x30c065884f0cb6 0x98c31d863d0c86 0xb6c121852d13b6 0x1162608a06806f)) (q (w 0x4402fc1071452 0x1f6022886a80d7 0x4242fa863b062e 0x2c0c689cf00e6) (w 0x44426806b0aca 0x8342b2825880d7 0xf72035c55700d6 0x443c1805f00fa))) (q (q (w 0x2134035855708ca 0xc24022870880bf 0x1252022c243109e 0x1a4c2c083fd01b6) (w 0x17fc0b7826f0c46 0x15bc2cb84c10be2 0x28d410d822105aa 0x90c022863b0632)) (q (w 0x2c26187751132 0x1f1c3a087cf0eca 0x14b4285805f0f9a 0x1162e6884d0022) (w 0x1e6a02fc09d0015 0x84022406b8ab2 0x20c02c40458022 0x1f62ac827280b3)))) (q (q (q (w 0x7d204ec04511b1 0x260c45940b3808a 0x20c4c780c31092 0x14c030800908a6) (w 0x1ed408380b30ee2 0x2741c480450f52 0x14a404f40458022 0x2c2ab837d104a)) (q (w 0x14e38080c50aca 0x1f4455988970b69 0x1a9402987cd1232 0x4424d84b7096a) (w 0x141400e88f280a7 0x1144268053092e 0x76008838f0022 0x1a9406283dd0949))) (q (q (w 0x4425b84b50e02 0x3141ee849080a7 0x4450387010d4a 0x256c2b385b2813b) (w 0x1f4431e82db1196 0x1f343ba80fb1232 0x213402985c3013a 0x8400e8887008a)) (q (w 0x4401088d90022 0x270c09687d6803b 0x44010801d020e 0x1c0425b8a06808b) (w 0x114008801d023e 0x76008802111b2 0x116c13d404595ee 0x9601288bb0c9e))))) (q (q (q (q (w 0x2b2029c0e50f35 0x22ac00f84eb1372 0x7e12183170c76 0x4600880210089) (w 0x1162f0828f14f5 0x1aac2f1820d0855 0x6040b5409d90e2 0x22ac427887d0586)) (q (w 0x2ce0088796813f 0x90c067828f0139 0x7dc2198206813b 0x27c31d8319041a) (w 0x14b44048817013a 0xb5c16a882d03e2 0x187c067828f07ba 0x213c1e4409d8486))) (q (q (w 0x127c327409f9156 0xc642b889df09c2 0x117c04f863b0cea 0x19e4400874708b6) (w 0xf7416a809d0aaa 0xcb43b08243051e 0x1aec30f80cf105a 0x27600880b31032)) (q (w 0x1e3204fc2230a41 0x4404e80b38042 0x1af204ec0110b0e 0x213c44d88cb04f2) (w 0x2e616d863b0c7a 0x27400885c30401 0x1e342d68a90813b 0x4404e8587105a)))) (q (q (q (w 0x16c40408396813b 0x19bc357810912ee 0x1a6434b89150bfa 0xa440b540c58942) (w 0x18a42f289d30586 0x24fc16f82dd0cfe 0x1eba069c4a10486 0x27c204ec09d0022)) (q (w 0x1e32072ca0307a2 0x2740098011113a 0x122c50785b6813b 0x3e62e0809c81e3) (w 0x19205bc0db016d 0x2aa032c19b02d2 0x2ae2228447080e 0x24a4065806504e9))) (q (q (w 0xe0400440658486 0x200a06dc0730106 0x3ee28581c908d2 0x341cc86031371) (w 0x138c26f83ff06b2 0x363b380e90872 0x166a074c03d0bb9 0xf425241058b96)) (q (w 0x2b40cd800c821f 0x21042ef88b70cea 0x27bc4b385f90bea 0x291a006c2430106) (w 0x19400086270cf6 0x2c3c13a40018196 0x1682002c005000e 0x15b442085c51232)))))) (q (q (q (q (q (w 0x44c588490bf2 0x41c15787410f9a 0x90c285800d000a 0x843b288870106) (w 0x1c2298886800f 0x1e0048021021e 0xf0c04183b909c5 0x1c3c5876f0e16)) (q (w 0x24010803d09aa 0x1962e5896c800f 0x281a003c021000e 0x56c35687010936) (w 0x171457b87cd0fa2 0x5c2065c021110e 0x96343802502de 0x1d2c404882509ea))) (q (q (w 0x1ec04080cb0aae 0x17141be86410a16 0x221c01e84a50486 0xec42d940818042) (w 0x182c31888cb05be 0x49e08689670bee 0xec1de809b1091 0x20244128025024e)) (q (w 0x20406585570e96 0xdf4320850b110e 0xf425282430b8a 0xcd405b40258042) (w 0x15c380802b0156 0x1f1c3a087d10077 0x129412185c5020e 0x209202bc44b007a)))) (q (q (q (w 0x155c3a588090076 0x90c012844b00ae 0x129408380070b8a 0x84426803d0042) (w 0x295a003c02100ca 0x231c3bc852d00aa 0xf439d87850d86 0x48c411402589aa)) (q (w 0x44c5403b8fde 0x2c40028745130a 0x90c04183b5001a 0x13a422980a08003) (w 0xec2a985590002 0x135401e8009004a 0x18437b4001876a 0x1616888230782))) (q (q (w 0x15f43f985850fe1 0x188c2f186931072 0x28540bf82750c4e 0x2524298871d06e6) (w 0x2c2e2838100e6 0x13e412180050ab2 0x7240d4875109e6 0x1c285803d0002)) (q (w 0x17143ac879e8003 0x1e3c054879b000b 0x135400380010f3a 0x1f3435687d08003) (w 0x221c2e28095076e 0x1c00083b3019e 0x96229804c801b 0xff4222802b09b5))))) (q (q (q (q (w 0xedc3e787d100ee 0x9400485c5012a 0x33c121800d0896 0x41d9810f020e) (w 0x6000884d000e 0x36005855914f2 0x33c0d482430061 0x185c27c84c90d9a)) (q (w 0xae2e587e4804b 0x5bc1ca841500a1 0x2594574835b09f6 0x100c058808d0376) (w 0xed4041802b019e 0x1954004402b8486 0x340f8850b0056 0x407480250a5a))) (q (q (w 0x1e0008a51000e 0x1724003800100c9 0x172c0b087fa8003 0x1e6c41187ef0646) (w 0xf43a880210ab2 0x2c00080130012 0x18a405640078b92 0x962548894801b)) (q (w 0x1874246852f14dd 0x33c201800f012e 0x20c30b859b0d9a 0x1d4412180130012) (w 0x1fa4263402b807a 0xdec104818902fa 0x1f94085894d045e 0xde445a40318232)))) (q (q (w 0x81c2a881b70a66 0x24117883b06f6 0x171401e87510026 0x1a5c2278ab68077) (w 0x2d41918363094e 0x171401d82a1027e 0x13ec0678083020e 0xac29684030376)) (q (w 0x4c00483b503e2 0x1a1401e87510486 0xc420181bb02de 0x4c004850b020e) (w 0x1d4412181f1076a 0x136015852d007a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040437629277175839),(1,4422025841144512265602971390443551),(2,477901074679389892295711719482),(3,8523328113292034293791),(4,1753174),(5,1425454),(6,15975272213439337250847),(7,128649974784033),(8,1117019714067316767),(9,1761313),(10,128655813328993),(11,1950089428668399638),(12,571992982433491618548262609041),(13,1886481988420241698723086049943574),(14,9150643533478849101855),(15,9318043108884027991865889510412403775380962664466),(16,1794255),(17,1058472918910771233),(18,4612095891077415190557),(19,67797768039999964398932169738355474454),(20,623989487689375270816709279792),(21,614088989911119308004163592223),(22,106115422855214),(23,102815948292142),(24,39050758167463378480668053914243514401),(26,711647913478316047),(27,1440709695088756688569878332935977468912063044087326179359),(29,39050656713317842436022481916493307930),(30,1581239),(31,9298167906338033598497),(32,129205167005742),(33,126943040793679835678834718),(34,74962034757124693277745207),(37,4198698976434252545863374388781078),(38,2765606863080066897170186768475463035885199391),(39,1121499123834839191),(41,41210753660610542191288864793415860256),(42,20771641868173960503573341986724528160),(44,127243907022870158676254751),(45,41210611604508805926315721856813498400),(46,309514329630169990502728065046),(47,9150625516331157872686),(48,127008023109785),(49,129205569708205),(51,12215115830),(52,8265123232001669980187),(53,12482723887),(55,6368939089060496846576744915148846),(56,1040455771018895529),(58,557135586673847535387002806296),(59,37783396389404198421544986),(62,74961038587844394049863711),(67,71947000835532541952055006751979995158),(69,4560672553060346798519302003057408087020535839),(74,1135026966690013277),(76,106390084321065885076029457),(78,136352328269855),(79,4169401060404111015953),(81,1008893188419485729),(82,539778430713542864487787716640),(83,119307683184793),(84,74961924220789191112073274),(85,8523382169133892862102),(87,614076294640216583453972627486),(88,27506309415035393471152159),(89,1884379),(92,794795287732159825144460042271),(93,129204227285038),(94,8265006138415519318049),(95,101716906598566),(98,33889963170093852069672945440767394139028794327058),(99,14698143777),(104,14942272559708702466054),(105,3936251688830839072994953282936045655409606682),(106,127005875363990),(107,37782916774043986778521632),(109,1040445317067300887),(110,129208119910446),(114,871580820129416288927610495008),(115,1013423727491358865),(117,36572404385814731508916250),(118,12765583798204147130397),(120,7708172374925484602595248007774234),(121,36225235799600312400634031214633943069),(122,1416180786877588071389649153561866605150634329836001419281),(123,5111739213405217934749683587407904),(124,139101107339295),(125,1121523315238363336),(126,1670871199909281824),(127,127008090218582),(128,1058472921126330575),(129,1008911880251375649),(130,15705055328),(133,106112536551457),(136,8671010169315599974433),(141,864778000343957537),(142,864778000343892001),(149,96768433111086),(151,1040445321497026649),(153,105563854987328),(154,1008911880117420065),(158,1008911879848984609),(159,9664471073),(161,10671595673),(162,10671595665),(170,9150598470542459920441),(173,37783396411920545747304477),(175,5111707020012651614580096152895518),(178,8302025743848468324497),(181,32040223802814887383883816),(182,1562782060006268954),(183,194620672491619),(185,14905419600110310195234),(188,37222805977164589200463001192806146080),(190,12081004712),(195,1121498574078992553),(197,16913121404),(201,138550210420860),(207,1916975),(210,8375664084311025746090),(212,1117019716349255887),(215,138554237534395),(216,871575679870109442291643645984),(226,1121523315976560841),(228,127008090284239),(229,129758144454831),(231,4543799548086983461989387053228064),(233,1058451476219437089),(237,1121523315976298665),(239,98967926169768),(241,1058459722624262190),(242,129207314538655),(244,15436341403),(246,8670902060383414247575),(249,777520038636113978410867761199),(250,12886401088),(258,864777997390716961),(263,34712057819312087065533747433459632737751801389090),(264,102816485294234),(265,100616052662425),(267,105562780344367),(270,10671538203),(274,2271877479334687806636249575604240),(282,16913350780),(286,12885426223),(287,50478224155869445255217178),(291,13893214406),(300,127005875372078),(304,123707340349593),(305,19647258443769187041280026),(309,1121523315238363340),(311,767611684168065468537604784168),(313,614080828111832955135581224991),(315,106113543618705),(318,1121499123901980838),(331,4612231004014038671389),(334,7895909108658951888924),(337,1116978477548183583),(339,963870386419859479),(352,27808651550404043046469658),(355,1139513522277163178),(369,1396198901304148006),(378,1139535512979595432),(399,29319808829438023770046493),(402,106114617524385),(404,12027736546106405347334),(405,32040223946947669793529928),(407,3911169165216524156934),(408,17614339990117884059277381986131656736),(414,7084369466306188484638),(415,136903761952921),(417,3579060206902842753046),(427,130306356666570),(432,10884029392041627942946),(436,9150625516330956480680),(442,55616786528941771532173456),(443,1425515),(446,138555109785717),(451,9298167939323516395550),(453,102266796113971),(456,27808651554922486080708630),(457,32040223946949319195189320),(462,224307486441571),(463,1414215499172503607),(465,130306826485965),(466,1058448728984379546),(467,2398324453952106733582),(468,34231515423619814515075923824446013471),(469,129206643695786),(473,14631419994),(483,11843354666614263267366),(491,3579082724898160951313),(493,123159127916625),(494,36572404390320531703070746),(507,1139531116342493384),(508,9298140883638609731611),(509,299616551934913580619228512281),(520,129205167079583),(521,16711024736),(524,117269494144196338226946082),(528,106115557187752),(534,8265123215508995792923),(535,12765561280206345822237),(536,8701708382996231855811773403160608),(543,8264938578374802260001),(544,6863013051470286520464),(569,1121516168412782793),(575,940940819941210074808477777952),(576,1008925627905581208),(578,1135036313881641003),(594,13825916982),(600,4612208486017445355549),(601,1116998272919207993),(606,116562259992721),(607,1135036313882026186),(612,15704997946),(613,129207784661199),(614,129207314800794),(617,10671595670),(621,5755947167477362286647),(635,1884387),(636,1917155),(644,138554908508340),(652,3579082731498452017181),(653,1040455769877454919),(654,1040451375120113814),(658,129206173704365),(659,15772287183),(661,27808651527870649867649046),(673,9298217483321558614223),(676,216056316706822),(678,12953313437),(680,138554371571884),(693,8265006138415385100321),(698,1135036313881780394),(707,1917158),(711,9150404801458388541468),(712,1666395639909113906),(713,13825671192),(715,14315123789751604543522),(717,15705309280),(718,11812519982),(724,11806461178465904492561),(734,9150449851754554531870),(743,213857293451270),(748,3514653),(754,3547451),(755,19647221536770239666298902),(758,203424282624101),(759,14942272545964605792262),(760,3187043),(761,1540281106246066198),(762,3383583),(765,118208171548817),(766,3547423),(771,1058458625931321514),(776,14315123814493904920648),(777,15839551643),(779,15705260122),(781,15772278982),(783,15436824666),(784,1116976274834137143),(786,16926990841650492131721238),(788,3547447),(791,11812552750),(792,3416379),(795,1121525514999652527),(800,1687659),(802,3547457),(803,11585118278274758623261),(804,124808530092199),(805,37782326473742123073421341),(806,12618009845614806229017),(810,129208120172751),(811,1008911880117485601),(814,37783396371375504717447200),(815,96718677800160054364004384),(816,29319845736440270485192726),(823,3514715),(828,36574175444400737622622240),(829,3514721),(830,37781330205429911982964758),(832,10738720925),(837,1761327),(840,4612208495364367941682),(842,3449203),(847,8043645193034236928064),(849,139098825392161),(850,1135012671697158205),(851,29621708116834920073412634),(854,4612231016111217016920),(856,37783211921949166198521888),(857,26297162157928486757777430),(861,15436873824),(862,94905288935630121780789279),(865,15704965174),(870,16644915320),(879,106393220434204796455190560),(880,9150296712870456139806),(888,792357796619728951528634843168),(896,1277980),(904,15704752156),(910,1040437628540108969),(915,127008023109655),(918,864793393506418749),(929,10603585566),(936,1490998),(941,309514329630138468605683499040),(943,129758144356527),(944,15436529718),(945,4543799549295761414899856572866592),(946,1687599),(948,15705047104),(949,309514329630138468605683433504),(953,12214255646),(958,136354878382177),(959,1589820702147141702),(966,1884366),(971,15436562490),(978,9298140884736309698590),(989,8043744286519219970071),(990,1040455773166624921),(992,856730677555863171586124382286),(996,1008893188419747873),(1001,240186664156269352916145717279),(1002,4611978784842451247129),(1009,9298122867041077305433),(1013,436943330768311068062866956005191537016864),(1034,37783101264017565484982304),(1036,16644882552),(1046,1884334),(1048,129207314800841),(1049,9150621011629736509529),(1051,1117015863091658841),(1053,129206509478033),(1056,3449209),(1057,16912449583),(1061,36574286124865180886564896),(1062,13825949754),(1063,3383611),(1064,2892091),(1065,1035907085978312785),(1067,129208052793519),(1070,5030513005690957106148773049131034),(1071,37782510941170765541007391),(1074,981870488190722141),(1078,6899870500373311791134),(1079,1884267),(1081,113643491624268673533354039),(1082,1008911880251637793),(1083,123708951281809),(1085,118209782210714),(1086,11437526296992653131814),(1087,11806479192865622130736),(1089,14942425704640249831496),(1090,2629947),(1091,16644685944),(1098,37782326473739374294351901),(1101,3383643),(1104,2580767),(1105,37783211917454912755327005),(1106,29319845686888028321480733),(1109,3383607),(1110,36574286084320138514333728),(1111,2629943),(1112,19647073926779507122053142),(1115,3449175),(1118,3383639),(1124,29319698144468883111936022),(1125,3416445),(1127,12550668447),(1130,13825720350),(1132,13825998912),(1134,136354542354552),(1136,1062978718233223343),(1139,18136064257745605194104854),(1140,1414163272303042586),(1141,3416411),(1142,9150566931048664883227),(1144,15704768542),(1145,127005875364010),(1147,1134992872366907451),(1148,127006143668270),(1149,29319808824933322819051542),(1153,1135036312606572714),(1155,114860719424487787185266717),(1156,14020088505352482938909),(1157,128657894260832),(1158,1135030266030686301),(1160,138554371612844),(1162,3383667),(1163,3039553),(1168,26297162157928485549760526),(1170,1135043456143368222),(1171,1711471770639171692),(1172,1396148323836420118),(1174,711654512695975969),(1175,15772434587),(1176,129207314800838),(1179,105565264421008),(1180,96768768606367),(1181,12685009069),(1182,11745444009),(1185,79169199677487),(1186,13651032017342168522807),(1188,127008023109834),(1196,15772016806),(1199,1884207),(1201,15235342503),(1206,15034073184),(1207,9150512885652569923662),(1212,13960339611),(1213,13651612981694099316791),(1219,3394610785512998518806),(1220,11745411227),(1221,10551929453568162258970),(1224,309502843506551433487194472470),(1225,2150178081741049480487137934950431),(1226,8523404687681785553040),(1228,11437373169657520209951),(1229,15839617250),(1235,11806461196059701379097),(1237,96722736381093845670412320),(1238,981903480452710598),(1245,8265123215508592926751),(1246,11437373171306854801433),(1247,29319845686869884500394006),(1248,129205234262173),(1250,1860102650487038022),(1251,16643981359),(1254,37782916796570231252451357),(1260,11806479192865622130720),(1261,11806479192865622065184),(1262,846779546498138282),(1268,130306826453197),(1271,10551929453568162258958),(1273,1058460275534569670),(1275,1121530463204868153),(1276,29622040279825436851494950),(1278,113812742340767),(1279,86441553801713007995387935),(1280,1040455773166624934),(1281,12987052816778589241376),(1284,14698152095),(1286,13651113082135461191735),(1288,309521583221999196218746953783),(1291,1445686270402904102),(1292,15436333086),(1293,1117015867252408409),(1294,120410886193306),(1296,15033172015),(1301,12987070831177165439005),(1304,460560846853634004508767567904),(1305,240187873709296282649447604250),(1306,11806461178467179749408),(1308,129205569708177),(1309,12765709898994048802842),(1311,36574175444400187866800160),(1316,1135026963334570077),(1317,864774698855833633),(1318,1008923974476628057),(1329,1117015867252736089),(1334,15772025007),(1347,124806650757288),(1349,138546586230896),(1350,111613048217770),(1352,1135036314150363311),(1354,846779546699481258),(1359,13960339627),(1370,9150422813660022513722),(1372,675606471069343827),(1378,138554237534383),(1379,1135036313881764015),(1383,129207784661167),(1391,1008892085954682913),(1395,12765561280206010277919),(1403,1917134),(1405,1008911880251736097),(1409,1058470169864003759),(1410,8523382168583667310797),(1417,11409866798),(1419,7084369463005371957271),(1420,2398324453952576544793),(1421,12765583798203610259485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2517182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xa8c2e284db007d 0x1d44083804d1376 0x143c8403f807a 0x1e743c780a90f36) (w 0x41c01889ba800b 0xfc29684f31326 0x2400282430056 0xf400087510026)) (q (w 0x8400381f1076a 0x1d94002c5cb0b92 0x2bdc51c810a800f 0x2c002800112da) (w 0x242a000c5cb000e 0x1fe2002c377001e 0x543fc4007801e 0x560008586801f))) (q (q (w 0x33c3c684cd0c3d 0xae00a80010186 0x1da018c0010165 0x206c25086ad1572) (w 0x1cc2e285550486 0x1d842e488190d76 0x7540b5403f807a 0xa2431888e90586)) (q (w 0x42431285f70522 0x14b42aa8801007e 0xf43b0824303e2 0x1b7a01fc5c91032) (w 0x15f41fe850f01a6 0x2a2c25080c50afe 0x1d2c121852d104a 0x171403d80731012)))) (q (q (q (w 0x187c3c683b503e2 0x1d842e48819102e 0x1714242404d807a 0x4242fb86310586) (w 0x1aec031803f009a 0x1d8412184f70c3e 0x540158031007a 0xae000882d0002)) (q (w 0x4c3c685c50a85 0xac000801509ee 0x33c27b803a8063 0x42c3c6882d0c3e) (w 0xc40158001002a 0x43cb80010d76 0xcbc4a240018b96 0x2643cd4015810a))) (q (q (w 0xae3c786c70f3e 0x112c22980ff0e5d 0x1cdc1c386ad0aaa 0x17242e287350e66) (w 0xc601080010e56 0x208c14b86810e01 0xee3f788250f36 0x20b201fc34f13f9)) (q (w 0x258c30d404d90ae 0xea028cac512b2 0x84028800b0ab2 0xee2e285c90062) (w 0x2450d80731191 0xfc08a834107a2 0x154c08989fd12f2 0xec2cd800f0b0e))))) (q (q (q (q (w 0x1dca018c0310b92 0xf4018803b8002 0xfe01e803a8063 0x2a02bc00111a9) (w 0xe3c50e406383ca 0x26440c9406581c2 0x1cc0bf87010186 0x4544ac854d0226)) (q (w 0x21343b282430016 0x401885c511aa 0x1dc0188af680ef 0x1b82018c03d0076) (w 0x1cd426d86ad02b2 0x171439b87a50b92 0x1cac39980210e52 0xee01880010e42))) (q (q (w 0x1e7c3ce84af0d59 0xa4c4de40778f36 0x1da03dc7f10dde 0x7244194077956a) (w 0x241c40d40818896 0x226c33f85e50c3e 0x23633b88cb0cea 0x23404bc9950391)) (q (w 0x155438080810362 0x1ec44d842e8103 0x10c40d886270cea 0x2924040800914c6) (w 0x1fba03dc70100ee 0x1ec4118825052e 0x3ea03bc70100ee 0x206004807b88e6)))) (q (q (q (w 0x1e5c36383e50ec6 0x1c4c04684e08133 0x1bba046ca4910a6 0xa7422a87e30c96) (w 0x1bfc198409b9492 0x66c0b540a18e1a 0x151449482750b1a 0x242403c82bd0b6a)) (q (w 0x90c3f986ef05c2 0x226c2f680a1085e 0x189c31a86970d6e 0x26c0d884310cea) (w 0x90c046807b0012 0xed42ac85550132 0x1184195408d9492 0x2c6c51589090742))) (q (q (w 0x19bc33d86af01de 0x100431a884f0bb2 0xb8444a80c90c8e 0x1bdc38b88250fde) (w 0x2343cd88090716 0x842e28a4900ee 0x53429683b5007a 0xc401d814702a2)) (q (w 0x100c04086ba80ef 0x243414b88950ffa 0x843f285c50ffe 0x1dc3c8870f0486) (w 0x1de018803b028e 0x20dc0d481cf0011 0x1ec0bc8008811b 0x21bc2a98021011a)))))) (q (q (q (q (q (w 0x1dc007803d09f2 0xc401d8147029a 0x15c01dc0770b36 0x25bc2ab883680af) (w 0x56c14986fa80ef 0x1c0403b88871096 0x171442685c906fa 0x5441ed8147029a)) (q (w 0x25b401d803100ae 0x19343f940318076 0x8bc005403b8df6 0x2360e0800a80af) (w 0x2a04cc18d0015 0x8a4005409b8312 0x2a60df800a8143 0x2a056c93b0015))) (q (q (w 0x24f400540b392b2 0x2de470800a816b 0x2a062c9390015 0x29b400540cb91e6) (w 0x3860d2800a81a7 0x2a074c3250015 0x2a4400540ef86d2 0x41e567800a81ff)) (q (w 0x2a084c1db0015 0x7b4005410b9606 0x48e436800a821f 0x2a093c75f0015) (w 0x71c0054129958e 0x3de07b800a826f 0x2a09cc8570015 0x18dc005413b9312)))) (q (q (q (w 0x536220800a828f 0x2a05fc0bf0015 0x72c00541518e3a 0x55e21f800a82a7) (w 0x2a002c1f10009 0x61c00540d581aa 0x146028800a82b3 0x22005c0190015)) (q (w 0x249450640198026 0x841c386ac82b7 0x1cd439b845311aa 0x64000872b0e66) (w 0x62e285c90062 0xc4007801300c9 0x57601086410002 0x30c03984a1130d))) (q (q (w 0x9dc3f78a1b104a 0x4c09f85590226 0x1714028815d0032 0x172400080310232) (w 0x171400780511442 0x4fc02b80c480a3 0xc408c855f018b 0x14b42cd80510002)) (q (w 0x1d94062405180a2 0x14400080310232 0x172c01f805112da 0xc60bf88e68003) (w 0x185c1a084030d65 0x286201fc07302fe 0x5ca028c001013a 0x9b402640c581a2))))) (q (q (q (q (w 0x346039821c809b 0x19d41fb83411389 0xe2407288311262 0x52c50440e588a6) (w 0x179c06883dc827f 0x346147871b11ee 0x98a0aec14f1411 0xe7c08b4161902a)) (q (w 0x19f431d8073109e 0x1b1a0b1c2db13b2 0x1e242b58141028a 0x1e9a0a0c0010f22) (w 0x1af202ec7a900ba 0x1720b3c9ff1142 0x5a02ec7230106 0x1bec332828d00f2))) (q (q (w 0xfe451940178076 0x5c0a186a50e36 0x1edc3ff87f30806 0x198200bc2430002) (w 0x50c3748b1708aa 0x5c3cf403b8e0e 0xa3403c867c802f 0xc54457899880f3)) (q (w 0x4029878882d3 0x1cac22980ae80a7 0x12c47d40af8e6a 0x50c25986e9162e) (w 0x1e9c22983310d3e 0x9b439f87b50f52 0x2943f8404b876a 0x50c04984d2814b)))) (q (q (q (w 0x1f920b5c26d0127 0x15c413140a5814a 0x1c64476805b05b2 0x100c000812f1436) (w 0x1c6202dc009014a 0x16c518831f147e 0x16e00480a50806 0x1ff4387842d01d5)) (q (w 0x12c0b5805b80b6 0x142c2968009015e 0x13400e80530042 0x13432a800104da) (w 0x14e00e88d48097 0x25b2052c001009a 0xb5c1b0407780ee 0x18a42d489a704de))) (q (q (w 0x1d2c36c86f70c8a 0x19e428085890cfe 0x1dc443884b09c6 0x5141ed81430966) (w 0x25b4121850b04da 0xb6406483dc80ef 0xecc03b88870e02 0x2134052806311b2)) (q (w 0x12e02680010096 0x134080800100a5 0x1de0a4868080a7 0xecc44382970315) (w 0x170c42680770e02 0x134080805300c6 0x245c32f40538096 0x1ca42e1873702b6))))))) (q (q (q (q (q (q (w 0x235439a80090042 0x13400e87210e46 0x296029804b0002 0x1e7a075c5c30095) (w 0x1c1401080eb01e6 0x294025884d00ee 0x3ae00087890f3a 0x11643d3801b0721)) (q (w 0x1ba458b87070042 0x53c0a481550f46 0x1ed43d981330aae 0x34200dc26d0012) (w 0x58c46e81630b86 0x94413407780ee 0x100c0a185c30b1e 0x1dc310828f0fe2))) (q (q (w 0x3ac121801b00ca 0x240258001014a 0xc4a00dc26d00a6 0x6dc10682bd110a) (w 0x1caa025cb130b3a 0x13400e801b0046 0x1a5402140238002 0x1cdc0ad82db1422)) (q (w 0x8439485c30e6a 0x9b439a833d0032 0x1c8401188d50e46 0x6c000804d003a) (w 0x10e0e9896c8047 0x46401181e30002 0x78c42640538036 0x19600d81190046)))) (q (q (q (w 0x1c040ae81310b25 0x1c0203bc11903c6 0x170c1be818b0962 0x1a0403b83b30806) (w 0x78c02980650266 0x6408c80010046 0x1fac32e401b8036 0x1384428806e8047)) (q (w 0x1ac00d4053914a 0x411e801a80cb 0x25e04b876480ef 0x1c5c2f387270ec9) (w 0x743a18097028a 0x15641478001009a 0x25e00d807700ca 0x25ec439817f0a35))) (q (q (w 0x2454420887d086a 0x18ec31f88ab117a 0x5bc0fc89f8814b 0xc6416a84190be2) (w 0x14b420180a5146a 0x29614782430a16 0x2943f780e50ec9 0x2450d865d104a)) (q (w 0x1d2c40487fb012e 0x13400d828f0ab2 0x6c4e3807700ca 0x2960808764812f) (w 0x170c41280230de1 0xa3c2ac80a50012 0x4026801b04da 0x1dc04b80650486))))) (q (q (q (q (w 0x2882011c01b138e 0x6c3a1809783a6 0x8c000804d003a 0x17940f9887e803b) (w 0x29616d86450c52 0x15f43f784f30995 0x2a2c05286990b22 0x15643b285c3104a)) (q (w 0xa3c00e80650486 0x1dc01180190036 0x5200dc01b138e 0x19f4052807f0d32) (w 0x7610784e0802b 0x8e042818304e9 0x19d4357801d062d 0x6e4062401d8c76))) (q (q (w 0x213c01182bd057e 0x170400d40239156 0x1942a8899a80cb 0x1dc1c184be80ef) (w 0x843b2407780ca 0x1942a8815300ff 0x90c16d86a6810b 0x30c0c5884d11b2)) (q (w 0xeb458283fd092e 0x54c1d1891113d2 0x13cc032804d0002 0x1fc042838300ee) (w 0x17602e87b680ef 0x1fe39b89930fe5 0x9c2028815003d 0x19fc34c808b0b02)))) (q (q (q (w 0x21c143828b0cca 0x1ca43a287bb02d2 0x9b400487ef0fce 0x3f200fc2db0486) (w 0x12844bd8733102a 0x142c296801f02ce 0xb6c27982430012 0x1cac0b387e4810b)) (q (w 0x14b402e807f010a 0x21627982430012 0x49a052c1410179 0x58205ec0650aa2) (w 0x2541d48003019e 0x25b40c588d911aa 0x213429680010766 0x22c42c9400380ca))) (q (q (w 0x5fc10680730112 0x184c05980d3022e 0x50c38040899336 0x31603c80250b26) (w 0x90c04480090806 0xc0c588d90766 0x154403b8001109a 0x2352044c0bd00ca)) (q (w 0x25b446c812d03a6 0x22600080bd0112 0x26fc08680330bdd 0x50c0b9872101b6) (w 0x1b9c18b86a505ca 0xa3414586450bfa 0x27c111867f050e 0x1b1c250802b07ca)))))) (q (q (q (q (q (w 0x1e6c3c8879f0f1e 0x439e87930f12 0x57c395402b809a 0x1ec02640338002) (w 0x22c1ce409f8036 0x1fcc3f28745003e 0x7e00487ef0fce 0x204441280f50db9)) (q (w 0x93c00f81670e9e 0x21402e810902fa 0x4019809f0012 0x1664026850b0a5a) (w 0xac12183b50036 0x19403b80891076 0x243416080288067 0x29c0a180c30d4a))) (q (q (w 0x14242d5844b0902 0x83411c89370356 0x6dc28885150b3a 0x20ec00083ab0a66) (w 0xd5c03d83cb079e 0x1ec004837f0672 0x19400d802b0066 0x134044883b00ee)) (q (w 0x4f40a181348053 0x441d802910ea 0x5fc50b40298112 0x164c146804b062a) (w 0x202403740338bf6 0x1dac33f88150bca 0xcc1ed84e10eb6 0x25b40c5809505b6)))) (q (q (q (w 0xce12180f70766 0xecc20180c50315 0x90c019800911b2 0x14b4000884d0006) (w 0x2362001c065009a 0x4b446a40338002 0x10e021803312da 0x1dc00080290006)) (q (w 0xa2c011801c8053 0x113400a8451050e 0x128416d82430662 0x1ecc41287ef0102) (w 0x1ac2ac874b1012 0x142c29680011442 0xed4032801b009a 0x8e2ac8102802b))) (q (q (w 0x400a80970002 0xa4025c765002b 0x1494317402980ee 0x1be014808d0712) (w 0x9401d4077813e 0x1dc004805d0806 0x1edc3d382430942 0x9b400087890f52)) (q (w 0x18ba01dc06f00ca 0x234032802b0142 0x1842015c06f0052 0x20c2f8852b08a2) (w 0x100c0b780cf0162 0x20443f9807f0e6e 0xa1c00f405d8486 0x24121816702d2))))) (q (q (q (q (w 0x2ec0af401f85b6 0xa4285805d003e 0xac296803b0012 0x1940378077076a) (w 0x1caa02ec001009a 0x14b402e87ff003e 0x1bc032804d0a16 0x7e03b802b0076)) (q (w 0x30c45582e3022d 0x5fc4ed82630c76 0x18bc58982db041a 0x1dc004801f002e) (w 0x1bc01d802b0486 0x5e0148065011a 0x5e00b80210029 0x160c33e851313ed))) (q (q (w 0x2ac34880730b3a 0x13cc29286070a7e 0x11dc083838f02a6 0x18c46a87d50b26) (w 0x236416d8243011a 0x5c426818b0eca 0x13400d80650052 0x9c23f401f8002)) (q (w 0x22c332867f0d72 0x155c3e38741010e 0xb6c0b482870106 0x220c1eb40278486) (w 0xdc0b98343044a 0x9c3a588090f9a 0x20c0b482870516 0x9e16d82430a5a)))) (q (q (q (w 0x1c0429f83db1399 0x23540a18153027e 0x1e40e88593004e 0x25b40c5801f0012) (w 0x5c285884d11b2 0x402680650052 0xa00fc0170eca 0xe00b801f0096)) (q (w 0x235200bc0210065 0x5c4b6812d018e 0x3200bc0210006 0x2b9c095867102fe) (w 0x128420181570e46 0x1ea43db87a703c6 0x46403280010f12 0x23400b80030032))) (q (q (w 0x4052400d8052 0x2340ab862e803f 0xc4095402783a6 0x55c395808300d2) (w 0x1a0400f808d0032 0xb6c20180250e1e 0x90c01387ff0fca 0x194000800d003e)) (q (w 0xc00c81190052 0x3600b8015002e 0x3400180010085 0x272001c01b0b8e) (w 0xc2c3400d8b8e 0xc0008768802b 0x154c51f87f8802f 0x84049805a8037)))))))) (q (q (q (q (q (q (q (w 0x400888f10992 0xc57b84f90352 0x5c2e1826d002a 0x2bdc0e280fa8023) (w 0x3240b6401789f2 0x4388872d01da 0x4200fc0030992 0x3e447840118b82)) (q (w 0xfc4fe40258002 0x44c08a813b0042 0x2bdc2648243004a 0xc00881190032) (w 0x59c01086168023 0x23c404e80170012 0x4411a8af7002a 0xc3b484c90486))) (q (q (w 0x15a406b40198002 0x1c44257881500a6 0x20143fc86f50286 0x58c14682db0aa6) (w 0x185c201801e804b 0x1fec37b80210286 0x5c004828d004a 0x8d400c8163008a)) (q (w 0x43b4801115ee 0x9b400180150992 0x640b180450b8e 0x411a84c90ed2) (w 0x56008800304da 0x2b7c52581430409 0x1da400385530ff6 0x1c00688f0800f)))) (q (q (q (w 0x8fc09d40078002 0x1c08981150186 0x13243b482db0486 0x4400a8119046a) (w 0xc0cf80030002 0xd3c123826a8007 0x3623b81c8800f 0x19c008c77d0d75)) (q (w 0x1d8200ac00300a2 0x37438f40178006 0x54000809d0006 0x7e00180668033) (w 0x6400f810f01a9 0x17c3614019802a 0x54001801909f2 0x542e080fe802b))) (q (q (w 0x962e080148033 0x276a00cc0190b0d 0xb6c25088150172 0x843bc80250f0e) (w 0x1dbc3c1877b0e3e 0x9600180010ee2 0x302013c01901ba 0x1b4023804908f6)) (q (w 0x77c0a684bd0562 0x16740548a9f0122 0x28040ac80d50196 0x94013809909f2) (w 0x7c00ac0150032 0x2a7c024814c803f 0x4ec2ce80a90226 0x5400f80990196))))) (q (q (q (q (w 0x2c57d40158032 0x1d44009811910ea 0x44a005c0010006 0x6404c800b0276) (w 0xc00a81190ea2 0x4e02885c70017 0x5c08781e9022d 0x17a009c5870026)) (q (w 0x3743a8401589f2 0x5200bc0130006 0xc3a8800b0b8e 0x257c005c0170026) (w 0x562ac800a8027 0x5e000809d0e66 0x6600180150f05 0x7d200fc06b0015))) (q (q (w 0x9e00c80258002 0x241a0877f1405 0x25241e783d10fde 0x15641c685270042) (w 0x2884009800b025e 0xa600589c70016 0xa4015c19f0015 0xc613086f68053)) (q (w 0xb6c14d84591159 0x15644128a8b0062 0x404004806b004a 0x4c01485c30016) (w 0xa60158019002e 0xa601489c70015 0x1a0408c82130cad 0x1564018402b8232)))) (q (q (q (w 0x1c0400580250262 0x5c01581190d02 0x400180290ea2 0x1fba014c5c1002f) (w 0x543fd882510be 0x9c01080290016 0x171c0058743003e 0x171c00b4015802e)) (q (w 0x29340a58212804f 0x12843b583311286 0x15643a587ef104a 0x844a483d10012) (w 0x9400f838d0a4e 0x2884296850b076a 0x5400c85c10016 0x2c0cf8013002e))) (q (q (w 0x171c015400b804e 0x5400580030ea2 0x1292000c001002e 0x1e32001c0010006) (w 0x1d94001800101ba 0x60008af70002 0x449681210245 0x2e17480008007)) (q (w 0x2009c2f10001 0x38c0004015839a 0x6606f8000802f 0x200fc0d90001) (w 0xb2c000402585da 0xa617b8000804f 0x2015c9c10001 0xbc0004031816e)))))) (q (q (q (q (q (w 0xce5468000805f 0x201bc4210001 0x2a54000403b81c2 0x10e4ee8000807f) (w 0x2022c10b0001 0x10400040478822 0x1264d580008083 0x2016c02d0001)) (q (w 0xbd4000404b874a 0x14613e8000809b 0x2027c04f0001 0x48c0004053858e) (w 0x176094800080b7 0x202fc2110001 0x233c0004063826e 0x19e47c800080cb))) (q (q (w 0x2034c1470001 0x2d40be4001835e 0xbe02f802f00d7 0xc5c3b8898b0e45) (w 0x161a02fc6450bfa 0x161a008c0110272 0x4600884f700d2 0x172024c28f0091)) (q (w 0x442c384f70b86 0xbe031802e8023 0x1ac201bc151006d 0x1cdc49286fd0952) (w 0x1a639185bd0e52 0x1da402c801b1435 0x24361898b0bf2 0x185c4758a3a8037)))) (q (q (q (w 0x1b0c4c585f7046a 0x2ba02cc70111e2 0x1b342e285c30036 0x4c035401b8012) (w 0xf3a009c06300a6 0x1140198b1312c6 0x4e0318013008b 0x240a029c0370b99)) (q (w 0x8e2035c62f03ce 0x258c06980ad10ee 0x14c01b8b130136 0x4402280130aea) (w 0x5c017401380c6 0x23641e3804880a7 0x5fc024c4a5110e 0x134013823b0166))) (q (q (w 0x4c020892f0b8a 0x2a1a026c02f00c6 0x23a005c02d0016 0x10344d6844908e2) (w 0x79c30985510672 0x173458989630c5e 0x18c49780410016 0x1b60268053005e)) (q (w 0x17c33885570f81 0x2442e80d3041a 0xb4c005806900da 0x7c029892f0186) (w 0x13401780130082 0x1a64df896c80bf 0x1cc2248375054d 0xf6c48688d500d2))))) (q (q (q (q (w 0x12402b85cb01d2 0x258c2a88339081a 0x8ec059803102fe 0xfc019817b04be) (w 0x17c0698043004e 0x30c00f8041009a 0x4c029892f00c6 0x6a400d4013805e)) (q (w 0xbc061801309f2 0x2400f80590022 0xbc06180110352 0x2bdc029801309f2) (w 0xfbc32440138026 0xdc57d811d1626 0x7c351804500ba 0xc082401b8022))) (q (q (w 0x18c00d801f0e02 0x18ba001c02f0026 0x2bec08d811d01ce 0x18c0178003003e) (w 0x7c3e440038026 0x2c19380570b96 0x544016805d0076 0x2e08c80110b8a)) (q (w 0x16c380811f11b1 0xbc005801f023a 0x2bdc001801300c6 0x1c412c40038006) (w 0x2cc27c400b81de 0x44001800b0132 0x14743de808e8007 0x170403580448017)))) (q (q (q (w 0x22009c0630006 0x4c27c800b00b2 0xc2e0801f002e 0x2e01780c30022) (w 0x18f444d88cb01e1 0x1f3440a83170c76 0x62c4b6851905ce 0x30c46c88d50766)) (q (w 0x17242e38701121a 0x5c00f8af70b82 0x18c001802f0016 0x171c2e48afa8017) (w 0xc005802f003e 0x14415280be8017 0x4400580990006 0x257c001c01100ce))) (q (q (w 0x463a180028017 0xa009c7650005 0xa00bc5c5047a 0x442e0801300fa) (w 0x210c0014017802e 0xe9c1f482168037 0x3413586f713e6 0x363d98003069e)) (q (w 0x1134243839309c1 0x24841ad84130942 0x843f784030be6 0x17d447588b70cea) (w 0x20c4f785f70bf2 0x1ecc139800d0012 0xc29685591012 0xc0cf801b076a))))))) (q (q (q (q (q (w 0x10ec45e801c801b 0x11342cb832905ca 0xcc4145828708a2 0x1fec32984a10fa6) (w 0x3342e385cf0a92 0x1d2c40480030072 0x763f784030106 0x126c25081650ff5)) (q (w 0x1fbc201801d0a56 0xcfc00480830042 0x9cc41d86f7000e 0x7ec3d980351632) (w 0xc296855903fe 0x3400d83b50a16 0x67c00580170026 0xfec37b400d8006))) (q (q (w 0x760e480610896 0x740048a1b00a9 0x172c54587fb0942 0x1d2c41180210fde) (w 0xc29685c90ab2 0x4c006801b076a 0xc0cf800b002e 0x4a004c7510022)) (q (w 0x14541e74007800e 0xac4028838d0002 0x1fbc2508331149a 0x171c3ef87fb0042) (w 0x67c3a58825000e 0x157c2b18013076a 0x242e080030ab2 0xa003c00312be)))) (q (q (q (w 0xa4015400b8d16 0x286c2e6833110ca 0x1f7c3a5803d0ff6 0x1abc493400d8fde) (w 0x15ec38b89150056 0x14e427988a30a7e 0x5400088251516 0x100c00685c3071a)) (q (w 0x2c3ef80210fde 0xf40cf87b31046 0x1c0048013076a 0xc2ac855f0ac6) (w 0x8c00140018022 0x156405140078002 0x9401580048013 0x400180070012))) (q (q (w 0x1ecc0928074800f 0x400980030ab2 0x4400385cb000e 0x1e00c804a8003) (w 0x6408b804f008d 0x4001819f000e 0x14088895e800f 0x12c00040058ab2)) (q (w 0x8443d800c8013 0x67c00c80090002 0x157c2ac87650aca 0x1c00080030ac6) (w 0x3a002c003000a 0x22003c0030abe 0x140038005007a 0x149a002c0010032))))) (w 0x4009806509de 0x1819f000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h67 h69 h71 h95 h97 h120 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2517182 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4141,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1156,(R u57 Z2070 57),Z3489⟩,⟨Z529,(R (R Z1392 u95 95) u123 123),Z2271,Z3765⟩,⟨Z720,Z1545,(R u34 (R u18 Z2561 18) 34),Z3943⟩,⟨Z926,(R u69 Z1882 69),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4045⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4161,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,Z1200,(R u98 Z2148 98),Z3572⟩,⟨Z593,Z1421,Z2332,Z3858⟩,⟨Z781,(R u128 Z1650 128),Z2647,Z3965⟩,⟨Z995,(R u34 Z1924 34),(R (R Z3092 u59 59) u64 64),Z4065⟩⟩,⟨⟨Z353,(R u57 Z1242 57),Z2211,Z3617⟩,⟨Z617,(R (R Z1471 u31 31) u61 61),Z2365,Z3897⟩,⟨Z797,Z1746,Z2755,Z3993⟩,⟨Z1053,(R u55 Z1974 55),(R u128 (R u127 Z3291 127) 128),Z4103⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1325 82),Z2241,Z3719⟩,⟨(R u69 Z659 69),Z1510,(R (R Z2459 u47 47) u64 64),Z3919⟩,⟨Z819,(R u34 Z1810 34),(R u63 (R u55 Z2823 55) 63),Z4026⟩,⟨(R u82 Z1107 82),Z2028,Z3335,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4145 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2112 u73 73) u97 97),Z3496⟩,⟨Z545,Z1398,(R (R Z2299 u47 47) u61 61),Z3816⟩,⟨(R (R Z747 u31 31) u47 47),Z1550,(R u98 (R u82 Z2587 82) 98),Z3949⟩,⟨Z950,Z1892,(R u57 Z2969 57),Z4050⟩⟩,⟨⟨(R u69 Z277 69),Z1211,(R u98 Z2158 98),Z3579⟩,⟨Z599,Z1426,Z2339,Z3864⟩,⟨Z785,(R u34 (R u1 Z1663 1) 34),Z2682,Z3971⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),(R u128 Z3115 128),Z4070⟩⟩,⟨⟨Z399,(R (R (R Z1285 u73 73) u81 81) u121 121),(R (R Z2222 u111 111) u123 123),Z3632⟩,⟨Z628,(R Z1494 u95 95),Z2370,Z3903⟩,⟨Z807,Z1777,Z2776,Z4007⟩,⟨Z1064,(R (R Z2005 u111 111) u119 119),(R u128 (R u127 Z3297 127) 128),Z4108⟩⟩,⟨⟨Z497,(R u82 Z1334 82),Z2252,Z3733⟩,⟨Z678,Z1527,(R u128 Z2477 128),Z3925⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),(R u55 Z2862 55),(R Z4030 u120 120)⟩,⟨(R u82 Z1115 82),Z2041,Z3385,Z4126⟩⟩⟩,⟨⟨⟨⟨Z185,Z4151,Z185,Z185⟩,Z1187,(R u34 Z2122 34),Z3506⟩,⟨(R (R Z560 u67 67) u73 73),Z1403,Z2320,Z3833⟩,⟨(R (R Z773 u95 95) u111 111),Z1617,Z2623,Z3954⟩,⟨(R (R Z966 u67 67) u81 81),Z1905,Z2991,Z4056⟩⟩,⟨⟨Z288,Z1222,Z2170,Z3591⟩,⟨Z606,Z1430,Z2356,Z3874⟩,⟨Z789,(R u34 Z1719 34),Z2745,Z3976⟩,⟨(R u82 Z1010 82),(R u98 Z1950 98),(R (R Z3198 u61 61) u64 64),Z4074⟩⟩,⟨⟨(R Z403 u71 71),(R u18 Z1290 18),Z2228,Z3642⟩,⟨Z637,(R (R Z1499 u95 95) u125 125),Z2380,Z3909⟩,⟨Z811,(R (R Z1794 u67 67) u97 97),(R Z2805 u120 120),Z4017⟩,⟨Z1076,Z2011,Z3318,Z4113⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z1364 u31 31) u59 59),Z2256,Z3741⟩,⟨Z703,Z1533,(R Z2483 u111 111),Z3931⟩,⟨(R u18 Z890 18),(R u98 Z1838 98),(R u55 Z2869 55),Z4035⟩,⟨Z1129,Z2052,Z3456,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4156,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1196,(R u34 Z2132 34),Z3525⟩,⟨Z572,Z1412,(R (R Z2328 u111 111) u125 125),Z3841⟩,⟨Z777,(R (R Z1631 u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3959⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),Z3071,Z4060⟩⟩,⟨⟨Z317,(R Z1234 u120 120),(R (R Z2195 u47 47) u59 59),Z3613⟩,⟨Z613,Z1440,Z2361,Z3879⟩,⟨Z793,(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),Z3981⟩,⟨Z1025,(R u55 Z1964 55),(R u128 Z3217 128),Z4079⟩⟩,⟨⟨(R u1 Z411 1),(R u18 Z1303 18),Z2233,Z3670⟩,⟨(R u69 Z652 69),Z1503,Z2448,(R Z3914 u120 120)⟩,⟨Z815,(R u34 Z1800 34),(R u63 (R u55 Z2815 55) 63),Z4022⟩,⟨(R u18 Z1087 18),Z2020,Z3327,Z4117⟩⟩,⟨⟨Z522,Z1381,Z2262,Z3760⟩,⟨Z714,Z1538,(R (R (R Z2539 u81 81) u97 97) u121 121),Z3938⟩,⟨(R u82 Z909 82),Z1852,(R u57 Z2922 57),Z4040⟩,⟨(R u55 Z1136 55),(R Z2062 u120 120),Z3463,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4142,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1176 u71 71) u95 95),(R u57 Z2076 57),Z3491⟩,⟨Z531,(R (R Z1393 u95 95) u123 123),Z2276,Z3771⟩,⟨Z721,Z1546,(R u98 (R u82 Z2577 82) 98),Z3944⟩,⟨Z934,Z1886,Z2965,(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u71 71),(R Z4163 u120 120),(R (R u69 Z244 69) u71 71),(R (R u69 Z244 69) u71 71)⟩,Z1202,(R u98 Z2152 98),Z3574⟩,⟨Z594,Z1423,Z2333,Z3859⟩,⟨Z782,(R u128 Z1651 128),Z2664,Z3966⟩,⟨(R u82 Z997 82),(R u98 Z1932 98),(R (R Z3093 u59 59) u64 64),Z4067⟩⟩,⟨⟨Z392,(R u57 Z1248 57),(R (R Z2217 u111 111) u123 123),Z3618⟩,⟨Z618,(R (R Z1473 u31 31) u61 61),Z2367,Z3900⟩,⟨Z804,Z1751,Z2767,Z3995⟩,⟨(R u69 Z1057 69),(R u55 Z1977 55),(R u128 (R u127 Z3293 127) 128),Z4104⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1328 82),Z2242,Z3722⟩,⟨(R u69 Z664 69),Z1513,(R (R Z2460 u47 47) u64 64),Z3922⟩,⟨Z820,(R u34 Z1812 34),(R u63 (R u55 Z2824 55) 63),Z4027⟩,⟨(R u82 Z1108 82),Z2029,Z3337,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4146 u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z2114 u73 73) u97 97) u121 121),Z3498⟩,⟨Z548,Z1399,(R (R Z2300 u47 47) u61 61),Z3823⟩,⟨(R (R Z748 u31 31) u47 47),Z1551,Z2594,Z3950⟩,⟨Z952,(R u69 Z1893 69),(R u57 Z2971 57),Z4053⟩⟩,⟨⟨(R u69 Z281 69),Z1213,(R u98 Z2160 98),Z3582⟩,⟨Z600,Z1427,Z2341,Z3866⟩,⟨Z786,(R u34 (R u1 Z1666 1) 34),(R Z2699 u120 120),Z3972⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),(R Z3121 u123 123),Z4071⟩⟩,⟨⟨(R Z400 u71 71),(R (R (R Z1286 u73 73) u81 81) u121 121),Z2223,Z3637⟩,⟨Z630,(R (R Z1495 u95 95) u125 125),Z2374,Z3906⟩,⟨Z808,Z1778,Z2787,(R Z4009 u120 120)⟩,⟨(R u69 Z1065 69),(R (R (R Z2008 u71 71) u111 111) u119 119),(R u128 (R u127 Z3300 127) 128),Z4109⟩⟩,⟨⟨Z498,Z1337,Z2253,Z3735⟩,⟨Z690,Z1528,(R u128 Z2478 128),Z3928⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),(R u55 Z2863 55),Z4032⟩,⟨(R u82 Z1120 82),Z2042,Z3417,Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4152,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1190,(R u34 Z2125 34),Z3509⟩,⟨(R (R Z562 u67 67) u73 73),Z1404,(R (R Z2323 u111 111) u125 125),Z3835⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R (R Z1628 u31 31) u64 64),Z2624,Z3955⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1906 34),(R Z3012 u121 121),Z4057⟩⟩,⟨⟨Z305,Z1225,Z2174,Z3593⟩,⟨Z607,Z1432,Z2357,Z3875⟩,⟨Z790,(R u34 (R Z1729 u2 2) 34),(R (R Z2747 u119 119) u125 125),(R Z3977 u120 120)⟩,⟨(R u82 Z1011 82),Z1955,(R (R Z3199 u61 61) u64 64),(R Z4075 u120 120)⟩⟩,⟨⟨(R Z404 u71 71),(R u18 Z1297 18),Z2229,Z3644⟩,⟨(R u69 Z646 69),Z1500,Z2381,Z3911⟩,⟨Z812,(R (R Z1795 u67 67) u97 97),(R u63 (R u55 Z2808 55) 63),Z4018⟩,⟨(R u18 Z1077 18),Z2013,Z3319,Z4114⟩⟩,⟨⟨Z512,(R (R Z1366 u31 31) u59 59),Z2257,Z3756⟩,⟨Z705,Z1534,Z2488,Z3934⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z2872,Z4036⟩,⟨Z1130,Z2055,Z3458,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4157,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,Z1197,(R u34 Z2135 34),Z3546⟩,⟨Z581,Z1413,Z2329,Z3847⟩,⟨Z778,(R u128 Z1645 128),(R Z2643 u119 119),Z3960⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),Z3085,(R Z4061 u120 120)⟩⟩,⟨⟨Z318,Z1235,(R (R Z2196 u47 47) u59 59),Z3614⟩,⟨Z614,Z1447,Z2362,Z3881⟩,⟨Z794,(R u98 Z1740 98),(R Z2751 u125 125),Z3983⟩,⟨(R Z1046 u5 5),Z1965,(R u128 Z3218 128),Z4081⟩⟩,⟨⟨(R u1 Z415 1),(R u82 Z1316 82),Z2235,Z3680⟩,⟨(R u69 Z653 69),Z1504,Z2453,Z3916⟩,⟨Z816,(R u34 Z1801 34),(R u63 (R u55 Z2817 55) 63),Z4023⟩,⟨(R u18 Z1088 18),Z2021,Z3328,Z4118⟩⟩,⟨⟨Z524,(R Z1388 u95 95),Z2265,Z3762⟩,⟨Z717,Z1540,(R u34 (R u18 Z2551 18) 34),Z3939⟩,⟨(R u82 Z910 82),(R Z1875 u5 5),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4041⟩,⟨(R u55 Z1139 55),(R Z2063 u120 120),Z3465,(R Z4137 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z4143,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1177 u95 95) u119 119),(R u57 Z2080 57),Z3493⟩,⟨Z532,Z1394,Z2283,Z3773⟩,⟨Z723,Z1548,(R u98 (R u82 Z2583 82) 98),Z3945⟩,⟨Z940,(R u69 Z1887 69),(R u57 Z2966 57),Z4048⟩⟩,⟨⟨⟨(R u69 Z275 69),(R Z4164 u120 120),(R u69 Z275 69),(R u69 Z275 69)⟩,Z1205,(R u98 Z2154 98),Z3575⟩,⟨Z595,Z1424,Z2335,Z3860⟩,⟨Z783,(R u128 Z1652 128),Z2665,Z3969⟩,⟨(R u82 Z998 82),(R u98 Z1936 98),(R (R Z3094 u59 59) u64 64),Z4068⟩⟩,⟨⟨Z395,Z1256,(R (R Z2219 u111 111) u123 123),Z3619⟩,⟨Z621,Z1478,Z2368,Z3901⟩,⟨Z805,Z1753,Z2768,Z3997⟩,⟨Z1058,(R Z1980 u47 47),(R u128 (R u127 Z3294 127) 128),Z4105⟩⟩,⟨⟨(R u1 Z424 1),(R u82 Z1331 82),Z2245,Z3724⟩,⟨(R Z667 u73 73),Z1515,(R u128 Z2473 128),Z3923⟩,⟨Z821,(R u98 Z1826 98),(R u63 (R u55 Z2826 55) 63),Z4028⟩,⟨(R u82 Z1109 82),Z2031,Z3339,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4149,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,(R (R (R Z2115 u73 73) u97 97) u121 121),Z3500⟩,⟨Z557,Z1400,(R (R Z2302 u47 47) u61 61),Z3826⟩,⟨(R (R Z749 u31 31) u47 47),Z1552,(R u55 Z2606 55),Z3951⟩,⟨Z961,(R u69 Z1894 69),(R u57 Z2972 57),Z4054⟩⟩,⟨⟨(R u69 Z282 69),Z1214,(R u98 Z2161 98),Z3585⟩,⟨Z601,Z1428,Z2343,Z3868⟩,⟨Z787,(R u34 (R u1 Z1668 1) 34),Z2700,Z3974⟩,⟨(R u82 Z1008 82),(R u98 Z1948 98),Z3177,Z4072⟩⟩,⟨⟨(R Z401 u71 71),(R (R (R Z1287 u73 73) u81 81) u121 121),Z2224,Z3639⟩,⟨Z631,(R (R Z1496 u95 95) u125 125),Z2375,Z3907⟩,⟨Z809,Z1780,Z2789,Z4013⟩,⟨(R u69 Z1069 69),(R (R (R Z2009 u71 71) u111 111) u119 119),(R u128 (R Z3316 u120 120) 128),(R Z4110 u120 120)⟩⟩,⟨⟨Z501,Z1341,Z2254,Z3737⟩,⟨Z694,Z1529,(R u128 Z2480 128),Z3929⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),(R u55 Z2865 55),Z4033⟩,⟨(R u82 Z1121 82),Z2044,Z3437,Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4153,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1191,(R u34 Z2128 34),Z3521⟩,⟨(R (R Z564 u67 67) u73 73),Z1406,(R (R Z2325 u111 111) u125 125),Z3837⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R (R Z1629 u31 31) u64 64),Z2636,Z3956⟩,⟨(R (R Z969 u67 67) u81 81),(R u34 Z1910 34),(R Z3015 u121 121),Z4058⟩⟩,⟨⟨Z308,(R Z1230 u120 120),(R (R Z2191 u47 47) u59 59),Z3595⟩,⟨Z611,Z1437,Z2358,Z3876⟩,⟨Z791,(R u98 Z1735 98),(R (R Z2748 u119 119) u125 125),Z3979⟩,⟨(R u82 Z1012 82),Z1958,(R (R Z3200 u61 61) u64 64),Z4077⟩⟩,⟨⟨Z405,(R u18 Z1299 18),Z2230,Z3651⟩,⟨Z647,Z1501,Z2435,Z3912⟩,⟨Z813,(R (R Z1796 u67 67) u97 97),(R u63 (R u55 Z2811 55) 63),Z4019⟩,⟨(R u18 Z1081 18),Z2016,Z3321,Z4115⟩⟩,⟨⟨Z518,(R (R Z1367 u31 31) u59 59),Z2258,Z3758⟩,⟨Z711,Z1535,Z2511,Z3935⟩,⟨(R u82 Z906 82),(R u98 Z1840 98),(R Z2885 u64 64),Z4038⟩,⟨(R u55 Z1133 55),(R Z2058 u120 120),Z3460,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R Z4158 u120 120),(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,Z1198,(R u34 Z2137 34),Z3559⟩,⟨Z588,Z1415,Z2330,Z3849⟩,⟨Z779,(R u128 Z1647 128),(R (R Z2645 u119 119) u123 123),Z3963⟩,⟨(R u18 Z981 18),(R u34 Z1918 34),Z3086,Z4063⟩⟩,⟨⟨Z320,Z1236,Z2200,Z3615⟩,⟨Z615,(R (R Z1469 u31 31) u61 61),Z2363,Z3895⟩,⟨Z795,(R u98 Z1742 98),(R (R Z2752 u119 119) u125 125),Z3985⟩,⟨Z1051,(R u55 Z1968 55),Z3222,Z4093⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1319 82),Z2236,Z3716⟩,⟨Z654,Z1507,(R (R Z2456 u47 47) u64 64),Z3917⟩,⟨Z817,(R u34 Z1802 34),(R u63 (R u55 Z2820 55) 63),Z4024⟩,⟨(R u18 Z1094 18),Z2025,Z3331,Z4119⟩⟩,⟨⟨Z525,(R (R Z1389 u95 95) u123 123),Z2267,Z3763⟩,⟨Z718,Z1541,(R u34 (R u18 Z2557 18) 34),Z3940⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1880,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4042⟩,⟨(R u55 Z1145 55),Z2064,Z3467,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z101 1),Z4144,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2091,Z3495⟩,⟨Z544,Z1395,(R (R Z2297 u47 47) u61 61),Z3774⟩,⟨Z724,Z1549,(R u98 (R u82 Z2586 82) 98),Z3946⟩,⟨Z948,(R u69 Z1888 69),(R u57 Z2968 57),Z4049⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4167,(R u69 Z276 69),(R u69 Z276 69)⟩,Z1210,(R u98 Z2157 98),Z3578⟩,⟨Z598,Z1425,Z2337,Z3861⟩,⟨Z784,(R Z1653 u95 95),Z2681,Z3970⟩,⟨(R u82 Z999 82),(R u98 Z1937 98),(R (R Z3096 u59 59) u64 64),Z4069⟩⟩,⟨⟨Z398,Z1262,(R (R Z2221 u111 111) u123 123),Z3620⟩,⟨Z622,Z1479,Z2369,Z3902⟩,⟨Z806,Z1769,Z2773,Z4005⟩,⟨(R u69 Z1063 69),Z1985,(R u128 (R u127 Z3296 127) 128),Z4106⟩⟩,⟨⟨(R Z483 u2 2),(R u82 Z1332 82),Z2250,Z3732⟩,⟨Z675,Z1516,(R u128 Z2475 128),Z3924⟩,⟨Z829,(R u98 Z1827 98),(R u55 Z2860 55),Z4029⟩,⟨(R u82 Z1113 82),Z2039,Z3341,Z4125⟩⟩⟩,⟨⟨⟨⟨Z184,Z4150,Z184,Z184⟩,Z1184,(R (R (R Z2116 u73 73) u97 97) u121 121),Z3505⟩,⟨(R (R Z559 u67 67) u73 73),Z1401,Z2309,Z3829⟩,⟨Z751,Z1606,(R u55 Z2607 55),Z3952⟩,⟨(R (R Z964 u67 67) u81 81),(R u69 Z1898 69),Z2978,Z4055⟩⟩,⟨⟨Z287,Z1216,(R u98 Z2163 98),Z3589⟩,⟨Z605,Z1429,Z2345,Z3873⟩,⟨Z788,(R u34 (R u1 Z1669 1) 34),(R u55 Z2712 55),Z3975⟩,⟨(R u82 Z1009 82),(R u98 Z1949 98),Z3194,Z4073⟩⟩,⟨⟨(R Z402 u71 71),Z1288,Z2226,Z3641⟩,⟨Z634,(R (R Z1497 u95 95) u125 125),Z2376,Z3908⟩,⟨Z810,Z1789,(R Z2801 u120 120),Z4015⟩,⟨(R Z1071 u81 81),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3317,Z4112⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z1363 u31 31) u59 59),Z2255,Z3739⟩,⟨Z695,Z1532,(R u128 Z2481 128),Z3930⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),(R u55 Z2866 55),Z4034⟩,⟨Z1126,Z2046,Z3439,(R Z4129 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R Z4154 u120 120),(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,Z1192,(R u34 Z2131 34),Z3524⟩,⟨Z565,Z1407,(R (R Z2326 u111 111) u125 125),Z3840⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R (R Z1630 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),(R Z3957 u120 120)⟩,⟨Z970,(R u34 Z1911 34),(R Z3016 u121 121),Z4059⟩⟩,⟨⟨Z309,(R Z1231 u120 120),(R (R Z2193 u47 47) u59 59),Z3596⟩,⟨Z612,Z1439,Z2359,Z3878⟩,⟨Z792,(R u98 Z1736 98),(R Z2749 u119 119),Z3980⟩,⟨Z1023,(R u55 Z1961 55),(R (R Z3201 u61 61) u64 64),Z4078⟩⟩,⟨⟨(R u1 Z408 1),(R u18 Z1302 18),Z2231,Z3661⟩,⟨Z648,Z1502,Z2446,Z3913⟩,⟨Z814,Z1799,(R u63 (R u55 Z2814 55) 63),Z4020⟩,⟨(R u18 Z1083 18),Z2019,Z3325,Z4116⟩⟩,⟨⟨Z519,Z1370,Z2259,Z3759⟩,⟨Z712,Z1536,(R (R (R Z2538 u81 81) u97 97) u121 121),(R Z3936 u120 120)⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),(R u57 Z2921 57),Z4039⟩,⟨Z1135,(R Z2061 u120 120),Z3462,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4160,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,Z1199,(R u98 Z2145 98),Z3561⟩,⟨Z590,Z1420,Z2331,Z3854⟩,⟨Z780,(R u128 Z1648 128),(R (R Z2646 u119 119) u123 123),Z3964⟩,⟨(R u18 Z985 18),(R u34 Z1922 34),Z3087,Z4064⟩⟩,⟨⟨(R Z323 u5 5),(R u57 Z1239 57),Z2205,Z3616⟩,⟨Z616,(R (R Z1470 u31 31) u61 61),Z2364,Z3896⟩,⟨Z796,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2753,Z3987⟩,⟨(R u69 Z1052 69),(R u55 Z1970 55),(R Z3228 u125 125),(R Z4095 u120 120)⟩⟩,⟨⟨(R u1 Z420 1),(R u82 Z1322 82),Z2240,Z3718⟩,⟨(R u69 Z658 69),Z1509,(R (R Z2458 u47 47) u64 64),Z3918⟩,⟨Z818,(R u34 Z1803 34),(R u63 (R u55 Z2821 55) 63),Z4025⟩,⟨(R u82 Z1103 82),Z2026,Z3333,(R Z4120 u120 120)⟩⟩,⟨⟨Z528,(R (R Z1390 u95 95) u123 123),Z2269,Z3764⟩,⟨Z719,Z1542,(R u34 (R u18 Z2560 18) 34),Z3941⟩,⟨Z917,Z1881,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4044⟩,⟨(R u55 Z1148 55),(R u57 Z2067 57),Z3488,Z4140⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
