import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (lf 90119) (lf 4094107701) (lf 7047274567) (lf 3277173)) (node (lf 1187857) (lf 47834058006599) (lf 1657386792259289136) (lf 138548935098396)) (node (lf 8117414155484147122316) (lf 936862535504150670) (lf 139104664395965) (lf 15435874362)) (node (lf 15637815465) (lf 16644735176) (lf 3522875) (lf 16107044965))) (node (node (lf 4764852231) (lf 1515577) (lf 136905372803303) (lf 3383707)) (node (lf 10134659219) (lf 1712329) (lf 134706483716307) (lf 16643981342)) (node (lf 53328528793617) (lf 101553310987325458780586000) (lf 3514795) (lf 16643981376)) (node (lf 1417261) (lf 53332555817037) (lf 3195211) (lf 136355683172466))) (node (node (lf 2885804043) (lf 35738222026797) (lf 1630361895557480490) (lf 136349106503696)) (node (lf 47830836387863) (lf 120410282221707) (lf 139104664576181) (lf 15436374118)) (node (lf 811043) (lf 8265082710607389065360) (lf 3408159) (lf 126457662455886)) (node (lf 15906218125) (lf 139103053766869) (lf 3490139) (lf 15906218125))) (node (node (lf 112711552868493) (lf 1441187618644951072) (lf 132507057873069) (lf 16643981336)) (node (lf 32437673615371) (lf 15906480331) (lf 2039929) (lf 14630469678)) (node (lf 10847144904496058220550) (lf 7852433429) (lf 3244331) (lf 14630559834)) (node (lf 132503030833297) (lf 193520556802080) (lf 3309929) (lf 132503030833297)))) (node (node (node (lf 9518817198302440800262) (lf 7852171285) (lf 128108608643271) (lf 3252619)) (node (lf 114908697043081) (lf 127007083520135) (lf 132506990739632) (lf 475166)) (node (lf 1288047087694594062) (lf 1712209) (lf 139104597278908) (lf 16643981370)) (node (lf 32438747504683) (lf 1558296054712647706) (lf 3408193) (lf 128658296356966))) (node (node (lf 11208351879) (lf 66524816023593) (lf 136904835915945) (lf 9664151568)) (node (lf 12013723795) (lf 15638012041) (lf 134156727894226) (lf 475171)) (node (lf 53330676293661) (lf 123709085573321) (lf 3293453) (lf 14630469699)) (node (lf 4094042157) (lf 68725718605901) (lf 3408207) (lf 4094042157))) (node (node (lf 10403045515) (lf 68723839311925) (lf 129758144512170) (lf 376856)) (node (lf 10134634630) (lf 129207314768011) (lf 139104664330421) (lf 16107462768)) (node (lf 1859747) (lf 50033618214931) (lf 3522847) (lf 136353267253326)) (node (lf 1360113478899417102) (lf 139103053766813) (lf 3375457) (lf 1360113478899417102))) (node (node (lf 43432789811215) (lf 811075) (lf 139104396091597) (lf 10469457948)) (node (lf 120407060603027) (lf 15906611405) (lf 1693419988130267192) (lf 15704342574)) (node (lf 3288670247) (lf 14295916693) (lf 3457327) (lf 133055537627226)) (node (lf 131953275011216) (lf 1859683) (lf 3441003) (lf 131953275011216)))) (node (node (node (lf 1204363) (lf 12416622741) (lf 127558852821158) (lf 3424633)) (node (lf 1204243) (lf 1646665) (lf 1085497268139327664) (lf 704542)) (node (lf 18144022470681) (lf 62127843434569) (lf 3162371) (lf 704576)) (node (lf 58827831894059) (lf 121510733439131) (lf 3522881) (lf 138553901154406))) (node (node (lf 13356032135) (lf 16711622825) (lf 136904835670185) (lf 9664380944)) (node (lf 14161436819) (lf 58829979607051) (lf 2007157) (lf 1335363)) (node (lf 53330676293649) (lf 123709085573265) (lf 3277079) (lf 16107044931)) (node (lf 12684992683) (lf 68725987057741) (lf 3293521) (lf 12684992683))) (node (node (lf 13624369291) (lf 139100905971869) (lf 68727060930667) (lf 13825064984)) (node (lf 1269787) (lf 1679437) (lf 1135043461982617780) (lf 16644333688)) (node (lf 1417379) (lf 133605361344659) (lf 3260709) (lf 827478)) (node (lf 35737416622125) (lf 123709890863261) (lf 3514795) (lf 35737416622125))) (node (node (lf 43433863536651) (lf 630857) (lf 1135039063399416012) (lf 10469687324)) (node (lf 1286173) (lf 1695823) (lf 136905574121656) (lf 16912449582)) (node (lf 3825606697) (lf 16443482325) (lf 3195187) (lf 126458870415456)) (node (lf 16308936883) (lf 128658297348258) (lf 3244397) (lf 16308936883)))) (node (node (node (lf 1105927) (lf 1466535) (lf 66528037642281) (lf 3375485)) (node (lf 5570224147) (lf 14027399367) (lf 7718330451) (lf 15435874334)) (node (lf 18144022437905) (lf 62128917192781) (lf 3293443) (lf 15435874368)) (node (lf 129204227498123) (lf 120960977551514) (lf 3227973) (lf 138554169589866))) (node (node (lf 9740205152083120300038) (lf 1414163272302936090) (lf 59930564976683) (lf 126453501706256)) (node (lf 116560313417877) (lf 120410416455883) (lf 139104933028083) (lf 15033172003)) (node (lf 15033704592) (lf 132505178579089) (lf 3277083) (lf 13825130574)) (node (lf 11879686285) (lf 123709890978005) (lf 3539287) (lf 11879686285))) (node (node (lf 9887797121271134789642) (lf 35738222010417) (lf 110016824868412175078228012) (lf 827416)) (node (lf 32437539397651) (lf 7315628109) (lf 942183) (lf 524334)) (node (lf 98967590600866) (lf 1744981) (lf 3211559) (lf 16241279062)) (node (lf 62126769446959) (lf 8265136760400524181660) (lf 3309923) (lf 62126769446959))) (node (node (lf 81605370651179753903570950) (lf 1745097) (lf 1974385) (lf 128653330300956)) (node (lf 103914654638235) (lf 1504246261309063182) (lf 1711436585662906428) (lf 704570)) (node (lf 11879653543) (lf 1540278906820018198) (lf 3359035) (lf 136354475212896)) (node (lf 1482805) (lf 860261) (lf 3457393) (lf 1482805))))) (node (node (node (node (lf 155655) (lf 7852204085) (lf 7047274535) (lf 3309941)) (node (lf 82208726765350394861289480) (lf 47834057990151) (lf 132507057856721) (lf 286750)) (node (lf 8117414157133615890572) (lf 114363102478478) (lf 139104127525053) (lf 15704342586)) (node (lf 15637881001) (lf 136354475966664) (lf 3277117) (lf 16241279077))) (node (node (lf 2617434119) (lf 35737953542169) (lf 132506789404873) (lf 9663873040)) (node (lf 10403094675) (lf 15638077641) (lf 134706483716275) (lf 16912449566)) (node (lf 53330676293663) (lf 123709085573325) (lf 3547567) (lf 16912449600)) (node (lf 3288703019) (lf 68725987057755) (lf 3244363) (lf 138554706460786))) (node (node (lf 2885902347) (lf 35738222026781) (lf 130307900334283) (lf 138548129792016)) (node (lf 47830836371475) (lf 129207314800843) (lf 134706483601589) (lf 15704342563)) (node (lf 1368227) (lf 8855446076609772716176) (lf 3440927) (lf 128656685744206)) (node (lf 8707709976289488486540) (lf 121510733455517) (lf 3539291) (lf 8707709976289488486540))) (node (node (lf 112711552966797) (lf 581699) (lf 139104127639757) (lf 16912449560)) (node (lf 50029859659787) (lf 13758980237) (lf 8121131113) (lf 15033172014)) (node (lf 15503532199) (lf 1745107) (lf 3326251) (lf 126458467762266)) (node (lf 132503030800529) (lf 1585320401323032608) (lf 3342697) (lf 132503030800529)))) (node (node (node (lf 1138823) (lf 12685058227) (lf 128108608643239) (lf 3277175)) (node (lf 114910844559497) (lf 127007486173319) (lf 1085497268139327664) (lf 524318)) (node (lf 1288047087694561294) (lf 53331750412365) (lf 139104060407996) (lf 16912449594)) (node (lf 58827026571307) (lf 1558296054712582170) (lf 3440961) (lf 131956831289446))) (node (node (lf 13355835527) (lf 66524816023577) (lf 136905372803273) (lf 9664200720)) (node (lf 14161207443) (lf 1663051) (lf 134156727894194) (lf 1335354)) (node (lf 35736342700049) (lf 132505178595529) (lf 3244303) (lf 15033172035)) (node (lf 7315365933) (lf 68725718605853) (lf 3457359) (lf 7315365933))) (node (node (lf 11476787339) (lf 68723839311917) (lf 129758144315562) (lf 475160)) (node (lf 10330428900450345598996) (lf 981897982156300426) (lf 1135043461982863540) (lf 16241279011)) (node (lf 368681) (lf 102158438002440724053245970) (lf 3178789) (lf 138552290541646)) (node (lf 1360113478899384334) (lf 139103322218709) (lf 3408225) (lf 1360113478899384334))) (node (node (lf 43433863553039) (lf 598083) (lf 139104396091565) (lf 10469507100)) (node (lf 120407060603019) (lf 14832738445) (lf 16712114409) (lf 16107044910)) (node (lf 3825541159) (lf 1810645) (lf 3506479) (lf 136354072559706)) (node (lf 131953274978448) (lf 63229100089443) (lf 3457387) (lf 131953274978448)))) (node (node (node (lf 1335435) (lf 16443220149) (lf 127558852591782) (lf 3449251)) (node (lf 1812111379) (lf 5436416071) (lf 1990771) (lf 14630469662)) (node (lf 18144022470673) (lf 62128917192783) (lf 3187075) (lf 14630469696)) (node (lf 58827026554891) (lf 120410684874907) (lf 3547567) (lf 131957099724906))) (node (node (lf 7305658333200028598407) (lf 33539064422427) (lf 1080992019110232232) (lf 119856431841296)) (node (lf 7748434236364146507923) (lf 99739700883462732043010058) (lf 68727597867123) (lf 13825761358)) (node (lf 123705863938193) (lf 132505178595473) (lf 3375385) (lf 16241279043)) (node (lf 11611234445) (lf 53332555702301) (lf 3342675) (lf 11611234445))) (node (node (lf 13624500363) (lf 139100905906333) (lf 62129722712141) (lf 704536)) (node (lf 17044376608779) (lf 5436448843) (lf 991347) (lf 16912449571)) (node (lf 1417385) (lf 119860996235410) (lf 3309861) (lf 15435874390)) (node (lf 35737416622121) (lf 139103322218653) (lf 3539297) (lf 35737416622121))) (node (node (lf 25840603750407) (lf 696393) (lf 1080994218401956012) (lf 119857237147676)) (node (lf 85835946946058649289785356) (lf 44535523139655) (lf 2072701) (lf 524346)) (node (lf 3288670217) (lf 5839151175) (lf 3309875) (lf 128657893703776)) (node (lf 133602810945683) (lf 133056343859362) (lf 3342701) (lf 133602810945683)))) (node (node (node (lf 1006706695) (lf 1466519) (lf 62129453998121) (lf 3391869)) (node (lf 3422773267) (lf 1646791) (lf 7718330419) (lf 15704342558)) (node (lf 35736342749209) (lf 62127843418129) (lf 3326211) (lf 15704342592)) (node (lf 94569476931722) (lf 120410617757850) (lf 3293509) (lf 133057014022256))) (node (node (lf 92918464454791) (lf 1414162721943142426) (lf 1630362445917470794) (lf 128652524994576)) (node (lf 1237015) (lf 129206509478091) (lf 136905641320661) (lf 15033720928)) (node (lf 319523) (lf 132506252353737) (lf 3375389) (lf 119860592590926)) (node (lf 15906250925) (lf 123709890977997) (lf 3359067) (lf 15906250925))) (node (node (lf 86321394720907) (lf 1441187618913452080) (lf 110016824881924623227781164) (lf 15435874328)) (node (lf 50031738724379) (lf 7315496973) (lf 942167) (lf 548910)) (node (lf 1368103) (lf 6241820755) (lf 3309863) (lf 16643981398)) (node (lf 62125695688721) (lf 9298167940976408625308) (lf 3342691) (lf 62125695688721))) (node (node (lf 113809185431691) (lf 1745101) (lf 1657386792527921232) (lf 131951865233436)) (node (lf 8117288054694580748428) (lf 1504246261309030414) (lf 1711436585126035516) (lf 14630469690)) (node (lf 11342766217) (lf 16711950549) (lf 3391803) (lf 138553498501216)) (node (lf 3825639475) (lf 893029) (lf 3482023) (lf 3825639475))))) (node (node (node (node (lf 548871) (lf 4094074901) (lf 6913024039) (lf 3342709)) (node (lf 82209907429036952849072136) (lf 127007486189767) (lf 132507057660081) (lf 1335326)) (node (lf 17044242358287) (lf 114363102445710) (lf 139104597410012) (lf 16107044922)) (node (lf 8560118009301034123400) (lf 1794139) (lf 3350935) (lf 16643981413))) (node (node (lf 4764917767) (lf 66524816023605) (lf 132506789404841) (lf 9663922192)) (node (lf 14161191059) (lf 1908937) (lf 134706483585203) (lf 376867)) (node (lf 35736342732825) (lf 132505178595533) (lf 3383707) (lf 13825065027)) (node (lf 4094009387) (lf 53332555816989) (lf 3342667) (lf 138555109113976))) (node (node (lf 5033385995) (lf 68723839311931) (lf 130307900137643) (lf 10469212184)) (node (lf 47830836371463) (lf 120410416439435) (lf 139104933028053) (lf 15704809578)) (node (lf 1400995) (lf 1728595) (lf 3473695) (lf 131955220676686)) (node (lf 26941189349391) (lf 139103053766861) (lf 3244381) (lf 26941189349391))) (node (node (lf 1171471) (lf 614467) (lf 139104127639725) (lf 10469228572)) (node (lf 50031738740763) (lf 14832771277) (lf 8121131065) (lf 827438)) (node (lf 15503515783) (lf 14832804051) (lf 3359023) (lf 128657491050586)) (node (lf 97318323159184) (lf 193520556703776) (lf 3359083) (lf 97318323159184)))) (node (node (node (lf 1204359) (lf 16443154611) (lf 127008828350631) (lf 3309943)) (node (lf 7674638247921714299016) (lf 113263121064070) (lf 132506990543024) (lf 548894)) (node (lf 1288046537603203086) (lf 62127843434573) (lf 1139544861982818492) (lf 548928)) (node (lf 58827831877675) (lf 1558295504352788506) (lf 3473729) (lf 133056342933606))) (node (node (lf 11208417415) (lf 11511308765289616048152) (lf 136905372803241) (lf 9664225296)) (node (lf 12013756563) (lf 58829979639883) (lf 134156727763122) (lf 524323)) (node (lf 53328528744465) (lf 114912858284177) (lf 3457297) (lf 15435874371)) (node (lf 7315234829) (lf 68725987057749) (lf 3490127) (lf 7315234829))) (node (node (lf 13624270987) (lf 68723839311901) (lf 129207784521898) (lf 524312)) (node (lf 10330428900450345598984) (lf 1053955576194228362) (lf 1117027414004367540) (lf 16241680498)) (node (lf 434217) (lf 133605361361107) (lf 3195173) (lf 14630469718)) (node (lf 1360112928808026126) (lf 123709890928797) (lf 3473761) (lf 1360112928808026126))) (node (node (lf 25840603750411) (lf 630851) (lf 132507057627309) (lf 10469531676)) (node (lf 85772310036618) (lf 15906480269) (lf 136905641238713) (lf 16241279022)) (node (lf 2751782921) (lf 2007253) (lf 3522863) (lf 138553095848026)) (node (lf 1466419) (lf 106994141352965631956762658) (lf 3506539) (lf 1466419)))) (node (node (node (lf 1335443) (lf 1515699) (lf 127008761233574) (lf 3187075)) (node (lf 1812127763) (lf 4899528713) (lf 7852679219) (lf 15033171998)) (node (lf 35736342749213) (lf 53331750412305) (lf 3227907) (lf 15033172032)) (node (lf 90067113590792198824411146) (lf 120960977617098) (lf 3178821) (lf 133056611369066))) (node (node (lf 13745036271623) (lf 1414163272303001642) (lf 1117024664621220008) (lf 123154966773776)) (node (lf 15944596496403) (lf 99740291179273090748661770) (lf 68727597867061) (lf 704547)) (node (lf 10805805200) (lf 132506252353741) (lf 3522841) (lf 16643981379)) (node (lf 15906218155) (lf 68725987057693) (lf 3359063) (lf 15906218155))) (node (node (lf 7453250302387237781643) (lf 103915929829532) (lf 62129722712109) (lf 14630469656)) (node (lf 32437673631771) (lf 6241755211) (lf 991335) (lf 16912769148)) (node (lf 1482921) (lf 133055135768722) (lf 3326245) (lf 15704342614)) (node (lf 62125695688745) (lf 139103053717661) (lf 3162467) (lf 62125695688745))) (node (node (lf 43433863536647) (lf 11953940565911115726914) (lf 1135037413930401964) (lf 123155772080156)) (node (lf 85837127663781805736280084) (lf 44535523139599) (lf 1711436585663037532) (lf 548922)) (node (lf 7046832169) (lf 5839151127) (lf 3326259) (lf 131956428636256)) (node (lf 16308920467) (lf 133056612294818) (lf 3285391) (lf 16308920467)))) (node (node (node (lf 1543626759) (lf 1368215) (lf 108807456308923179341512744) (lf 3416479)) (node (lf 5570256915) (lf 15638012103) (lf 7718199347) (lf 16107044894)) (node (lf 53328528793625) (lf 62128917192777) (lf 3350935) (lf 16107044928)) (node (lf 128654404575394) (lf 1810525) (lf 3342661) (lf 136355548954736))) (node (node (lf 1138699) (lf 1548349) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 17044108140563) (lf 113813212455051) (lf 136905641320629) (lf 1335397)) (node (lf 352291) (lf 132505178546321) (lf 3391773) (lf 123159127523406)) (node (lf 12684992653) (lf 139103322218715) (lf 3391835) (lf 12684992653))) (node (node (lf 112709673787531) (lf 1441187618913452064) (lf 139104396091627) (lf 16107044888)) (node (lf 32437673615379) (lf 14027432139) (lf 843863) (lf 13825065006)) (node (lf 56628003282983) (lf 7852433491) (lf 3162411) (lf 16912449622)) (node (lf 62126769446957) (lf 1843297) (lf 3178857) (lf 62126769446957))) (node (node (lf 113809185431687) (lf 14228750536) (lf 1657386792527921200) (lf 133051376877596)) (node (lf 8117414157133615939732) (lf 1504245711217672206) (lf 139104664527069) (lf 15033172026)) (node (lf 15637749927) (lf 16711950537) (lf 3473723) (lf 15435874405)) (node (lf 4094074931) (lf 958565) (lf 3506545) (lf 4094074931))))) (node (node (node (node (lf 155659) (lf 7852236853) (lf 6912794663) (lf 3211639)) (node (lf 97317584773263) (lf 113812943986823) (lf 132506990739664) (lf 376862)) (node (lf 1288047087694594070) (lf 113813011087502) (lf 139104597409980) (lf 16241279034)) (node (lf 1400875) (lf 1558296054712647754) (lf 3375425) (lf 16912449637))) (node (node (lf 10134610055) (lf 35737953443865) (lf 136904835915977) (lf 9664053264)) (node (lf 10403111059) (lf 1646729) (lf 133605898215603) (lf 1335342)) (node (lf 35736342732817) (lf 114912858316945) (lf 3178761) (lf 704579)) (node (lf 7315234859) (lf 68725718605909) (lf 3359055) (lf 7315234859))) (node (node (lf 11476770955) (lf 68723570860061) (lf 129758144512202) (lf 245784)) (node (lf 10256777027746147745798) (lf 129206509461643) (lf 139104933028021) (lf 16107044899)) (node (lf 1466531) (lf 50033618231379) (lf 3490079) (lf 133054732320846)) (node (lf 1360113478899417126) (lf 121510733389981) (lf 3318163) (lf 1360113478899417126))) (node (node (lf 25840603766799) (lf 680003) (lf 130307900154029) (lf 10469359644)) (node (lf 85232590957988797898440714) (lf 15906513101) (lf 8121032761) (lf 15435874350)) (node (lf 1384489) (lf 16443416787) (lf 3408175) (lf 131956025983066)) (node (lf 131953275011240) (lf 123709823778976) (lf 3391851) (lf 131953275011240)))) (node (node (node (lf 1335431) (lf 12685090997) (lf 127558852821190) (lf 3342711)) (node (lf 7674638256168252833928) (lf 126457260597382) (lf 132506722107568) (lf 13825064990)) (node (lf 1318945) (lf 53331750412361) (lf 1139544861982818492) (lf 13825065024)) (node (lf 32438747488267) (lf 121510733439179) (lf 3506497) (lf 136354877866086))) (node (node (lf 13355901063) (lf 16711622837) (lf 132506789159081) (lf 113259361976336)) (node (lf 14161240211) (lf 58829174300683) (lf 133605831098546) (lf 1335360)) (node (lf 53330676293657) (lf 132506252353743) (lf 3522833) (lf 15704342595)) (node (lf 11879686315) (lf 53332555767837) (lf 3539279) (lf 11879686315))) (node (node (lf 11476885643) (lf 95509714816837451367415836) (lf 1941613) (lf 548888)) (node (lf 10330428900450345582600) (lf 1053962173263995018) (lf 1135041812513849524) (lf 16643981347)) (node (lf 10773348927599370633250) (lf 133604958691475) (lf 3227941) (lf 15033172054)) (node (lf 1450033) (lf 139103322218701) (lf 3490145) (lf 1450033))) (node (node (lf 43432789794827) (lf 696387) (lf 139104127393965) (lf 113260167282716)) (node (lf 119857170497674) (lf 8707854109071898132620) (lf 16712016057) (lf 16643981358)) (node (lf 7046766631) (lf 1745045) (lf 3162419) (lf 15033213024)) (node (lf 11289920812058490978322) (lf 133606435250403) (lf 3539307) (lf 11289920812058490978322)))) (node (node (node (lf 89070240874630) (lf 1515687) (lf 1908841) (lf 3219847)) (node (lf 3422740499) (lf 7047094345) (lf 64329148424243) (lf 827422)) (node (lf 53328528793629) (lf 62127843434513) (lf 3260675) (lf 827456)) (node (lf 90068884532266470469812234) (lf 120960977617050) (lf 3195205) (lf 136355146301546))) (node (node (lf 40134926082057) (lf 1414163272303001626) (lf 1925227) (lf 9664503824)) (node (lf 116560313360530) (lf 99740291233316286277107722) (lf 112434528969722038816768052) (lf 1335382)) (node (lf 15033704604) (lf 123709085556881) (lf 3244315) (lf 16912449603)) (node (lf 12685025453) (lf 105180088500219139439820828) (lf 3424599) (lf 12685025453))) (node (node (lf 9887797121270329483274) (lf 138551150149804) (lf 68726792478765) (lf 15033171992)) (node (lf 50029859676187) (lf 7315497035) (lf 991319) (lf 475182)) (node (lf 1482925) (lf 133055538421906) (lf 3162407) (lf 16107044950)) (node (lf 35737416622097) (lf 139103053652125) (lf 3195235) (lf 35737416622097))) (node (node (lf 43433863667727) (lf 1679561) (lf 1135039063399170220) (lf 126454307012636)) (node (lf 85837127663781805736280076) (lf 1504246261309063238) (lf 1711436585663037500) (lf 13825065018)) (node (lf 7046897705) (lf 5839052823) (lf 3211577) (lf 133055940280416)) (node (lf 1089970077883973778) (lf 827491) (lf 3375473) (lf 1089970077883973778)))) (node (node (node (lf 2617368583) (lf 101167016493206) (lf 108807751456828358694338600) (lf 3539325)) (node (lf 5570453523) (lf 13490512009) (lf 63228563054643) (lf 16241279006)) (node (lf 35736342749201) (lf 62128917192721) (lf 3482023) (lf 16241279040)) (node (lf 128654337392778) (lf 53332555817045) (lf 3162443) (lf 138554572243056))) (node (node (lf 1812062219) (lf 35738222026805) (lf 1630362445917274154) (lf 133050571571216)) (node (lf 17044108140551) (lf 129207314784459) (lf 139104664576213) (lf 15435874339)) (node (lf 417827) (lf 132506252353681) (lf 3359007) (lf 13825253454)) (node (lf 15906349229) (lf 123709890977949) (lf 3473755) (lf 15906349229))) (node (node (lf 112710479126669) (lf 1441187618913386528) (lf 132507057873101) (lf 16241279000)) (node (lf 50029859659795) (lf 14832738507) (lf 1684412238985478230) (lf 704558)) (node (lf 56628003266567) (lf 7852499029) (lf 3195179) (lf 123159932829786)) (node (lf 62126769446929) (lf 193520556802128) (lf 3211625) (lf 62126769446929))) (node (node (lf 79174434898054) (lf 1630279) (lf 1657386792527724592) (lf 136349911810076)) (node (lf 8117414157133615939724) (lf 114363102478534) (lf 139104664527037) (lf 827450)) (node (lf 12416589993) (lf 15034122440) (lf 3506491) (lf 15704342629)) (node (lf 7852171315) (lf 1892455) (lf 3539313) (lf 7852171315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b623d3c3fb08b1 0x18aa3d4c1db03be 0x1eae3d4862703b2 0x9f23d6c31305ed) (w 0xa6418147af8542 0x13743ad47b1860e 0x1ed6310853e8f67 0x18842c347b78b0e)) (q (w 0x1eee3db825e8f73 0x48c3dec0e5020d 0x1efe3b586a10e12 0x16423e0c3270605) (w 0x1f0e13085918a46 0x151c13085210b1d 0x184630986108f8b 0x103a3e3c0e50df9))) (q (q (w 0x18842b247c987de 0x1f3609183e48f97 0x15e23e7c7b50b91 0x1f462e485798c42) (w 0x1f4e3c5831f0c71 0x1f5634e831f0c49 0xe522b2c7b90ac9 0x5f421a47b98586)) (q (w 0x1ebe16e87ae8faf 0x9f23ecc6210bed 0x1522193c327065a 0x18242f8432d8a46) (w 0x116613a84590b32 0x9822a4c7cb0bed 0xe9433d47db83b2 0x17ec2a247dd8ece)))) (q (q (q (w 0x90c33d47df8ad2 0x1f8e06086548fc3 0x1f9612e82430ce5 0x1f9e26a84d70ea5) (w 0x1ece3f387b30f1d 0x48c3f3c0e50211 0x1fae26b86de8fd3 0x6440e447ed8dde)) (q (w 0x1fc634386890fdf 0x15ba3f9c5c907c9 0x53c0f7854b0c2a 0x1fd6122825a8adf) (w 0x7560ea841908f9 0x141a20cc7df0211 0x161a3fbc1b1036a 0x97411a87f98af2))) (q (q (w 0x1c8a3fdc123048a 0x1ff63898715077a 0x1eba3ffc45d090d 0xe641cb83e706c6) (w 0x171430485989003 0x12b21dbc3b704ea 0x1edc08545c58972 0x18742e5480384be)) (q (w 0x1adc00b48058c36 0x14962928618900f 0x163c404c5d10b9d 0x97c406c3e31017) (w 0x16ae2fd85aa901f 0x15ac2d6c5d10b59 0x1496292853e9023 0x162229fc7cf07c5))))) (q (q (q (q (w 0x5a409c61b0c3a 0x16ea40ac0e901d6 0x205e2e485bb8c42 0x15ea40cc5210afd) (w 0x20762a0881b8c3a 0x1bea40cc8190b81 0x186240ac6ab102a 0x1b5400b481f8b76)) (q (w 0x1abe35780168dab 0x5a35dc6bb002d 0x14742ce46ab8d56 0x9f2410c55504ea) (w 0x9f2411c3bb0652 0xe62412c3cf0796 0x97a413c3c50572 0x147c2b448299016))) (q (q (w 0x20ae191827c8ad3 0x16da416c1ed046d 0x18842da45b78c26 0x1d7426b87a48b6b) (w 0x15b6291856c8c27 0x1722417c3c504f9 0x187430d48318b6a 0x148629085468c37)) (q (w 0x151e3a784d70ef1 0x9d235bc6b702b1 0x135c38448338b2a 0x135c35048358df2) (w 0x14742aa48378d22 0x134c38f451d829e 0x136c38f45558e42 0x12e425548398e22)))) (q (q (q (w 0x20f61f784489077 0x17242d3c6210b4d 0x210630e85bc907f 0x1d4a421c5ab0a89) (w 0x1232422c7570842 0x1094209484788d2 0xbfc026807e9093 0xb7c13e484b860a)) (q (w 0x213619183e705fe 0x1a02427c2c50729 0x19da428c2450486 0x1c1a429c7010486) (w 0x1bc242ac67d0486 0x42a42bc667049a 0x1a9c00b48598f8a 0x1ace359801690b7))) (q (q (w 0x21760e587df0215 0x217e0bc817d091d 0x218626e84d90eb1 0x1c0434c80d50ced) (w 0xa84152848e90c7 0xa8416e834290cb 0x17e2433c305060e 0xeac3af48698a3e)) (q (w 0x112a435c6750ef6 0x11da436c1b1037e 0x18842f2486f85ce 0x21c614583048c43) (w 0x21ce12381910471 0x179243ac54908f9 0x179621e847d0fb2 0x18623ecc17f03c9)))))) (q (q (q (q (q (w 0xc2418248778c42 0x21ee097865290f3 0x152c43ec6150a21 0x64c43fc14f0012) (w 0x6440e641938316 0x7242b2825e9103 0x22160eb82451107 0x144628985110011)) (q (w 0xc12289c299051d 0x144c1814887805e 0x18742b34513860e 0x194a2bdc57b1113) (w 0x1fe411c488b8456 0x1c240c886ee8ff3 0x223e195827c911b 0x13ea291c5230b01))) (q (q (w 0x5241f94581889e 0x22462bc861887e7 0x1132449c2c3060d 0x112244ac04b009a) (w 0x147c2c6489788ba 0x1174282451f8bf2 0x20be1e0882e8bf3 0x17aa44cc8750391)) (q (w 0x84c282489b8bf6 0x18742f3489d8a16 0x22861958304913f 0x121a451c44f0a15) (w 0x15240e448a58846 0x179e44485e68a93 0x142a444c44f090d 0x18542cf48a786e2)))) (q (q (q (w 0x9d415985950b3f 0x208e1dc88229153 0x1422455c2c30735 0xa740c248ad898a) (w 0x75c31e48af853e 0x22ce0ec88b18dd6 0x13ea458c7ab1161 0xa1418248b588a2)) (q (w 0x22e6228847e916f 0xc0a43ac8750395 0xeec13e48bb8092 0x22fe1dd8394917b) (w 0x9f2460c2470cd5 0xb9415088c386d6 0x231e16f8396918b 0x9f2464c36d04f9))) (q (q (w 0xa6c13e48cb86fa 0x233e0c886f2919b 0x22f2468c36504f9 0x54c0f448bd8772) (w 0xca441541e983d6 0x20ae2a4847e83d7 0x9d4004887d0b29 0xcee19d827c8b2b)) (q (w 0x9dc43ec27b0701 0x235620b84f091a7 0xf9a410c821029d 0xdb428248d78542) (w 0x1d3406d867091b3 0x237614d828c91b7 0xf9246fc82907c1 0x17442fe48e1863e))))) (q (q (q (q (w 0x23961b884a891c7 0xbfa473c34d072e 0xef428448e98586 0x6fc221847291d7) (w 0x142428284a905c2 0x23be3e783e091db 0x41a463c8c70735 0x18742a048f18182)) (q (w 0x8dc40e810891e7 0x104a47ac245023e 0x12a247bc2a30532 0x207411c48f987de) (w 0x23f606a88f111f7 0xe5c1ca80510599 0x2406126825c91ff 0x10ea481c2e908e9))) (q (q (w 0x1084247490588a2 0x16f647985bc920f 0x16561a483470b29 0xcea465c37b1195) (w 0x35c1c5433b866a 0x6ec48148f3855a 0x16fa481c48f090e 0x9f22f5c5eb0bf6)) (q (w 0x2426432848908da 0x424485c7cf07c9 0x243e0348315121b 0x1042488c0d5020d) (w 0xe2a276c4ed042e 0xa442549138746 0x14445d4915860a 0xe2440b83e09177)))) (q (q (q (w 0x146c2c285a4902f 0x111a48bc009056a 0x238c2e7491988c6 0x238e08e86488b9f) (w 0x104248dc90b020d 0xf9248ec163084a 0x4b4324491f861e 0x238e4718686825b)) (q (w 0x13ea2cec59d04e9 0x91436b49219026 0x1b7a492c6d91247 0x1b9a493c6e709ba) (w 0x1f3c083492989ba 0x24ae18482fe8f9f 0x24b6181802b05fd 0x24be23d85cf07bd))) (q (q (w 0xfbc498c36d0951 0x24b41474933924e 0x39448d493585fe 0x24e647183e0926f) (w 0x104249dc31308fd 0x134449ec42902c6 0x12a4257820d02b2 0x118c233892707de)) (q (w 0x24ce353893304fa 0x205a49fc36304f9 0x1a1c36c80e50246 0xd141d189418dae) (w 0xe64027819a9287 0xb841748467089a 0x1a9c1f7834d04fa 0x11324a2c9271266))))))) (q (q (q (q (q (q (w 0xb8423380110336 0x25141b1827d06a6 0x249c1f789330d4e 0x12f40f884aa9267) (w 0x16662cc8274928b 0x251e20880310519 0x1f5c20a4949881e 0xa418247d7881e)) (q (w 0x253625c85049297 0x253e0c382ab0895 0x24d24a8c0e50475 0x9f40f589538576) (w 0x22fe15f88be92ab 0x189a219c17d0865 0xc2418b83e70266 0x2566034868692af))) (q (q (w 0x256e25e81f10959 0x9d24aec0e50715 0x834268459b8b36 0x97a4afc4a9095e) (w 0x4bc36c49618a3e 0x259641f83e292c7 0x1b5a4b3c06905f2 0x17442e0496981ca)) (q (w 0x174606d86d68b83 0xb2a4b5c3c10a09 0x25b6224844700a6 0x12fc4b7c3cb0a09) (w 0xe8c28286f092e3 0x7b411a4973873a 0x25de1b583e692eb 0x66a4bcc8250a09)))) (q (q (q (w 0x13ac4a4497b8362 0xaec285895f12fb 0x12a4498827d05be 0xfbc223805312f6) (w 0x1a9c4998927107a 0x224644884f88d4f 0x422498c421090d 0x5241f8497f80d2)) (q (w 0x7de0a381f687e3 0x66a1fac14907e9 0x5140ce419b828a 0x67e0a2819e833b) (w 0x10724bdc14712f5 0x99415b441d87f2 0xad613282b4856f 0x65a159c2650565))) (q (q (w 0xfe420f4197827a 0x12de1fe84b6883f 0x116a0f7c13f03dd 0x99c1a5445b87f6) (w 0x65609e81948697 0xfb20b0c13b02c1 0x4fc2b741418282 0x15be132891687db)) (q (w 0x16520c9c13d0325 0x9dc426459584ce 0x146628c8008909b 0x2228dc51b0011) (w 0x145c00445158a2a 0x145e2a5814e8013 0x53a2a5c54d029d 0x15440a7454d8a9e))))) (q (q (q (q (w 0x53e2a9814e8a9f 0x137a13ac59704e9 0x181c26f45518c16 0x165e30684de8aa7) (w 0x14f226fc60f09bd 0x17ec296453d8c3a 0x14be2c9852e8a5b 0x175229ac5930a69)) (q (w 0x18542ab45938c2a 0x157630a855c8aaf 0x15c22eac6170bad 0x185c2af45718c2e) (w 0x168630b85a08abf 0x9d22a5c6170a95 0x182428a42758c2e 0x1536304854c8a2b))) (q (q (w 0x222ccc6090b31 0x17d42a740098bea 0x14a62e385288a9f 0x14622d8c5c70b61) (w 0x171c2cd45198b8e 0x158e2c285628b37 0x146a2bac5850ae9 0x50c00b451b8b0a)) (q (w 0x5260a480168287 0x5a0a2c145002d 0x54400b4147828e 0x1616358801682a3) (w 0x5a2e3c6bd002d 0x1b0400b45d78d0a 0x17ee36680168beb 0x5a303c6c9002d)))) (q (q (q (w 0x1b1400b46098da2 0x3e0078158802f 0x562009c01302b1 0x9a40a04015802a) (w 0x44447e414187ee 0x182e090890e82b3 0x183614581650829 0xd341a782cb028a)) (q (w 0xd4a307c05304fa 0x25f41c046158162 0xaec13d86150956 0x1a9c41e860f057e) (w 0x249c49983ef088e 0x18561f884a88c1f 0x185e009800f028d 0x192434380e511e1))) (q (q (w 0x90c12e461d821e 0x12aa358c22b0d0b 0x11fa35ec3530162 0x15ca360c25f0a3e) (w 0xe62362c1ef0a32 0xae449a42c18582 0x189c03486dc8d93 0x199c1cc81330572)) (q (w 0x23c4085891101a2 0x1b3608783bb0182 0x12ba368c36511c9 0x422472c4ab06ce) (w 0x23f617e88439086 0xb3a487c1090d0d 0x13618282ff009a 0x11d248bc8cb0fd9)))))) (q (q (q (q (q (w 0x25f6243848f0376 0x11ca4c0c5bd0719 0x25bc4c1c509037e 0x26163d5847e92df) (w 0xe2a4c3c24b0a39 0xeac06d84fb103e 0x9144b0481f848e 0x2626490825e92c3)) (q (w 0x245a4c5c0ab06a5 0x146c2ed487d90fa 0x4cc1f3498d8282 0x26461e88337131f) (w 0xab44c9c81f0dad 0x169c2fb8984932b 0x261630786e908a2 0x189c4c2895905f1))) (q (q (w 0x199c1e889571322 0x114448b82ad132a 0x255e30786e90dd6 0x45427d85250211) (w 0x1a1c36b86d9048e 0x200a292c3ab0ba2 0x1a1c32480c11246 0x189c08787a90db2)) (q (w 0x199c1e8899107ce 0xc0c36f80650a4a 0x9143dd45258646 0x1b7c36b861d0ba3) (w 0x199c4c887ab0db2 0xb7c1f3810f1326 0x1b7419185250556 0x1bac228891712ae)))) (q (q (q (w 0x1ef2292c60f0dd2 0x30436b82450f76 0x43c36c86870c92 0x123c48181cf07ce) (w 0x183c36f887d0842 0x245c19a892709e6 0x3c42d45258a4a 0x12b230ec013002a)) (q (w 0x2d41f647bb868a 0x65402b823701e6 0x50421d843d0562 0x164c2ae85290cce) (w 0x88c28b814f0266 0x5c43d587a903ba 0x227c2c3825f04ba 0x15043da853d1036))) (q (q (w 0x1b940608969020e 0x1b64087823d0d4a 0x1bac1f386490d0e 0x1424227846905ce) (w 0x1b7c3f684b9129a 0xb4449383ff0926 0x1bc41e7860f0dd2 0xbe202bc9170a4a)) (q (w 0x3ce03480b59086 0xac603483170169 0x240a292c0d711e1 0x73c4c4453d8842) (w 0x1084243848f089e 0x10940db81e48abb 0x11a4243848d0a16 0x210e491825c8f53))))) (q (q (q (q (w 0x34409588f10d0d 0x11fc2ff832d0c92 0xe6437588b108a2 0xcdc16e83350c4e) (w 0x1bc41dd86e90612 0x6341af8820866f 0x91411c84fb09ee 0xbfc36e86d70502)) (q (w 0x210c13f8223044e 0x186c2db858706f2 0x15042a187b51036 0x1b6c37280c111e2) (w 0xe641a280d10d4a 0x12c42544821872a 0x241442b83e909ee 0x189c44f861b0266))) (q (q (w 0x34447882b10a82 0x1bc4228810f118e 0x164c1af88328563 0xa0412284fb09ee) (w 0x16dc48283790282 0x15042a1889f0c36 0xb4436d86e50d9a 0xd1436b80c108a2)) (q (w 0xaac15c86dd0562 0x1bac22886871042 0xb441ff86e90926 0xeec1f3810f0de2) (w 0xb8441086868563 0xac42108487089e 0xcdc1f3810f0c92 0x1bc41dd82d10db2)))) (q (q (q (w 0xbcc19042b18dd2 0x11ec0a082930876 0x145c20b85b10b26 0x89c0ee84f1029e) (w 0x97412f82210446 0x16dc434858706f2 0x15143da8081113e 0x23c409a85410a86)) (q (w 0x1b64343810f0182 0x3e41a280d10c92 0xe541cc83e7047a 0xb8417385090dd6) (w 0x253425c844f08d2 0xeec43e86df0562 0x1a9437280570dc2 0x183c374849307ba))) (q (q (w 0x245c168892707fe 0x2063db825c80af 0x113407cc1b508ed 0x1414227847a83bb) (w 0xac622e896c8527 0xe4c45d892d10b5 0xbce4c1850485a3 0x3441cc4321898a)) (q (w 0x136c36f43378556 0x164e15583948727 0x12022d8c4211291 0xe22307c2610a3e) (w 0x142a366c0d70756 0x84c26648218426 0x3fc05180b69087 0x210c28540a38206)))))))) (q (q (q (q (q (q (q (w 0xb7c22348438a0a 0x10ec0d3845a90af 0x21f609488de834f 0x123433381cf0db2) (w 0x141c17283d7047a 0x1b62463c4690a0a 0xf5c13e491784ba 0x255e28583d787aa)) (q (w 0x23621c1c27b0705 0x258c1f048d986d6 0x25a61a2894092b3 0x13d24c1c1e10c39) (w 0x108c207498588a2 0xa7414c84869313 0x123415184889327 0x73c13086d8932b))) (q (q (w 0x257e1f7895e932f 0xfc010809d1319 0xbe41c583870876 0x169c2dd862105ee) (w 0x8615683df0b92 0x104a04ec3ef088d 0x130425542f782c6 0xb241cc498d83e2)) (q (w 0xd34353499981d6 0x4a436c499b84fa 0x117c15f8446933b 0x268628e85e2933f) (w 0x13e4402c80507c1 0x97440583e09347 0xe0e13b8382934b 0x24cc0da827708ed)))) (q (q (q (w 0x269e1f7809d089a 0x12aa4d4c2890829 0x13c22649ab8962 0x26a24d6c2c90732) (w 0x26be42d89a982ca 0x10424d8c3ef03ea 0x21f24d9c415053a 0xb7c4b6487d8486)) (q (w 0x41a4dac3ef013a 0xa943ff49b78a7e 0x13f424349b98542 0xe64057835489fb) (w 0xeec15f88bf06ab 0xcec1f349bb84f6 0x12b4068882c937b 0x441a949bf872e))) (q (q (w 0x108c4be42cb8596 0xaac1cc49c184ee 0x26ae1f489aa9387 0x9724e2c51d0c09) (w 0xf0c13e49c78442 0xba407c43c7878e 0x13c207cc447089a 0x97427c82210962)) (q (w 0x174c2e585910c36 0x10842ae830907c6 0x272611082608abb 0x121c0bf89830681) (w 0x88427849838912 0x273622f84469397 0x1bb24e7c42b04f9 0x109c20749d18726))))) (q (q (q (q (w 0x103c14d894893a7 0x27262c889c893ab 0x121a4ebc0c11235 0xd541ca49d988be) (w 0x8844cb899486ab 0x276e122825c932f 0x97a4eec0e9072d 0x10844ea49df848a)) (q (w 0x105c275829293c3 0x131c11784f08527 0x279628c855a93c7 0x133a48cc2bf1231) (w 0x94c28544cf8426 0x18724f4c46513cf 0x258424049eb8462 0x944129861c92c3))) (q (q (w 0x27be12288de93db 0xe9433389ed0a11 0xcec4ec49f1873a 0xa944a186a693b3) (w 0x137404e86e69287 0x250c37082bf0dbe 0x1a9c499836304fa 0xfbc4ea4943854a)) (q (w 0xbc44a189f3924e 0xd44257494393a2 0x1b8c4a186f093eb 0x24cc4b989689287) (w 0xbc44f982a50d4e 0x25324b4c6e30972 0x24ce49989f3905e 0xa6c15287c9124d)))) (q (q (q (w 0x250c4b486e11266 0x24ba499c7ed13a2 0x12424a1c31308a2 0x82248c46d03c2) (w 0x861d1831308a2 0x15724b4c2450ab9 0x1b64324812f1246 0xe8c4fbc7ed1247)) (q (w 0x27ee15089c093f3 0x1ba401089f90dd5 0x274436d86a50926 0x1bc436f84dd0dce) (w 0xf92010c6e31266 0x27f612e89f99016 0x16ec3d68373070d 0xc4c1ef85c90b4e))) (q (q (w 0x10a437589f113ff 0x280626e86e70842 0x11ac2c889971305 0xf8437585d3118e) (w 0x278c30e82f113fe 0x192436c812f0462 0x1ba41568a0109e2 0x1b7c3f689d10972)) (q (w 0x260e37189330042 0x25cc4cbc1bf0a11 0x8c430e8983073a 0x1b7c50084f113c6) (w 0x1fb44e880210972 0x24cc37482ad0dc6 0x25ce2e783e28043 0xffc25b8273083d)))))) (q (q (q (q (q (w 0x152c1f886010bbe 0x81c0d484a90a9e 0x13d427d81750962 0x172c434861b08fe) (w 0x11444a183df0b9a 0xe52139c4930626 0x18724c1c2e905c2 0x124631381e30922)) (q (w 0x177c1bf8291083d 0x5d40d482070a96 0x186c23f84f509f6 0xd8c2e685cb10d2) (w 0x11444a1827307be 0x1bc20bac4e10626 0x1b940ba86eb13ee 0x1b9c37889d10d4a))) (q (q (w 0x24cc37486df09ba 0x24ba0bac7ed0dc6 0x1bac4a68313089e 0x105c1528421105e) (w 0x22c409b808e840f 0x231423581c1054e 0x1424283882f0792 0x98412e81cf047a)) (q (w 0x4bc1f085d30b22 0x8c432486d90c3a 0x81c4f184f10442 0x137437381750972) (w 0x1b8437187ed0dbe 0x2412047c9d10042 0x13ac25483e90b26 0x5d61b1837e826f)))) (q (q (q (w 0x11ec2fb8621026e 0x23c1ce8417054a 0x1fb44e880210dc2 0x1ba422886e30626) (w 0x9144fe41379266 0x192436c86d7025e 0x81e3f684f10442 0x12ec47f827706fd)) (q (w 0xe741788207840e 0x24cc01086e1011e 0x1b8c18987ed13a2 0xabc0ca4273826e) (w 0x974482843d048a 0x17240a085910c42 0xf942b185d90ba6 0x4bc0d0859d0b36))) (q (q (w 0xdfc36c861d0522 0x88411782310c92 0xeb424986db0dca 0x23c36f84dd0762) (w 0x1b8c18987ed13a2 0x65649986e908a2 0x65427884a113a9 0x1b9c178827306c6)) (q (w 0x1fb44e886df09ba 0x20242f64137826e 0x9dc13d837e832b 0x1bac210820684e7) (w 0x1b7c26e86e7026e 0x84370808f073a 0x1fb44e886e31266 0x1244247402185e2))))) (q (q (q (q (w 0x84184831512fa 0x4dc375842112b6 0x1bc436f84dd0dce 0x1fb44e886e31266) (w 0x4dc37589fb02ea 0x1bc436f84dd0dce 0x20241f240219266 0xa4c33385fd133a)) (q (w 0x10a437589ed0626 0x27ac27841378842 0x1374373813713c6 0x253428481bf0dbe) (w 0x23c1ce80210972 0x864e886e30fda 0x2222047c2e504f9 0x11ac28341378612))) (q (q (w 0x9f4234894c840f 0xa4e1a6882f0523 0x15a153c6bd0951 0x1fb44e8802106fa) (w 0xabe22f827c8043 0x11ee17f829b1269 0x243a248c3630f71 0xae41aa44f580ca)) (q (w 0x164e15d827c8ac7 0xad2352c1b50335 0x1ee22cfc8330b3e 0x9f235ec37106ce) (w 0x9ec2b143218642 0x1b961e383988ac7 0x1134025c04b0605 0xdac2484889858e)))) (q (q (q (w 0x243e14282fe8923 0xb42497c2bb1399 0x7ec1f642d1815e 0x1a9c4d884ae9267) (w 0xb1c3708387068a 0xfbc4d382ab0586 0x1b7436f84dd0dce 0x17242dd89d10042)) (q (w 0x9f21c3c6e31272 0x249427d46a7869e 0x1ba422885cb0c36 0x180c25b45cb8de2) (w 0x172c49c46038b36 0xe1e37586e3070e 0x1b5c4a083750f79 0x23b41ca45cb8d0e))) (q (q (w 0x8542788427105e 0x13c236bc4b9095a 0x109c1428413042e 0x249617382d091db) (w 0x20bc13e894d104e 0x1b8436b834d11da 0x174c19684b90b96 0x24a447180210dba)) (q (w 0x230e16f88c28b97 0xe1c36f85cb1271 0xe1e4e886e30dde 0x1f5a2e5c2c3134d) (w 0xa8c17f47d7854a 0x24644cd82850f92 0xe1a49cc3ef0586 0x19418143878fd6))))))) (q (q (q (q (q (q (w 0x250e4e284b69283 0x12a24cdc2c70605 0xaec3e0499d8976 0x269e17084868f83) (w 0x1b7c26e89230dcd 0x248e37883870dc6 0x25f2447c325111d 0x26c613e832b0856)) (q (w 0x12a24a9c27712a5 0x248c37749c5869a 0x26e446c827c9247 0x1f0c2e949cd88ba) (w 0x258c4ac86d90f87 0x13c40e786490442 0x123a324c42b10ca 0x258e278895982fe))) (q (q (w 0x82c1f8861d0842 0x142425684a908d6 0x9f41b5836311b2 0x231e25c88c7139a) (w 0x16442788221122d 0x174c0968483047a 0xf7c313894d0a12 0x231c1848333118a)) (q (w 0x8436e84b90c92 0x274437186ef1246 0x25f2096c7eb070e 0xaac1834387934e) (w 0x13040f984ac87bf 0x217c014861d10b6 0x108c243841308d6 0x189e16f88d083e7)))) (q (q (q (w 0xf92324c363054d 0xacc21d46ef8b9e 0x1b742e589288fd7 0xe8c37089d10042) (w 0x1b7c371812d0de2 0xd444d7827c8b97 0xe5c47382c50572 0x183442d48c78732)) (q (w 0x231e46380eb01d2 0x109c14381650825 0xd341a8827d10b6 0xe641cb82c50572) (w 0x13d443c83e4922f 0x17bc2f6832d1012 0x13d243cc0210dba 0x24b418383091216))) (q (q (w 0xa2c43c89050556 0x34407580e910b6 0x1b9c46383e9122e 0x199c1ce87ed09ba) (w 0x1bc41d186e1076a 0x8436e86e3025a 0x1ba437586df13a2 0xd444ee44f58b96)) (q (w 0x59414584128b97 0x245c075885b0dcf 0x172c3f684f50842 0xe8c37083b50cce) (w 0x4b41ce86e30de2 0x13d64e880210dba 0xcac211894b0825 0xd3442d827d0516))))) (q (q (q (q (w 0xe641cb82c50572 0x1b7c27a89288ccf 0x1ba60bc841289eb 0x103a375c2c70335) (w 0xa144e946f18fae 0x21e6173827c8faf 0x231e214823109e1 0x1b8c3f684b913e2)) (q (w 0x1b8427a89d1025a 0x249419046e1924e 0x253448b88ed0dae 0x1b5e49c87ed0972) (w 0xae441382d10729 0x4b41ce86d691db 0x1b7437089d109ea 0x59442446d78042))) (q (q (w 0x216c30e88498516 0xe5c25680ad0416 0xcac168461d909e 0xd341a8827d0cce) (w 0x142423584690c3a 0x12840f942d18a0a 0xbfc182840f058a 0x23b413e82850846)) (q (w 0xb4425f888f097e 0x13d4096839d0dae 0x274401086dd0dc2 0x173c2404021924e) (w 0x82096c31f11c2 0x1fb2010c6e311c6 0xe4c376805706fa 0x206411c40218042)))) (q (q (q (w 0x7ce14d804c80af 0x9dc14d89b90099 0xe4e462850485a3 0xf9c27ac37d1049) (w 0x9f417484868c3b 0x1b5e19188ca8ccf 0x50a36ec0db0711 0x27ba016c02d0156)) (q (w 0x1f0c1f246e18746 0x169c17d46e38456 0xe8c40689de8fdb 0x20661f7844c901b) (w 0x277a42dc24709f5 0x107427448e39242 0x374070851a883b 0x894124825c89d3))) (q (q (w 0x97410184f891db 0x74c28b42038492 0x1fe44ef490b83a2 0x38c28c4917848a) (w 0xf3413e40df81be 0xe9443e492387a2 0x8fc111825c90fb 0x211e19c8846924b)) (q (w 0x249e0e881d3029d 0x24a61b683630951 0xd8c1a9493987de 0x82e10585089297) (w 0x269e1cc80af0729 0x232a4d7c2510a11 0xf824e8c37b13b2 0xd8c4c549d3873a)))))) (q (q (q (q (q (w 0x276619883e69317 0x77604e83ef03b9 0x9f24eec0d70211 0x209e41389eb850a) (w 0xbfa4f6c82f072d 0x6442a449ef8656 0x1fe412f45499172 0x2a6054814693e3)) (q (w 0xe6c1cc8365011d 0x27de0d2887e811f 0x49e121812704bd 0x1a9622686a5088d) (w 0x104a4fec5e7087d 0xa6404749ff854a 0x23da500c3070606 0x57443f4a0382b6))) (q (q (w 0x25cc45c415d82be 0x7dc10684f082bf 0x2816227844a92e7 0x1102503c565038d) (w 0x14042674a098556 0x14060eb89de899f 0x281623f81871409 0x27b2450c2871141)) (q (w 0x10424f6c27d069a 0xa144ff4a0b8842 0x283e1428824941b 0xa3a508c865055d) (w 0x10ac243428f8536 0x1124170844c9427 0x22660ec8898942b 0x285e03580770c49)))) (q (q (q (w 0x285c34780670c5d 0x1a3c06a866e9433 0x35433d4a1b8dee 0x112250ec7050d3a) (w 0xc4c17c4a1f88c2 0x11dc13d82a69443 0x13c07c84470732 0x1dc3454a2380a6)) (q (w 0x3c2fd4a258e1e 0x3c35545fb8026 0x175a513c0150026 0x28a600a800f0026) (w 0x3c00980150d5d 0x123c17384749457 0x26cc14644758912 0x28be1f78414945b))) (q (q (w 0x1332518c36506a5 0x265c28244cd914e 0x132e26684ca914f 0x13361d183a50d01) (w 0x19a2340c33b091d 0x12224cbc6fd074a 0x176c0a04a3388ba 0xbe251bc51d146b)) (q (w 0xed43b64a39855a 0x141a266c4cd0ce6 0x155c2ee4a3b8972 0x11ce1748472947b) (w 0x1eea51fc4170821 0x133443547bb8962 0x21ae228869a899b 0x11ce28384730a11))))) (q (q (q (q (w 0xf62520c1b51451 0xf5c1728825105e 0xa9421943d986e2 0x9ec1a0443389e2) (w 0x291618983e29487 0x291e0f081e31451 0x270613c833b1381 0x123c23581791451)) (q (w 0x20842fc4a49890e 0xf64285482188ba 0x108424443d98a0e 0x293602880ec9497) (w 0x1a2c09787c307c1 0x131c27882210c8e 0x10b44ac47c3873a 0x13f42784959918a))) (q (q (w 0x13f621688c512b2 0x141a4acc12f0c8d 0x13743484a4f88ba 0x294e2108a518d32) (w 0x1a5424781cf0f85 0x121c46284691196 0x13f451447c3918a 0x1a6227eca530f86)) (q (w 0xfd4524841110c2 0x1f0e3ff89630972 0x1a54098882907c9 0xf6446c823d0676) (w 0x189434582a10612 0x1f0c0e78a47090a 0x16444e5825c890b 0x1a2c09783e50ba6)))) (q (q (q (w 0x1a542628509047a 0x11a4465827d0c8e 0xa8418484850912 0x13f45298a290f86) (w 0x142410784f0890b 0x294c27e8485098e 0x13f6156838a890b 0x19223e1c33d04f9)) (q (w 0xa9421a46498886 0x7ba0c1c4ef0306 0x156c2b98161029a 0x8e400f809b0a32) (w 0x15e40e381c9046a 0x64412d85870f96 0x72401f823889df 0x161c414c7cb0af2))) (q (q (w 0x13be0c8825b09de 0x10f2414c1911051 0xfbc52849638322 0x1f224e5c4eb0956) (w 0x28a2524c2a50536 0x12a4529c4bd02c6 0x288c2eb4a5587de 0x12aa511c0b1094a)) (q (w 0x285452a8a2314a6 0x274231846707de 0x294e49c827d0576 0x288e2548a230955) (w 0x288c2758a530821 0x24bc15d809d08c6 0xa2c1f7893904fa 0xaec3534a23850a))))))))) (q (q (q (q (q (q (q (q (w 0x6d40cc809d0bae 0x1a9e142828b1446 0xb1c13e834f0bad 0xfbc353844d142a) (w 0x1042353c2850516 0x119c52a8a290852 0x12f413e82bb013a 0xfbc35384a90976)) (q (w 0x4043324467850a 0x11dc40f81c1037e 0x20da353c6a3089e 0x341a9446788ce) (w 0x9f415f881f851a 0xd4416485d69447 0x73c04642cb8596 0x294e0e681c71432))) (q (q (w 0xbec18b848f0d39 0x285e0468625142e 0x285404e84291481 0xa6c13e8a231292) (w 0x12f425d846707de 0x7d42eb4a41906e 0x20dc27584110062 0x290652083ef095e)) (q (w 0x12a435289391445 0x2c42eb828907de 0xfbc52084a90956 0x1fdc41e428988ce) (w 0x7c449e8a2908ca 0x1fde1f784b90956 0x113416486490951 0xfbc14481990892)))) (q (q (q (w 0x192425d88cc8c93 0x24f45148199142a 0xfbc41b828903e2 0x285c4088a528c93) (w 0x21bc343817902f6 0x61c0da80471452 0xb2a023c15b0d1e 0x2c233844d142a)) (q (w 0x192447284af0512 0x9fc023417b87de 0x14c04e889508ce 0x66451484290822) (w 0x12f43fb828902f6 0xfbc41b86490956 0x10a420881791422 0x14c0cc809d1452))) (q (q (w 0x12ac47284bd02f6 0xfbc41b82890c92 0x117c211827c808f 0x10d413b81dc82f7) (w 0x239425e84c102f6 0x27451481f10956 0x10540be80530332 0x66602387c907de)) (q (w 0x664144c1570335 0x12944e584d08597 0x11c3e482cb06ce 0xd9e0b285d68597) (w 0xb2c25544678162 0x1054279819908ce 0xd9a165c04707de 0x142a1b3c41503ea))))) (q (q (q (q (w 0x12e441b4467873a 0x12bc25582cb0d46 0x11c1f7819906ce 0x11944c68a288333) (w 0x11c3e4841502fa 0xb2e1f781990892 0x189450c81db10e9 0xd9c44a82c7011a)) (q (w 0x10540ad87c9082e 0x1124227844d008e 0x12ac34383ef0332 0x9e415182a909a2) (w 0x1f2420a817d086a 0x6ec0ab869d008e 0xb2c50a84770382 0xa8e1f781990892))) (q (q (w 0x1a241b380510d4d 0x12a41a683690d26 0x9f425d86d111ca 0x11c3e482a3084e) (w 0x11341558a150892 0xa8e16583ef0332 0x5ec51481f111c9 0x10540be82a3143e)) (q (w 0x66422480470f92 0x144077404787de 0x666161830280a3 0xa8e1eb82530a1d) (w 0x83425280b103ed 0xaa6156879883ef 0x1a7a165c1eb0605 0x4c44424367808e)))) (q (q (q (w 0x13c41b68a108263 0xb3c3d844a588ea 0x10b423a45d784ee 0x9d400281608c93) (w 0x107c2ee85df0aae 0xc0a002c3f902de 0x118c28545dd85c6 0x1a9e1df88008d0f)) (q (w 0x9f23fbc31307c9 0xb9c46444c98992 0xa8446283d90a12 0x90c094880e90df) (w 0x17c12a850a901f 0xdc4267487585da 0x133e25f896a86e3 0x284a30bc0150c2d))) (q (q (w 0x44429248858656 0xb4615082d08a4b 0x180a426c27b1099 0x9942cf460387fa) (w 0x19260a986488b3f 0x572364c2770d91 0x18443a415d8276 0x1344255406185d6)) (q (w 0x3407642eb91ca 0x137438044d18016 0x1f241f7894690eb 0x251e1618a009193) (w 0x10d24b5c80907c1 0xb024e5c4111366 0x66a160c9ed105e 0x27b6224844700a6)))))) (q (q (q (q (q (w 0x27402981af0335 0x268420f4a11907a 0x84e10984f09343 0x285e2248a1508ed) (w 0x3c00980150c11 0x28a651684149447 0x28b600582c70a25 0x1102520c2ad0719)) (q (w 0xbb44be4a53855a 0x17ac22042ed890e 0x11ac26582068bd7 0x295e01780c894ab) (w 0x3c00980150291 0x296e00a814294b3 0xe2a2c1c54f0b05 0x2fc28d4a5d8556))) (q (q (w 0x2986227847c94bf 0x1eee1c487bb09f1 0x298e34f80470d35 0x2996117823114b1) (w 0x96a533c3770215 0x51212dc1c90aca 0x1aca534c015001e 0x1ace00a8013001e)) (q (w 0x1f9c535c0d50ce5 0x27f43f74a6d8212 0x12e427849fd8322 0x1cf4156875e94df) (w 0x29ae0728a6a94e3 0x29ce06d80e50cc9 0x192c34480c10df1 0x7243ef87e694eb)))) (q (q (q (w 0x5400785f494ef 0x542fd4a798026 0x72440882f88bf7 0x29f6155843e94f7) (w 0x123a53fc06714ed 0x76412f4a818666 0x2a1608d86569507 0x2a1e201816f083d)) (q (w 0x2172544c0770e79 0x19c42c4a8b80ee 0x1f5c13e4a8d83ae 0x12dc2ba8604951f) (w 0x1c722bac1ff03de 0x1fd2548c8b30f56 0x11444b149219242 0x15e02b838a9527))) (q (q (w 0x135411f822509dd 0x56c4e54a9589a6 0x61c0cd81c702a6 0xfbc04e883d00a6) (w 0x1d3c371875a952f 0x277c3ae46e38ca6 0x174c338859107ae 0x203e1ce83e3101e)) (q (w 0x2a6607280670211 0x166a53fc19114fd 0x9244c34a9b875a 0xec41d6859c930f) (w 0x2a6e1d88a9a953b 0x13dc25984b5146d 0x28de0bb89a08967 0x58254fc88b04c1))))) (q (q (q (q (w 0x2a860e381c9003e 0x22a2551c31d07c9 0xe8c1d883ad0626 0x202445a88b91546) (w 0x16342c7861b10d2 0x194a454c25f0b12 0x26cc13e4aa58236 0x145c2ab8aa0954f)) (q (w 0x134c1f787589553 0x21c2555c75b0f66 0xb6422c4aad80fa 0x1d342e5867085b3) (w 0x11661ce83a3076a 0x201a557c2c3134d 0x13944d24ab1925a 0xcdc22044e59346))) (q (q (w 0x268e2bc86210472 0x269603d82c50605 0x13c2559c0e10a21 0x1b944a54ab58842) (w 0x123255bc4f1084e 0x244a55cc631067e 0xaac161874d01ca 0xe640758ab09227)) (q (w 0xe8c3a6839d08b2 0x19c41a6888f1563 0xe8c1da84ad0e9a 0x113c27b84fb0962) (w 0x16ec30d89130896 0x48c12e85870b12 0x73c3fa4abb848a 0x187c14c8591091e)))) (q (q (q (w 0x9f40bd84f70f92 0x117c25588e50962 0x91441e83ef089e 0x117c15d844a957b) (w 0x117c15f844a957f 0x24c4170897c9583 0x19c421084f31562 0xc243e64ab1876a)) (q (w 0x48c2ae8ab11587 0x203e40787b89563 0x2b1625788e506a5 0x1eea563c37b0675) (w 0x1b223ddc61b1082 0x20740864ac98646 0x94c35b410d8472 0x10945194acb84a2))) (q (q (w 0xf8c2278466959b 0x163c434880908fe 0x16f447944678b1a 0x23ce4ca882e8b7b) (w 0x34407283990e99 0x2b461d286dc959f 0x26f2569c86f07cd 0x12e42844ad586f6)) (q (w 0x113c184893095af 0x2ad425884f70f9a 0x123a56cc7530eae 0x2b0e3ab88451586) (w 0x129456dc36d1211 0x1d5c4228a4b156a 0x1dc39c44a58ea6 0x21141bd868095bb))))))) (q (q (q (q (q (q (w 0xba413e4adf8eae 0x2802570c48d10ca 0x19403b87391226 0x2b8e072874d01a2) (w 0x26ae4b189ab09ed 0x2aca572ca091401 0x2b9e28b8ab381ba 0xf9c1e8c3d11195)) (q (w 0x2bae234827c95d3 0x17b2576c4c5111d 0x258c09785ed92d6 0xfa41f787550ca6) (w 0xe741ea83c9054e 0x12e451d8ad7089e 0x1a92577c7530e9e 0xb0c40c8a01009e))) (q (q (w 0x1b7c03280770e72 0x288439c4af187de 0xc82579c2ab0586 0x1b4613c827b0da2) (w 0x146257ac82f0a11 0x142257bc07300da 0x11742464af9897e 0x1d5c318833f15f7)) (q (w 0x2bf60e781d903ae 0x1d5c31881331379 0xf9a4dec1d903ae 0x12fc5534aff867e) (w 0xdac5704aa787de 0x2b5c1e9867095c3 0x722580c23d0486 0x3943dd4b038fbe)))) (q (q (q (w 0x26a44034b058746 0x239c15f82c904fa 0x2bc408480d1159e 0x201e3d986f91556) (w 0xfa417581f907d9 0x74c0e881ed01ba 0x13bc3fd82391346 0x1d3440387550322)) (q (w 0x13941ce83a308b2 0x1ad43a8872709aa 0x1ed436f84930eb6 0x48c12e85870af2) (w 0x1d3c37c875d048a 0x26a6156805688b3 0x1d6a22cc4590d21 0x1164583c75909a6))) (q (q (w 0x22540278a0088b3 0xb0c3528b09889a 0x2c3654d89269617 0x11663ad888b08b1) (w 0x20b6072882d1609 0x222e2c385890af2 0x2c1611782310d6d 0x9f435b834d12b5)) (q (w 0x118422f842d0856 0x2572216c48d091e 0x13ec15586190b76 0x1234215844f126a) (w 0x73c31883331502 0x222c4b489df0a02 0x1d3c09182450746 0x2c140d78aba926b))))) (q (q (q (q (w 0x223a55dc6f9042a 0x2b641ff847b0922 0x88455d4b0f88f2 0x161c2dd8913161e) (w 0x163c40485890c36 0x1be412281cf04be 0x101457249138246 0x245c0e3806501a2)) (q (w 0x2ac40c887ef0ea6 0x188440489130eaa 0x97c2c3858f0f96 0x1d3c0918245039e) (w 0x1a4436f89350e9a 0x244e37c875d08b2 0x18c41a681d7101d 0xc24199888f0656))) (q (q (w 0x203e3a786f9085a 0xfc424688e7111d 0x8e4558844f01a2 0x188430d88091356) (w 0x16242c781ed0af2 0x91412e87fb0b0e 0x24d43a6874f0246 0x71a3fdc7550322)) (q (w 0x3741f6815d03a6 0x8d411c81fb01c2 0x64412287cb0af2 0x271625d89c49563) (w 0x2a04364842b04fa 0x161c28086310666 0x251435b81a11562 0x88425283ff07e2)))) (q (q (q (w 0x203c3aa86490ff6 0x11e449a874d1226 0x1d7437c87510e4e 0x1a44091849308b2) (w 0x112a3fdc6df0e9e 0x10fa407c1af0376 0x64422888291152 0x76412f85870c42)) (q (w 0x113c49048a9848a 0x61c567844b073a 0x161c3da825b0212 0x1d3c091824504be) (w 0x245c1848a0484b7 0x16ec0328ae30332 0x97c2c688690b0e 0xb0c091824503b2))) (q (q (w 0x87c25388aa9227 0x2ec0688221089a 0x42412d815b030e 0x244c0e588830216) (w 0x1d3445487550586 0x161c44587b50f96 0x1fec3ab81d904be 0x1d7412287510e4e)) (q (w 0x1d3c34881230df2 0x27c2ba47fb8dbe 0x8dc1c484f906ba 0x150440d88410c36) (w 0x27e1d180e50fce 0x88c17e82ab04b5 0x1544063815d080e 0x37401180090a62)))))) (q (q (q (q (q (w 0x1f2c2d381090396 0x161c0c781890f6a 0x1c9c12f88831006 0x1ce403b86b50ea2) (w 0x1a4409186df0ff6 0x91422c84e10926 0x37637c874f0eba 0xdac1f287d1137d)) (q (w 0xcf413e84bb069a 0x10b431883090672 0x1d3406e81cf03ae 0x1fec39c8077013e) (w 0x124c34881230dbe 0x1d74122845909c2 0x268a06ec6f90e9e 0x10143388995078e))) (q (q (w 0x26ac56180d5089e 0x186c4048109039a 0x163c3da87cb0c42 0x85412e85870b12) (w 0x220c0e784790442 0x1d3406e87550322 0x1fec39c8077013e 0x124c34881230dbe)) (q (w 0x1d74122845909c2 0x273a0aec6f90e9e 0x63e246848f08da 0x63c202c3390f85) (w 0x251435b8929031f 0x12941ff842d87e2 0x11e422c864902ba 0x48c1228883039e)))) (q (q (q (w 0x1d540c881310c62 0x1be43a7875d01ba 0x1a443fd873900ee 0xe7456740dd8dbe) (w 0x4245798a450263 0x1d543da85a71012 0x97c2a485870b1e 0x3743ab81d90626)) (q (w 0x1ce403b809f0e9a 0x1a4409186df0ff6 0x91422c84e10926 0x27e37c874f0eba) (w 0x1ada06ec1910469 0x1ac31881e303c2 0x24ca0aec1cf1106 0x11b611c82350136))) (q (q (w 0x163c40484d91585 0xe744b445518e9e 0x19c450f80ff07e6 0x19c08480d101aa) (w 0x6dc0dc86310272 0x116458281e1035e 0x1ed434886df013e 0x9140e7825f0b0e)) (q (w 0x1c443a786f90eba 0x3fc26c8ad881ff 0x16242c7861b1012 0x9143a781cf04be) (w 0x1d6422c86f90eba 0x1d5c3488711013e 0x292c26c875281ff 0x1d6422c8b0508c2))))) (q (q (q (q (w 0x218425241b9813e 0x1d5c07f81b9094b 0x3fe388809f08b2 0x1b404b83190add) (w 0x2574522823700e6 0x3943f387bd101a 0x16ec2bc87b50746 0x97c2c788090b0e)) (q (w 0x2bca0dcc24503b2 0x96a2b7c2c315ba 0x8843fb87391226 0x1d342b7858f1012) (w 0x169c35a84370372 0x9140ec825f0b0e 0x1d3c36f86f90eba 0x2c40fb8ab684b7))) (q (q (w 0x56c10f88ab0ce2 0x72c05d80d101aa 0x1164489810b0212 0x21843a987cb0f6a) (w 0x161c2d3856f013e 0x6e43a6824504be 0x1be43a7875d086e 0x4220fbc1d90d6a)) (q (w 0x1ce403b8a450262 0x1d342b7825b03ee 0x1ed42d388090372 0x76412f85870b1e) (w 0x1d3c35a843701fe 0x1b7c37c875d048a 0x18c207fc6910e22 0x73c0f087ef00ce)))) (q (q (q (w 0x9742c385510f96 0x1d741228221160a 0x27c3ac84590df2 0x202456c41318eae) (w 0x16242c788610c36 0x6e6122874f04be 0x12920fbc2ab159d 0x1d7409881b9039e)) (q (w 0x1be43aa809f08b2 0x3fc3aa88a90dbe 0x1be43a887270d22 0x1c4436f875d0e9e) (w 0x27e3a7871110f6 0xd4a07fc4d30eb1 0x24a40fa88650526 0x4c625c84ab0952))) (q (q (w 0x29bc56b82a507ad 0x96e1f7898c8373 0x16ec11c894f0715 0x90c12f85870af2) (w 0xf5c3a688db0ce2 0x2292149c39d105e 0x96c07f4437867a 0x6c41ec4459813e)) (q (w 0x2bec56689950d6e 0x154622e8a11107a 0x3fa2bac3090dc5 0x1d6c3d984590aa2) (w 0x1bac04e4459813e 0xc4c2278739107a 0x163443489f908fa 0x14242318aa68aa3)))))))) (q (q (q (q (q (q (q (w 0x90c33883d70a16 0x105c2a8825f047a 0x1adc0b184111366 0x96c1f781d90df2) (w 0x15ac1ce896a8aa3 0x61c0d881c70a16 0x11944e5883d02b6 0x7641f7855102a6)) (q (w 0x11643d980ff0eae 0x1b7c04f87110e9e 0x168415944598eb6 0x11042ac82d305ea) (w 0x202455083e510fa 0x8a43e586211052 0x13bc33885870b1e 0x8f4565825f1106))) (q (q (w 0x1be40c886b50e4e 0xe742f6896285a7 0xb4c2838509089e 0x554260898d07d2) (w 0x258a169c4930df2 0x188440483e5026e 0x4de12f85870b1e 0x258c22082d708b5)) (q (w 0x2a842b3889f05af 0x14742a585f30ab2 0x10441f481370482 0x1adc0b3842502c6) (w 0x1d443938a9505a6 0x1d6c279874f0d6a 0x11e41ff86f90322 0x8a42bc846c826f)))) (q (q (q (w 0x64412f84ef0b0e 0xf5c2ba88a485a7 0x8f4121850b0ce2 0x4dc0d0846b05a6) (w 0x1ad43a887270926 0x3fc1ff86f90eb6 0x3641f641378eb6 0xb5a06cc2350472)) (q (w 0x17cc06c857d1136 0x94428e83e90ce2 0x1ad43a881f9131a 0x124c37c819109e6) (w 0x6142c889c681b3 0xfa44b1803b0bde 0x104c22788f7051a 0x12242478a810822))) (q (q (w 0x123a01dc42502c6 0x23420c2c423067a 0x12b4283850908d2 0x1adc0f884c101b2) (w 0x61423c86f90076 0x11a425f827c81b3 0x19c41eb850b0a12 0x26a2146c23d0486)) (q (w 0x14143a688db073a 0x1ce413e84bf099e 0xf64199833904a6 0xa3406c846b091a) (w 0x3660c286f90322 0x74c0e8863101fe 0x1d6c09b81cf03ae 0x11f209bc7b30eaa))))) (q (q (q (q (w 0xb4c277845509ce 0x97c2c684d310d2 0x274c285428d83b2 0x258c17ac44f05af) (w 0x159c2b5889f1012 0x176c2ac81411542 0x124c0c8851d0a96 0xa141558300867b)) (q (w 0x142c1f483d70882 0x1940ad844f1396 0x1fbc0e381d50e72 0x188443483090626) (w 0x161c2c684670f96 0xcf40b3822904c2 0x90411e81d90322 0xa341218671047e))) (q (q (w 0x1be43ad875707fe 0x3fc39387510d6a 0x11643aa87b3026e 0x27c3a787110eb6) (w 0xe7446f41378dbe 0x117451d894d047a 0x27320eac75310c2 0x75c57d86310672)) (q (w 0x20ea0eac1d5039e 0x161c430857912ea 0x81c582422984be 0x19c443084b90372) (w 0x644114823d0486 0x4c443042078df2 0xfc4098c207039e 0x7563a981d50eaa)))) (q (q (q (w 0x5740c387af0895 0x5764478739047a 0x13140ae82a107b1 0x11743ff8a330726) (w 0x5760ea842113c6 0x146c1fa849309bd 0x56c00f809b0822 0x20a40e38239046a)) (q (w 0x220c2c387cb0af2 0x81e0c883ff04be 0x18c4235803b0d6d 0x81c0e781d71496) (w 0x138437c86b50e4e 0xee3aa842113c6 0x264c4a48aed0545 0x103c35b846b1262))) (q (q (w 0x19c457783f5127a 0x57401d823d0486 0x7541ff842113c6 0x25320aec74f0df2) (w 0x237c23e839d089e 0x25320eaca6f082e 0x754582846513a6 0x1d5c3a984d90eb2)) (q (w 0x163c404858d10d2 0xa8e3a7823d04be 0x2c1423281b11079 0x97c2c6886903aa) (w 0xaec39c4339847a 0xc24189806105de 0xdc414d83e504fa 0x58c278841311b2)))))) (q (q (q (q (q (w 0x7a40f381550852 0x8f412f858f1012 0x1d5c0ec82a30672 0x1d3c04f86df02ba) (w 0x18609b8b050e22 0x104c46c88af06fd 0x14120f3c42902c6 0x278c26384270526)) (q (w 0xa8c03081e70d6e 0x1b7c0ae875703b2 0x2c1437c8711013e 0x235423e4061826e) (w 0x2c14030844f09fe 0x8f412f858d10d2 0x4dc0ae875703b2 0x18638886df013e))) (q (q (w 0x19c437c80d50d21 0x1d342b7869083cf 0x79c11b849d15a2 0x184129886d0ce2) (w 0x16ec15183390eb2 0x97c2c385790b4e 0x7643a786f9047a 0x1c4409b815d0eae)) (q (w 0x1d62030c09f0dbe 0x163426c886903aa 0x6e443041d584be 0x2c140ea82430ce2) (w 0x7563a9874f0df2 0x7542328a3b10c1 0x5743ab81d90ea6 0x58c506837e83ab)))) (q (q (q (w 0x278c27886b7098a 0xb5c227847d082e 0x21a440483130e72 0x1d3c2c6858f08ce) (w 0xa6c20942a3960a 0x1adc213816305af 0x141c28584c70526 0xb5c1bf43398df2)) (q (w 0x13c435b84c502c6 0x22b216bcb0513c6 0x109c19ec27d07ae 0x19c419c846305ae) (w 0x1be4151825f0486 0xb5e0ec88de8547 0x61c1198a5d0895 0x56c2b685bb038e))) (q (q (w 0xf8420985d30b92 0x19c41e4874d0536 0xa4c21382d70486 0xa8c232850b073a) (w 0x1d3c37c806103aa 0x4dc0ae875703b2 0x18636f8711013e 0x7563a983f10451)) (q (w 0xc4c33880db0565 0x1204565844108a6 0x105c214849b08fa 0x7541ff82070b2e) (w 0x26c28c85150b46 0x71c11c8235003e 0x15e4310882910d2 0x220c2c3858d0f96))))) (q (q (q (q (w 0x1ad4393823d04be 0x1d540c881d909c2 0xf2415342298df2 0x218425c86d115ae) (w 0xfc40ea82430ce2 0x6443ab81d90ea6 0xbd423e41d58eaa 0x163c20b88691012)) (q (w 0x1c9c12f82070b1a 0x1d540ec84e10d6a 0x11ca119c2290df2 0xfd449e86b7098e) (w 0x8cc121867115de 0x1d5c11481d507fe 0x8ce37c874f02ba 0x1e422080e50565))) (q (q (w 0x165c29585a30936 0xc4c18f85190a2a 0x120400f809b08a6 0x71c11c823508fa) (w 0x15e4310882910d2 0x161c2c684170f96 0x76412f8883040e 0xdfa03cc3ff0322)) (q (w 0x88427884c50536 0x71c3e5858704c2 0x764208840f02b6 0x255a149c15d0eae) (w 0x28da149c293084e 0x17dc130847d1546 0x15ac3e588090b0e 0x56c4d9833c8547)))) (q (q (q (w 0x113c23782a3038e 0x19c457783f50526 0x68403c8243047e 0x8a40ea83ff0466) (w 0x76403087550322 0x4dc270815d0eae 0x1ad43a887270dbe 0x27c388874f0df2)) (q (w 0x1e621b895680c3 0x1c443a7887b00c1 0x2af411281ee80c3 0x2bdc0c381ed0ae6) (w 0x1f9c11c8237012e 0x124c12280e50f7a 0x9f204fc5790f6a 0x34447381379492))) (q (q (w 0x1d344cf8af10212 0x1ad439387b5013e 0x1a441f787110df2 0x24a4157848c813f) (w 0x73c318833f030a 0x27c2c389df0a02 0xfbc03087110df2 0x13dc271847c813f)) (q (w 0x186c4348a97089e 0x161c2c4858d0f96 0x27c3ab81d913be 0x1d6c38886f9048a) (w 0x75c55c409f8f66 0x113c22b82d3039e 0x18435a87510e4e 0x57638886f9048a))))))) (q (q (q (q (q (w 0x226c30c84b312c5 0x15f42bc81d303a2 0x6441228239122e 0xe5c1a6838083ab) (w 0x3543a68671078e 0x754068869101ca 0xa343ab89c102ba 0x1c9c249809f0eaa)) (q (w 0x91403086b50ea2 0xffc3ad87110df2 0x3fc3ae86df0f66 0xefc4c7409f8eb6) (w 0x57603b87e681ff 0x756198813315d1 0x2a6403b86310e72 0x232a114c0e50212))) (q (q (w 0x232a119c32f12a6 0x18c419f848d08be 0x277c28081cf051b 0x1dc3f387b50b0e) (w 0xbf2149c2330e72 0x79c20383bf03ee 0x1f2c2d381090396 0x1be44ef85870f6a)) (q (w 0x1dc3ae80610e22 0xa320f3c6df0d22 0x1d340f381cf03ae 0x1d4c11987390526) (w 0x1d7403087110df2 0x7de34886df013e 0x7dc119c42113a1 0x1eea0fbc09f00c2)))) (q (q (q (w 0x8dc33881ed0756 0x1ee2146c0e50452 0xa4e41181eb069a 0x1ce2151cac91195) (w 0xa343a682a303ce 0x914030875310c2 0x1ed42c48691013e 0x7644ef85870af2)) (q (w 0x1d7436f81f70eae 0x1b720f3c7110df2 0x19c43ac849d0756 0x394114828d046e) (w 0x72c01184e8851b 0x2bc426f88030212 0x1be435a87270926 0x232a151c3ff0dbe))) (q (q (w 0x1d3415182af9376 0x15e42dd81e7051a 0x161c2c487b50f96 0x7dc3ab81d913be) (w 0x1d7412280610d22 0x27c27087110df2 0xeac2c041e78dbe 0x8a419f8671091a)) (q (w 0x148430c87570c62 0x15e40e781d903ae 0x39411c89170afe 0x1b7c0c88691048a) (w 0x18438886f90e9a 0x79c3aa809f0eba 0x26f403387ee83ef 0xe5c099834d0c62))))) (q (q (q (w 0x35433883bf1002 0x1f2c2bc823901a2 0x1924216428d8322 0x18c456f875707fe) (w 0x277c28081cf03b2 0x914030828d0b0e 0x27c38886f90eba 0x81a151c1e70eaa)) (q (w 0x1d5c4228a4b039e 0x126c27b8a93089e 0x186c11a8753092a 0x16242bc862109b2) (w 0x91435a87270b0e 0x1d5437c819109c2 0x76411084a4840f 0x81c4ef825d039e))) (q (q (w 0x1be43ae82450eb2 0x27e0f3809f0e22 0x1b7c04f82a30d21 0x134c1a5409f83ee) (w 0xd6c04c851b0b66 0xc0c155838d12ba 0x1cc31887390662 0x2a64032806d00ee)) (q (w 0x1c9c07287e70f7a 0x1a442dd87b50d6a 0x18457e8a9f0b0e 0x1b7c388875b013e) (w 0x998df2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648864107700828045351),(4,14794586003383372562438),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,1053922586415644778),(16,46),(22,116009685147786),(29,42041886283447103365302316814955831328),(35,133606435250206),(37,936862535503929483),(38,8634058125577939419334),(40,119860391796882),(43,27808651491857247890653210),(48,1835094),(60,76473450484245341574242449),(64,1292568831210225696),(71,986403230916870298),(76,1117021906311757856),(78,1094504467595583690),(79,16912138272),(81,66498742345067554189582476),(84,98416425255046),(90,24181431311140196295327758),(108,23112704508907110605033556427645133343585254834208),(110,11585037196439035723823),(111,122407096840658888262115334),(121,24181431311140196295327761),(124,9298240006267967611082),(127,1013430326641533073),(134,18136064199188363872485390),(147,11806208973588706598929),(150,4169432588349140631569),(152,42041886283444680938947130015510552608),(155,1094503917571178700),(160,194621209362531),(161,91819019944070),(162,94018043199622),(163,98416089710726),(164,124804368777350),(167,14905419600110310195234),(168,95117554827398),(172,26296350451642499535708185),(174,86441553765684210439553055),(175,309519165923789313519569469472),(176,1324114368224616454),(186,15034114248),(189,8892398125847945208020),(193,16108036281),(194,1085494517279621265),(199,9187564032777598115985),(201,2170465435547780508135207559380998),(202,2974049),(203,10994736881380184383498),(204,1058466322915647630),(205,11544125578),(206,15704883371),(207,15704875146),(211,7383693401798483610300883088785451),(220,9335174031207529119901),(234,1121520016166199441),(238,76171292834334579537576138),(244,16107577488),(245,123709286916303),(247,1378164161628233746),(249,8634058125577939419337),(257,114859759342597481028821024),(261,1139544860908757171),(265,1121523863249158325),(276,47524951726422523096782426592145309727),(281,1121528814138876129),(301,1139544312159985845),(313,1835213),(314,14499591248083033849922),(324,12148105354),(326,562186850017846719361905954004248010547231),(327,15436669062),(328,76473745663681218024734920),(329,8966176089445030830287),(339,1099011914909565140),(340,9298212923638247186507),(343,1121529363894640859),(344,76473450479738995181469900),(345,12175256455500821782538),(346,12175328513094859710474),(347,12175328519691929477130),(352,9335146996416430424203),(357,1013426478284095630),(360,1139543211507310793),(364,2515288693821595332952751874785324),(373,9298276039463032750258),(374,9298244509318241714317),(377,9335151511563212128460),(379,127558852591785),(400,76473745650166570851860680),(403,116562259992721),(406,3547423),(411,120960976511003),(413,132506252378321),(426,1089992070801293514),(435,129208119345182),(449,16644833485),(451,9298244509318241714379),(457,139104597410001),(475,2028478672963555933725056765018140),(483,121510733349021),(488,136904298963101),(491,139103053611165),(492,1139540462124204220),(495,113812742193227),(502,34458075442046894512341010),(504,15705358563),(505,16242229475),(506,16242262243),(514,132505379938449),(524,1364608281359892494),(526,7627077364375599745628965194629160),(527,13282196222757367775272),(537,9187577558973266985127),(566,6368958896100940945220405467365416),(570,9298244509318241452204),(573,126457797533898),(578,1139547611097038878),(584,129207314849999),(603,13724918087124272185396),(612,1139545409590984885),(613,9150688575525389566132),(614,1135030266030686301),(616,10470252679),(626,37783396411922745173442592),(628,123615100291544634567647238),(630,1121531012893655225),(631,155186539809360769894013406616960666820642),(634,139104932864221),(638,12765628834750780792858),(640,96718677547955175890878481),(648,14351864145614343323654),(649,1035941727305842822),(650,14647012050793696149510),(651,14315123789751604543522),(652,14942159955973048975366),(653,15089733908562725388294),(654,15089887040847405711394),(655,3023169),(656,3514655),(657,3547451),(658,10551947485558790660121),(660,3318029),(662,3481873),(663,3547409),(666,3547417),(670,76171514199766513923891408),(671,1292586425543950368),(675,16644833376),(676,309519165923712734181814820878),(677,14499591230488700059682),(678,14647165183078376472610),(679,14794739135668052885538),(681,1765477032278147158),(682,16644980800),(683,3186983),(686,5050916748228279694518374927663136),(687,3219755),(689,1089992070801252557),(690,2629935),(692,3481903),(694,3547439),(696,3219763),(700,3383611),(701,2580783),(705,11695686131284848214050),(706,80273610948675),(712,3547457),(713,1058462474557808840),(714,2028466291749516060052333485178886),(716,14647165200672710262850),(717,14942313105852063088706),(718,15052993570294320398402),(719,262473514573395310948597170186),(723,3383631),(725,3481935),(726,3514703),(728,9187564043226314293448),(730,3383639),(731,3449175),(733,3383643),(734,86744375574962615928217629),(736,3514715),(738,1139547611231568050),(739,80273610948709),(741,1094495670428213395),(743,3023201),(744,10588994084000791658528),(746,3219811),(747,8634058125027780444298),(750,936862535705018509),(754,34156139382775536758947882),(755,2973999),(757,1562807901146923050),(762,1035908187906162790),(764,1139544862318485724),(765,1089970077414260850),(769,297140974714950986839901093940),(771,1080944184179867760),(772,1116972981198831736),(773,436892596644823057),(774,127008761307271),(775,34155991687204313848217632),(776,3449209),(777,16913465468),(778,1099011915446534354),(779,98968060395688),(781,3416445),(782,1139547610023592096),(784,3383659),(787,121510196502728),(819,8892375600151817486536),(832,1085495068646342832),(834,11806208973589243494429),(835,1139539913106628796),(850,129207784521866),(851,1013430323420307610),(853,80273610948666),(855,80273610948672),(856,96718529974002585207808025),(857,927840490828922958),(859,98967590600790),(861,1008886590141939808),(862,1103511116020621519),(864,34156139261156903793066016),(866,282270278151781429998077952006),(868,1035948324778795213),(870,12765709898993713274909),(874,1134987379708313724),(875,136904298864847),(880,37782510941170765541015584),(882,986399382491603098),(883,127558852665479),(884,1044962120431968425),(887,202866405539872),(888,1117024664487215302),(979,13429788191944845393964),(980,76473450461721297466007696),(981,9664602161),(982,12322934001327489499206),(984,113813011112078),(985,2031846),(986,3383583),(987,2629919),(988,1058466873409683663),(990,10551947470165694996502),(991,86447346669357241903620118),(992,1058459725644046478),(994,1292568830941724704),(995,1008859099196284955),(996,1094503917638443206),(997,3383599),(998,1585320400517603359),(999,1589788262728417302),(1001,8855473062466563088465),(1002,1080943081916342302),(1003,1121523315976560841),(1004,101716705247376),(1005,11806425149669892284448),(1006,8855419025868775497821),(1007,2482463),(1008,8855139778499468304443),(1009,981834202628743191),(1010,792347517355601883927392223264),(1011,10551947470165694996494),(1012,86441775180659589822799886),(1013,7343049349592778218679346689310730),(1014,1860030631871299598),(1015,11142315338119512449038),(1016,1360145914559447054),(1017,226505905537056),(1018,11806479192865622130736),(1019,1585329197751590944),(1020,1445688469694529562),(1022,995363693812990016),(1025,19647258394216945615552526),(1026,209463475404832),(1027,47524931488602339672727175409046913055),(1028,3514721),(1029,2892097),(1030,309514329630138468605683433504),(1031,129206173704365),(1032,2744623),(1033,3121473),(1034,707150362641645626),(1035,3579082731498653351962),(1036,1094503917571096746),(1037,3416379),(1038,2580767),(1039,8043735295270669844679),(1040,1139543212648267957),(1041,1013431426891784399),(1042,139103322218696),(1043,76473081472792229632860314),(1045,34156139261147557071765518),(1046,8458542304514273450104985848602655),(1047,139103053766856),(1048,2892119),(1049,14315123807345938333762),(1050,2031674),(1051,2031646),(1052,1982528),(1053,1139547611231699122),(1054,1094504467595583658),(1055,2892111),(1056,3416411),(1057,9335169527061367455956),(1059,1139543210634641553),(1060,1085494517682217095),(1061,936862535235272838),(1062,1013423729370775712),(1063,990912328639307915),(1064,1134992872366907451),(1065,1035913683047817277),(1066,1089956879381569597),(1067,1062978719844114637),(1068,19647110820264355939139598),(1069,14020088505352482938909),(1070,14508844000472858901004302),(1071,132505111175335),(1072,1982567),(1073,126454307012635),(1074,16174882992),(1075,8855446075509857976462),(1076,3481969),(1077,1053911039865626654),(1078,129206173802669),(1079,16980254908),(1080,1040445877024571527),(1081,94905289007684416478355482),(1082,15435751482),(1083,3121515),(1084,130306356682952),(1086,3579078213603831447581),(1087,2028404384168011861222355525255174),(1088,11142315338119445266446),(1089,19647258394225192691040270),(1090,1121528814205788361),(1091,936862532081139847),(1092,1058470171206344843),(1094,136347495784491),(1095,132505379938511),(1096,1418702609883824188),(1097,1058466322848465038),(1098,129207784038539),(1099,1139543212648317098),(1100,34156139369243293977493518),(1101,3481963),(1102,139104060407989),(1103,3416427),(1104,1085481323139809415),(1105,139102986403949),(1107,139104597278893),(1108,20771479611373918284407259527203119136),(1109,1058466323049865370),(1110,1139547609688088764),(1112,131951059542065),(1113,1080943079768596527),(1114,14020088508102268911676),(1115,1040445877025054862),(1116,13577366650333239574576),(1117,114363102093451),(1118,123709890977992),(1119,1058469622188753101),(1120,702630265642000443),(1121,14832722120),(1122,1810641),(1123,136905574113449),(1124,8966176093294126809288),(1125,16711950540),(1126,14228750535),(1127,58828167438379),(1129,2031821),(1131,123709823721632),(1134,13826056326),(1135,3579082717203525926944),(1136,1585329197751205905),(1137,309517654212968340240143351840),(1138,133605831123122),(1140,1058466322915647686),(1141,1139544861244612796),(1142,11806479223652350337056),(1143,157786428899360),(1144,10551929440923711389721),(1145,9335137998564434337968),(1146,309504657042854804172140847118),(1147,127007620407462),(1148,1099011915513651410),(1149,1292566082363932698),(1150,23879015370781403396653070),(1151,8634067138824709456076),(1152,11806479192865420607517),(1153,9298244509318241820880),(1154,13356005721448725102666),(1155,1121528813870252208),(1156,1085495067773632685),(1157,117269494144196338226946082),(1158,3579028655864109285390),(1159,1040445877025063113),(1160,10551803340134145040406),(1162,936862535235461264),(1163,37781330205425513064038426),(1164,1139539913509396685),(1165,3579028655864109285398),(1166,132506655146153),(1167,1585320400450560032),(1169,123709890822301),(1170,11806208973589042167833),(1171,122105197422654854925770786),(1172,16309305557),(1173,113813011087441),(1174,114363102478471),(1175,1085496717980852429),(1176,1121528814205984976),(1179,29319808793396580555415574),(1180,133606435250389),(1181,13577312604388260962352),(1182,136904701657257),(1183,14161641672),(1184,114363102478351),(1185,2434178864865468816020628893401122),(1186,136905506963637),(1187,1058466322848104590),(1189,14631461010),(1190,1139547611231781084),(1192,11584965138294637936671),(1193,1058472370229600461),(1194,8671005666267071373512),(1196,53330676293662),(1197,136905506832565),(1199,76171477315286115515269330),(1200,309519165813032273038830600224),(1201,13355929156955920621615),(1202,1508759207657734176),(1203,240188175867049786649616834577),(1204,5050916748228279694518374927654944),(1206,8707921672962785788108),(1207,626471413208890032881827225804),(1208,1139544312227045589),(1209,9187568547372878684306),(1211,123709354016928),(1212,1139544861982859464),(1213,103915862712458),(1214,9298244509318241714380),(1215,10551893412126692425745),(1216,1292583126337929242),(1217,130306826453197),(1218,14020088509751939129436),(1219,123617277192009961460531234),(1220,1085494518957547718),(1221,14631461015),(1222,139104530219189),(1224,123708816728209),(1225,132506990485703),(1226,132506990485680),(1227,1008892084679827514),(1228,1058466873409249419),(1229,1058460275534053515),(1230,1121529913046376658),(1231,1085496717980950733),(1232,2434149150677748454006948261855266),(1233,1022604971449958754996294475818),(1234,986402681496150155),(1235,120960977551507),(1238,1058470172011749515),(1239,1139544860908757149),(1240,76171514199766512648708300),(1241,127008761258150),(1242,73450951463264434129682638),(1243,29319845686869884500394006),(1244,139104396075209),(1246,557139516420626527986924265519),(1248,9298244509318174744777),(1249,120960977158219),(1250,1121529913046425813),(1252,1950160347839463456),(1253,9150666051479267508390),(1254,139104396075212),(1256,1121528814138884321),(1258,127558852821198),(1259,29319661219429147404877849),(1260,1013430876330262673),(1261,11806479192865622130720),(1262,10551947455322220896270),(1263,11806479192865622065184),(1264,1121528813870399694),(1265,139104932921525),(1266,10883876259756947619846),(1267,1139540462862180509),(1268,1139539913106366621),(1269,1040448076048335047),(1270,129758144512172),(1271,1085481323207401670),(1272,19647258443765338347929626),(1273,9335174031210750632136),(1274,1094498968963268755),(1275,16616688737389691836617105506075492358),(1277,1135039612953878729),(1278,32644945066125572801159182),(1279,127007083511974),(1280,986402131404865678),(1281,127007620407335),(1283,1445681871819456550),(1284,1630414672719790122),(1285,1121528813870399654),(1286,127007486189734),(1287,9335092956520846581959),(1289,1121528814205796553),(1290,129207784546474),(1291,9298240006267967209642),(1292,113259361722383),(1293,113260167282715),(1294,131951865233435),(1296,12322934001327489499150),(1297,1116991675178483832),(1298,113253993013263),(1299,98967590600762),(1300,1040455772562309254),(1301,98967590600768),(1302,1058472370161959051),(1303,1094503917571063974),(1304,121510666330258),(1306,224308023312483),(1308,12322906976431257542670),(1309,1139547611231781052),(1310,2957607),(1311,127008760971369),(1312,12765628834200420999194),(1313,8265100726655300206736),(1314,12987016787981905813536),(1315,1085466478122246174),(1317,1121528814205984944),(1318,111610900471954),(1319,1139544862318485692),(1320,1884190),(1321,13355924648408021327914),(1322,76473708765689468830515373),(1323,13355901074),(1324,124806650757288),(1325,6641602578041531351174),(1327,1012654900665982928595003260938),(1328,1657454962584387632),(1329,127001244287006),(1330,136904432885932),(1331,10551929462364255281166),(1332,810742502403670154),(1333,981870484633411611),(1334,86446239585456102966550542),(1335,1139547611231748280),(1336,8265123242997524987979),(1337,85768014356507),(1338,475159),(1339,225322920576877649162462814222),(1340,1035926881885814886),(1341,24181431311148993462222862),(1342,1630414672786972714),(1343,264946673646399610962649014289),(1344,1085495067438088337),(1345,11806425149670160719904),(1346,1008859097451470879),(1347,1621361843598065703),(1348,8265069139324829949967),(1349,23878056036510077672480790),(1350,19647110815760756311769105),(1351,9187519004480322003148),(1352,131951059410991),(1353,109412398870107956040917039),(1356,86441553675605619815735313),(1357,122408351372412926619615298),(1358,123315045737123898500644930),(1359,11806461190012387328032),(1360,91284746525813397331984424),(1361,1585329197751541792),(1362,47283362340895),(1364,50180425894263872336332128754988285986),(1365,136355214286934),(1366,1040445877024596103),(1367,1058466873409659027),(1369,117570471193471488694116358),(1370,1121530463808970936),(1375,1085496716705767594),(1376,1085496717511073962),(1378,1094498968896159890),(1379,136905372737745),(1381,1139514620849135702),(1382,9335137998015349260457),(1385,1139534415548350624),(1386,1121528813467697312),(1387,1139547611231649980),(1389,1103514415427616941),(1391,9187491955388055339094),(1392,132505983910064),(1395,16616688732437931716369072554770653190),(1396,1121520016233332893),(1397,1139543212782420168),(1398,9335174032310597722319),(1402,1139544860841803964),(1403,122406174417886809864421391),(1404,1139544311153205436),(1405,1139543212648169648),(1406,76473229073697138310258735),(1407,1085491220019675281),(1408,626472924476804406787445334075),(1409,1292559484488859662),(1411,16644980822),(1412,8670987648569691422859),(1413,129207784661199),(1414,170157800778040553344717729201773397532706)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc11f80970d89 0x1ef411c823b00da 0x134c34880e50fce 0x1ad439387b50af2) (w 0x9f204bc6f90322 0x263449486b7085e 0x211c06c846b07e2 0x18c419f848d091e)) (q (w 0x75c0e981d10eae 0x1d6454f81cf03b2 0x25c2c3806109a6 0x1d6c36f80990eaa) (w 0x27d204bc711013e 0x1d64403809983ea 0xef43ad84d31556 0x1d342c387b500c2))) (q (q (w 0x1ce206cc09f012e 0xaac03280770596 0x113c4de843f0fde 0x23ac2858671097e) (w 0x1d64146823d0486 0x3643aa819109a6 0x1b7c388875b0df2 0x18404b874d077a)) (q (w 0x161c31087cb013e 0x1ac433840d98d22 0xcfc1f381330ca6 0x7640eb87570c62) (w 0x1d341de80d9153e 0x1be43ad86df012e 0x25e04f80610e22 0x1ce431887c11195)))) (q (q (q (w 0x1b7c032807700ce 0x1ed437c86910fce 0x8e4121867081b3 0x64434880e50452) (w 0x15e43da87110dbe 0x1d3406c87550df2 0x232a06cc061012e 0xabc1de894d08c6)) (q (w 0x7de580828c83cf 0x13142278a7d06a9 0x81e1de88eb0a16 0x19c43a9893d1595) (w 0x8e44d180d507d6 0x1d641fa8207047a 0x79c3aa819103ee 0x3641de86910dbe))) (q (q (w 0x1c4437c85790c42 0x36604b809f00c2 0x19c41e986871195 0x2bf412f823d0486) (w 0x18438886f90dbe 0xec3a941e7813e 0x97c0ec87570262 0x18c177403b8eaa)) (q (w 0x131c13e81eb0d6e 0x1f5c1e9850f098a 0xaac156844f0e72 0x1d4c1c68963127a) (w 0x8ec430849d0936 0x150440d8841113e 0x19c4348822901ca 0xfd401d823d0486))))) (q (q (q (q (w 0x1d3403087110eb2 0x1be436f8191013e 0x3642c381e70eaa 0x2ad43ab4063812e) (w 0xec0ec822107e2 0x12e4580825f04ba 0x18438886f900c6 0x3642c381e7013e)) (q (w 0x232a031c6df012e 0xffc56f413188d2 0xec0e781d907e2 0x79c030871104be) (w 0x27c36f80d90b0e 0xa5c4d0403b812e 0x71c23e847f02d6 0x15b43ab826110c2))) (q (q (w 0x17bc2278131137a 0x81c2858671098a 0x90c11f8b0111d6 0x1d4401d823d0482) (w 0x17dc27087110d6a 0x1b7c0c88061077a 0x1d5437c809f00c6 0x25c06c858703ce)) (q (w 0xec55286908077 0xcec574403b8e22 0x15ec11c4061879a 0x722031c1910fde) (w 0x136c3d0409780d6 0x1094540409f89ae 0x145429b80e681b3 0x42c3ef81cc8263)))) (q (q (q (w 0xf841ba87ce83cf 0x160c12741f7902e 0x8a61d184f8840f 0x292a127c0671005) (w 0x93a146c1bf036e 0xa941bf424f83ae 0xa96278836b0547 0x304157c0770215)) (q (w 0xb4e0098a688597 0x11f216bc4b9054d 0x37c49342f58a3e 0x75c03588828673) (w 0xd2e0ec893a867b 0xd6e1a585cf1489 0x18ca1b8c1d91449 0x1d9a1e6c6430746))) (q (q (w 0x1f6a1f5c67b01ae 0x2772216ca451016 0xebc2ce442f8b7a 0x3940fb44378766) (w 0x1cec06d866e83ef 0x97c0e2823888ab 0x185a0e2c58f0afe 0x340774457841a)) (q (w 0x245c3cf40ef8016 0x116e0eb8a7e88b3 0x123a233c88d0f2d 0x78c06c446f884a) (w 0x7e60fc892681b3 0x1d1204fc09f160d 0x289a239c74308a2 0x1e3224ac25304a2)))))) (q (q (q (q (q (w 0x126e430875309b6 0x127624481bf08e9 0x12963cc83a30ec9 0x3ee12b81bd01f5) (w 0x19aa0dec4bd09e1 0x6444a844b3822e 0x137e1d2866a899f 0xb4a271c4691261)) (q (w 0x141e0c084ff835e 0x145630b80151589 0x1c0c34d8a990c75 0xe9429f89dc8a57) (w 0x14fe30b8ac48a6f 0x154638281910f25 0x15be37b80770d11 0x20aa2b9c4d90f11))) (q (q (w 0x1d222bac187089e 0x14ac3b2457b89ae 0x48c08e864c8a57 0x16060918958823b) (w 0x14fe00a8a590a7d 0x160e26b80c10cc1 0x165e40c81b50139 0x16863288a1b11e1)) (q (w 0x1ce22d9c4d70d6d 0x13743b1457b8af6 0x13743c845bd8e9a 0x135c3a645cf8eba) (w 0x135c33845db8ed6 0x135c3ce45ed8cfe 0x11cc27d46498eae 0x185c41d46538e96)))) (q (q (q (w 0x24a4218837e8d0f 0x11744f6443194de 0x1c2c072876c8d63 0x134c26a878c8d6b) (w 0x1ade26c87a089ab 0x1b463a383150c7d 0x1b7638581910f31 0x1ade26a86b70f1d)) (q (w 0x1d1a36fc4d90f15 0x296a371c74109b2 0x1cea375c013001e 0x41c03b856f01ca) (w 0x12e421946f98216 0x1ce64cb86fa8867 0x1bea3a6c02f11b9 0xbea3a8c66901ae))) (q (q (w 0x15b42d381cb080e 0x4b23adc5ff0bee 0x604208412d83b6 0x514226441182c6) (w 0x106620c81c88ebb 0x1d52348c4db0d21 0x1d5a3aac78909ba 0x19c23c6c78b09ba)) (q (w 0x25ba338c67709ba 0xfe44d043cb8796 0x55e0ab8a548f1f 0x93a16cc3fb05b1) (w 0x47c546424f823e 0xf2e25f83ca8f5f 0x14da0c7c1e1031d 0x9e45214117822e))))) (q (q (q (q (w 0xb4e0da82d28a6f 0x18c631884d70c81 0x1dca2d9c5b31445 0x30448847bb88a2) (w 0x1f0e4bb83808f83 0x1f3e34e81110cf5 0x7ce46981f30f85 0x28a22a4c3170a91)) (q (w 0x3c00980150286 0x561de83e68027 0x197434e87c10cf5 0x19dc3e086988f87) (w 0x1d4e3a987010cb6 0x1f0e3ab87c30e09 0xaca3e7c7cf0cb9 0x76c31c42b38b4a))) (q (q (w 0x76c2a4478b8f16 0x1f4606a82368a93 0x44433e47df848e 0xc0b047fb8cbe) (w 0x4fc2a583ed0ab2 0xfdc1fd89628007 0x6a40fe81690006 0x1fbc2678239039a)) (q (w 0x227c2b4813f8322 0x3942a085451036 0x7f63f8869a82d3 0x1a4a1fbc5a10d1d) (w 0x5721fdca7314d6 0x285a2d0c07702d2 0x160434547f1828a 0xdc40e64581823a)))) (q (q (q (w 0x4bc3254371838e 0x201411447ff8de6 0x3ac37248018746 0x1fcc3da810a8dcb) (w 0x201618980770fe7 0x97a286c44f0a19 0x8ac32f4807940e 0x20a62c887da9017)) (q (w 0x266a377c6ef0901 0x139c414482b80f6 0x7641f286ef0ba6 0x12ce259868a89cf) (w 0xe2c1c4835d0b3d 0x167e060865a86bb 0x199226fc4df0e25 0x12ce25981290246))) (q (q (w 0x1a82414c4670471 0x14c02548458246 0x211e155892a8097 0x1ac644b81b10d61) (w 0x2c32281c50311e5 0x834105487b91da 0x83644782fe8417 0x222e05680af095d)) (q (w 0x232a446c3331349 0x1fe409348a58572 0x46c32841278322 0x112c407819a915f) (w 0x118c4bc48d1891a 0xb241ca48d384ee 0xf2c0f548d591fe 0x152246cc32f0646))))))) (q (q (q (q (q (q (w 0xd3447f454980d6 0x5443f848db84f6 0x1fc600582ce82a3 0xd520a8c14902a1) (w 0xb3c18348dd8586 0xb3616e82cc91cf 0xe22475c8bd11b5 0x45433948ed81ca)) (q (w 0x44434548f38d26 0x1912088c66b0c9a 0x91c02b48ff8236 0x644156805781b6) (w 0x24460ae802081b7 0x39427e85c3065a 0x161c3da815c89fb 0x46c31145c38042))) (q (q (w 0x82490c11f1227 0x206c416492b80ee 0x1a72499c541105b 0x764010486b90d6) (w 0x23fe08a88fe926b 0x1d9a3ddc7bb0ee9 0x241249dc73b0626 0x45434a4949855a)) (q (w 0x12ce25987150cea 0x160438a8a850d29 0x253e22e89948b03 0x19923f0c7e10e39) (w 0x44447f8647024a 0x4964098a828223 0x248a332c31512cd 0x78c51348ff9382)))) (q (q (q (w 0x231429e495183c2 0x1ffe3ff86fc92af 0x1dea43bc8771169 0x49445a47bb8f76) (w 0x19960908664824b 0x25fa4acca190391 0x15bc0e4495d823e 0x21143bc496783b2)) (q (w 0x1a1e52c8686908b 0x123202bc3ab00ad 0x19a2230c461101e 0x1bec37b8703085e) (w 0x1a640ac8676885f 0x120c4b6480f8e02 0x203c32d496b866a 0x25be0d5878e901f))) (q (q (w 0x13e24bac48108fe 0x64453d4977849a 0x21c0f2497f855a 0x6ec18183e7131f) (w 0x14f41c389e1123a 0xcd41fa86811262 0x108446589d106f6 0x232c19a84e2932b)) (q (w 0x277a19ac49b132a 0x2a0c01049958b0e 0x161c38f824d132f 0x1fec3b485250f6a) (w 0xdf433e88bd0cbe 0x18741f38ae90f46 0x149619a879b0dae 0x1ed432f87c10e0d))))) (q (q (q (q (w 0x1d64292810f0b0e 0x21544cb867d0d3e 0x43c19a879b0e3e 0x187634f87590a4a) (w 0x1623e0c24f0041 0xd404280830636 0x155c29481610002 0x7240d28517029e)) (q (w 0x89c2a2852d0ad2 0x1ebc085885d0402 0x77c3e086ed00ce 0x1c7c32f863f0182) (w 0x43c30e80f10266 0x1e0c3ac88610a4a 0x1a7c19a879b0d96 0xde41a382b6806b))) (q (q (w 0x107c2ce847d0872 0xbec17e8311061a 0x155c0b080010506 0x147428b85a50bc6) (w 0x15a42d581c9034a 0x5ac10085b710d2 0x200c42c85430a8a 0x1dc06082cb1516)) (q (w 0x1e0c32f805983b2 0x1e6c27086cb0e66 0x1a7c01a8747066a 0x197a01ac3ff0eb2) (w 0x8434f80350236 0x42201ac49b0e3e 0x204417d40838f6e 0xade03d830481e3)))) (q (q (q (w 0x9f201ac035013d 0x76438f431b85c2 0xd1e0bb896e866b 0x422292c07705f5) (w 0x2c0c085452981aa 0x3222f1c0670a5b 0x197a30ec00b0022 0x89c32f47c1825e)) (q (w 0x20460b581c68ff7 0x27da430c2410e0d 0x254021802302d6 0x42c08481cb0392) (w 0x25be100832d0ada 0x145c28880c30eb1 0x1d6636587330f06 0x982430c8610e3d))) (q (q (w 0x266e38f85910ff6 0x246c4d0cab30e0d 0x21844cd87590a2e 0x8044b7807300da) (w 0x1ccc3c1826104be 0x1644376871f0d96 0xd43bb83e50ba6 0x27c2108a808eb3)) (q (w 0x75c31f81cf0936 0xe231fc71f0dda 0x97410280cf052a 0x242c29880c70446) (w 0x11428880090a4e 0x42404a8a67004a 0x1dc157852505f2 0x75c0e9863f0e8e)))))) (q (q (q (q (q (w 0xcb429a85a70eb2 0xf942e985c90b22 0x1ddc36587330f06 0x96376871f006a) (w 0xe638f823f0e0d 0x101c1f0883f05f9 0x7341038161153a 0x146402180d3008a)) (q (w 0x2542b680771566 0x155c28e832d055e 0x11405f865e808b 0x97401c89271216) (w 0xc3c36587330f06 0x74c01a8777004a 0xcb4157871f03a2 0x139201cc7470dda))) (q (q (w 0x6145754045953a 0x135402287a3091a 0xd43bb87330f06 0x2fc4d040458e3e) (w 0x15dc1ac8045045a 0x242c28e854b0b36 0x1b2c3998783124e 0x1bb40e881d3039e)) (q (w 0x197a022c71f04b2 0xabc01c80450446 0x1b44184871f065a 0x1d1c185830f0dda) (w 0xe601a8777004a 0x73c022c9070935 0x17ec2cd81f8818f 0x11a413e842506b2)))) (q (q (q (w 0x12340c2848f08d6 0x1e8443d87a3019f 0x174c1f080c70d6e 0x1b2c39987830072) (w 0x1b4418486ed0e3e 0x943a3830b061e 0xe60e780350eee 0x1b2c3998783019d)) (q (w 0x33e0e786ed0e3e 0x178411284b50839 0x1e8c54e8a9b0a3a 0x1adc3d083ff019e) (w 0x1ddc36587330f06 0x7440e98479006a 0x114067c71f0dda 0x163c308880907c2))) (q (q (w 0x1b4418480390b16 0x943a3830b061e 0xe60e780350eee 0x17241f080c7019d) (w 0x4242a187b50c22 0x1dc36883090072 0x1d1c185830f0dda 0xe601a8777004a)) (q (w 0x6444fe83370831 0x10dc1cf82070ed2 0xd43bb851d0b3a 0x97c10084f3073a) (w 0x1b2c376871f04c2 0x1c7a022c7830e66 0xe643b440c78ff6 0x10fc06882ab055a))))) (q (q (q (q (w 0x31c02281a50832 0x98412f896f0bde 0x1c7c36587330f06 0x1161ce86ed00ee) (w 0x167421b839f01cd 0x10c004851b0a72 0x7243f780950046 0x1f2c15781090396)) (q (w 0x1e5402285870f6a 0x1b2c399878308ba 0x1bb403b80350eee 0x10c28d4009889e) (w 0x72c0e480950046 0x1ed43e582af0212 0x1fec4c3404580ee 0x161c130825f018f))) (q (q (w 0x243d18a9d008a 0x1c7c36587330f06 0x1d1c185830f0dda 0xe401a8777004a) (w 0x1b2c3c180c68013 0x2a7438f826104be 0x97c11e850b0f46 0xd43bb87330f06)) (q (w 0xfca063c39d0e3e 0x1e5442188971262 0xe7c3d181310fde 0x8c0c3804306b2) (w 0x167421b8a9d012a 0xabc08481cb0392 0x161c3da87cb008a 0x1e0c1ce8009018e)))) (q (q (q (w 0x1dc18486cb0e66 0x1d1c185830f0dda 0xe401a8777004a 0x16444b782608013) (w 0x241f088df0ba6 0x1e0c3a380770072 0xd43bb86cb0e66 0x2a3a004c6ed0e3e)) (q (w 0x1e8c22e846907ea 0x2ad41b6870713be 0x1c7c13082211262 0xe440587a08073) (w 0x1a7c00480250612 0xe624d871f04c2 0x278c1fa893d0bf5 0x24c4210845d08d6))) (q (q (w 0x8bc11885fa808b 0x91427b84b1156a 0x113c0dd87a30e0e 0x27c4988907008a) (w 0xe42c4861b0936 0x1a7c01283090e3e 0x2634f80090c7e 0x241a012c42b091d)) (q (w 0x2ad201cc9310376 0xf941b685d31392 0x1e9a022c309111e 0x1c1c063c19113be) (w 0x25d428e82710be6 0x8040bb81ab1552 0x21a4130825f08fe 0x174c2e685910ada)))))))) (q (q (q (q (q (q (q (w 0x1b2c3c186ef07ca 0xcd438f80350eee 0x33e37680090f36 0x11f2069c1770f1d) (w 0x98406980e79146 0x1c7c36587cb0b0e 0x1bb4004879b066a 0x59c3c7413187fe)) (q (w 0x131c22785fb08fa 0xcd436585090a16 0x5de3d083ff0dda 0x2aa40e3816f01cd) (w 0x5dc4f487950322 0x1bb419a86cb0f06 0xc74098870707fe 0xd43bb83ff019e))) (q (q (w 0x215411e80090f36 0x9143d1823f0482 0x39e1ce871f0e0e 0x2832098c8111551) (w 0x118c2fd827d02c6 0x142428584c7098a 0x4c40c8879513d2 0x17fc2c8856d04c2)) (q (w 0x1b2c3c1839d01ce 0xc4c3a386ed066a 0xd43bb83ff019e 0x215411e80090f36) (w 0x9143d1823f0482 0x39e3d0871f0e0e 0x17c432f82270a99 0x34c098847d018e)))) (q (q (q (w 0x16442b6886904c2 0x39c1f085d30b9a 0x1e0c3838241047e 0x1bb419a871f0d96) (w 0xffc0678319063a 0x243cd80350eee 0xe7c1618768818f 0x1ccc27982d90896)) (q (w 0x112a073c44f0f2a 0x1e8c37087690586 0xd43bb844f01ce 0x243cd83350e3e) (w 0x1bb40c88795030e 0x278c4f485fa81cf 0x1b8443e87a30cfa 0x72c03281990ed2))) (q (q (w 0x105c3c7816f02ce 0x6443ca80e708fa 0x1bb419a871f0d96 0x1d1c18e83090f42) (w 0xd43bb80cf0626 0x59e1ce80090f36 0xfc04d801f0d89 0x8e411a88071106)) (q (w 0x237c365873302ce 0x1f2c19a80350eee 0x163443485870af2 0x243cd871f1506) (w 0x7c4f241678dda 0x220c550803f0136 0xfe11c8235100e 0xd641cf88dd0ed1))))) (q (q (q (q (w 0x11f420f85df04ea 0xfc0c880e70f2a 0x1ccc3c18167029a 0x1d1c18c831d0d96) (w 0x237c1ce80cf0626 0x1f2c19a80350eee 0x163443485870af2 0x243cd871f1506)) (q (w 0x62401f40cf8dda 0x1b2c39980cf0296 0x161c2bc87cb066a 0x243cd871f1506) (w 0xffc06387070dda 0x24270809e8013 0x9844b7825e8013 0x2424d403f8b22))) (q (q (w 0x32c04981068013 0x1f040044093817a 0x2601a87770e3e 0x143201ac3d315a5) (w 0x1dc47e40c7847a 0xf9441f82fa819f 0x97c063834a81cf 0x174c2e6859110d2)) (q (w 0x31e18981d907ca 0x52e150829b11d1 0x19320a6c03f0bfd 0xcbc01c41678232) (w 0x1dcc53f869482ef 0x283c02641a58c6a 0x9f449889528357 0x11ea0fcc885111e)))) (q (q (q (w 0x806026828f0fe2 0x121a103c11b0595 0x11ac4f342258676 0x3944c087e684b3) (w 0x9d616f892c84e3 0x25b214ac45d07b1 0x11fa16cc44705ba 0x46c47841df83be)) (q (w 0xcde1ba8106866b 0x19921acc3a307c1 0x88421643d9855a 0x107639c842e880f) (w 0x1e3a107c20f0425 0xae44f54213852e 0x107e1938303060a 0x9ec13c84910641))) (q (q (w 0xc7c1f1442d8782 0x10de16f82fe885f 0x174c2b68a030395 0x1f9438944b587c6) (w 0x6a4102887e898f 0x24c06581730036 0x6e08580cd04c2 0xc0c182829b1185)) (q (w 0xe5452683968127 0x5ce08a86848197 0x1c4a00dc01b04b9 0x6a637d84c711e6) (w 0x8163b380e50e09 0x7e2263c1d9038d 0x147c1a541f988be 0x135614289ee8697)))))) (q (q (q (q (q (w 0x223c41786bd0bf1 0x20c12f450d8656 0x147e1618b088107 0xa521a5c34b1505) (w 0x2b32292cafb129e 0xc244384527839e 0x13c426288cc8a63 0x14e619388b6898b)) (q (w 0x2b8217ec07705f9 0x284c0f44557918a 0x2a444ac41bb8376 0x97c409822883d3) (w 0x169e0ec88b88b17 0x232a2efc4db0011 0x93c31c45e19322 0x2d22f9c7190d32))) (q (q (w 0xf622fdc773055a 0x6943af43d98746 0x1cf406d8674834b 0x1bf43af87730ef6) (w 0xcdc36640db899a 0xcde2dd87b501ae 0x13ec19b804710d5 0x177c2c385890c36)) (q (w 0xdec11246118756 0x13ec2108695089e 0x1a6412686110aba 0xcdc30d86a10d16) (w 0x135c26e85870b12 0x2b6c23a42258756 0x265c34e8421156a 0x97c0e785df008e)))) (q (q (q (w 0x153c4cb86c6808f 0x12c425b8ab50c02 0x13ec0d6836107fa 0x3dc07a89770406) (w 0x35c19b853b0c32 0x13cc26b84db008e 0x97c0b882210756 0x250a023c901049a)) (q (w 0x80c0e8861186c2 0x186401080f512ee 0x1b3c06b83370a76 0x136c02386a10f0a) (w 0x97c0b883ab09ae 0x1842023c901049a 0x25dc10184fb035a 0x14ec30c80f701ea))) (q (q (w 0x1a643be80d7066e 0x97c0b880470d7e 0x137426d824d1202 0x1bca023c3ab09ae) (w 0x2740c382ab00ae 0xdc0664057907a 0x2ad4110864d0182 0x15c38d84510e3a)) (q (w 0x12dc30186010a9e 0xd84104844f0962 0x13ec27c81ad05b6 0x1c841d580f701ea) (w 0x35c38b870d0d5a 0xdc12386f2806f 0xcdc299853b0c32 0x894023868b0e32))))) (q (q (q (q (w 0x135c26e84db0bbe 0xd940288100806f 0x23e41538369069e 0x1f5c313404787de) (w 0x2bc0528a250202 0xe141a2835304e2 0xe3202bc2ab0d16 0x14842e0810706ea)) (q (w 0x12bc0f6823b0afe 0x39402384bb00ae 0x6cc0d880210de6 0x165c155868b030e) (w 0xfbc4a2893d0a2a 0x1c641c284d70e42 0x8202bc5df09ba 0x1f24387827f019e))) (q (q (w 0x39413e84270fae 0x6fc02386f30976 0x15c2248a150382 0x251428a85970556) (w 0xe142ef83ef127a 0x1c6434584d70e42 0xe8c0fb405789ba 0x3940b48108814b)) (q (w 0x19c2f0862a815f 0x137426b8721015e 0x29438a86d909b6 0x1a2c02b86f30e36) (w 0xe202bc0370cd6 0xc5c17d40cd958e 0x11f414b80d2819f 0x65c22885a701a7)))) (q (q (q (w 0x15642b081610002 0x9240b5854b0a9a 0x1f6c541852d10ba 0x161c2a2886903b2) (w 0x41a000c10b0f6a 0x53c0c980df0186 0x97c124824b1552 0x35e2c8856d065a)) (q (w 0x169c23e818b0425 0x35c2f785ff087a 0x76422884d709ba 0x102c0de8a5881af) (w 0x87a06fca6502c6 0x7c44ad80f59316 0x3d625380f481ef 0x7ac03f85dd0201))) (q (q (w 0x29c1bf85e11246 0x9f406480110142 0x104c017874d0536 0x104a017c4ad0976) (w 0x10a401781f514ae 0x87c25184f08143 0x10a407a80a102d7 0x299407b82570a7e)) (q (w 0x178437e40a181be 0x8f412788010c52 0x12b425884eb005e 0x2ec34483851316) (w 0x1c042ef8021043e 0xbe26b870909ba 0x1942b783df1209 0x17fc2fb803f0c42))))))) (q (q (q (q (q (q (w 0x105c20481d908fa 0x114410d816b0042 0xbc2518ab50e0a 0x135c38486a90d12) (w 0x1c0c1f486ff0dea 0x137438085df07de 0x6c020843c805f 0xcb429a86210216)) (q (w 0xf842e985c90b22 0x1bfc37a86a90746 0x1ebc31440418c96 0x1bf411080210bc2) (w 0x29d411084510082 0x177c1f78703005e 0x1a2426b870907d2 0x137438080370cd2))) (q (q (w 0x14d400d40bb80ae 0x174c0718591065a 0x1bf41d183e3136e 0x1aa401c80cd0612) (w 0x6e32586ff0dea 0x29d400d80bb0e09 0x1a2402b802f0442 0x19a426b87090142)) (q (w 0x13cc26e8701006e 0x85c00dc5df070a 0x88c11380d6805f 0x1bd4354864b0082) (w 0x75437e84510dfe 0x403380730c52 0x135c38486a909ba 0x1a2453a80210dfe)))) (q (q (q (w 0x177c1f7870307d2 0x17ba020c4dd0e02 0x1bdc2b78949007e 0x1bfc37a86a90d12) (w 0x1c0c1f4804103b2 0x137438085df07de 0x286401f40418042 0x101444781cf0ba6)) (q (w 0x1bf425d89090f9a 0xe40668ab50612 0x8401780410e0a 0x2840d0801b0816) (w 0x15c27983850bbe 0xdc33484dd0e02 0x135c38486a90d12 0x2ad200dc6ff0dea))) (q (q (w 0x112017c22f097a 0xccc37e862903ae 0xbc5138039019a 0x10648e802113c2) (w 0x11fc381844f0891 0xf842e6886902be 0xde40828816808b 0x11418c831d0b2a)) (q (w 0x4c4039806d030e 0x15b401f85b504c2 0x174c2e482490b22 0x1aa41d183e111be) (w 0x103c13f86ff0dea 0x104382802103b2 0x137438084d70e12 0x19c00040458bbe))))) (q (q (q (q (w 0x1bf40ea8a750c52 0x1bfc3548689008a 0x135c38480410e0a 0x137438080210bbe) (w 0x1bdc02c864a808b 0x1bfc37a86a90d12 0x24f40d08a2680b3 0x1c140108059008a)) (q (w 0x251426e87010082 0x1162ef84d70e12 0x7642b7814d08f9 0x1bfc37a86a90d12) (w 0x7541ac86fc80b3 0xfc40480670c52 0x1aa423e85ff0bfa 0x1bfc37a84d70e12))) (q (q (w 0x11a050c70503b2 0x6cc0d8827d0976 0x1c0c2cb84490576 0x82023c44f08a2) (w 0x1c1434480470142 0x289c21384170082 0x137438080450852 0xe1426b8709128a)) (q (w 0xaac2cb40478bbe 0x16bc1bb870305fa 0x16401f800108a2 0x1bdc01081d90ade) (w 0x10a451381a1008e 0x1c144a28045082e 0x1bd437f801b0082 0x19a434486a90e12)))) (q (q (q (w 0x135c26e85df0e02 0xad2000c057006e 0x13dc21c83790502 0xe9c1d484b70b3a) (w 0x1c1a488ed071a 0x14741f685a50c0a 0x277c49281710346 0x186c2db858713b6)) (q (w 0x15042a187b51082 0x135c26d80c111e2 0x8e432d824501ca 0x3943be872d0d7e) (w 0x1e26e8719048a 0x8b40f785710aed 0x277c061817103f6 0x161c3de88f113b6))) (q (q (w 0x1c2bf85790a42 0x1c6407284d709b6 0x23c432d400789ba 0x1c11b857f0a42) (w 0x137438c824501ca 0x16f43c884dd0d32 0xb74182400789ba 0x125c114401b860e)) (q (w 0x210430d823711da 0x1f9c07285411036 0x22bc34740418746 0x11e1e28562808b) (w 0x212a02bc07d1141 0x7642a84059856e 0x2ee25c84a88143 0x235206bc27b0795)))))) (q (q (q (q (q (w 0x1f3c3e140df909e 0x3de13c853881eb 0xd7202cc00b00b1 0xcbc4b5410587fa) (w 0x4fe072813e829b 0x20e03381d70105 0xfc20afc1d70bc5 0x21e4181416b8852)) (q (w 0x127c529418b8f62 0x3940794193871a 0x3ce178875f14e2 0xed41cc88150cd1) (w 0x17ca0d0c385073a 0x18d20d1c65b0182 0x1c38040f381e6 0x24cc3f441ad89ba))) (q (q (w 0x141c24341b1848a 0x285422f82d9091a 0x3ee07d80fc8367 0x1e643b685a10e15) (w 0x290207ec74b0d46 0x1d4408441bd81ca 0xab413841ef94da 0x1a8c3b6870b0f32)) (q (w 0x3cc37e42038e96 0x3ce34a873d0ee6 0x185a104c2a90ed9 0x20ec56b894d037e) (w 0x89642287208427 0x1cf2114c1b30561 0x8b634a875f0bf6 0x11a420282990681)))) (q (q (q (w 0x1062123c489091e 0x2532127ca191522 0xfa0dfcad7037e 0x1dc05f81090672) (w 0x174c124832d0df2 0x192c1d1835909ca 0x1bdc35486f50dfe 0x2a2434a40bf8df6)) (q (w 0x1a7403b87448493 0x19a4126870a84e3 0x13044d7424d90a2 0xaa612288e28533) (w 0x1132149c29311d1 0x1b9215ac44705a6 0x231433342b7858a 0xc4c38742d386d6))) (q (q (w 0x21b451d42d98e3a 0xc4c38242db88ca 0xcde0fd851c85bb 0x1304105893f0959) (w 0x2964472827c8417 0x2a72105c20b0c2e 0xce61f083e5061e 0x1c3a1a0ca6b0ea1)) (q (w 0x1d0a1a4c66f0486 0x45433d435d8322 0xc5c0ef41158d3a 0xd860ec847e83bf) (w 0x241a022c0450e1d 0x7e21b2ca4b05ce 0x223c01241f984f6 0xfbc445402584fa))))) (q (q (q (q (w 0x90c3fc817286eb 0xe9e1ea8af882e7 0x1ffa0d9c99f0365 0x2b5a1d4c2610fea) (w 0x9564c681bf04aa 0x52e248814b04f9 0x1c621d5c8910471 0xf2e38883c589ba)) (q (w 0xa6014802b145e 0x1aba1eac3bf0221 0x1c641f788950132 0xa6388802909ba) (w 0xac21eac3d50b01 0xa92158c45d10ae 0x232a1efc4b91196 0x15d422643bb8776))) (q (q (w 0x59c31543fd888e 0x24e409b41679242 0x11044238480826f 0x159c3e5889f0bee) (w 0x1eac03381910fde 0x105c31586f30042 0x10541f48a2f0e36 0x108438e828b02ca)) (q (w 0x1c8426e87190dce 0x6541f2444789ae 0x64438a85810882 0x8418483310556) (w 0xfa455683070de6 0x1f41458165082a 0x28bc38d868b088e 0x137438c81650516)))) (q (q (q (w 0x65635787111072 0xd3426883c70f71 0xe3213cc279128e 0x19c01f438d81ca) (w 0x1afc3be844783ae 0x1a82224c6390e5a 0x1a92226c6610236 0xb9413a44658576)) (q (w 0x1c04454879084eb 0x1374396877d0ee2 0x11f601d878d0eaa 0x1a7410283350cb9) (w 0x124655988f0890f 0x1a744928ae711e1 0x1cc43c086c70e0a 0x108437344978cba))) (q (q (w 0x1cdc248890a893f 0x1e1c36986a30cc6 0xdfa248c9db047e 0x12de2ab8865115a) (w 0x127c25b849110e9 0x74c0e8823d092e 0x1f6c130825d039e 0x2c00681950032)) (q (w 0x1bba248c0210076 0x76437384170a62 0x2c0068195092f 0x21a453044b78042) (w 0xe742a284170a0a 0x7dc3de84b914de 0x13462ef85bd000e 0xa8e537842d0545))))))))) (q (q (q (q (q (q (q (q (w 0x9e412283270be5 0xa8c23e87910332 0x11e40ec84b709a2 0x177c005800d032a) (w 0x3041ee802109ba 0x8f456b42a38076 0x14840b4839d038a 0x84243858103ee)) (q (w 0x2c00681950eea 0x1e4c38284dd09b6 0x177c0b2828b145e 0x127c10287670076) (w 0x7ac18d82fe82d3 0x12e40b480d712f2 0xa2c517849f084e 0x1b9c01d85df02ca))) (q (q (w 0x22c4031802082d3 0xc8c00d8aad00ca 0x9143c988cb0516 0x1dd42c080a480c7) (w 0x8140b4879f00c6 0x28bc005800d032a 0xec2ef81650516 0x1a7424f87670e0a)) (q (w 0x12ec2564063893e 0x86c00d827d069a 0x1b9c213828b004e 0x1dd44eb865c82d3) (w 0x1eec36041c58d3a 0x8f40e281d9096e 0x22c04480d10386 0x23144338581072e)))) (q (q (q (w 0x3c21684711196 0xc2413e834d12b6 0x6c01981950076 0x10a4213800d10e2) (w 0x28bc0cf80210dce 0x127c005828b02ca 0x23d431a400f82d2 0xce37e86950ef6)) (q (w 0x18dc31688a90c85 0x22609686290c76 0x224382855108b1 0x16041cb80d10066) (w 0x7b421688cb06d6 0x9f41a684bb095a 0x183c0e240339522 0x129c2c0821f0442))) (q (q (w 0xe54184832301a2 0x9d415c892d0732 0x2a440ca803b0066 0x5a4007806500fa) (w 0x1834006800b0042 0x28bc20b849f084e 0x3e373828b02ca 0x3e00785df0075)) (q (w 0x1341a1807d060d 0x2c1bf827b059e 0x3c37384270516 0x24142954033893e) (w 0x161c36e87b50c42 0x8f412f888300c6 0x2dc45881bf0202 0x87c01081f10c2e))))) (q (q (q (q (w 0x65430683e90852 0x9d41bd800f01de 0x60c4268135021e 0x2ab4006800b093e) (w 0xb8c155887100ca 0xcc46586d7125a 0x1b9c1458165145e 0xcc36b8871004e)) (q (w 0x177c1458165145e 0x6b401d400f8076 0x230c1f3810f0067 0x7ac496800f06fa) (w 0x1852031c4bb0972 0x18c007837d12aa 0x18e1bd800d06a6 0x18c044c00f0935))) (q (q (w 0x47c2cf815e80c7 0x214c407408b89ba 0x644045863903aa 0x29443aa87010042) (w 0xb0c045c03b09ba 0x654031800f125a 0x9e205bc00b001a 0x22c14989550056)) (q (w 0x3c05b83290bbe 0xec005800d032a 0x10c44b9402b80c6 0x9c0f287d9043e) (w 0x228402b81bb122a 0x9f401282870856 0x1b24015800d1362 0x3c49682c307e2)))) (q (q (q (w 0x15e0138886804b 0x941f889c50111 0x96007892d0586 0xdfc13d89cd0401) (w 0x1604012803305a2 0x1dc2012c02b001e 0xcb4248406389ba 0xac2c085d30b22)) (q (w 0xc24007806307ca 0xac2c0803b004a 0x120c4a687908117 0x18e415284f10a02) (w 0x21d42ef84dd0976 0x18c1f285d30b22 0x1604447808b0442 0xccc0ca803b0042))) (q (q (w 0x3400580250612 0x1a62012c02b001e 0x1f4c1f285d30892 0xea031c00f004a) (w 0x18e031808b89ba 0x11f41ac81990b79 0xc241ce81bf0f22 0x29e440483e507c2)) (q (w 0xec3ed84dd0b1e 0x3c012802b0f1a 0x8c4117806300fa 0x1a62044c2210112) (w 0x137432d87010546 0x94007878d0076 0x96031808900fa 0x18e3b884dd0e9d)))))) (q (q (q (q (q (w 0x3c010802b004a 0x1604005800d032a 0x764377400d8056 0xb1c025844a801f) (w 0x1740258054804b 0xae03d88bb057a 0x1763758a591415 0x2afc15d84610335)) (q (w 0x22a4357407d864a 0x181c2e38585002e 0x113439040898daa 0x3be40e8528816f) (w 0x95a096c1810dd1 0x914331415f851a 0x606517800882d3 0x60e1cf83a11065))) (q (q (w 0x6aa0ccc82d0011 0x5ac05d419f877a 0x23ec294416b94de 0x44e03380d50226) (w 0x220d5c32f0605 0x23ac00441ad895e 0x70e4da80088377 0x67a0e2c5c50011)) (q (w 0x244c312419f879e 0x4ac08f86468403 0x130c47c412b8402 0x914020420192be) (w 0x1ec00585128437 0x22005c741058a 0xfbc4a24257907a 0x7c60f8800884eb)))) (q (q (q (w 0x2213cc4bd0011 0x12ac00442878982 0xa4e25480088517 0x22151c4ad0011) (w 0x124c1fa42a587de 0xb3e2518008857b 0x22171c4a10011 0x12fc004431b8972)) (q (w 0xca61a680088647 0xd5a1a1c34f0011 0xd44004434d8926 0xd4625d8008869f) (w 0x20e20fac1f50011 0x124c2aa43578926 0xfbe24983f2879f 0x221f9c94d0011))) (q (q (w 0x25c400443f592b6 0x35e06b80088853 0x22216c95f0011 0x239400444318f92) (w 0x27604e80088893 0x221aac49306a9 0x24a400442a7854e 0x116649c8008889b)) (q (w 0x22230c5cb0011 0x124c26541dd83ba 0x120e41d800888e3 0x22175c2eb0011) (w 0xb0400444879192 0x55e24981568583 0x22248ca3b0011 0x27cc004449f94de))))) (q (q (q (q (w 0x128e56b80088943 0x220dcc1b90011 0x2634004425b84b6 0x12a64a28008894f) (w 0x22255cac50011 0x124c04f44ad9032 0x126e249849a813f 0x22257c4930dc5)) (q (w 0x10cc00444b791f2 0x26604c80088867 0x2225cc88b0011 0x14fc00444bb91b6) (w 0xb5e16b8008897b 0x2205dc0bb0011 0xbc00442918522 0x11e2498046805f))) (q (q (w 0x22249c99d0011 0xb6c00441bf837e 0x12fe343800885b7 0x2214cc2990011) (w 0x82c00442138426 0x6c60d880088417 0x221d3c3a70011 0xdd400443df87be)) (q (w 0x4de09b800886eb 0x22014c0290011 0x95400444c191b2 0x5ae0b5800884ab) (w 0x22100c2010011 0x1f84382400984ea 0x64e156819284eb 0x142c28484690991)))) (q (q (q (w 0x132630d84fa8987 0xd52069c0d308fd 0xaa21aac39506c6 0x140a1b1c1cf089e) (w 0x11ac0df8491036e 0x11fe4c98988836f 0xbd214dc29b13fd 0x128217aca8303b2)) (q (w 0x4a250c45d1372 0x4e118822f14ca 0x8be12688c10e45 0xc02265c39d1489) (w 0x1c02268c07b064e 0x343d944e589b2 0x239a064c0ab0192 0xd4c1a6827b0302))) (q (q (w 0x23dc194827c869b 0x224c02b801b057a 0x9c1a68027082a 0x2ac06484150292) (w 0x20d200dc61d005a 0x22c412f40279052 0x2ac52b801a805b 0x15e26b87208037)) (q (w 0x326117824d0de5 0xe22117c7bf0e41 0xde21a6c4cd0682 0x9fe13f83e51062) (w 0x6ca1c4c38f1461 0xb144a541b3925e 0x174c223871a871f 0x1cbc1cc839d085e))))))) (q (q (q (q (q (q (w 0x486090877f0d86 0x14642ad840302c1 0x4ec011809502da 0x42c08480850902) (w 0xcb429788690396 0x23842e985cd0ada 0x2024470402383b6 0x1fbc37a40858ad6)) (q (w 0x76c0118085012b 0x11040c886f48047 0x9a41328567113e 0x24bc09b4085812a) (w 0x9941c64095854a 0x267c09b416d84ce 0x4bc32741db854a 0xe361528b0a825f))) (q (q (w 0x1eb4189812912c9 0xef41e4872b0cda 0x4a61328263073a 0xd4420ac4d70e69) (w 0x16140b289b304fa 0x1c9c25b88bf01be 0x1a9206fc2a50132 0x5944d9827d057e)) (q (w 0x10be15280990b0a 0xa9406f8329135a 0xad4254841481bf 0x26cc21781630592) (w 0xa9406f88bd0772 0x21dc48240df8e4e 0x270439b824d0e62 0xe7445e83bd077e)))) (q (q (q (w 0x1cbc386826904ca 0x11441f98736882b 0x131c00285e5089e 0x64422085ef0ada) (w 0x9a413281d90dea 0x1c34137826b04da 0x1639a872f0db6 0x247411882e309e1)) (q (w 0xbc498805d1306 0x1cc4066833b0842 0x1cd4465837b000a 0xffc06f841509ae) (w 0x137439340058e4e 0x193a002c0050e5a 0x147c0a240df8182 0xa9416184ad0132))) (q (q (w 0x16440978996828b 0x99412289050bde 0x4be398870d04d2 0x3dc13d83c10641) (w 0x194033862d083e 0x1a3436d81d9010a 0x514397812f0e6e 0x1c34392800d0dea)) (q (w 0x135c39a80050e56 0x1c9c39884dd0e5a 0x113c09483f2810b 0x9a4482843b0e6e) (w 0x1eb42d4889f0e1a 0x98c13280050e56 0x4a61948492800b 0x16140b289b304fa))))) (q (q (q (q (w 0x12a415a82bf0592 0x1cbc1528099127a 0x1cd43968085000a 0x1cc439384d709ba) (w 0x2164778108800b 0x16dc13380df06f1 0x1bd40c884410bd2 0x137439681db0e5e)) (q (w 0x1b6c13480050e4e 0x16346826504c6 0x96c44b84ff15f5 0x5b206fc2a5123a) (w 0x1bd434681910bd6 0x14394826904ca 0x9f40fa8448825f 0xad416382bb0b0a))) (q (q (w 0xa9425487d7127a 0x1cb436d812f0e5e 0x135c39a800d09ba 0x1b6a097c7250e4e) (w 0x5b42df85ab05fa 0x4bc37a80050e52 0x16346826504c6 0x1c9a097c2430fa1)) (q (w 0x2162002c00509b6 0x8842c086570182 0xd0c24941458d2a 0x96e50a813682db) (w 0x9dc0ee4263854a 0x129c224817b086a 0x27415a81f10952 0x5f4152826300a6)))) (q (q (q (w 0x1bc20bdc1810862 0x13ac145417d854a 0xbaa0f8c2a50432 0x53410c80df0512) (w 0x60415281f102fa 0xa9412d817b0862 0x50c1638486829b 0x54c4e584350062)) (q (w 0x4da018c2a508ee 0x9dc40f417b88c6 0x5340bd842912da 0xa142c9417d854a) (w 0x142c4bd81ac83e3 0x14c0f881c302fa 0xa940bd8429013a 0x121a029c263029a))) (q (q (w 0x207c149842d09d6 0x5ee029814d054a 0xa940f8896d04ee 0xa94226809d029a) (w 0x5ee22c817a813b 0x115c25580110335 0x77434082a702f2 0xa9413b89b3053a)) (q (w 0x6d42228053029a 0x14e22c8263013a 0x9f4173888908c9 0x274029817b054a) (w 0x38c084405388b2 0x2f452f406f80de 0x204083409d800a 0x2f63e281088103)))))) (q (q (q (q (q (w 0x38e1cc89a701d9 0x1a2a076c8fb020d 0x4ac326862b0232 0x3b607280ec8233) (w 0x4da095c44d05ad 0x1e7a0a6c2a51232 0xac4410417b8372 0x80414384b682fb)) (q (w 0x5f60be82288337 0x11020dac3271055 0xc1c13841b98aa2 0x14a420682ab00ca) (w 0x226c290821f0882 0x5cc2be857f0442 0x1e4c2a883e90472 0x29c06883750972))) (q (q (w 0x19ec382869d015a 0x3a438e811504ea 0x136c3ab40a78042 0x29e3c680a7015b) (w 0x9141d585510041 0xe74258831b0f3e 0xe5c1518649054a 0x29c1a781f50132)) (q (w 0x456056871d0e0a 0x186431081b90041 0xe6c1ce82ab09f2 0x1e4c25883e908c2) (w 0x9143c68099054a 0x7d4151831b0f3e 0x1c740538649069e 0x5c423640a78e0a)))) (q (q (q (w 0x1644291825f04ba 0x6e60e7888282e7 0x45450e80ad014d 0x28e43c940a78f1a) (w 0xdb415141158e8a 0x7d41f381eb0686 0x8ac06080808387 0x1e7c3ce8757048a)) (q (w 0x46c0e183d307a2 0x1a7410287050e3a 0x1784324411b814e 0x14c18481148387) (w 0x1d9c324878d15d2 0x1a44ae85450b56 0x1d1410281c30c7a 0x1c7434e80a70236))) (q (q (w 0x20c01040698cba 0x22c403380bc822b 0x88410280bd8042 0x1c74087869d014e) (w 0x46e03481330c7a 0x19743ce822b0179 0x29c34e82050c7a 0x8f4122817a817b)) (q (w 0x1c1410280bd022a 0x1c74087869d014e 0x46c03481330c7a 0x69c5294069815a) (w 0x1bc04e40bd855a 0xfb4097409d820e 0x63440d82270446 0x3040ac85410102))))) (q (q (q (q (w 0x1c1413a875701ea 0x1c743c680530f26 0x1e04048865d0f9e 0x1a7403483eb0cf6) (w 0x127a034c0ad014e 0x292056c4830816 0x2b421940f58246 0x41e53280ad843e)) (q (w 0x7140df84830156 0xd641ce879f0c92 0xcd43da85c907c2 0x1c74091865d0eae) (w 0x1a74053876703ea 0x146a034c0690eea 0x142cc40ab800a 0x46e002859a822b))) (q (q (w 0x14420bdc0050b39 0x14301418d800a 0x70e00283b6834f 0x13ba0eec00509d1) (w 0x1454d41f1800a 0x88e00288a88403 0xfa113c00515ed 0x1419c403f800a)) (q (w 0x8ae00284468453 0x2b52002c0050305 0x1c01d406180c2 0x18f419388ba800f) (w 0x1c7434e82750106 0x1e220c1c02101a2 0x1e2c4298639024e 0x1c6433b800b145a)))) (q (q (q (w 0x3ac06882f10e02 0x1eea005c0210092 0x202401383f307ca 0x1b042c3858f0af2) (w 0xec26b80211506 0x8f4285824c824f 0x19c0114127824e 0x18ac38d868b0e2a)) (q (w 0x7ac54881270047 0xc0c0c5841f0612 0xf426e800b095a 0x13c068803b058a) (w 0x4440c183910092 0x2e010832901d6 0x124005888f0605 0x20a005c329058a))) (q (q (w 0x20dc318883501aa 0x49e010804f8bda 0x1bcc33581910225 0x49c315871b0d16) (w 0xa1415b81110192 0xe6425688270a7a 0x834447804b111a 0xb14010839b0652)) (q (w 0x20c26e86388097 0x19c443a80d50486 0x4441e28a510076 0x49e01081138076) (w 0xca4025888f08f5 0x8a025c2c50736 0x1ec014862b063e 0xf438a86d91402)))))))) (q (q (q (q (q (q (w 0x8e025871d058a 0x60e26b837d0e41 0xb1401d8399117a 0x1c5408e8022841b) (w 0x672011c68b041a 0xa7c02a808d035e 0xc9c0da84d100b6 0x280202ac2c500f6)) (q (w 0xc2425a408d858a 0x47623e828505fe 0x1eec37e82a90ef5 0x52c4588021023a) (w 0xf2402a808d00ca 0x8c1ea804b073a 0xb141cc839b0652 0x231417f405584ee))) (q (q (w 0x23403d8127050a 0x156162839900aa 0x7f431d81210ee5 0x154436e87cb024a) (w 0x22c401688830b0e 0xe641ce806500f6 0x945008021058a 0xadc13e80c905d2)) (q (w 0x12c02a82c1011e 0xe6c194802307aa 0x162011c2c50732 0x23403d8127050a) (w 0x8c1df81eb117a 0xb141cd83990652 0x18ec041871a8047 0x2314181402d8d36)))) (q (q (q (w 0x3ac024800b0196 0x2e16280110046 0x1a52011c4db0075 0x12638a86350106) (w 0x1d72005c0230015 0x2c0a4800b155e 0x174c3e6404b934e 0x82435a88fc80ab)) (q (w 0x1ee0eb809680b3 0xc9422f802500f9 0x100407881ca804b 0x1f63ad84810806) (w 0x1bdc34482070c95 0x8d40218236811b 0x23e467871a8087 0x15b41108261038e))) (q (q (w 0x100c2e984f10b22 0x25e37783e5082e 0x1fda065c3830295 0xf5c26140f18b92) (w 0x78c237411d84a2 0x49e49380208243 0xa8a0cec31712fd 0x118c1f941af86a2)) (q (w 0x71e124822c836b 0x1724492851d0451 0x1ed40e881d30b0e 0x30403b82cb1006) (w 0xa940be41d7848a 0x80c1b9805883d7 0x1b1c3c081d680b3 0x80e06088050e0a))))) (q (q (q (q (w 0x1d7a104c0a50001 0x245c3bd420d8f8e 0x29c303420d841a 0x1d9425281f6814f) (w 0x4f409d81cc845b 0x19fc1d281f6846b 0x135c2a387090ed6 0xddc073424d8076)) (q (w 0x73405081ca81cf 0xe9447789108143 0x1dac3bc87090cfe 0x23ba0e5c4b309a6) (w 0x4fc33c8773074a 0x150444f881b083a 0x12cc0f785450ad2 0xaac0cd82b4827f))) (q (q (w 0xd341c58345123a 0x4fc15281eb099a 0x2104010834107fe 0x4fe25981ef0a82) (w 0xecc08d812704bd 0xebc121812f03f6 0x19cc0d488ef123e 0x1d843af86fb0e26)) (q (w 0x161c2e48235027e 0x15143da881b0ad2 0x8403b81ef0a82 0x46e0e584b305e2) (w 0x792093c21b0f49 0x293c03c847102aa 0x1e622e81570a4a 0x94c12f85271445)))) (q (q (q (w 0x1e603c823d04a2 0x1e5c2338193099d 0x4be010870901ca 0x161c0978079024d) (w 0x1ed440d8841113e 0x8403b815d0a82 0x1dac3bc82250e12 0x1e608d84d3079e)) (q (w 0x1e5c08dc4d70075 0x7ac41a81278b42 0x8403c82f107fe 0x1c2405f870a825f) (w 0x1e9205fc6fd0de6 0x151c08d87210362 0x4bc03b82f1017e 0x89203cc0790042))) (q (q (w 0x1e603c803b09ae 0x142c244823d0371 0x1e603c85da817f 0xffc41a81270041) (w 0x49e03c809f00a6 0xcfc1f383d311fd 0x49c08781670222 0x176c03c809f00a6)) (q (w 0x96414c8a5880f3 0x4be03c857a824f 0xa5209fc42505ed 0x37c152832b0d62) (w 0x55621b804c81bf 0xa140abc3d70499 0x12f20c9c19f02aa 0x1ea4246889d03c2)))))) (q (q (q (q (q (w 0x13609f804d08d2 0x90c076c58301d9 0xec26b85ed08ce 0x27c097883501be) (w 0x27c40c8802c8337 0x73c13e83a7047a 0x12f406c846f0f52 0xa140cd811d04b2)) (q (w 0x840728193009a 0x27c09780df106a 0x8f40418630805b 0x223c19181570a12) (w 0xb4197832b0666 0x4bc41a802101ca 0xb601d8057013e 0x3b2026c4d70f2d))) (q (q (w 0x15c0c88613048a 0x20d401d8021009a 0x27c016812f012a 0x7cc2a3402d8bb6) (w 0xccc0878123012a 0xb4022809f02ce 0xb601d805700f2 0x265a01ac1330069)) (q (w 0xc4c49b40458b86 0xec49580e6809b 0x116c010404d809a 0x61c227825680f3) (w 0x90411f813101a6 0x15a42c389970fb6 0xffc2a287b510d2 0x160c01d40d383b2)))) (q (q (q (w 0x1de401080d3045e 0x192441a87850d9e 0x36608d802d013e 0x76406fc1310fb5) (w 0x90411f802108ce 0x1ed42b48587132e 0x1b3c3c283ff0a8a 0xc7420d800e81db)) (q (w 0x8fc0028517023b 0x1b44f8818d0482 0x119c0fb80c303b2 0x1fa400e803b0042) (w 0x1b3c3bc80ed045e 0x192441a80e50f0a 0x1608d80d9005a 0x19fc01a80790c81))) (q (q (w 0x8f412282430f4a 0x161c2bc8828803b 0x1e5c00e8035932e 0x192441a811b01ca) (w 0x27c016800500a6 0x46c39040058bb6 0x2da002c005003b 0x16002803b09ae)) (q (w 0x1fda016c2ab0341 0x1203cc58f1012 0x288205bc09f03b6 0xff401f82ab0b5e) (w 0x1b3c3ce831303b2 0x8408d80770f0a 0x151c05b809f054a 0x143446840c38af6))))) (q (q (q (q (w 0x36600582c308ba 0x7406180cb0009 0x3e41c4842c8187 0x27b2065c2a50772) (w 0x26cc4e5803102a6 0x54415f81650302 0xc615280990d4a 0x2dc0a680cb135a)) (q (w 0xa9400280c30132 0x208c48740b7813e 0x160405b40c3917a 0x43c57f81668197) (w 0x3b40a6803081db 0x32c08883bf1332 0xc604f8005016e 0x1c2406a82430069))) (q (q (w 0x3c43e581c8806b 0x1e74233807703b2 0x2de01087490ef2 0x90c294881d004d) (w 0x17ba065c70901aa 0x113c0e7843d007e 0x109409f80bf048e 0x19fc1e484bb024e)) (q (w 0x8423380770196 0x1d243cb86cf0f0a 0x17c17740bf87d2 0x108c1e384bb04fa) (w 0xc2422782ab0916 0x17bc1f289630882 0x73c0e881730ba6 0x32c44186310cfe)))) (q (w 0x842338077067a 0x1e1405f87a5048a 0x1d243cb87790e12 0xc404f822507d2) (w 0x96433f405f800a 0x1dc23f80cb105e 0x129c2d9802108d6 0xbf923a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,562999987039322144),(1,282281160255049905683988545575),(2,136354945777695),(3,1135033564564774944),(4,1121525515335147634),(5,14698537099),(6,16711803015),(7,34155991763773754454695968),(9,1121523314634203308),(10,1139534415481405600),(11,1053922586415644778),(13,14161666199),(14,2031680),(16,46),(17,115),(18,132506923425997),(19,11585672299648100302874),(20,1058466318552809536),(21,936862535705043083),(22,66193632914315987451994170),(23,1121528813870030962),(24,136355214319647),(25,138553901924384),(26,614088986073723592341146820637),(27,562999987039109149),(28,1121528813870252205),(29,86),(31,8782530966035846037480816169443342),(32,2535585955985303143781221217329166),(33,1414163272303001611),(34,279801954855770505552123396127),(35,1139531116141191283),(36,67705158993091014865190938),(37,8670960626971927199878),(38,279803768687289349704685715487),(39,74959156848812090708058144),(40,119860391796882),(41,1058472921126355058),(42,1945608370707243039),(43,16643711040),(44,41875428490876225870669466194554380302),(46,9187564043223227007144),(47,5030634338628391731905292954771487),(48,1121528813467205789),(49,15436873824),(52,1080944732324888602),(55,10551947481160811274251),(60,1445717609303105568),(61,11142189240628413808657),(62,34155954793723862473629710),(64,19647258430245742634549270),(65,19647258389713345988214801),(66,3579082699059637731342),(68,41875550224929795667250472380984057888),(69,103),(70,10552465399518220206127),(71,128647155802155),(73,121509995208846),(74,1085496718316396658),(75,41377170856138891892142692139224391712),(76,124259511984242),(78,8296213657101981575848109505986585),(79,2031731),(80,91282754871937933362118670),(81,66498742345067554189582476),(82,37782510941182860168790047),(83,1080984316354281584),(84,98416425255046),(85,1841990940500246534),(86,76473745650139080242151538),(87,2312459644815663473041492838440974),(90,24181431311140196295327758),(91,5030631863654896764279196796321823),(93,1139547610090717298),(94,7383693401798483610300884095459404),(95,23112760260770606507822937948776807314373581471775),(97,8523409193480704614602),(99,5132053810958133362690667242184736),(100,16912711741),(101,614088986073507401417024053262),(102,1121528813870391469),(103,12322933991431280402446),(105,3200476839797942652692399975916725381598822432),(107,9335133493865563725938),(108,1139543212648259791),(109,623992510225402357356692242479),(110,11585037196439035723823),(111,29233400312967616021780419998690572339975823835168),(113,990912328102019210),(115,29319661219454985995214862),(119,11621714496409299034126),(120,1855545175393820704),(121,579423646275164624718456815648),(122,37782510941182860571664415),(123,1040445326866129038),(125,76170444013849974603464852),(126,5111746641952664290868051273179168),(127,1013430326641533073),(130,57491484122092335728539755907505143818),(131,626472924366133000129159020658),(134,18136064199188363872485390),(136,1277985),(137,126454307356719),(138,1787984033285242952),(139,3579078221848289452046),(140,1179681),(141,121),(142,34155733401262083918864416),(144,1085494517749325969),(146,309519165923766780676683456544),(147,76473450443706896271777906),(148,1121520566727778418),(149,1139547610090782834),(150,127006882013353),(155,129208120082546),(160,194621209362531),(161,91819019944070),(162,67706671626119903663489038),(163,98416089710726),(164,124804368777350),(165,129207314800844),(167,14905419600110310195234),(168,9298240006262598221958),(170,8634071641874446803142),(172,26296350451642499535708185),(174,86441553765684210439553055),(175,9298280541963484111028),(176,1324114368224616454),(180,1134942844319391768),(181,76473745623131776531898482),(182,1121520566324584562),(185,8782565638935674197615564604915744),(186,15034114248),(187,9187564043226247192749),(189,1837523629186318408),(190,9335137998015014060238),(193,123708547719232),(194,1085494517279621265),(197,1067469673812541582),(199,1121528812594897041),(202,113809252499520),(203,10994736881380184383498),(204,1032479775902164654429017956383),(206,2292177231887023076820097089806350),(207,76473192207307015183794383),(209,69518547749549400670986271),(210,4746638510283860993235333023129632),(211,36272091640008665385730100),(213,1085491219147604110),(214,124258908258418),(215,1121513419297931378),(216,309519467786282299260091490318),(217,1085496717980836020),(218,9335174026811630264434),(219,9335174030110097776754),(221,70730462468694406227099762),(222,104576031409769848825667615),(223,1139547609687761010),(225,247617025508246573941046968348),(226,1139547609016713330),(227,4746638510286148389512017812389914),(234,1121520016166199441),(235,1393932703973586535873163824755349050378936345),(237,1085496718316494962),(238,15089702383366206349318),(239,13577312604387052888081),(243,14206428078128464511811598),(244,11142914397690499817514),(248,18943669410322057190275958781101072418),(250,12013690994),(251,29319845736439718850330655),(252,1121528814138679501),(254,1360215733547810830),(256,14942425704640249831496),(257,39879375414934597318735920192360275993),(258,1080983764852793371),(259,86441406191734919298015257),(260,4612122917624860639263),(261,76472675576862014193336434),(262,41875225666746941717083905890684502047),(263,136904768463029),(265,76473745587108476802629746),(273,2535581007247792759326507889188896),(274,136354475212833),(275,14942074387581001416719),(276,123323420671525002857275424),(277,1072086299564918101250582765585),(278,5111746641948974820441273131073567),(281,1121528814138876129),(282,166029410197518),(292,1008919572671488015),(295,594273483849566670856806195226),(298,9335174021863827538034),(312,1080977167783157775),(313,1835213),(314,131951865233469),(316,136905640812658),(319,60147638586036354021589014),(323,139104664068210),(325,134155586650226),(326,1121528813870096557),(327,15436669062),(328,76473745654662473360932978),(332,1139531664151781490),(333,15503794342),(337,134154512908402),(338,129208120270962),(339,1099002568523808882),(343,10551893420373096783894),(345,15052948530999511834634),(346,1058470170803470504),(350,15705333875),(357,86441406191725022686732313),(358,1053957225595887754),(359,134705409581170),(360,1139543211507310793),(361,132506722214088),(363,9335174021863693779058),(364,1080977166776803392),(365,9335174026810422042738),(366,1080917242319331386),(369,134705409843314),(374,9298244509318241714317),(377,9335151511563212128460),(378,34156139369243294849949728),(397,139104933027954),(403,116562259992721),(404,120410819158130),(406,3547423),(411,123616354661143794283773986),(414,23878683284360327426474001),(416,119857236664347),(417,117112149532786),(419,2434159055104830888741362848923682),(420,927827290380279867),(421,279807093454649707523289243680),(423,120410684416114),(424,136905641074802),(426,120960977551475),(427,942144),(428,1585335794821455904),(429,279807093454708262015361998880),(430,8634004010904221769771),(432,13577312604387119996975),(433,71635385522569407101362208),(434,1121528813870227632),(435,129208119345182),(440,11142761224169368928294),(451,9298244509318241714379),(454,1058472920723611762),(455,950373334452945035),(457,139104597410001),(468,11806925082214483296304),(477,136904298963163),(483,121510733349021),(485,1884224),(486,9298140877039728304144),(488,136904298963101),(492,37782879903088132489469969),(495,9335174019113974956146),(503,15436898419),(504,15705358563),(505,1139547610761887858),(506,136903292002418),(507,10552465437452847923232),(509,119857236893723),(514,132505379938449),(515,458071970269077539887304269856),(520,127008761061545),(524,14508844018487257410519054),(527,8523382166934332252302),(550,15168348274),(554,8043708243427744768027),(557,264946673867810079443064709137),(560,990912325082046578),(562,1058470171139219594),(563,136355146301483),(569,8855491110951476633678),(570,9298244509318241452204),(577,1139547610090455154),(578,1139547611097038878),(584,1139547610761625714),(586,1139514620849135674),(587,4685749168541647741544949134778400),(589,1884275),(590,9298244509318241558704),(591,1139547610493157490),(592,9335174030111171895410),(593,1139547609687883890),(594,9298212975316300472413),(596,136904365744242),(597,1017933374499733618),(599,126457662562382),(603,1099007517198532722),(605,8634067138824910782578),(607,9335173996571838972018),(608,9335106467318923386994),(610,9335174025161289031864),(611,11142342363015744405542),(612,1878069771338743868),(613,12987503185538090393632),(614,1135030266030686301),(616,7822351843439678726283),(618,1085494517682487497),(623,981870487184056384),(625,9335174030110903369933),(626,15435980858),(627,36574175444396339576037408),(630,1121531012893655225),(634,139104932864221),(638,32342160285471893740584991),(640,96718677547955175890878481),(660,10551803340134145040398),(661,86446830160536372779540512),(662,14508844018487257410486286),(667,1008923428546789520),(670,76171514199766513923891408),(676,37783101309046414865981457),(680,1080992560945946667),(681,1765477032278147158),(686,5050916748228279694518374927663136),(687,3219755),(690,2629935),(692,3481903),(694,3547439),(695,113253590360079),(697,128658296430698),(700,3383611),(701,16644685902),(704,1835041),(705,136345280569367),(709,309520072249192106574746091552),(712,3547457),(720,2312459644815663563120083462258719),(723,111225787599529898595065903),(725,3481935),(726,3514703),(728,9187564043226314293448),(733,3383643),(734,15436824666),(743,16913318012),(744,10588994084000791658528),(746,3219811),(747,8634058125027780444298),(752,136904298438801),(753,14508844018487257410486289),(755,2973999),(758,16644276252),(761,8486150848331855028246),(762,1035908187906162790),(764,1139544862318485724),(771,1080944184179867760),(772,1116972981198831736),(773,436892596644823057),(774,127008761307271),(777,16913465468),(779,98968060395688),(781,3416445),(782,1237131),(784,3383659),(792,16644177936),(804,16644964464),(809,940910601039015841510602686524),(824,15436316700),(832,1085495068646342832),(840,942110),(851,1013430323420307610),(853,80273610948666),(855,80273610948672),(857,927840490828922958),(858,1135026961186545691),(861,1008886590141939808),(864,34156139261156903793066016),(868,1035948324778795213),(878,1135035757279698987),(879,131956831314032),(883,127558852665479),(885,98967590600871),(888,1117024664487215302),(934,13826056343),(937,1288155947734974496),(966,16108011632),(985,2031846),(986,3383583),(987,2629919),(989,9298240005718076661856),(997,3383599),(998,1585320400517603359),(1002,1080943081916342302),(1003,1121523315976560841),(1005,11806425149669892284448),(1006,8855419025868775497821),(1007,11585118260681968443421),(1009,981834202628743191),(1011,10551947470165694996494),(1013,7343049349592778218679346689310730),(1014,1860030631871299598),(1017,3579028655864109252622),(1022,995363693812990016),(1025,19647258394216945615552526),(1027,19647258394225192691089440),(1028,3514721),(1030,309514329630138468605683433504),(1037,3416379),(1042,139103322218696),(1047,139103053766856),(1050,2031674),(1051,2031646),(1056,3416411),(1060,1085494517682217095),(1068,19647110820264355939139598),(1069,14020088505352482938909),(1071,132505111175335),(1073,126454307012635),(1076,3481969),(1077,1080992561818869790),(1079,16980254908),(1081,94905289007684416478355482),(1082,15435751482),(1088,11142315338119445266446),(1089,19647258394225192691040270),(1095,132505379938511),(1100,34156139369243293977493518),(1101,3481963),(1103,3416427),(1106,1121520016971915467),(1107,139104597278893),(1109,1058466323049865370),(1113,1080943079768596527),(1114,14020088508102268911676),(1117,114363102093451),(1118,123709890977992),(1122,1810641),(1123,136905574113449),(1125,16711950540),(1129,1139544861915750605),(1131,123709823721632),(1135,3579082717203525926944),(1150,23879015370781403396653070),(1153,9298244509318241820880),(1154,13356005721448725102666),(1155,1121528813870252208),(1156,1085495067773632685),(1158,3579028655864109285390),(1162,936862535235461264),(1163,37781330205425513064038426),(1165,3579028655864109285398),(1166,132506655146153),(1170,11806208973589042167833),(1173,5301854223),(1176,1121528814205984976),(1178,7583834161),(1181,8855419053355559501905),(1182,136904701657257),(1184,114363102478351),(1188,109412398870107956041179215),(1189,14631461010),(1192,1085466478122246202),(1193,1058472370229600461),(1195,9298280541963685781725),(1200,309519165813032273038830600224),(1203,91281499948405366939050026),(1204,5050916748228279694518374927654944),(1214,9298244509318241714380),(1217,130306826453197),(1218,14020088509751939129436),(1223,797231703320174735),(1226,15200680102428179562528),(1227,1441214007528095776),(1233,1022604971449958754996294475818),(1240,76171514199766512648708300),(1248,9298244509318174744777),(1249,120960977158219),(1254,139104396075212),(1258,127558852821198),(1259,29319661219429147404877849),(1260,1013430876330262673),(1263,11806479192865622065184),(1264,1121528813870399694),(1265,139104932921525),(1269,1040448076048335047),(1272,19647258443765338347929626),(1277,1135039612953878729),(1284,1630414672719790122),(1285,1121528813870399654),(1286,127007486189734),(1289,1121528814205796553),(1292,113259361722383),(1294,131951865233435),(1298,113253993013263),(1301,98967590600768),(1306,224308023312483),(1310,2957607),(1311,127008760971369),(1315,1085466478122246174),(1317,1121528814205984944),(1320,1884190),(1329,127001244287006),(1330,136904432885932),(1331,10551929462364255281166),(1338,475159),(1339,225322920576877649162462814222),(1340,1035926881885814886),(1341,24181431311148993462222862),(1345,11806425149670160719904),(1347,1621361843598065703),(1352,131951059410991),(1353,109412398870107956040917039),(1361,1585329197751541792),(1366,1040445877024596103),(1370,1121530463808970936),(1376,1085496717511073962),(1386,1121528813467697312),(1397,1139543212782420168),(1398,9335174032310597722319),(1402,1139544860841803964),(1413,129207784661199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1e9401081d70cc1 0x1c243678785017e 0x27c01d805f0e92 0xc43bc8225000a) (w 0x17e0188225016e 0xccc181889b1411 0x9c02780650afa 0x19fc06a82430196)) (q (w 0x119c01087970e12 0x49c4248608804f 0x2c01383c908c2 0x179c440404f87d2) (w 0xc140ad844100ca 0x135419584130556 0x2ab205bc2850846 0x161c28086310666))) (q (q (w 0xf1c23089a30c12 0x1e941228027016e 0x2c3cb8709009e 0x14010846707d2) (w 0x183430440b78062 0x1102076c00b0132 0x17bc07081dd0566 0x2264229803f0832)) (q (w 0x1b9c20b849700ca 0xf2423086090032 0x119c0ec82230f4a 0x1e7401a867f0042) (w 0x2c07683e9016e 0x141c2805f05e2 0x8943678785013e 0xc43cb87790e12)))) (q (q (q (w 0x1dc0ec803e8033 0xc4c1f285d30042 0x924077887280bf 0x2de33a80d50042) (w 0x27c200cc11b0031 0x131c36340d583b2 0x6400e40e18276 0x58c14d83808033)) (q (w 0x32c05f867f024e 0xec2bd84d700ee 0x8401883bd0976 0x2fe002809f0032) (w 0x2fc4e081bb0701 0x1404f80190062 0x119c2c1852c817f 0x192426b807703b2))) (q (q (w 0xc4010803b0af6 0xb3200ec01d017e 0xf9c353835501d6 0xc40028111077e) (w 0x2fe00e810f0032 0xefc08788d70701 0x4441df84bb0222 0x1400c801d017e)) (q (w 0x13c076401d8062 0x27c018803b09ae 0x18c2027c005003a 0x9c2c380ff0a02) (w 0x119c12283e91346 0x184c41a879701da 0x84197803b09ae 0xc402789c1117a))))) (q (q (q (q (w 0x7400c8005013e 0x2832013c03b00ae 0x3fc1c08285122a 0x15a40508182809f) (w 0x2cc06881090a8a 0x864032814305c6 0x2ab4378815b043a 0x2e41428a0d01ee)) (q (w 0xbcc13e8287026a 0x8402780e30572 0xef4260801501ae 0xec00580190062) (w 0x9c002809f003a 0x192401a85ec802b 0xc41df803b09ae 0xd601380050032))) (q (q (w 0xfa42c384671345 0x1e5c0768245132e 0x135c30988350c92 0x7401880350076) (w 0x540138005013e 0x2ab200ac03b00ae 0x135c31886090662 0x2c1df84610076)) (q (w 0xefc2308195023e 0x2c04f80150222 0x1600c8005003a 0x5608789d90231) (w 0x2732002c0050f65 0x1dc03e4019804a 0x1edc541401d83b2 0xc60cc8588804f)))) (q (q (q (w 0x1d2c32186b50c15 0x217c0f240358ef6 0x2782027c039120e 0x237c06d4057857a) (w 0x4da04fc4cd0192 0x2600482a50366 0x5fc14d82d30415 0xe448384e3009e)) (q (w 0x2baa027c421093e 0x13c29b83930542 0x324264404f8636 0xea40818589099a) (w 0x83c27882210422 0x27c01040a184f2 0x4e4050815f0146 0x241c0e782ed0a7a))) (q (q (w 0x25f413d8931089e 0x27e210804f0012 0xd2050c2cf043d 0x27e002804f013e) (w 0x1bec37b83d90e05 0x16440e789df0c52 0x1f3413e85d306ca 0x14dc07989fb006a)) (q (w 0x24027809f0612 0x17201ac0050046 0x8c01c8121005e 0x4a027c035000a) (w 0x27e21084f1114e 0x36a051c1e10025 0x2ce26680c90aba 0x71c48d82090fc5)))))) (q (q (q (q (q (w 0x3f4059810101a2 0x11d424e81c10042 0xec04f80a31496 0xd441b5836f09e2) (w 0xd40278309080a 0x1421080230012 0x8d401f403587fe 0x914022404f8ada)) (q (w 0x1cf43af877b0eea 0xb7437b40458dfa 0x12dc118816a813f 0x6fc14c894b097e) (w 0xec0fb839d0fba 0x28e072831b00d2 0x6fc3378299097d 0x2ce0fb839d074a))) (q (q (w 0x27c05183130076 0x2e618d88c71276 0x5742d080d30ee5 0x1dbc39e875f0eea) (w 0x2fe1ff86fd0d72 0x12541f1839d0945 0x45c02786690ba6 0x1bec382856f03b2)) (q (w 0x28c3b340cb8dfe 0x8403b890c8147 0xc6c46380b301ca 0x1ed407382ae8167) (w 0x2cc39d80f100ee 0x2e406580a30076 0x13844638021017e 0x9c40d840a38636)))) (q (q (q (w 0x265a059c79f0042 0xc4c3a582450062 0xc649d809f0166 0x92c0cb89670041) (w 0x18844cb806f1292 0x5042c8856d065a 0x17542af85d30b92 0xe8c000855307c6)) (q (w 0x138438586f70e0a 0x2032037c3ff000a 0x1343a540b9926a 0x13603780b30172) (w 0x265c2c788090f99 0x1bec3b68767048a 0x28c0228031009a 0xc600280350046))) (q (q (w 0x227c0de84990179 0x27432d40359082 0x5ec2f880350a82 0x1afc27e839f022a) (w 0x11e426c85730efa 0xd6185830f01ca 0x15cc156892b0169 0x1394257803501ca)) (q (w 0xd61f784f302fa 0x12ba022c4d90f21 0x11412280411256 0x4aa01ac03509ca) (w 0xe742fc804187e2 0xc6c01d887503ee 0x1401880350066 0x11626c8762806b))))) (q (q (q (q (w 0x13606880fb0681 0xd601a80310b79 0x5743da80f10dbd 0xc425784e50042) (w 0x1160188045006a 0x1bdc2b781d900f9 0x27c010806f8e0a 0x2942e7407d8e02)) (q (w 0x84063878c813b 0x7dc1ce809d0636 0x27426e8740813b 0xc4002807d0076) (w 0x82022c045006a 0x24ec39d8767003a 0xc401a80450ec6 0x740188062803b))) (q (q (w 0xc622e83f2803b 0x1201ac02303b5 0x172022c03500ae 0xbc18d81b7118e) (w 0x174c18a83e480af 0x73c4a8803f0c52 0x11d203ec6a90dfe 0x255c25d807d1212)) (q (w 0xbc010856f00ae 0x142108035008a 0x1bfc02f40358dee 0xd438286f70d52) (w 0x28740424035803a 0x17fa022c39d0792 0x25842408787009e 0x15202fc07703b2)))) (q (q (q (w 0x76402f83f9009e 0xad415f813680ab 0x17e152893d0952 0x1f625d827304f9) (w 0x27ec02f805712ae 0x1f204ec05f00ae 0x1f6002805f105e 0x127c1ce84070089)) (q (w 0x1f413b842705e6 0x17c18d802100ee 0x80c32e4045800a 0x15203ec0210f3e) (w 0x8403b807d0626 0x1404e80450076 0x11600e80350046 0xd944d181cf1329))) (q (q (w 0x9142d8827d07d2 0x6441ce84bb13f6 0x15c3a5802112d2 0x237a02ac05f0e86) (w 0x1f61ce83c90692 0x113c4f1841705e9 0x128c1f986b3047a 0x840ec807d037e)) (q (w 0x1faa03ec31b118e 0x168c0ff81410086 0x80408a81a70bb2 0x13dc55183b1075a) (w 0x188430d88090ca6 0x161c2c4858f0af2 0x1d2c1228473132e 0x1cfc02a874500fa))))))) (q (q (q (q (q (q (w 0x8c02f80450e86 0x1427083ff006a 0x21201ac01d070a 0xed433b404390c6) (w 0x8a43c840458086 0xd424d40558efa 0xe741e4804280fb 0x21607387f28087)) (q (w 0x127a04fc08b0e01 0x94421582130462 0xfc425d82550522 0xc6c25080430a12) (w 0x63c0f18a788087 0xf1c21580a3891e 0x2ce18484dd0786 0x5c411b833700a9))) (q (q (w 0x200c40d85c90312 0x15043da810d0102 0x34447e810906ee 0x2cc1ca83970556) (w 0x18e435f877d07ea 0x137403b8085062a 0xd8c2474081848a 0xe741e3842b1426)) (q (w 0x28c22184a88167 0xafc13e842b1426 0xde2051c0b30732 0x1540ee8283018a) (w 0x7440b985b90ba6 0x28c3c481911106 0xc2435f877d01a2 0x1dc04283150c72)))) (q (q (q (w 0xcda051c24509ba 0x97402a818903a6 0x172411b823904be 0x15043da881b0b0e) (w 0xd1419480a30212 0x173c12280450102 0x1afc189878d0086 0x1dc26e80850efa)) (q (w 0x14010803b013e 0x10e00e807d006a 0xd4021808b0e81 0x10141e384ba806b) (w 0x73c31a8907030a 0x9240c88883067a 0x1dec0108245016e 0x17c3b9873d00ae))) (q (q (w 0x8f42138af48087 0x6440a28883093e 0xc6c010824903b2 0x1f7a022c05f0ee6) (w 0xc340d381c303fe 0x8202ac35f0622 0x22d427b80550b4e 0x16342bc861b10d2)) (q (w 0x9144cb85870b12 0xec022877b0f76 0x17c3b980430eea 0x1dbc37e838509c2) (w 0x7401180630e7a 0x28d200ec035000a 0x2a40d640358156 0xed442d40438036))))) (q (q (q (q (w 0x1561ce82f2808b 0x38a022c4510089 0x24a031c00b114a 0xb940da407d918a) (w 0xf4400a408192a6 0x178408840158222 0x15fc40483588127 0xc627a80308147)) (q (w 0x1a22054c0c30095 0x25a2059c6f3003a 0x119413e40b58746 0x38205bc01102da) (w 0x132c1f940b9827a 0xd2c2c7844f1012 0x113c1ad40bd9506 0x8f42518491073a))) (q (q (w 0x10e417c40bd817a 0x1ec0ef806b062e 0x6fc14c8a2a80d7 0x1a7405e868e80f7) (w 0x190a05ec68b0d2a 0x26c205fc79900d6 0x30e094888f0d92 0x3160a481431415)) (q (w 0x638580010df5 0x31e08587e70fc5 0x6ba065c5290c89 0x1441b40d38686) (w 0x20453283de800b 0x2c2c161804b05b6 0x1b02040c005001a 0x113c22182ff0612)))) (q (q (q (w 0xfcc095828f047a 0x1dc40fb839d0946 0x29442de84dd03b2 0xf2c040803b0f1a) (w 0x126c0108005001a 0x3540144081813e 0xb942258303030e 0x3a406483db1306)) (q (w 0xd3c06988ab01a2 0x12c053815103ea 0x34010800b0586 0x27c24d8007000a) (w 0x3d401d40298102 0x51c25540818ece 0x12a405b82b5058e 0xa941c6893d0fae))) (q (q (w 0x1400680290046 0x18ac0ea866a8053 0xc6c46988ca816f 0x34e24d80050052) (w 0x3416183bb0095 0x2da025c029000a 0x34c01940b780ce 0xb0c054404b8096)) (q (w 0x14a054c005001a 0xa402580a90046 0xa400a85810053 0x22c2fa4029800a) (w 0x14006800b0132 0x12e24d802907e2 0x1dcc31d831f012d 0x29da045c0050042)))))) (q (q (q (q (q (w 0xc7c180863300ca 0x1401080970612 0x22e010808b0322 0x1d8c3c4845b0c71) (w 0xe3c26881a50116 0x11340fa8147051e 0x3418d80bb0906 0x12c04f83f1000a)) (q (w 0xf2c0ec80290936 0x16ec082408b8042 0x161c2c5831d0632 0x914406803d01ca) (w 0x5c252876513be 0xca00bc7730f32 0x134201ec04b0116 0x2ec226828f071e))) (q (q (w 0x28c11c408b801a 0x181c045879f048a 0x81422d80690c7a 0x1dd42a887930ece) (w 0x12c1e5809f007a 0xfc4002800d0042 0x25a01ec49b0052 0x7d40a3808b0faa)) (q (w 0x764351831b0906 0x1a5434c869b0446 0x1a2434b868b0d3a 0x341f8849b007a) (w 0xf60108029000a 0x2614335839d08c1 0x2a4c3108619008a 0x71415187230962)))) (q (q (q (w 0x7d404c834f07d2 0x116006800b0d5e 0x1c8c18d88c700f5 0x7dc104839d09be) (w 0xd5c02287130076 0x1bcc38e871b0e2a 0xf40108029000a 0x24140168984808b)) (q (w 0x18a2016c5ef0c3e 0x13c1158065083e 0x1c2c2588351005a 0xd3c1f481c50546) (w 0x2c35581f50132 0x840ec8005001a 0xdfa016c6ff0d52 0x29d442c407b8bae))) (q (q (w 0x1ec05680650442 0x7d40e2801b0686 0x8c002800d0d56 0x12fa045c0450052) (w 0xf841fa839d037e 0x8401f85d31296 0xfe37f86a9000a 0xfd425f807d037d)) (q (w 0x4401f80651296 0x1418d88c70116 0x1bf4011803d008a 0xfc000803a807f) (w 0xa438186fd005a 0x1140ec8023007a 0xd3c0e2402d8042 0x51c145403f83ea))))) (q (q (q (q (w 0x2c01f807d8292 0xbfa01fc31b001a 0xf7c16f88c50812 0x12fc10a81bf093e) (w 0x252c05d83f5038a 0xfc01e831b118e 0x31a045c0050046 0x88403287db0f6e)) (q (w 0x6c1a180ad00f6 0x440fa803b038a 0x14010803f0116 0xb401180450052) (w 0x22604486ba8117 0xe741da84610cf1 0x277c2c4861b09f2 0x25e3b98799048a))) (q (q (w 0x14b444180c102d1 0x190c11186348133 0x194033841f0c6e 0xd4404b81910132) (w 0xd3c01d82a30962 0x34005808903ea 0x25e01081d9000a 0x39435a87610445)) (q (w 0xc24060827e8133 0x14445d8663060e 0xd141a983690202 0x27aa028c05b0076) (w 0xae19383050056 0x37a02dc005035e 0x15f42bc85690b0e 0x14402d81ed0476)))) (q (q (q (w 0x9040fb8643073a 0x19c11e80c9047e 0x1e1c3b6803b00ca 0x245c20c89f10da6) (w 0x2240c8820d0132 0x1400682f1002e 0x25c01081d907fe 0x114011802d0116)) (q (w 0x1dca00bc029007a 0x4740bd4051845a 0x2ac0a783a1073e 0x89c11f824103ee) (w 0x1e1c3b6807300da 0x245c20c89f10da6 0x1440c8820d0132 0x25c00b80910076))) (q (q (w 0xa40ec802d0116 0x8c022803d0042 0x9ec02a81f6802f 0x18f4032802b0076) (w 0x1a422d80af0c0e 0xc6c01f82050ece 0xffc0108005001a 0xae01487930e0a)) (q (w 0xb6382800b0101 0x181c053820500d1 0x1dd4015879f005a 0x340228023002e) (w 0x55200bc03d000a 0x127c0df8409118a 0x7141fa82150c2e 0xc6c463803f0176)))))))) (q (q (q (q (q (q (q (w 0x1f6c2b281fc8057 0x2b403d822100ca 0x252c00881f50686 0x1a4401f802b0036) (w 0x1a6c11181d90d46 0x1a5c345869d0d2a 0x1401e80170d12 0x19e2008c0210052)) (q (w 0x14010852b03aa 0xa9a00bc0110052 0xb618d80d707e2 0x252c05881bf020d) (w 0xac0cf82d70036 0x35c01f84c1005a 0x4401180330037 0xb602580050052))) (q (q (w 0xf6002846100c5 0x50c02184ed043d 0xf40a4807d028e 0xdf4006800b117a) (w 0x6c000403d800a 0xf4002803b0052 0x60088023005a 0x1c4c0578037016d)) (q (w 0x6c010871b0e46 0x1401d83ff0052 0x44011802d007a 0x75432140438002) (w 0x1e644f8845b0192 0x8435a876d0dba 0xdc00b4045800a 0xf401d80290eca)))) (q (q (q (w 0x5e0088023005a 0x7ec14b835f034d 0xbd421f84f705aa 0x49406e85a703e2) (w 0x2e400b819108a2 0x15e4310861b10d2 0x16242c687b50f96 0x11412289df0b0e)) (q (w 0x14014801b09c2 0x8c016803d07fe 0x10c0ec80010022 0x75433d40178042) (w 0x1e7c48b80371166 0x5c2a882050ece 0xec01e80010086 0x14011801b005a))) (q (q (w 0x600880210052 0x100c0b08a3d150d 0x201c0b78297003e 0x91417a86c11106) (w 0x8c00d86a310d6 0x1a7434d81d90322 0x4400086890d16 0x84014800509c2)) (q (w 0x1400a85810003 0x85c26240018002 0x11c15e8a0b081e 0x2732008c42101b2) (w 0x2bb4287401783f2 0x1bac2358039051a 0x5c15e8a0b127a 0x278c00882d105a6))))) (q (q (q (q (w 0x6400040118842 0xa444478154802f 0x5c1f8844d051e 0x14006803f05a2) (w 0x52c01980178002 0x660118001004a 0x5c01983f10185 0x400280190046)) (q (w 0x223c4c18930802f 0xd3c15183511362 0x2c062805703ea 0xb440ba400b801a) (w 0x1bea00cc00b0056 0x6e37e870b0412 0xf3419983870605 0x2bc0fb845b00ca))) (q (q (w 0x84391877b0eda 0x1c4a00fc01b00a2 0x275a012c715014a 0xccc32a8139009a) (w 0x26c44be836f0612 0x1d7c4b4839d005e 0x6c1ff801f004a 0x8c04a800b0032)) (q (w 0x400284210076 0x25044414029802e 0xd9419281cf070e 0x394024402b8842) (w 0x25f40148333016a 0x7c01282450056 0x6400d80510322 0x108401d80950016)))) (q (q (q (w 0x84011801707fe 0x294400dc0050002 0x1a4c05a86a2803f 0x1a441b3800b0032) (w 0x1a243458695003e 0x2e00080050036 0x10440d5898f15a9 0x441c38903057a)) (q (w 0x10840bb8233120e 0x2c19780050936 0x187405040118002 0x8c40b188c700fe) (w 0x17456a8087123a 0xb4c46582e10316 0x24c4483837b005e 0x5c210817706fa))) (q (q (w 0xcbc002800d0022 0x1604000c0010016 0x60028001002a 0x41ab801d0d21) (w 0x2894042803a8017 0x36387871505b2 0x4600080210d16 0x2f4351807913bd)) (q (w 0x1a541b381d90f66 0x74344868f0d3a 0x4010800b0022 0xaf451f800e8017) (w 0x1f2c1b8815b0626 0x64426c869901e2 0x1a7434a869b0042 0x2cc1ab801d0d1e)))))) (q (q (q (q (q (w 0x32007c0010016 0x360108001003a 0x139c35180bd0d41 0x1a5434d83130446) (w 0x1a5c345868f0d3a 0x3c010800d0d12 0x1bda005c0010016 0x27c2006c00106ba)) (q (w 0x1bdc22a800d0692 0xc5c037400f8002 0x1c1437b87010c52 0x68a008c0210002) (w 0x128c01d823d09ba 0x563d985e1077e 0x17cc2c383770fd9 0x5e26e824513be))) (q (q (w 0x5c52880150f21 0x13743a08639062e 0x2864008803b0f1a 0xf2c3d985e11522) (w 0x2c00080210936 0x90c01387528023 0x1e3401d867109ba 0x27c00880210796)) (q (w 0x30403b88028023 0x76432d82430e82 0xec3c6867109ba 0x8400580010bc2) (w 0x5e3d983cb013e 0x18e4284823d0105 0x1374072831b07a6 0x1ecc01d85bd000e)))) (q (q (q (w 0x126c04f80170226 0xf2c00880210016 0x5743b2400794a2 0x161c0c887b50d36) (w 0x460ec8a8313e2 0x19aa00bc05f00a5 0x1a2c326808f02b2 0x1dc06540198de6)) (q (w 0x128c064401b8596 0x26c01a401f847a 0x64406e89f11346 0x7f434d807100ea) (w 0xfdc04680b90036 0x161c3da87cb0af2 0x7c00c81d91506 0x42f0837d117a))) (q (q (w 0x8400b803b07fe 0x8c0058007000a 0x3443fe89c28033 0xc5c127854914f6) (w 0x1c3c315808f0e36 0x2c1ee86f30d16 0x450c8a91070a 0x18bc06085e28037)) (q (w 0x36000800d0ca2 0x16bc2ff856900d5 0x18a4381804f0a8a 0x450c86ff011a) (w 0x16bc0674025801a 0xb2c32c8623009e 0x128c05f402794ce 0x161c4cb89df047a))))) (q (q (q (q (w 0x1ed443485690b56 0x3401280270a8a 0xd1a013c0011432 0x220c3ed89250502) (w 0x17dc17d83610902 0xc5c0c885ad0b0e 0x189434d856b0f96 0x1a0c347864703fa)) (q (w 0xdf445e80270d12 0x645488a190036 0xec27083ff0002 0x140108023002e) (w 0x1c6a00cc00b000e 0x1a2c5128713015e 0x7a00dc0010de6 0x42014c0c9104a))) (q (q (w 0x161c3da808d07f6 0xdf400780291506 0x76401d80010bc2 0x1400b80190036) (w 0x1c1ff80230016 0x1744063400f8042 0x450c81d9004a 0x18940ce869a8023)) (q (w 0x2864344868f0d26 0x209402c40258002 0x9400680270022 0x7640078a1906fa) (w 0xec00b80190036 0x2c00080210046 0x36002800707fe 0x1784001827501b9)))) (q (q (q (w 0x7a449281d103a6 0x15a42c3852d03ce 0x1ed42a887931036 0x81c00b85410a8a) (w 0xec32e84db0182 0x1400383ff0016 0x1d14382871d0f02 0x3401082710d3a)) (q (w 0x24c2c080038002 0xa003c003000a 0x72001c0070232 0x2e1e580078002) (w 0x5431c85010b9d 0x1c0424d80050bc2 0x196c10387b50b0e 0x2c26e87190e82))) (q (q (w 0x3601d80210002 0x6443c48ac11195 0x19c400f8159030e 0xc00283bb001a) (w 0x137432d87010936 0x3601d80210016 0x3401980310081 0x14001800b0936)) (q (w 0x1c1ab400b94a2 0xc004801a801b 0x84003809d07fe 0x140018001001a) (w 0x1d3410f40078016 0x2ad40bc812d059e 0x2754017801300ba 0x8c1bd80cd0d02))))))) (q (q (w 0x142108001000e 0x1a44003c0030016 0xe4146886e8013 0x2d4349400d890a) (w 0x101434a836b0976 0x18945238907067e 0x343518245067a 0xd9c01780210322)) (q (w 0x1a2c347800914c6 0x400580070d12 0x1602000c0050006 0x4087811100c2) (w 0x3000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h59 h76 h91 h95 h97 h107 h108 h114
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u18 Z1299 18),(R u59 Z2602 59),Z3847⟩,⟨Z353,Z1751,(R (R Z2884 u55 55) u64 64),Z3960⟩,⟨Z722,(R Z2006 u111 111),Z3222,(R Z4059 u93 93)⟩,⟨(R u82 Z1009 82),(R u108 (R (R Z2273 u76 76) u107 107) 108),Z3596,Z4145⟩⟩,⟨⟨(R u1 Z101 1),Z1394,Z2678,Z3881⟩,⟨(R u65 Z434 65),(R u108 (R u98 Z1836 98) 108),Z2946,(R Z3979 u79 79)⟩,⟨Z786,Z2033,Z3337,(R Z4077 u96 96)⟩,⟨Z1076,Z2331,Z3663,Z4165⟩⟩,⟨⟨(R u1 Z206 1),Z1502,(R (R Z2726 u55 55) u61 61),Z3916⟩,⟨Z519,Z1887,Z2998,Z4006⟩,⟨(R u18 (R u1 Z840 1) 18),Z2059,Z3462,Z4108⟩,⟨(R u82 Z1121 82),Z2361,Z3739,(R u82 Z1121 82)⟩⟩,⟨⟨Z289,(R (R Z1631 u31 31) u64 64),Z2783,(R Z3938 u76 76)⟩,⟨Z632,(R u98 Z1937 98),Z3071,(R Z4024 u87 87)⟩,⟨(R Z941 u27 27),(R u34 Z2137 34),Z3521,Z4125⟩,⟨Z1224,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3799,Z1224⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1308 18),Z2623,Z3854⟩,⟨Z392,Z1782,(R (R Z2907 u119 119) u128 128),(R (R Z3965 u79 79) u93 93)⟩,⟨(R (R Z748 u31 31) u47 47),Z2011,(R (R Z3226 u125 125) u128 128),(R Z4063 u93 93)⟩,⟨Z1025,(R (R Z2299 u47 47) u61 61),Z3615,Z4153⟩⟩,⟨⟨(R u65 Z126 65),Z1412,Z2682,(R Z3902 u93 93)⟩,⟨(R u65 Z446 65),(R u98 Z1841 98),(R (R Z2959 u123 123) u125 125),(R Z3985 u93 93)⟩,⟨Z793,Z2042,Z3378,Z4083⟩,⟨(R u18 Z1087 18),Z2337,Z3682,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1513,(R (R Z2748 u119 119) u125 125),(R (R Z3922 u76 76) u87 87)⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),Z1898,Z3010,Z4010⟩,⟨(R u82 (R u65 Z866 65) 82),Z2077,Z3467,Z4112⟩,⟨(R (R Z1153 u31 31) u55 55),Z2365,Z3758,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z309,(R u34 (R u1 Z1669 1) 34),Z2793,(R Z3945 u93 93)⟩,⟨Z651,(R u98 Z1948 98),(R (R Z3097 u44 44) u64 64),(R Z4029 u87 87)⟩,⟨(R u18 Z971 18),(R u98 Z2152 98),Z3540,Z4130⟩,⟨(R (R Z1232 u87 87) u96 96),Z2488,Z3805,(R (R Z1232 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1328 82),(R (R Z2642 u119 119) u123 123),Z3860⟩,⟨Z406,Z1799,(R Z2911 u128 128),(R (R Z3970 u79 79) u107 107)⟩,⟨Z778,Z2017,Z3317,(R (R Z4068 u96 96) u107 107)⟩,⟨Z1038,Z2309,Z3619,Z4157⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1429 91),Z2693,(R Z3907 u107 107)⟩,⟨(R u65 Z452 65),Z1872,Z2965,Z3991⟩,⟨Z797,Z2046,Z3427,Z4095⟩,⟨(R u82 Z1107 82),Z2343,Z3694,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1545,Z2755,(R Z3928 u76 76)⟩,⟨Z618,Z1905,(R Z3017 u114 114),Z4014⟩,⟨(R u82 Z902 82),Z2109,Z3493,(R Z4116 u107 107)⟩,⟨Z1184,Z2370,Z3763,Z1184⟩⟩,⟨⟨Z316,(R u34 Z1719 34),(R Z2800 u114 114),(R Z3950 u107 107)⟩,⟨Z671,Z1958,(R (R Z3119 u123 123) u128 128),(R Z4033 u87 87)⟩,⟨(R u18 Z981 18),(R u98 Z2160 98),Z3555,Z4135⟩,⟨(R u91 Z1265 91),(R (R Z2537 u97 97) u114 114),Z3813,(R u91 Z1265 91)⟩⟩⟩,⟨⟨⟨Z88,(R u95 (R u91 Z1378 91) 95),Z2665,Z3873⟩,⟨(R u1 Z421 1),(R u98 Z1826 98),(R u59 Z2926 59),(R Z3975 u79 79)⟩,⟨Z782,Z2025,Z3325,(R Z4073 u96 96)⟩,⟨Z1059,(R (R Z2326 u111 111) u125 125),Z3635,Z4161⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1471 u31 31) u61 61),Z2710,Z3912⟩,⟨(R (R Z511 u66 66) u76 76),Z1880,Z2992,Z3999⟩,⟨(R (R (R Z828 u76 76) u79 79) u96 96),Z2053,Z3446,(R Z4103 u107 107)⟩,⟨(R u82 Z1114 82),Z2356,Z3724,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z272 u2 2),Z1617,Z2778,(R Z3932 u76 76)⟩,⟨Z624,(R u34 Z1922 34),(R u63 (R u59 Z3029 59) 63),(R (R Z4019 u87 87) u96 96)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2117,Z3500,(R Z4121 u107 107)⟩,⟨Z1191,Z2377,Z3773,Z1191⟩⟩,⟨⟨Z322,(R u98 Z1736 98),Z2859,Z3956⟩,⟨Z700,(R (R Z1982 u47 47) u55 55),(R (R Z3200 u61 61) u64 64),(R (R Z4054 u93 93) u107 107)⟩,⟨(R u82 Z997 82),(R (R Z2192 u44 44) u47 47),Z3589,Z4139⟩,⟨Z1288,(R u34 (R u18 Z2557 18) 34),Z3829,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1303 18),(R u59 Z2603 59),Z3848⟩,⟨Z374,Z1764,Z2897,(R Z3961 u79 79)⟩,⟨Z723,(R (R Z2008 u111 111) u119 119),Z3223,(R Z4060 u93 93)⟩,⟨(R u82 Z1011 82),(R u108 (R Z2275 u76 76) 108),Z3602,Z4147⟩⟩,⟨⟨(R u1 Z102 1),Z1406,Z2679,(R Z3895 u76 76)⟩,⟨(R u65 Z437 65),(R u98 Z1837 98),Z2947,(R Z3980 u79 79)⟩,⟨Z787,Z2039,Z3339,(R Z4078 u96 96)⟩,⟨(R u18 Z1077 18),Z2332,Z3665,Z4166⟩⟩,⟨⟨(R u1 Z211 1),Z1503,Z2732,Z3917⟩,⟨Z525,Z1892,Z3001,Z4007⟩,⟨(R u82 (R u65 Z859 65) 82),Z2063,Z3463,Z4109⟩,⟨Z1126,Z2362,Z3741,Z1126⟩⟩,⟨⟨Z293,(R u34 (R u1 Z1663 1) 34),Z2787,(R Z3939 u76 76)⟩,⟨Z633,(R u98 Z1938 98),(R u59 Z3073 59),(R Z4025 u87 87)⟩,⟨(R u91 Z952 91),(R u108 (R u98 Z2145 98) 108),Z3525,Z4127⟩,⟨Z1227,(R (R Z2459 u47 47) u64 64),Z3800,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u82 Z1319 82),Z2624,Z3855⟩,⟨Z398,Z1791,(R Z2908 u119 119),(R (R Z3966 u79 79) u96 96)⟩,⟨(R (R Z749 u31 31) u47 47),Z2013,(R (R Z3227 u125 125) u128 128),(R Z4064 u93 93)⟩,⟨Z1027,(R (R Z2300 u47 47) u61 61),Z3616,Z4154⟩⟩,⟨⟨(R u65 Z127 65),Z1413,Z2690,(R Z3903 u96 96)⟩,⟨(R u65 Z447 65),Z1852,(R (R Z2960 u123 123) u125 125),(R Z3986 u93 93)⟩,⟨Z794,Z2043,Z3385,Z4085⟩,⟨(R u18 Z1094 18),Z2339,Z3684,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1515,(R (R Z2750 u119 119) u125 125),(R (R Z3924 u76 76) u93 93)⟩,⟨(R Z588 u44 44),(R Z1900 u97 97),(R Z3013 u114 114),Z4011⟩,⟨(R u18 Z890 18),Z2088,Z3488,Z4113⟩,⟨(R (R Z1154 u31 31) u55 55),Z2367,Z3759,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z310,(R u34 Z1714 34),Z2794,(R Z3946 u96 96)⟩,⟨Z653,(R u98 Z1949 98),(R u108 Z3111 108),(R Z4030 u87 87)⟩,⟨(R u18 Z972 18),(R u108 (R u98 Z2154 98) 108),Z3542,Z4131⟩,⟨(R (R Z1233 u87 87) u96 96),Z2499,Z3806,(R (R Z1233 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1332 82),(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨(R u1 Z411 1),(R u34 Z1800 34),Z2912,(R Z3971 u79 79)⟩,⟨Z779,Z2019,Z3318,(R Z4069 u96 96)⟩,⟨Z1039,Z2320,Z3620,Z4158⟩⟩,⟨⟨Z139,Z1455,(R Z2696 u114 114),Z3908⟩,⟨Z455,Z1874,Z2966,Z3994⟩,⟨Z818,Z2047,Z3432,Z4097⟩,⟨(R u82 Z1108 82),Z2344,Z3706,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1546,Z2756,(R (R Z3929 u76 76) u107 107)⟩,⟨Z620,(R u34 Z1906 34),(R u63 (R u59 Z3019 59) 63),Z4015⟩,⟨(R u82 Z906 82),(R (R Z2112 u97 97) u107 107),Z3495,(R Z4118 u107 107)⟩,⟨Z1187,Z2371,Z3764,Z1187⟩⟩,⟨⟨Z317,(R u34 Z1720 34),(R Z2802 u114 114),Z3951⟩,⟨Z692,Z1959,Z3177,(R (R Z4050 u93 93) u96 96)⟩,⟨(R u18 Z982 18),(R u59 Z2184 59),Z3560,Z4136⟩,⟨Z1271,(R (R Z2538 u97 97) u114 114),Z3817,Z1271⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u95 (R u91 Z1379 91) 95),Z2666,Z3874⟩,⟨(R u1 Z423 1),(R u108 (R u98 Z1827 98) 108),(R u59 Z2927 59),(R Z3976 u79 79)⟩,⟨Z783,Z2027,Z3327,(R Z4074 u96 96)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z2328 u111 111) u125 125),Z3639,Z4162⟩⟩,⟨⟨Z173,(R (R Z1473 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z3913⟩,⟨Z512,Z1881,Z2994,Z4000⟩,⟨(R u18 (R u1 Z833 1) 18),Z2054,Z3451,Z4104⟩,⟨(R u82 Z1115 82),Z2357,Z3733,(R u82 Z1115 82)⟩⟩,⟨⟨Z275,(R (R Z1628 u31 31) u64 64),Z2779,(R Z3934 u76 76)⟩,⟨Z628,(R u34 Z1924 34),(R u63 (R u59 Z3030 59) 63),(R Z4020 u87 87)⟩,⟨Z917,(R u34 Z2122 34),Z3505,(R Z4122 u107 107)⟩,⟨Z1192,Z2381,Z3774,Z1192⟩⟩,⟨⟨Z330,(R u98 Z1739 98),(R (R Z2880 u55 55) u64 64),Z3957⟩,⟨Z719,(R (R Z1983 u47 47) u55 55),(R (R Z3201 u61 61) u64 64),(R Z4055 u93 93)⟩,⟨(R u82 Z999 82),(R u108 Z2261 108),Z3591,Z4140⟩,⟨(R u18 Z1290 18),(R u34 (R u18 Z2560 18) 34),Z3830,(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u18 Z1305 18),(R u59 Z2609 59),Z3849⟩,⟨Z378,Z1778,Z2901,(R Z3962 u79 79)⟩,⟨Z735,(R (R Z2009 u111 111) u119 119),(R (R Z3224 u125 125) u128 128),(R Z4061 u93 93)⟩,⟨Z1021,Z2276,Z3613,Z4149⟩⟩,⟨⟨(R u1 Z103 1),Z1407,Z2680,(R Z3897 u79 79)⟩,⟨(R u65 Z441 65),(R u108 (R u98 Z1839 98) 108),Z2948,(R Z3981 u87 87)⟩,⟨Z789,Z2040,Z3341,Z4079⟩,⟨(R u18 Z1081 18),Z2333,Z3670,Z4167⟩⟩,⟨⟨(R u1 Z212 1),Z1504,Z2736,(R Z3918 u76 76)⟩,⟨Z530,Z1893,Z3003,Z4008⟩,⟨(R u82 (R u65 Z862 65) 82),Z2064,Z3464,Z4110⟩,⟨Z1132,Z2363,Z3745,Z1132⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1666 1) 34),Z2788,(R Z3940 u79 79)⟩,⟨Z634,(R u98 Z1942 98),(R u59 Z3075 59),(R Z4026 u87 87)⟩,⟨(R u91 Z963 91),(R u98 Z2148 98),Z3536,Z4128⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3801,(R (R Z1229 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1323 82),Z2636,Z3856⟩,⟨Z402,(R (R Z1794 u97 97) u107 107),(R (R Z2909 u119 119) u128 128),(R Z3967 u79 79)⟩,⟨(R (R Z750 u31 31) u47 47),Z2014,(R Z3228 u125 125),(R Z4065 u96 96)⟩,⟨Z1032,(R (R Z2302 u47 47) u61 61),Z3617,Z4155⟩⟩,⟨⟨(R u65 Z128 65),(R Z1418 u27 27),Z2691,Z3904⟩,⟨(R u65 Z449 65),Z1866,(R (R Z2961 u123 123) u125 125),(R Z3987 u96 96)⟩,⟨Z795,Z2044,Z3395,Z4091⟩,⟨(R u18 Z1095 18),Z2341,Z3686,(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1516,(R (R Z2752 u119 119) u125 125),(R (R Z3925 u76 76) u96 96)⟩,⟨(R Z590 u44 44),(R Z1901 u97 97),(R Z3015 u114 114),Z4012⟩,⟨(R u18 Z891 18),Z2096,Z3489,(R Z4114 u107 107)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2368,Z3761,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z314,(R u34 Z1715 34),Z2795,Z3947⟩,⟨(R (R Z665 u79 79) u93 93),(R u98 Z1950 98),Z3112,(R Z4031 u87 87)⟩,⟨(R u18 Z973 18),(R u108 (R u98 Z2157 98) 108),Z3543,Z4132⟩,⟨Z1235,Z2512,Z3808,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u95 (R u91 Z1368 91) 95),(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨(R u1 Z417 1),(R u34 Z1803 34),(R u59 Z2916 59),(R Z3972 u79 79)⟩,⟨Z780,Z2020,Z3321,(R Z4070 u96 96)⟩,⟨Z1044,(R (R Z2323 u111 111) u125 125),Z3632,Z4159⟩⟩,⟨⟨Z146,(R (R Z1469 u31 31) u61 61),(R Z2699 u114 114),Z3909⟩,⟨Z460,Z1875,Z2978,(R Z3995 u107 107)⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z2051,Z3439,Z4099⟩,⟨(R u82 Z1109 82),Z2345,Z3716,(R u82 Z1109 82)⟩⟩,⟨⟨Z244,(R (R Z1547 u93 93) u96 96),Z2757,(R Z3930 u76 76)⟩,⟨Z621,(R u34 Z1910 34),(R u63 (R u59 Z3023 59) 63),Z4016⟩,⟨(R u82 Z907 82),(R (R Z2114 u97 97) u107 107),Z3496,(R Z4119 u107 107)⟩,⟨Z1189,Z2374,Z3765,Z1189⟩⟩,⟨⟨Z319,(R u34 (R Z1729 u2 2) 34),(R Z2804 u114 114),Z3952⟩,⟨Z694,Z1962,(R (R Z3198 u61 61) u64 64),(R Z4051 u93 93)⟩,⟨(R u18 Z983 18),(R u59 Z2186 59),Z3561,Z4137⟩,⟨(R u91 Z1277 91),(R (R Z2539 u97 97) u114 114),Z3823,(R u91 Z1277 91)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u95 (R u91 Z1384 91) 95),Z2670,Z3875⟩,⟨(R u1 Z424 1),(R u98 Z1828 98),(R u59 Z2928 59),(R Z3977 u79 79)⟩,⟨Z784,Z2028,Z3328,(R Z4075 u96 96)⟩,⟨(R (R Z1071 u87 87) u93 93),Z2329,Z3641,Z4163⟩⟩,⟨⟨Z194,Z1500,(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨Z513,Z1882,Z2995,Z4003⟩,⟨(R u18 (R u1 Z836 1) 18),Z2056,Z3452,Z4105⟩,⟨(R u82 Z1119 82),Z2358,Z3735,(R u82 Z1119 82)⟩⟩,⟨⟨Z277,(R (R Z1629 u31 31) u64 64),Z2781,(R Z3936 u76 76)⟩,⟨Z630,(R u98 Z1932 98),(R u63 (R u59 Z3035 59) 63),(R Z4022 u87 87)⟩,⟨Z924,(R u34 Z2125 34),Z3517,(R Z4123 u107 107)⟩,⟨Z1197,Z2435,Z3793,Z1197⟩⟩,⟨⟨Z333,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2881 u55 55) u64 64),Z3958⟩,⟨Z720,(R (R Z1984 u47 47) u55 55),Z3220,(R Z4056 u93 93)⟩,⟨(R u82 Z1000 82),(R u108 Z2266 108),Z3594,Z4141⟩,⟨(R u18 Z1293 18),(R u34 (R u18 Z2561 18) 34),Z3831,(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u18 Z1306 18),(R u59 Z2614 59),Z3852⟩,⟨Z387,Z1779,(R (R Z2906 u119 119) u128 128),(R (R Z3963 u79 79) u87 87)⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z2010 u111 111) u119 119),(R (R Z3225 u125 125) u128 128),(R Z4062 u93 93)⟩,⟨Z1023,(R (R Z2297 u47 47) u61 61),Z3614,Z4151⟩⟩,⟨⟨(R u65 Z125 65),Z1411,Z2681,(R Z3900 u87 87)⟩,⟨(R u65 Z443 65),(R u108 (R u98 Z1840 98) 108),Z2958,(R Z3982 u87 87)⟩,⟨Z791,Z2041,Z3351,(R Z4081 u107 107)⟩,⟨(R u18 Z1083 18),Z2335,Z3680,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1510,(R (R Z2747 u119 119) u125 125),(R (R Z3919 u76 76) u79 79)⟩,⟨(R Z536 u27 27),Z1894,Z3004,Z4009⟩,⟨(R u82 (R u65 Z864 65) 82),Z2065,Z3465,Z4111⟩,⟨(R (R Z1151 u31 31) u55 55),Z2364,Z3756,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z308,(R u34 (R u1 Z1668 1) 34),Z2789,(R Z3943 u87 87)⟩,⟨Z643,(R u98 Z1943 98),(R u59 Z3080 59),(R Z4028 u87 87)⟩,⟨Z970,(R u98 Z2151 98),Z3538,Z4129⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z2485 u111 111) u128 128),Z3803,(R (R Z1230 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1325 82),(R (R Z2641 u119 119) u123 123),Z3857⟩,⟨Z405,(R (R Z1796 u97 97) u107 107),(R (R Z2910 u119 119) u128 128),(R Z3969 u79 79)⟩,⟨Z777,Z2016,(R Z3229 u128 128),(R Z4067 u96 96)⟩,⟨Z1037,Z2307,Z3618,Z4156⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1424 91),Z2692,Z3906⟩,⟨(R u65 Z450 65),Z1868,(R (R Z2964 u123 123) u125 125),(R Z3988 u96 96)⟩,⟨Z796,Z2045,Z3399,Z4093⟩,⟨(R u82 Z1103 82),Z2342,Z3688,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1525,Z2753,(R Z3926 u76 76)⟩,⟨(R Z591 u44 44),(R Z1903 u97 97),(R Z3016 u114 114),Z4013⟩,⟨(R u18 (R Z900 u2 2) 18),Z2100,Z3491,(R Z4115 u107 107)⟩,⟨Z1182,Z2369,Z3762,Z1182⟩⟩,⟨⟨Z315,(R u34 Z1716 34),Z2799,Z3949⟩,⟨(R (R Z670 u79 79) u93 93),Z1955,(R u108 Z3117 108),(R Z4032 u87 87)⟩,⟨(R u18 Z974 18),(R u108 (R u98 Z2158 98) 108),Z3553,Z4133⟩,⟨(R Z1259 u27 27),Z2525,Z3809,(R Z1259 u27 27)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u95 (R u91 Z1372 91) 95),Z2647,Z3868⟩,⟨(R u1 Z420 1),(R u34 Z1811 34),Z2922,(R Z3973 u79 79)⟩,⟨Z781,Z2021,Z3323,(R Z4071 u96 96)⟩,⟨Z1048,(R (R Z2325 u111 111) u125 125),Z3633,Z4160⟩⟩,⟨⟨Z161,(R (R Z1470 u31 31) u61 61),Z2700,Z3910⟩,⟨(R (R Z509 u66 66) u76 76),Z1877,Z2989,(R Z3996 u107 107)⟩,⟨(R (R (R Z826 u76 76) u79 79) u96 96),Z2052,Z3445,Z4101⟩,⟨(R u82 Z1113 82),Z2351,Z3719,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1548 u93 93) u96 96),Z2762,(R Z3931 u76 76)⟩,⟨Z622,(R u34 Z1911 34),(R u63 (R u59 Z3024 59) 63),(R (R Z4018 u87 87) u93 93)⟩,⟨(R u82 Z910 82),(R (R Z2116 u97 97) u107 107),Z3498,(R Z4120 u107 107)⟩,⟨Z1190,Z2375,Z3767,Z1190⟩⟩,⟨⟨Z320,(R u98 Z1735 98),(R Z2805 u114 114),Z3955⟩,⟨Z695,(R (R Z1979 u47 47) u55 55),(R (R Z3199 u61 61) u64 64),(R Z4053 u93 93)⟩,⟨(R u18 Z985 18),(R u59 Z2190 59),Z3582,Z4138⟩,⟨(R Z1286 u93 93),(R u34 (R u18 Z2551 18) 34),Z3826,(R Z1286 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R u91 Z1391 91) u123 123),Z2671,Z3879⟩,⟨(R u1 Z426 1),(R u98 Z1829 98),Z2932,(R Z3978 u79 79)⟩,⟨Z785,Z2031,Z3335,(R Z4076 u96 96)⟩,⟨(R (R Z1075 u87 87) u93 93),Z2330,Z3661,Z4164⟩⟩,⟨⟨(R u1 Z205 1),Z1501,(R (R Z2724 u55 55) u61 61),Z3915⟩,⟨Z517,Z1886,Z2997,Z4005⟩,⟨(R u18 (R u1 Z838 1) 18),Z2057,Z3460,Z4106⟩,⟨(R u82 Z1120 82),Z2359,Z3738,(R u82 Z1120 82)⟩⟩,⟨⟨Z288,(R (R Z1630 u31 31) u64 64),Z2782,(R Z3937 u76 76)⟩,⟨Z631,(R u98 Z1936 98),(R u59 (R Z3042 u27 27) 59),(R (R Z4023 u87 87) u107 107)⟩,⟨Z936,(R u34 Z2134 34),Z3519,Z4124⟩,⟨Z1202,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3794,Z1202⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z1746,(R (R Z2883 u55 55) u64 64),Z3959⟩,⟨Z721,(R (R Z2005 u111 111) u119 119),Z3221,(R Z4057 u93 93)⟩,⟨(R u82 Z1007 82),(R u108 (R (R Z2271 u76 76) u107 107) 108),Z3595,Z4143⟩,⟨(R u18 Z1297 18),Z2594,Z3832,(R u18 Z1297 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
