import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 155655) (lf 132503030833297) (lf 128108608643271) (lf 442403)) (node (lf 2951695242168969052168) (lf 136902151184553) (lf 132507057856721) (lf 14362001475)) (node (lf 720663361889681550) (lf 15503909063) (lf 16376496316) (lf 720663361889681550)) (node (lf 8560118009301034123400) (lf 7852433491) (lf 9663905808) (lf 8560118009301034123400))) (node (node (lf 11208417415) (lf 63225878437907) (lf 132506789404841) (lf 16241279011)) (node (lf 14161207443) (lf 35738222026797) (lf 134706483716275) (lf 131955757547606)) (node (lf 10805780625) (lf 1908873) (lf 3162371) (lf 10805780625)) (node (lf 1417261) (lf 1777753) (lf 86871619387416) (lf 1417261))) (node (node (lf 10403045515) (lf 12148170901) (lf 129207851638955) (lf 12482723894)) (node (lf 118208171548823) (lf 1581215) (lf 8121147495) (lf 136354877866086)) (node (lf 98967590600866) (lf 44535523139655) (lf 3162419) (lf 98967590600866)) (node (lf 495422350444281894) (lf 549490837693284378) (lf 136349643374616) (lf 495422350444281894))) (node (node (lf 113809185431691) (lf 31339772813337) (lf 7584210991) (lf 12482986042)) (node (lf 7969822190145161560200) (lf 106115557171361) (lf 136905641238713) (lf 7969822190145161560200)) (node (lf 1035920284480454790) (lf 16174948559) (lf 3228009) (lf 1035920284480454790)) (node (lf 35737416622121) (lf 106994141352965631956762658) (lf 16643981340) (lf 35737416622121)))) (node (node (node (lf 1204359) (lf 132504104607889) (lf 127558852821158) (lf 12885426211)) (node (lf 7674638247921714299016) (lf 1116998273120764072) (lf 132506990739664) (lf 16643981379)) (node (lf 35736342749213) (lf 118211393151111) (lf 1056863) (lf 35736342749213)) (node (lf 32438747488267) (lf 48934106587207) (lf 9664118800) (lf 32438747488267))) (node (node (lf 92919001391241) (lf 133602810945683) (lf 16712081641) (lf 11677384750)) (node (lf 10182981059645284720658) (lf 35738221977629) (lf 134156727763122) (lf 15435874394)) (node (lf 319523) (lf 58829040082955) (lf 3293449) (lf 319523)) (node (lf 11879686315) (lf 1777879) (lf 10200989720) (lf 11879686315))) (node (node (lf 13624500363) (lf 16443187381) (lf 129207784521898) (lf 14362001462)) (node (lf 711652314142883974) (lf 105565599940766) (lf 7986896983) (lf 133057014022256)) (node (lf 56628540153895) (lf 114912858300559) (lf 3350935) (lf 56628540153895)) (node (lf 11879702699) (lf 6376087631) (lf 11677319196) (lf 11879702699))) (node (node (lf 113810124955787) (lf 66524816023607) (lf 7449927759) (lf 131953878499386)) (node (lf 50031738724379) (lf 614467) (lf 136904768684216) (lf 50031738724379)) (node (lf 3825541159) (lf 1712273) (lf 3342701) (lf 3825541159)) (node (lf 62125695688721) (lf 133056343859362) (lf 102265185058846) (lf 62125695688721)))) (node (node (node (lf 1335443) (lf 8855301943827497287824) (lf 127008761233574) (lf 14362632278)) (node (lf 5570453523) (lf 549472143847866410) (lf 1085497268139327664) (lf 128656685744206)) (node (lf 18143888220177) (lf 1777863) (lf 974959) (lf 18143888220177)) (node (lf 129204361732267) (lf 4353854987594686316566) (lf 117657408552976) (lf 129204361732267))) (node (node (lf 1138699) (lf 1089970077883973778) (lf 1925227) (lf 117659421818926)) (node (lf 30238650343447) (lf 11658630518499183001628) (lf 13724904574675183108148) (lf 16643981402)) (node (lf 1368227) (lf 129206509461643) (lf 3227941) (lf 1368227)) (node (lf 12685025453) (lf 14564384921) (lf 113259898847256) (lf 12685025453))) (node (node (lf 1171471) (lf 65424767508531) (lf 16175177963) (lf 15704342582)) (node (lf 3246879176145877778440) (lf 576496490458316848) (lf 7986667575) (lf 3246879176145877778440)) (node (lf 56628540137479) (lf 114363102445710) (lf 3342661) (lf 56628540137479)) (node (lf 11879702671) (lf 6375989279) (lf 13825064988) (lf 11879702671))) (node (node (lf 6420178585566483398790) (lf 66524816023605) (lf 1974385) (lf 117660629778496)) (node (lf 270233571774644244) (lf 1630279) (lf 8255332411) (lf 270233571774644244)) (node (lf 7046897705) (lf 50033618231379) (lf 3228021) (lf 7046897705)) (node (lf 62126769446953) (lf 893029) (lf 10603937822) (lf 62126769446953)))) (node (node (node (lf 11208302727) (lf 63225878454323) (lf 13282196222757368004648) (lf 15704342563)) (node (lf 12013707411) (lf 12550824107) (lf 4501537042520553046066) (lf 14362034262)) (node (lf 10805829785) (lf 1908945) (lf 8658034801) (lf 10805829785)) (node (lf 129205167022219) (lf 972895731106496662) (lf 131951059927056) (lf 129205167022219))) (node (node (lf 9597722763) (lf 7852171315) (lf 4501501008774590709802) (lf 128654538260526)) (node (lf 30238650327059) (lf 12953559221) (lf 16443662517) (lf 16643981413)) (node (lf 10773348927599370633250) (lf 5436448843) (lf 3211559) (lf 10773348927599370633250)) (node (lf 1433647) (lf 16711884953) (lf 126454038577176) (lf 1433647))) (node (node (lf 25840603750411) (lf 531455546046595094) (lf 131957302050988) (lf 105565599039546)) (node (lf 7969714099905612644488) (lf 12953559225) (lf 70926620893241) (lf 7969714099905612644488)) (node (lf 127005338443943) (lf 1513271052884082704) (lf 3162467) (lf 127005338443943)) (node (lf 792729753094504590) (lf 14497218720) (lf 15435874332) (lf 792729753094504590))) (node (node (lf 7600842271574514024582) (lf 106115288703129) (lf 4722875450107926216784) (lf 128655746220096)) (node (lf 10805829783) (lf 12027736546106338197510) (lf 2007277) (lf 10805829783)) (node (lf 12416589993) (lf 63228026183699) (lf 3187075) (lf 12416589993)) (node (lf 132504104607919) (lf 4353927054535982596166) (lf 133051511095326) (lf 132504104607919))))) (node (node (node (node (lf 155659) (lf 106114751733905) (lf 128108608643239) (lf 1335350)) (node (lf 88520417992841) (lf 136902151184537) (lf 132507057856689) (lf 15704342595)) (node (lf 1318945) (lf 14430036103) (lf 1056891) (lf 1318945)) (node (lf 1400875) (lf 5704933397) (lf 86871082516496) (lf 1400875))) (node (node (lf 13355901063) (lf 92487031301390908245950482) (lf 16712016103) (lf 16241680498)) (node (lf 14161240211) (lf 35738222026781) (lf 133605898215603) (lf 133055269191766)) (node (lf 12953329817) (lf 1044953874766020744) (lf 3285391) (lf 12953329817)) (node (lf 4094009387) (lf 66526426882133) (lf 10200834072) (lf 4094009387))) (node (node (lf 11476787339) (lf 16443154611) (lf 129758144512202) (lf 12885426230)) (node (lf 118207768879239) (lf 1532079) (lf 8121147479) (lf 131957099724906)) (node (lf 1368103) (lf 61028197556295) (lf 3277107) (lf 1368103)) (node (lf 495422350444281870) (lf 549490837693218842) (lf 10603446300) (lf 495422350444281870))) (node (node (lf 113809185431687) (lf 66524279136309) (lf 7449960551) (lf 12483076154)) (node (lf 17044376608787) (lf 106115557105825) (lf 136905574121688) (lf 17044376608787)) (node (lf 1035923583015338118) (lf 14027448465) (lf 3309929) (lf 1035923583015338118)) (node (lf 26941189333009) (lf 106994141370980030466244642) (lf 10940039198) (lf 26941189333009)))) (node (node (node (lf 1335431) (lf 7084346957107568115856) (lf 1044962122311188646) (lf 12886237248)) (node (lf 7674638256168252850312) (lf 1116994424494424216) (lf 132506990739632) (lf 117661569302606)) (node (lf 18144022437905) (lf 127007486173319) (lf 1007735) (lf 18144022437905)) (node (lf 58827831894059) (lf 4353854988144777773126) (lf 102264245534736) (lf 58827831894059))) (node (node (lf 11342585993) (lf 133603213598867) (lf 136905372803241) (lf 102266258800686)) (node (lf 12080816274) (lf 35738221912093) (lf 1099011914909499570) (lf 15704342618)) (node (lf 352291) (lf 58829979639883) (lf 3293461) (lf 352291)) (node (lf 12684992683) (lf 16711885015) (lf 102264782405656) (lf 12684992683))) (node (node (lf 15944059559947) (lf 16443220149) (lf 1941613) (lf 737334)) (node (lf 963853893275631750) (lf 1581121) (lf 7986896951) (lf 136355548954736)) (node (lf 30239724199943) (lf 113813078204559) (lf 3178821) (lf 30239724199943)) (node (lf 97318524510351) (lf 6376087583) (lf 442396) (lf 97318524510351))) (node (node (lf 113811198697611) (lf 31339772715033) (lf 7449927727) (lf 133053390143546)) (node (lf 50031738740763) (lf 680003) (lf 1121530463204868280) (lf 50031738740763)) (node (lf 7046766631) (lf 16174948497) (lf 3244399) (lf 7046766631)) (node (lf 35737416605713) (lf 133056612294818) (lf 105563719991326) (lf 35737416605713)))) (node (node (node (lf 89070240874630) (lf 1466419) (lf 1908841) (lf 737315)) (node (lf 3025491222364862709779) (lf 549472143847866394) (lf 1990771) (lf 131955220676686)) (node (lf 35736342732825) (lf 1908935) (lf 974943) (lf 35736342732825)) (node (lf 129205167038635) (lf 119311441748119) (lf 9664413712) (lf 129205167038635))) (node (node (lf 2885787659) (lf 1089973376418857106) (lf 4501501009324950700106) (lf 11677679662)) (node (lf 47830836387863) (lf 12953559227) (lf 13724918087123332661300) (lf 15704342629)) (node (lf 1400995) (lf 15705161931) (lf 3260709) (lf 1400995)) (node (lf 11879686285) (lf 136903762043033) (lf 117657945423896) (lf 11879686285))) (node (node (lf 25840603766799) (lf 65424767508519) (lf 132507057873069) (lf 16107044918)) (node (lf 101715631349911) (lf 576496490458316832) (lf 2039929) (lf 101715631349911)) (node (lf 88858040197222780681601030) (lf 113813011087502) (lf 3293511) (lf 88858040197222780681601030)) (node (lf 11745452199) (lf 1777873) (lf 14362001436) (lf 11745452199))) (node (node (lf 7600842263877932630150) (lf 66524816023593) (lf 70926084186193) (lf 12885639232)) (node (lf 270233571774644236) (lf 56630687948871) (lf 8255266907) (lf 270233571774644236)) (node (lf 11879653543) (lf 63228026200147) (lf 3277173) (lf 11879653543)) (node (lf 62126769446929) (lf 958565) (lf 126454441230366) (lf 62126769446929)))) (node (node (node (lf 10134610055) (lf 32439284424723) (lf 13282196226605860028456) (lf 15704809578)) (node (lf 14161191059) (lf 846779546229620890) (lf 4501537042520552914994) (lf 14362124374)) (node (lf 10805829777) (lf 1712265) (lf 8658034753) (lf 10805829777)) (node (lf 6862972516324592599178) (lf 118761685926038) (lf 133050571571216) (lf 6862972516324592599178))) (node (node (lf 10403029131) (lf 4094107701) (lf 130307900334283) (lf 131953073193006)) (node (lf 30238650327047) (lf 12953559213) (lf 16712114357) (lf 128658296356966)) (node (lf 1417385) (lf 7315497035) (lf 3326247) (lf 1417385)) (node (lf 61026184060971) (lf 16711884953) (lf 128653061865496) (lf 61026184060971))) (node (node (lf 25840603750407) (lf 531454995955236886) (lf 7584211051) (lf 12482797626)) (node (lf 7969822190145161576596) (lf 12953526449) (lf 4722911483303528562744) (lf 7969822190145161576596)) (node (lf 127004935774343) (lf 1712335) (lf 3228003) (lf 127004935774343)) (node (lf 1450033) (lf 1859683) (lf 15704342556) (lf 1450033))) (node (node (lf 1187857) (lf 136902151184565) (lf 4722875450107926216752) (lf 131954281152576)) (node (lf 10805829775) (lf 14430101703) (lf 16443613373) (lf 10805829775)) (node (lf 15637815465) (lf 133605092909203) (lf 3219847) (lf 15637815465)) (node (lf 132503030849681) (lf 4353927054535982596134) (lf 136350046027806) (lf 132503030849681))))) (node (node (node (node (lf 9518817198302440800262) (lf 132504104607913) (lf 128108608413863) (lf 12482723875)) (node (lf 97317584773263) (lf 136901614182553) (lf 132507057660081) (lf 16107044931)) (node (lf 18144022470681) (lf 15503777927) (lf 1056887) (lf 18144022470681)) (node (lf 32438747504683) (lf 7852466261) (lf 10939924496) (lf 32438747504683))) (node (node (lf 13356032135) (lf 92487031319405306755432466) (lf 136904835915945) (lf 16643981347)) (node (lf 14161436819) (lf 33539064504349) (lf 134156727894226) (lf 136353804124246)) (node (lf 12953329809) (lf 1663051) (lf 3293443) (lf 12953329809)) (node (lf 4094042157) (lf 66526426882073) (lf 10939990040) (lf 4094042157))) (node (node (lf 13624270987) (lf 12685090997) (lf 129758144512170) (lf 548918)) (node (lf 118208171532435) (lf 1532063) (lf 8121147447) (lf 133056611369066)) (node (lf 30239724216359) (lf 4058707078566841499662) (lf 3244349) (lf 30239724216359)) (node (lf 495422350444249102) (lf 4501428942383386017818) (lf 286748) (lf 495422350444249102))) (node (node (lf 113810124972175) (lf 35737953558569) (lf 7449960527) (lf 126456320278586)) (node (lf 32437673631771) (lf 869298094524989600) (lf 136905574121656) (lf 32437673631771)) (node (lf 1384489) (lf 132505178595473) (lf 3342697) (lf 1384489)) (node (lf 35737416622097) (lf 133606435250403) (lf 95668115193886) (lf 35737416622097)))) (node (node (node (lf 1204363) (lf 8855234388183685070992) (lf 1044962122311188646) (lf 13825761358)) (node (lf 7674638256168252833928) (lf 1531963) (lf 132506990543024) (lf 13825163342)) (node (lf 35736342749209) (lf 127008023044231) (lf 1007727) (lf 35736342749209)) (node (lf 58827026554891) (lf 4353854988144777773078) (lf 105562780467216) (lf 58827026554891))) (node (node (lf 11342651529) (lf 837768498751226002) (lf 16175145129) (lf 105564793733166)) (node (lf 1237015) (lf 11658630518499585720364) (lf 133605831098546) (lf 16107044954)) (node (lf 417827) (lf 50033081278475) (lf 3178789) (lf 417827)) (node (lf 11611234445) (lf 14564384921) (lf 105563317338136) (lf 11611234445))) (node (node (lf 24740957921293) (lf 9002857885867424759956) (lf 13429720636300764741676) (lf 827446)) (node (lf 963857191810515078) (lf 35738222010417) (lf 7986798679) (lf 136355683172466)) (node (lf 56628540203047) (lf 114363102478534) (lf 3227973) (lf 56628540203047)) (node (lf 11879702695) (lf 6376054863) (lf 12482723868) (lf 11879702695))) (node (node (lf 113810124955783) (lf 66524279136297) (lf 7449731119) (lf 136351925076026)) (node (lf 86871821664394) (lf 811075) (lf 8255332459) (lf 86871821664394)) (node (lf 3825606697) (lf 16174948497) (lf 3285391) (lf 3825606697)) (node (lf 62126769446957) (lf 827491) (lf 113260301500446) (lf 62126769446957)))) (node (node (node (lf 2617319431) (lf 32439284441139) (lf 66528037642343) (lf 1335386)) (node (lf 10134659219) (lf 549472143847800858) (lf 67627817787443) (lf 133054732320846)) (node (lf 35736342732817) (lf 1630345) (lf 909407) (lf 35736342732817)) (node (lf 129205167055019) (lf 118211661586583) (lf 126453501706256) (lf 129205167055019))) (node (node (lf 5033517067) (lf 1482805) (lf 4501501009324950700074) (lf 11677769774)) (node (lf 47830433718279) (lf 12685107381) (lf 16712114419) (lf 16107044965)) (node (lf 1466531) (lf 13826089098) (lf 3309861) (lf 1466531)) (node (lf 15906250925) (lf 2040025) (lf 10201284632) (lf 15906250925))) (node (node (lf 43432789811215) (lf 531455546046693414) (lf 15906726061) (lf 16241279030)) (node (lf 101715631349897) (lf 576496490458251296) (lf 66528440295481) (lf 101715631349897)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 3244369) (lf 88859811084653856798556166)) (node (lf 11745452175) (lf 1777825) (lf 737308) (lf 11745452175))) (node (node (lf 7600842271574581174410) (lf 66524816023577) (lf 70926084153425) (lf 12885729344)) (node (lf 1302559) (lf 47834057990151) (lf 8255266875) (lf 1302559)) (node (lf 12416524455) (lf 63228026216531) (lf 3342709) (lf 12416524455)) (node (lf 132503030849709) (lf 1892455) (lf 128653464518686) (lf 132503030849709)))) (node (node (node (lf 11208351879) (lf 63225878470707) (lf 136905372803303) (lf 16107044899)) (node (lf 10403111059) (lf 1548349) (lf 4501537041969656250418) (lf 126458199326806)) (node (lf 12953329823) (lf 1908953) (lf 8657969217) (lf 12953329823)) (node (lf 8633859947400709554314) (lf 118761685827734) (lf 136349106503696) (lf 8633859947400709554314))) (node (node (lf 11476770955) (lf 12416622771) (lf 130307900334251) (lf 133052584837166)) (node (lf 47832447049751) (lf 1581243) (lf 136355885498548) (lf 131956831289446)) (node (lf 1482921) (lf 7315529805) (lf 3162411) (lf 1482921)) (node (lf 61026184060967) (lf 549490837693284426) (lf 131951596797976) (lf 61026184060967))) (node (node (lf 43432789794823) (lf 1515577) (lf 7584211047) (lf 113262180548666)) (node (lf 7969822186296669536392) (lf 12953526433) (lf 4722911483303528431672) (lf 7969822186296669536392)) (node (lf 127005338427527) (lf 16174948559) (lf 3342691) (lf 127005338427527)) (node (lf 35737416622125) (lf 63229100089443) (lf 16107044892) (lf 35737416622125))) (node (node (lf 44533509398537) (lf 136901614280857) (lf 4722875450107926020144) (lf 133053792796736)) (node (lf 10671579279) (lf 15503843527) (lf 2007229) (lf 10671579279)) (node (lf 12416524425) (lf 14363025554) (lf 3244417) (lf 12416524425)) (node (lf 106114751766673) (lf 4353927054535982366758) (lf 11677319203) (lf 106114751766673))))) (node (node (node (node (lf 1138823) (lf 132503030800529) (lf 127558852821190) (lf 12483584058)) (node (lf 7674566190327676371080) (lf 864792845361676440) (lf 132506789224625) (lf 16241279043)) (node (lf 18144022470673) (lf 127008023109831) (lf 1056879) (lf 18144022470673)) (node (lf 58827026571307) (lf 1761367) (lf 95667175669776) (lf 58827026571307))) (node (node (lf 1188972293469052934) (lf 133603213615283) (lf 15638257833) (lf 16644333688)) (node (lf 15944596496403) (lf 33539064438813) (lf 134156727894194) (lf 827482)) (node (lf 864779649745617040) (lf 50033081294923) (lf 3350935) (lf 864779649745617040)) (node (lf 7315365933) (lf 66526426865689) (lf 95667712540696) (lf 7315365933))) (node (node (lf 13624369291) (lf 12416622741) (lf 129758144315562) (lf 13825065014)) (node (lf 118208171532423) (lf 1433759) (lf 7986896999) (lf 136355146301546)) (node (lf 56628003282983) (lf 4058707078566841466894) (lf 3277117) (lf 56628003282983)) (node (lf 495421800352890894) (lf 6376087639) (lf 1335324) (lf 495421800352890894))) (node (node (lf 113811198713999) (lf 35737953558553) (lf 7449960495) (lf 128655343566906)) (node (lf 50029859676187) (lf 581699) (lf 136905573990584) (lf 50029859676187)) (node (lf 3288670247) (lf 1974481) (lf 3244397) (lf 3288670247)) (node (lf 62126769446959) (lf 128658297348258) (lf 10603642910) (lf 62126769446959)))) (node (node (node (lf 1335435) (lf 8855301943827497320592) (lf 127558852591782) (lf 14362001443)) (node (lf 1204243) (lf 67623924949035) (lf 132506722107568) (lf 126457662455886)) (node (lf 35736342749201) (lf 1712327) (lf 1007711) (lf 35736342749201)) (node (lf 90068884532266470469812234) (lf 4353854988144777674774) (lf 113259361976336) (lf 90068884532266470469812234))) (node (node (lf 756688309946753158) (lf 1089973376486105250) (lf 16712016041) (lf 113261375242286)) (node (lf 17044108140563) (lf 11658617006051033448476) (lf 2007157) (lf 16241279066)) (node (lf 811043) (lf 58829174300683) (lf 3195173) (lf 811043)) (node (lf 15906218155) (lf 16711885015) (lf 10201096216) (lf 15906218155))) (node (node (lf 11543879818) (lf 31339772796967) (lf 13429734148748914294828) (lf 15435874358)) (node (lf 1253401) (lf 292766964886405152) (lf 7986798647) (lf 1253401)) (node (lf 56628003266567) (lf 114363102478478) (lf 3293509) (lf 56628003266567)) (node (lf 97318524477583) (lf 6376054815) (lf 12885426204) (lf 97318524477583))) (node (node (lf 113811198828687) (lf 66524279136281) (lf 110620845065368920025317422) (lf 113262583201856)) (node (lf 144131132739452940) (lf 1459221260487196738) (lf 8255332443) (lf 144131132739452940)) (node (lf 7046832169) (lf 1728595) (lf 3178869) (lf 7046832169)) (node (lf 35737416572945) (lf 860261) (lf 117658348077086) (lf 35737416572945)))) (node (node (node (lf 9597689991) (lf 63225610018867) (lf 13282160193960349040680) (lf 15436374118)) (node (lf 10403094675) (lf 549471593488007194) (lf 4501537042520553046098) (lf 136353267253326)) (node (lf 35736342700049) (lf 1777873) (lf 576527830432464990) (lf 35736342700049)) (node (lf 129204361715851) (lf 118761685926086) (lf 128652524994576) (lf 129204361715851))) (node (node (lf 2730307288387953983499) (lf 4094074931) (lf 4501501009324950503466) (lf 126455514972206)) (node (lf 47832447000599) (lf 12685107373) (lf 136905641320629) (lf 16241279077)) (node (lf 1859747) (lf 15705137290) (lf 3326245) (lf 1859747)) (node (lf 15906218125) (lf 1777817) (lf 10201374744) (lf 15906218125))) (node (node (lf 43433863553039) (lf 531455546046693398) (lf 16175177901) (lf 16643981366)) (node (lf 6789122479188201341064) (lf 576496490189815840) (lf 66528305946681) (lf 6789122479188201341064)) (node (lf 88859811120682653817520134) (lf 62127843434513) (lf 3318163) (lf 88859811120682653817520134)) (node (lf 11745419407) (lf 1712289) (lf 827420) (lf 11745419407))) (node (node (lf 7600842271574581174406) (lf 66524279021593) (lf 70926084153393) (lf 126456722931776)) (node (lf 88521357582479) (lf 56630687883271) (lf 8255135803) (lf 88521357582479)) (node (lf 15637749927) (lf 50033618214931) (lf 3252619) (lf 15637749927)) (node (lf 132503030849705) (lf 57731273252903) (lf 131951999451166) (lf 132503030849705)))) (node (node (node (lf 13355835527) (lf 63225610002451) (lf 16175145191) (lf 16107462768)) (node (lf 12013723795) (lf 35738222026805) (lf 134706483716307) (lf 128657222615126)) (node (lf 106113677861009) (lf 1777801) (lf 1729453183464243264) (lf 106113677861009)) (node (lf 8633913990596238000266) (lf 118211594469526) (lf 10200776728) (lf 8633913990596238000266))) (node (node (lf 13624254603) (lf 12685058227) (lf 130307900137643) (lf 136351119769646)) (node (lf 118207768879251) (lf 1581231) (lf 8121147507) (lf 133056342933606)) (node (lf 1482925) (lf 1695823) (lf 3244331) (lf 1482925)) (node (lf 61026049810471) (lf 423388398255423514) (lf 133051108442136) (lf 61026049810471))) (node (node (lf 43433863667727) (lf 35737953558581) (lf 7584211023) (lf 117660227125306)) (node (lf 7969822190145161576584) (lf 12953460897) (lf 4722911483302723125304) (lf 7969822190145161576584)) (node (lf 783718705347707014) (lf 14027448465) (lf 3211625) (lf 783718705347707014)) (node (lf 62125695688749) (lf 106993846205060452603936802) (lf 16241279004) (lf 62125695688749))) (node (node (lf 1771031555610981269512) (lf 106115288604825) (lf 4722875450107657584688) (lf 136352327729216)) (node (lf 10671546511) (lf 13893165191) (lf 1941693) (lf 10671546511)) (node (lf 15637881001) (lf 16242073746) (lf 83572547584016) (lf 15637881001)) (node (lf 132504104607917) (lf 4353927053985891008550) (lf 11678277678) (lf 132504104607917))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b3e0f481f30c59 0x1b3c2c381e70b19 0x117422f868e8d9f 0xd4c187834e8da3) (w 0x1b5617883968da7 0x11fa36bc4c107f1 0x118431b46d98d9e 0x11ac31d46db8d7a)) (q (w 0x70a36dc6db08ba 0x79416b46dd80a6 0x1b860a683fe8dbf 0xb5a371c2a305a9) (w 0xf9420346e583e6 0x1ba613a82d68dcf 0x952375c4f70a2d 0x6c1a846ed84d2))) (q (q (w 0x1bc618b83508ddf 0x113429885770acd 0x159e0a681c0889b 0x1772379c1e705ad) (w 0xd7c1a646f58546 0x1be6061839c8def 0x1bee27984f50cc1 0x1bf622d84630d79)) (q (w 0x1bfe31f84c30c61 0x1c0626184d10cad 0x1c0435284c50c91 0x1304262864e8e07) (w 0x195c26786c08e0b 0x105436c47058e0a 0x1c1e0c581c28db3 0x4a384c5e50bd2)))) (q (q (q (w 0x1502385c1350456 0x88c29685418af2 0xc5c1ce42238272 0x10541fe470d861e) (w 0x1c4620a84de8e1f 0x1402389c23d0459 0x122238ac1ab035e 0x12d4254471788a2)) (q (w 0x1c6e1db83d88e33 0x179238ec36107b1 0x191a38fc2c1057e 0x362390c62900de) (w 0xf62391c0c10762 0xf1c2f8472586ce 0x185630a80128e4f 0x4a305c60b0025))) (q (q (w 0x149c2a846078c0e 0xf622a8c53705de 0xc1c1a6472986b6 0x1cb61db87288e57) (w 0xf3434c472f8d1a 0xf3c34547318792 0xf342f747338bda 0x191a399c73307a2)) (q (w 0x190a39ac697098a 0x17ba39bc67109a2 0x4a39cc5e709a2 0x9a435246038c06) (w 0x150a39dc6710c92 0x148e29982250a46 0x17ea308c6110281 0x1c0a39ec5ef0986))))) (q (q (q (q (w 0x17ea39fc3ad0772 0x17b23a0c5e7098a 0x14da3a1c5f708be 0x139a293c1390a4e) (w 0x1d161dc8537896a 0x1d1e33f84bf0cf9 0x1d2632184c50cfd 0x129a226c44d0271)) (q (w 0xf94222474b896a 0x1d3e1b385f68e9b 0x1d462f5851b0bf5 0x1a923a9c3750781) (w 0x12d427147558a36 0x146428e867e8eaf 0x1a8420e869c8eb3 0x18dc20e863a8eb7))) (q (q (w 0xd3402280708ebb 0x13dc355475f86a2 0x17ba37dc6fb0cce 0xf2c34c47278e4e) (w 0x17d2393c727079e 0x17b23b0c5f708b6 0x1aa23b1c5f308d2 0x17d23b2c6bf06ea)) (q (w 0x17623b3c5ed08ca 0x19aa3b4c6650546 0x19ba3b5c5df0546 0x17fc009476d88da) (w 0x183630680128bff 0x1dbe2fc83dd0be9 0x123a3b8c30f091d 0x122a3b9c17302ee)))) (q (q (q (w 0x1b0a3bac48d0632 0x123a3bbc46308ba 0x18ea3bcc317063a 0x18e23bdc6c308ce) (w 0x1dee3bd846108b6 0xd423bec0b704b1 0x142436f477f8616 0x1e0e10e82928f03)) (q (w 0x82a3c2c30906a1 0x534354478782f2 0x15e429047898c96 0x4e4002852d0a43) (w 0x6360c3818d0f17 0x7123c6c0b104b1 0x7940e2478f83b6 0x1b1c13486788f23))) (q (q (w 0x1e5601183508f27 0x9623cbc26f04b1 0x40c169479984ce 0x1e7610982568f37) (w 0x17023cfc1db05ad 0x18fa3d0c26704d2 0x18b23d1c66d0316 0x9623d2c62904d2)) (q (w 0x9bc26e47a7829a 0x1eae0a681c68f53 0x11221f4c13707d1 0xb5a3d6c043008a) (w 0x7a423f47af84d2 0x1ece22884448f63 0xb4a3dac4af0931 0x87412a47b78546)))))) (q (q (q (q (q (w 0x1eee13485ea8f73 0x70a3dec44b08f9 0x14543d547bf83d2 0x1f0e0a681c48f83) (w 0x9bc3e2c0b104ad 0x1f2610e82568f8f 0x11623e5c0ad04b1 0x107c2444485890a)) (q (w 0x1f3e14e82d48f9b 0x1f46036806f0bfd 0x1f4e31d81e50b31 0x1f4a3eac1b903ce) (w 0xf1c33947d38d9e 0x9bc33f47d78ce2 0x1f6e17d839c8fb3 0xc1c1a947dd8752))) (q (q (w 0x1f7e1ad866e86a7 0xe6a3f0c2fb0699 0x11c19b47e38622 0xf1c3ee86708fcb) (w 0xf2433947e78ce6 0x1f8e3f1839e8fd3 0x19ba3f5c5130f2d 0xf623f3c7e90fce)) (q (w 0x4ec10747e98752 0x15c0e1420f8422 0x1fb610e849a8423 0x17ac3f380f907b1) (w 0x11ea3f3c6730796 0x5343f547ef882a 0x1fc611e82868fd7 0xf243ef83a90fcd)))) (q (q (q (w 0xf6c21947df8ce6 0x1f5e3ef87d68867 0x4a3efc3610699 0x14842a545a58b4a) (w 0x1e2a290c2ef000a 0x1ac22a5c2150436 0x191a3f3c6970792 0x16d23f9c64b0792)) (q (w 0x129a3fac5b10792 0xf1c34547f787b6 0x4e2398c7310d1a 0x53412d45518aa2) (w 0x197c1e386608ff3 0x1a6407485d28ff7 0x1a741e386a88ffb 0x18c41e386328fff))) (q (q (w 0x16cc1e385b49003 0x1a841e386ac9007 0x1be61d886f8900b 0x138a403c50305a5) (w 0x139a404c42f075e 0x1622405c4e302fe 0x203e314880d80a6 0x1254291c5230271)) (q (w 0x142c1c642398472 0x13dc3a944958a1e 0xc9c19685208a1f 0xc64187840e9023) (w 0x20561f284a49027 0xb4a40bc0e50529 0x147428b48198a36 0x2076102848a9037))))) (q (q (q (q (w 0xf0a40fc41d091d 0xdc4290482181d6 0x39c1e1452186ee 0x10e2411c4f30656) (w 0x41c2cf48258656 0xc1c1cf48278afe 0xd4400e875e9053 0x20b623685169057)) (q (w 0x18ea417c4c10a2d 0xe3a418c51908a2 0x11a428b4833817a 0x105436b48358c6e) (w 0x1b5e31b863b0db6 0x179241bc1230e59 0x1b6c28b4839858a 0x20f607482929077))) (q (q (w 0x8e1cb80230735 0x145a3d4c3a50f51 0xe3a41fc629099e 0x3ac1e048418166) (w 0x2116179838a9087 0x13a2423c3250779 0x2126212840902ea 0xbba425c4d10c51)) (q (w 0x1074271454d8a9a 0x9bc09185a6909b 0x111a3d2c6290f4a 0x3ac14b484f864a) (w 0xbbe2a782ee90a3 0xfe41ff816b0835 0x153e02a834482d7 0x95a429c055068d)))) (q (q (q (w 0x20e43154855817a 0x208627b88209073 0x1b5a42bc2f307f1 0x3a441c46d785e6) (w 0x1b5c31b483981ce 0x110c02483348daf 0xc1c1cb4859888a 0x217620e848890b7)) (q (w 0xb5a42fc0e70781 0x4dc1f3486184ce 0x57e098815e87cf 0xfaa0b1c13102c5) (w 0x4d411843eb826e 0x66e099819a8463 0x6720cfc133033d 0x4c40b0419d8266))) (q (q (w 0x8ce09a823282c3 0x8b2117c135045d 0x4d4389422d826a 0x1f4e16587d28e27) (w 0x105a3e8c0690fa1 0xfcc258441787de 0x63e095818e8963 0x106a20cc3ef0831)) (q (w 0xfcc259441b87de 0x89609682248967 0x113a0a9c12902a5 0x4a40ab444f87e2) (w 0x556094815482af 0xf82173c2e705f1 0x4bc1ef42f9825e 0x4be09783e287bf))))))) (q (q (q (q (q (q (w 0x8e2111c12d0445 0x117436c423987e6 0x636095818c87c3 0x1482174c2e91021) (w 0x134441942eb85d6 0x14861e8885287c7 0x1236cc4d10a2d 0x14b409c40058a4a)) (q (w 0x14b629781388a4b 0x4e2297c5310271 0x14d409c45318a66 0x11be2b5846e8273) (w 0x156228fc57d0a3d 0x15e429e45338af2 0x14b62bd852c8a6b 0x158229ec5770ab5))) (q (q (w 0x15dc2b845598aee 0x14be2bb852e8ab7 0x14c22a6c5770a99 0x155c29445318ada) (w 0x14ae2ab852a8a53 0x122a9c5570aa5 0x155c17740058aae 0x14ee2a4853a85df)) (q (w 0x4a098c1310025 0x4cc0094137826e 0x4d609a80128267 0x4a2a4c5e30025) (w 0x188c00945578c2e 0x15ae30f80128ac3 0x4a2b6c5c70025 0x186c00945718c4e)))) (q (q (q (w 0x4e2c280128aef 0x502005c00b0281 0x440a0400f801e 0x50617682f88023) (w 0x4ba17cc2ed07bd 0xfb40a0412f85da 0xbb61f682f88283 0x1bb2097c3ed025d)) (q (w 0x4b411c42f9898a 0xf7e1e588208473 0x1f1a1f0c51907c1 0xf3c1f14579898a) (w 0x143e1e3850e87c7 0xd322bdc3a305dd 0x2c09a457d85e2 0x118c28b4585801e))) (q (q (w 0x178e27985168b8f 0xef230bc7d106a1 0x294253461b8656 0x12d4252461f86fa) (w 0x189e23285e28c47 0xcda376c4650a2d 0xd441a687d1808a 0x20ce37686389023)) (q (w 0xbaa429c8390785 0xd5c2a7486385ea 0x21963cf848c8a9f 0x17fa433c4c50a2d) (w 0x21a600780110016 0x103a219c44b0865 0x84c3fb486b8286 0x21b627a85168fef))))) (q (q (q (q (w 0x145a437c3dd092d 0xba2438c4bf09de 0x13bc3a942e986f2 0x217e42f85e490e7) (w 0x217a43ac83910e5 0x3a41e0485f823a 0xe94059838c90ef 0x21ee22f851690f3)) (q (w 0x1f2243ec7a505ad 0xdd443c487f8162 0x169c08e85e5097e 0x9d438848798246) (w 0x114442c47118c6e 0x14b42af84169103 0x157e1ba8844882f 0x18ea422c0450bfd))) (q (q (w 0x97416b488390f6 0x221e25f86ec910b 0x21ea442c88509cd 0x222e25f888989de) (w 0x18a2446c4ef0779 0xdbc30d488f898a 0x224e25c88689123 0x15a244ac36f0779)) (q (w 0x2841bf45698a4e 0xc0444bc39d072e 0x226e18084069133 0x122244ec3010739) (w 0xe7244fc313061e 0xf9422148a18182 0x229625c84a69147 0x227a2b2c5270ac9)))) (q (q (q (w 0xc041cb48a788a2 0x22ae0b9815e9153 0x22b620883130811 0x2162457c4f90949) (w 0xc341ce48b187ca 0x22d611f82309167 0x1c5a45bc89f072d 0x18b245cc317063a)) (q (w 0x22e445b48bb857a 0x89c25348b788a2 0x115443488bd8972 0xc043738859084e) (w 0x127c28048bf87ca 0x221c31f449f90b2 0xcd4006837c910f 0x230e18788969183))) (q (q (w 0x1c92417c45f105d 0x230c1ec48c59172 0x18c4464c3a9118f 0x18f42e4863310ea) (w 0x222e445863a90eb 0x2164465c41f07d1 0x221a466c4510e2e 0x221e31e863309de)) (q (w 0x221c31c88cd1115 0xcfc43a83d70c66 0x214a43ac63f0c7a 0x231431c84f30656) (w 0x18da443c6330b92 0x189c31c86e7105e 0x18fc1ec8319061e 0x221c31d88750c66)))))) (q (q (q (q (q (w 0x2d429d8152905f 0xe3c2ae827704de 0xbcc09784df07fa 0x1b9c31b86d7082a) (w 0x21d4249863f0862 0x169c419863b08be 0xedc188831d0c62 0x221c41783a10752)) (q (w 0x18dc15e83e0816b 0xc641b4830f0dce 0x18ea0a9c63b06aa 0x169c37388bb0e22) (w 0xe841db8311063a 0x18ac31c815307b2 0x18fc05a84f709e6 0x223c44388750c66))) (q (q (w 0x107c38b40b58c7e 0x119431b863902a7 0x224c280427788d2 0x129c115837c8a77) (w 0x22c41f284f9094a 0x38404a80aa8daf 0xd5c1f0409581be 0xf8615b886881c3)) (q (w 0x1b9a388c32b0689 0xbcc31b847f0826 0x161c1ab852105e2 0x21d409181210d9e) (w 0x18ea417c45f016a 0xf5c28b845f04ee 0x9de31f888f016a 0xb5a419c45110c9)))) (q (q (q (w 0x40c41988878fa6 0x9dc279863907ae 0x18b413a811b0c66 0x4642d3863f023a) (w 0x76c43e4833816a 0x18b431d8451091a 0x40c31f8123105e 0x13cc31c80b507ae)) (q (w 0x18cc41985e504ee 0xbcc36b8636905f 0x169c1d280b3071e 0x18fc19f8387105e) (w 0x13cc31c850b10ea 0x179413b84f70c56 0x82a36bc6331066 0x10b424f848d056e))) (q (q (w 0x20be2288717116e 0x161c41780e10c75 0x22fc31b81230242 0xad41f040e1867e) (w 0x1c5c45b842d093e 0x149c2ba482f88a2 0x8dc1c284b1034a 0x137c16982d70292)) (q (w 0x2c412c825709b6 0x17f431a862904ea 0x169c28581030926 0x105441985e501c2) (w 0x2d41eb882f0c76 0x1b5c31888bf0c6e 0x13dc31584f30c72 0xcfc43a863304ee))))) (q (q (q (q (w 0x13dc31588bb0c7e 0x22ca05ac63304ee 0x132c31440e1818e 0x101c012815e84ef) (w 0x20be42486d78812 0x226a419c423080d 0xc4420348758846 0x222e14184e890fb)) (q (w 0x84447c17502bd 0xc04274839d081a 0x224e29c8154881b 0x21a444681a9109d) (w 0x122c27484bb02f2 0xdd4228841d109a 0x13bc05a84c91106 0x18ca441c63d0c66))) (q (q (w 0x222631d863d1112 0x10ac245817909d1 0x6a4105489b88a2 0x11a422f875c9177) (w 0x115421788688ebb 0x13244418834917f 0x20d631e863309de 0x20d43188313112d)) (q (w 0x233e1b387169107 0x18da441c8831112 0x18c444184c71132 0x1bb241ac63d106a) (w 0x18cc31c863d09de 0x9de31e8277106a 0x157a174c37305d1 0xed405a455f898e)))) (q (q (q (w 0x133c314427784ee 0xe5a441c637106b 0x212c31848898626 0x12dc11384a89097) (w 0x234e22b850091a3 0x12921f0c24507c1 0xf9443a461f8c3e 0x18dc3ae883e90eb)) (q (w 0xed425a84e30846 0x3223aec0b504ee 0xdf4076839d000e 0x10f414d82c50146) (w 0x8f4253827d0952 0x18ac1f08501117e 0x202c273875d09ee 0x12d427186330626))) (q (q (w 0x1d7605a8277076a 0x18e427988350dd9 0x108c31b86330eba 0x9dc1da84b509c6) (w 0xc942be40b5816a 0x15f6188834c84ef 0xe72376c1af0335 0x17fa377c3090dde)) (q (w 0x14023aec06300c2 0x74447483588aa 0x22fe27c84e2907f 0x1cac377884506a1) (w 0x171c31b4845860e 0x2114050839c8b8f 0x225a422c85b060e 0x10c1a748d585f6)))))))) (q (q (q (q (q (q (q (w 0x235e19884490087 0x211a46cc00702bd 0x7c429348db86ea 0xc4c1a641ed83da) (w 0x237e198834e91bb 0xbfc2ffc75d0bfe 0x23863ae835f06a2 0x12d41f288750c3d)) (q (w 0x1f861ae87e090eb 0xd42471c37b0735 0x1f46183872b0fa2 0x8b2472c2fb1021) (w 0x108440e48e7847e 0x23a62288774903b 0x216a475c42309c5 0x23b6183839d0142))) (q (q (w 0x1e12477c26f0c51 0x101a2ffc5ff0eba 0x12bc24d475d863a 0x109414284e88937) (w 0x20ce17e88328f0b 0x2282478c3750719 0xdec1cb48a18762 0x211c1a648f385f6)) (q (w 0x132405988f0908f 0x132446a863091eb 0xdfc1cc48f78926 0xbec3af80090036) (w 0xbec377875e91f3 0xbec479861711f7 0x23f617d83968c2f 0xc4431888db0699)))) (q (q (q (w 0x2d4317835b0752 0x236e319863d09de 0x23fe18888b91021 0x18cc27788991075) (w 0x18bc46d863d11ee 0xbf44234901816a 0x18c41ba85170db6 0x23dc31984ef1202)) (q (w 0x18bc1ad88db0c7a 0x22fc2444847816a 0xd6c46d89018852 0x240e05a862f108e) (w 0x21e408e88f90c61 0x111404281a90416 0xc4c24683e906a2 0x233c228841f085a))) (q (q (w 0x236c1ec863d0c66 0x2d4317884706b6 0x171a423c9030c7e 0x211c31c881105fa) (w 0x18f427788db11ee 0x18cc05a862f06b6 0xed4477863e908f 0x105426f83b70b4e)) (q (w 0xd6c40886e70c6e 0xe8431d80b50c5e 0x1bfc31f8311063a 0x21e642383b50752) (w 0x21d436d88830a2d 0x211431b4883908e 0x1bfe31f86ff0982 0xd3441c83250785))))) (q (q (q (q (w 0xd6c2e4863305fa 0x185a41cc0b50c5e 0x20ea2ffc8f30bfe 0x21e444186ff1072) (w 0x185e05a862f06b6 0xf841a6843b0a01 0x138c405861f0626 0xf862ff84b509ce)) (q (w 0x149404785410449 0x1b3c0f882a911c2 0x95c16b82d3034a 0xb1431685e5017a) (w 0x18ac2fe8635057a 0x18a41f0863f0f4a 0x185c42584f70c56 0x124c31985ff0c62))) (q (q (w 0xf64081863b108e 0x18bc1ad88790b92 0x212c28b408f816a 0x1dec40884f305f6) (w 0xd6c319808f0c72 0x18aa047c0b50c5e 0x128414d41f187be 0x18ac280844501da)) (q (w 0x13dc0d881a90012 0x3ec429820b0ebe 0x214192833105be 0xc4c24687df06a2) (w 0x18cc4678451085a 0x23c47f85c907b2 0x2d4317835b108e 0xbf442585c6811f)))) (q (q (q (w 0x18e440884f305f6 0x18bc1ad8633011e 0x12ec273408f816a 0xf8625d84ea816b) (w 0x217a2e3c31709c5 0xed41ec45fd86ea 0xbcc44486308bff 0xf04211836f0c6e)) (q (w 0x18bc319850307aa 0xb7427446178bfe 0x148430b83d50c6b 0x17242c380e706ae) (w 0x17fc08e81250bca 0x18fc31786330a0e 0x23c28e862d0a32 0x18a443f863c8b0f))) (q (q (w 0x18ac12e85a7096a 0xaf4274888b09c6 0xc5c18c85050e3e 0x147431f862d0b0e) (w 0x161e047863b0a32 0x1c7a30bc3b51201 0x18e419582bd03e2 0x146c316831d0e2e)) (q (w 0x14020f8c08f0c7e 0xb8c29d462b8972 0x2334246842d0352 0x18e441888cf088e) (w 0x39c1e18823064a 0xf6408e85e50b92 0x18fc28d862d03e2 0x18bc31985030c2e)))))) (q (q (q (q (q (w 0x161c1b38587011e 0x14ee1ba888c83e3 0x172404785030bf9 0x17f61b088fe8b0f) (w 0xed431f85190c76 0x18c231bc1f1011e 0x18cc31e88d50b0e 0x161e0f886370e52)) (q (w 0x161c25a82dd09cd 0x161e31b81f10e52 0x18b428e89010c75 0x161e04786370b0e) (w 0x2cc1e18277071d 0x39c47d8631074a 0x47409285a70bca 0x18fc28d862d0246))) (q (q (w 0x141428185c90b0e 0x18dc3948633011e 0x23e0f8835b03e2 0x14020f8c28109d1) (w 0x2840984277836a 0x13cc32845878042 0x194423286468b93 0x1c0c18387048c5b)) (q (w 0x117c23087208c6f 0x18fe13a86568c73 0xe7237fc3e50891 0x20c618487a58de2) (w 0xb5241cc1f305a9 0x784292483b83ce 0x78409c484583ba 0x3c301484783ba)))) (q (q (q (w 0x1c5c329484b8022 0x1194328831708be 0x7342074853863a 0x119c23186290c9e) (w 0xc7438b86510ef2 0x22aa42fc3170622 0x1ba20e7c01d039e 0x179c2c48643021e)) (q (w 0x18a4390806703f2 0x10ec205864f08d6 0x123c24481db039e 0x73e323834d0a0e) (w 0x179c37388f50ca9 0x194c22e86390c9e 0x73e28a864b039e 0x194422d885f0ca5))) (q (q (w 0x16a432486f1039e 0xed41db83a90cae 0xc4418b88530c8e 0x212a0e7c3a1063a) (w 0x11a4323440b8016 0x18e616385e68a2b 0x145a374c06f06a1 0x5dc0b0472188c2)) (q (w 0x212e0d8848c82c3 0xf0a429c4c911e1 0x62c21a485f8656 0xc24031835090f3) (w 0x21fe121823080c7 0xe72441c1f308fd 0x1dd2455c3970b0e 0x9bc3c648db83ea))))) (q (q (q (q (w 0x23be133878091c3 0x4d2478c26705a5 0x90c11648f5813e 0x23c247bc4ad094a) (w 0x142443048f18546 0x23ee289879891f3 0x101c208817702bd 0x1ab41b2859291ff)) (q (w 0x1b8a481c1e703ca 0x144c12c46e3822a 0x241618088fe8a27 0x1bb622486ed0885) (w 0x1042483c31d081d 0xbc41ff4909860e 0x24360a188129217 0x702487c30711fd))) (q (q (w 0x51c3c5491183d2 0x7a42c54147829e 0x24560f388609227 0xfea3d2c3070f49) (w 0xe7248bc14d07ba 0x71248cc31d0626 0xb84143491b80ae 0xb86273880b048a)) (q (w 0x104248ec18b0521 0x32a48fc01d003e 0x1022490c007001a 0x23bc4014923883a) (w 0x46c08c87d70b26 0x1c9c477c103023a 0x45c47c4925878e 0x23e439685b491f3)))) (q (q (q (w 0x23e649283c70e62 0x23ea493c3630e35 0x164c4938803016e 0x24941e3873111f2) (w 0x22c18a835091f3 0x794481859300ca 0x1cc439388f903b6 0x19ca47cc925078e)) (q (w 0xf1c39388f90582 0x23ee160872691f3 0x7a428486e30ba9 0x23ec3eb82c50ff6) (w 0xd841b188050b26 0x142639883c70e4e 0x1ffc0a182fd120d 0xf6439888f9029a))) (q (q (w 0xf1c39388ef0a12 0x1fee0f282d48a13 0x14261e385090c95 0x13a23ffc3b50e51) (w 0xc441ec4805876a 0xb1c39348ef86a2 0x1e2a284c5091002 0x1262026c04b009a)) (q (w 0x10a4244478b87ba 0x111422a85849003 0x202c389823d0532 0xebc30f429989ce) (w 0x12940528299096a 0x220a14cc4b5094e 0x220e22f851d06ae 0x160a47cc3570a41))))))) (q (q (q (q (q (q (w 0x163a481c05700be 0x240e48185ed00a6 0xe32492c35708fd 0x1772494c0bd09a2) (w 0x24ae33485f701ca 0x1582496c4530889 0x181a497c00f0016 0x24c6008800f0016)) (q (w 0x44005800f0a91 0x24d625e85009267 0x2c00780110c15 0x24e61f28410926f) (w 0x24ee33b82f30ce1 0x24d249ec3e50811 0x236a49ac2b708aa 0x1154222493f88ae))) (q (q (w 0x1dd24a1c1911283 0xd9c247494588a6 0x2526228848a928f 0x14024a5c37b0fc5) (w 0xbcc323494d896a 0xcb419382ea929f 0x254622c850085d7 0x8e1cd80230191)) (q (w 0xf624a9c1911259 0x12841f4495586aa 0x17e427785f08943 0x20be211882e92af) (w 0x25660ba817305c9 0x212a4adc41d0915 0x13dc43b484b88ae 0x12ec15a850090ef)))) (q (q (q (w 0x257e214848e92bb 0x138a240c4810b8d 0x12044af8483076a 0x13aa240c4bb12ba) (w 0x122424784f902f2 0x1d3c1da85c78856 0x13e4244474f88e2 0x1dbe3b7849892c3)) (q (w 0x1206240874f1265 0x179c2f9821d0edd 0x13a41f581750812 0x13c4257842b1136) (w 0x12042f484b50bf2 0x1d3e26585e68903 0x202c25a85f90902 0x1dbe25d84e28903))) (q (q (w 0x21da4b1c4510a01 0x10a43b7496586ea 0x1272240c4811266 0xed4240476f86ea) (w 0x259e48181c28903 0x1b9a4b4c3af06f9 0x1c824b5c31d0622 0x2162390c5f70a32)) (q (w 0x25b617e83e5087e 0xbf418088c1115d 0x22be1f2896d088a 0x70448181db0111) (w 0xf42f2846d038e 0x60c2f687ad032e 0xc5418788af0892 0xf94456814305fa))))) (q (q (q (q (w 0x3743d485a0807b 0x8ac25685870136 0x5d40ac85e70dda 0x12e42fb89330a32) (w 0x112445181af08a2 0x152430f84af07ca 0x22b42f7873d007a 0xc441808305062a)) (q (w 0x21d41f285fb115e 0x1c0cb88fe807b 0x66a0acc03d07ca 0x294113854902ba) (w 0xc1625c84a5094e 0x10440bb81af1266 0x56401e86e707ca 0x104409f83048b0f))) (q (q (w 0xc160ac803d07ca 0x1ea6116800911fd 0x1c9c2fd87210bc9 0x129c25a837b0e7a) (w 0x1ea425685f109ee 0x24cc0c985e90322 0xf942088177060a 0x160a390c03d0dce)) (q (w 0x152448f80891222 0x1c8423083190642 0x6442f287750bee 0xc1449981a9035a) (w 0x50c0c181590b0e 0x1b9c1f2841102ee 0x9bc12a4159807a 0x23fc01080dd0b42)))) (q (q (q (w 0x179c20881430372 0xd5c0448582835b 0x1d0c23d847903b6 0x1eb4198803f0bda) (w 0x6b42f2815d0a92 0x84c11e82410e82 0xc6419084b9094e 0x17dc3ae89330a32)) (q (w 0x21d422884550bf6 0x1b9c20881770826 0x11142258449007a 0x24ca01fc3e502b2) (w 0x5dc114815d88aa 0x111401e86e70822 0xfe01f83e502b2 0xfc25384b902b9))) (q (q (w 0x10440bb8159088a 0xf61f2803d0dce 0xfe1b18067069d 0x1c920acc11d07b1) (w 0xdb4481415d876e 0xf42fc41ad86c2 0xc1619b86d28453 0x102a208c31106a1)) (q (w 0x13a223cc20503fe 0xb6c2c3c3b50632 0x179616f83b507b2 0x1c860fe82030815) (w 0x195419286ff0e09 0x3ac43883c30a2e 0x194432b864b09ee 0x76c0e181830316)))))) (q (q (q (q (q (w 0x18a423082bd0c82 0x195c23c86530a32 0xb042f3880f0bca 0x192a23cc721057e) (w 0x208432547218796 0x1904188834d064a 0xb042f38721057a 0xe3a39ec2df07b2)) (q (w 0xc9c19683c110c6 0x180438080b31042 0x3ac27b83a10c9a 0xcb41d48648865b) (w 0xcb639083d90c96 0x191c19683b70b51 0xaf432083d90e7a 0xb7c16085e70bca))) (q (q (w 0xd9c1b4820c865b 0x4f415f832d0bcb 0x179c3908479027e 0x119c28b432d8582) (w 0x1c06233870688f3 0x1212284c3870a11 0x442c24485836a 0x1c1e1ae88008b0b)) (q (w 0x214a390c3cf1251 0xf24411473d878e 0x208618b88c28f53 0x24d22afc3c90abd) (w 0x117c4924823827e 0x218e27a887890a7 0x153a439c3c710e5 0xf1c1e2454f87a2)))) (q (q (q (w 0x22be1e383bc90f3 0x21020a3c129028d 0x146c43243cf879e 0x1d400380769083) (w 0x1de1d788d480eb 0x2452431c46710c5 0x119441248c18a3a 0x189e1e48626904b)) (q (w 0x14ea2a7c45f0a9d 0x147437943c7878e 0x11660d784588a77 0x582461c1fb128d) (w 0x21e2012c025080a 0x160a0b0c34f064a 0x1240cd4405824a 0x66a488c4450886))) (q (q (w 0x1d3445180490352 0x10662b28418922b 0x19ca2b2c37510f1 0x442b8487992ca) (w 0x234a2b8c00b001e 0x10544294925897a 0x3c008813690a7 0x4409849298016)) (q (w 0x166c1ab86948263 0x25962988546926b 0x160a46ec31911b9 0xbcc2f6496d83d2) (w 0x1df6137877c92df 0x139a4b8c27b1251 0x3dc1ce4973850e 0xbec1d4872906a2))))) (q (q (q (q (w 0x200c1e585a112eb 0x200e3fa835b0b6a 0x44007800b0aed 0x44005813292ef) (w 0x3c005860c92f3 0x534323460d8022 0x13ec245497b8d1e 0xc5c247497d89ca)) (q (w 0x814215897f89d2 0x25fe214897e9303 0x260e280848309c9 0x261623584670d75) (w 0x25fa4c3c0e50ba9 0xf7443149839306 0x262620e86d687bb 0x8744c4878b0aad))) (q (q (w 0x13b4494832d0996 0x25dc15e860703fe 0x2c49781330f66 0x12ec4948011001e) (w 0xafc4c184af096a 0x1e2e4bf81ff1302 0x247610e84f11239 0x2474434c2bf10d1)) (q (w 0x24c414e87b312ee 0x1d2c49781330566 0x3c00589290b0a 0x1e2c15c82bb0022) (w 0x1e2c15c82bb0816 0x25fe02981c4923b 0xa52272c4b509c9 0x13c43c1498189ea)))) (q (q (q (w 0x260e07589868f07 0x2474102842b12f9 0xcac1ef478b8f16 0x9ec22b8868923b) (w 0x24c24bec78b0502 0x1b5c2ab83dd057a 0x1584214897d0372 0x4400589770e96)) (q (w 0x115c494800f0b0a 0xa0413d844b08a2 0x5343dc497d8f16 0x24bc15e8931099e) (w 0x97409a85570e96 0x9ec14089290816 0xa0413d800b0f16 0x9ec140800f0f16))) (q (q (w 0xa0413d80110f16 0x24a40dc89890f16 0x21a43c5827b0502 0x21a63c5828104f6) (w 0x1e2c24584e111a5 0x25f443482bb03fe 0x1e2e02b86948917 0x21a627884ed0ccd)) (q (w 0x16ca4bec4cf0d7d 0xff24c3c0bd0162 0x95a1fec14d099e 0x19424c5c21d0996) (w 0x1aa24c6c6410316 0x3ac2e143dd87ba 0xf2c2f6498f81d2 0x2cc32449918792))))))))) (q (q (q (q (q (q (q (q (w 0x4a059c9870b52 0x444974013801e 0x264e02987c2925f 0x26562c586650bd2) (w 0x2bc11083790125 0x5343604093814e 0x62c36e40af8cae 0xd94247422188ce)) (q (w 0x265e05e825886f3 0xbe41fd84af0fed 0x64c4a047f789b6 0x26660a6877c9283) (w 0x266e133810d05a5 0x30e05f80c30265 0x3220f8c42503e1 0x2676006800704fa))) (q (q (w 0x11b44cfc05f0389 0x268e08486f29343 0x1a8a3f6c3750fd9 0x19ea4d2c4cb09a2) (w 0x1a42367c7d50d9e 0x1b2a3eac46d08ce 0x17ca4d3c51d0a36 0x18324d4c5b9021a)) (q (w 0xe6a4d5c27d050a 0x11a41a349ad813e 0x46438d49af85e6 0x26ce27b83c29363) (w 0x26d632480b31315 0x18c42c882210bdd 0x76c0fc8209023a 0x26de02985ee8443)))) (q (q (q (w 0x7b625881ed0ae9 0x1eba4dcc1730dad 0x1cec40c49bb83b6 0xdb424649bd8d4a) (w 0x27061b6848e937f 0xa4a4e1c1090ba5 0x4641ec425184a2 0x271e1be84ac938b)) (q (w 0x139a4e4c0eb0d31 0xa4a4e5c4b704f6 0x10844a447fd8ffa 0x273e28d87ae939b) (w 0xb5a4e8c51b0a2d 0x12d44de49d38a3a 0x1a643938876937b 0xa8c4de84a906de))) (q (q (w 0x26f6338865f0ba6 0xa4a1c0c3810965 0x26f435144b389e2 0x192432f8213043a) (w 0x10a41f08610937b 0x1a841dc81f503ee 0xb3c28e825d0e76 0x7d633881db05aa)) (q (w 0x1cec3a284b30d45 0x39433882d304ba 0xf86214894683ef 0x146c28e86a50d42) (w 0x19c42e981f503ee 0xa8c2e941f58bde 0x7d633881f503ef 0xa8c07288070525))))) (q (q (q (q (w 0x7d42d982670ba6 0x19c4324865f137a 0x1d1439d41f58bde 0x270c0fa44b384ba) (w 0x7d616386710bde 0x1842128c25105a5 0xafc0fa47458576 0xfea403c2c903eb)) (q (w 0x112c431441b8836 0x275621184e8937b 0x17fa4ebc77907b1 0x1a842c8811b06da) (w 0x9624ecc1e703ca 0x2cc12b49db8166 0x6f428887b893bb 0x1a843ad83788f73))) (q (q (w 0x52c0a2854a8eb7 0x246a4efc1850312 0x24543ba49e1829a 0x1a8434f89e388a2) (w 0x7d4318846108ce 0x12641c0849c93cb 0x14cc2ba82ed85da 0x1d121c0c5250a4e)) (q (w 0xb042f7449d8572 0x16c02c80048e8b 0x27a6052822c93cf 0x27424f5c4510919) (w 0xdb44f549d188d6 0x79c0f286a10b22 0x146c34f82d103b6 0xf6418f808a93db)))) (q (q (q (w 0x1444f385ef0236 0xdb43e0860f0d02 0x79442386a10b22 0x62c16881db03ce) (w 0x1a6c10a821b13da 0x9544e8851b0c1e 0x123a340c1f7029a 0x16443e0c36d083e)) (q (w 0x76c0f381e50d42 0x1a0434e851b05a2 0x1a9438186710e76 0x197c32481f50c62) (w 0x1a06338865f03ee 0x17ba423c3e51159 0x279434e49d18166 0x27960fa863108d6))) (q (q (w 0x81424e862b0c21 0x279e22888e903fe 0x2ca47dc8fb0a2d 0xb042f78733106e) (w 0x1a8428c88fa93db 0x5724f3c6a313ce 0x276c32449ef8246 0x276e4f787030e8a)) (q (w 0x103c11083110e49 0x1a741b3841f091e 0x1a844ed8143029a 0x279c34f88fb0a32) (w 0x192410e87030d4a 0x1ccc28c85168443 0x20dc4f782c10d42 0x88447dc26f0b66)))))) (q (q (q (q (q (w 0x197c10e86a313ca 0x1a940fa86310c92 0x145a110c6810e06 0x276e324825713da) (w 0x27bc3a289dd0c91 0x23ec4ed85190d42 0x1c0c352864913ca 0x26d23a2c2210d02)) (q (w 0x1a8c236868b106e 0x20dc2bc85b291f7 0x1e0a4dac5ef0e66 0x192435185ef1392) (w 0x14041ed87b493b7 0x62c34f84510f66 0x1ed614e82970306 0x145c28c86a113b6))) (q (q (w 0x17bc47d89c9136a 0x1a8c38186a50c92 0x26d61b0848e91f7 0x23ee31882c111f5) (w 0x1cce34587331059 0x146435087b50525 0x1a8c2f789c90e66 0x1a9413785b3106e)) (q (w 0x8843a288fb0582 0x192432f87030d02 0x16ca110c1f50c62 0x19c432482670966) (w 0x138c18c85fe8967 0x1a0625a83b90232 0x17fc399c36d0b21 0x1a841678103022e)))) (q (q (q (w 0x1a042d982d10a3a 0x276432f81f70966 0x18c43388221100e 0x7dc3fe42cf83ea) (w 0x19c416786a3043a 0xf9a0fbc6490cbe 0x115430f83b511d6 0xa0424e8611129a)) (q (w 0x14da140c4b504f6 0x88414082cf876a 0x161c2ff428183ee 0x48c259c283093b) (w 0x27243c186488d03 0x1c041c047458bde 0x174c02981e9054e 0x183c34d81250b22))) (q (q (w 0x8ec135814d093a 0x2cc3e4825b04ba 0x17bc3a286810b66 0x87424586a109a6) (w 0x1a8c4d282c10c92 0x197c11081f70502 0x7d60fa86310c92 0x1a620fbc0530f7d)) (q (w 0x7d632f81f509ee 0x1402110c32b1365 0x1a8a122c249048a 0xe142584281897e) (w 0x113a24ec4db09be 0x12ec4a8444f8ad2 0x79c3ad85908ad3 0x1bf43bb86ba8ba7))))) (q (q (q (q (w 0x197e13482d28c1f 0x1a0636284650d29 0x1a6e26184c90d99 0x1eba37ec21305f1) (w 0x7bc16b474583ca 0xaba3dac2650eb7 0xbcc37042af92ca 0x1d9c01e87628f7f)) (q (w 0x201e25182988ffb 0x13a247dc4d110a9 0x126c2734965885e 0x116c356449b8742) (w 0x119422d86929367 0x2766235868e9393 0x133432749db88da 0x20b44ec44cd89a2))) (q (q (w 0x18fc2d449d98a2e 0x1f642d6463f8f42 0x2dc2d047a18f42 0x24b23ecc3870166) (w 0x1f5428b492d8326 0x3c4bc49dd811e 0x12ec13e84e692f3 0x279e25a861e93cb)) (q (w 0x27b627784f30d89 0x1f0a4f8c0bd0e79 0x114436347c388d6 0x9a437949f38d96) (w 0x1a44276869493eb 0x11f623e86ac93ef 0x27e634684f30d21 0x1a4a108c1e50421)))) (q (q (q (w 0x16224fdc46d08c2 0x7944fec59d04d2 0x16324ffc2d505a6 0x17d2500c66f00ae) (w 0x39c3564a038c4e 0x197c2fd4a058bba 0x6fc14b4a078bce 0x6ec16a41bf84b6)) (q (w 0x8e20ddc50d052a 0x3a42e842398122 0xa8c41e4a098d1a 0x282e20e84e8907b) (w 0x283634c80bd0c95 0x962507c0af0389 0x13b435741bd837a 0x3b2276c9ed0d56))) (q (q (w 0x4a4f6c0070012 0x1612009c00b0022 0xf943bd4a118486 0x3ac3204a138db6) (w 0x1e8e3d186c6942b 0xb5c50bc2531341 0x286e210848e9433 0x20ea4fac51b13e9)) (q (w 0x141c0dd4a1d8a3a 0xd662aa83588377 0xa0634d82810d49 0xba61e182e90781) (w 0x155613e84b709cd 0x1a6e36184f30d59 0x21123dfc4d10f7d 0x9a434b48458a66))))))) (q (q (q (q (q (q (w 0x133c3244a1f8c8e 0x15b2510c4cd0d3a 0x15b6007800b0022 0x288e2fd84c10be5) (w 0x3c00580110ad5 0x1dbe10e876e944b 0x187435a86850aa1 0x289e22885f68aa3)) (q (w 0x1c4a514c1430f95 0x1c4e25284a7014a 0x2142515c73d0ce5 0x13c432c48518316) (w 0x442658560945b 0x102e205800b001e 0x193a2b0c74f0bf1 0x19523a7c4cb098e))) (q (q (w 0x24924bec74f12fa 0x1c1428b4a2f8576 0xaec15c89289463 0x1ac4262864a9467) (w 0x17d427a85e8946b 0x4fc15c8950946f 0x1b1c27986b09473 0x28f627986a89477)) (q (w 0x271a4b6c96d0bed 0x13d432849c78b0a 0x62c3614a3f8c82 0x4fc1064a418cd2) (w 0x17c2f44a43827a 0x244c3344a458cba 0x291e27885f89227 0x29262f484f70be1)))) (q (q (q (w 0x292e32084c50cd9 0x293627784f70cd5 0x293433084f10d5d 0x16d427b85aa949b) (w 0x194c26286ca949f 0x16a426785b894a3 0x16d427785be94a7 0x192c27b864094ab)) (q (w 0x4449489c694af 0x3c0058614938f 0x114440e4a598022 0x296e17986bc903b) (w 0x1d2a42fc4f310bd 0x4fc5174a5d8b0a 0x297e2288910945f 0x298633284c10cd9))) (q (q (w 0x298e25f84c10d7d 0x2262532c4c70d99 0x1b02533c3070eba 0xe72531ca6314ca) (w 0x6642244a65860e 0x3c005813094d3 0x9de13b89508263 0x1a3241ac2bb1069)) (q (w 0x1bc2535c65d09ee 0x12f441a4a6d860e 0x29be0da820c897b 0x1ac2538c0e70cc1) (w 0x1b1a539c6a90982 0x15c34b4a758982 0x1e2c2cd4a778b3a 0x6de0db804e8f17))))) (q (q (q (q (w 0x26ba367c1b90d9d 0x122c51743cd879a 0x12f609f84bc935f 0x265a412c4f31049) (w 0x14643f7499789a2 0x1efe23487be8fdf 0x249220cc3ef0831 0x13143be4925827e)) (q (w 0x1fb627787ec8efb 0x277a23cc4f508f1 0x11b410849df825a 0x29e608786de945f) (w 0x21423b7c4ef0edd 0xfc4227485189e6 0x152e096854a889f 0x137a416c3d11059))) (q (q (w 0x1f5c43c4a7b8982 0x21ee1e8887a90f3 0x1fba174c4ef05d1 0xf2442f47ef88ba) (w 0x1fb626887ec90bf 0x1dba3a2c51b0e89 0xf24174476f89a2 0x29f60d7897885d3)) (q (w 0x17ca27dc4fb094d 0x13dc2c9496f92de 0x7a42cb4a7f8b16 0x1602520c18b1482) (w 0x209c2d0410b8216 0x209c082810a904f 0x2a06429865c8217 0x1982541c3570799)))) (q (q (q (w 0x3a435447118e22 0x214c3464a858bb2 0x1af42348692950f 0xe942dc46d18da2) (w 0x118c35f4a898d3a 0x118c3324a8b8d8a 0x118c2ed4a8d8cce 0x118c3554a8f8bb2)) (q (w 0x72c1a74a918d52 0x16fc08285de8397 0x199c388865c9527 0x14e400081568e23) (w 0x55e096852d0446 0x55c1f683f110c5 0x71c0d2823702ce 0x62c38088511302))) (q (q (w 0x1a3a0abc0eb08ce 0x1c242fa422388ca 0x19b4540866887e3 0x1ac454386ac8e13) (w 0x1aa2384c70909ee 0x1c22428c66509ee 0x13dc53f86ad03d2 0x4442c147098a2e)) (q (w 0x42e08588270b86 0x209e334845d0cc9 0x19a2523ca470bd1 0x260c2f84a8189e2) (w 0x15c3804a87931e 0x55e02f8156952b 0x19ca54bc2750a75 0x13bc3464a9989e6)))))) (q (q (q (q (q (w 0x18446f4a9b8d2a 0x181c27b8614953b 0x196427b8672953f 0x19a427b86ac9543) (w 0x10e02480429547 0x1262ab84630aed 0x23922bbc2730eb5 0x6ac492475b86ba)) (q (w 0x1eca0d5ca5f0f66 0x236a552c1370266 0x21bc33c4aa788a6 0xc5406e4aa98cee) (w 0x24ec33743158622 0x88e11186ba9277 0x88c23184690d21 0x17cc23185f48447))) (q (q (w 0x2ab61a483349557 0x26442f883d10d19 0x264608685b087a3 0x220a248c78f0921) (w 0xf24347478f882a 0xf242c94aaf8d52 0x15241e586149563 0x2ace1ad834c8797)) (q (w 0x2aca55ac04506a1 0xd6c1ca8ab5072a 0x1da413a82d09567 0xea446a42758b72) (w 0xe5c55983ca85a3 0x1da61988aa48797 0x237a552c1950415 0x4dc48448df80d2)))) (q (q (q (w 0x23b618388ed1156 0xf2631783c90c65 0x2742319cab10b1d 0x640af47d98fb2) (w 0x103c1918773039a 0xa1a4e8c41f091e 0x138c12480d502fa 0x108c31a832309d2)) (q (w 0x1c9a06ac3d905fa 0xf2a558c3d105a2 0xbec47987dd0dde 0xf443938ab10752) (w 0x14da1e5c3d106b6 0x4542bf43d181a6 0x5660ac83ca8e4f 0x1f5c1e589c50c7d))) (q (q (w 0x45c2c049c582b2 0x3144714ab18226 0x1c9e393859e91c7 0x2ace2cc81170b79) (w 0xf2a55bc2c503e9 0x142455cc1f5058a 0xb1c3c083c89577 0xf2c08d86330206)) (q (w 0x5643eb83d90c67 0x56639883a9138a 0x62c5178a091301 0x25d40ac47818546) (w 0x14241e58ab70796 0x25d607c891882b3 0x6cc02749c58796 0xb5a0d9c0870116))))) (q (q (q (q (w 0x1fc42534ab78c7e 0x1cc23f8c4e71016 0x12d41ea84e3138a 0x10ec1a649c582b2) (w 0x140406a831307ce 0xf5427182e10fe2 0x12d41e58119023a 0x18ca4e2c9c502b2)) (q (w 0x4743eb87f304ce 0x18ce1e581191006 0x162c32e88830cd1 0x162444186528faf) (w 0x271403b48038c8e 0x142455c81590c66 0x5ec0d48aa48a13 0x18ce24684450912))) (q (q (w 0x14241ec83ab1575 0x2434289415982b2 0x1c3405687eb155e 0x1fcc13781590e62) (w 0x142416383c88a13 0xf2c18788a10fea 0xf263f381590e62 0xf2441083190ead)) (q (w 0xf26398815907a6 0x5661e4835b02b1 0xf260f9811505ad 0x36406f82470155) (w 0x91e558872681bf 0x219a1e5c4c50ca1 0x56428b450982b2 0x190a386c7d50a27)))) (q (q (q (w 0x117c36147278f42 0x6c1ce47319392 0x1ea42e647e7803e 0x1fae330865d0cce) (w 0x4242c047f38bd2 0x280c2f64581821e 0x56442147f58be2 0x1a5c260868e9087)) (q (w 0x27161b7884290cf 0x145a501c1590c35 0x4242ea4aa5946a 0x4142f54aaf8be2) (w 0x167a558c5cf0b5a 0xf2c3634ab9821a 0x2aee43b85da8797 0x144a55ec85f0cf1))) (q (q (w 0x12dc4264abf899e 0x19bc23286789583 0x1aac232868c9587 0x2b1e30d85f4958b) (w 0x2b26103820114b1 0x2b2e33784690ced 0x23a566c8950735 0x2b3e0ac87d5057e)) (q (w 0x192a568c18b0f55 0x27144544ad3899e 0x19fc260867695ab 0x2724398869095af) (w 0x1d0448e83ca8e63 0x225644a88a89393 0x191a56cc37b0459 0x222256dc68f099e)))))))) (q (q (q (q (q (q (q (w 0x7cc2ca49c5938a 0x129c13d8ad895bb 0x17b256cc4e7094a 0x133c3294adf9086) (w 0xda41ec4ae18d7a 0x2ae60848ab895c7 0x145a572c2c7011d 0x2b4c3544adb95b6)) (q (w 0xa8c0c5898095a7 0x19bc50485d10d22 0xf6407c889c9303 0x5643138aba913b) (w 0x2aee47188f69413 0x1b042ca81e504e9 0x1e8c517859c84eb 0xa3404782750982))) (q (q (w 0x164a13acad702b2 0x19cc2ea86ab0f02 0xdbc13a87819412 0x46c44e83e71576) (w 0xb1c047898107b2 0xd9c4d88159051a 0x5644c08ae484eb 0x28d450183ca9303)) (q (w 0xdbc0478781145f 0xa3437d88a9058e 0x1e3c2c9478182b2 0x1ac433986a90d5a) (w 0x5641e0478f9412 0xdbc382878e9413 0x26043c083e71576 0x145a3c0c28d0236)))) (q (q (q (w 0x1e3e0ac828d0df6 0x1cc414686fb145e 0xc3c1cb836f1302 0x22823c0c78107b2) (w 0x26064d888a1861e 0x274213ac2750f01 0x219c28947818602 0x1e041118a3090cf)) (q (w 0x56414686fb06ce 0x28be56f868c93a3 0xf024e4c9c91469 0x2b7e0ac83c1931e) (w 0xdbc51789c90f1d 0x272614686fb1152 0x29ca517ca750d75 0x288c4c18a2f10be))) (q (q (w 0xa3437d88670f1e 0xda409083d88f1f 0x1e3e4e4878e90cf 0x19bc2f6810f0b1d) (w 0x2744398878e9393 0x146c34b427584ea 0x3a4110478f8cde 0x56428d85e10d8e)) (q (w 0x88443b85ce8443 0x146c33949d182b2 0xdbc55d4a238d62 0xd9c44e83e713a2) (w 0x269c33d489d851a 0x88455e47598eb2 0x269e18186f88443 0x1d6444e898f0441))))) (q (q (q (q (w 0x88613a878f1446 0xe6c47b809f0959 0x5644218ac684eb 0x1f060fd87c0913b) (w 0xf9407082c71209 0x23144ba88ce81c3 0xb1c4ec808e920b 0x56411080e109ee)) (q (w 0x25d4482875892eb 0x2b5401e49758442 0x1ff428b403d89ee 0x56427b88cf138a) (w 0x1bae0ac86ea8a2f 0x1bac01e85170da1 0x233a28bc9750442 0x145c3ac8751138a))) (q (q (w 0x145e27b822112ea 0x38611080e10e09 0x1c124bac4f71411 0x88428b80e1007a) (w 0x3862ba849c807b 0x1754151865f0c95 0xf435886731446 0x145e4c78974807b)) (q (w 0x210a32fc1db0f9d 0x25d61b787cf89ee 0xf6418c830f0dcd 0x56427b8a30938b) (w 0x88446289c50da2 0x1d624e2c03d0206 0x4542c949d1918a 0x19cc1ec85d506d2)))) (q (q (q (w 0xf408189d1138a 0xf443f8403d8442 0xc6448c83e70bfe 0x271625a84e30846) (w 0x1ab4151851d05a5 0x3e428b86730baa 0xc6448c85ff0206 0x97425a84e30852)) (q (w 0x138c444836f0a6e 0x1e0201ec03d096a 0x1bec1e0451786ce 0x1a4a1e0c159051a) (w 0x1b0a4e8c6970a32 0x1ab24ecc6c70a32 0x2a92517c6b10a32 0xf9a518c6fb15be))) (q (q (w 0x22745174a739152 0x2a96160803c94eb 0x1aac3548ad10c95 0x240c13a836f0782) (w 0x1c943c0812507ce 0x23c5678aa506ce 0x564146803d057e 0x1e0653982748783)) (q (w 0x5641468acf1461 0x17ec28c85f69463 0x28c453a89d094e7 0xa3437d878106de) (w 0xf0601e83c1154a 0x28c646282df11d1 0x22b41ce802111fd 0x1c2253ac3e50602)))))) (q (q (q (q (q (w 0x1c260ac89fb051a 0x1aa255dc12515c5 0x1c144fd86eb0e12 0x146435e47099576) (w 0x11d43294abd8d82 0xd1c1ff83f9029a 0xe5c13a82f107b6 0x2af44ba8159051a)) (q (w 0x1c244e88a2f14e6 0x29d43828abb1206 0xafc04789fb154a 0x56401e83c11462) (w 0x114424f88b684eb 0x14641ab859c8783 0x13dc4c78292893f 0x20d421183e68e13))) (q (q (w 0x202c56c827b1252 0x9d425a853709c6 0xf61d4828d007a 0x17aa13ac6f50cf5) (w 0x19bc33c85cf0f52 0x168408985c284f7 0x162237acab11572 0x8a45bc595029a)) (q (w 0x5645664975935a 0xef60ac83bc935b 0x1fda552c15915b5 0x76c4b347f784d2) (w 0x1af40a686529563 0x234440589729573 0x2b1e20a87f692e7 0x1e0433386fb1121)))) (q (q (q (w 0x1e060ac83a90cc2 0xc044568a290739 0x197c474489187ca 0x197e336851b0782) (w 0xaa40a4852701c1 0x2c44cd82590556 0x38613484c50a36 0x3842d588670fad)) (q (w 0x199432f8669082a 0xb1c2f481091122 0x131433186050926 0xb2232fc66d04d2) (w 0x2b1c33447d7920a 0x11b4332814d0fae 0x131432f808f14ea 0x190432e866d0a36))) (q (q (w 0x197e0ac86590b9a 0x1f9c0db879f0111 0x324093894d133a 0xf4407c82e1050e) (w 0x17fc1bd851d0206 0xc8418c88890cd2 0x138c12e84291232 0x197c25a85371012)) (q (w 0x19743c083a90cb2 0x14644294089807a 0x19b451886691226 0x23c01e865d0b16) (w 0x25c20dbc159057e 0xa6429b8809106a 0x29d433281b7096a 0x1e0404482bf1576))))) (q (q (q (q (w 0xf601e865d0752 0x2772044c96b14e9 0x1e3c39a81590586 0x145a0dbc03d13f2) (w 0x1b7c2ca43218752 0x197e31386788a2f 0x1aea3c0c7450b25 0x178e0ac87d50bc6)) (q (w 0x16ea386c7050e19 0x1c3427985f50f1a 0x178e38285e3029a 0x84c25384f90921) (w 0x5343fb82f90826 0x178c43389030a2e 0xf9c161808f0faa 0x9a439281030e0a))) (q (q (w 0x219c3c0449182b2 0x53412c80b10b6a 0x9a424885f10d52 0x40c38282c3011e) (w 0x19ca248c1590e4a 0x1ea42fd451784f6 0x1ac42f1c5e10d8e 0x6dc16285170922)) (q (w 0xf419083a906ce 0x5343e589ac8923 0x1c3633c86770656 0x2bc2ce8a770f21) (w 0x46c3d0870d0a36 0x140c38287d51302 0x173c3d486788e1b 0x17843d486c68f03)))) (q (q (q (w 0x1d443c8c7810a36 0x6dc2488a230e1a 0xc841d48725011e 0x12460ac803d0586) (w 0x1944321851b0c4d 0x1c14248864b0cae 0x1b0a190c1b70642 0x1ab2248c5db1346)) (q (w 0x124431385d51346 0xb1428b87f504d2 0xb0c0478759098a 0x28ec30d449182b2) (w 0xdbc24886b10d8e 0xc840db83a91152 0x2252248c159007a 0x1944279832b0752))) (q (q (w 0x5640db84910c96 0x145e08d83d88923 0x44c372461b86d2 0x176c36185bb0b2e) (w 0x1ab41e485928e1b 0xf2638686270baa 0x186c1e4865f0ce5 0xea43ac89810f42)) (q (w 0x219c37285968793 0x42420a80e10b76 0x176c2fa86bb0d86 0x9a431386190d66) (w 0x1d642f1827b0926 0x3842da427b8e0a 0x1ac420a86130d4e 0x219c372859281c3))))))) (q (q (q (q (q (q (w 0x1ab4134810901c2 0x1ac433985f10d52 0x124c1e4827b0baa 0xea40db83210eb2) (w 0x179a070c4910e0a 0x105440187a90c36 0x194432786430ca6 0x38432586570b96)) (q (w 0x124419081b70752 0xf4161808881c3 0x233c21689288113 0xf0442c82b5056e) (w 0x25ec3fb41b788a2 0x191c349868f082a 0x1d64382866f0d2e 0x27842cc427b8da2))) (q (q (w 0x1e8444343218d7a 0xea43ac89810c36 0x219c3e983208783 0x53412c80b10b7a) (w 0x1b2c35e85f704d2 0x267a190c159011e 0x79c4fa85fb015e 0x1b4438283c10642)) (q (w 0x9ec0ac83a9011e 0xf40db82c3011e 0xc860ac80e10112 0xf062c686cf1235) (w 0x1e842d6878d0bd5 0x5341e088670c36 0x1c1419086770752 0xb0c047827b0da2)))) (q (q (q (w 0x384044803d036e 0x219c55b432182b2 0xea420a81e71006 0x195c32786430ca6) (w 0xb0c04787590642 0x384044803d036e 0x4542c1432182b2 0x160416283c98b86)) (q (w 0x40c1d483d906d2 0x190c0a683c08923 0x19dc1d483d906d2 0x9ec19081030922) (w 0x2240db86d1011e 0x56401e80e10586 0x3860a6878c8113 0x6de2dd84f30b69))) (q (q (w 0x22213dc5c90c95 0x2712044c03d057a 0x24a452e43218756 0xc8619080888923) (w 0x32421e89ed0535 0xf4417080f9129a 0x24641bd88070bfe 0xeac27188890632)) (q (w 0xc8414c84b5007a 0xf601e82bd0112 0x1b32044c5810791 0x195a170c4c50996) (w 0xc861708655097e 0xe2a1e4c36d0b35 0x5641e1438b82b2 0xefe0ac83be8787))))) (q (q (q (q (w 0xe421c7c159071d 0x5641c6439182b2 0xf160ac83c4871b 0xd1a1a2c1590689) (w 0x56436c434782b2 0x16060ac888c87a3 0x23a2e4c15910e1 0x56443b408f82b2)) (q (w 0x189e0ac886c8bc7 0x206a23cc15908f1 0x5643a9465f82b2 0x5660ac87108d1f) (w 0xf0a36cc0e70785 0x14141e7470d864a 0x1d4e16085f88e23 0x213a30bc3670c2d))) (q (q (w 0x14141c647cb8306 0x2cc3ec85e68faf 0x1f6616281268167 0xe3a3fac9950c81) (w 0x5e44e347f7816e 0x6d427184e9096e 0x6d61f088010852 0x7e00f80170645)) (q (w 0x6d61b383b50369 0x6d41d5842909c5 0x25bc1c841b5896a 0x2dc3eb43e18a0a) (w 0xb7c24383d8896f 0x1f5e4c18294890f 0xe42400c0e71411 0xc941de480786ea)))) (q (q (q (w 0x202615f808e877b 0x96240dc9b70b21 0x104c435484f84d6 0xb8403b89a490a7) (w 0x21b616385f890d7 0x14ea3f3c7e711d9 0x1ec2438c1e7142e 0x1444282859b126a)) (q (w 0x141423f47b190d6 0xaec20548778a22 0x21dc0ed82e50496 0x7c43d8811f12aa) (w 0x1b24445841309ce 0x26941d982831416 0x47e40482e112fa 0x394285850504a1))) (q (q (w 0xb0c33585df0ed6 0x21b408f867d03e3 0x1e7c4ad424b8206 0x9741f5840b08a6) (w 0x213450589890492 0x4642b088710d92 0x14143c2824b0c7a 0xecc435869512fa)) (q (w 0x47c33e82e1134a 0xb1c047411f8206 0x946161808e8497 0xb841d9811f118d) (w 0xa7441d411f934a 0x16fc08681f08817 0x29e41e441f1823e 0xb5c20e81db091e)))))) (q (q (q (q (q (w 0x7c431e88710d92 0x1a544be82e10a0a 0x16fc086826710d6 0xb820f8c561023e) (w 0x49433e43c98916 0x166c4d288c703e2 0x114e4d282e10756 0x20ee0f882bf0cf9)) (q (w 0x7a43d888531341 0xd1c178883b0c7a 0x114c03d805506ae 0x7c433e83c90d92) (w 0x21ac34a897d0a22 0x230431e41f18ac2 0x16fc16082c70cfa 0x177a1e4c1f1023e))) (q (q (w 0xb0433e44538226 0x47c2df83c908a6 0x5e44a341f183e2 0x282c124848b050e) (w 0x1b2420e83ab109a 0x26944be811f03e2 0x115c42e411f85c2 0x79c4e086c883e3)) (q (w 0x1841a842e183b6 0xf2602f834680c3 0x19520b8c1710831 0x1066289811f823e) (w 0x144a2b0c9df04b1 0x2a4c3a947b188da 0x20ee4ef81c48ea7 0x2aea429c45f0a25)))) (q (q (q (w 0x41c2cd486b876e 0xb042fc85df10d6 0x219c2cd47538ea6 0x19f42ef83b7022a) (w 0x114c2df486b8ea6 0x114e3a9867d10d6 0x19523a9ca8b0a25 0x23a4364486b9182)) (q (w 0x21b627681db03ce 0x7da43bc4610cbd 0xf6c412488788c2 0x22262778512904b) (w 0x233a445c21d11f5 0x141c47c488d885a 0x120624085fa9123 0x173a388c93b0e21))) (q (q (w 0x141c29048958bc6 0xbec3b488109153 0x1bbc16888f30fc2 0x147430542d186c2) (w 0xd441a680450ad6 0xe5c1ce80a10dde 0xea416882fb06b6 0x19b428d865885a3)) (q (w 0x128414d83df073b 0x27b43d9884b0a02 0x1d4403888bb0416 0xc9402280fb03a2) (w 0x1f7c1a88811085a 0x227c3e687750912 0x1d64511871d06c2 0x19f428d86cc8943))))) (q (q (q (q (w 0xdbc1ba84ab0c17 0x146c2f185e08957 0x19f238eca23112a 0xa340fa83750c3e) (w 0x17823b4ca2307ce 0x84c3b4851b107a 0xa340fa871d0956 0xbf41f38a230a06)) (q (w 0x12ae3ac83611022 0x23c3a88053141d 0x141c2ce82c3058a 0x23c4c986428e3b) (w 0xb143a885070586 0x1c7428d858d0cee 0x13e416884ab073a 0xc4c4da81db05fa))) (q (q (w 0xd8425084511022 0x72c0ce44a18eb2 0x72e0d48043066e 0x724107471d86b6) (w 0x19f20e5c1cb06ba 0x49a3b4c6c90a3a 0x138c250483d850a 0x201e05e8806912b)) (q (w 0x230633883750ce5 0x147435083750d59 0x21bc35e48c79182 0x21be28285030d86) (w 0x231c437851d1551 0x1d5c3b48895095e 0x141428188110626 0x12840e5835b12be)))) (q (q (q (w 0xbf440841cb85a2 0x72e1ad81cb10df 0x25e406e84e10e29 0x5c4f280ab085e) (w 0x49c004801f0036 0xd440ea80fb0ebe 0x464143401f8942 0x10be09d81930592)) (q (w 0x25e40cd82850fb1 0x20f44bc419b885e 0x12ec0cd8191058e 0x7c18984e309d2) (w 0x7e1ec80430942 0x646142827d12f1 0x7e1ad801f0395 0x1c1c0cdc429117d))) (q (q (w 0x2042217c4a10397 0x1c1e25084e90626 0x115422289d507d1 0x128429b801f0e0e) (w 0x289428e8936803f 0x128400f89650e0f 0x7e25080b5085e 0x1ba405ac7a7011d)) (q (w 0x138c21183130d7a 0x16f40938653016e 0x128428284bb04fa 0x1a8400f825d07b2) (w 0x1e9e217851d05a2 0xbc43b488c70721 0x1f661918757016e 0x5f40bf86530b7a)))))))))) (q (q (q (q (w 0x1a843d38a25050a 0x128416885050a3a 0x16b23d3c01f085e 0xa140be817f0fb2) (w 0x19c400f84a10a0a 0x2d23ecc42f05a2 0x9742828677058e 0x2dc4758643003e)) (q (w 0x12ec13e81270b5a 0x128432187d90e0e 0xb44338801f07b2 0x1da205ac42f0f4e) (w 0x28241b788c10e32 0x17ac07388fb0426 0x173c32182870232 0xb4428186710ce6))) (q (q (w 0x97421783d90942 0x2d409d813f003e 0xf0c19288dc8e0f 0xa1c08c85f7140a) (w 0x128427186ad0a06 0x4ec09f801f07b2 0x10bc383851d016a 0x17dc5028a088f4f)) (q (w 0x1f6635682870232 0x1e9c25a8769118e 0x4fc09d87070a3a 0x140c1ec801f016a) (w 0xd6c21784a105a2 0x2d61da8758803f 0x10be363851b0cf1 0x7e00f85fd0169)))) (q (q (q (w 0x173a250c375096d 0x12de07485e10a36 0x1c1e334851d0cb1 0x1e9e2ee851d0b9d) (w 0x20f6339851d0d59 0x22562fb851d0bd5 0x22fe2de851d0b59 0x2306338851d0d41)) (q (w 0xd4247cc363003d 0x2416246889f010a 0xbec27c84ab0739 0x1c9448284511022) (w 0x185c47c801f0bfa 0x1d563aa86708957 0x138c511860b078e 0x3c255829b044e))) (q (w 0xd3c18283250fca 0x26d438e8207010a 0x13e440882fb0626 0x241422b845109fe) (w 0x23e400f85fd0e4a 0x1da425a8972810b 0x140c504836f118e 0x182c83d0eb2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048975366),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,810742502202146832),(15,113812339556481),(17,7969961829221736317074),(18,15637995687),(30,16309215438),(31,113813010899089),(33,114363102224523),(36,8634112134683976319087),(38,16616688715103144019930474951534026758),(48,936862535235281035),(49,968388282986668167),(58,927837191354318991),(59,136905439764687),(66,132505044254849),(68,86871082803233),(71,1425454),(73,284753714274889124271362351123),(74,7969822201140747640968),(87,1117019159478525991),(89,117658348617751),(90,131955959529601),(97,968367938397724810),(106,1121523315305480399),(111,7969714099905612628104),(112,35667111960142563678347289),(133,86871620321313),(143,16241320050),(151,194621209395299),(152,98967590600871),(153,94018043199622),(154,98416089710726),(155,124804368777350),(156,14905419600110310195234),(160,194621209362531),(163,2089335797133173826439968242941962),(169,132506923622608),(170,10847144907794660253702),(171,2312459644815663563120083932143647),(172,70729761343744184255201294),(174,16174547097),(175,95668787273862),(176,515045623493308057539496787994),(177,126455515504774),(181,7301964598591474088643648417448006),(184,36271648864092855810228258),(198,2170465435547780508135207559380998),(199,10994736881380184383498),(200,1121498023584948377),(205,136905372836056),(206,1053937981860438154),(207,1053944578930204810),(213,74962330125735402235445422),(214,1085482419764977679),(217,7674566190327676354696),(218,16712098033),(219,128653062004760),(221,33550089841283958229434394),(222,35667407108047743165521942),(223,2474746159044643599298568625799190),(229,136905372664015),(231,14563532854),(246,2373324208112046637570627813646370),(248,1121528813870252205),(250,14362820694),(251,4169459582458711498769),(263,1080969475564880016),(264,4058639516323945988113),(272,614091710363139327299237183547),(273,128658297176175),(274,11289920815357093109778),(276,1058472916629209118),(278,102266662445202),(279,133053390684339),(280,133052988022930),(281,133053390676114),(284,37178785865093753489162280),(290,15839207605),(291,83572547919905),(293,1302574),(296,1531950),(314,1080969471201878075),(315,1099010266178748593),(317,15704481846),(320,136355683942519),(332,136905507037410),(343,247606446115881701997610811420),(359,16712097976),(360,118211393093761),(368,73148572029019888795656239),(371,1468229558850871302),(372,34760307072606329765052422),(373,247615514129579598823825883142),(374,61816282079091922495527905214182359090),(375,1824012830304206914),(380,544971292731129894),(386,594276508747312979417695789082),(394,896317491185369236),(400,16644980855),(406,12953460790),(418,495439944778072078),(419,495439944778039310),(425,1040449725315760270),(428,1783487030526312464),(444,1085495067438088337),(448,1360508812254935739502189928356846109486022690),(453,531473140380483654),(454,531473140380483606),(455,531473140380385302),(456,531472590289027094),(462,1116998273187455034),(478,111608618246226),(479,50033282596890),(480,594269252609481766774331793446),(481,67076316807194),(482,549489187821797402),(484,4058644027621698297887),(485,136355146293354),(486,463918595744325646),(487,4353827965996116467737),(488,576527829895405623),(494,69517477865425720410857519),(495,50032745603103),(496,569514683580737219334502596630),(497,396364600662482975),(499,15705358563),(500,16242229475),(501,16242262243),(504,579412159856348615777823473678),(510,4058752127206894788655),(514,869283249371987984),(517,6973445782741283364896),(518,75264192600716640591208622),(520,119310971953294),(523,277330306866276245182980882466),(524,1089941486756053102),(525,7301964598591474088643648282755110),(535,1117021363334291562),(537,8744779075131332714570),(550,269902968788123804504984715298),(551,33853944681719847509622818),(553,16241279009),(556,131957302050987),(567,119687788712478638835613742),(572,576525630670594095),(574,72540272038815958806691888),(576,1085462078800461854),(578,130307833077937),(579,1085495617798021297),(581,16712081601),(584,1121529909959033000),(586,553991138517336086),(589,616549754653358691810852618290),(590,921066079319194145931422793780),(591,9150233649832362909775),(592,38992100843584694522404889),(600,1675403390463148084),(601,136902150979737),(603,9150449822613000118299),(606,1117025764267008173),(614,15436013655),(626,136905507012792),(630,16242262139),(637,1094505016747073714),(644,576527830633791543),(647,517963990765625370),(649,70376932425838),(650,113257147588662),(651,118761215746193),(655,1783496378992689216),(656,4058644027621698166801),(657,2312442300355490579888528234397714),(658,14315123789751604543522),(659,15089887040847405711394),(660,3318025),(661,3318037),(662,14499591230488700059682),(663,14647165183078376472610),(664,14794739135668052885538),(665,3187043),(666,3186987),(667,136905506881720),(669,508942495779250208),(670,3252579),(672,3186995),(676,711649014735487006),(677,2028404386284037923462673126735878),(678,1787984033285242946),(679,508950193568473105),(680,72539681625894415052931112),(681,3318087),(682,1121529912375025817),(683,1035908187906162790),(684,3252585),(685,3252597),(687,4243215057748501389391),(688,19608141342213793200166123206951133206),(690,4501523517975896342554),(691,4058747597217511890986),(692,9187559541273404022956),(693,1080944184179867760),(694,98967590600732),(696,1116991675178483832),(699,4722911454161436672017),(700,544965794837291033),(701,122408203798455938494070850),(702,119310971953354),(704,63228026175562),(706,98968060395688),(707,16711819448),(722,684627416971264024),(739,1121528812863619241),(740,576527280475324507),(745,41376562317021060765335333297044447248),(753,50033282474013),(754,941349640577843368),(766,16175014095),(767,16711811232),(769,80273610948662),(771,837749804301860922),(773,1117025761380802674),(774,927840490828922958),(775,131957100691567),(776,963869287847886934),(778,80273610948698),(779,2040049),(781,14496817297),(783,134156727894230),(785,136905506963666),(787,576525630872313915),(789,133606502006965),(790,128656685785142),(793,596758434229898198144056254608),(794,1121523865061171361),(795,136353335009399),(796,11744493598),(799,136349642924089),(815,549504033309442113),(832,1089999766509469807),(839,549502382565416986),(845,131957099815024),(871,1080969473349263407),(872,131956832059503),(873,13893189774),(874,118761685925959),(875,1044962122310992040),(876,549489187284574237),(877,131956831797359),(878,4058499894839557218321),(879,4722659247634904252433),(880,35667370426252419142180911),(881,4722659249284238778385),(882,4722875425365424341009),(883,1094503917638443206),(884,936862535235526815),(885,576525630872182843),(886,8670987639222433071242),(887,972895730972352647),(888,119310904770702),(889,4722875425365424463904),(890,105563720712225),(891,113813011087505),(892,118210788794503),(893,15704998011),(894,806210858115325990),(895,1094503917571096746),(896,481917598943272974),(897,16644751479),(898,16644882551),(899,1080969476168491066),(900,711618772930617394),(901,1094477525801844870),(902,111608618246170),(903,36574359983911165934223398),(904,38219645824560842188029688770984140825),(905,1099011914909302969),(906,16375980203),(907,132506923630800),(908,136905506832562),(909,13959954585),(911,12952387614),(912,396364601467789343),(913,7932820615056929751176),(914,16175005856),(915,1116998270905221177),(916,14497210528),(917,1040449725382910154),(918,13892845721),(919,87971198615630),(920,131957100494959),(921,1085485171966918672),(922,136353267245134),(923,117660630048832),(924,117658348347422),(925,1117010368217661497),(926,517963990832963606),(927,14563876983),(928,136350046019614),(929,1080977170870689822),(930,4464404830053214715921),(931,1117025761380720704),(932,136352327721024),(933,136905506963634),(934,1094504467595583658),(935,15436013683),(936,1116998271308406814),(937,73148646198809852367519858),(938,1117010368218013782),(939,136905507012824),(940,136355549544577),(941,132506856382671),(942,127008761389254),(943,62871780463815627174445190),(944,1080992564033478686),(945,1035941174596984862),(946,1089997560506671187),(947,1053955573106466846),(948,1090003064104951922),(949,1089973372055986237),(950,927847083804196911),(951,4243192539750297198647),(952,132506722033840),(953,132505111175335),(954,16175169712),(955,131957099716711),(956,16175014064),(957,131957100232815),(958,544983387358937113),(959,1040445877024571527),(960,8633940967657606479903),(961,517946946456313882),(962,1121523315305160857),(963,7084382987553988771984),(964,126449877377063),(965,8929151952371149299727),(966,4353683833213707083801),(967,1117005970171502670),(968,74962034757095557964619807),(969,9150639008432972570679),(970,936862532081139847),(971,4464643520832861315094),(972,4353724365610353369110),(973,725149913113395256),(974,806209208243904534),(975,797207507151290400),(976,1116998270905163831),(977,9150639005139001606187),(978,1040449725315334286),(979,131954281291804),(980,481935193209561117),(981,4058747597217444741134),(982,129207784038539),(983,4722911454162376327200),(984,576527830432210991),(985,132506923581610),(986,4722659247084745785361),(987,4722659249284775673885),(988,34760712756848120325087279),(989,7084261359569871495198),(990,8744333213820420489264),(991,3800470679781707800623),(992,132506654728337),(993,463901001410535438),(994,4353683833214512390169),(995,4464643520833666670617),(996,4353949547791953354774),(997,129758143275051),(998,132506990731472),(999,50033282474015),(1000,1053969320827814095),(1001,1080959577744744497),(1002,128656685785135),(1003,549472143847800863),(1004,4868253729770947229509292613566546),(1005,118761685901462),(1006,14430101654),(1007,132505044336838),(1008,132505581248714),(1009,14430126230),(1011,8523368657784717566090),(1012,14430109856),(1013,1053955574985080863),(1014,4280162589091381600311),(1015,544997684567400496),(1016,75264635376617605148704920),(1017,1053955574985900090),(1018,569508638951706712825812877359),(1019,4353827965996116664345),(1020,4353895502396998934550),(1021,4722659249833927507985),(1022,1094487969752801310),(1023,16711803040),(1024,549489187821445149),(1025,8855364976075640152118),(1026,16712007864),(1027,35667554839643913395298335),(1028,1581102),(1029,136905573990569),(1030,648548036309671951),(1031,783705503623798799),(1032,128656820789446),(1033,15503859878),(1034,1099011915513651410),(1035,4501275802401184669725),(1036,544971293066723360),(1037,7895918111459421577231),(1038,1085496718316282025),(1039,1121528813870252208),(1040,16242106577),(1041,1117025764266959021),(1042,1022375945392742442),(1043,1080990366889271354),(1044,1040449725517127830),(1045,62871780463815627778539664),(1046,4722915986900672438303),(1047,1121523315976634542),(1048,968387729405624455),(1049,136904701657295),(1050,134156190752941),(1051,13893116057),(1052,4722875425365692776465),(1053,18278913346428877290350811951474761742),(1054,131954281291866),(1055,101716503879823),(1056,72846488431799445993488416),(1057,549489187821674527),(1058,107295856132375647535620130),(1059,133606435250342),(1060,1121523315976634537),(1061,132505111339181),(1062,1121530463808970968),(1063,4353679321917498269718),(1064,126456320450662),(1065,576527830432489551),(1066,4353823445353052389407),(1067,35667370430758769427931215),(1068,129758144512206),(1069,1040450275608510671),(1070,1121528814205984976),(1071,58829979639834),(1072,4722659247085215547417),(1073,486447590205251631),(1074,72846488431803294284185632),(1075,14496768145),(1076,128655343706227),(1077,73144218453276366022639641),(1078,8928778137106114813999),(1079,128658364301519),(1080,294663884419202946561789394975),(1081,63228026216474),(1082,136905507037415),(1083,549504033309073455),(1084,7084067686094666686493),(1085,4722915986902954401823),(1086,127558852821209),(1087,134706416214162),(1088,132506923581646),(1089,508963937799643153),(1090,75264635254966529005322272),(1091,508932599234945041),(1092,576525631207882843),(1093,4243142982560129671199),(1094,16175161513),(1095,101716503879814),(1096,4759768921210364354577),(1097,14462706746241732370438),(1098,1080969474289442846),(1099,133055404236998),(1100,133056410878167),(1101,1121528814138753193),(1102,70727990168072286760460347),(1103,16175169735),(1104,118211527041177),(1105,1094504467595583690),(1106,133605830860978),(1107,16175161543),(1108,4759620302422661128209),(1109,972895730300936330),(1110,15503999142),(1111,549489188157407306),(1112,1094504467595583694),(1113,1040450275608019079),(1114,133053592002706),(1115,1035907082286850064),(1116,16175161561),(1117,7084346957107501006992),(1118,133605830910133),(1119,1080969473886789656),(1120,1080981571199049814),(1121,132506721837201),(1122,16175161504),(1123,8855401031262616313939),(1124,16242106528),(1125,133057082106083),(1126,1090003616747094222),(1127,16175161576),(1128,1121529911972421813),(1129,134156593365165),(1130,133055404237007),(1131,1058470171206344843),(1132,95668787273867),(1133,132506990272685),(1134,15638061258),(1135,1058460275534192779),(1136,4464643520832861364249),(1137,1094493471136538771),(1138,128657290559695),(1139,103916332540050),(1140,16175161520),(1141,136905574113496),(1142,8523368657784717525126),(1143,114363102134414),(1144,38688024570140332564652057),(1145,1094493471136931987),(1146,98416425255046),(1147,1094498968359354514),(1149,391843957598208031),(1150,118761685926095),(1151,1040455772025503878),(1152,136905372664016),(1153,927828394320977935),(1154,8892393607403165458577),(1155,127008157253798),(1156,1040455773166624934),(1157,7342335626572483805222),(1158,15503859751),(1159,8523413693780991524998),(1160,8707921672960638042284),(1161,8855274904080005603375),(1162,73450951463264431780536494),(1163,292188609947429304022713425967),(1164,15638126742),(1166,481935193209790495),(1167,127008760782983),(1168,117657945956491),(1169,1121528813870399654),(1170,1117025764669620397),(1171,113810192146577),(1172,124806650757288),(1173,1080966175754420251),(1174,1085496717980688557),(1175,1089970077414260850),(1176,837768498281513018),(1177,810742502202261534),(1178,8929151952371149840465),(1180,1094503917571063974),(1181,8486466157489234174016),(1182,1094503917638443174),(1183,16174669997),(1184,129207784399021),(1185,129207784300717),(1186,132506923172013),(1187,16175136944),(1188,132506923630768),(1189,133605092409491),(1190,136905507045564),(1191,927798153926205494),(1192,1099010266178748588),(1193,1085496717980590253),(1194,14496825425),(1195,133051511169054),(1196,869298093518282912),(1197,1121528814205984944),(1198,136905036882101),(1199,136905372598448),(1200,134706349539536),(1201,134156593750204),(1203,62265509529859517418168362),(1204,136903762010258),(1205,133606435250393),(1206,8855148803289835233310),(1207,8486430102296889712670),(1210,7969961829223145652376),(1211,1053941280395296874),(1212,98967590625448),(1213,1035941169227751463),(1215,4058499894839288782865),(1217,3959676955),(1218,128658296397871),(1219,963853886832238615),(1220,9187564043226314031272),(1221,517946396499173398),(1222,1053944571010342955),(1223,86867525984283),(1224,7600743148397011410975),(1226,4665414770292381391469059561095215),(1227,391843957598109727),(1228,36574359938862522055385113),(1229,4722659249834464370713),(1232,355810761995763743),(1234,133055269232695),(1235,14429659271),(1236,8486213926217247629345),(1237,9187406391946964574286),(1239,133057081778349),(1240,13959946393),(1241,131948845293658),(1242,132506722099376),(1244,8560329705971848167591),(1245,6530723929370300702752),(1246,1067411942136045615),(1247,132506990280849),(1248,132506721845393),(1249,963817603619627039),(1252,7600923336367873310753),(1253,1121529912375124149),(1254,1085496718316142761),(1255,544971292731113504),(1256,1117024662808698958),(1257,508942495779258400),(1259,132505111232672),(1260,1117024664687747178),(1261,126457662529583),(1263,247607957310063223079140941863),(1265,8966203116541158310062),(1266,136903694655641),(1267,136905506963670),(1268,116010960453811),(1269,132506923434160),(1271,16174817433),(1272,4243161012903638130719),(1273,1117023007769755754),(1274,4464621008333423632416),(1275,1089999766509543502),(1276,128656685883470),(1277,131955220668463),(1278,1116971876787626000),(1279,74958714054896727640891424),(1280,7600923328665922953231),(1281,549497984518864975),(1282,131948911779867),(1283,74959230563730791508213790),(1284,67076316872730),(1285,1121528813870317752),(1286,117653784223767),(1287,74961886858873346871123982),(1288,134702188298408),(1289,1094506666081501295),(1290,837719562094108699),(1292,2596443082875446996613553537155103),(1293,1085494517749383337),(1294,508942496047685664),(1295,1117005962520567865),(1296,15436791927),(1297,136352327802970),(1298,1080962878159519856),(1299,1067482314907189278),(1301,7084067686645966045206),(1302,864793391291850816),(1303,136355549028442),(1304,16175161537),(1305,124807523311784),(1306,16643973210),(1307,1053944577990287390),(1308,1099010266178789557),(1309,136355146326136),(1310,126452092461158),(1311,128655343706166),(1312,594281947880267333963476230187),(1313,1080963428250927248),(1314,7600896314764337471503),(1315,1089973375009251358),(1316,102265185591326),(1317,136351925067834),(1318,16241868923),(1319,102264782938136),(1320,136355548946544),(1321,126454038716440),(1322,133051108515864),(1323,12483256374),(1324,98967590600794),(1325,8855473044873370263623),(1327,8892389113697733558444),(1328,1117019163908300858),(1329,136355684073591),(1330,1040450275608486038),(1331,1089998118585032911),(1332,1058470170803527819),(1333,113262180917326),(1334,1040450825364299918),(1335,8855504605810728960144),(1336,837701418608730139),(1337,1117024659587473438),(1340,4722659247634904244241),(1341,4722911475606074622008),(1342,130304208887976),(1343,102264246067216),(1344,1080966173405634672),(1345,4169428079254035374094),(1346,126450682781723),(1347,10603683867),(1348,8486466127797655748697),(1349,1089999768120082543),(1350,1053968769125048378),(1351,128658296397852),(1352,128658296397914),(1354,3947959048583220944913),(1355,4464621008332886638617),(1356,105561371533376),(1357,133054732394574),(1358,1058460275534078091),(1359,837749804301860987),(1360,105565599522880),(1361,131953878589552),(1362,8486430085806564425806),(1363,132506923163821),(1365,1053968767246000158),(1366,114912589373578),(1367,86867458924577),(1368,62266210569203409022738474),(1369,8855121781696299016225),(1370,936862535571259531),(1372,1080990361922691111),(1373,14497095825),(1374,1117024664419311718),(1375,576527829895536695),(1376,9187573055923462799541),(1377,1053955575388168256),(1378,128656685785178),(1380,1085466478122246234),(1381,1035941176878686272),(1383,128656686456943),(1385,15436013658),(1387,1117019164310954048),(1390,8486150854381987700785),(1392,131956831346800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc943b488dd0ead 0x1c1c42183df118e 0x225407382d1060a 0x20f405a88670c36) (w 0x140c04287590f4e 0xed4217401f803e 0xb4630b860a810b 0x19dc28d83b50d81)) (q (w 0x16b405b8642878f 0x170405b86568957 0x1c9a38ec4ab0a36 0xa8c3c147278c7e) (w 0x21f618e887c8fcb 0xf1c3aa855f1445 0x7c3c783a10752 0x195c28d8642878f))) (q (q (w 0xf1c1f5887c8abf 0xb461da82d11172 0xf1e360851b0ced 0x21f247cc2c7024d) (w 0x141c28187cd0866 0x214511832b07a6 0x7c30b878f1172 0xf9c4b0861e810b)) (q (w 0xea445c831d010a 0x1af2042c3d305a2 0x1a4a168c6770a3a 0x10ce00f866f0a3a) (w 0x22fa042c0850169 0x7c43384230e22 0x1d5c04283870eb2 0x1d64042873d0ed2)))) (q (q (q (w 0xe341758344816b 0x141c28288a905ea 0x2d42c6835700aa 0x15633d86090cea) (w 0x15602a80bd0c85 0x2d61ed83f905a1 0xd1c4f3847510ea 0xe2433c876900ba)) (q (w 0x210c48e887905d6 0x219c182870707be 0x1d6428385050a06 0xe1c33d86090cea) (w 0x2143d380e700aa 0x22441c48a08860b 0xc142c687a701ce 0x15633d850300aa))) (q (q (w 0x13e442f88590cf1 0xfa418980e709c6 0xf444c88970f4e 0x1544608085003e) (w 0x92a02ac6730eb2 0x7c28383471402 0x16341788357060b 0x7c01e861b112e)) (q (w 0x15444a867b010a 0xb1443c87068713 0x1da402a88950f4e 0xc121fcc3891182) (w 0x15444a801f1276 0x108c33d858d06ae 0x1d6404283f90eae 0x15444a861b0712))))) (q (q (q (q (w 0x223c2c34055810a 0xc64187840f058e 0xe261628706860b 0x141c1a380570495) (w 0x1474042861b0b32 0x5f43ec43f980aa 0x21428185ff0646 0x2ac06c44758eb2)) (q (w 0xa1c18280090042 0xf5c18d840f02ea 0x1da425d88c708ea 0x108c3ab84e309d2) (w 0xfe417882f305a2 0x147404288c10eb2 0x108c05a40ab80aa 0x14143ab89e70826))) (q (q (w 0x2d604287590a0e 0xb1c04783fd0ca5 0x15428e85070826 0x7c42c40d985a2) (w 0x36427184f907d2 0x3660428759016a 0x364361832b0b01 0x231c02a851d107a)) (q (w 0x194a06cc0b50ed2 0x12bc16287070fda 0x1da406c842309c6 0x230441e8759016a) (w 0x2d602a851d010a 0x103c0be8019005d 0xb4421184e90646 0x26c405a82f105e6)))) (q (q (q (w 0x21430d80ab06aa 0x5aa00cc8c10eb2 0x12942b182d107b6 0xbbc17a84b5102a) (w 0xdc417583270ed2 0xf0c361836f118e 0x225450287a91412 0x141428188c10032)) (q (w 0x18743ac84d30a0e 0x15428e86b50d0a 0xd1a00cc7a7107a 0xc9c02e854d06b2) (w 0x49c03d83c305d2 0xdbc1b987e301a6 0x1a1430e85070a06 0xbc43b4883d0d6a))) (q (q (w 0x21444b831309d2 0x7c01e88210bfe 0x225450287590032 0x281450480550a3a) (w 0x147441e8503112a 0x178c1c4402f80aa 0x15601787a7107a 0x1541b780f90fc5)) (q (w 0xf441085ff005e 0x6600f87590032 0x7d41cd80f90e49 0xdbc1628019010a) (w 0xb141ce402f86ea 0x104c1fe855e80ab 0xf0a02ec507119e 0x10bc1958503096e)))))) (q (q (q (q (q (w 0x1c9c38e82568157 0xf9c25682130abe 0x1414163808f00ba 0xf1c17987250232) (w 0xf43aa83670f9a 0x182c00f8019010a 0x641b7802f0c2e 0x11440558054805f)) (q (w 0xbe00c8617005e 0x6401786171445 0x2140cd8018805f 0x1761b3848880ab) (w 0x217202ac01900aa 0x10a402a40ab86ce 0x280c21740558032 0x7c28183d7119a))) (q (q (w 0x21400c8725005e 0x2d602a8a230926 0x187a069c4f90f99 0x62c0698a23104a) (w 0xb141ce82c7011e 0x15400c80b50c16 0x10bc110801906ce 0xb14163839d13c6)) (q (w 0x182c0428019003e 0x1d5206cc055016a 0x288c01e832b115e 0xbc00f8503085e) (w 0xbe02a80b50c16 0xf41ed88570ea9 0xbc46784131102 0x2d430580d9078e)))) (q (q (q (w 0x15400f85070a0a 0xf5c466402f8032 0xf4466878080ab 0x1d4400f83d70ce6) (w 0x21400c8725005e 0x146c07385e0816b 0x233421780b510be 0x7c1eb8a23007a)) (q (w 0x64392802f0ea2 0x215c1e340b5810a 0x2204458841307b6 0x14142288055119e) (w 0x2d43aa801f0a0e 0x1e4404280190e4a 0xbe01787511446 0x10a427184f900b9))) (q (q (w 0x212444d83ea80bb 0xf1205ac42b0eae 0x185c01740d981d6 0x21402e40198032) (w 0x64219801f0f1e 0x7e22b80aa8033 0x213425d80b50c1a 0x7c44948832805f)) (q (w 0x2d425d802f06ba 0x64289402f909a 0x72c0178aa480bb 0xadc11640858032) (w 0x27944d580a511a6 0x12d43f884a5094e 0x1d5a05ac1cb0a6e 0x3e601783e90852))))) (q (q (q (q (w 0x65c22883350885 0x276c31780f90f66 0xbc0e580850446 0x18bc4bd81c0810b) (w 0x13c40ed865d032a 0x1ecc34a818311d2 0x29aa07cc50d0532 0x25341228929056e)) (q (w 0x3e41f4889b0a6e 0x21401781cb08a2 0xf9c05a89f681f3 0xbc0e5808501f2) (w 0x2160868860805f 0x19ba05ac269132d 0x4242e8416b943e 0x65e1b2848c82fb))) (q (q (w 0x270c0fa82c50bdd 0x70615e81f48337 0x1a2a0cdc19b0ce2 0xb0c0fa42218f62) (w 0x6940b382ae85a3 0x76c0f285d2855f 0x12d40cd888485d3 0xaf433887030a0a)) (q (w 0xed432489a503ea 0x19c4161808f05d2 0x192426781f5057a 0x28c1be42e98e06) (w 0x794399881e8147 0x1a8450c82ef83b6 0x23c174868b10e2 0xaf416185ef0ce2)))) (q (q (q (w 0x14140cd81f5058a 0xba632487031442 0x14ea182c1e70109 0x21842d943238e76) (w 0xd6608c872c868f 0xc8a1b8c2c51035 0xd8c09083d90772 0x17c182868b0b66)) (q (w 0x19c41b882c50bde 0x66c0fa82bd0032 0x1f0a1b8c6310c92 0x18c4324867103ce) (w 0xdc61b881f5057a 0x13cc34f88750645 0xba40cd85130d32 0x641b8869d08c2))) (q (q (w 0xc8e31881c10ce2 0xd1e324819b068d 0x144c1b8c4ef0d31 0x118417483230d46) (w 0xc8e31881c10032 0x144a1b9c3b710cd 0xb0c191438988b6 0x4fc2b4432383ea)) (q (w 0xf1620f8946873b 0x13aa1e3c16f082d 0x204c38b43f98776 0x1a8421089cd02e6) (w 0x2ac41144178646 0x10861f5845107d2 0x10a61b5820b11d1 0x1e7a210c3eb0842))))))) (q (q (q (q (q (q (w 0x108442e848d0e76 0xaf400c8671082e 0x7d41f482d10336 0xc8c35083eb08a2) (w 0x1cec2148864882f 0x640cd86110976 0x1a8422885010ce2 0x7d430882b50646)) (q (w 0x10a613488188843 0x882217c7450b21 0xd84168863105d2 0x1a8c1b883230d42) (w 0x5ec15e84208443 0x1ecc4f587170326 0x105c16883230d42 0xeec2d9437183ea))) (q (q (w 0xb5c35282671202 0x66c0e08671139e 0x1a8424781db0c92 0x107c20bc2210646) (w 0x144a210c3230d42 0x245c34f443388ce 0x1a741b8846b0d46 0x88420b84130842)) (q (w 0xb4431882e90c92 0xb4615e80188443 0x10ba110c1f50442 0xba60cd886506d6) (w 0xb5c2c881db1381 0x10b41b8c19b0e8a 0x1cec21584e4882f 0x88419186a104ba)))) (q (q (q (w 0x1cec17444218382 0xadc22b894d0d4a 0x88419186a10c92 0x18c40e086710032) (w 0x105a174c1f50586 0x12d430886a50e76 0xc8c35086490972 0x70433880190442)) (q (w 0xba40fa82c30c62 0x6441778346882f 0x88419186a109ca 0x18c40e086710032) (w 0x64617481f50586 0x644352873b06e1 0xf9c20f80a30536 0x6432484a70952))) (q (q (w 0xb0c31881c10ce2 0x105c28084510442 0x64619186a103ea 0x19c400c83710c91) (w 0x18c419186a10382 0x89c30884210586 0xba411081f50322 0x184419186a1085a)) (q (w 0x8840fa8191044e 0x5e43bc42ef85d2 0xd1e21584e50eae 0x89c30882ef0d4a) (w 0x88419186a10322 0xb4a0c8c2e903ea 0xa7415a86110842 0x6433882e90322))))) (q (q (q (q (w 0x6460fa819b0382 0x190a0e0c46b0acd 0x290448942219006 0x19ca174c1c5038e) (w 0xc8e33e82ef89de 0x19421b8c2cb00b9 0xb0400c441790be 0x108615f863a883f)) (q (w 0x1a4a215c01900be 0x10ae028842b11de 0x4942cc80530841 0xd5420f85f70856) (w 0x1c341a644218032 0xf643568a050622 0x28141e1442b8a06 0xf3c1a083c38d5a))) (q (q (w 0x10ac34985050a06 0xd0636583a506aa 0xd042de83550e35 0xd041aa85fe8683) (w 0xd0416085f68683 0x641aa87e90d42 0xe9c19c85508683 0x1f42a580d1006e)) (q (w 0x13414a81c3054e 0x85410d814513be 0x2c42bc82590296 0x18ec334892b04de) (w 0x1a1415f82bd0ca6 0x17742fb86b50c3a 0x141c28285030d96 0x166408e81030842)))) (q (q (q (w 0xd0409185bd024a 0xed406a40378032 0x1f608487b6809b 0x113a068c2c70bed) (w 0x2abc33940d58676 0x19b413486588673 0xe9e261805c8677 0xf3e35680eb0cd1)) (q (w 0x195433e89f50d99 0x10ae26585128843 0x3e2217c3a50fed 0x131c08f40f99172) (w 0x6bc21f819e88eb 0xb4a021c1d90086 0x114c14682690ed6 0x1b320cfc67d0032))) (q (q (w 0x67e1d0819f0396 0x1b220d7c7b1011d 0xb1c04784530842 0x145a210c4d30582) (w 0x273c0f2859b06da 0x1954163808f08a6 0x108621082c10cfa 0x79420982e10b35)) (q (w 0x114c08f89cf09be 0x9a400c82c7011e 0xe84160867d0caa 0x23c42ef42e18842) (w 0x114c2ff81190b7e 0x64162866b0caa 0xb8436682c10cfa 0x293432f42e186ce)))))) (q (q (q (q (q (w 0xb1417086c908c2 0x19f408f82c7011e 0x1e9435142e18582 0x114c3b582d48843) (w 0x106221fc2cb0032 0x12de16584198032 0xc9417083df0bf1 0x117c34a86af007e)) (q (w 0x7cc31e859b096e 0x10fe335843f03ce 0xd3c1a880250085 0x7ec0338379032e) (w 0x64219402586ca 0x6ea25bc2cb0087 0x47c07585130ed6 0x19ac17085f908a6))) (q (q (w 0x9404782cb0032 0x96357843f0d92 0x282a0ddc4b7011d 0x9a42df86cd0776) (w 0x108225bc25d04ce 0xb5a210c0ad017a 0xdc454584eb896e 0xb2c00c8453023e)) (q (w 0x107424e86cc8a2f 0x10242b9854d8826 0x96414f81430a62 0x1adc21084b705a6) (w 0x17e4229811f0c42 0x1d4c165801905c2 0x47c28b81ef03d6 0xfac36482cb0032)))) (q (q (q (w 0x47c2a684088843 0xa7c29885730ea6 0x1adc16b82d303d6 0x1ed41f5811f0c42) (w 0x7ae165801908a6 0x6408f84b70ea5 0x75c32a81eb0596 0x1b140dd86550842)) (q (w 0x10fc364866b023e 0xd420ddc0250b36 0x67c1c741eb86c2 0x1954165811f017a) (w 0xb842fc81eb05e2 0x67c17d86a2833f 0x19ac21f86c903d6 0x79437185de833f))) (q (q (w 0xb2c00c866b011e 0x27ac1a4844683d7 0x7ac0e881d508a2 0x942cd81bb033e) (w 0x23a2012c43f0d92 0x76c275419f83a2 0xb2c00c84531292 0x7644dd86cc8377)) (q (w 0xfa40dd8403083a 0xb2c00c84530f66 0x72447441bb8caa 0xe420cfc19f0376) (w 0x67c36441bb817a 0xb2c00c811f035e 0x1a04289419f8d2a 0x6421f8025033e))))) (q (q (q (q (w 0x1aba012c11f0596 0x17e42ef80e510be 0x154462419f85c2 0x225c17586a2835f) (w 0x20417881c5002a 0x166c49a889103d2 0x146436683b51576 0xf7c3e781af0d92)) (q (w 0xcfc31086b70d5e 0xafc047805f08da 0x144c22982e10bf2 0xafc047846d023e) (w 0x121a00ac19f0d8a 0xd8424684891172 0x119c36486c508a2 0x23c08f851308c2))) (q (q (w 0x19f400a8695057e 0x1b12040c66b004a 0x76c474848d137a 0x14cc02c81410386) (w 0xa5415385250a96 0x5340a2814b13be 0x9bc12b8259042a 0x1a1c24583610d9a)) (q (w 0x23c08f86210d6e 0x16fc07280b1057e 0x17e400a8695106e 0x67e2ef865505c2) (w 0x7140a6804d0d7d 0x4942cd805303d2 0x17e415f808f0bfe 0x1b341ad865505c2)))) (q (q (q (w 0x141c0cf86c90a32 0x19f400a86950102 0x56526866b004a 0x13a012c50d0385) (w 0xe6045808d0072 0x52027c45305ad 0x1e2c1a24081857a 0x27ac0bd87168117)) (q (w 0x67e28182d4811b 0x72649784ef14b1 0x14342c986dd0be1 0x76615e8a4c83ab) (w 0x3bc1c1886b0151 0xc01a8033077e 0x4e429a852b031e 0xaa40d181690a4a))) (q (q (w 0x140c0e282d505ae 0x10c4526828d0a1a 0x21b435b862109da 0x13bc2ef810901ce) (w 0x295404286548007 0x140c029859b06e6 0x13bc364800310da 0x233c46587b28007)) (q (w 0x233c43586c8806b 0xc0e140a989da 0x1b342298a9681df 0x1b241db8a55076a) (w 0x18f20b4c4ed1172 0x29340b481a38586 0x24d4286808a82d3 0x293422383250346)))))))) (q (q (q (q (q (q (q (w 0x22e3de8a9b09da 0xe28680030db9 0x22a077c50d01dd 0x21aa045c0250306) (w 0x22ec4f541eb88a6 0x1b2201ac035011a 0x6e408d803503d6 0xc8c0b483d909da)) (q (w 0x295418980a883d7 0x166c54d837306a2 0x3bc001805100be 0xe43684530d5e) (w 0x17e44d881eb14a9 0x22a001c3230006 0x1e2c436850d0a06 0x1b24191836906b6))) (q (q (w 0xd2001c00306aa 0x5a41ec81af120a 0xc8c001845106ce 0x293415e81b909da) (w 0x2932001ca4d0346 0xb1452640358586 0xad415b81c88117 0x99c12a40a9949a)) (q (w 0xd4012808e81df 0x103c1f4402580a2 0x138419a834b088a 0x64c22a8501088e) (w 0x293405481c90512 0x1cba0b4c1d909da 0xcfc52a853b0206 0x142c4ab80790f8a)))) (q (q (q (w 0x7641918035011e 0x68e00184ef0c96 0x5fc4a486ad058a 0x24006816902f2) (w 0x13bc2768a4d0462 0x8f412e82130006 0x1ab20b4c035107e 0x218452a41799292)) (q (w 0x35c1ea80dc82ff 0x5a4281886114aa 0x90400184ef0c96 0x79c00b801b0462) (w 0xd404781d90646 0x72613387c4802f 0x35e06b831f01b5 0x1eb41f48315081d))) (q (q (w 0x18540af847b0826 0x140c06b8103002e 0x72452a81690a1a 0x84c285864b12ae) (w 0x1ab40f38241027a 0xc8c00184ef12c6 0x8c401a808f03b2 0x22d443f85010896)) (q (w 0x9a412b401789da 0x3341d884e70d62 0x5a400b80ad0036 0x192c4ab81c914aa) (w 0x84c285800309de 0x5e43f81d90646 0x20e06e808301b5 0x1ab435882690345))))) (q (q (q (q (w 0x1c404188b90776 0x24006809f0132 0x255c0e48a55002e 0xc8c01a84ed0a16) (w 0x192c0b4821303b2 0x2934162800309de 0x2661b98592802f 0x43408780cd94aa)) (q (w 0x764191800309de 0x10407640d792ae 0x9601281830536 0xc8c0f38017149a) (w 0x102c01a808f03b2 0xd4047850301ae 0x2ab2020c1d90646 0x76c4e640d7808a))) (q (q (w 0x110c0c183e90386 0x2a404680d7088e 0x14401a808f0a1a 0x1d2054c4ed08a2) (w 0x9203ac36b06ba 0x2a403a89eb03b6 0x1ab400b8035149a 0x13b400184ef0082)) (q (w 0x2194134864a804b 0x2b244ae86b1155e 0x140c228819706ca 0xc8c00184ef149a) (w 0x3403c807103b2 0x13b401a80250012 0x10437986ac8083 0xd4047800309de)))) (q (q (q (w 0x1d628181d90646 0x25c04e83bb0105 0xa740e181830536 0x9a452a86b1033e) (w 0x192c03a886104ba 0x144526850d0a06 0x240068071002e 0x10435681e7004a)) (q (w 0x764191800309de 0x295200bc035011e 0x5c081810d0e5a 0x94004800d00f2) (w 0x764191803512ae 0x11f200bca4d058a 0xc94223844b08a2 0x13b42868503068a))) (q (q (w 0x1bca012c00309de 0x10541fe40418a06 0x1ac4134886480eb 0xc44274407992ba) (w 0x140c1b9817e8107 0x22c19c81db0646 0x764107800309de 0xc277864b006a)) (q (w 0x2b241b58078812f 0x6bc27640798a06 0xd4420083e8813b 0x2741ae87170c66) (w 0xce404b845100f2 0x22c00b84ed149a 0x13bc32581d90646 0x25fc2c940798006)))))) (q (q (q (q (q (w 0xa614281810052 0x25e13e84bb07f1 0x5e204ec5030dbd 0x2a6a054c413082a) (w 0xd6c1a840d786a2 0x940c181d481b7 0x164c02980db1536 0x22c4ab801706e6)) (q (w 0x23c0ec832303ce 0x5fc00184ef006a 0xc8c0f3864b0a06 0x13bc01a808f03b2) (w 0x5c06b40258006 0xd5c43080cc802f 0x140c0128355002e 0x23c0ec832303ce))) (q (q (w 0xc277864b006a 0x7640458338802f 0x5c012c00309de 0x5c47486ac802f) (w 0x1e400184ef09da 0x1e447484ec802f 0x35e4a08a58819b 0x5c178850d0e1d)) (q (w 0x142c01a808f029a 0x13bc32580cd0d5a 0xa406b40dd8006 0xc4c17f809702c6) (w 0x1e42768a4d0a1a 0xc1452a83e9002e 0x2a6c06e86b10a06 0x192c354814d1342)))) (q (q (q (w 0x13bc06686ad03ce 0x23c0ec83230006 0xa60458957006a 0x13bc06680410d59) (w 0x23c0ec83230006 0xd5c04c4041806a 0x22c4ab850d0792 0x334356801705e2)) (q (w 0x99c52a8035011e 0x76419180250082 0xe00184ef0c96 0xa400182fd1535) (w 0x43c41c4003802e 0x132408f40178a3a 0xa60018512804b 0x19c2012c0250a25))) (q (q (w 0x1b742ca40359456 0x1de450540418be6 0x22e25a827680f3 0x25e51285190ae1) (w 0x17b204cc5fd0e51 0x10b44a340cd9322 0x37628187fa81af 0xb4a076c3730b2d)) (q (w 0x57e28186730672 0x19e20b1c53b0bed 0x1d7a0b4c65909ea 0x41c2c6406180c2) (w 0x5e604485cf0bd6 0x43408780ed0b75 0x19e437d82c50bea 0x13cc162833881db))))) (q (q (q (q (w 0x1bec15e86fb01da 0xbe245802e81db 0x1320bfc48b0031 0xa34520404d86b6) (w 0x65e27b80d88303 0x15da0cfc1210e59 0x43c04e41a38a36 0x6be28e86e4813b)) (q (w 0x1fe20eac3ef078d 0x122c07c41d9899e 0x37608780dc81f3 0x2412030c00700c1) (w 0x13dc44e41eb86ca 0xb2c00c82d4841f 0x90608781ae8463 0x83a13ec46d0781))) (q (q (w 0x8e426e420f81ea 0x8e62858503071a 0x1aea144ca990cf1 0xb1437d429589e6) (w 0xbae15e86fa85c3 0xad615b82b51251 0x253405184590535 0x202c1f3841d056a)) (q (w 0x13b43a584b50eae 0x28ec17fc6fb070e 0x1c8432b43058742 0xc141b782e10bf6) (w 0xd1c46c840e862b 0x1c5422c8311033a 0x2534051829b0586 0xbfc21184b5070e)))) (q (q (q (w 0x13b437d874b07ce 0xa140598494833b 0x108c272819d056a 0xc1418a874b07ce) (w 0xb841c384ed06de 0x1c6451d419d8df6 0x179a0cec4ed033a 0x8dc0ea42858f76)) (q (w 0x7740f384db05a6 0x96416b88fb0252 0xfdc17342ff817a 0xb9c048839085cf) (w 0x150424e82250002 0x149c29285530aea 0x59c11b82ab0272 0x265c47d82d305ae))) (q (q (w 0x17c2173c269017a 0xb9a182c5f509e6 0xaba18ac50b0a06 0x96416982d7046e) (w 0xc5411bc0bd11f6 0x13b4249850b0a06 0x9a437d828d01da 0x674175828904f6)) (q (w 0x1acc30c82e1060a 0x140c11b42af89e6 0x1bec14680ed0a16 0x674175828904d2) (w 0xc5613d82e1060a 0xc8e27986b30c32 0x8941938377077d 0x4e411c85430af6))))))) (q (q (q (q (q (q (w 0xaa415581670a62 0x23ec12c82d305ae 0x1a0c157832301ce 0x140c27986190d66) (w 0x3b427684930a16 0xa2413486fb051a 0xc1405e819d05d6 0x552157c27b05c2)) (q (w 0x2441c882f305fe 0xe8c25882250002 0x8e42ba85430a72 0x59c29385310a5a) (w 0x96415482ab05ae 0x2f4285815f11f6 0x140c13486a70c26 0xa3407684ed0926))) (q (q (w 0xbac144827b0df6 0xabc1708305033a 0x3b42858503046e 0xa2413486fb051a) (w 0xb84182819d05d6 0xabc353861304f6 0x1a9c30983148123 0x1a9c04882e7055e)) (q (w 0xa2418282af0c26 0x1bec146819d04f6 0x142c28182e105d6 0x24607684ed0926) (w 0xfd40ea853b04a1 0x12bc25383e70df6 0x13b428584df09ba 0x57e28180ed05ae)))) (q (q (q (w 0x57a0ceca3d0d75 0x140c16982a90556 0x40aa415f81da 0x75429185390a76) (w 0x5bc15482ab0a5a 0x95c16982d707de 0x952000c25909b6 0x148c296853b1126)) (q (w 0x2ec1f7816f03aa 0xb5c00084db0172 0x616982ab0552 0x96417c80b90449) (w 0x15cc2a0853102ce 0xfcc1c284b10ade 0xb5c15482ab0002 0x142c28183f505a6))) (q (q (w 0x9ec07684ed0926 0x60af86fb051a 0xbe405dc14d04a1 0xaac1f7816f0a46) (w 0xb4c16b84db0552 0x3b4249850b0a06 0x67437d828d04f6 0x41f384a7095e)) (q (w 0x2e613d80b909da 0x67405c80bb04b1 0x142c37d827b0002 0x4a417c86008003) (w 0x9ea000c001025a 0xb1418240b984d2 0x605c80010df6 0x2e62ed84f30ba9))))) (q (q (q (q (w 0x2e2031c35f00c5 0xaf414440018002 0x600080bb8df6 0xf9c21183af0ead) (w 0x6440008a3b0e96 0x22aa000c4ed0122 0x247c183800714da 0xda076c90f1212)) (q (w 0x3943364037893e 0x3d449585190bc2 0x167428c8598825b 0x57e1ba87ce82ab) (w 0x164c3568a830d51 0x14642ee41678d32 0x260c538416f8bc2 0x19a428c866c833b))) (q (q (w 0x89602b8a8283ab 0x17ca11bc03d0c3d 0x2c43254239879a 0x3ac32e42558b6a) (w 0x12b2157c5ed0d1a 0x17ea170c37b0456 0xcec32042f3850a 0x19ec13486ca85f3)) (q (w 0x133c33242ff8ca6 0xbcc4e943158c82 0x1a4a191c1e70bd6 0x1b02193c5f700be) (w 0x239219cc69708d2 0xcee001803d06b6 0x9ec0a682950f11 0x110c53e8448852b)))) (q (q (q (w 0x19ec22e8676868f 0xd9652d86928697 0xe0e32780bd0be5 0xe1e32084f10ca9) (w 0x7d2016c02d0129 0x237401e8a6b10ae 0x143414c83db0876 0x108c42884130a16)) (q (w 0xed43ab80030df6 0xe46001894d0006 0xaec550879b0bfd 0x1d5c40583190922) (w 0x140c12e8245076a 0x13fc14e8003096a 0x91600182cf0722 0xe2c390894f0705))) (q (q (w 0xe0e1c5896f071a 0x91433684f70d61 0x2c0088a9e8717 0x2ad43f0400b801e) (w 0x8ca007c2fb06ba 0x643fd409f813e 0xc1c06d43918596 0xeee21187568747)) (q (w 0xaf42f443bf876a 0xf1e4c7850e8783 0xf261ba85e30781 0x17cc555845d144d) (w 0xfbe22e8adc87ab 0x17cc35486d90bb1 0xf0c2fb43f78a1a 0x186c1fcc3f708ba)))))) (q (q (q (q (q (w 0x19c01f8411064a 0x1b441ad86db0a1a 0xf0e28683c2807f 0x16ea199c8a70665) (w 0x16e42de8463114e 0x10061618a8c87fb 0x23c46181f911f1 0xc4c4da8717130a)) (q (w 0x33c19983610132 0x1b6c1e180d08807 0x17da068c3250806 0xf0e36883c306b2) (w 0xf5454886d9151d 0x464189889f0e2e 0xf0c19983610132 0xc9428680d107fa))) (q (q (w 0xfda199c47101a3 0x34436d845d058e 0xb9a068c3250666 0x20dc1a582ff0f6e) (w 0x194c1f183a507fa 0xdd436487570d96 0x1a842fb8a051412 0x177435a861d0d5a)) (q (w 0xbc4288850d0a0e 0x1bc18982fb067e 0x40c36d80d10da6 0xb9e36883110e52) (w 0x20dc1a583ef0f5d 0x1b0432783e31512 0x39c50487650eae 0x1aa42ec869d0be6)))) (q (q (q (w 0x1ca408182e708ba 0xbec189831100de 0x1b4436d803f0da6 0x344178850d0a0e) (w 0x1be0e8808e807f 0xc4c4da8717130a 0xfc0688361069e 0x344453822281a3)) (q (w 0x22416a403f807e 0x1c9c42040898a0e 0x2244d888c50206 0x2b2c25c8501053a) (w 0x76c0fd81f91252 0x6d44f58339154e 0x22041f48367111a 0x276c111808f08a2))) (q (q (w 0xfdc235806e8113 0x27ac192809901f6 0xd8440887df06a2 0xfe2037c03f0112) (w 0xc9436d86e90a1a 0x1b4401f835b069a 0x1cb4085403f80de 0x2261b986f480df)) (q (w 0xafc0bc40d1857e 0xedc01640d181a2 0x2322016c13d04fe 0xf342c740fb807a) (w 0xf342ec41b58b2a 0x744083823883a3 0x174408385ec83a3 0x255448181b503a2))))) (q (q (q (q (w 0x23c1db80fb0336 0x1be068810b00de 0x346334845b0ccd 0x13e33e8019009d) (w 0xf1c325888b0be1 0x39c4c785cc836b 0xe20e8c9830cc2 0x24c2015c2030056)) (q (w 0x1c0c289403982be 0x9fe22b87cc8473 0x216ac4b51015 0xa8c33742e78426) (w 0x43c2c943338ba2 0x285432543398ce6 0xd3e16a84908697 0x144a1dbc1e90d95))) (q (q (w 0x17721e1c0190512 0x2262084c5f70212 0xc641ec43c78752 0x11447643d5863a) (w 0x116377872b06a2 0x19ba1f1c2fb06a1 0x5441ff40cd819a 0x546283850505ee)) (q (w 0xc044b588ab1159 0xa8c2f042f787ca 0x1c4c27343018cfe 0xfde38b867a87df) (w 0x82a1fcc3b114c9 0xfda1fec9eb011a 0x190a1fbc413082a 0xffe33b805d099e)))) (q (q (q (w 0x100e1b183610d9d 0x19ec2cc810f0bed 0x204441589388817 0x17c2210c35b05fa) (w 0x14c2fb43398672 0x2240bc442d8b32 0x10fe236805c8113 0xb4a221c45d157d)) (q (w 0x131433f85050602 0x131408985e08603 0x1cfc532803c88b3 0x132c08f84d10322) (w 0x11f603287a488f7 0x11642e080c108f5 0x19fc38284d10322 0xf222cc4c50582))) (q (q (w 0x304265811f08fa 0x11ee38284d10322 0x64407e87a50079 0x1c14265811f09a2) (w 0x19b438086c681fb 0x11f604781e5098a 0x1eb4076891f00e5 0x404028847d07ca)) (q (w 0x1c1423d859d01fa 0xb0433f82c7058a 0x304265811f098a 0x1ce08c84d10322) (w 0x116403987270601 0x131416282c10cda 0x3f626285fb00e7 0x1cc26883af0321))))))))) (q (q (q (q (q (q (q (q (w 0x4c4494892280e7 0x11664dc84088603 0xc1c022896b0fa1 0xd7601e835d007a) (w 0x132c08f84d10322 0x1c140e5803c88f7 0x644265811f08f6 0x11ec38283af09a2)) (q (w 0x6420e5c4d10322 0x132c08f84d1007a 0x1f3c07f85f288f7 0x1f7447e83e306de) (w 0x13440c883ab06b6 0x11ec56984cf0e0a 0xdec062882881ff 0x29b40368069026e))) (q (q (w 0x56161801480d3 0x47c27684330d89 0xf8e41d86dc823f 0x195220cc0810831) (w 0x1b7c33e847b84ce 0x166c08b863d0032 0x11f6040867d0b7e 0x27aa027c081009d)) (q (w 0x11f41b6804f03b6 0x13c29d86c8809f 0x20433e84530c7a 0x20433e85bf08f6) (w 0x20400c863d023e 0x19541348a78809f 0x640ae81190bf2 0x13436680810cfa)))) (q (q (q (w 0x67c2cd846b0d7e 0x1184364846d0d2a 0x1fa027c04f0c7a 0xc20c4027804e) (w 0x212c492404f809e 0xcf4226407f87fa 0x5600a804e8103 0x13e16580191335)) (q (w 0x169208cc1230e35 0x112007c8f3001e 0x1bbc0074045860e 0xea439283d7007a) (w 0x1dc416f805c801f 0xfc2dc84750e4a 0x3c44b83130006 0x3e00783c70752))) (q (q (w 0x16f42308a4f06e1 0x47e16285ad001e 0x169a19ec45b0c4d 0x5208fc2c7023e) (w 0x132c07e83fd8776 0x3d41d4811f14a6 0x11d4444411f8b52 0x541e385b9007e)) (q (w 0x32220cc5b50032 0xd6c47987dd0dde 0x47c1d48419007a 0x208220cc2bd023f) (w 0x1f3c2da444d807a 0x1484178839706de 0x4742bf85a106ae 0x117c22683d9024a))))) (q (q (q (q (w 0x3c2de83a90b62 0x235420c85ab023e 0x20d41f343578752 0xeec25a834f07de) (w 0xea41ab83bb9396 0x144a1abc419023e 0x16c422f83ef949e 0x16f428c841906b6)) (q (w 0xd5c2e084c5001e 0x11741f7444d8b52 0x16f428c80450b72 0xd5c2e084c5001e) (w 0x10641d4844d0b52 0x16c4527887a808b 0xf6408e85a1008a 0x170428c84c5089a))) (q (q (w 0x47c2d4841906ae 0x3e1d4800f0b7a 0x52022c1fb06f1 0xf400a411f9272) (w 0xa6614c801486af 0x17c435681f70b25 0xfbe39e85b486f3 0x16ec17a88370d21)) (q (w 0x134426c826f071e 0xbd41df87a285eb 0x4bc0a889970d76 0x85400a85270aba) (w 0x4ac0c880bd043a 0x52c0c586b3030a 0x7140b682bd011e 0x16c0a5825b132e)))) (q (q (q (w 0x23c0c880bd09a2 0x5b40e241518a0e 0xac20b6c145132e 0x142a383770bc6) (w 0xa4c11d81390a62 0x152c47d86ab01d6 0x6240c2812b0596 0x23c0c586830d66)) (q (w 0x20dc2dd42158a06 0x265c02f826b0d22 0x62c10a814502da 0x276210ac507011e) (w 0xd8c09285ff0132 0x17c02986910b2e 0x9bc2b087c684d7 0x6441d485368563))) (q (q (w 0x14141c08215002a 0x514281814d09a6 0x277c0a5812b030a 0x26340c586830d66) (w 0xbd600c808f051a 0x17d21bbc17f0d85 0x1944282811d0f8e 0xea4392438f8032)) (q (w 0xefc2508190877f 0x8741c787250742 0x2c4158438f8ca2 0x1944282811d0bea) (w 0xac634186b30032 0x19440dc81510429 0x17d20a8c0190322 0xefc0a882158582)))))) (q (q (q (q (q (w 0x16ea0a8c0190562 0xddc3d1815113de 0x1b0c0dc80190cce 0xbd20a8c019057a) (w 0xac63e2825d04c2 0x17d413583e3038a 0x4742dd85970302 0x141c2828123024a)) (q (w 0x1a0c35986510372 0x11c44ec82bd0cce 0xba20c0c01902a2 0x194428389df06d2) (w 0xaf433386830d66 0x27640c085ff0032 0x96a174c15108e2 0x9ac05882e90562))) (q (q (w 0x199c32881b90a0a 0x54423889d9057a 0x642dd82150032 0x8541418586842b) (w 0x11c44ec81810bfe 0x620a8c01902a2 0x1ffc3f941818966 0xaf40a8818b0582)) (q (w 0x2643f942158032 0xaf4160821503aa 0x8560a8818b0032 0x52c10f82170319) (w 0x141412c8257028a 0x194c28c8656842f 0x38c15680f0843f 0x14c40c68547014e)))) (q (q (q (w 0xb2c28287c504c2 0x61c0c5812b0032 0x141c0e2814b028a 0xed41dd40a780a6) (w 0x93c10b801501c7 0x2c402981c5014e 0x17342c589130bd2 0x48c092811d0b56)) (q (w 0x2634331865b03aa 0x62c00c850705a2 0x29e10a810302a2 0x53433282df0789) (w 0x16ac3d1826f04b2 0x64282812302fe 0x8540a8818b0372 0x29e00c82bd014e))) (q (q (w 0x16aa078c2d10c81 0x29c05882d10246 0x62c10a80f10032 0x4741e040a782a2) (w 0x5440c582150032 0x141412d40a7814e 0xc44207804081e3 0x141c0788143029a)) (q (w 0x2ca020c0190582 0x10400c83bf0232 0x1404242848307b2 0xb7c19685850486) (w 0x76c10980a70582 0x640ff8209040a 0x3c6058800e8083 0x4940a8c6dd02a9))))) (q (q (q (q (w 0xa5a0c3c0190a0e 0x754539818b825a 0x9dc121822f0116 0x140c02082bd0582) (w 0x10610980a70032 0xaf40ea85030315 0x22e00c82c114e6 0x123422b80d71421)) (q (w 0x22e109808b06ce 0x112c1e2843513b1 0x129428083db07ce 0x8bc11680a50116) (w 0x10405385070a06 0x8da045c019057a 0xf1418983e71022 0x140c0e882968317))) (q (q (w 0x6416082bd031b 0x179c0ec85f283a3 0xc4c3ef87f303a2 0x1f8c1e283370166) (w 0x8cc04f800d014a 0x48c1eb848f0316 0x8f4121895105ca 0x84c053808b027e)) (q (w 0x6416082bd0082 0xe74071822e8083 0x6415e80410916 0x22e47d81908083) (w 0x27e394835b0821 0x240c015c3690055 0x27e00c8051013e 0x752015c02b0031)))) (q (q (q (w 0xb3c2818a730fae 0xaf416082d9045e 0x8fc14e80a70032 0x814008418b8082) (w 0xa442f440118032 0xb0414e82130a06 0x6402082b3014e 0x140c3eb815883a3)) (q (w 0xd841aa80a70a0e 0xf9c27e84a482b3 0xa740ac81d99436 0x294008858503a2) (w 0x62c159822f11ce 0x10411f80190576 0x5640d681d882b3 0x29416080110b0a))) (q (q (w 0xacc15d88e7045e 0x10411f80190316 0x10628387aa8023 0x1dc2052c4ad0029) (w 0x264408831305be 0xf144bd41598032 0x240c0e181c703b6 0x141c3928abb023a)) (q (w 0x1b742f6418b8032 0x76c104858f0582 0x141c0ac818b0ef2 0x5661b380a70032) (w 0x1b740c5c2c11265 0x76c10481ff0026 0x64283862b0eea 0x4c54a8930835b))))))) (q (q (q (q (q (q (w 0xb6c126401392ee 0xf4254837d0136 0x82416880130972 0x115c00c801103b6) (w 0x29c0ac833f035a 0x1fac10787888027 0x2cc1f0805f038e 0xd9c1e281190582)) (q (w 0x64415e84a906de 0x29c28384b9007a 0x56419f80190022 0x24a427c84a6807b) (w 0x6b422b8013007a 0x16ea008c011014e 0x263c42f89f3071e 0x56400c848b08e2))) (q (q (w 0x4c1ee86aa8027 0x291402040138896 0x4c15e86410cca 0x641b383c50232) (w 0x107c0ac833f014e 0x259a008c011002a 0x56419f80a70a0e 0x4410481db0582)) (q (w 0x8244df40118032 0x2ac424640138032 0x4c00c85070582 0xcfc053801106ce) (w 0x205c0c5401182b2 0x15b449880190a06 0xa7415982bb0572 0x4600c80a70022)))) (q (q (q (w 0x4400c820501ad 0x10e4194844e8023 0x52c0a0800510c6 0x632002c21b029a) (w 0x141c0e18913043a 0xd02009c011014e 0x140c1a2843708e6 0x7a455c403d8a0e)) (q (w 0x141c0e381c3116e 0x29ca020c011014e 0x64281811d102e 0x28ba06bc011014e) (w 0x1ffc481415981d2 0x17cc4b681c08317 0x4a0c6c011014e 0xc6418988111206))) (q (q (w 0x6b600c83b51576 0x6b431a818b0025 0xed455d82c1057a 0x20bc0c640138032) (w 0x6e41da8abb0026 0x541f580190582 0x4e00c82bd01c6 0x63609283690bfd)) (q (w 0x162432980a7110d 0x4c00c8011031a 0x74616085e6835b 0x4e00c8013035a) (w 0xb04015809f0081 0x14c020409f8032 0xfd404f812502aa 0x4400c82c114e6))))) (q (q (q (q (w 0x35421a40418026 0x14cc0a0809f8872 0xa9430e86b50a4a 0x4940aa816f03d2) (w 0x276405385070a06 0x640b282d103aa 0x3560d280130022 0x7a41ed861d013d)) (q (w 0x5bc0aa88ad054a 0x69406a89590056 0x276405385070a06 0x64168816503aa) (w 0x440098041157a 0x61c01581508083 0xb0453980a70a0e 0x27e00980110032))) (q (q (w 0x140c06ac81702dd 0x29cc16881d5014e 0x4c00880190582 0x352020c09f0082) (w 0xb045398041053a 0x75405380190a06 0x106009801105a2 0xa2a04fc4b91471)) (q (w 0xaec0fe82e506e6 0x152c197803c81ab 0x71c41b814b13a2 0x1a14172828b052e) (w 0x7a40ed81e30d6a 0x141c28180530dba 0x6844ec821f014e 0x25c06a81550576)))) (q (q (q (w 0x7540ac8019013e 0xf6008801305a2 0x4401e82c114e5 0x4c0b780190026) (w 0x14cc002403d8022 0x149413787c5038e 0x1a1436585bd0272 0x78c0f4861d0d6a)) (q (w 0x35c02986dd054a 0x4740aa816f14e6 0x68401e8123024a 0x141c2828503012e) (w 0x7544ec821f014e 0x5404f801305a2 0x102002c0190022 0xa5a002c0050276))) (q (q (w 0x29c281816f02b2 0x6415e81d5043a 0x44009821f000a 0xaec15c8096800b) (w 0x51442740118032 0x6d40c840138a0a 0xeec12e8897002a 0xaf41e98587061e)) (q (w 0xf62ff80190582 0x244c4ca890d0389 0x62c283803d0c82 0xaf42ff818d0582) (w 0xf600c848b0032 0xa4c00a823b0701 0xf8c0c2887504ae 0x5342d585b901ca)))))) (q (q (q (q (q (w 0x70c0e282bd028a 0x16f4059805303d2 0x168c2bf859f0b42 0x16a42d785b7001e) (w 0x10c428385050a06 0x47409284d3000a 0x10601e817f0032 0x10c428285030701)) (q (w 0xfb424c409f800a 0x874282850307e6 0x4e009809e814f 0x8741fa84d30256) (w 0x1443a8015014e 0x140c15382a5052e 0x1443a8015043a 0x6141308380813f))) (q (q (w 0x7dc029825702da 0x140c2e285d70b86 0x1421885070a0a 0x35e10e80b30322) (w 0x21d400a809f0f05 0x3942f8409f800a 0x134c06b809f01d2 0x21d400a83f50082)) (q (w 0xf408e80b3000a 0x1a3c330409f8032 0x27c2e685e9033a 0x1443a80150a06) (w 0x6401e811d0322 0x87413082ec813f 0x19a4445853d0ab6 0x141428185f70a3e)))) (q (q (q (w 0x164a06bc0190596 0x27c2c5840502be 0x134c218819101ae 0x1040bf811d024a) (w 0x1443a801507ea 0x18d204fc03d0032 0xaf404f83ab0846 0x1fd204fc019007a)) (q (w 0xde206bc5071226 0x64422281830aca 0xed4273807709f2 0x235c54386ed064a) (w 0x35c283850306b6 0x38c1f4801505ba 0x5fc00282d10372 0x6401e8125023a))) (q (q (w 0x126c1c14077813e 0x1414281819106ea 0x18d206bc0d7043a 0x4ae1d588970626) (w 0x4ac06b81670d19 0xb44071801505ba 0x1dc481817f013e 0x6401e811d024a)) (q (w 0x24e072809280ef 0x27e15282190525 0x19140a380930c95 0x1b740c481850c9a) (w 0x16240f481c50c82 0x141c2f381b9101e 0x108c4024093802a 0x27c049864f05ba))))) (q (q (q (q (w 0x190407280e3002a 0x194c2e585e705a2 0x474092850300ee 0x10401e817f0032) (w 0x25fc13783b6807b 0x87c0aa80b104b2 0x1414172812511d2 0x10600280190a0e)) (q (w 0x9244b1878d043d 0x14282804104ba 0x29ca03bc0190572 0x16f2049c41f11d2) (w 0x1704474809f8a32 0xf4002809300ee 0xfa41b387cc80ef 0x16f452f84510c56))) (q (q (w 0x6e42e08519057a 0xae4002813f007a 0xb7c46240d78032 0x38e03b8019000a) (w 0x10ec2be87bf13a1 0x25ac55e861f07b6 0x1cf400a84b90c56 0x1fa41d08191016e)) (q (w 0x4fc51785e51576 0x87c06b82b9000a 0x38c5218125007a 0x1de00c80770372) (w 0x2de0028a310031 0xab2071c8b10029 0x2442072c52f0a8a 0x1f1c1c0412b857a)))) (q (q (q (w 0x4b414b8185014e 0x29cc1f28015043a 0xb440ea82c1115a 0x35c0a2814d157a) (w 0x50c09480b7043e 0x1414281823500ee 0x1401e84310032 0x22c455d842080ef)) (q (w 0x1f2c0e340d792d6 0x141c0aa805307be 0x2af40a68a73000a 0x49406a412d843e) (w 0xb040ea80d7025a 0x28bc25e81b9057a 0x1403b809708aa 0x297a06ac03d0032))) (q (q (w 0x6e400c8929057a 0x7fc47440d7800a 0x1400c80d501ae 0x109c207407780ee) (w 0x50c0ba804081ab 0x1401e80770126 0x274401b88a88083 0x35403d82f1060e)) (q (w 0x1dc0498019103a 0x1a3a03dc005007a 0x140c00a8a2f01d6 0x10403d8191108e) (w 0xb4400c881d03aa 0x1401e80770126 0x1ee04f85c08083 0x1040aa81250055)))))))) (q (q (q (q (q (q (w 0x1dc40e807b0276 0xae01e8019000a 0x4a40c282a50025 0x1b742bc80a70e12) (w 0x29cc0b780b112fe 0x1ec1fa85070582 0x5410e815503b6 0x28bc10f82d103aa)) (q (w 0x80c0b9817b127a 0x1dc40e803d0056 0x1d32009c019000a 0x5410983e509f6) (w 0x205c0c187830526 0x140c1608a7302b2 0xa7410f82d103aa 0x207401e801302de))) (q (q (w 0x4e00c800500ee 0x714097847707f5 0x152c292805b0a66 0x141c2828189030a) (w 0x8740a680050862 0x1640ef854a8057 0xac0e381c100b6 0x1b2c34486b90c4a)) (q (w 0x964130826f04b6 0x7540a685070a0a 0xb0453980b1057a 0x1dc0b2821f0032) (w 0x1ec009803d157a 0x1401e8077111a 0x3ec05e81908027 0xb94049825d04b2)))) (q (q (q (w 0x20dc10f81230a0a 0x642015c0110032 0x48c55e83cd01f6 0x274401b815500ae) (w 0x4c1b98019106e 0x25c49e84bc806f 0xb9401582790286 0x4400c812307aa)) (q (w 0x29bc48a84bc8023 0x6e400c8011041a 0xdc168801306e6 0x4c091802d000a) (w 0x48c0c080b70032 0x52002c0190026 0x3c44c340118e32 0xae059873c8027))) (q (q (w 0x1600c80051011 0x1428940198472 0x438584ec806f 0x5201ec00d0012) (w 0x7ec4eb40419296 0x7c4560830080af 0x16e0be866e80b3 0x19da03bc0050f61)) (q (w 0xf4203dc595021e 0x144294093800a 0x160c086857e812f 0x45c08785a0813f) (w 0x14416409f813e 0x2de002842a814f 0x258a06ac0050679 0x1428440d7895e))))) (q (q (q (q (w 0x3ee113801481e3 0x5208bc4a50029 0x1c2c00a412587ca 0x4b624983ea8253) (w 0xb5a09fc4a30029 0x124c1bf4141800a 0x51625a80148287 0x136a0a3c00509bd)) (q (w 0xdec00a414b800a 0x556115801482a3 0x11fa0acc00505a5 0x124c3a34165800a) (w 0x5b624983e882cf 0x17220b7c6e70029 0x228c00a4173800a 0x5f6249889882f7))) (q (q (w 0x21820bfc61f0029 0x143714181800a 0x61e00286ea830b 0x24920c4c74b0029) (w 0x253400a418b8926 0x6964528014833b 0x520d6c8d10029 0x22f400a41b591ee)) (q (w 0x75600284788383 0x520ecc5370029 0x1424e41df90ea 0x7a637f801483c7) (w 0x281a0fbc7fd0029 0x1436f41fd800a 0x81650980148407 0x29ea104c4930501)))) (q (q (q (w 0x124c531420d800a 0x8562498a66841f 0x6aa10bc493135d 0x124c52341ab8926) (w 0x86e24983208433 0x21210fc8e30029 0x188c00a4085800a 0x8ae3ab8014844f)) (q (w 0x1f202ac49300a9 0x124c526407d800a 0x8be00287b6845b 0x92119c00513fd) (w 0xa012c493000a 0x124c27640038926 0x8de1a78014846b 0xe1a11cc493078d))) (q (q (w 0x1421942498926 0x93e16a8014849b 0x52130c2e10029 0x143cf426b86ba) (w 0xa0617b801484ef 0x52141c2cf0029 0x14221406980d2 0xa4600283888517)) (q (w 0xa203fc49300fd 0x52002c0050926 0x18ac00a40298776 0x16602c80148527) (w 0x163200ac5550029 0x9a41c5429793fa 0x1c1401b42a594ae 0xab63a78036854f)))))) (q (q (q (q (w 0xda158c4cf006d 0x119433342b38446 0x86c01b42bb8cba 0xb463ea8036859f) (w 0xda169c467011d 0x26cc35542d58396 0x194422d865285af 0xb6e091801285b3)) (q (w 0x190a16ec60f006d 0x162216fc5e70582 0x73c00242e186e6 0xba61d481910992) (w 0x1c8c1cc809b01bd 0x30418b830f0636 0x44c08282de8137 0xb82060c5a90b96))) (q (q (w 0x41c17040df822a 0x30406f864303a2 0x295c01b40c18b96 0x41e230803681bf) (w 0xd5a08ac6390c51 0x288216fc7030436 0x1c0a170c7050756 0xda176c3b50752)) (q (w 0x261401b42f5848a 0x115c0ff877485ef 0xa2408981b683ff 0x17f411180370172) (w 0xf64462827f02ba 0x40c0e581ff06ce 0x88e23580368173 0x176c33c822f0ccd)))) (q (w 0xc1e00182d48603 0x19944a0898504a1 0x23c4a98400861f 0x5b4183830f08d6) (w 0x11ac46d808e861f 0x31788ae 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15704932475),(1,1007731),(2,7919788142),(5,837768498281513083),(7,14429650968),(8,136903291977842),(9,83566574952471),(10,1121515066619011186),(11,508942496047554577),(12,136353804140654),(15,136905372786861),(17,7969961829221736317074),(18,67077927714903),(19,5354674989698251284291211659149318),(20,1121515067424587890),(21,64683361205120324451631191),(22,106114214789273),(23,136905372663886),(26,7896071217903967928342),(27,8188248174),(28,460568102622480749896846204959),(30,128655411011707),(31,1884271),(32,118207567519858),(33,864758206584152111),(34,1085495067438080145),(36,8634112134683976319087),(38,16711999695),(39,292766964819157017),(42,1085496716638298227),(43,1085481871150940305),(44,75264524642104469267742834),(45,927847081589350431),(46,105561304514670),(48,7674777888649368551563),(49,118211392708743),(52,69823841881953629507936370),(55,1035915885829816353),(57,119307682897975),(58,36574175502955779451183151),(59,67078128787503),(60,1121528813870055600),(61,8486367044206531452959),(62,292766415130451997),(63,614091105937086966688518373491),(64,269902968788146322503121567778),(65,136904768544952),(66,292764215570325529),(68,12886196257),(69,963801110274261023),(70,132506923434153),(71,1425454),(72,128654806835287),(73,67077591982135),(74,7969822201140747640968),(75,67078129066063),(76,16174932128),(77,968388829588480153),(78,4538191806897808728081),(79,711652313672458273),(81,14363025563),(82,124258908258418),(83,549504031027224607),(84,8670762414705407221850),(85,136905372827879),(87,1117019159478525991),(89,117658348617751),(90,4464503914743111925791),(91,67077927714871),(92,132502761431073),(93,15704481856),(96,442401),(97,968367938397724810),(102,7600923336368410181665),(104,1080992565912526906),(105,134706349531344),(106,64878770217019),(107,132506923270261),(108,4501415426636164587551),(109,13893157006),(110,4538191809096831983633),(111,102262501130294),(112,35667111960142563678347289),(113,1062978720179535986),(114,247607352920953903407828369442),(118,1040455773166624942),(119,4353724365611158781977),(120,67078330368055),(124,136905372819534),(125,102816485367922),(126,136347428249630),(127,126451823632439),(131,67078129066031),(132,1080950779504238625),(133,86871620321313),(138,3624255518),(139,134155586912370),(140,13960224921),(143,1058472919313989746),(146,129208120270962),(148,842271545871089778),(149,8707921672961107804332),(150,15705333875),(151,194621209395299),(152,98967590600871),(153,94018043199622),(154,98416089710726),(155,124804368777350),(156,14905419600110310195234),(159,124808731189362),(160,35737886392352),(161,14161166451),(162,16712114290),(163,545000433077911608),(165,545000433883349048),(168,118211661160562),(169,132506923622608),(170,102816350888050),(171,2312459644815663563120083932143647),(172,35738154893344),(174,16174547097),(175,517963990765625375),(176,515045623493308057539496787994),(177,72541378640769807959719966),(178,508967238012370992),(179,1116998268691046464),(180,1053947878404218944),(181,1117005970171084857),(182,15436898419),(183,1058473471284658290),(184,36271648864092855810228258),(185,66528171901019),(188,105563720646689),(189,1062978720179503218),(190,127008090284147),(191,134155586945138),(192,292764215570333721),(194,292766414593564689),(195,64878568759355),(196,136904365719666),(197,1117025211356913779),(198,16711688337),(199,10994736881380184383498),(200,1753174),(203,409872651033993247),(205,14362001441),(206,136905036890226),(207,13892788369),(209,544971291791458321),(210,124256962101362),(213,74962293205220706565341299),(214,1121511768487010418),(215,508942495779127313),(217,7674566190327676354696),(218,1017928976990093426),(219,128653062004760),(221,4353823459647710224415),(222,35667407108047743165521942),(223,2474746159044643599298568625799190),(224,124257364779122),(228,4353724365611158724633),(229,16174211127),(231,14563532854),(232,12952453150),(234,64878367170607),(236,136903694680178),(239,136904970133618),(241,112434565867713786131447860),(244,1058472919582457970),(245,1085497266461221009),(246,2373324208112046637570627813646370),(248,1121528813870252205),(250,14362820694),(251,927828392308236318),(254,9150296665039216836638),(255,16174817453),(257,292764765259038737),(258,1080988716816547951),(260,136353804116083),(262,544992736429408312),(263,136354877857907),(264,4058639516323945988113),(266,1040455773166624883),(267,132504104575091),(268,837756400364838942),(269,16643973235),(271,972895727683526770),(272,8855365002466603892790),(273,67078128984111),(274,4169428079254035619857),(275,136904365981810),(276,1058472916629209118),(277,136904768684146),(278,12483256435),(279,292766415130460189),(280,35738154827808),(281,9150233614644433772576),(282,15704481907),(283,1121515066552057970),(284,15503908979),(288,508942495779119121),(290,16711630971),(291,83572547919905),(292,102262836715574),(293,1302574),(294,67078129016879),(295,136903694557298),(296,1531950),(298,83568923762711),(304,1017931725836279922),(309,132506655055986),(314,1080969471201878075),(315,97311141593120),(317,15704481846),(318,72542633375163836296192038),(319,132506654998701),(320,1058472920454611058),(321,16711614578),(322,864777997994369054),(324,128655746359360),(325,67077793439799),(328,67078129066091),(329,129754990026866),(330,1053968764896665639),(331,1116998270368292880),(332,136904970092658),(338,102262836305977),(339,136354877882478),(342,126452025417838),(343,927843788423544859),(344,67077592113207),(345,1053968770467315830),(346,124807254859944),(349,1053955574985515066),(359,136347630067822),(360,1053955570690605103),(361,11677851755),(362,132499339329591),(363,131957099716698),(364,131957099716662),(365,869283242459783191),(366,1080992568865407094),(367,16644685943),(368,15436816503),(371,15704481843),(372,14563565622),(373,15705055355),(374,1777783),(375,105561371598912),(377,1116998271307816990),(378,136901680873582),(379,1053968764830138415),(380,1116998273186873401),(383,1117024661869035577),(384,8633941019886220673056),(386,128653464657950),(387,132498869567543),(391,8892366566557772890167),(394,126456320417850),(395,132502761889895),(401,614076293754570188337744969758),(403,8855364983772758269967),(406,12953460790),(409,927847081589579835),(412,864777999538143265),(413,15705235579),(419,1058470170803470504),(421,102258205515803),(425,1040449725315760270),(427,14430093426),(428,13892837529),(434,8855473096552094556231),(440,67078129041473),(441,1253521),(448,1360508812254935739502189928356846109486022690),(453,12483256440),(454,531473140380483606),(456,292766964282294289),(462,1121528264315601077),(465,127008023109774),(467,864758206785503319),(478,111608618246226),(479,16174997664),(481,1053947873840709696),(482,16175128752),(484,58336500485497140663271453),(485,136355146293354),(487,1080966172666748955),(499,15705358563),(503,5608328160749201588246),(504,579412159856348615777823473678),(507,71032066612651783143350336),(508,1040449725315358870),(510,136904701575282),(511,1035933475599663168),(513,941366134459211823),(517,8855301933380123099169),(518,75264192600716640591208622),(523,1053892345885802522),(525,7301964598591474088643648282755110),(532,544971293066715168),(534,8855148803294063091727),(535,4464643538427195088921),(543,864758206583922735),(556,1044962122311016622),(567,119687788712478638835613742),(576,1085462078800461854),(581,16712081601),(597,864774697177841687),(614,15436013655),(650,113257147588662),(658,14315123789751604543522),(659,15089887040847405711394),(660,3318025),(663,14647165183078376472610),(666,3186987),(669,508942495779250208),(670,3252579),(676,711649014735487006),(679,508950193568473105),(683,1035908187906162790),(684,3252585),(693,1080944184179867760),(706,98968060395688),(707,16711819448),(739,1121528812863619241),(769,80273610948662),(771,837749804301860922),(778,80273610948698),(779,2040049),(781,14496817297),(790,128656685785142),(795,136353335009399),(799,136349642924089),(845,131957099815024),(871,1080969473349263407),(872,131956832059503),(874,118761685925959),(875,1044962122310992040),(877,131956831797359),(880,35667370426252419142180911),(888,119310904770702),(890,105563720712225),(891,113813011087505),(892,118210788794503),(893,15704998011),(894,806210858115325990),(897,16644751479),(898,16644882551),(907,132506923630800),(911,12952387614),(914,16175005856),(915,136352327991353),(916,14497210528),(918,13892845721),(920,131957100494959),(922,136353267245134),(923,117660630048832),(924,117658348347422),(926,517963990832963606),(927,14563876983),(928,136350046019614),(929,1080977170870689822),(932,136352327721024),(935,15436013683),(941,132506856382671),(942,127008761389254),(944,1080992564033478686),(945,1035941174596984862),(947,1053955573106466846),(950,927847083804196911),(951,4243192539750297198647),(953,132505111175335),(954,16175169712),(955,131957099716711),(957,131957100232815),(958,544983387358937113),(959,1040445877024571527),(961,517946946456313882),(962,1121523315305160857),(963,7084382987553988771984),(964,126449877377063),(969,9150639008432972570679),(970,936862532081139847),(971,4464643520832861315094),(972,4353724365610353369110),(974,806209208243904534),(976,1116998270905163831),(978,1040449725315334286),(985,132506923581610),(988,34760712756848120325087279),(992,132506654728337),(993,463901001410535438),(995,4464643520833666670617),(996,4353949547791953354774),(998,132506990731472),(1000,1053969320827814095),(1001,1080959577744744497),(1002,128656685785135),(1005,118761685901462),(1006,14430101654),(1010,4243043903368260198426),(1011,8523368657784717566090),(1012,14430109856),(1014,4280162589091381600311),(1015,544997684567400496),(1024,549489187821445149),(1027,35667554839643913395298335),(1028,1581102),(1030,648548036309671951),(1032,128656820789446),(1038,1085496718316282025),(1039,1121528813870252208),(1043,1080990366889271354),(1048,968387729405624455),(1049,136904701657295),(1051,13893116057),(1056,72846488431799445993488416),(1058,107295856132375647535620130),(1064,126456320450662),(1066,4353823445353052389407),(1069,1040450275608510671),(1070,1121528814205984976),(1071,58829979639834),(1076,128655343706227),(1079,128658364301519),(1081,63228026216474),(1083,549504033309073455),(1088,132506923581646),(1089,508963937799643153),(1094,16175161513),(1104,118211527041177),(1110,15503999142),(1113,1040450275608019079),(1115,1035907082286850064),(1116,16175161561),(1117,7084346957107501006992),(1122,16175161504),(1127,16175161576),(1135,1058460275534192779),(1136,4464643520832861364249),(1140,16175161520),(1141,136905574113496),(1142,8523368657784717525126),(1146,98416425255046),(1149,391843957598208031),(1150,118761685926095),(1151,1040455772025503878),(1153,927828394320977935),(1155,127008157253798),(1157,7342335626572483805222),(1159,8523413693780991524998),(1161,8855274904080005603375),(1164,15638126742),(1167,127008760782983),(1168,117657945956491),(1171,113810192146577),(1172,124806650757288),(1174,1085496717980688557),(1177,810742502202261534),(1183,16174669997),(1184,129207784399021),(1185,129207784300717),(1186,132506923172013),(1197,1121528814205984944),(1198,136905036882101),(1199,136905372598448),(1201,134156593750204),(1204,136903762010258),(1206,8855148803289835233310),(1210,7969961829223145652376),(1212,98967590625448),(1218,128658296397871),(1220,9187564043226314031272),(1221,517946396499173398),(1227,391843957598109727),(1228,36574359938862522055385113),(1232,355810761995763743),(1235,14429659271),(1236,8486213926217247629345),(1240,13959946393),(1252,7600923336367873310753),(1255,544971292731113504),(1261,126457662529583),(1266,136903694655641),(1268,116010960453811),(1269,132506923434160),(1271,16174817433),(1272,4243161012903638130719),(1274,4464621008333423632416),(1276,128656685883470),(1277,131955220668463),(1285,1121528813870317752),(1286,117653784223767),(1287,74961886858873346871123982),(1293,1085494517749383337),(1294,508942496047685664),(1296,15436791927),(1298,1080962878159519856),(1302,864793391291850816),(1305,124807523311784),(1306,16643973210),(1307,1053944577990287390),(1309,136355146326136),(1311,128655343706166),(1313,1080963428250927248),(1316,102265185591326),(1317,136351925067834),(1319,102264782938136),(1320,136355548946544),(1323,12483256374),(1324,98967590600794),(1327,8892389113697733558444),(1328,1117019163908300858),(1330,1040450275608486038),(1332,1058470170803527819),(1333,113262180917326),(1334,1040450825364299918),(1343,102264246067216),(1344,1080966173405634672),(1346,126450682781723),(1356,105561371533376),(1358,1058460275534078091),(1360,105565599522880),(1361,131953878589552),(1365,1053968767246000158),(1369,8855121781696299016225),(1372,1080990361922691111),(1373,14497095825),(1377,1053955575388168256),(1378,128656685785178),(1383,128656686456943),(1387,1117019164310954048),(1392,131956831346800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a142ec87e50ced 0xc1c18781ff062e 0x62c0d883c4860f 0xda00fc307003e) (w 0x6c60e5818b807e 0xe2c55082a51081 0x7fc05c827f0362 0x9fe1b38457051a)) (q (w 0x19b417c88410cb1 0xfdc0a5430788ae 0x10a433b83c3061f 0xc1c15b8501095e) (w 0x2e413f87cd007e 0x185c22b83670396 0x12c0c742b783fe 0xdc07981c709e6))) (q (q (w 0xbcc29a80e700a6 0xdcc4d885250b1a 0xadc3d0826d04c6 0x19cc2e78677029a) (w 0x68421486750c12 0x1f3401f893f011e 0x7fc30b827f06ce 0x12e22b81cb0172)) (q (w 0xa5c17980dd006d 0x5643d083731362 0xfc047804b0cfe 0x115c1b387cd127e) (w 0x72c05c81ff0c2e 0xd9c3e681b08097 0xc3c14440dd88ae 0x12bc0e5867f0cee)))) (q (q (q (w 0x67428083670f9a 0x7c22b804b053a 0x2512079c0dd03fe 0x1bf400041b184ee) (w 0x3cc0d882951476 0x24fc04780b901ba 0xa740ce83670f9a 0x2e600f84570096)) (q (w 0x14c13482cd141d 0x61c13680e481bb 0x19d430486730cfe 0x26c414b82f301ba) (w 0x2e411d87a106e6 0x1f3449f803f011e 0x7fc0e581a106ce 0x12c14e801f033a))) (q (q (w 0x292401b401f88ae 0x2e618889068097 0x3762ea815f0b99 0xe8406e810507dd) (w 0x304009810b1576 0x3d437a82bd0336 0x3741b487e881bb 0x37607a81030216)) (q (w 0xd2072c4610e3d 0xe841d4819b0956 0x16b4088858d0c36 0x1f5201ac6f50b9e) (w 0x402079c9fb119e 0x6cc04389210076 0x19407980248077 0xc74163808f0076))))) (q (q (q (q (w 0x40c1ec831f07b2 0xda40cd82470dea 0x91c30d83a9048e 0xd637a8003006a) (w 0xf240cd403b8582 0x42c2e183690fd2 0x374081803b0be2 0x8d405b4035806a)) (q (w 0x1964fd80368077 0xc1638087811e 0x66c0ae84c90e5a 0x40c01a89b10136) (w 0xafc39680868137 0xc01a8103042e 0x26c0bc80c10996 0x24cc01c8a58810f))) (q (q (w 0xafc521403984f2 0xe404a82b905ca 0x1bc11c819b057a 0x40c01689ef0636) (w 0x21c04d8179006a 0x26c0bc811907a6 0xdcc01a402d806a 0x132c083402d805a)) (q (w 0xe622f8652806b 0x4aa037c4bf006d 0x2841be4087857e 0x26e1518a1c812b) (w 0xc5206ec6db006d 0x415840f381fe 0x23d430180490aae 0x28406d801b0fce)))) (q (q (q (w 0x12604a83950726 0x65c03882c30c0d 0x185419287e90242 0x2541ca836f069a) (w 0x28400d85490192 0x1c41a4844880e3 0x28400d8133026e 0x2541ca80db0092)) (q (w 0x17dc19185ea8093 0xe541ad806080e3 0x36a030c0950092 0xe54024806100d6) (w 0x26c40654049812a 0x3dc1a840618142 0x1241c9839507b2 0x1b43ca406b86b6))) (q (q (w 0xd6c024806b00c2 0x1863ce80008093 0x23b430184cf0aad 0x25602488fc80d7) (w 0xd5a050c049072d 0x27ec40440c98286 0x216c0248a648197 0x23a2080c3af01ef)) (q (w 0x416134814103b6 0x47a08cc8b901ed 0x494076412182b6 0xeac07b835681db) (w 0xcd41ad877e8257 0x45c0528243068e 0x247c003816f02ee 0xd5a08bc11f024a)))))) (q (q (q (q (q (w 0x45c1be81378746 0x45e0928009123e 0x23fc08f81d7026d 0xcd209bc117024a) (w 0xdf40da40db81b6 0x75c0f480db001a 0x23fc08f82c303a6 0x3609b8117024a)) (q (w 0xbf427c835702fd 0x38a06dc00d024a 0x3600680db05fa 0x60c2868327038d) (w 0x1bda071cab901b7 0xb2c36780e305f6 0x4ca071c00302f6 0x30c4d3839b02a2))) (q (q (w 0x38c04240c38762 0x19ec02080c50bee 0x110421e8653057a 0x16f40ca808f04c2) (w 0x3160cc80030186 0x36c02486f10045 0x23c063801b1572 0xc0618281032a)) (q (w 0x66406281330606 0x71c02888308047 0x8c0c1850d01b6 0x23c55c80c50266) (w 0x6640018281032a 0xc1674023858a 0x316089822e8187 0x247c53680c9073d)))) (q (q (q (w 0x49400488b3061a 0x176382805c8013 0x642064c1b901b9 0x2c405e85bd07f2) (w 0x50206dc653015a 0xdc406d80e3837a 0x32416582ff0ca6 0x44e12e815881b7)) (q (w 0x166208bc35f1539 0x13c1c885bd06e6 0xa6c047829d0112 0x19ec16285f70586) (w 0xaa42144133857a 0x1564297812f0836 0x7740c7853f0a7a 0x14340e281c703c2))) (q (q (w 0x45c21641378a16 0x1af455c8137064e 0x22416181e9011e 0x19ec09980470bba) (w 0x8c01882c5057a 0x1ad430e81510ad6 0x11e14684310ca6 0x4dc2cc8117064d)) (q (w 0xb0c0478ab9013a 0xbfc33d85dd0112 0xb142fb8011057a 0x194c35a861d0062) (w 0x1af4023828d0862 0x1e6415e867a813b 0xb0c2de808f1572 0x15ac02080ad017e))))) (q (q (q (q (w 0x11c0528125013a 0x106329850b0006 0x602023c30d023d 0x1f4c37c85bd1566) (w 0x104161830900c6 0x10615e867b0ca6 0x2ae437c80ef0b79 0xb0c184808f01da)) (q (w 0x84c15e867b0ca6 0x242c1d4839680c7 0xf6c09f808f1572 0x7a453486bd0586) (w 0x55403181350662 0xc285850d0082 0xc1ab869b0046 0x2401080468047))) (q (q (w 0xd5c19b83528013 0x1e00480070036 0x51a004c33f06ad 0x29442de801b84de) (w 0x194c1d583ad0d96 0x7420784130742 0x22cc00486930f4a 0x562003c30d000e)) (q (w 0x1b6a00ec67b05fe 0x312010c77b001a 0x34398404184ce 0x1ddc01b40478da2) (w 0x132c3e4866880c7 0x2961ad886e813b 0x372011c0231545 0x8c05fc2c315c2)))) (q (q (q (w 0x8c00380be818b 0xdc1d78a50800f 0x1c011890f040a 0x1e16180c501ee) (w 0x1e00380090d25 0x932004c4c3085d 0x13044cc40238996 0x1d622e8074817f)) (q (w 0x1bd2012c02503e9 0x3160818179124e 0x176a077c761006d 0x42433d411788b6) (w 0x18e26580628213 0x23ec05687a503e9 0x276334821d013a 0xdc2031c0630d79))) (q (q (w 0x132c03182150e62 0x23ec0fa8a81025a 0x8aa031c669043a 0x11b440440ad9232) (w 0x4ce3b78672823f 0xda09ac46d0495 0x117c35641378e86 0x81c50d413f8d1a)) (q (w 0x5be27880368287 0x2aea0bbc0fd006d 0x42e160810b0752 0xeb41ec835b06ad) (w 0x40c085802d02f7 0x60653080368217 0x173a0cac0f3006d 0x446123858d0222))))))) (q (q (q (q (q (q (w 0x3a0cbc6fb006d 0x1fa408588a10222 0x40c3f4400f8206 0x222007c00f06d2) (w 0x5ca007c00f0216 0x2543ee410b88be 0x1443e1808e812b 0xa5c08782f280a3)) (q (w 0x8e01185ba8223 0x2da0b9c2eb006d 0xd0c0dd41998006 0x1ac434b837501b2) (w 0x49444040d98006 0x6c629d86528343 0x1861378061006d 0x125c10e83750cc1))) (q (q (w 0x107402241b38932 0x6d628a864e808b 0x19420ddc219006d 0x36433641d388c6) (w 0x117432740d98a22 0x9a403e41d78ca6 0x77632585d50d62 0x17720f0c0d1006d)) (q (w 0x24c0fa4117822e 0x24e049819083d3 0x68619f81a1032d 0x6820ffc33f05bd) (w 0x1c920d0c1ff0186 0xc0202ac8b900aa 0xcfc02a862d0f26 0x15a0ffc1a108ca)))) (q (q (q (w 0x7fc081817906da 0x684236808f01ea 0xaec03e85da80af 0x34561862d0f26) (w 0x15c0d08465067e 0x1a5c082864680af 0xccc3c141798cde 0x197415781a18c8e)) (q (w 0x19020ffc05701ea 0x19643368207820a 0x7fc08c81f502be 0x85e1b0886e842b) (w 0x17420ffc21503fe 0x19bc32e816b00fa 0x3410b416b80ae 0x19820b5c16b03fe))) (q (q (w 0x5ae0b5867303ba 0x15c02d81030131 0x42c334405782d6 0x1b2a02dc65d0cda) (w 0x220a0b5c21b012e 0x504150829f02e2 0x18942ce81f3002e 0x194c13a8782802f)) (q (w 0x42c02b805b01d6 0x68402b800302d6 0x16e02b805b01d6 0x16c09f806f0d61) (w 0x14ba02dc00300ae 0x61c0a0846f03de 0xa7c03384310b32 0x23c04e80630542))))) (q (q (q (q (w 0xf3c06d82ff0f06 0x194c334861d0d6a 0xcfc001805707ea 0xe02031c21b00b6) (w 0x9940a0406f843a 0x8c4150829f00de 0x86c06a83f503e6 0x195c33686250d72)) (q (w 0x276009825680df 0x1bc2ce83730e4e 0x86c3368657043a 0x3561d480f680df) (w 0xe8c178880703e9 0x162c1b1806706a2 0xbe44fa808f0482 0x18c037821b0c82))) (q (q (w 0x172a085c00300b6 0xa5c09fc1f3030a 0x272037c06f04d2 0x3dc17483ad043a) (w 0x4fe09f8588813b 0x7d409f821d10a9 0x1be10d806f013a 0xe8c0fa837502c1)) (q (w 0xdc230808f00ce 0x42c075806f06c6 0x86c02d800300c6 0x1be12086ac80c7) (w 0x19c1d18a0d1315 0x27d4047806f0b26 0x1ac4356864b04d2 0x15c02d80630cc2)))) (q (q (q (w 0x15c07a810880b7 0xdcc4e4406380b6 0x3d401b845f019a 0xc031800f0412) (w 0x67c2de406380b6 0x67c2d5406f8816 0x4444c5409d8b16 0x19c0b040cd8182)) (q (w 0xd404780cd06c6 0x2f4037809d01d6 0x15c07a83750182 0x434087819b0006) (w 0x19e031805b001e 0x19c19c819f0b69 0x3d402d810d00c6 0xc04b866e80b7))) (q (q (w 0x23ec26b87ec80c7 0x3540fa806793e2 0x19cc0318643043a 0x19fc0b3867b0cb2) (w 0xda02dc05700b6 0x15c551804714a2 0x1f42f0406380b6 0x1cd400b83730e4e)) (q (w 0x5641b9863e802f 0x13142c485cb0546 0x292c195854f002e 0xdc1e58a350e6a) (w 0x18c00680470df6 0x5e02d805707ea 0x1d74092835b0fa1 0x16c381863701ee)))))) (q (q (q (q (q (w 0x16c0064017802e 0x5c02b81e0808f 0x61a031c0470df6 0x25e363806f88b6) (w 0x27613482d9030d 0x18c02b82750039 0x61c03e8116803b 0x18c00e8097013a)) (q (w 0x7600b8057008e 0x3437d82d706e1 0x16c02b8017003a 0x11c0378678802f) (w 0x19cc32c867b0e92 0x22200bc057002e 0x5e00b801d81ea 0x191a023c0770cdd))) (q (q (w 0x19ea01cc0370072 0x19b202bc6790522 0x74c327405b820a 0x5c107818a80c7) (w 0x5940d3808080df 0x9c413982cd0fde 0x8b40374077882a 0x1f600b818080df)) (q (w 0x524293857503c5 0x13c12c82a90556 0x181433185ab0026 0xdcc0d7858a809f) (w 0x105432085cd009e 0x19b437d82070cd2 0x1bc530866505f2 0x1c5a027c01700fa)))) (q (q (q (w 0x5c153407d8626 0xa7c0f68aa28103 0x10a4082814b070a 0x5040ed80a9028e) (w 0x184c1c586fb0a16 0x295c15284f70d4e 0x13c040801710a2 0x5c01f404f80de)) (q (w 0xec43ed404f809e 0x196401f818680df 0x13c339801715ae 0xdac38b401d803a) (w 0x1dcc0e6820a809f 0x2622040c1f1103e 0xdac40f814303f6 0x8ac04080b8812f))) (q (q (w 0x171c02c4081883a 0x27612282ac80b3 0x1032054c315006d 0x6a447440b9875e) (w 0x25a066c7b314be 0x13e20e804f025a 0x5ca04bc4cb05e9 0x30c1ab40eb801a)) (q (w 0x3417581098032 0x55c40440c38186 0x192c32386410ca2 0x25e04b80c28217) (w 0xdc264817d03e9 0x30c122809705d2 0x43617a80c2812f 0x13440fa83ab0051))))) (q (q (q (q (w 0x42c04b80c3021a 0x25e1fa8097001a 0x30e0e3828f04b5 0x92085c15b0261) (w 0x66412482e901ee 0x35400c4025812e 0xff200cc09714ae 0x64012810d876a)) (q (w 0x1c0c01280ea8033 0x62012c09701aa 0x404012824503d2 0xb4a00cc097004a) (w 0x47c32e4025857e 0x144428681be812f 0x3d423682af0cba 0x3540af81f481d7))) (q (q (w 0x23c23086ad0cd2 0x21cc0fa410f8032 0x73c325834b01ee 0x1f1c41b80228223) (w 0x143433386c7043a 0x8e169808f0a22 0x444011836102a5 0x1942011c019021e)) (q (w 0x85c0104111801a 0x8c00680190046 0x19c06c4021857e 0x840654023843a) (w 0x47c32340678032 0x2b1206cc0210032 0x8400c802300aa 0xefa011c0d900ce)))) (q (q (q (w 0x7d440480eb05b6 0x6406c821d0046 0x6404b80670042 0x3456740238042) (w 0x8600c80210046 0x6406582bf021d 0x1dea011c0210916 0x8401182050532)) (q (w 0x8424582bf0032 0xafc36d81948033 0x122c38240218032 0x1e2402f80c28047) (w 0x142c2868a5714d6 0x64054405589ee 0xec4050806e80bf 0xafc0d5406785f6))) (q (q (w 0x20dc009406f82da 0x8b41ab40138c82 0x190405e801303ea 0x20dc3cb85aa8027) (w 0xc5415f808f029a 0x1994122866d0c82 0x64413805f0026 0x244c1b985aa8027)) (q (w 0x23c0a689a111c2 0x19b4009865d057e 0x1904413805f048a 0x4e00c8665062a) (w 0x37202fc1d7006d 0x25e00c874f057e 0x61c38282e10051 0xafc36d80210c96)))))))) (q (q (q (q (q (q (q (w 0x860098019012e 0x283412a82db02f5 0x2540fa402994ae 0x293c00d83a1074a) (w 0x105452b850b106e 0x2a8c00c88510716 0x154047401b8042 0x13c40148019057e)) (q (w 0x4c010801b09ee 0x6e079818a8027 0x257c38240218032 0x8401f832d006e) (w 0xa6009801906c2 0xa400c816d1101 0xd5c51040558026 0x11a4050c187012f))) (q (q (w 0x193c320864b0c8e 0x15401480190042 0x4c00c806e8043 0xa4a014c021048a) (w 0x2644f5800b05c6 0x295c228801f111a 0xa4010801306c2 0x28cc149800a80ab)) (q (w 0x114400f8881111a 0x84009805514ae 0x8c0cb800b8052 0x6415f808f130a) (w 0x17da005c0130016 0x21a009c00b01ca 0x126200cc01f08a2 0x641ed8a3301ae)))) (q (q (q (w 0x5da00cc4cb103a 0x27a411340218016 0x2aac01b40238312 0x1174079804a8053) (w 0x12e00585f70be6 0xd9437040558582 0x76c0fc805080df 0xd8403e89eb06a2)) (q (w 0xa4a028c00b0be6 0x5b444689331466 0x7c00580511102 0x474462405188a2) (w 0x2c014405180a2 0x15402886fb01e6 0x47404c82b28053 0x3cc02886fb0052))) (q (q (w 0xac0fa402980aa 0x20dc39480d50742 0x3c2015c00b0452 0x17ec2f8802b0e86) (w 0xae00582290432 0x9bc2f480b31315 0x15600585fb0b42 0x48c02a80d5026d)) (q (w 0xa411482190056 0xfc2015c00b01fa 0x156047896d1206 0x15203ec6fb01dd) (w 0xac03e40558ec2 0x82a015c00b01fa 0x6e4164407d8372 0x2a60dc86da810f))))) (q (q (q (q (w 0x1e1a061c1b90ef5 0x6e436b40cb8372 0x3660dc88fe81af 0x262206ec1b9121d) (w 0x6e406640e58372 0x3ae3e0808e819b 0x23a077c1b91175 0x6e403f410f9286)) (q (w 0x45e0dc845880ff 0x23a076c1b901d9 0x6e405c4045808a 0x1560dc8054811f) (w 0x293a007c00f0335 0x66400640b98efa 0xa4052811d8052 0x12e028804a8053))) (q (q (w 0x86410e80190055 0x662f4804b0452 0x8608e86fb0041 0xa4005811d00a9) (w 0x840c682c11012 0x4c010c0210916 0x942fa40138582 0x2c00c80210016)) (q (w 0x744009848b0582 0xa2c2fb400b8016 0x742f585f3020a 0x2c00e8a490016) (w 0xdc06287628027 0x7407980131492 0x6612580138016 0x2a8a010c00b1541)))) (q (q (q (w 0x6401082690a76 0xd9c42040258036 0x942288aa1054a 0x2e2012c01b0016) (w 0x186a014c14d06b2 0x8941068a7f0742 0x9a40148a6b082a 0x3c4288aa30042)) (q (w 0x4c012801b0032 0x4e0128103118a 0xbd4009838b0035 0x1bc35e401381e6) (w 0x4e01f80128033 0x17a200dc33f01f1 0x92c2f540218496 0x7f415185c2804b))) (q (q (w 0x5c2f485eb0053 0xae12580130016 0x3f40dd80c50e85 0xac0058013002e) (w 0x8bc2e1402b8496 0x574075809e8097 0x17a42f5804b0206 0x4c00b85fb050a)) (q (w 0xae125802b0016 0x19b432c89f50cd1 0x19ea028c00b0056 0x3f4278800b020e) (w 0x2c00980170056 0x1ee405b405580a2 0xac13484f10282 0x1b2a037c05500a2)))))) (q (q (q (q (q (w 0x3f402a806f10ee 0xac0058013002e 0x146016805109e2 0x4c00b8a2d02ed) (w 0xf6c09940558016 0x6440058659019a 0xac02a876d0232 0x156005801300a2)) (q (w 0x5c07e816f00b5 0x154028800b0026 0x26408d807e80b7 0x414028406f86c2) (w 0x1bc34b405580aa 0x16c23680550bf6 0xac0058013002e 0x40c462402b80a2))) (q (q (w 0x4a015c0510056 0xae0158051801a 0x111a02ac3af02f9 0x5d4041405b877a) (w 0x20e2128409080e 0x22b204fc4cb0365 0x12ec47540b98262 0x20e1da80830172)) (q (w 0x4ec087842301ad 0x12bc04f40838106 0x1540c8842309c6 0x20c1ed8245076a) (w 0x4e02880130056 0xae2dd80410bb5 0x1060098869016d 0x4c43484cb05b9)))) (q (q (q (w 0x5c125876080a3 0x4c02080510016 0x4b44198730802f 0x4c0288041002e) (w 0x2c0628730802f 0x20e061803680a3 0x4c2658869002e 0x8c11f839c802f)) (q (w 0x5c009809f8312 0x2c00e80208173 0xff41d580928043 0x84049c0b907ce) (w 0x4c06880170df6 0x21e00580868043 0x19b2034c06901ed 0x5c37d89f50126))) (q (q (w 0x2c32c801301a2 0x65a010c0210cd2 0x3c268801301a2 0x7401240218042) (w 0x5a402b40258016 0x1d2202bc00b0026 0x15c39b80ff0256 0x15e0058021002e)) (q (w 0x15c00e824b0051 0xf9a014c00b0042 0x4c01480b9021a 0x740384029802e) (w 0xa202bc0290016 0x15c12280130106 0x8409580fe80e3 0x13440c88057002e))))) (q (q (q (q (w 0x30c0cb405780e2 0xff2014c0130052 0xa407f80fd00e6 0x8400b805701ea) (w 0x13440288036802f 0x4c37d8017001e 0x13440cb40218496 0x840618017001e)) (q (w 0x10c012400f8026 0x2c009867902d2 0x2aaa00bc00f0396 0x3c0208767042e) (w 0x92c005801d0026 0x17a4179804a8043 0x92c00b800b003a 0x2640fb80f0804b))) (q (q (w 0x9412581030bf6 0x7400980210df6 0x932010c00f0016 0x7400985f5146e) (w 0x8400781cb0016 0x4c37d82d4804b 0xd640154029801e 0xa423387d50cce)) (q (w 0x4c0128021002e 0x8c11e82828027 0x5d403c40178312 0x107420480e5022e) (w 0x4c30b800e8043 0x179a009c05f001f 0x8e005801d001e 0x1d3c00940258496)))) (q (q (q (w 0x2b2009c025048a 0xeac04a40298092 0x7412280371442 0x45400781d70016) (w 0x13400e402b801e 0x3c015800b0bce 0x6c00e402b8496 0x3c015800b0bce)) (q (w 0x7408a40418496 0x18c51f82ac8087 0x2c00e8017001e 0x3c08a804107ce) (w 0x10c174802e802f 0x3c005802b067e 0x1141b080808083 0xac00585e7003a))) (q (q (w 0x92c0208017001e 0x193c23582a6802f 0x295a00ec017001e 0x17d200ec01d001e) (w 0x92443b402b849a 0x106007800b0c86 0x5c020806f0ca5 0x444007800b0046)) (q (w 0x10600e800f0862 0x190402081d50ca1 0x372020c017001e 0x7d41d1806d00d2) (w 0x7400b84bf0986 0x3c32b80410046 0x194c230809d003b 0x5a020c017001e))))))) (q (q (q (q (q (q (w 0x1243ee4043810e 0x5141f3822702fe 0x1b40638830808b 0x10404f801c8097) (w 0xd6c46f405187ce 0xb84025821f00d6 0x190c32988771442 0x91400b800f0016)) (q (w 0x14400e80410086 0xdc170802e8083 0x5c007864f08d6 0x10400e833f048a) (w 0xbe04d85ca802f 0x2c32186410ca6 0x13400b4041801e 0x108c0474017803a))) (q (q (w 0x1904050864a803b 0x4c00b86d1001e 0x3c01c40138082 0xe60128245002e) (w 0x190c3298a5710ed 0xe601c800f0016 0x2c321802f0c81 0x3c3298025001e)) (q (w 0x132402a81f4804b 0xff401280390026 0x941da8013004a 0x302009c00f0182) (w 0x3c0da4025801e 0x131c04b402f802e 0x5c007864f006e 0xbe0178023048a)))) (q (q (q (w 0xba415181131415 0x2c32186410b96 0x8c01cc013001e 0xed402c4041805e) (w 0x104011801306ce 0x4e00780c1005e 0x92421f40238496 0x3c00586470436)) (q (w 0x274005c023002e 0x3c00b864708da 0xe400540238046 0x37a005c0250046) (w 0x4d40094023801e 0x4e00780170c8e 0x3c0098a570211 0x77c04b4025802e))) (q (q (w 0x8c0058025002e 0x192c07484170026 0x5c32386410b96 0xdf4113400b801e) (w 0x4e146800a801f 0x2a00bc2bd0015 0x64c005402381f6 0xbe094800a804b)) (q (w 0x63a01cc29b0015 0x94400540138026 0x10e162800a8083 0x2a025c1550015) (w 0x6b4005404d92ba 0x1560e0800a80a3 0x2a02bca690015 0x25040054059856a))))) (q (q (q (q (w 0x18e496800a80bf 0x2a01ec03d0015 0x273c2f54007800e 0x9a4045400b8bce) (w 0x9ec182833b0426 0x651d80010176 0xc19d803d001d 0x2e00585fa807b)) (q (w 0x102034c3a10da9 0x1d3c064406b8192 0xc035406d8082 0x41c06d406b8e9e) (w 0x1c64fa804080df 0x1c405789a10d2d 0xab41b089da80e3 0x18c3d98979011a))) (q (q (w 0xbdc020806b02da 0x193a031c0410e9e 0x88c020406b8446 0xc03140738e9e) (w 0x18c228804c80c7 0xdac420404d80da 0x1ecc22888e901de 0x19dc02686c104d2)) (q (w 0x18c09e816d0082 0x104111801700da 0x1d3c020806b0e9e 0xc3a7804105ee) (w 0x19dc1b989a8809b 0x1cc00b85f300f6 0x212026c003009a 0x18e0588267037a)))) (q (q (q (w 0x372035c1050901 0x20c020406d923e 0xe8a039c4cb046a 0x38c05e819100da) (w 0x119c3ea86790f26 0x1cc01080170076 0x132c096804d0082 0x8d402084cb0056)) (q (w 0xae12680408043 0x644020812d0039 0x1944015821b0992 0x76010804d046a) (w 0x5c2f5801f00d5 0xc01a4021803a 0x8602080210bee 0x5c26580a702f1))) (q (q (w 0x7401080030082 0x13c06585868057 0x1144015895b10ba 0x7400b8041003e) (w 0x194020402b809a 0xae01584cb0006 0x1201ac2ef016d 0x10433d800588c2)) (q (w 0x16a01dc01b002e 0x1e14512802508aa 0xdd439e83a113ca 0x118403185bd0d5a) (w 0x2f42658041006e 0x6c01d80030322 0x132c026801d0202 0x13200dc02b0042)))))) (q (q (q (q (q (w 0xd2012c02b01aa 0x10400b867b08c2 0xd841b9807e806b 0x19fc02083a50b5a) (w 0xd43398375071a 0xac265801d002e 0x940c880bd0036 0xc03740358042)) (q (w 0x6c01584cb0082 0x1782015c0350042 0x41435883751002 0x64401a802b0006) (w 0x74010801b004a 0x86174817c8037 0x840c884c90009 0x114405540218082))) (q (q (w 0x6c00e80210ca6 0xc0534021809a 0x86c2f386470082 0x102001c01b0042) (w 0x16010821b000a 0xa744b1836101a5 0x76c00b86430462 0x74002865311d2)) (q (w 0xe00d804d0006 0x119c33c879301c5 0x562002c0bd006e 0x15a00dc2710552) (w 0xb4001401d8662 0x28c01c40038086 0x14040118051087a 0x7641278059050e)))) (q (q (q (w 0x861da8299028a 0x32011c00306ae 0x38433b40258006 0xd5a015c5eb0c86) (w 0xac2d6402d8006 0x194c55c80b48057 0x58c29d80358d96 0xae38287270056)) (q (w 0xa4c4948201024d 0x22e402c87750e4a 0xac228888d1102 0x9401681910112) (w 0x8e01180030082 0x960e482e7014d 0x8c02080bb008d 0x29c01281b68057))) (q (q (w 0x104053827b0082 0x944fc8370804b 0x10401187d50056 0xc17683fc804b) (w 0x64401284cd0e06 0xc1401b4025805a 0x17ca015c0410faa 0x1ce426783ab07fa)) (q (w 0x179c001802b0e82 0x8e0218023004a 0x2b2010c0030041 0xc024815112d2) (w 0x441d78974804b 0x832008c003004a 0x105403a804900d2 0x190c33b867f0fba))))) (q (q (q (q (w 0x14ec001804101da 0x10400380110e4e 0x362008c0030046 0x17c17e88ad0216) (w 0xc0208125034a 0x1b2c55c877c804b 0x482015c6530b7a 0x17c01785850616)) (q (w 0x4940128055003a 0x2fc33f401d8006 0x962d686430cee 0xbe0c887270a76) (w 0x9401780350bed 0x10400881910042 0x49a008c023003a 0x44228809903d6))) (q (q (w 0x14ec3a440118046 0x404393833b006e 0x4402080c30046 0x8a00ec003000e) (w 0xc008801d008a 0x19e454c83fe8043 0x1c9c29d8011004b 0x30c003801d0042)) (q (w 0x1d6c00180110082 0x432003c0110046 0x18433f401d8006 0x242010c5ad0c86) (w 0x10406183710f3a 0xd40d88040806b 0x30c05981910042 0x1c0c39380110082)))) (q (q (q (w 0xdf2010c007003a 0xf9c0c482270096 0x1c00180210022 0xd4017802a806b) (w 0x1c0c880410042 0x8c00880a48043 0x8630b80208057 0x9602089850049)) (q (w 0xdc40db80091475 0x195c13d83a68013 0x204417880250012 0x2614510802106b6) (w 0x4400381910056 0x10c04480230082 0x11540ce4007802e 0x54127823700b2))) (q (q (w 0x62004c0070006 0x97c42240118152 0x444cb81c5025e 0xc9c30e8ab90d6a) (w 0x2a400185f70cf6 0x94c0a040118082 0x79c0384015838a 0x8603380068033)) (q (w 0xee400180090531 0x1f43ba4009800e 0xdcc0208451111a 0x640084023800e) (w 0x7c01140118082 0x19bc1b9827d0033 0x3433b814d000e 0x7e02086430006))))))))) (q (q (q (q (q (w 0x76c367840313d5 0xdcc2c68053038a 0x53400f80070082 0x104321867708d6) (w 0x4200fc003001a 0x10c401681910032 0x24001800d0e0a 0xc419a4011803e)) (q (w 0x14d42288013088e 0x60c03b85250ca6 0xaac10882030346 0xdcc119801b0b12) (w 0x195c32786470b96 0x276c00886010c9a 0x3421880070082 0x4600f80090006))) (q (q (w 0x5040e28269015d 0x22dc14b82588033 0xfc00c401b8e0a 0x2f400d805303ca) (w 0x1041b980210322 0x24001800d000e 0x9a008c011003e 0x14d40a780130066)) (q (w 0x4e429281c50a52 0x70c15582a904e6 0x20340f283910282 0x1c06783730b12) (w 0x195c32686010862 0x172c020864f08d6 0x24006801f0022 0x24005400d8006)))) (q (q (q (w 0x1c1b9858303ca 0x224020800d0bd6 0xecc01483568013 0x624113804b001e) (w 0x12006c0070006 0x2007c1910e06 0x2ea000c01d0012 0x2d451d40118012)) (q (w 0xa5413d803d0322 0x41f380110676 0x2418280090082 0x64400286428003) (w 0x217c33740058e06 0x19cc1d680f701ce 0x10433c85cf000a 0x7400380010012))) (q (q (w 0xb443678014800b 0x3dc13587d51206 0x240018041075a 0x1400383730002) (w 0x40048041001e 0x3dc110400f803a 0x1cfc38184d504d6 0x119c0f280370282)) (q (w 0x3c32885890cae 0xc020801d000a 0x1c1b980010012 0x2614006805c8007) (w 0x24020800307ce 0xf9c00640018002 0x160c0f2800b003a 0x1041b980010bd6))))) (w 0x10c0448009000e 0x2e 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h91 h95 h97 h110 h112 h114 h126 h143
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u109 := (R u126 (R u112 (R u110 Z2358 110) 112) 126)
  have u106 := (R u126 (R u112 (R u110 Z2367 110) 112) 126)
  have u102 := (R u126 (R u112 (R u110 Z2369 110) 112) 126)
  have u78 := (R u126 (R u112 (R u110 Z2371 110) 112) 126)
  have u48 := (R u112 Z2435 112)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u100 := (R (R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u106 106) u114 114)
  have u36 := (R u100 Z1799 100)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1224,Z2623,(R Z3983 u91 91)⟩,⟨(R Z378 u136 136),Z1438,Z2897,Z4081⟩,⟨(R Z772 u111 111),(R u100 Z1780 100),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R Z772 u111 111)⟩,⟨Z1021,(R u34 Z2125 34),(R Z3896 u78 78),Z1021⟩⟩,⟨⟨(R u65 Z128 65),Z1254,Z2680,Z4011⟩,⟨(R u65 Z447 65),Z1502,Z2947,Z4120⟩,⟨(R u112 Z821 112),(R u100 (R u98 Z1841 98) 100),Z3317,(R u112 Z821 112)⟩,⟨Z1076,Z2223,Z3919,Z1076⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1322 82),Z2745,(R Z4034 u91 91)⟩,⟨Z545,(R u127 (R u95 Z1589 95) 127),(R u63 Z3023 63),Z4156⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1959,Z3553,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R Z2299 u46 46) u173 173),Z3938,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z330,Z1397,(R u63 Z2815 63),(R Z4055 u109 109)⟩,⟨Z617,Z1644,Z3112,Z617⟩,⟨(R Z967 u91 91),(R u112 Z2045 112),Z3795,(R Z967 u91 91)⟩,⟨Z1187,Z2512,(R Z3959 u78 78),Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1228,(R (R Z2642 u119 119) u123 123),Z3987⟩,⟨Z402,(R Z1442 u91 91),(R (R Z2906 u119 119) u128 128),Z4099⟩,⟨Z780,Z1790,(R u63 Z3235 63),Z780⟩,⟨Z1037,Z2172,(R Z3901 u91 91),Z1037⟩⟩,⟨⟨Z184,Z1271,(R u100 Z2690 100),(R Z4017 u91 91)⟩,⟨(R Z483 u2 2),Z1512,(R (R Z2961 u123 123) u125 125),(R Z4127 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1862,Z3357,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1103 82),(R u112 (R u100 Z2254 100) 112),(R Z3923 u91 91),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1329 82),(R (R Z2752 u119 119) u125 125),(R Z4039 u91 91)⟩,⟨(R Z559 u91 91),(R u95 (R Z1600 u91 91) 95),(R u63 Z3030 63),Z4162⟩,⟨Z926,Z1988,Z3613,Z926⟩,⟨(R u95 Z1157 95),(R u63 Z2396 63),(R Z3943 u78 78),(R u95 Z1157 95)⟩⟩,⟨⟨Z341,Z1401,(R u63 Z2823 63),Z4061⟩,⟨Z628,(R u34 (R u1 Z1666 1) 34),(R (R Z3122 u123 123) u128 128),Z628⟩,⟨(R u18 Z972 18),(R u112 (R u100 Z2055 100) 112),Z3817,(R u18 Z972 18)⟩,⟨Z1192,(R (R Z2538 u97 97) u114 114),Z3965,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1233,(R (R Z2646 u119 119) u123 123),Z3996⟩,⟨(R u1 Z426 1),(R (R Z1469 u31 31) u157 157),(R Z2911 u128 128),Z4109⟩,⟨Z788,(R u100 (R u98 Z1827 98) 100),(R u63 Z3241 63),Z788⟩,⟨Z1053,(R Z2196 u171 171),Z3907,Z1053⟩⟩,⟨⟨Z194,(R Z1285 u91 91),Z2700,Z4023⟩,⟨Z518,(R Z1526 u62 62),(R Z2990 u62 62),(R Z4131 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1894,Z3491,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1113 82),(R u100 Z2258 100),Z3928,(R u82 Z1113 82)⟩⟩,⟨⟨Z300,Z1345,(R u126 Z2781 126),(R Z4045 u91 91)⟩,⟨(R Z590 u140 140),(R (R Z1628 u31 31) u160 160),(R u63 Z3037 63),(R Z590 u140 140)⟩,⟨Z937,(R (R Z2009 u111 111) u119 119),Z3641,Z937⟩,⟨(R u95 Z1163 95),(R u63 Z2402 63),(R Z3949 u78 78),(R u95 Z1163 95)⟩⟩,⟨⟨Z347,Z1407,Z2859,Z4068⟩,⟨(R (R Z694 u46 46) u142 142),Z1746,(R u63 Z3137 63),(R (R Z694 u46 46) u142 142)⟩,⟨(R u18 Z985 18),Z2065,Z3845,(R u18 Z985 18)⟩,⟨Z1200,(R u34 (R u18 Z2560 18) 34),(R Z3971 u109 109),Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1242,(R Z2671 u36 36),Z4007⟩,⟨(R u65 Z440 65),(R u95 Z1484 95),(R Z2934 u185 185),(R Z4114 u109 109)⟩,⟨(R u112 Z810 112),(R u100 (R u98 Z1837 98) 100),(R u63 Z3269 63),(R u112 Z810 112)⟩,⟨Z1069,(R Z2218 u111 111),Z3914,Z1069⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1297 18),(R Z2726 u181 181),Z4029⟩,⟨Z524,(R u126 Z1539 126),(R u126 Z2998 126),Z4149⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1906 34),Z3500,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1129,(R u112 Z2268 112),Z3934,Z1129⟩⟩,⟨⟨Z314,(R (R Z1366 u31 31) u155 155),(R (R Z2802 u102 102) u114 114),Z4050⟩,⟨Z613,(R u95 Z1633 95),Z3090,Z613⟩,⟨Z950,(R (R Z2037 u36 36) u48 48),Z3765,Z950⟩,⟨(R Z1178 u119 119),(R (R u112 (R Z2486 u111 111) 112) u128 128),(R Z3955 u78 78),(R Z1178 u119 119)⟩⟩,⟨⟨Z352,Z1432,(R Z2880 u184 184),Z4074⟩,⟨(R u95 Z756 95),(R Z1769 u36 36),(R u126 (R u110 Z3220 110) 126),(R u95 Z756 95)⟩,⟨(R u82 Z1007 82),Z2083,Z3866,(R u82 Z1007 82)⟩,⟨Z1217,(R Z2615 u179 179),Z3978,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1225,Z2624,(R Z3984 u91 91)⟩,⟨Z384,Z1439,Z2898,Z4093⟩,⟨Z777,(R u100 Z1781 100),(R u63 Z3232 63),Z777⟩,⟨Z1023,(R u34 Z2126 34),Z3897,Z1023⟩⟩,⟨⟨(R u65 Z129 65),Z1259,(R u100 Z2681 100),Z4012⟩,⟨(R u65 Z450 65),Z1503,Z2958,Z4121⟩,⟨(R u112 Z822 112),(R u100 Z1850 100),Z3324,(R u112 Z822 112)⟩,⟨(R u18 Z1081 18),Z2226,Z3920,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1323 82),(R (R Z2747 u119 119) u125 125),(R Z4035 u91 91)⟩,⟨Z547,(R u127 (R u95 Z1594 95) 127),(R u63 Z3024 63),Z4158⟩,⟨Z917,Z1970,Z3559,Z917⟩,⟨(R (R Z1153 u31 31) u151 151),(R (R Z2300 u46 46) u173 173),(R Z3940 u78 78),(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z333,Z1398,(R u63 Z2817 63),Z4057⟩,⟨Z619,Z1646,(R (R Z3118 u123 123) u128 128),Z619⟩,⟨(R Z969 u91 91),(R u112 Z2046 112),Z3799,(R Z969 u91 91)⟩,⟨Z1188,Z2513,Z3962,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1229,(R Z2643 u119 119),Z3988⟩,⟨Z404,(R Z1444 u91 91),(R (R Z2907 u119 119) u128 128),Z4103⟩,⟨Z782,Z1791,(R u63 Z3237 63),Z782⟩,⟨Z1038,(R Z2191 u171 171),Z3902,Z1038⟩⟩,⟨⟨(R u100 Z186 100),Z1280,Z2691,Z4018⟩,⟨(R (R (R Z510 u66 66) u78 78) u106 106),Z1514,(R Z2963 u125 125),(R Z4128 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,Z3418,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1107 82),(R u112 Z2255 112),Z3924,(R u82 Z1107 82)⟩⟩,⟨⟨Z249,(R u82 Z1332 82),Z2753,(R (R Z4040 u91 91) u109 109)⟩,⟨(R Z562 u91 91),Z1606,(R u63 Z3031 63),Z4163⟩,⟨Z934,Z1997,Z3632,Z934⟩,⟨Z1158,(R u63 Z2398 63),(R (R Z3944 u78 78) u91 91),Z1158⟩⟩,⟨⟨Z342,Z1402,(R u63 Z2824 63),Z4062⟩,⟨Z634,(R u34 (R u1 Z1668 1) 34),(R Z3123 u128 128),Z634⟩,⟨(R u18 Z974 18),(R u100 Z2056 100),Z3821,(R u18 Z974 18)⟩,⟨Z1196,(R (R Z2539 u97 97) u114 114),Z3966,Z1196⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1235,Z2647,(R Z3997 u109 109)⟩,⟨(R Z429 u137 137),(R (R Z1470 u31 31) u157 157),Z2912,Z4110⟩,⟨Z789,(R u100 (R u98 Z1828 98) 100),(R u63 Z3242 63),Z789⟩,⟨Z1058,Z2200,(R Z3908 u109 109),Z1058⟩⟩,⟨⟨(R u1 Z200 1),(R Z1287 u91 91),(R Z2721 u181 181),(R Z4024 u109 109)⟩,⟨Z519,(R u126 Z1530 126),(R Z2991 u62 62),Z4143⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z1899 u97 97) u102 102) u109 109),Z3493,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1114 82),Z2259,Z3929,(R u82 Z1114 82)⟩⟩,⟨⟨Z308,Z1350,Z2783,(R Z4046 u91 91)⟩,⟨Z597,(R (R Z1629 u31 31) u160 160),Z3071,Z597⟩,⟨Z938,(R (R Z2010 u111 111) u119 119),Z3649,Z938⟩,⟨(R u95 Z1166 95),(R u112 (R u110 Z2472 110) 112),(R Z3950 u78 78),(R u95 Z1166 95)⟩⟩,⟨⟨Z349,Z1412,Z2873,(R Z4069 u109 109)⟩,⟨(R (R Z695 u46 46) u142 142),Z1763,(R u63 Z3138 63),(R (R Z695 u46 46) u142 142)⟩,⟨(R u82 Z997 82),Z2070,Z3847,(R u82 Z997 82)⟩,⟨Z1202,(R u34 (R u18 Z2561 18) 34),Z3975,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1247,(R Z2673 u36 36),Z4008⟩,⟨(R u65 Z441 65),(R Z1498 u125 125),(R Z2935 u185 185),Z4116⟩,⟨(R u112 Z812 112),(R u100 (R u98 Z1838 98) 100),(R u63 Z3271 63),(R u112 Z812 112)⟩,⟨Z1070,(R (R Z2219 u111 111) u123 123),Z3915,Z1070⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1299 18),Z2732,Z4030⟩,⟨Z529,(R u126 Z1541 126),(R u126 Z3004 126),Z4153⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),Z3506,(R u82 Z906 82)⟩,⟨Z1133,(R u100 Z2269 100),Z3935,Z1133⟩⟩,⟨⟨Z317,(R (R Z1367 u31 31) u155 155),(R u63 Z2808 63),Z4051⟩,⟨Z614,(R u95 Z1637 95),(R Z3093 u188 188),Z614⟩,⟨Z953,(R u112 (R u100 Z2042 100) 112),Z3769,Z953⟩,⟨Z1182,Z2488,(R Z3956 u78 78),Z1182⟩⟩,⟨⟨Z353,Z1433,(R Z2881 u184 184),Z4075⟩,⟨(R u95 Z758 95),(R u100 Z1777 100),(R u126 Z3221 126),(R u95 Z758 95)⟩,⟨(R u82 Z1009 82),Z2106,Z3868,(R u82 Z1009 82)⟩,⟨Z1218,(R Z2616 u179 179),Z3979,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1226,Z2630,Z3985⟩,⟨Z387,Z1440,Z2901,Z4095⟩,⟨Z778,(R u100 Z1782 100),(R u63 Z3233 63),Z778⟩,⟨Z1025,(R u34 Z2131 34),Z3899,Z1025⟩⟩,⟨⟨(R u65 Z130 65),Z1260,Z2682,Z4013⟩,⟨(R u65 Z452 65),Z1506,(R (R Z2959 u123 123) u125 125),Z4122⟩,⟨(R u112 Z823 112),Z1852,Z3325,(R u112 Z823 112)⟩,⟨(R u18 Z1087 18),Z2233,Z3921,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1325 82),(R (R Z2748 u119 119) u125 125),(R Z4036 u91 91)⟩,⟨Z551,(R u127 (R u95 Z1595 95) 127),(R u63 Z3025 63),Z4159⟩,⟨Z922,(R Z1982 u167 167),Z3601,Z922⟩,⟨(R (R Z1154 u31 31) u151 151),(R Z2302 u173 173),(R Z3941 u78 78),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z335,Z1399,(R u63 Z2820 63),Z4059⟩,⟨Z621,(R Z1658 u128 128),(R (R Z3119 u123 123) u128 128),Z621⟩,⟨Z970,Z2047,Z3800,Z970⟩,⟨Z1190,Z2525,Z3963,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1231,(R Z2644 u123 123),Z3994⟩,⟨Z405,Z1447,(R (R Z2909 u119 119) u128 128),(R Z4104 u109 109)⟩,⟨Z783,Z1792,(R u63 Z3238 63),Z783⟩,⟨Z1039,(R Z2193 u171 171),Z3903,Z1039⟩⟩,⟨⟨(R u100 Z187 100),(R Z1282 u91 91),(R u100 Z2692 100),Z4019⟩,⟨Z512,(R Z1522 u62 62),(R (R Z2964 u123 123) u125 125),(R Z4129 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1867,Z3488,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1108 82),(R u112 Z2256 112),Z3925,(R u82 Z1108 82)⟩⟩,⟨⟨Z261,Z1337,(R Z2778 u62 62),(R Z4042 u91 91)⟩,⟨(R Z564 u91 91),Z1617,(R u63 Z3035 63),Z4165⟩,⟨Z935,(R (R Z2005 u111 111) u119 119),Z3635,Z935⟩,⟨(R u95 Z1160 95),(R u63 Z2399 63),(R Z3945 u78 78),(R u95 Z1160 95)⟩⟩,⟨⟨Z344,Z1403,(R u63 Z2826 63),Z4063⟩,⟨(R (R Z666 u78 78) u109 109),(R u34 (R u1 Z1669 1) 34),(R u63 Z3135 63),(R (R Z666 u78 78) u109 109)⟩,⟨(R u18 Z981 18),(R u112 Z2057 112),Z3823,(R u18 Z981 18)⟩,⟨Z1197,(R u34 (R u18 Z2551 18) 34),Z3969,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1236,Z2652,(R Z3998 u109 109)⟩,⟨(R u65 Z434 65),(R (R Z1471 u31 31) u157 157),Z2919,Z4111⟩,⟨Z791,(R u100 (R u98 Z1829 98) 100),(R u63 Z3244 63),Z791⟩,⟨Z1064,Z2211,Z3912,Z1064⟩⟩,⟨⟨(R u1 Z213 1),Z1288,(R Z2722 u181 181),Z4026⟩,⟨Z521,(R u126 Z1533 126),(R u126 Z2992 126),Z4145⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z1900 u97 97) u102 102) u109 109),Z3495,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1115 82),(R u112 (R u100 Z2266 100) 112),(R Z3930 u109 109),(R u82 Z1115 82)⟩⟩,⟨⟨Z309,(R (R Z1363 u31 31) u155 155),(R u126 Z2788 126),(R Z4047 u91 91)⟩,⟨Z608,(R (R Z1630 u31 31) u160 160),Z3080,Z608⟩,⟨Z940,Z2011,Z3691,Z940⟩,⟨(R u95 Z1169 95),(R u112 (R u110 Z2474 110) 112),(R (R Z3951 u78 78) u109 109),(R u95 Z1169 95)⟩⟩,⟨⟨Z350,Z1413,Z2876,Z4071⟩,⟨Z724,Z1764,(R u63 Z3139 63),Z724⟩,⟨(R u82 Z998 82),Z2076,Z3849,(R u82 Z998 82)⟩,⟨Z1212,Z2594,Z3976,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1248,Z2678,Z4009⟩,⟨(R u65 Z443 65),Z1500,(R Z2938 u185 185),Z4118⟩,⟨(R u112 Z813 112),(R u100 (R u98 Z1839 98) 100),(R u63 Z3273 63),(R u112 Z813 112)⟩,⟨Z1072,(R (R Z2221 u111 111) u123 123),Z3916,Z1072⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1316 82),Z2733,Z4031⟩,⟨Z531,(R u127 (R u95 Z1583 95) 127),(R (R Z3015 u106 106) u114 114),Z4154⟩,⟨(R u82 Z907 82),(R u34 Z1917 34),Z3517,(R u82 Z907 82)⟩,⟨Z1136,(R (R Z2297 u46 46) u173 173),Z3936,Z1136⟩⟩,⟨⟨Z318,Z1394,(R u63 Z2811 63),Z4053⟩,⟨Z615,(R u95 Z1638 95),(R Z3094 u188 188),Z615⟩,⟨Z962,(R u100 Z2043 100),Z3774,Z962⟩,⟨Z1184,Z2499,(R Z3957 u78 78),Z1184⟩⟩,⟨⟨Z372,Z1436,(R Z2883 u184 184),Z4076⟩,⟨(R u95 Z764 95),(R u100 Z1778 100),(R u126 (R u110 Z3222 110) 126),(R u95 Z764 95)⟩,⟨(R u82 Z1010 82),(R (R (R Z2112 u97 97) u106 106) u109 109),Z3889,(R u82 Z1010 82)⟩,⟨Z1222,(R Z2619 u179 179),Z3981,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1227,(R (R Z2641 u119 119) u123 123),Z3986⟩,⟨Z401,(R Z1441 u91 91),Z2904,Z4097⟩,⟨Z779,Z1789,(R u63 Z3234 63),Z779⟩,⟨Z1027,Z2170,Z3900,Z1027⟩⟩,⟨⟨(R (R Z165 u2 2) u36 36),Z1268,(R u100 Z2683 100),Z4014⟩,⟨Z460,Z1508,(R (R Z2960 u123 123) u125 125),(R Z4125 u109 109)⟩,⟨(R Z824 u78 78),Z1854,Z3328,(R Z824 u78 78)⟩,⟨(R u18 Z1094 18),Z2239,Z3922,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1328 82),(R (R Z2750 u119 119) u125 125),(R Z4038 u91 91)⟩,⟨Z556,(R u127 (R u95 Z1599 95) 127),(R u63 Z3029 63),Z4160⟩,⟨Z924,(R Z1983 u167 167),Z3602,Z924⟩,⟨(R (R Z1155 u31 31) u151 151),(R u63 Z2394 63),(R Z3942 u78 78),(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨Z336,Z1400,(R u63 Z2821 63),Z4060⟩,⟨Z622,(R u34 (R u1 Z1663 1) 34),(R (R Z3120 u123 123) u128 128),Z622⟩,⟨(R u18 Z971 18),(R u112 (R u100 Z2054 100) 112),Z3813,(R u18 Z971 18)⟩,⟨Z1191,(R (R Z2537 u97 97) u114 114),(R Z3964 u91 91),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1232,(R (R Z2645 u119 119) u123 123),Z3995⟩,⟨Z406,Z1465,(R (R Z2910 u119 119) u128 128),Z4108⟩,⟨Z785,(R u100 (R u98 Z1826 98) 100),(R u63 Z3239 63),Z785⟩,⟨Z1048,(R Z2195 u171 171),Z3906,Z1048⟩⟩,⟨⟨(R Z188 u66 66),(R Z1283 u91 91),(R u100 Z2693 100),Z4022⟩,⟨Z513,(R Z1525 u62 62),Z2965,(R Z4130 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1868,Z3489,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1109 82),(R u100 Z2257 100),Z3926,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),Z1343,(R Z2779 u62 62),(R Z4044 u91 91)⟩,⟨Z565,(R (R Z1627 u31 31) u160 160),(R u63 Z3036 63),Z565⟩,⟨Z936,(R (R Z2008 u111 111) u119 119),Z3639,Z936⟩,⟨Z1161,(R u63 Z2401 63),(R Z3946 u78 78),Z1161⟩⟩,⟨⟨Z346,Z1404,Z2829,Z4067⟩,⟨(R (R Z693 u46 46) u142 142),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u63 Z3136 63),(R (R Z693 u46 46) u142 142)⟩,⟨(R u18 Z983 18),Z2064,Z3842,(R u18 Z983 18)⟩,⟨Z1199,(R u34 (R u18 Z2557 18) 34),Z3970,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1239,(R Z2670 u36 36),Z4006⟩,⟨(R u65 Z437 65),(R (R Z1473 u31 31) u157 157),(R Z2933 u185 185),Z4112⟩,⟨Z794,(R u100 (R u98 Z1836 98) 100),(R (R u63 (R Z3247 u31 31) 63) u191 191),Z794⟩,⟨Z1065,(R (R Z2217 u111 111) u123 123),Z3913,Z1065⟩⟩,⟨⟨(R Z218 u133 133),(R u18 Z1293 18),(R Z2724 u181 181),Z4028⟩,⟨Z522,(R u126 Z1535 126),Z2995,Z4147⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z1903 u97 97) u102 102) u109 109),Z3496,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1121 82),(R u112 (R u100 Z2267 100) 112),Z3932,(R u82 Z1121 82)⟩⟩,⟨⟨Z310,(R (R Z1364 u31 31) u155 155),(R u126 Z2794 126),(R Z4048 u91 91)⟩,⟨Z612,(R (R Z1631 u31 31) u160 160),Z3087,Z612⟩,⟨Z941,Z2021,Z3756,Z941⟩,⟨(R u95 Z1172 95),(R u112 (R u110 Z2476 110) 112),(R Z3953 u78 78),(R u95 Z1172 95)⟩⟩,⟨⟨Z351,Z1414,Z2877,Z4073⟩,⟨Z755,Z1766,(R u63 Z3140 63),Z755⟩,⟨(R u82 Z1000 82),Z2077,Z3854,(R u82 Z1000 82)⟩,⟨Z1215,Z2604,Z3977,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1251,(R u100 Z2679 100),Z4010⟩,⟨(R u65 Z446 65),Z1501,Z2946,Z4119⟩,⟨Z820,(R u100 (R u98 Z1840 98) 100),(R (R Z3290 u48 48) u62 62),Z820⟩,⟨Z1074,(R (R Z2222 u111 111) u123 123),(R Z3918 u78 78),Z1074⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1319 82),Z2736,Z4032⟩,⟨Z542,(R u127 (R u95 Z1588 95) 127),(R u63 Z3019 63),Z4155⟩,⟨(R u82 Z910 82),Z1958,Z3521,(R u82 Z910 82)⟩,⟨Z1142,(R (R Z2298 u46 46) u173 173),Z3937,Z1142⟩⟩,⟨⟨Z320,Z1395,(R u63 Z2814 63),Z4054⟩,⟨Z616,(R u95 Z1640 95),(R Z3096 u188 188),Z616⟩,⟨(R Z964 u91 91),(R u100 Z2044 100),Z3794,(R Z964 u91 91)⟩,⟨Z1186,Z2511,(R Z3958 u78 78),Z1186⟩⟩,⟨⟨(R Z374 u136 136),Z1437,(R Z2884 u184 184),Z4077⟩,⟨(R u95 Z767 95),(R u100 Z1779 100),(R u126 (R u110 Z3223 110) 126),(R u95 Z767 95)⟩,⟨(R u82 Z1011 82),(R (R (R Z2115 u97 97) u106 106) u109 109),Z3895,(R u82 Z1011 82)⟩,⟨Z1223,(R Z2620 u179 179),Z3982,Z1223⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
